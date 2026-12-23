/-
Tests for ambient isotopy of oriented links given by closed curves, and for tame links.
-/
import Canon.Knot.TameLink
import Canon.Knot.Ambient.Sanity
import Canon.Knot.Polygonal
import Canon.Knot.Polygonal.Sanity
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.TameKnot
import Canon.Knot.TameKnot.Sanity
import Canon.Lemmas.Checks.Knot.OrientedAmbientIsotopy
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.AmbientWitnesses
import Canon.Lemmas.Knot.CliffordUnknot
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.LinkAmbient
import Canon.Lemmas.Knot.LinkAmbientCircle
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Knot.PlaneCircleReverse
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TameLink
import Canon.Lemmas.Knot.TameLinkMirror
import Canon.Lemmas.Knot.TameLinkSmooth
import Canon.Lemmas.Knot.TrefoilGroup
import Canon.Lemmas.Knot.WildKnot
import Canon.Lemmas.Grid.GridCurve

/-!
# Tests for `Knot.OrientedLinkAmbientIsotopic` and `Knot.IsTameLink`

Ambient isotopy of oriented links is an equivalence relation on families of closed curves.  It
does not see the numbering of the components, nor the parametrizations of the components beyond
their directions; it is carried along homeomorphisms, and it implies ambient isotopy of the
images.  Smooth links of the 3-sphere correspond under a homotopy through homeomorphisms of the
sphere exactly if they are related once some components are run backwards.  It sees the
orientation: in the plane the round circle is not related to the same circle run backwards, while
in `ℝ³` a half turn carries the one onto the other.  It sees the knot: in `ℝ³` the trefoil is not
related to the round circle.  For one component parametrised by the unit circle the relation is
`Knot.OrientedAmbientIsotopic`.  Isotopic smooth links of the 3-sphere are related, and so are any
two smooth links drawn by the same grid diagram.

Tame links of the 3-sphere: every smooth link of the sphere is tame, such as the great circle,
which is no polygon, and the trefoil and the Hopf link carried to the sphere; so is the link
without components.  Every subset ambient isotopic to a polygonal link, in particular every
polygonal link carried to the sphere, such as two disjoint triangles, is the union of the
components of a tame link, and so are the tame links of 3-space.  Tameness is invariant under
ambient isotopy of oriented links: the great circle bent at two points is a tame knot with
corners, and the great circle turned through the pole is a tame knot that is the image of no
subset of 3-space.  Each component of a tame link is homeomorphic to the circle; a constant
curve, a great circle run twice, a great circle run at half speed, a curve taken twice and a wild
knot, a simple closed curve along which trefoils are tied that shrink to a point, are not tame
links.  Tameness does not depend on the orientations, on the numbering or on the
parametrizations of the components, passes to sublinks and to mirror images, and for one component
it is the tameness of `Knot.IsTameKnot`.  The tame links are the families of closed curves that
are ambient isotopic, orientations included, to a smooth link.
-/

namespace Knot

namespace TameLinkSanity

open scoped Manifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {l : ℕ}

/-! ### Ambient isotopy of oriented links -/

/-- Property. Ambient isotopy of oriented links is an equivalence relation on the families of
`l` closed curves in a space. -/
theorem orientedLinkAmbientIsotopic_equivalence :
    Equivalence (OrientedLinkAmbientIsotopic (M := M) (l := l)) :=
  ⟨OrientedLinkAmbientIsotopic.refl, OrientedLinkAmbientIsotopic.symm,
    OrientedLinkAmbientIsotopic.trans⟩

/-- Property. The components are not numbered: a family of closed curves is ambient isotopic, as
an oriented link, to the same family with its components permuted. -/
theorem orientedLinkAmbientIsotopic_reindex (γ : Fin l → ℝ → M) (σ : Equiv.Perm (Fin l)) :
    OrientedLinkAmbientIsotopic γ fun i => γ (σ i) :=
  OrientedLinkAmbientIsotopic.reindex γ σ

/-- Example. The components are not numbered: in `ℝ³` the round circle of the plane `x₂ = 5`,
followed by the trefoil, which lies between the planes `x₂ = -1` and `x₂ = 1`, is ambient
isotopic, as an oriented link, to the trefoil followed by that circle.  No homeomorphism of `ℝ³`
carries the circle onto the trefoil, so the two pairs can only be matched crosswise. -/
theorem orientedLinkAmbientIsotopic_circle_trefoil_swap :
    OrientedLinkAmbientIsotopic
      ![fun t => unknotCurve t + (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3)), trefoilCurve]
      ![trefoilCurve, fun t => unknotCurve t + (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3))] := by
  have e : (fun i => ![fun t => unknotCurve t + (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3)),
      trefoilCurve] (Equiv.swap 0 1 i)) =
      ![trefoilCurve, fun t => unknotCurve t + (!₂[0, 0, 5] : EuclideanSpace ℝ (Fin 3))] := by
    funext i
    fin_cases i <;> simp
  exact e ▸ OrientedLinkAmbientIsotopic.reindex _ (Equiv.swap 0 1)

/-- Example. In the discrete space of two points the pair of constant curves at the two points
is ambient isotopic, as an oriented link, to the same pair in the other order.  No homeomorphism
isotopic to the identity moves a point of a discrete space, so the two curves can only be matched
crosswise. -/
theorem orientedLinkAmbientIsotopic_bool_swap :
    OrientedLinkAmbientIsotopic (fun (i : Fin 2) (_ : ℝ) => decide (i = 0))
      fun (i : Fin 2) (_ : ℝ) => decide (i = 1) :=
  ⟨Homeomorph.refl Bool, Equiv.swap 0 1, fun _ => OrderIso.refl ℝ, Homeomorph.IsotopicB.refl _,
    fun _ _ => rfl, fun i _ => by fin_cases i <;> rfl⟩

/-- Property. The starting point of the parameter of a component does not matter: shifting the
parameter of each component by a constant gives an ambient isotopic oriented link. -/
theorem orientedLinkAmbientIsotopic_shift (γ : Fin l → ℝ → M) (c : Fin l → ℝ) :
    OrientedLinkAmbientIsotopic γ fun i t => γ i (t + c i) :=
  OrientedLinkAmbientIsotopic.shift γ c

/-- Property. The parametrization of a component matters only through its direction: composing
each component with an increasing bijection of the line that commutes with the translation by
`2π` gives an ambient isotopic oriented link. -/
theorem orientedLinkAmbientIsotopic_reparam (γ : Fin l → ℝ → M) (θ : Fin l → ℝ ≃o ℝ)
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) :
    OrientedLinkAmbientIsotopic γ fun i t => γ i (θ i t) :=
  OrientedLinkAmbientIsotopic.reparam γ θ hθ

/-- Example. The round circle of the plane, run counterclockwise from any of its points, is
ambient isotopic as an oriented knot to the round circle run counterclockwise from the point
`1`. -/
theorem orientedLinkAmbientIsotopic_circle_shift (c : ℝ) :
    OrientedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => ((Circle.exp t : Circle) : ℂ))
      fun (_ : Fin 1) (t : ℝ) => ((Circle.exp (t + c) : Circle) : ℂ) :=
  OrientedLinkAmbientIsotopic.shift _ fun _ => c

/-- Non-example. In the plane the round circle run clockwise is not ambient isotopic, as an
oriented knot, to the round circle run counterclockwise, although the two have the same image:
the relation sees the orientation, and no isotopy of the plane turns the circle round. -/
theorem not_orientedLinkAmbientIsotopic_plane_circle_reverse :
    ¬ OrientedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => ((Circle.exp t : Circle) : ℂ))
      fun (_ : Fin 1) (t : ℝ) => ((Circle.exp (-t) : Circle) : ℂ) := by
  rintro ⟨g, σ, θ, hg, hθ, h⟩
  exact not_isotopic_plane_circle_reverse hg (θ 0).continuous (θ 0).surjective (hθ 0)
    fun t => h 0 t

/-- Property. A homeomorphism of the ambient space that is isotopic to the identity carries every
family of closed curves to a family ambient isotopic to it as an oriented link. -/
theorem orientedLinkAmbientIsotopic_of_isotopic {g : M ≃ₜ M}
    (hg : (Homeomorph.refl M).IsotopicB g) (γ : Fin l → ℝ → M) :
    OrientedLinkAmbientIsotopic γ fun i t => g (γ i t) :=
  OrientedLinkAmbientIsotopic.of_isotopic hg γ

/-- Property. A homeomorphism between two ambient spaces carries ambient isotopic oriented links
to ambient isotopic oriented links. -/
theorem orientedLinkAmbientIsotopic_comp_homeomorph {γ γ' : Fin l → ℝ → M}
    (h : OrientedLinkAmbientIsotopic γ γ') (e : M ≃ₜ N) :
    OrientedLinkAmbientIsotopic (fun i t => e (γ i t)) fun i t => e (γ' i t) :=
  h.comp_homeomorph e

/-- Property. Ambient isotopic oriented links have ambient isotopic images: the orientation and
the parametrization are additional information. -/
theorem ambientIsotopic_of_orientedLinkAmbientIsotopic {γ γ' : Fin l → ℝ → M}
    (h : OrientedLinkAmbientIsotopic γ γ') :
    AmbientIsotopic (⋃ i, Set.range (γ i)) (⋃ i, Set.range (γ' i)) :=
  h.ambientIsotopic

/-- Property. The relation between unoriented links is recovered by forgetting the directions.
Let `γ` and `γ'` be two families of `l` continuous closed curves of period `2π` in a Hausdorff
space, each family consisting of pairwise disjoint curves without double points.  Then the
unions of the curves are ambient isotopic as subsets, `Knot.AmbientIsotopic`, if and only if `γ`
becomes ambient isotopic to `γ'` as an oriented link once some of its curves are run
backwards. -/
theorem ambientIsotopic_iff_exists_reverse_orientedLinkAmbientIsotopic [T2Space M]
    {γ γ' : Fin l → ℝ → M}
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) (2 * Real.pi))
    (hi' : ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    AmbientIsotopic (⋃ i, Set.range (γ i)) (⋃ i, Set.range (γ' i)) ↔
      ∃ ε : Fin l → Bool,
        OrientedLinkAmbientIsotopic (fun i t => γ i (if ε i then -t else t)) γ' := by
  have e : ∀ ε : Fin l → Bool, (fun i t => γ i (Link.flip (ε i) t)) =
      fun i t => γ i (if ε i then -t else t) := by
    intro ε
    funext i t
    cases ε i <;> simp [Link.flip]
  rw [ambientIsotopic_iUnion_range_iff_exists_flip hc hp hi hc' hp' hi']
  simp only [e]

/-- Property. For oriented links the relation is that of Purcell's Definition 0.2: a homotopy
through homeomorphisms `h t` of the ambient space, of which the first carries the link `γ` onto
itself and the last carries it onto `γ'`, directions included. -/
theorem orientedLinkAmbientIsotopic_iff_exists_homotopy {γ γ' : Fin l → ℝ → M} :
    OrientedLinkAmbientIsotopic γ γ' ↔ ∃ h : C(M × unitInterval, M),
      (∀ t, IsHomeomorph fun x => h (x, t)) ∧ Checks.CarriesLink (fun x => h (x, 0)) γ γ ∧
        Checks.CarriesLink (fun x => h (x, 1)) γ γ' :=
  Checks.orientedLinkAmbientIsotopic_iff_exists_homotopy

/-- Property. Smooth links `K` and `K'` of the 3-sphere are equivalent in the sense of the source,
that is, a homotopy through homeomorphisms of the sphere carries the subset `K` first onto itself
and at the end onto `K'`, exactly if `K`, with some of its components run backwards, is ambient
isotopic to `K'` as an oriented link. -/
theorem exists_homotopy_image_iff_exists_reverse
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    (∃ h : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (∀ t, IsHomeomorph fun x => h (x, t)) ∧
      (fun x => h (x, 0)) '' ⋃ i, Set.range (K i) = ⋃ i, Set.range (K i) ∧
      (fun x => h (x, 1)) '' ⋃ i, Set.range (K i) = ⋃ i, Set.range (K' i)) ↔
      ∃ ε : Fin l → Bool,
        OrientedLinkAmbientIsotopic (fun i t => K i (if ε i then -t else t)) K'.toFun := by
  rw [← ambientIsotopic_iff_exists_homotopy]
  exact ambientIsotopic_iff_exists_reverse_orientedLinkAmbientIsotopic
    (fun i => (K.contMDiff' i).continuous) K.periodic' K.injective'
    (fun i => (K'.contMDiff' i).continuous) K'.periodic' K'.injective'

/-- Property. For knots the relation between unoriented knots is recovered: the images of two
continuous closed curves of period `2π` without double points in a Hausdorff space are ambient
isotopic as subsets if and only if the first curve, run forwards or run backwards, is ambient
isotopic to the second as an oriented knot. -/
theorem ambientIsotopic_range_iff_orientedLinkAmbientIsotopic_or_reverse [T2Space M]
    {a b : ℝ → M} (ha : Continuous a) (hap : Function.Periodic a (2 * Real.pi))
    (hai : ∀ s t, a s = a t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hb : Continuous b) (hbp : Function.Periodic b (2 * Real.pi))
    (hbi : ∀ s t, b s = b t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    AmbientIsotopic (Set.range a) (Set.range b) ↔
      OrientedLinkAmbientIsotopic (fun (_ : Fin 1) => a) (fun (_ : Fin 1) => b) ∨
        OrientedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => a (-t)) fun (_ : Fin 1) => b := by
  have h := ambientIsotopic_iff_exists_reverse_orientedLinkAmbientIsotopic
    (γ := fun (_ : Fin 1) => a) (γ' := fun (_ : Fin 1) => b) (fun _ => ha) (fun _ => hap)
    (fun i j s t hst => ⟨Subsingleton.elim i j, hai s t hst⟩) (fun _ => hb) (fun _ => hbp)
    (fun i j s t hst => ⟨Subsingleton.elim i j, hbi s t hst⟩)
  rw [Set.iUnion_const, Set.iUnion_const] at h
  rw [h]
  constructor
  · rintro ⟨ε, hε⟩
    have hε0 : ∀ i : Fin 1, ε i = ε 0 := fun i => congrArg ε (Subsingleton.elim i 0)
    simp only [hε0] at hε
    cases h0 : ε 0
    · left
      simpa [h0] using hε
    · right
      simpa [h0] using hε
  · rintro (h1 | h1)
    · exact ⟨fun _ => false, by simpa using h1⟩
    · exact ⟨fun _ => true, by simpa using h1⟩

/-- Example. In the plane the round circle run clockwise and the round circle run
counterclockwise have ambient isotopic images (they are the same subset), although they are not
ambient isotopic as oriented knots (`not_orientedLinkAmbientIsotopic_plane_circle_reverse`): the
second alternative of the preceding property occurs alone. -/
theorem ambientIsotopic_range_plane_circle_reverse :
    AmbientIsotopic (Set.range fun t : ℝ => ((Circle.exp t : Circle) : ℂ))
      (Set.range fun t : ℝ => ((Circle.exp (-t) : Circle) : ℂ)) := by
  have e : (Set.range fun t : ℝ => ((Circle.exp (-t) : Circle) : ℂ)) =
      Set.range fun t : ℝ => ((Circle.exp t : Circle) : ℂ) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp⟩
  rw [e]
  exact AmbientIsotopic.refl _

/-- Property. A family ambient isotopic, as an oriented link, to a family of continuous closed
curves of period `2π` that are embedded circles, pairwise disjoint, is again such a family. -/
theorem orientedLinkAmbientIsotopic_transfer {γ γ' : Fin l → ℝ → M}
    (h : OrientedLinkAmbientIsotopic γ γ') (hc : ∀ i, Continuous (γ i))
    (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    (∀ i, Continuous (γ' i)) ∧ (∀ i, Function.Periodic (γ' i) (2 * Real.pi)) ∧
      ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  ⟨h.continuous hc, h.periodic hp, h.injective hi⟩

/-- Property. Isotopic smooth links of the 3-sphere are ambient isotopic as oriented links: the
isotopy of the links extends to an isotopy of the sphere. -/
theorem orientedLinkAmbientIsotopic_of_isotopic_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : K.IsotopicB K') : OrientedLinkAmbientIsotopic K.toFun K'.toFun :=
  h.orientedLinkAmbientIsotopic_sphere

/-- Property. Smooth links of the 3-sphere that are equivalent as oriented links with unnumbered
components are ambient isotopic as oriented links. -/
theorem orientedLinkAmbientIsotopic_of_equivalent_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : K.Equivalent K') : OrientedLinkAmbientIsotopic K.toFun K'.toFun :=
  h.orientedLinkAmbientIsotopic_sphere

/-- Example. The round circle of `ℝ³`, seen in the 3-sphere, is ambient isotopic as an oriented
knot to the great circle `cliffordUnknot` of the 3-sphere. -/
theorem orientedLinkAmbientIsotopic_unknot_cliffordUnknot :
    OrientedLinkAmbientIsotopic unknot.toSphere.toFun cliffordUnknot.toFun :=
  isotopic_unknot_toSphere_cliffordUnknot.orientedLinkAmbientIsotopic_sphere

/-- Property. The oriented link drawn by a grid diagram is well defined up to ambient isotopy:
if a grid diagram presents two smooth links `K` and `K'`, then an oriented link is ambient
isotopic to `K` exactly when it is ambient isotopic to `K'`. -/
theorem orientedLinkAmbientIsotopic_iff_of_presents {n : ℕ} {G : Grid.Diagram n}
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) (h' : G.Presents K')
    (L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    OrientedLinkAmbientIsotopic K.toFun L ↔ OrientedLinkAmbientIsotopic K'.toFun L :=
  ⟨fun hL => (h'.equivalent h).orientedLinkAmbientIsotopic_sphere.trans hL,
    fun hL => (h.equivalent h').orientedLinkAmbientIsotopic_sphere.trans hL⟩

/-- Property. For knots parametrised by the unit circle the relation is ambient isotopy of
oriented knots: the closed curves `t ↦ γ (exp (i t))` and `t ↦ γ' (exp (i t))` are ambient
isotopic as oriented links with one component exactly when `γ` and `γ'` are ambient isotopic as
oriented knots, `Knot.OrientedAmbientIsotopic`.  An increasing bijection of the line that commutes
with the translation by `2π` is a homeomorphism of the circle homotopic to the identity. -/
theorem orientedLinkAmbientIsotopic_circle_iff_orientedAmbientIsotopic (γ γ' : Circle → M) :
    OrientedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => γ (Circle.exp t))
      (fun (_ : Fin 1) (t : ℝ) => γ' (Circle.exp t)) ↔ OrientedAmbientIsotopic γ γ' :=
  orientedLinkAmbientIsotopic_circle_iff

/-- Example. In `ℝ³` the round circle `Knot.unknot` is ambient isotopic, as an oriented knot, to
the same circle run backwards: the half turn about the first coordinate axis, the end of the
rotations about that axis, carries the one onto the other.  In the plane no isotopy does this
(`not_orientedLinkAmbientIsotopic_plane_circle_reverse`). -/
theorem orientedLinkAmbientIsotopic_unknot_reverse :
    OrientedLinkAmbientIsotopic unknot.toFun unknot.reverse.toFun := by
  have hiso : (Homeomorph.refl (EuclideanSpace ℝ (Fin 3))).IsotopicB
      (rotX Real.pi).toHomeomorph := by
    have h1 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => rotX (q.1 * Real.pi) q.2 :=
      (contDiff_rotX_comp (contDiff_fst.mul contDiff_const) contDiff_snd).continuous
    have h2 : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin 3) => ((p.1 : ℝ), p.2) := by
      fun_prop
    refine Homeomorph.isotopic_iff.2 ⟨⟨_, h1.comp h2⟩, ?_, ?_, ?_⟩
    · intro x
      simp [rotX_zero]
    · intro x
      simp
    · intro t
      exact (rotX ((t : ℝ) * Real.pi)).toHomeomorph.isHomeomorph
  refine ⟨(rotX Real.pi).toHomeomorph, 1, fun _ => OrderIso.refl ℝ, hiso, fun _ _ => rfl,
    fun i t => ?_⟩
  change rotX Real.pi (unknotCurve t) = unknotCurve (-t)
  rw [rotX_apply]
  ext j
  fin_cases j <;> simp [unknotCurve]

/-- Non-example. In `ℝ³` the left trefoil is not ambient isotopic, as an oriented knot, to the
round circle: no homeomorphism of `ℝ³` carries the image of the one onto the image of the
other. -/
theorem not_orientedLinkAmbientIsotopic_leftTrefoil_unknot :
    ¬ OrientedLinkAmbientIsotopic leftTrefoil.toFun unknot.toFun := by
  intro h
  obtain ⟨F, -, -, hF⟩ := h.ambientIsotopic
  refine not_exists_homeomorph_image_range_trefoilCurve ⟨F 1, ?_⟩
  have e1 : (⋃ i : Fin 1, Set.range (leftTrefoil.toFun i)) = Set.range trefoilCurve := by
    change (⋃ _ : Fin 1, Set.range trefoilCurve) = _
    exact Set.iUnion_const _
  have e2 : (⋃ i : Fin 1, Set.range (unknot.toFun i)) = Set.range unknotCurve := by
    change (⋃ _ : Fin 1, Set.range unknotCurve) = _
    exact Set.iUnion_const _
  rw [← e1, ← e2]
  exact hF

/-! ### Tame links -/

/-- Example. Every smooth link of the 3-sphere is tame: it is ambient isotopic to a polygonal
link. -/
theorem isTameLink_link (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    IsTameLink K.toFun :=
  Knot.isTameLink_link K

/-- Example. The great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, the unknot, is tame. -/
theorem isTameLink_greatCircle : IsTameLink SphereTube.greatCircle.toFun :=
  Knot.isTameLink_link SphereTube.greatCircle

/-- Example. A tame knot need not be a polygon: the great circle `t ↦ (cos t, sin t, 0, 0)`, which
is tame, is the image of no polygonal knot of 3-space.  It is the image of the unit circle of the
plane `x₂ = 0`, which lies on the unit sphere of 3-space, and a sphere contains no polygon. -/
theorem range_greatCircle_ne_image_stereoInv_of_isPolygonal
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolygonal P) :
    Set.range (SphereTube.greatCircle 0) ≠ stereoInv '' P := by
  intro h
  refine hP.not_subset_sphere 0 1 fun x hx => ?_
  obtain ⟨t, ht⟩ : stereoInv x ∈ Set.range (SphereTube.greatCircle 0) :=
    h ▸ Set.mem_image_of_mem _ hx
  have h3 : (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    rw [← ht, SphereTube.coe_greatCircle]
    simp
  rw [stereoInv_apply] at h3
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have h4 : ‖x‖ ^ 2 - 1 = 0 := by simpa [hpos.ne'] using h3
  rw [mem_sphere_zero_iff_norm]
  exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).1 (by rw [one_pow]; linarith)

/-- Example. A smooth link of `ℝ³`, carried to the 3-sphere by the inverse stereographic
projection, is a tame link of the 3-sphere. -/
theorem isTameLink_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) :
    IsTameLink K.toSphere.toFun :=
  Knot.isTameLink_link K.toSphere

/-- Example. The right-handed trefoil of `ℝ³`, carried to the 3-sphere, is a tame knot. -/
theorem isTameLink_toSphere_rightTrefoil : IsTameLink rightTrefoil.toSphere.toFun :=
  Knot.isTameLink_link rightTrefoil.toSphere

/-- Example. The Hopf link of `ℝ³`, carried to the 3-sphere, is a tame link with two
components. -/
theorem isTameLink_toSphere_hopfLink : IsTameLink hopfLink.toSphere.toFun :=
  Knot.isTameLink_link hopfLink.toSphere

/-- Example. The link without components is tame: the empty set is the polygonal link without
components. -/
theorem isTameLink_empty (L : Fin 0 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsTameLink L := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ∅, isPolygonalLink_zero.2 rfl, ?_⟩
  rw [Set.iUnion_of_empty, Set.image_empty]
  exact AmbientIsotopic.refl _

/-- Property. The links that the source calls tame are tame: every subset of the 3-sphere that is
ambient isotopic to a polygonal link with `l` components of Euclidean 3-space, carried to the
sphere, is the union of the components of a tame link with `l` components. -/
theorem exists_isTameLink_of_ambientIsotopic
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolygonalLink P l)
    (h : AmbientIsotopic C (stereoInv '' P)) :
    ∃ L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ ⋃ i, Set.range (L i) = C :=
  Knot.exists_isTameLink_of_ambientIsotopic hP h

/-- Example. Every polygonal link of Euclidean 3-space, with any number `l` of components, is
carried by the inverse stereographic projection onto the union of the components of a tame link
with `l` components. -/
theorem IsPolygonalLink.exists_isTameLink {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolygonalLink P l) :
    ∃ L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ ⋃ i, Set.range (L i) = stereoInv '' P :=
  Knot.IsPolygonalLink.exists_isTameLink hP

/-- Example. The triangle of Euclidean 3-space with vertices `(1, 0, 0)`, `(0, 1, 0)`,
`(0, 0, 1)` and its translate by the vector `(1, 1, 1)`, carried to the 3-sphere, are the two
components of a tame link. -/
theorem exists_isTameLink_two_triangles :
    ∃ L : Fin 2 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ ⋃ i, Set.range (L i) = stereoInv ''
        ((segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
          segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] ∪
          segment ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) ∪
        (segment ℝ (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 2, 1] ∪
          segment ℝ (!₂[1, 2, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 1, 2] ∪
          segment ℝ (!₂[1, 1, 2] : EuclideanSpace ℝ (Fin 3)) !₂[2, 1, 1])) :=
  Knot.IsPolygonalLink.exists_isTameLink PolygonalSanity.isPolygonalLink_two_triangles

/-- Property. The tame links of 3-space are tame: closed curves of period `2π` in Euclidean
3-space, pairwise disjoint and without double points, whose union is ambient isotopic in 3-space
to a polygonal link, are carried by the inverse stereographic projection to a tame link of the
sphere.  The isotopy of 3-space extends to the sphere, the point at infinity staying fixed. -/
theorem isTameLink_stereoInv_of_ambientIsotopic {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolygonalLink P l)
    (h : AmbientIsotopic (⋃ i, Set.range (γ i)) P) :
    IsTameLink fun i t => stereoInv (γ i t) := by
  refine ⟨fun i => continuous_stereoInv.comp (hc i), fun i t => congrArg stereoInv (hp i t),
    fun i j s t hst => hi i j s t (stereoInv_injective hst), P, hP, ?_⟩
  have e : (⋃ i, Set.range fun t => stereoInv (γ i t)) = stereoInv '' ⋃ i, Set.range (γ i) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr fun i => Set.range_comp stereoInv (γ i)
  rw [e]
  exact h.image_stereoInv

/-- Property. Tameness is a property of the ambient isotopy class of an oriented link: of two
ambient isotopic oriented links of the 3-sphere, one is tame if and only if the other is. -/
theorem isTameLink_iff_of_orientedLinkAmbientIsotopic
    {L L' : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : OrientedLinkAmbientIsotopic L L') : IsTameLink L ↔ IsTameLink L' :=
  Knot.isTameLink_iff_of_orientedLinkAmbientIsotopic h

/-- Property. Tameness does not depend on the numbering of the components: a tame link with its
components permuted is a tame link. -/
theorem isTameLink_reindex {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameLink L) (σ : Equiv.Perm (Fin l)) : IsTameLink fun i => L (σ i) :=
  h.of_orientedLinkAmbientIsotopic (OrientedLinkAmbientIsotopic.reindex L σ)

/-- Property. Tameness does not depend on the parametrizations of the components: composing each
component of a tame link with an increasing bijection of the line that commutes with the
translation by `2π` gives a tame link. -/
theorem isTameLink_reparam {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameLink L) (θ : Fin l → ℝ ≃o ℝ)
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) :
    IsTameLink fun i t => L i (θ i t) :=
  h.of_orientedLinkAmbientIsotopic (OrientedLinkAmbientIsotopic.reparam L θ hθ)

/-- Property. The image of a tame link under a homeomorphism of the sphere that is isotopic to
the identity is a tame link. -/
theorem isTameLink_comp_of_isotopic
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Homeomorph.refl _).IsotopicB g) : IsTameLink fun i t => g (L i t) :=
  h.comp_of_isotopic hg

/-- Property. The mirror image of a tame link is tame: the reflection
`(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere carries tame links to tame links.  Under
the stereographic projection it is the reflection of 3-space in a plane, which carries polygonal
links to polygonal links. -/
theorem isTameLink_sphereReflect {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameLink L) : IsTameLink fun i t => sphereReflect (L i t) :=
  h.mirror

/-- Example. The great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, bent by the
homeomorphism `Knot.bend` of the sphere (the shear `x ↦ x + |x 1| • e₂` followed by the radial
projection, which is not smooth), is a tame knot. -/
theorem isTameLink_bend_greatCircle :
    IsTameLink fun (i : Fin 1) (t : ℝ) => bend (SphereTube.greatCircle i t) :=
  Knot.isTameLink_bend_greatCircle

/-- Property. A tame link need not be a smooth link: the bent great circle, which is tame, has
two corners, and no smooth link has it as its family of components. -/
theorem not_exists_link_eq_bend_greatCircle :
    ¬ ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.toFun = fun (i : Fin 1) (t : ℝ) => bend (SphereTube.greatCircle i t) :=
  Knot.not_exists_link_eq_bend_greatCircle

/-- Example. The ambient isotopy in the definition matters: a tame link need not be the image of
a polygonal link, nor of any subset of 3-space.  The rotations of the sphere by the angles up to
a quarter turn carry the great circle `t ↦ (cos t, sin t, 0, 0)` to the great circle
`t ↦ (0, 0, cos t, sin t)`, a tame knot through the pole `(0, 0, 0, 1)`, the point at infinity of
3-space. -/
theorem exists_isTameLink_forall_ne_image_stereoInv :
    ∃ L : Fin 1 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧
        ∀ P : Set (EuclideanSpace ℝ (Fin 3)), ⋃ i, Set.range (L i) ≠ stereoInv '' P := by
  refine ⟨fun i t => AmbientWitness.sphereRotPath 1 (SphereTube.greatCircle i t),
    (Knot.isTameLink_link SphereTube.greatCircle).comp_of_isotopic
      (isotopic_refl_of_family AmbientWitness.sphereRotPath
        AmbientWitness.continuous_sphereRotPath AmbientWitness.sphereRotPath_zero),
    fun P hP => ?_⟩
  have hmem : AmbientWitness.sphereRotPath 1 (SphereTube.greatCircle 0 (Real.pi / 2)) ∈
      stereoInv '' P := by
    rw [← hP]
    exact Set.mem_iUnion.2 ⟨0, Real.pi / 2, rfl⟩
  obtain ⟨x, -, hx⟩ := hmem
  refine stereoInv_apply_three_ne_one x ?_
  rw [hx]
  change AmbientWitness.rot4 (((1 : unitInterval) : ℝ) * (Real.pi / 2))
    (SphereTube.greatCircle 0 (Real.pi / 2) : EuclideanSpace ℝ (Fin 4)) 3 = 1
  rw [SphereTube.coe_greatCircle]
  simp [AmbientWitness.rot4]

/-- Property. Each component of a tame link is a circle: its image is homeomorphic to the unit
circle. -/
theorem isTameLink_nonempty_homeomorph_circle
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L)
    (i : Fin l) : Nonempty (Set.range (L i) ≃ₜ Circle) :=
  (h.isTameKnot_range i).nonempty_homeomorph_circle

/-- Non-example. A constant curve is not a tame knot. -/
theorem not_isTameLink_const (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTameLink fun (_ : Fin 1) (_ : ℝ) => x := by
  intro h
  obtain ⟨-, k, hk⟩ := h.2.2.1 0 0 1 0 rfl
  have hpi := Real.two_le_pi
  rcases le_or_gt k 0 with h0 | h0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
    nlinarith

/-- Non-example. A closed curve taken twice is not a tame link with two components: the
components of a tame link are disjoint. -/
theorem not_isTameLink_pair_self (γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTameLink fun (_ : Fin 2) => γ := by
  intro h
  have h01 := (h.2.2.1 0 1 0 0 rfl).1
  exact absurd h01 (by decide)

/-- Non-example. The great circle of the 3-sphere run twice, `t ↦ (cos 2t, sin 2t, 0, 0)`, is not
a tame knot: it passes through the point `(1, 0, 0, 0)` at the parameters `0` and `π`. -/
theorem not_isTameLink_greatCircle_twice :
    ¬ IsTameLink fun (i : Fin 1) (t : ℝ) => SphereTube.greatCircle i (2 * t) := by
  intro h
  have e : SphereTube.greatCircle 0 (2 * Real.pi) = SphereTube.greatCircle 0 (2 * 0) := by
    have e' := SphereTube.greatCircle.periodic 0 0
    rwa [zero_add, ← mul_zero (2 : ℝ)] at e'
  obtain ⟨-, k, hk⟩ := h.2.2.1 0 0 Real.pi 0 e
  have hpi := Real.pi_pos
  have hk' : (1 : ℝ) = 2 * k := by
    have : Real.pi * 1 = Real.pi * (2 * k) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hk'' : (1 : ℤ) = 2 * k := by exact_mod_cast hk'
  omega

/-- Non-example (a wild knot). A closed curve without double points in the 3-sphere need not be a
tame link: an arc along which infinitely many trefoils are tied, shrinking to a point, closes up
to a curve that is ambient isotopic to no polygonal knot. -/
theorem exists_injective_circle_not_isTameLink :
    ∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous f ∧ Function.Injective f ∧
        ¬ IsTameLink fun (_ : Fin 1) (t : ℝ) => f (Circle.exp t) := by
  obtain ⟨f, hf, hn⟩ := exists_isEmbedding_circle_not_isTame
  refine ⟨f, hf.continuous, hf.injective, fun h => hn ?_⟩
  rw [← Circle.exp_surjective.range_comp f]
  exact (h.isTameKnot_range 0).isTame

/-- Non-example. The great circle of the 3-sphere run at half speed,
`t ↦ (cos (t / 2), sin (t / 2), 0, 0)`, is not a tame knot: the components of a link are given by
closed curves of period `2π`, and this curve is at `(1, 0, 0, 0)` for the parameter `0` and at
`(-1, 0, 0, 0)` for the parameter `2π`. -/
theorem not_isTameLink_greatCircle_half :
    ¬ IsTameLink fun (i : Fin 1) (t : ℝ) => SphereTube.greatCircle i (t / 2) := by
  intro h
  have e : SphereTube.greatCircle 0 ((0 + 2 * Real.pi) / 2) = SphereTube.greatCircle 0 (0 / 2) :=
    h.2.1 0 0
  have e' := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (y : EuclideanSpace ℝ (Fin 4)) 0) e
  simp only [SphereTube.coe_greatCircle] at e'
  rw [show (0 + 2 * Real.pi) / 2 = Real.pi by ring] at e'
  simp at e'
  linarith

/-- Property. Tameness does not depend on the orientations of the components: running some
components of a tame link backwards gives a tame link. -/
theorem isTameLink_reorient {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTameLink L) (ε : Fin l → Bool) :
    IsTameLink fun i t => L i (if ε i then -t else t) := by
  have e := h.reorient ε
  have e' : (fun i t => L i (Link.flip (ε i) t)) = fun i t => L i (if ε i then -t else t) := by
    funext i t
    cases ε i <;> simp [Link.flip]
  rwa [e'] at e

/-- Property. An oriented link is tame if and only if the link with all components run backwards
is tame. -/
theorem isTameLink_neg_iff {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsTameLink (fun i t => L i (-t)) ↔ IsTameLink L := by
  constructor
  · intro h
    have e := h.reorient fun _ => true
    simpa [Link.flip] using e
  · intro h
    have e := h.reorient fun _ => true
    simpa [Link.flip] using e

/-- Property. Sublinks of tame links are tame: the components of a tame link picked out by an
injection of index sets form a tame link. -/
theorem isTameLink_sublink {m : ℕ}
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L)
    (f : Fin m ↪ Fin l) : IsTameLink fun j => L (f j) :=
  h.sublink f

/-- Property, linking tame links with tame knots. A subset of the 3-sphere is a tame knot, that
is, ambient isotopic to the image of a polygonal knot (`Knot.IsTameKnot`), if and only if it is
the image of a closed curve that is a tame link with one component. -/
theorem isTameKnot_iff_exists_isTameLink
    {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsTameKnot C ↔ ∃ L : Fin 1 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧ Set.range (L 0) = C :=
  Knot.isTameKnot_iff_exists_isTameLink

/-- Property. Each component of a tame link of the 3-sphere is, as a set, a tame knot. -/
theorem isTameKnot_range_of_isTameLink
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L)
    (i : Fin l) : IsTameKnot (Set.range (L i)) :=
  h.isTameKnot_range i

/-- Example. The boundary of a nondegenerate triangle of Euclidean 3-space, carried to the
3-sphere, is the image of a tame knot. -/
theorem exists_isTameLink_triangle {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ L : Fin 1 → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsTameLink L ∧
        Set.range (L 0) = stereoInv '' (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :=
  Knot.isTameKnot_iff_exists_isTameLink.1 ⟨_, isPolygonal_triangle h, AmbientIsotopic.refl _⟩

/-- Property. A tame link is ambient isotopic, orientations included, to a smooth link: the
corners of the polygonal link are rounded, and the components of the smooth link so obtained are
directed as the given curves. -/
theorem exists_link_orientedLinkAmbientIsotopic_of_isTameLink
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      OrientedLinkAmbientIsotopic K.toFun L :=
  h.exists_link_orientedLinkAmbientIsotopic

/-- Property. Polygonal and smooth representatives give the same links: the tame links of the
3-sphere are the families of closed curves that are ambient isotopic, orientations included, to
a smooth link. -/
theorem isTameLink_iff_exists_link_orientedLinkAmbientIsotopic
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsTameLink L ↔ ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      OrientedLinkAmbientIsotopic K.toFun L :=
  ⟨fun h => h.exists_link_orientedLinkAmbientIsotopic,
    fun ⟨K, hK⟩ => (Knot.isTameLink_link K).of_orientedLinkAmbientIsotopic hK⟩

end TameLinkSanity

end Knot
