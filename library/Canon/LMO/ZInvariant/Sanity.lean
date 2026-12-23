import Canon.LMO.ZInvariant
import Canon.LMO.Universal.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Bordism.Empty
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.LMO.MirrorSeries
import Canon.Lemmas.LMO.RationalSeries
import Canon.Lemmas.LMO.UnknotPresentation
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Tests for the values of the LMO invariant of a closed oriented 3-manifold

* Every surgery presentation of `M` by a Morse framed link gives a value of `M`, and every Morse
  framed link is a presentation of some manifold, which so has a value. A manifold obtained by
  surgery on any framed link in the 3-sphere has a value: the link is isotopic to the image of a
  Morse link in `ℝ³`.
* The 3-sphere has the value `1`, from the link without components, and from its second and third
  presentations, the unknots with framings `1` and `-1`: the series computed from these is `1` in
  all degrees.
* One presentation gives one series: it is read on the unknots with positive framing `f`, where
  the term of degree one is `-(f - 1)(f - 2)/48 θ`; the unknot with framing `4` is no presentation
  of the lens space `L(4, 1)` with the orientation of the 3-sphere, the one with framing `-4` is.
* Every value begins with the empty graph, is invertible and has rational coefficients, as the
  algebra `A(∅)` of the source asks; the zero series is a value of no manifold.
* Only results of surgery have a value: the empty manifold has none, and no manifold that is not
  connected has one.
* The lens space `L(3, 1)`, surgery on the unknot with framing `3`, has a value whose term of
  degree one is `-θ/24`; that value is not `1`; and the values computed for the framings `3` and
  `-3` are different.
* Values pass along orientation-preserving diffeomorphisms.
* Reversing the orientation of a rational homology sphere (a presentation with nondegenerate
  linking matrix) negates the terms of odd degree: a value of `M` gives one of `-M`, computed
  from the mirror image of the presentation with the opposite framings.
* The Morse position of a link is a harmless choice, for any number of components: isotopic Morse
  links with the same framings present the same manifolds and give the same series.
* The orientation counts: the lens space `L(4, 1)`, with the orientation that comes from the
  3-sphere, is the result of surgery on the unknot with framing `-4` and has from it a value
  whose term of degree one is `θ/8`; no framed link presents it with both of its orientations, so
  its values are those of the links that present it with the given orientation and not with the
  opposite one.
-/

noncomputable section

namespace LMO

namespace ZInvariantSanity

open scoped Manifold

open Jacobi UniversalSanity

/-! ### Presentations give values -/

/-- Example. The series computed from a surgery presentation of `M` by a Morse framed link is a
value of the invariant of `M`. -/
theorem isValue_omegaSeries (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    IsValue M (omegaSeries M L hL hM) :=
  ⟨k, L, hL, hM, rfl⟩

/-- Example. Every Morse framed link in `ℝ³` is a surgery presentation of a closed oriented
3-manifold, and this manifold has a value. -/
theorem exists_isValue {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.toLink.IsMorse) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ),
      Kirby.IsSurgery L.toSphere M.carrier M.orientation ∧ IsValue M z := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery L
  exact ⟨M, _, hM, isValue_omegaSeries M L hL hM⟩

/-- Property. The Morse links in `ℝ³` leave out no manifold: a closed oriented 3-manifold
obtained by surgery on any framed link in the 3-sphere, in any position, has a value. The link is
isotopic to the image of a Morse link in `ℝ³`, and surgery on that link, with the same framings,
gives the same oriented manifold. -/
theorem exists_isValue_of_isSurgery (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (hM : Kirby.IsSurgery L M.carrier M.orientation) :
    ∃ z : Space.Completed ℂ, IsValue M z := by
  obtain ⟨K, hK⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨K', hKK', hK'⟩ := K.exists_isotopic_isMorse
  have hM' : Kirby.IsSurgery (⟨K', L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k).toSphere M.carrier M.orientation :=
    isSurgery_of_isotopic (hK.trans (Knot.Link.isotopic_toSphere_iff.2 hKK')) hM
  exact ⟨_, isValue_omegaSeries M ⟨K', L.framing⟩ hK' hM'⟩

/-! ### The 3-sphere -/

/-- Value. The 3-sphere with its standard orientation has the value `1`, the empty graph alone:
it is the result of surgery on the link without components. -/
theorem isValue_sphere_one : IsValue sphere 1 :=
  ⟨0, emptyLink, isMorse_emptyLink, isSurgery_emptyLink, omegaSeries_sphere⟩

/-- Value through a second presentation. The unknot with framing `ε = ±1` presents the 3-sphere
too; the series computed from it is a value of the 3-sphere, and its terms of degree one and two
are those of the value `1`. -/
theorem isValue_sphere_unknot {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsValue sphere (omegaSeries sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε)) ∧
      GradedCompletion.component (Space.degreePart ℂ) 1
          (omegaSeries sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε)) =
        GradedCompletion.component (Space.degreePart ℂ) 1 (1 : Space.Completed ℂ) ∧
      GradedCompletion.component (Space.degreePart ℂ) 2
          (omegaSeries sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε)) =
        GradedCompletion.component (Space.degreePart ℂ) 2 (1 : Space.Completed ℂ) := by
  refine ⟨isValue_omegaSeries _ _ _ _, ?_, ?_⟩
  · rw [(omegaSeries_unknot hε).1, GradedCompletion.component_one, if_neg (by norm_num)]
  · rw [(omegaSeries_unknot hε).2, GradedCompletion.component_one, if_neg (by norm_num)]

/-! ### The series of one presentation -/

/-- Property. A presentation gives one series. -/
theorem eq_of_viaPresentation (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (z z' : Space.Completed ℂ)
    (h : IsValue.ViaPresentation M L z) (h' : IsValue.ViaPresentation M L z') : z = z' := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  rfl

/-- Value. The series of the presentation of the 3-sphere by the unknot with framing `1` or `-1`
is `1` in all degrees, as that of the link without components: no term is left over after the
normalisation by the signature. -/
theorem eq_one_of_viaPresentation_unknot :
    ∀ (M : BordismB.ClosedOrientedManifold 3) (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ z : Space.Completed ℂ, IsValue.ViaPresentation M (omega.unknot ε) z → z = 1 := by
  rintro M ε hε z ⟨hL, hM, rfl⟩
  exact omegaSeries_unknot_eq_one M hε hL hM

/-- Value. The series of a presentation by the unknot with framing `f > 0`, a lens space
`L(f, 1)`, has the term `-(f - 1)(f - 2)/48 θ` of degree one. -/
theorem component_one_of_viaPresentation_unknot :
    ∀ (M : BordismB.ClosedOrientedManifold 3) (f : ℤ), 0 < f →
      ∀ z : Space.Completed ℂ, IsValue.ViaPresentation M (omega.unknot f) z →
        GradedCompletion.component (Space.degreePart ℂ) 1 z =
          (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Diagram.theta.cls ℂ := by
  rintro M f hf z ⟨hL, hM, rfl⟩
  exact component_one_omegaSeries_unknot M hf hL hM

/-- Value. The 3-sphere presented by the unknot with framing `1` or `-1` has the value `1`. -/
theorem isValue_one_of_isSurgery_unknot (M : BordismB.ClosedOrientedManifold 3) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hM : Kirby.IsSurgery (omega.unknot ε).toSphere M.carrier M.orientation) : IsValue M 1 :=
  ⟨1, omega.unknot ε, isMorse_omega_unknot ε, hM, omegaSeries_unknot_eq_one M hε _ hM⟩

/-! ### What every value has -/

/-- Property. Every value of the invariant begins with the empty graph: its term of degree zero
is `1`. -/
theorem component_zero_of_isValue :
    ∀ (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ),
      IsValue M z → GradedCompletion.component (Space.degreePart ℂ) 0 z = 1 := by
  rintro M z ⟨k, L, hL, hM, rfl⟩
  exact component_zero M L hL hM

/-- Property. Every value of the invariant is invertible in the completed algebra. -/
theorem isUnit_of_isValue (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ)
    (h : IsValue M z) : IsUnit z :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_of_isValue M z h)

/-- Property. Every value has rational coefficients: it is a series of trivalent graphs over the
rational numbers, read with complex coefficients. -/
theorem exists_rat_of_isValue :
    ∀ (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ), IsValue M z →
      ∃ q : Space.Completed ℚ, Space.Completed.baseChange (algebraMap ℚ ℂ) q = z := by
  rintro M z ⟨k, L, hL, hM, rfl⟩
  exact exists_baseChange_eq_omegaSeries M L hL hM

/-- Non-example. The zero series is a value of no manifold. -/
theorem not_isValue_zero (M : BordismB.ClosedOrientedManifold 3) : ¬ IsValue M 0 := by
  intro h
  have h0 := component_zero_of_isValue M 0 h
  rw [map_zero] at h0
  exact Space.TruncationSanity.one_ne_zero_test ℂ h0.symm

/-! ### Only results of surgery have a value -/

/-- Non-example. The empty 3-manifold has no value: it is not the result of surgery on a framed
link. -/
theorem not_isValue_empty :
    ∀ z : Space.Completed ℂ, ¬ IsValue (BordismB.ClosedOrientedManifold.empty 3) z := by
  rintro z ⟨k, L, hL, hM, -⟩
  exact Kirby.not_isSurgery_of_isEmpty hM

/-- Non-example. A closed oriented 3-manifold that is not connected, such as two 3-spheres, has
no value: the result of surgery on a framed link is connected. -/
theorem not_isValue_of_not_connectedSpace (M : BordismB.ClosedOrientedManifold 3)
    (h : ¬ ConnectedSpace M.carrier) (z : Space.Completed ℂ) : ¬ IsValue M z := by
  rintro ⟨k, L, hL, hM, -⟩
  exact h hM.connectedSpace

/-! ### The lens space `L(3, 1)` -/

/-- Value. There is a closed oriented 3-manifold obtained by surgery on the unknot with framing
`3`, and it has a value whose term of degree one is `-θ/24`, where `θ` is the theta graph. -/
theorem exists_isValue_unknot_three :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation ∧
        ∃ z : Space.Completed ℂ, IsValue M z ∧
          GradedCompletion.component (Space.degreePart ℂ) 1 z =
            (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ := by
  obtain ⟨M, hM, -, h1⟩ := exists_omegaSeries_unknot_three
  exact ⟨M, hM, _, isValue_omegaSeries M _ (isMorse_unknot 3) hM, h1⟩

/-- Value. A manifold obtained by surgery on the unknot with framing `3` is homeomorphic to the
lens space `L(3, 1)`, and the series computed from this presentation is a value of it other than
`1`, the value of the 3-sphere. -/
theorem isValue_lensSpace_three_ne_one (M : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation) :
    Nonempty (Manifold3.LensSpace 3 1 ≃ₜ M.carrier) ∧
      IsValue M (omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM) ∧
        omegaSeries M (omega.unknot 3) (isMorse_unknot 3) hM ≠ 1 :=
  ⟨nonempty_homeomorph_lensSpace M (f := 3) (by norm_num) hM,
    isValue_omegaSeries M _ _ hM, omegaSeries_unknot_three_ne_one M hM⟩

/-- Value. The manifolds obtained by surgery on the unknots with framings `3` and `-3`, the lens
space `L(3, 1)` and its mirror image, have values with the opposite terms `-θ/24` and `θ/24` of
degree one; these two values are different. -/
theorem exists_isValue_unknot_three_neg_three (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery (omega.unknot (-3)).toSphere M'.carrier M'.orientation) :
    ∃ z z' : Space.Completed ℂ, IsValue M z ∧ IsValue M' z' ∧
      GradedCompletion.component (Space.degreePart ℂ) 1 z =
        (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ ∧
      GradedCompletion.component (Space.degreePart ℂ) 1 z' =
        (1 / 24 : ℂ) • Diagram.theta.cls ℂ ∧ z ≠ z' :=
  ⟨_, _, isValue_omegaSeries M _ (isMorse_unknot 3) hM,
    isValue_omegaSeries M' _ (isMorse_unknot (-3)) hM', component_one_unknot_three M hM,
    component_one_unknot_neg_three M' hM', omegaSeries_unknot_three_ne_neg_three M M' hM hM'⟩

/-! ### Diffeomorphic manifolds -/

/-- Property. The values depend on the oriented manifold only up to orientation-preserving
diffeomorphism: a value of `M` is a value of every oriented manifold diffeomorphic to `M`. -/
theorem isValue_of_diffeomorphic (M M' : BordismB.ClosedOrientedManifold 3)
    (h : M.orientation.Diffeomorphic M'.orientation) (z : Space.Completed ℂ)
    (hz : IsValue M z) : IsValue M' z := by
  obtain ⟨k, L, hL, hM, rfl⟩ := hz
  exact ⟨k, L, hL, hM.of_diffeomorphic h, rfl⟩

/-- Property (Proposition 5.2 of the source). If the linking matrix of a presentation of `M` is
nondegenerate and the presentation gives the value `z`, then `M` with the opposite orientation
has a value whose term of degree `n` is `(-1) ^ n` times that of `z`. -/
theorem exists_isValue_neg :
    ∀ (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
      (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (z : Space.Completed ℂ),
      IsValue.ViaPresentation M L z → (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
      ∃ z' : Space.Completed ℂ, IsValue ⟨M.carrier, -M.orientation⟩ z' ∧
        ∀ n, GradedCompletion.component (Space.degreePart ℂ) n z' =
          (-1 : ℂ) ^ n • GradedCompletion.component (Space.degreePart ℂ) n z := by
  rintro M k L z ⟨hL, hM, rfl⟩ hdet
  have hL' : (mirrorFramed L).toLink.IsMorse := (Knot.Link.isMorse_mirror L.toLink).2 hL
  have hM' := isSurgery_mirror L hM
  exact ⟨_, isValue_omegaSeries ⟨M.carrier, -M.orientation⟩ (mirrorFramed L) hL' hM',
    component_omegaSeries_mirror M L hL hM hdet hL' hM'⟩

/-! ### The Morse position -/

/-- Property. The Morse position of a knot is a harmless choice: if surgery on a Morse framed
knot `L` gives `M`, then surgery on every isotopic Morse framed knot `L'` with the same framing
gives `M` too, and the series computed from `L'` is the one computed from `L`. -/
theorem omegaSeries_eq_of_isotopic_knot (M : BordismB.ClosedOrientedManifold 3)
    (L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (h : L.toLink.IsotopicB L'.toLink) (hf : L'.framing = L.framing) :
    ∃ hM' : Kirby.IsSurgery L'.toSphere M.carrier M.orientation,
      omegaSeries M L' hL' hM' = omegaSeries M L hL hM := by
  have hM' : Kirby.IsSurgery L'.toSphere M.carrier M.orientation := by
    obtain ⟨K', f'⟩ := L'
    obtain ⟨K, f⟩ := L
    obtain rfl : f' = f := hf
    exact isSurgery_of_isotopic (Knot.Link.isotopic_toSphere_iff.2 h) hM
  exact ⟨hM', (omegaSeries_knot_eq_of_isotopic hL hL' hM hM' h hf).symm⟩

/-- Property. The Morse position of a link is a harmless choice, for any number of components: a
series of a presentation is the series of every isotopic Morse link with the same framings. -/
theorem viaPresentation_of_isotopic (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hK' : K'.IsMorse)
    (h : K.IsotopicB K') (w : Fin k → ℤ) (z : Space.Completed ℂ)
    (hz : IsValue.ViaPresentation M
      (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) z) :
    IsValue.ViaPresentation M
      (⟨K', w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) z := by
  obtain ⟨hK, hM, rfl⟩ := hz
  have hM' : Kirby.IsSurgery (⟨K', w⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k).toSphere M.carrier M.orientation :=
    isSurgery_of_isotopic (Knot.Link.isotopic_toSphere_iff.2 h) hM
  refine ⟨hK', hM', GradedCompletion.ext fun n => ?_⟩
  rw [component_omegaSeries, component_omegaSeries,
    omega_eq_of_isotopic_of_isMorse n hK hK' h w]

/-! ### The orientation: the lens space `L(4, 1)` -/

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The lens space `L(4, 1)`, the orbit space of the 3-sphere of unit quaternions under the
subgroup `{1, i, -1, -i}`, with the orientation that comes from the 3-sphere. -/
def lensFour : BordismB.ClosedOrientedManifold 3 where
  carrier := SphereQuotient Quaternion.quarterSubgroup
  orientation := SphereQuotient.orientation Quaternion.quarterSubgroup

/-- Example. The unknot with framing `-4` is a surgery presentation of the lens space `L(4, 1)`
with the orientation that comes from the 3-sphere. -/
theorem isSurgery_unknot_neg_four :
    Kirby.IsSurgery (omega.unknot (-4)).toSphere lensFour.carrier lensFour.orientation :=
  isSurgery_of_isotopic greatCircle_isotopic_hump
    Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens

/-- Value. The lens space `L(4, 1)` has, from the unknot with framing `-4`, a value whose term of
degree one is `θ/8`. -/
theorem isValue_lensFour :
    IsValue lensFour (omegaSeries lensFour (omega.unknot (-4)) (isMorse_unknot (-4))
        isSurgery_unknot_neg_four) ∧
      GradedCompletion.component (Space.degreePart ℂ) 1
          (omegaSeries lensFour (omega.unknot (-4)) (isMorse_unknot (-4))
            isSurgery_unknot_neg_four) =
        (1 / 8 : ℂ) • Diagram.theta.cls ℂ := by
  refine ⟨isValue_omegaSeries _ _ _ _, ?_⟩
  rw [component_one_unknot_of_neg lensFour (-4) (by norm_num)]
  congr 1
  push_cast
  norm_num

/-- Property. A surgery presentation knows the orientation: a framed link on which surgery gives
the lens space `L(4, 1)` with the orientation that comes from the 3-sphere does not give it with
the opposite orientation. -/
theorem not_isSurgery_lensFour_neg {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (h : Kirby.IsSurgery L.toSphere lensFour.carrier lensFour.orientation) :
    ¬ Kirby.IsSurgery L.toSphere lensFour.carrier (-lensFour.orientation) := by
  intro h'
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- Non-example. The unknot with framing `4` gives no series for the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere: it presents the opposite orientation. -/
theorem not_viaPresentation_lens_unknot_four :
    ∀ z : Space.Completed ℂ, ¬ IsValue.ViaPresentation
      ({ carrier := SphereQuotient Quaternion.quarterSubgroup
         orientation := SphereQuotient.orientation Quaternion.quarterSubgroup } :
        BordismB.ClosedOrientedManifold 3) (omega.unknot 4) z := by
  rintro z ⟨-, hM, -⟩
  exact not_isSurgery_lensFour_neg _ hM isSurgery_unknot_four_lens_neg

/-- Property. The orientation on a chiral manifold: the values of the lens space `L(4, 1)` with
the orientation that comes from the 3-sphere are the series computed from the Morse framed links
on which surgery gives the lens space with this orientation and does not give it with the
opposite orientation. -/
theorem isValue_lensFour_iff (z : Space.Completed ℂ) :
    IsValue lensFour z ↔
      ∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
        (hL : L.toLink.IsMorse)
        (hM : Kirby.IsSurgery L.toSphere lensFour.carrier lensFour.orientation),
        ¬ Kirby.IsSurgery L.toSphere lensFour.carrier (-lensFour.orientation) ∧
          omegaSeries lensFour L hL hM = z := by
  constructor
  · rintro ⟨k, L, hL, hM, hz⟩
    exact ⟨k, L, hL, hM, not_isSurgery_lensFour_neg L hM, hz⟩
  · rintro ⟨k, L, hL, hM, -, hz⟩
    exact ⟨k, L, hL, hM, hz⟩

end Lens

end ZInvariantSanity

end LMO

end
