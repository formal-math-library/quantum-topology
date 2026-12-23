import Canon.Export.CGP.SpherePresentation
import Canon.Kirby.FennRourke.Sanity
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Export.CGP.HopfBlowDown
import Canon.Lemmas.Export.CGP.IsotopyStepWitness
import Canon.Lemmas.Export.CGP.PresentationHomology
import Canon.Lemmas.Export.CGP.SphereGluing.Twist
import Canon.Lemmas.Export.CGP.SpherePresentationWitness
import Canon.Lemmas.Export.CGP.SphereSwapIsotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold3.TrivialSurgery

/-!
# Tests for surgery presentations of the 3-sphere and their steps

* Presentations of manifolds: every framed link has one, a manifold has one exactly when it is
  such a surgery, the empty manifold has none.  The first homology has the order given by the
  linking matrix, so links with framings `±1` and linking numbers `0` present integral homology
  spheres; what a trefoil presents is presented by two unknots.
* Presentations of the sphere: the empty link with the identity or another orientation-preserving identification,
  and the great circle framed `1` or `-1` with the opposite full twist; with no component the
  gluing is injective and preserves orientation, with a component it is not the identity; the
  link, forgetting the gluing, presents the sphere by oriented Dehn surgery.
* Isotopy steps: reflexive; they keep the number of components and can change the identification
  by an isotopy, but not by a map that moves the link; every isotopy is followed by a step, which
  can lead from a circle to a disjoint one.
* Unit-circle steps: the circle framed `±1` with the twist is one step from the empty link with the
  identity, in either order, and none from the empty link with another identification that moves
  the circle; a Hopf link of linking number `-1` blows down with the framing lowered by the square;
  a step changes the number of components by one and is a Fenn–Rourke move of links.
-/

noncomputable section

namespace Export.SpherePresentationTest

open Metric Set
open scoped Manifold ContDiff

/-- The empty link with the identity and, for `ε = ±1`, the great circle framed `ε` with `-ε`
full twists are presentations. -/
theorem exists_presentations : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    (∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ Tb
        (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-ε))) ∧
      (∃ P : SpherePresentation, P.components = 1 ∧ (∀ i, P.link.framing i = ε) ∧
        P.glue = Kirby.fullTwistSphere (-ε)) ∧
      ∃ P : SpherePresentation, P.components = 0 ∧ P.glue = id := by
  intro ε hε
  have h : ∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ Tb
      (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-ε)) :=
    ⟨Knot.SphereTube.tube ε, fun i => by
      rw [Subsingleton.elim i 0]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube ε,
      Export.SphereGluing.isSurgeryMap_circleTwist hε⟩
  exact ⟨h, ⟨⟨1, _, _, h⟩, rfl, fun _ => rfl, rfl⟩, ⟨emptyPresentation, rfl, rfl⟩⟩

/-- The sphere has different presentations. -/
theorem nontrivial_spherePresentation : Nontrivial SpherePresentation :=
  ⟨emptyPresentation, unknotPresentation,
    fun h => absurd (congrArg SurgeryPresentation.components h) (show (0 : ℕ) ≠ 1 by omega)⟩

/-- Every framed link of the 3-sphere presents some oriented 3-manifold, and has a presentation
of it. -/
theorem exists_surgeryPresentation {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (P : SurgeryPresentation o),
      P.components = n ∧ HEq P.link L := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime
    (p := (0 : Fin n → ℤ)) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨o, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T 0 1 o).1 hs
  exact ⟨_, inferInstance, inferInstance, inferInstance, o, ⟨n, L, g, T, hlk, hg⟩, rfl,
    HEq.rfl⟩

/-- A manifold has a presentation by a link with given framings exactly when it is the result of
oriented Dehn surgery along such a tube of that link. -/
theorem exists_presentation_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (∃ P : SurgeryPresentation o, P.components = n ∧ HEq P.link L) ↔
      ∃ Tb : Knot.Tube L.toLink,
        (∀ i, (Tb.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) Tb 0 1 o := by
  constructor
  · rintro ⟨⟨m, L', g, Tb, h⟩, (rfl : m = n), hL⟩
    obtain rfl : L' = L := eq_of_heq hL
    exact ⟨Tb, h.1, h.2.isOrientedDehnSurgery⟩
  · rintro ⟨Tb, hlk, h⟩
    obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ Tb 0 1 o).1 h
    exact ⟨⟨n, L, g, Tb, hlk, hg⟩, rfl, HEq.rfl⟩

/-- The first homology of a presented manifold has as many elements as the absolute value of the
determinant of the linking matrix says, `0` standing for infinitely many. -/
theorem firstHomologyOrder_eq_det : ∀ (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (P : SurgeryPresentation o),
    Manifold3.firstHomologyOrder M =
      (P.link.toLink.linkingMatrix P.link.framing).det.natAbs :=
  fun _ _ _ _ _ P => P.firstHomologyOrder_eq

/-- A link with framings `±1` and linking numbers `0` presents an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isAdmissible {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (P : SurgeryPresentation o)
    (hP : DehnSurgery.IsAdmissible P.link) : Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  P.isIntegralHomologySphere hP

/-- A manifold presented by the trefoil with framing `a + 4` is presented by two unknots too: the
great circle framed `-1` and its parallel that winds twice around it, framed `a`. -/
theorem exists_presentation_of_trefoil {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (a : ℤ) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (h : ∃ Tb, IsSurgeryAlong ⟨Knot.torusKnot 2 3 (by decide), fun _ => a + 4⟩ Tb o g) :
    ∃ P : SurgeryPresentation o, P.components = 2 ∧
      HEq P.link (⟨(Knot.SphereTube.tube 2).corePair 0, ![-1, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  have h' := Kirby.isFennRourkeBlowDown_corePair_tube 2 a (-1) (Or.inr rfl)
  refine SurgeryPresentation.exists_of_isFennRourkeBlowDown ⟨1, _, g, h⟩ ?_
  convert h' using 2
  · rfl
  · funext i
    fin_cases i
    norm_num

/-- The empty manifold has no presentation. -/
theorem isEmpty_surgeryPresentation {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (o : Manifold.Orientation (𝓡 3) M) : IsEmpty (SurgeryPresentation o) :=
  ⟨fun P => isEmptyElim (P.glue ⟨EuclideanSpace.single 0 1, by simp⟩)⟩

/-- With no component the gluing is injective. -/
theorem glue_injective_of_components_zero :
    ∀ P : SpherePresentation, P.components = 0 → Function.Injective P.glue := by
  rintro ⟨n, L, g, Tb, h⟩ (rfl : n = 0)
  obtain ⟨φ, hφ, -⟩ := (Manifold3.isSurgeryMap_fin_zero_iff _ _ _ _ _ _).1 h.2
  intro x y e
  exact φ.injective ((hφ x).trans (e.trans (hφ y).symm))

/-- With no component the gluing is an orientation-preserving map of the sphere to itself with
its orientation as the boundary of the ball. -/
theorem glue_preserves_of_components_zero :
    ∀ P : SpherePresentation, P.components = 0 →
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) P.glue := by
  rintro ⟨n, L, g, Tb, h⟩ (rfl : n = 0)
  obtain ⟨φ, -, -, hp⟩ := (Manifold3.isSurgeryMap_fin_zero_iff _ _ _ _ _ _).1 h.2
  exact hp

/-- Only the empty link is glued by the identity. -/
theorem components_eq_zero_of_glue_eq_id :
    ∀ P : SpherePresentation, P.glue = id → P.components = 0 := by
  rintro ⟨n, L, g, Tb, h⟩ (rfl : g = id)
  by_contra hn
  exact Manifold3.not_isSurgeryMap_id_zero_one _ _ Tb ⟨0, Nat.pos_of_ne_zero hn⟩ h.2

/-- The link of a presentation presents the sphere by oriented Dehn surgery. -/
theorem exists_isOrientedDehnSurgery (P : SpherePresentation) :
    ∃ Tb : Knot.Tube P.link.toLink, Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      Tb 0 1 (Manifold.sphereOrientation 3) :=
  let ⟨Tb, h⟩ := P.exists_isSurgeryAlong
  ⟨Tb, h.2.isOrientedDehnSurgery⟩

/-- An isotopy step goes from every presentation to itself and keeps the number of components. -/
theorem isIsotopyStep_refl_and_components (A B : SpherePresentation) :
    A.IsIsotopyStep A ∧ (A.IsIsotopyStep B → A.components = B.components) :=
  ⟨A.isIsotopyStep_refl, fun h => h.components_eq⟩

/-- On the empty link the exchange of the two pairs of coordinates and the identity are
identifications one isotopy step apart. -/
theorem isIsotopyStep_swap :
    (∃ Tb, IsSurgeryAlong ⟨CGP.emptyLink, finZeroElim⟩ Tb (Manifold.sphereOrientation 3)
        Kirby.swapDiffeomorph) ∧
      ∀ (hA : ∃ Tb, IsSurgeryAlong ⟨CGP.emptyLink, finZeroElim⟩ Tb
          (Manifold.sphereOrientation 3) Kirby.swapDiffeomorph)
        (hB : ∃ Tb, IsSurgeryAlong ⟨CGP.emptyLink, finZeroElim⟩ Tb
          (Manifold.sphereOrientation 3) id),
        SpherePresentation.IsIsotopyStep ⟨0, _, _, hA⟩ ⟨0, _, _, hB⟩ :=
  ⟨⟨CGP.emptyTube, fun i => i.elim0, CGP.isSurgeryMap_id_emptyTube.comp_diffeomorph
      Kirby.swapDiffeomorph Kirby.preserves_swapDiffeomorph⟩,
    fun _ _ => ⟨swapIsotopy, Equiv.refl _, contMDiff_differenceRot, swapIsotopy_zero,
      fun i => i.elim0, fun i => i.elim0, fun x _ => swapIsotopy_one x⟩⟩

/-- Every isotopy is followed by a step: some presentation of the moved link is glued as the first
one was before the isotopy. -/
theorem exists_isIsotopyStep_moved : ∀ (A : SpherePresentation)
    (Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2) →
      (∀ x, Φ 0 x = x) →
      ∃ B : SpherePresentation, A.IsIsotopyStep B ∧ B.glue ∘ Φ 1 = A.glue ∧
        ∀ x, Φ 1 x ∈ B.link.toLink.complement ↔ x ∈ A.link.toLink.complement := by
  intro A Φ hΦ h0
  have h1 := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family Φ hΦ
    (Diffeomorph.ext h0) 1
  refine ⟨A.moved (Φ 1) h1, A.isIsotopyStep_moved hΦ h0 h1,
    funext fun x => congrArg A.glue ((Φ 1).symm_apply_apply x), fun x => ?_⟩
  rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
  exact forall₂_congr fun i t => (Φ 1).injective.ne_iff

/-- An isotopy step leads from a circle framed `1` to a circle that is disjoint from it. -/
theorem exists_isIsotopyStep_disjoint :
    ∃ A B : SpherePresentation, A.IsIsotopyStep B ∧ A.components = 1 ∧
      (∀ i, A.link.framing i = 1) ∧ ∀ i j s t, A.link.toLink i s ≠ B.link.toLink j t :=
  SpherePresentation.exists_isIsotopyStep_disjoint (Or.inl rfl)

/-- A point of the sphere lies off the great circle exactly when its last two coordinates are
not both zero. -/
theorem mem_complement_greatCircle_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Knot.SphereTube.greatCircle.complement ↔
      ¬ ((x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0) := by
  constructor
  · intro hx h
    refine Manifold3.UnknotSurgery.wCoord_ne_zero ⟨x, hx⟩ ?_
    exact Complex.ext h.1 h.2
  · intro h
    rw [Knot.Link.mem_complement]
    intro i t e
    have e2 := Knot.SphereTube.coe_greatCircle i t
    rw [e] at e2
    exact h ⟨by rw [e2]; simp, by rw [e2]; simp⟩

/-- No bijection that keeps the great circle makes the twist after it agree with the exchange
after the twist. -/
theorem not_twist_swap (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ε : ℤ)
    (hC : Φ '' range (Knot.SphereTube.greatCircle 0) = range (Knot.SphereTube.greatCircle 0))
    (h : ∀ x ∈ Knot.SphereTube.greatCircle.complement,
      Kirby.swapDiffeomorph (Kirby.fullTwistSphere (-ε) (Φ x)) = Kirby.fullTwistSphere (-ε) x) :
    False := by
  let p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 2 1, by simp⟩
  let q := Kirby.fullTwistSphere ε p
  have hq : q ∈ Knot.SphereTube.greatCircle.complement := by
    rw [mem_complement_greatCircle_iff]
    simp [q, p, Kirby.fullTwistSphere, Kirby.fullTwist]
  let x := Φ.symm q
  have hx : x ∈ Knot.SphereTube.greatCircle.complement := by
    rw [Knot.Link.mem_complement] at hq ⊢
    intro i t e
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨t', ht'⟩ := hC.le ⟨x, ⟨t, e⟩, rfl⟩
    exact hq 0 t' (ht'.trans (Φ.apply_symm_apply q))
  have e := h x hx
  rw [Φ.apply_symm_apply, Kirby.fullTwistSphere_fullTwistSphere, neg_add_cancel] at e
  refine (mem_complement_greatCircle_iff x).1 hx ?_
  have e' := congrArg Subtype.val e
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e'
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e'
  simp [p, Kirby.fullTwistSphere, Kirby.fullTwist, Kirby.swapDiffeomorph, Manifold.sphereEquiv,
    Manifold.swapPairs_apply] at h2 h3
  exact ⟨h2.symm, h3.symm⟩

/-- An isotopy step respects the identifications: from the circle with the twist none goes to
the circle with the twist followed by the exchange. -/
theorem not_isIsotopyStep_swap :
    (∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ Tb
        (Manifold.sphereOrientation 3)
        (fun x => Kirby.swapDiffeomorph (Kirby.fullTwistSphere (-1) x))) ∧
      ∀ (hA : ∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ Tb
          (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-1)))
        (hB : ∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ Tb
          (Manifold.sphereOrientation 3)
          (fun x => Kirby.swapDiffeomorph (Kirby.fullTwistSphere (-1) x))),
        ¬ SpherePresentation.IsIsotopyStep ⟨1, _, _, hA⟩ ⟨1, _, _, hB⟩ := by
  obtain ⟨⟨Tb, h⟩, -⟩ := exists_presentations 1 (Or.inl rfl)
  refine ⟨⟨Tb, h.1, h.2.comp_diffeomorph Kirby.swapDiffeomorph Kirby.preserves_swapDiffeomorph⟩,
    fun _ _ ⟨Φ, e, _, _, hC, _, hglue⟩ => not_twist_swap (Φ 1).toEquiv 1 ?_ hglue⟩
  have h0 := hC (0 : Fin 1)
  rwa [show e (0 : Fin 1) = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _] at h0

/-- The circle framed `±1` with the twist is one unit-circle step from the empty link with the
identity, in either order. -/
theorem isUnitCircleStep_circle : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    ∀ (hA : ∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ Tb
        (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-ε)))
      (hB : ∃ Tb, IsSurgeryAlong ⟨CGP.emptyLink, finZeroElim⟩ Tb
        (Manifold.sphereOrientation 3) id),
      SpherePresentation.IsUnitCircleStep ⟨1, _, _, hA⟩ ⟨0, _, _, hB⟩ ∧
        SpherePresentation.IsUnitCircleStep ⟨0, _, _, hB⟩ ⟨1, _, _, hA⟩ := by
  intro ε hε hA hB
  have h : SpherePresentation.IsBlowDownStep ⟨1, _, _, hA⟩ ⟨0, _, _, hB⟩ := by
    refine ⟨(0 : Fin 1), ⟨finZeroElim, fun i => i.elim0⟩, Diffeomorph.refl _ _ _, ?_, hε,
      Manifold.Orientation.Preserves.id _, fun t => Knot.SphereTube.coe_greatCircle 0 t,
      fun i => i.elim0, fun x _ y hy => Subtype.ext hy⟩
    ext i
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd (Subsingleton.elim (α := Fin 1) i 0) h⟩
  exact ⟨Or.inl h, Or.inr h⟩

/-- A unit-circle step respects the identifications. -/
theorem not_isUnitCircleStep_swap :
    ∀ (hA : ∃ Tb, IsSurgeryAlong ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ Tb
        (Manifold.sphereOrientation 3) (Kirby.fullTwistSphere (-1)))
      (hB : ∃ Tb, IsSurgeryAlong ⟨CGP.emptyLink, finZeroElim⟩ Tb
        (Manifold.sphereOrientation 3) Kirby.swapDiffeomorph),
      ¬ SpherePresentation.IsUnitCircleStep ⟨1, _, _, hA⟩ ⟨0, _, _, hB⟩ := by
  rintro hA hB (⟨k, ι, ψ, -, -, -, hψ, -, hglue⟩ | ⟨k, -⟩)
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hψ' : ∀ t, ψ (Knot.SphereTube.greatCircle 0 t) = Knot.SphereTube.greatCircle 0 t :=
      fun t => Subtype.ext ((hψ t).trans (Knot.SphereTube.coe_greatCircle 0 t).symm)
    refine not_twist_swap ψ.toEquiv 1 ?_ (fun x hx => hglue x hx _ rfl)
    rw [← range_comp]
    exact congrArg range (funext hψ')
  · exact Fin.elim0 k

/-- Blowing down the first circle of the Hopf link with linking number `-1`, framed `1, 0`, leaves
the second circle framed `-1`. -/
theorem isUnitCircleStep_reversedHopf :
    ((∃ Tb, IsSurgeryAlong reversedHopf Tb (Manifold.sphereOrientation 3)
        (fun y => Kirby.fullTwistSphere 1 (toFirstCircle (Kirby.fullTwistSphere (-1) y)))) ∧
      ∃ Tb, IsSurgeryAlong reversedCircle Tb (Manifold.sphereOrientation 3)
        (fun y => Kirby.fullTwistSphere 1 (toFirstCircle y))) ∧
      ∀ (hA : ∃ Tb, IsSurgeryAlong reversedHopf Tb (Manifold.sphereOrientation 3)
          (fun y => Kirby.fullTwistSphere 1 (toFirstCircle (Kirby.fullTwistSphere (-1) y))))
        (hB : ∃ Tb, IsSurgeryAlong reversedCircle Tb (Manifold.sphereOrientation 3)
          (fun y => Kirby.fullTwistSphere 1 (toFirstCircle y))),
        SpherePresentation.IsUnitCircleStep ⟨2, _, _, hA⟩ ⟨1, _, _, hB⟩ := by
  refine ⟨⟨exists_isSurgeryAlong_reversedHopf, exists_isSurgeryAlong_reversedCircle⟩,
    fun _ _ => Or.inl ⟨(0 : Fin 2), Kirby.finOneEmbedding 1, Diffeomorph.refl _ _ _,
      Kirby.range_finOneEmbedding (by decide), Or.inl rfl, Manifold.Orientation.Preserves.id _,
      fun t => (coe_reversedHopf t).1, fun i => ⟨fun t => ?_, ?_⟩, fun x _ y hy => ?_⟩⟩
  · show (reversedHopf.toLink 1 t : EuclideanSpace ℝ (Fin 4)) =
      Kirby.fullTwist (-1) (reversedHopf.toLink 1 t : EuclideanSpace ℝ (Fin 4))
    rw [(coe_reversedHopf t).2]
    exact (Kirby.fullTwist_of_eq_zero _ (by simp) (by simp)).symm
  · show (-1 : ℤ) = 0 - 1 * reversedHopf.toLink.sphereLinkingNumber 1 0 ^ 2
    rw [sphereLinkingNumber_reversedHopf]
    norm_num
  · obtain rfl : y = Kirby.fullTwistSphere (-1) x := Subtype.ext hy
    rfl

/-- A unit-circle step changes the number of components by one. -/
theorem components_of_isUnitCircleStep (A B : SpherePresentation) (h : A.IsUnitCircleStep B) :
    A.components = B.components + 1 ∨ B.components = A.components + 1 :=
  h.components_eq

/-- A unit-circle step of presentations is a Fenn–Rourke move of their framed links. -/
theorem isFennRourkeMove_of_isUnitCircleStep (A B : SpherePresentation)
    (h : A.IsUnitCircleStep B) : Kirby.IsFennRourkeMove A.link B.link :=
  h.imp (fun ⟨k, ι, ψ, h1, h2, h3, h4, h5, _⟩ => ⟨k, ι, ψ, h1, h2, h3, h4, h5⟩)
    (fun ⟨k, ι, ψ, h1, h2, h3, h4, h5, _⟩ => ⟨k, ι, ψ, h1, h2, h3, h4, h5⟩)

end Export.SpherePresentationTest

end
