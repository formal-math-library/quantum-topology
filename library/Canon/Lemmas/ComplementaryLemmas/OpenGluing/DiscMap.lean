/-
Any two discs with two boundary points each are isomorphic.
-/
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.ConformalDisc
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Orientation
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Remaining
import Canon.Lemmas.FloerAnalysis.HS.TriangleDiscChart

/-!
# Isomorphisms of discs

A hole of a compact Riemann surface may bound a disc: its component is then a sphere, and there are
no other holes in that component.  By uniformisation such a disc is the closed unit disc, and the
automorphisms of the unit disc carry any two boundary points to any two others.

## Main results

* `exists_component`: the component of the hole, as a surface with one hole.
* `exists_standardMap`: the disc is the closed unit disc.
* `exists_discMap`: any two discs are isomorphic, with two boundary points prescribed.
-/

open Function Metric Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {n : ℕ}

/-- The component of a hole that bounds a disc, as a surface with one hole. -/
theorem exists_component {c : BoundaryCoordinates X n} {i : Fin n} (h : BoundsDisc c i) :
    ∃ (W : TopologicalSpace.Opens X) (c' : BoundaryCoordinates W 1), CompactSpace W ∧
      Surface.IsOfType W 0 0 0 ∧ Subtype.val '' c'.surface = piece c i ∧
      ∀ ζ, (c'.boundaryParam 0 ζ : X) = c.boundaryParam i ζ := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  let W : TopologicalSpace.Opens X := ⟨connectedComponent (c.point i), isOpen_connectedComponent⟩
  have hW : Nonempty W := ⟨⟨c.point i, mem_connectedComponent⟩⟩
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, (c.coord i).symm z ∈ W := fun z hz =>
    disc_subset_connectedComponent c i (mem_image_of_mem _ hz)
  let κ := (c.coord i).subtypeRestr hW
  have hκ : closedBall 0 1 ⊆ κ.target :=
    closedBall_subset_subtypeRestr hW (c.closedBall_subset i) hm
  have hsymm : ∀ z ∈ closedBall (0 : ℂ) 1, (κ.symm z : X) = (c.coord i).symm z := fun z hz =>
    (c.coord i).subtypeRestr_symm_apply hW (hκ hz)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  let c' : BoundaryCoordinates W 1 := {
    point := fun _ => κ.symm 0
    coord := fun _ => κ
    coord_mem := fun _ => mem_maximalAtlas_of_mdifferentiableOn <|
      ((contMDiffOn_of_mem_maximalAtlas (c.coord_mem i)).mdifferentiableOn (by simp)).comp
        (contMDiff_subtype_val.mdifferentiable one_ne_zero).mdifferentiableOn fun x hx => hx.2
    point_mem := fun _ => κ.map_target (hκ h0)
    coord_point := fun _ => κ.right_inv (hκ h0)
    closedBall_subset := fun _ => hκ
    pairwise_disjoint := fun j k hjk => absurd (Subsingleton.elim j k) hjk }
  refine ⟨W, c', isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact, ?_, ?_,
    fun ζ => hsymm _ (inv_mem_closedBall ζ)⟩
  · obtain ⟨g, hg, -⟩ := StableMappingClass.Moduli.exists_types_of_components X
    have h1 := (hg (ConnectedComponents.mk (c.point i))).of_homeomorph (Homeomorph.setCongr
      (t := connectedComponent (c.point i)) (ext fun x => ConnectedComponents.coe_eq_coe'))
    rwa [← (StableMappingClass.Moduli.PolygonModel.hasGenus_iff_of_isOfType h1).1 h.1] at h1
  · ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun j => ?_⟩
      rintro ⟨z, hz, hzx⟩
      have hz' := ball_subset_closedBall hz
      obtain rfl : j = i := h.2 j (by
        have h2 := disc_subset_connectedComponent c j ⟨z, hz', hzx⟩
        exact (connectedComponent_eq x.2).trans (connectedComponent_eq h2).symm ▸
          mem_connectedComponent)
      exact hx 0 ⟨z, hz, Subtype.ext ((hsymm z hz').trans hzx)⟩
    · rintro ⟨hx, hx'⟩
      refine ⟨⟨x, hx⟩, fun _ => ?_, rfl⟩
      rintro ⟨z, hz, hzx⟩
      exact hx' i ⟨z, hz, (hsymm z (ball_subset_closedBall hz)).symm.trans (congrArg _ hzx)⟩

section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {c : BoundaryCoordinates X 1} {c' : BoundaryCoordinates Y 1} {h : Prop} {Φ : X → Y} {Ψ : Y → X}

/-- An isomorphism of surfaces with one hole carries the boundary circle into the other one. -/
theorem PieceMap.exists_boundaryParam_eq (f : PieceMap h c.surface c'.surface Φ Ψ) (ζ : Circle) :
    ∃ ξ, Φ (c.boundaryParam 0 ζ) = c'.boundaryParam 0 ξ := by
  have hx := boundaryParam_mem_surface c 0 ζ
  obtain ⟨j, ξ, h⟩ := BorderedDisc.exists_boundaryParam_eq c' (f.bijOn.mapsTo hx) fun h => by
    have h1 := f.symm.mapsTo_interior h
    rw [f.invOn.1 hx] at h1
    exact BorderedDisc.boundaryParam_notMem_interior c 0 ζ h1
  exact ⟨ξ, Subsingleton.elim j 0 ▸ h.symm⟩

/-- An isomorphism of surfaces with one hole is a homeomorphism of the boundary circles. -/
theorem PieceMap.exists_boundaryMap (f : PieceMap h c.surface c'.surface Φ Ψ) :
    ∃ ψ : Circle ≃ₜ Circle, ∀ ζ, Φ (c.boundaryParam 0 ζ) = c'.boundaryParam 0 (ψ ζ) := by
  choose φ hφ using f.exists_boundaryParam_eq
  choose φ' hφ' using f.symm.exists_boundaryParam_eq
  have hc : Continuous φ := by
    have he := (continuous_boundaryParam c' 0).isClosedEmbedding fun ζ ξ h =>
      (BorderedDisc.eq_of_boundaryParam_eq c' h).2
    exact he.isInducing.continuous_iff.2 ((f.continuousOn.comp_continuous
      (continuous_boundaryParam c 0) (boundaryParam_mem_surface c 0)).congr hφ)
  have hb : Bijective φ := by
    refine bijective_iff_has_inverse.2 ⟨φ', fun ζ => ?_, fun ζ => ?_⟩
    · refine (BorderedDisc.eq_of_boundaryParam_eq c (i := 0) (j := 0) ?_).2
      rw [← hφ', ← hφ, f.invOn.1 (boundaryParam_mem_surface c 0 ζ)]
    · refine (BorderedDisc.eq_of_boundaryParam_eq c' (i := 0) (j := 0) ?_).2
      rw [← hφ, ← hφ', f.invOn.2 (boundaryParam_mem_surface c' 0 ζ)]
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hc, hb⟩).homeomorph, hφ⟩

end

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The closed disc has an automorphism that carries `-i` and `i` to two given boundary points. -/
theorem exists_discAutomorphism {p q : Circle} (hpq : p ≠ q) :
    ∃ Φ Ψ : OnePoint ℂ → OnePoint ℂ,
      PieceMap True DiscSurface.coords.surface DiscSurface.coords.surface Φ Ψ ∧
      Φ (-Complex.I : ℂ) = (p : ℂ) ∧ Φ Complex.I = (q : ℂ) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective p
  have hb : Circle.exp (a + Circle.angleDiff p q) = q := by
    rw [Circle.exp_add, ha, mul_comm, Circle.exp_angleDiff_mul]
  have h0 := Circle.angleDiff_pos hpq
  have h1 := Circle.angleDiff_lt_two_pi p q
  obtain ⟨f, g, hf, hg, hd, -, hfm, hgm, -, -, hgf, hfg, hp, hq, -⟩ :=
    FloerAnalysis.exists_triangleAutomorphism (lt_add_of_pos_right a h0)
      (θ₂ := a + (Circle.angleDiff p q + 2 * Real.pi) / 2) (by linarith) (by linarith)
  have hmaps {k : ℂ → ℂ} (hk : MapsTo k (closedBall 0 1) (closedBall 0 1)) :
      MapsTo (OnePoint.map k) DiscSurface.coords.surface DiscSurface.coords.surface := by
    rw [DiscSurface.surface_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨k z, hk hz, rfl⟩
  have hinv : InvOn (OnePoint.map g) (OnePoint.map f) DiscSurface.coords.surface
      DiscSurface.coords.surface := by
    rw [DiscSurface.surface_eq]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact congrArg _ (hgf z hz)
    · rintro _ ⟨z, hz, rfl⟩
      exact congrArg _ (hfg z hz)
  refine ⟨_, _, ⟨hinv.bijOn (hmaps hfm) (hmaps hgm), hinv,
    DiscSurface.surface_eq ▸ DiscSurface.continuousOn_map hf,
    DiscSurface.surface_eq ▸ DiscSurface.continuousOn_map hg, fun _ =>
    DiscSurface.interior_surface ▸ DiscSurface.mdifferentiableOn_map isOpen_ball hd⟩, ?_, ?_⟩
  · exact congrArg _ (hp.trans (congrArg Subtype.val ha))
  · exact congrArg _ (hq.trans (congrArg Subtype.val hb))

/-- A disc in a surface is the closed unit disc, with two boundary points prescribed. -/
theorem exists_standardMap {c : BoundaryCoordinates X n} {i : Fin n} (h : BoundsDisc c i)
    {p q : Circle} (hpq : p ≠ q) : ∃ (Φ : OnePoint ℂ → X) (Ψ : X → OnePoint ℂ)
      (ψ : Circle ≃ₜ Circle), PieceMap True DiscSurface.coords.surface (piece c i) Φ Ψ ∧
      (∀ ζ, Φ (DiscSurface.coords.boundaryParam 0 ζ) = c.boundaryParam i (ψ ζ)) ∧
      Φ (-Complex.I : ℂ) = c.boundaryParam i p ∧ Φ Complex.I = c.boundaryParam i q := by
  obtain ⟨W, c', hWc, hW, hs, hb⟩ := exists_component h
  obtain ⟨Φ₀, hb₀, hc₀, hd₀⟩ := BorderedDisc.exists_conformal hW rfl c'
  have hK : IsCompact DiscSurface.coords.surface :=
    DiscSurface.surface_eq ▸ (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have f₀ : PieceMap True DiscSurface.coords.surface c'.surface Φ₀ (invFunOn Φ₀ _) :=
    ⟨hb₀, hb₀.invOn_invFunOn, hc₀, hb₀.image_eq ▸ Jordan.continuousOn_invFunOn hK hc₀ hb₀.injOn,
      fun _ => hd₀⟩
  obtain ⟨ψ₀, hψ₀⟩ := f₀.exists_boundaryMap
  obtain ⟨M, M', m, hp, hq⟩ := exists_discAutomorphism (ψ₀.symm.injective.ne hpq)
  obtain ⟨ψ, hψ⟩ := (f₀.comp m).exists_boundaryMap
  have : Nonempty W := ⟨Φ₀ (Complex.I : ℂ)⟩
  have hval := PieceMap.of_isOpenEmbedding (h := True)
    (contMDiff_subtype_val.mdifferentiable one_ne_zero) W.2.isOpenEmbedding_subtypeVal c'.surface
  have key : ∀ ζ : Circle, (Φ₀ (ζ : ℂ) : X) = c.boundaryParam i (ψ₀ ζ) := fun ζ => by
    rw [← DiscSurface.boundaryParam_eq 0 ζ, hψ₀, hb]
  refine ⟨_, _, ψ, hs ▸ hval.comp (f₀.comp m), fun ζ => ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val (hψ ζ)).trans (hb _)
  · exact (congrArg (fun z => (Φ₀ z : X)) hp).trans ((key _).trans (by rw [ψ₀.apply_symm_apply]))
  · exact (congrArg (fun z => (Φ₀ z : X)) hq).trans ((key _).trans (by rw [ψ₀.apply_symm_apply]))

/-- **Any two discs are isomorphic**, with two boundary points prescribed. -/
theorem exists_discMap {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [CompactSpace Y] {m : ℕ} {c : BoundaryCoordinates X n} {c' : BoundaryCoordinates Y m}
    {i : Fin n} {i' : Fin m} (h : BoundsDisc c i) (h' : BoundsDisc c' i') {p q p' q' : Circle}
    (hpq : p ≠ q) (hpq' : p' ≠ q') :
    ∃ (Φ : X → Y) (Ψ : Y → X) (ψ : Circle ≃ₜ Circle), IsIncreasing ψ ∧
      PieceMap True (piece c i) (piece c' i') Φ Ψ ∧
      (∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ ζ)) ∧ ψ p = p' ∧ ψ q = q' := by
  obtain ⟨Φ₁, Ψ₁, ψ₁, f₁, hb₁, hp₁, hq₁⟩ := exists_standardMap h hpq
  obtain ⟨Φ₂, Ψ₂, ψ₂, f₂, hb₂, hp₂, hq₂⟩ := exists_standardMap h' hpq'
  have hb : ∀ ζ, (Φ₂ ∘ Ψ₁) (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ₁.symm.trans ψ₂ ζ) :=
    fun ζ => by
      obtain ⟨ζ, rfl⟩ := ψ₁.surjective ζ
      rw [← hb₁, comp_apply, f₁.invOn.1 (boundaryParam_mem_surface _ _ _), hb₂]
      simp
  have hx {x : ℂ} (hx : ‖x‖ ≤ 1) : Ψ₁ (Φ₁ x) = x := f₁.invOn.1 <| by
    rw [DiscSurface.surface_eq]
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx)
  have hf := f₂.comp f₁.symm
  refine ⟨_, _, _, isIncreasing_of_pieceMap hf hb, hf, hb, ?_, ?_⟩
  · refine (BorderedDisc.eq_of_boundaryParam_eq c' (i := i') (j := i') ?_).2
    rw [← hb, ← hp₁, comp_apply, hx (by simp), hp₂]
  · refine (BorderedDisc.eq_of_boundaryParam_eq c' (i := i') (j := i') ?_).2
    rw [← hb, ← hq₁, comp_apply, hx (by simp), hq₂]

end ComplementaryLemmas.GluingStage
