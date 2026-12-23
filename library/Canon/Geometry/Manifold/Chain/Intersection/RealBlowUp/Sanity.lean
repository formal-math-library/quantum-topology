import Canon.Geometry.Manifold.Chain.Intersection.RealBlowUp
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Inward
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.PolarTransition
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SphereBundle
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Filter
open scoped Manifold ContDiff Topology Bundle

namespace Manifold.ChainIntersectionSanity

abbrev X0 : Type := EuclideanSpace ℝ (Fin 0)

local instance : ChartedSpace ℝ Empty := ChartedSpace.empty ℝ Empty

def pointInR : X0 → ℝ := fun _ ↦ 0

noncomputable def blowUpEmpty :=
  ({ carrier := ℝ
     blowDown := id
     contMDiff_blowDown := contMDiff_id
     bijOn_blowDown := Set.bijOn_id _
     isLocalDiffeomorphAt := fun b _ ↦ (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph b
     isSmoothEmbedding :=
       ⟨⟨PUnit, inferInstance, inferInstance, fun e ↦ e.elim⟩, .of_subsingleton _⟩
     boundary_eq := by simp [range_eq_empty]
     sphereEquiv := @Homeomorph.empty _ _ _ _ ⟨fun b ↦ by obtain ⟨e, -⟩ := b.2; exact e.elim⟩
       ⟨fun s ↦ s.1.elim⟩
     blowDown_eq := fun b ↦ by obtain ⟨e, -⟩ := b.2; exact e.elim
     mfderiv_inward := fun b ↦ by obtain ⟨e, -⟩ := b.2; exact e.elim
     exists_polarCoordinates := fun b ↦ by obtain ⟨e, -⟩ := b.2; exact e.elim } :
    RealBlowUp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Empty.elim : Empty → ℝ))

theorem exists_realBlowUp_empty :
    ∃ B : RealBlowUp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Empty.elim : Empty → ℝ), B.carrier = ℝ :=
  ⟨blowUpEmpty, rfl⟩

/-- Blowing up the empty submanifold of the line changes nothing: the blow-down map is a
diffeomorphism. -/
theorem exists_diffeomorph_blowDown_empty
    (B : RealBlowUp.{0} 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Empty.elim : Empty → ℝ)) :
    ∃ f : B.carrier ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, ⇑f = B.blowDown := by
  have hr : range (Empty.elim : Empty → ℝ) = ∅ := range_eq_empty _
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ B.blowDown := fun b ↦
    B.isLocalDiffeomorphAt b (by rw [hr]; exact notMem_empty _)
  have hb := B.bijOn_blowDown
  rw [hr, compl_empty, preimage_univ, bijOn_univ] at hb
  exact ⟨hl.diffeomorphOfBijective hb, rfl⟩

theorem isEmpty_realBlowUp_point_boundaryless :
    IsEmpty (RealBlowUp 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, X0) pointInR) := by
  refine ⟨fun B ↦ ?_⟩
  have hq : ((quotientNormalBundle 𝓘(ℝ, X0) 𝓘(ℝ, ℝ) pointInR).1 0).mkQ
      (show TangentSpace 𝓘(ℝ, ℝ) (pointInR 0) from (1 : ℝ)) ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro h
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 h
    have hw0 : w = 0 := PiLp.ext fun j ↦ j.elim0
    subst hw0
    exact one_ne_zero (α := ℝ) (hw.symm.trans (map_zero _))
  let b := B.sphereEquiv.symm ⟨0, rayOfNeZero ℝ _ hq⟩
  have hb : b.1 ∈ 𝓘(ℝ, ℝ).boundary B.carrier := by
    rw [B.boundary_eq]
    exact Or.inl b.2
  exact IsEmpty.false (⟨b.1, hb⟩ : 𝓘(ℝ, ℝ).boundary B.carrier)

/-- The map of two points to one point is no submanifold, so it has no blow-up. -/
theorem isEmpty_realBlowUp_twoPoints : IsEmpty (RealBlowUp.{0} 𝓘(ℝ, X0) 𝓘(ℝ, X0) 𝓘(ℝ, X0)
    fun _ : X0 ⊕ X0 ↦ (0 : X0)) :=
  ⟨fun B ↦ Sum.inl_ne_inr (a := (0 : X0)) (b := (0 : X0))
    (B.isSmoothEmbedding.isEmbedding.injective rfl)⟩

end Manifold.ChainIntersectionSanity

noncomputable section

open Metric Module ComplementaryLemmas ComplementaryLemmas.RealBlowUp

namespace Manifold.RealBlowUpSanity

section Example

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) (Y : Type*) [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold K ∞ Y] (k : ℕ)

/-- The real blow-up of `Y × ℝᵏ⁺¹` along `Y × 0`. -/
def model : RealBlowUp (normalModel K (k + 1)) (polarModel K k) K
    (zeroSection (Y := Y) (k + 1)) where
  carrier := Y × EuclideanHalfSpace 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  blowDown := polar
  contMDiff_blowDown := contMDiff_polar K
  bijOn_blowDown := by
    rw [compl_range_zeroSection]
    exact bijOn_polar
  isLocalDiffeomorphAt b hb := isLocalDiffeomorphAt_polar K fun h =>
    hb (polar_mem_range_iff.2 (polar_snd_eq_zero_iff.1 h))
  isSmoothEmbedding := isSmoothEmbedding_zeroSection K
  boundary_eq := boundary_eq_preimage (fun _ hb ↦
    isBoundaryPoint_of_halfLineCoord_eq_zero K (polar_mem_range_iff.1 hb)) fun _ hb ↦
      isLocalDiffeomorphAt_polar K fun h ↦ hb (polar_mem_range_iff.2 (polar_snd_eq_zero_iff.1 h))
  sphereEquiv := sphereEquiv K
  blowDown_eq b := Prod.ext rfl (polar_snd_eq_zero_iff.2 (polar_mem_range_iff.1 b.2))
  mfderiv_inward b := by
    have hb := polar_mem_range_iff.1 b.2
    exact ⟨fun v hv ↦ sameRay_mfderiv_polar K hb hv, (0, EuclideanSpace.single 0 1, 0),
      inward_halfLine K b.1, mfderiv_polar_halfLine_ne_zero K hb⟩
  exists_polarCoordinates b := by
    have hb := polar_mem_range_iff.1 b.2
    exact ⟨k, id, id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, .of_forall fun _ ↦ rfl,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, rfl, halfLine_ext hb, .of_forall fun _ ↦ rfl⟩

end Example

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold K ∞ Y] {k : ℕ} {ι : Y → X}

/-- The point of the normal sphere bundle that belongs to a point over the submanifold is given by
any polar coordinates around the point. -/
theorem sphereEquiv_eq (P : RealBlowUp I I₁ K ι) (b : P.blowDown ⁻¹' range ι)
    {Φ : Y × 𝔼 (k + 1) → X} {θ : P.carrier → Y × EuclideanHalfSpace 1 × 𝕊 k}
    (h : IsPolarAt I I₁ K ι P.blowDown Φ θ b.1) :
    P.sphereEquiv b = ⟨(θ b.1).1, rayOfNeZero ℝ
      (normalDir I K ι Φ (θ b.1).1 ((θ b.1).2.2 : 𝔼 (k + 1)))
      ((map_ne_zero_iff _ h.isNormalAt.normalDir_injective).2
        (ne_zero_of_mem_unit_sphere (θ b.1).2.2))⟩ := by
  have h1 := P.mfderiv_inward b
  have h2 : (P.sphereEquiv b).1 = (θ b.1).1 := P.isSmoothEmbedding.isEmbedding.injective <| by
    rw [← P.blowDown_eq b, h.eventually_eq.self_of_nhds, h.polar_eq,
      h.isNormalAt.eventually_eq.self_of_nhds]
  generalize P.sphereEquiv b = s at h1 h2 ⊢
  obtain ⟨p, r⟩ := s
  obtain rfl : p = (θ b.1).1 := h2
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (Module.Ray.someVector_ray r).symm.trans
    ((ray_eq_iff _ _).2 (h.sameRay (r := r) h1.1 h1.2).symm)

/-- Around each point over the submanifold there are polar coordinates. -/
theorem exists_isPolarAt (P : RealBlowUp I I₁ K ι) (b : P.blowDown ⁻¹' range ι) :
    ∃ (k : ℕ) (Φ : Y × 𝔼 (k + 1) → X) (θ : P.carrier → Y × EuclideanHalfSpace 1 × 𝕊 k),
      IsPolarAt I I₁ K ι P.blowDown Φ θ b.1 := by
  obtain ⟨k, Φ, θ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := P.exists_polarCoordinates b
  rw [← h₄] at h₁ h₂
  exact ⟨k, Φ, θ, ⟨h₁, h₂⟩, h₃, congrArg halfLineCoord h₅, h₆⟩

/-- The points over the submanifold are boundary points. -/
theorem mem_boundary (P : RealBlowUp I I₁ K ι) {b : P.carrier} (hb : P.blowDown b ∈ range ι) :
    b ∈ I₁.boundary P.carrier := by
  rw [P.boundary_eq]
  exact Or.inl hb

/-- If the manifold has no boundary, then the interior of the blow-up is the complement of the
submanifold. -/
theorem bijOn_interior [BoundarylessManifold I X] (P : RealBlowUp I I₁ K ι) :
    BijOn P.blowDown (I₁.interior P.carrier) (range ι)ᶜ := by
  have h : I₁.interior P.carrier = P.blowDown ⁻¹' (range ι)ᶜ := by
    rw [← ModelWithCorners.compl_boundary, P.boundary_eq,
      ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty, preimage_compl]
  exact h ▸ P.bijOn_blowDown

/-- If the manifold has no boundary, then the boundary of the blow-up is the normal sphere bundle of
the submanifold. -/
def boundaryHomeomorph [BoundarylessManifold I X] (P : RealBlowUp I I₁ K ι) :
    I₁.boundary P.carrier ≃ₜ NormalSphereBundle I K ι :=
  (Homeomorph.setCongr (by
    rw [P.boundary_eq, ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty])).trans
    P.sphereEquiv

/-- The boundary of the blow-up of `ℝᵏ⁺¹` at a point, here of its product with a point, is a sphere
of dimension `k`. -/
theorem nonempty_boundary_homeomorph_sphere (P : RealBlowUp (normalModel 𝓘(ℝ, 𝔼 0) (k + 1)) I₁
    𝓘(ℝ, 𝔼 0) (zeroSection (Y := 𝔼 0) (k + 1))) : Nonempty (I₁.boundary P.carrier ≃ₜ 𝕊 k) :=
  ⟨(boundaryHomeomorph P).trans ((sphereBundleHomeomorph 𝓘(ℝ, 𝔼 0)).symm.trans
    (Homeomorph.uniqueProd _ _))⟩

/-- Near a point with polar coordinates, the points over the submanifold are the points of radius
zero. -/
theorem eventually_radius_eq_zero [BoundarylessManifold K Y] (P : RealBlowUp I I₁ K ι)
    {b : P.carrier} {Φ : Y × 𝔼 (k + 1) → X} {θ : P.carrier → Y × EuclideanHalfSpace 1 × 𝕊 k}
    (h : IsPolarAt I I₁ K ι P.blowDown Φ θ b) :
    ∀ᶠ c in 𝓝 b, P.blowDown c ∈ range ι → halfLineCoord (θ c).2.1 = 0 := by
  filter_upwards [eventually_isLocalDiffeomorphAt h.isLocalDiffeomorphAt] with c hc hcr
  have h1 := (hc.isBoundaryPoint_iff (by simp)).1 (mem_boundary P hcr)
  exact (boundary_polarModel K).subset h1

/-- The complement of the points over the submanifold is open. -/
theorem eventually_blowDown_notMem [BoundarylessManifold K Y] (P : RealBlowUp I I₁ K ι)
    {b : P.carrier} (hb : P.blowDown b ∉ range ι) : ∀ᶠ c in 𝓝 b, P.blowDown c ∉ range ι := by
  filter_upwards [eventually_isLocalDiffeomorphAt (P.isLocalDiffeomorphAt b hb)] with c hc hcr
  obtain ⟨k, Φ, θ, h⟩ := exists_isPolarAt P ⟨c, hcr⟩
  have h1 := (hc.isBoundaryPoint_iff (by simp)).1 (mem_boundary P hcr)
  rw [h.eventually_eq.self_of_nhds, h.polar_eq] at h1
  have h2 := (h.isNormalAt.isLocalDiffeomorphAt.isBoundaryPoint_iff (by simp)).2 h1
  have : (normalModel K (k + 1)).boundary (Y × 𝔼 (k + 1)) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  exact this.subset h2

/-- The points `b` and `c` of two blow-ups lie over the same point of `X` and, if it is in the
submanifold, on the same ray of the normal space. -/
def Corresponds (P : RealBlowUp I I₁ K ι) (Q : RealBlowUp I I₂ K ι)
    (b : P.carrier) (c : Q.carrier) : Prop :=
  Q.blowDown c = P.blowDown b ∧ ∀ (hb : b ∈ P.blowDown ⁻¹' range ι)
    (hc : c ∈ Q.blowDown ⁻¹' range ι), Q.sphereEquiv ⟨c, hc⟩ = P.sphereEquiv ⟨b, hb⟩

/-- The correspondence of the points of two blow-ups is symmetric. -/
theorem Corresponds.symm {P : RealBlowUp I I₁ K ι} {Q : RealBlowUp I I₂ K ι}
    {b : P.carrier} {c : Q.carrier} (h : Corresponds P Q b c) : Corresponds Q P c b :=
  ⟨h.1.symm, fun hc hb ↦ (h.2 hb hc).symm⟩

/-- Each point of a blow-up corresponds to exactly one point of another one. -/
theorem existsUnique_corresponds (P : RealBlowUp I I₁ K ι)
    (Q : RealBlowUp I I₂ K ι) (b : P.carrier) : ∃! c, Corresponds P Q b c := by
  by_cases hb : b ∈ P.blowDown ⁻¹' range ι
  · have h1 : Q.blowDown (Q.sphereEquiv.symm (P.sphereEquiv ⟨b, hb⟩)).1 = P.blowDown b := by
      rw [Q.blowDown_eq, Homeomorph.apply_symm_apply, ← P.blowDown_eq]
    refine ⟨(Q.sphereEquiv.symm (P.sphereEquiv ⟨b, hb⟩)).1, ⟨h1, fun _ _ =>
      Q.sphereEquiv.apply_symm_apply _⟩, fun c hc ↦ ?_⟩
    have hc' : c ∈ Q.blowDown ⁻¹' range ι := by
      rw [mem_preimage, hc.1]
      exact hb
    rw [← hc.2 hb hc', Homeomorph.symm_apply_apply]
  · obtain ⟨c, hc, hcb⟩ := Q.bijOn_blowDown.surjOn hb
    refine ⟨c, ⟨hcb, fun h ↦ absurd h hb⟩, fun c' hc' ↦ Q.bijOn_blowDown.injOn ?_ hc ?_⟩
    · show Q.blowDown c' ∈ (range ι)ᶜ
      rw [hc'.1]
      exact hb
    · exact hc'.1.trans hcb.symm

omit [IsManifold K ∞ Y] in
/-- The points of the normal sphere bundle that are given by two vector fields, at two points of the
submanifold, are equal if and only if the points are equal and the fields have the same ray there. -/
theorem ray_eq_ray_iff {g₁ g₂ : ∀ y, TangentSpace I (ι y) ⧸ (quotientNormalBundle K I ι).1 y}
    {y₁ y₂ : Y} (h₁ : g₁ y₁ ≠ 0) (h₂ : g₂ y₂ ≠ 0) :
    (⟨y₂, rayOfNeZero ℝ (g₂ y₂) h₂⟩ : NormalSphereBundle I K ι) =
      ⟨y₁, rayOfNeZero ℝ (g₁ y₁) h₁⟩ ↔ y₂ = y₁ ∧ SameRay ℝ (g₁ y₁) (g₂ y₁) := by
  constructor
  · intro h
    obtain rfl := congrArg Sigma.fst h
    exact ⟨rfl, ((ray_eq_iff _ _).1 (eq_of_heq (Sigma.mk.inj h).2)).symm⟩
  · rintro ⟨rfl, h⟩
    exact Sigma.ext rfl (heq_of_eq ((ray_eq_iff _ _).2 h.symm))

/-- A map of blow-ups that sends each point to the corresponding one is smooth. -/
theorem contMDiff_of_corresponds [FiniteDimensional ℝ F] [K.Boundaryless]
    {P : RealBlowUp I I₁ K ι} {Q : RealBlowUp I I₂ K ι} {f : P.carrier → Q.carrier}
    (hf : ∀ b, Corresponds P Q b (f b)) : ContMDiff I₁ I₂ ∞ f := by
  have huniq : ∀ b c, Corresponds P Q b c → f b = c := fun b c hc =>
    (existsUnique_corresponds P Q b).unique (hf b) hc
  intro b
  by_cases hb : b ∈ P.blowDown ⁻¹' range ι
  · have hfb : f b ∈ Q.blowDown ⁻¹' range ι := by
      rw [mem_preimage, (hf b).1]
      exact hb
    obtain ⟨k, Φ₁, θ₁, h₁⟩ := exists_isPolarAt P ⟨b, hb⟩
    obtain ⟨m, Φ₂, θ₂, h₂⟩ := exists_isPolarAt Q ⟨f b, hfb⟩
    have h₃ := (ray_eq_ray_iff (g₁ := fun y ↦ normalDir I K ι Φ₁ y ((θ₁ b).2.2 : 𝔼 (k + 1)))
      (g₂ := fun y ↦ normalDir I K ι Φ₂ y ((θ₂ (f b)).2.2 : 𝔼 (m + 1))) _ _).1
        ((sphereEquiv_eq Q ⟨f b, hfb⟩ h₂).symm.trans (((hf b).2 hb hfb).trans
          (sphereEquiv_eq P ⟨b, hb⟩ h₁)))
    obtain ⟨f', hf'b, hf', hev⟩ := h₁.exists_transition h₂ h₃.1 h₃.2
    refine hf'.congr_of_eventuallyEq ?_
    have h₄ : Tendsto f' (𝓝 b) (𝓝 (f b)) := by
      have := hf'.continuousAt.tendsto
      rwa [hf'b] at this
    filter_upwards [hev, eventually_radius_eq_zero P h₁, h₁.eventually,
      h₄.eventually h₂.eventually] with c hc₁ hc₂ hc₃ hc₄
    refine huniq c _ ⟨hc₁.1, fun hc hc' ↦ ?_⟩
    have h₅ := hc₁.2 (hc₂ hc)
    exact (sphereEquiv_eq Q ⟨f' c, hc'⟩ (hc₄ h₅.2.1)).trans (((ray_eq_ray_iff
      (g₁ := fun y ↦ normalDir I K ι Φ₁ y ((θ₁ c).2.2 : 𝔼 (k + 1)))
      (g₂ := fun y ↦ normalDir I K ι Φ₂ y ((θ₂ (f' c)).2.2 : 𝔼 (m + 1))) _ _).2
        ⟨h₅.1, h₅.2.2⟩).trans (sphereEquiv_eq P ⟨c, hc⟩ (hc₃ (hc₂ hc))).symm)
  · have hfb : Q.blowDown (f b) ∉ range ι := by
      rw [(hf b).1]
      exact hb
    have h₁ := Q.isLocalDiffeomorphAt (f b) hfb
    have h₂ : ContMDiffAt I₁ I₂ ∞ (h₁.localInverse ∘ P.blowDown) b := by
      refine ContMDiffAt.comp b ?_ P.contMDiff_blowDown.contMDiffAt
      rw [← (hf b).1]
      exact h₁.localInverse_contMDiffAt
    refine h₂.congr_of_eventuallyEq ?_
    have h₃ : h₁.localInverse.source ∈ 𝓝 (P.blowDown b) := by
      rw [← (hf b).1]
      exact h₁.localInverse.open_source.mem_nhds h₁.localInverse_mem_source
    filter_upwards [eventually_blowDown_notMem P hb,
      P.contMDiff_blowDown.continuous.continuousAt.eventually_mem h₃] with c hc₁ hc₂
    exact huniq c _ ⟨h₁.localInverse_right_inv hc₂, fun h ↦ absurd h hc₁⟩

/-- **The uniqueness of the real blow-up.**  Two real blow-ups of a manifold along the same
submanifold without boundary are diffeomorphic over the manifold, and the diffeomorphism preserves
the identification of the points over the submanifold with the rays of the normal spaces. -/
theorem exists_diffeomorph [FiniteDimensional ℝ F] [K.Boundaryless]
    (P : RealBlowUp I I₁ K ι) (Q : RealBlowUp I I₂ K ι) : ∃ f : P.carrier ≃ₘ^∞⟮I₁, I₂⟯ Q.carrier,
      Q.blowDown ∘ f = P.blowDown ∧ ∀ (b : P.blowDown ⁻¹' range ι)
        (hb : f b.1 ∈ Q.blowDown ⁻¹' range ι), Q.sphereEquiv ⟨f b.1, hb⟩ = P.sphereEquiv b := by
  choose f hf _ using existsUnique_corresponds P Q
  choose g hg _ using existsUnique_corresponds Q P
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun b ↦ (existsUnique_corresponds Q P (f b)).unique (hg _) (hf b).symm
    right_inv := fun c ↦ (existsUnique_corresponds P Q (g c)).unique (hf _) (hg c).symm
    contMDiff_toFun := contMDiff_of_corresponds hf
    contMDiff_invFun := contMDiff_of_corresponds hg }, funext fun b ↦ (hf b).1,
    fun b hb ↦ (hf b.1).2 b.2 hb⟩

/-- Two real blow-ups of the plane along a line are diffeomorphic over the plane, and the
diffeomorphism preserves the normal rays of the line. -/
theorem exists_diffeomorph_line
    (P Q : RealBlowUp.{0} (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 0))) 𝓘(ℝ, ℝ)
      fun x : ℝ ↦ (x, (0 : EuclideanSpace ℝ (Fin 1)))) :
    ∃ f : P.carrier ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 0)),
        𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 0))⟯ Q.carrier,
      (∀ b, Q.blowDown (f b) = P.blowDown b) ∧ ∀ b hb hb', Q.sphereEquiv ⟨f b, hb⟩ =
        P.sphereEquiv ⟨b, hb'⟩ := by
  obtain ⟨f, hf, hf'⟩ := exists_diffeomorph P Q
  exact ⟨f, congrFun hf, fun b hb hb' ↦ hf' ⟨b, hb'⟩ hb⟩

end Uniqueness

end Manifold.RealBlowUpSanity

end

noncomputable section

open Function Metric Topology Manifold

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

namespace Manifold.ChainIntersectionSanity.PrepWitness

theorem contDiffOn_of_locallyAffine {m : ℕ} {f : 𝔼 m → 𝔼 m} {s : Set (𝔼 m)}
    (A : 𝔼 m →L[ℝ] 𝔼 m) (h : ∀ w ∈ s, ∃ c, ∀ᶠ z in 𝓝[s] w, f z = A z + c) :
    ContDiffOn ℝ ∞ f s := by
  intro w hw
  obtain ⟨c, hc⟩ := h w hw
  have hA : ContDiff ℝ ∞ fun z ↦ A z + c := A.contDiff.add contDiff_const
  exact hA.contDiffWithinAt.congr_of_eventuallyEq hc (hc.self_of_nhdsWithin hw)

theorem fderivWithin_of_locallyAffine {m : ℕ} {f : 𝔼 m → 𝔼 m} {s : Set (𝔼 m)} {w : 𝔼 m}
    (A : 𝔼 m →L[ℝ] 𝔼 m) (c : 𝔼 m) (hs : UniqueDiffWithinAt ℝ s w) (hw : w ∈ s)
    (h : ∀ᶠ z in 𝓝[s] w, f z = A z + c) : fderivWithin ℝ f s w = A := by
  have hA : HasFDerivWithinAt (fun z ↦ A z + c) A s w :=
    (A.hasFDerivAt.add_const c).hasFDerivWithinAt
  exact (hA.congr_of_eventuallyEq h (h.self_of_nhdsWithin hw)).fderivWithin hs

def diagCLM {m : ℕ} (s : Fin m → ℝ) : 𝔼 m →L[ℝ] 𝔼 m :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun i ↦ s i * w i
      map_add' x y := by ext i; simp [mul_add]
      map_smul' r x := by ext i; simp; ring }

@[simp] theorem diagCLM_apply {m : ℕ} (s : Fin m → ℝ) (w : 𝔼 m) (i : Fin m) :
    diagCLM s w i = s i * w i := rfl

def sgnU (b : Bool) : ℝˣ := if b then -1 else 1

@[simp] theorem sgnU_mul_self (b : Bool) : (sgnU b : ℝ) * sgnU b = 1 := by
  cases b <;> simp [sgnU]

def flipCoord (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

theorem flipCoord_eq (b : Bool) (t : ℝ) :
    flipCoord b t = (sgnU b : ℝ) * t + (if b then 1 else 0) := by
  cases b
  · simp [flipCoord, sgnU]
  · simp [flipCoord, sgnU]; ring

theorem flipCoord_flipCoord (b : Bool) (t : ℝ) : flipCoord b (flipCoord b t) = t := by
  cases b <;> simp [flipCoord]

theorem flipCoord_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    flipCoord b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [flipCoord, Bool.false_eq_true, if_false, if_true] <;>
    [exact ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩]

theorem contDiff_flipCoord (b : Bool) : ContDiff ℝ ∞ (flipCoord b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem continuous_flipCoord (b : Bool) : Continuous (flipCoord b) :=
  (contDiff_flipCoord b).continuous

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

abbrev Circ : Type := AddCircle (1 : ℝ)

def off (c : Bool) : ℝ := if c then 1 / 2 else 0

def circCoord (c : Bool) (x : Circ) : ℝ := (AddCircle.equivIco 1 (off c) x : ℝ) - off c

theorem circCoord_mem (c : Bool) (x : Circ) : 0 ≤ circCoord c x ∧ circCoord c x < 1 := by
  have h := (AddCircle.equivIco 1 (off c) x).2
  exact ⟨sub_nonneg.2 h.1, by rw [circCoord]; linarith [h.2]⟩

theorem coe_circCoord (c : Bool) (x : Circ) : ((circCoord c x + off c : ℝ) : Circ) = x := by
  rw [circCoord, sub_add_cancel]
  exact AddCircle.coe_equivIco

theorem circCoord_coe (c : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    circCoord c ((t + off c : ℝ) : Circ) = t := by
  rw [circCoord, AddCircle.equivIco_coe_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp

theorem circCoord_pos {c : Bool} {x : Circ} (hx : x ≠ (off c : Circ)) : 0 < circCoord c x := by
  refine lt_of_le_of_ne (circCoord_mem c x).1 fun h ↦ hx ?_
  rw [← coe_circCoord c x, ← h, zero_add]

theorem continuousAt_circCoord {c : Bool} {x : Circ} (hx : x ≠ (off c : Circ)) :
    ContinuousAt (circCoord c) x :=
  (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 (off c) hx)).sub
    continuousAt_const

theorem coe_ne_off {c : Bool} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((t + off c : ℝ) : Circ) ≠ (off c : Circ) := by
  intro h
  have h1 := circCoord_coe c (Ioo_subset_Ico_self ht)
  rw [h, show (off c : Circ) = ((0 + off c : ℝ) : Circ) by rw [zero_add],
    circCoord_coe c (left_mem_Ico.2 one_pos)] at h1
  exact ht.1.ne h1

theorem continuous_coord : Continuous fun v : EuclideanQuadrant 1 ↦ v.val 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

def circleChart (c : Bool) : OpenPartialHomeomorph Circ (EuclideanQuadrant 1) where
  source := {(off c : Circ)}ᶜ
  target := {v | 0 < v.val 0 ∧ v.val 0 < 1}
  toFun x := ⟨WithLp.toLp 2 fun _ ↦ circCoord c x, fun _ ↦ (circCoord_mem c x).1⟩
  invFun v := ((v.val 0 + off c : ℝ) : Circ)
  map_source' _ hx := ⟨circCoord_pos hx, (circCoord_mem c _).2⟩
  map_target' _ hv := coe_ne_off hv
  left_inv' x _ := coe_circCoord c x
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    exact circCoord_coe c (Ioo_subset_Ico_self hv)
  open_source := isOpen_compl_singleton
  open_target := (isOpen_lt continuous_const continuous_coord).inter
    (isOpen_lt continuous_coord continuous_const)
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun _ ↦ continuousAt_circCoord hx)
  continuousOn_invFun :=
    ((AddCircle.continuous_mk' 1).comp (continuous_coord.add continuous_const)).continuousOn

@[simp] theorem circleChart_apply (c : Bool) (x : Circ) (i : Fin 1) :
    (circleChart c x).val i = circCoord c x := rfl

@[simp] theorem circleChart_symm_apply (c : Bool) (v : EuclideanQuadrant 1) :
    (circleChart c).symm v = ((v.val 0 + off c : ℝ) : Circ) := rfl

theorem circCoord_locally_translate (c c' : Bool) {t₀ : ℝ}
    (h : ((t₀ + off c : ℝ) : Circ) ≠ (off c' : Circ)) :
    ∃ δ : ℝ, ∀ᶠ t in 𝓝 t₀, circCoord c' ((t + off c : ℝ) : Circ) = t + δ := by
  set g : ℝ → ℝ := fun t ↦ circCoord c' ((t + off c : ℝ) : Circ) - t
  have hc : Continuous fun t : ℝ ↦ ((t + off c : ℝ) : Circ) :=
    continuous_quotient_mk'.comp (continuous_add_const _)
  have hg : ContinuousAt g t₀ := ContinuousAt.sub
    (ContinuousAt.comp (g := circCoord c') (continuousAt_circCoord h) hc.continuousAt)
    continuousAt_id
  have hint : ∀ t, ∃ n : ℤ, g t = n + (off c - off c') := by
    intro t
    have h1 := coe_circCoord c' ((t + off c : ℝ) : Circ)
    have h2 : (((circCoord c' ((t + off c : ℝ) : Circ) + off c') - (t + off c) : ℝ) : Circ) =
        0 := by
      rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    refine ⟨n, ?_⟩
    rw [Int.smul_one_eq_cast] at hn
    simp only [g]
    linarith
  refine ⟨g t₀, ?_⟩
  have hev : ∀ᶠ t in 𝓝 t₀, |g t - g t₀| < 1 / 2 := by
    have := hg.tendsto.eventually (Metric.ball_mem_nhds (g t₀) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with t ht
    rwa [Real.dist_eq] at ht
  filter_upwards [hev] with t ht
  obtain ⟨n, hn⟩ := hint t
  obtain ⟨n₀, hn₀⟩ := hint t₀
  have hnn : n = n₀ := by
    rw [hn, hn₀, add_sub_add_right_eq_sub, ← Int.cast_sub] at ht
    have : |((n - n₀ : ℤ) : ℝ)| < 1 := by linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
    omega
  have : g t = g t₀ := by rw [hn, hn₀, hnn]
  simp only [g] at this
  linarith

abbrev Cube (n : ℕ) : Type := Fin n → Icc (0 : ℝ) 1

def cubeChart (n : ℕ) (b : Fin n → Bool) :
    OpenPartialHomeomorph (Cube n) (EuclideanQuadrant n) where
  source := {x | ∀ i, flipCoord (b i) (x i) < 1}
  target := {v | ∀ i, v.val i < 1}
  toFun x := ⟨WithLp.toLp 2 fun i ↦ flipCoord (b i) (x i), fun i ↦ (flipCoord_mem (b i) (x i).2).1⟩
  invFun v i := projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i))
  map_source' _ hx := hx
  map_target' v hv i := by
    have hm : flipCoord (b i) (v.val i) ∈ Icc (0 : ℝ) 1 :=
      flipCoord_mem (b i) ⟨v.2 i, (hv i).le⟩
    show flipCoord (b i) (projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i)) : ℝ) < 1
    rw [projIcc_of_mem _ hm, flipCoord_flipCoord]
    exact hv i
  left_inv' x _ := funext fun i ↦ by
    show projIcc 0 1 zero_le_one (flipCoord (b i) (flipCoord (b i) (x i))) = x i
    rw [flipCoord_flipCoord, projIcc_val]
  right_inv' v hv := by
    refine EuclideanQuadrant.ext _ _ ?_
    ext i
    have hm : flipCoord (b i) (v.val i) ∈ Icc (0 : ℝ) 1 :=
      flipCoord_mem (b i) ⟨v.2 i, (hv i).le⟩
    show flipCoord (b i) (projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i)) : ℝ) = v.val i
    rw [projIcc_of_mem _ hm, flipCoord_flipCoord]
  open_source := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((continuous_flipCoord _).comp (continuous_subtype_val.comp (continuous_apply i)))
      continuous_const
  open_target := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_flipCoord _).comp (continuous_subtype_val.comp (continuous_apply i)))
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_pi fun i ↦ continuous_projIcc.comp ?_)
    exact (continuous_flipCoord _).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val)

def cubeCorner {n : ℕ} (x : Cube n) : Fin n → Bool := fun i ↦ decide (1 ≤ (x i : ℝ))

theorem mem_cubeChart_source {n : ℕ} (x : Cube n) : x ∈ (cubeChart n (cubeCorner x)).source := by
  intro i
  show flipCoord (decide (1 ≤ (x i : ℝ))) (x i) < 1
  by_cases h : 1 ≤ (x i : ℝ)
  · simp only [h, decide_true, flipCoord, if_true]
    linarith [(x i).2.1]
  · simp only [h, decide_false, flipCoord, Bool.false_eq_true, if_false]
    linarith

def quadCons (n : ℕ) : EuclideanQuadrant 1 × EuclideanQuadrant n ≃ₜ EuclideanQuadrant (n + 1) where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (p.1.val 0) fun i : Fin n ↦ p.2.val i), fun i ↦
    Fin.cases (by simpa using p.1.2 0) (fun j ↦ by simpa using p.2.2 j) i⟩
  invFun w := (⟨WithLp.toLp 2 fun _ ↦ w.val 0, fun _ ↦ w.2 0⟩,
    ⟨WithLp.toLp 2 fun i : Fin n ↦ w.val i.succ, fun i ↦ w.2 i.succ⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      rw [Subsingleton.elim i 0]
      simp
    · ext i
      simp
  right_inv w := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact Continuous.finCons (continuous_coord.comp continuous_fst)
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).comp
        (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h : ∀ i : Fin (n + 1), Continuous fun w : EuclideanQuadrant (n + 1) ↦ w.val i :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ h 0)) _).prodMk (Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n ↦ h i.succ)) _)

def X (n : ℕ) : Type := Circ × Cube n

instance (n : ℕ) : TopologicalSpace (X n) := inferInstanceAs (TopologicalSpace (Circ × Cube n))

instance (n : ℕ) : CompactSpace (X n) := inferInstanceAs (CompactSpace (Circ × Cube n))

instance (n : ℕ) : T2Space (X n) := inferInstanceAs (T2Space (Circ × Cube n))

def X.mk {n : ℕ} (x : Circ) (y : Cube n) : X n := (x, y)

def X.circ {n : ℕ} (p : X n) : Circ := Prod.fst (α := Circ) (β := Cube n) p

def X.cube {n : ℕ} (p : X n) : Cube n := Prod.snd (α := Circ) (β := Cube n) p

@[simp] theorem X.circ_mk {n : ℕ} (x : Circ) (y : Cube n) : (X.mk x y).circ = x := rfl

@[simp] theorem X.cube_mk {n : ℕ} (x : Circ) (y : Cube n) : (X.mk x y).cube = y := rfl

theorem X.ext {n : ℕ} {p q : X n} (h₁ : p.circ = q.circ) (h₂ : p.cube = q.cube) : p = q :=
  Prod.ext h₁ h₂

theorem X.continuous_circ {n : ℕ} : Continuous (X.circ (n := n)) := continuous_fst

theorem X.continuous_cube {n : ℕ} : Continuous (X.cube (n := n)) := continuous_snd

theorem X.continuous_mk {n : ℕ} {Y : Type*} [TopologicalSpace Y] {f : Y → Circ} {g : Y → Cube n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y ↦ X.mk (f y) (g y) :=
  hf.prodMk hg

def xChart (n : ℕ) (c : Bool) (b : Fin n → Bool) :
    OpenPartialHomeomorph (X n) (EuclideanQuadrant (n + 1)) :=
  ((circleChart c).prod (cubeChart n b)).transHomeomorph (quadCons n)

theorem xChart_apply_val {n : ℕ} (c : Bool) (b : Fin n → Bool) (p : X n) :
    (xChart n c b p).val =
      WithLp.toLp 2 (Fin.cons (circCoord c p.circ) fun i ↦ flipCoord (b i) (p.cube i)) := rfl

theorem xChart_symm_apply {n : ℕ} (c : Bool) (b : Fin n → Bool) (v : EuclideanQuadrant (n + 1)) :
    (xChart n c b).symm v = X.mk ((v.val 0 + off c : ℝ) : Circ)
      (fun i : Fin n ↦ projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i.succ))) := rfl

theorem mem_xChart_source {n : ℕ} {c : Bool} {b : Fin n → Bool} {p : X n} :
    p ∈ (xChart n c b).source ↔ p.circ ≠ (off c : Circ) ∧ p.cube ∈ (cubeChart n b).source :=
  Iff.rfl

theorem mem_xChart_target {n : ℕ} {c : Bool} {b : Fin n → Bool} {v : EuclideanQuadrant (n + 1)} :
    v ∈ (xChart n c b).target ↔ (0 < v.val 0 ∧ v.val 0 < 1) ∧ ∀ i : Fin n, v.val i.succ < 1 :=
  Iff.rfl

def xc {n : ℕ} (p : X n) : Bool := decide (p.circ = 0)

theorem ne_off_xc {n : ℕ} (p : X n) : p.circ ≠ (off (xc p) : Circ) := by
  by_cases h : p.circ = 0
  · have h' : xc p = true := decide_eq_true h
    rw [h', h]
    have := coe_ne_off (c := false) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [off, Bool.false_eq_true, if_false, add_zero, if_true] at this ⊢
    exact fun e ↦ this (by rw [← e]; simp)
  · have h' : xc p = false := decide_eq_false h
    rw [h']
    simpa [off] using h

instance (n : ℕ) : ChartedSpace (EuclideanQuadrant (n + 1)) (X n) where
  atlas := {e | ∃ c b, e = xChart n c b}
  chartAt p := xChart n (xc p) (cubeCorner p.cube)
  mem_chart_source p := ⟨ne_off_xc p, mem_cubeChart_source p.cube⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

theorem chartAt_X {n : ℕ} (p : X n) :
    chartAt (EuclideanQuadrant (n + 1)) p = xChart n (xc p) (cubeCorner p.cube) := rfl

def xSign {n : ℕ} (b b' : Fin n → Bool) : Fin (n + 1) → ℝ :=
  Fin.cons 1 fun i ↦ (sgnU (b i) : ℝ) * sgnU (b' i)

theorem xTrans_local {n : ℕ} (c c' : Bool) (b b' : Fin n → Bool) {z₀ : 𝔼 (n + 1)}
    (h₁ : (𝓠 (n + 1)).symm z₀ ∈ (xChart n c b).target)
    (h₂ : (xChart n c b).symm ((𝓠 (n + 1)).symm z₀) ∈ (xChart n c' b').source) :
    ∃ a : 𝔼 (n + 1), ∀ᶠ z in 𝓝[range (𝓠 (n + 1))] z₀,
      (𝓠 (n + 1)) (xChart n c' b' ((xChart n c b).symm ((𝓠 (n + 1)).symm z))) =
        diagCLM (xSign b b') z + a := by
  set I := 𝓠 (n + 1)
  have hne : ((((I.symm z₀).val 0 + off c : ℝ)) : Circ) ≠ (off c' : Circ) := h₂.1
  obtain ⟨δ, hδ⟩ := circCoord_locally_translate c c' hne
  refine ⟨WithLp.toLp 2 (Fin.cons δ fun i ↦
    (sgnU (b' i) : ℝ) * (if b i then 1 else 0) + (if b' i then 1 else 0)), ?_⟩
  have hc : ContinuousAt (fun z : 𝔼 (n + 1) ↦ (I.symm z).val 0) z₀ :=
    ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp I.continuous_symm)).continuousAt
  have hT : ∀ᶠ z in 𝓝 z₀, I.symm z ∈ (xChart n c b).target :=
    I.continuous_symm.continuousAt.preimage_mem_nhds ((xChart n c b).open_target.mem_nhds h₁)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hT,
    nhdsWithin_le_nhds (hc.tendsto.eventually hδ)] with z hz hzT hzδ
  have hzv : (I.symm z).val = z := I.right_inv hz
  have hzT' := mem_xChart_target.1 hzT
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · show circCoord c' ((((I.symm z).val 0 + off c : ℝ)) : Circ) = _
    rw [hzδ, hzv]
    simp [xSign]
  · show flipCoord (b' j)
      (projIcc 0 1 zero_le_one (flipCoord (b j) ((I.symm z).val j.succ)) : ℝ) = _
    have hm := flipCoord_mem (b j) ⟨(I.symm z).2 j.succ, (hzT'.2 j).le⟩
    have key : (I.symm z).val j.succ = z j.succ := by rw [hzv]
    rw [projIcc_of_mem _ hm]
    dsimp only
    rw [key, flipCoord_eq, flipCoord_eq]
    simp only [PiLp.add_apply, diagCLM_apply, xSign, Fin.cons_succ]
    ring

theorem xTrans_local' {n : ℕ} (c c' : Bool) (b b' : Fin n → Bool) {z₀ : 𝔼 (n + 1)}
    (h : z₀ ∈ (𝓠 (n + 1)).symm ⁻¹' ((xChart n c b).symm ≫ₕ xChart n c' b').source ∩
      range (𝓠 (n + 1))) :
    ∃ a : 𝔼 (n + 1), ∀ᶠ z in 𝓝[(𝓠 (n + 1)).symm ⁻¹' ((xChart n c b).symm ≫ₕ
        xChart n c' b').source ∩ range (𝓠 (n + 1))] z₀,
      ((𝓠 (n + 1)) ∘ ((xChart n c b).symm ≫ₕ xChart n c' b') ∘ (𝓠 (n + 1)).symm) z =
        diagCLM (xSign b b') z + a := by
  obtain ⟨a, ha⟩ := xTrans_local c c' b b' h.1.1 h.1.2
  exact ⟨a, nhdsWithin_mono _ inter_subset_right ha⟩

instance (n : ℕ) : IsManifold (𝓠 (n + 1)) ∞ (X n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, b, rfl⟩ ⟨c', b', rfl⟩
  exact contDiffOn_of_locallyAffine (diagCLM (xSign b b')) fun z hz ↦ xTrans_local' c c' b b' hz

theorem tangentCoordChange_X {n : ℕ} {y p : X n}
    (hy : y ∈ (chartAt (EuclideanQuadrant (n + 1)) p).source) :
    tangentCoordChange (𝓠 (n + 1)) y p y =
      diagCLM (xSign (cubeCorner y.cube) (cubeCorner p.cube)) := by
  set I := 𝓠 (n + 1)
  have hw : extChartAt I y y ∈ range I :=
    extChartAt_target_subset_range y (mem_extChartAt_target y)
  have h₁ : I.symm (extChartAt I y y) ∈ (chartAt (EuclideanQuadrant (n + 1)) y).target := by
    rw [extChartAt_coe, Function.comp_apply, I.left_inv]
    exact (chartAt _ y).map_source (mem_chart_source _ y)
  have h₂ : (chartAt (EuclideanQuadrant (n + 1)) y).symm (I.symm (extChartAt I y y)) ∈
      (chartAt (EuclideanQuadrant (n + 1)) p).source := by
    rw [extChartAt_coe, Function.comp_apply, I.left_inv,
      (chartAt _ y).left_inv (mem_chart_source _ y)]
    exact hy
  obtain ⟨a, ha⟩ := xTrans_local _ _ _ _ h₁ h₂
  rw [tangentCoordChange_def]
  refine fderivWithin_of_locallyAffine _ a (I.uniqueDiffOn _ hw) hw ?_
  filter_upwards [ha] with z hz
  rw [← hz]
  rfl

def xBasis {n : ℕ} (b : Fin n → Bool) : Module.Basis (Fin (n + 1)) ℝ (𝔼 (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.unitsSMul (Fin.cons 1 fun i ↦ sgnU (b i))

theorem xSign_mul {n : ℕ} (b b' : Fin n → Bool) (i : Fin (n + 1)) :
    xSign b b' i * ((Fin.cons 1 fun i ↦ sgnU (b i) : Fin (n + 1) → ℝˣ) i : ℝ) =
      ((Fin.cons 1 fun i ↦ sgnU (b' i) : Fin (n + 1) → ℝˣ) i : ℝ) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [xSign]
  · simp only [xSign, Fin.cons_succ]
    rw [mul_right_comm, sgnU_mul_self, one_mul]

theorem xBasis_map {n : ℕ} (b b' : Fin n → Bool) (e : 𝔼 (n + 1) ≃ₗ[ℝ] 𝔼 (n + 1))
    (he : ⇑e = diagCLM (xSign b b')) : (xBasis b).map e = xBasis b' := by
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.map_apply, he]
  ext j
  simp only [xBasis, Module.Basis.unitsSMul_apply, diagCLM_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, PiLp.smul_apply, Units.smul_def, smul_eq_mul]
  by_cases hij : j = i
  · subst hij
    simp only [PiLp.single_apply, if_true, mul_one]
    exact xSign_mul b b' j
  · simp [hij]

def xOrient {n : ℕ} (ε : Bool) (p : X n) : Orientation ℝ (𝔼 (n + 1)) (Fin (n + 1)) :=
  if ε then -(xBasis (cubeCorner p.cube)).orientation else (xBasis (cubeCorner p.cube)).orientation

theorem xOrient_coordChange {n : ℕ} (ε : Bool) (p : X n) : ∀ᶠ y in 𝓝 p,
    ∀ e : 𝔼 (n + 1) ≃ₗ[ℝ] 𝔼 (n + 1), ⇑e = tangentCoordChange (𝓠 (n + 1)) y p y →
      Orientation.map (Fin (n + 1)) e (xOrient ε y) = xOrient ε p := by
  filter_upwards [(chartAt (EuclideanQuadrant (n + 1)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with y hy e he
  have hb := xBasis_map _ _ e (by rw [he, tangentCoordChange_X hy])
  cases ε
  · simp only [xOrient, Bool.false_eq_true, if_false]
    rw [← Module.Basis.orientation_map, hb]
  · simp only [xOrient, if_true]
    rw [Orientation.map_neg, ← Module.Basis.orientation_map, hb]

theorem mem_boundary_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] (x : M) :
    x ∈ (𝓠 n).boundary M ↔ ∃ i, (chartAt (EuclideanQuadrant n) x x).val i = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  show ¬ ((chartAt (EuclideanQuadrant n) x x).val ∈ interior (range (𝓠 n))) ↔ _
  rw [show range (𝓠 n) = {y : 𝔼 n | ∀ i, 0 ≤ y i} from range_euclideanQuadrant n,
    interior_euclideanQuadrant]
  simp only [mem_ofPred_eq, not_forall, not_lt]
  exact exists_congr fun i ↦
    ⟨fun h ↦ le_antisymm h ((chartAt (EuclideanQuadrant n) x x).2 i), le_of_eq⟩

theorem flipCoord_corner_eq_zero (y : Icc (0 : ℝ) 1) :
    flipCoord (decide (1 ≤ (y : ℝ))) y = 0 ↔ (y : ℝ) = 0 ∨ (y : ℝ) = 1 := by
  have hy := y.2
  by_cases h : 1 ≤ (y : ℝ)
  · simp only [h, decide_true, flipCoord, if_true]
    constructor
    · intro _; right; linarith [hy.2]
    · intro _; linarith [hy.2]
  · simp only [h, decide_false, flipCoord, Bool.false_eq_true, if_false]
    constructor
    · exact Or.inl
    · rintro (h' | h') <;> [exact h'; exact absurd h'.ge h]

theorem boundary_X (n : ℕ) :
    (𝓠 (n + 1)).boundary (X n) = {p | ∃ i, (p.cube i : ℝ) = 0 ∨ (p.cube i : ℝ) = 1} := by
  ext p
  rw [mem_boundary_iff, chartAt_X, xChart_apply_val, Fin.exists_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mem_ofPred_eq]
  rw [or_iff_right (circCoord_pos (ne_off_xc p)).ne']
  exact exists_congr fun i ↦ flipCoord_corner_eq_zero (p.cube i)

end Manifold.ChainIntersectionSanity.PrepWitness

end
