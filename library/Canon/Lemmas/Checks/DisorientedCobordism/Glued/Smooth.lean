/-
Manifolds glued along collars, and the smooth maps of their pieces.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.NormalisedField

/-!
# Manifolds glued along collars

Two compact manifolds with boundary are glued along the ends of collars of one manifold.  The pieces
are embedded smoothly, and the boundary of the result is what is left of the boundaries of both.

## Main definition

* `Manifold.IsGluedAlong`: a manifold is glued along collars from two others.

## Main results

* `Manifold.exists_isGluedAlong`: existence.
* `Manifold.IsGluedAlong.contMDiffAt_and_bijective`: the pieces are embedded smoothly.
* `Manifold.IsGluedAlong.isBoundaryPoint_left_iff`: the boundary.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G)
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] {B : Type*} [TopologicalSpace B]
  [ChartedSpace H B] {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The manifold `X` is **glued along collars** from the manifolds `A` and `B`, which the maps `j₁`
and `j₂` embed as closed subsets: these cover `X` and meet in the ends of the collars `c₁` and `c₂`.
Near the common points there are coordinates on `X` which extend both collars. -/
structure IsGluedAlong (c₁ : EuclideanHalfSpace 1 × Q → A) (c₂ : EuclideanHalfSpace 1 × Q → B)
    (j₁ : A → X) (j₂ : B → X) : Prop where
  isClosedEmbedding_left : IsClosedEmbedding j₁
  isClosedEmbedding_right : IsClosedEmbedding j₂
  cover : range j₁ ∪ range j₂ = univ
  left_eq_right_iff : ∀ a b, j₁ a = j₂ b ↔
    ∃ q, a = c₁ (halfLineMk 0, q) ∧ b = c₂ (halfLineMk 0, q)
  isLocalDiffeomorphAt_left : ∀ a, (∀ q, a ≠ c₁ (halfLineMk 0, q)) →
    IsLocalDiffeomorphAt I I ∞ j₁ a
  isLocalDiffeomorphAt_right : ∀ b, (∀ q, b ≠ c₂ (halfLineMk 0, q)) →
    IsLocalDiffeomorphAt I I ∞ j₂ b
  exists_coordinates : ∀ q, ∃ ρ : X → ℝ × Q,
    IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod J) ∞ ρ (j₁ (c₁ (halfLineMk 0, q))) ∧
      ∀ᶠ p in 𝓝 (halfLineMk 0, q), ρ (j₁ (c₁ p)) = (-halfLineCoord p.1, p.2) ∧
        ρ (j₂ (c₂ p)) = (halfLineCoord p.1, p.2)

end Def

section Existence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [CompactSpace A] [T2Space A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [CompactSpace B] [T2Space B]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace G Q] [CompactSpace Q]
  {c₁ : EuclideanHalfSpace 1 × Q → A} {c₂ : EuclideanHalfSpace 1 × Q → B}

/-- Two compact manifolds are glued along the ends of collars of a compact manifold. -/
theorem exists_isGluedAlong (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (hi₁ : Injective c₁)
    (hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₂) (hi₂ : Injective c₂) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace H X) (_ : IsManifold I ∞ X) (j₁ : A → X) (j₂ : B → X),
      IsGluedAlong I J c₁ c₂ j₁ j₂ := by
  let a : Q → A := fun q => c₁ (halfLineMk 0, q)
  let b : Q → B := fun q => c₂ (halfLineMk 0, q)
  have ha : IsClosedEmbedding a :=
    isClosedEmbedding_of_collar hc₁.contMDiff.continuous hi₁ fun _ => rfl
  have hb : IsClosedEmbedding b :=
    isClosedEmbedding_of_collar hc₂.contMDiff.continuous hi₂ fun _ => rfl
  have h₁ : ∀ q, c₁ (halfLineMk 0, q) = a q := fun _ => rfl
  have h₂ : ∀ q, c₂ (halfLineMk 0, q) = b q := fun _ => rfl
  let cs := gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂
  refine ⟨GluedSpace a b, inferInstance, GluedSpace.t2Space ha hb, inferInstance, cs,
    isManifold_gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂, GluedSpace.inl a b, GluedSpace.inr a b,
    GluedSpace.isClosedEmbedding_inl ha hb, GluedSpace.isClosedEmbedding_inr ha hb, ?_,
    fun x y => GluedSpace.inl_eq_inr_iff ha.injective hb.injective, fun x hx =>
      isLocalDiffeomorphAt_glue_inl hc₁ hi₁ hc₂ hi₂ h₁ h₂ ?_, fun x hx =>
      isLocalDiffeomorphAt_glue_inr hc₁ hi₁ hc₂ hi₂ h₁ h₂ ?_, fun q => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [.inl ⟨y, rfl⟩, .inr ⟨y, rfl⟩]
  · rintro ⟨q, rfl⟩
    exact hx q rfl
  · rintro ⟨q, rfl⟩
    exact hx q rfl
  · have hβ := isLocalDiffeomorphAt_glueBicollar hc₁ hi₁ hc₂ hi₂ h₁ h₂ (0, q)
    have h0 : glueBicollar a b c₁ c₂ (0, q) = GluedSpace.inl a b (c₁ (halfLineMk 0, q)) := by
      rw [glueBicollar_of_nonpos le_rfl, neg_zero]
    refine ⟨hβ.localInverse, h0 ▸ hβ.localInverse_isLocalDiffeomorphAt, ?_⟩
    have h3 := hβ.localInverse_eventuallyEq_left
    have h0' : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    have hcc : Continuous fun p : EuclideanHalfSpace 1 × Q => halfLineCoord p.1 :=
      continuous_halfLineCoord.comp continuous_fst
    have h4 : Tendsto (fun p : EuclideanHalfSpace 1 × Q => (halfLineCoord p.1, p.2))
        (𝓝 (halfLineMk 0, q)) (𝓝 (0, q)) :=
      (hcc.prodMk continuous_snd).tendsto' _ _ (by rw [h0'])
    have h6 : Tendsto (fun p : EuclideanHalfSpace 1 × Q => (-halfLineCoord p.1, p.2))
        (𝓝 (halfLineMk 0, q)) (𝓝 (0, q)) :=
      (hcc.neg.prodMk continuous_snd).tendsto' _ _ (Prod.ext (by simp [h0']) rfl)
    filter_upwards [h6.eventually h3, h4.eventually h3] with p hp hp'
    have h7 := halfLineCoord_nonneg p.1
    simp only [comp_apply, id_eq] at hp hp'
    rw [glueBicollar_of_nonpos (neg_nonpos.2 h7), neg_neg, halfLineMk_coord] at hp
    rw [glueBicollar_of_nonneg h₁ h₂ h7, halfLineMk_coord] at hp'
    exact ⟨hp, hp'⟩

end Existence

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] {B : Type*} [TopologicalSpace B]
  [ChartedSpace H B] {Q : Type*} [TopologicalSpace Q] [ChartedSpace G Q]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A map which, read in a collar and in coordinates, is linear in the height with slope `s` and
does not move the base, is smooth with bijective differential. -/
theorem contMDiffAt_and_bijective_of_collar {c : EuclideanHalfSpace 1 × Q → A} {j : A → X}
    {ρ : X → ℝ × Q} {q : Q} {s : ℝ} (hs : s ≠ 0)
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ c (halfLineMk 0, q))
    (hj : ContinuousAt j (c (halfLineMk 0, q)))
    (hρ : IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod J) ∞ ρ (j (c (halfLineMk 0, q))))
    (h : ∀ᶠ p in 𝓝 (halfLineMk 0, q), ρ (j (c p)) = (s * halfLineCoord p.1, p.2)) :
    ContMDiffAt I I ∞ j (c (halfLineMk 0, q)) ∧
      Bijective (mfderiv I I j (c (halfLineMk 0, q))) := by
  let σ : EuclideanHalfSpace 1 × Q → ℝ × Q := fun p => (s * halfLineCoord p.1, p.2)
  have hσ : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ∞ σ :=
    (contMDiff_const.mul (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd
  have hσd : Bijective (mfderiv ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) σ (halfLineMk 0, q)) := by
    have h1 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun p => s * halfLineCoord p) (halfLineMk 0)
        (s • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :=
      (hasMFDerivAt_halfLineCoord _).const_smul s
    have h2 := (h1.prodMap (p := (halfLineMk 0, q)) (hasMFDerivAt_id (I := J) q)).mfderiv
    rw [h1.mfderiv, mfderiv_id] at h2
    have h3 : Bijective
        (s • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :=
      ⟨fun v w h => by
        ext i
        rw [Subsingleton.elim i 0]
        exact mul_left_cancel₀ hs h, fun r => ⟨EuclideanSpace.single 0 (s⁻¹ * r), by
          simp [mul_inv_cancel_left₀ hs]⟩⟩
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ × F => Bijective L) h2).mpr
      (h3.prodMap bijective_id)
  have e0 : hc.localInverse (c (halfLineMk 0, q)) = (halfLineMk 0, q) :=
    hc.localInverse_eventuallyEq_left.self_of_nhds
  have hσ0 : ρ (j (c (halfLineMk 0, q))) = σ (halfLineMk 0, q) := h.self_of_nhds
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : j =ᶠ[𝓝 (c (halfLineMk 0, q))] hρ.localInverse ∘ σ ∘ hc.localInverse := by
    have h1 := hc.localInverse_contMDiffAt.continuousAt
    rw [ContinuousAt, e0] at h1
    filter_upwards [h1.eventually h, hc.localInverse_eventuallyEq_right,
      hj.eventually hρ.localInverse_eventuallyEq_left] with x h2 h3 h4
    simp only [comp_apply, id_eq] at h3 h4
    rw [h3] at h2
    rw [comp_apply, comp_apply, ← h4, h2]
  have hA := hc.localInverse_isLocalDiffeomorphAt
  have hC : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ hρ.localInverse
      ((σ ∘ hc.localInverse) (c (halfLineMk 0, q))) := by
    rw [comp_apply, e0]
    exact hσ0 ▸ hρ.localInverse_isLocalDiffeomorphAt
  have hB := hσ.contMDiffAt.comp (c (halfLineMk 0, q)) hA.contMDiffAt
  refine ⟨(hC.contMDiffAt.comp _ hB).congr_of_eventuallyEq key, ?_⟩
  rw [key.mfderiv_eq, mfderiv_comp _ (hC.mdifferentiableAt hn) (hB.mdifferentiableAt hn),
    mfderiv_comp _ (hσ.mdifferentiable hn _) (hA.mdifferentiableAt hn)]
  rw [← e0] at hσd
  exact (hC.mfderivToContinuousLinearEquiv hn).bijective.comp
    (hσd.comp (hA.mfderivToContinuousLinearEquiv hn).bijective)

namespace IsGluedAlong

variable {c₁ : EuclideanHalfSpace 1 × Q → A} {c₂ : EuclideanHalfSpace 1 × Q → B} {j₁ : A → X}
  {j₂ : B → X}

/-- The two pieces may be exchanged. -/
theorem symm (h : IsGluedAlong I J c₁ c₂ j₁ j₂) : IsGluedAlong I J c₂ c₁ j₂ j₁ where
  isClosedEmbedding_left := h.isClosedEmbedding_right
  isClosedEmbedding_right := h.isClosedEmbedding_left
  cover := by rw [union_comm, h.cover]
  left_eq_right_iff b a := by
    rw [eq_comm, h.left_eq_right_iff]
    exact exists_congr fun _ => and_comm
  isLocalDiffeomorphAt_left := h.isLocalDiffeomorphAt_right
  isLocalDiffeomorphAt_right := h.isLocalDiffeomorphAt_left
  exists_coordinates q := by
    obtain ⟨ρ, hρ, h1⟩ := h.exists_coordinates q
    let N : (ℝ × Q) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × Q) :=
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.prodCongr (Diffeomorph.refl J Q ∞)
    have h0 : j₂ (c₂ (halfLineMk 0, q)) = j₁ (c₁ (halfLineMk 0, q)) :=
      ((h.left_eq_right_iff _ _).2 ⟨q, rfl, rfl⟩).symm
    refine ⟨N ∘ ρ, h0 ▸ hρ.comp (𝓘(ℝ, ℝ).prod J) (ℝ × Q) (N.isLocalDiffeomorph _),
      h1.mono fun p hp => ?_⟩
    rw [comp_apply, comp_apply, hp.1, hp.2]
    exact ⟨rfl, congrArg (fun t => (t, p.2)) (neg_neg _)⟩

/-- The copy of the first piece is smooth, with bijective differential. -/
theorem contMDiffAt_and_bijective (h : IsGluedAlong I J c₁ c₂ j₁ j₂)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₁) (a : A) :
    ContMDiffAt I I ∞ j₁ a ∧ Bijective (mfderiv I I j₁ a) := by
  by_cases ha : ∃ q, a = c₁ (halfLineMk 0, q)
  · obtain ⟨q, rfl⟩ := ha
    obtain ⟨ρ, hρ, h1⟩ := h.exists_coordinates q
    exact contMDiffAt_and_bijective_of_collar (neg_ne_zero.2 one_ne_zero) (hc _)
      h.isClosedEmbedding_left.continuous.continuousAt hρ (h1.mono fun p hp => by
        rw [hp.1, neg_one_mul])
  · have h1 := h.isLocalDiffeomorphAt_left a fun q hq => ha ⟨q, hq⟩
    exact ⟨h1.contMDiffAt, (h1.mfderivToContinuousLinearEquiv (by simp)).bijective⟩

/-- The boundary of the glued manifold consists of the boundary points of the two pieces at which
they are not glued. -/
theorem isBoundaryPoint_left_iff [BoundarylessManifold J Q] (h : IsGluedAlong I J c₁ c₂ j₁ j₂)
    (a : A) :
    I.IsBoundaryPoint (j₁ a) ↔ I.IsBoundaryPoint a ∧ ∀ q, a ≠ c₁ (halfLineMk 0, q) := by
  by_cases ha : ∃ q, a = c₁ (halfLineMk 0, q)
  · obtain ⟨q, rfl⟩ := ha
    obtain ⟨ρ, hρ, -⟩ := h.exists_coordinates q
    refine iff_of_false (fun h1 => ?_) fun h1 => h1.2 q rfl
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint ((hρ.isBoundaryPoint_iff (by simp)).1 h1)
  · have h1 : ∀ q, a ≠ c₁ (halfLineMk 0, q) := fun q hq => ha ⟨q, hq⟩
    rw [← (h.isLocalDiffeomorphAt_left a h1).isBoundaryPoint_iff (by simp)]
    exact (and_iff_left h1).symm

end IsGluedAlong

end Differential

end Manifold
