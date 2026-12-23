/-
The pieces of a glued oriented manifold are oriented in one way.
-/
import Canon.Lemmas.Bordism.SeamTopology
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Gluings along a face, without orientations

Let two manifolds be glued along a face which has a collar in each of them, all without
orientations.  The two inclusions have bijective differentials, on the face too.  So every
orientation of the glued manifold comes from exactly one orientation of each of the pieces.

## Main results

* `BordismB.existsUnique_isSeamGluing`: the orientations of the pieces.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}

/-- The coordinate of the half line has the coordinate of the line as its differential. -/
private theorem hasMFDerivAt_halfLineCoord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨continuous_halfLineCoord.continuousAt, ?_⟩
  have key : ∀ u ∈ range (𝓡∂ 1),
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) p halfLineCoord u = u 0 := by
    rintro _ ⟨q, rfl⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, ModelWithCorners.left_inv]
    rfl
  exact (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin key)
      (key _ ⟨chartAt (EuclideanHalfSpace 1) p p, rfl⟩)

/-- A map which, through a collar, is one half of a two-sided collar is smooth on the face and has
a bijective differential there. -/
theorem contMDiffAt_and_bijective_of_collar {j : A → X} {c : EuclideanHalfSpace 1 × F → A}
    {β : ℝ × F → X} {σ : ℝ} {y : F} (hc : IsFaceCollar I J c)
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β (0, y)) (hσ : σ ≠ 0)
    (h : ∀ q, β (σ * halfLineCoord q.1, q.2) = j (c q)) :
    ContMDiffAt I I ∞ j (c (halfLineMk 0, y)) ∧
      Bijective (mfderiv I I j (c (halfLineMk 0, y))) := by
  have hcl := hc.isLocalDiffeomorphAt y
  let ν : EuclideanHalfSpace 1 × F → ℝ × F := Prod.map (fun t => σ * halfLineCoord t) id
  have hν : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ∞ ν :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_halfLineCoord).prodMap contMDiff_id
  have hν0 : ν (halfLineMk 0, y) = (0, y) := by
    simp [ν, halfLineCoord_mk_of_nonneg le_rfl]
  have he : j ∘ c = β ∘ ν := funext fun q => (h q).symm
  have hβ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β (ν (halfLineMk 0, y)) := hν0 ▸ hβ
  have hj : ContMDiffAt I I ∞ j (c (halfLineMk 0, y)) :=
    IsSeamGluing.contMDiffAt_of_comp_collar hcl (he ▸ hβ'.contMDiffAt.comp _ hν.contMDiffAt)
  refine ⟨hj, ?_⟩
  have hd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t => σ * halfLineCoord t) (halfLineMk 0)
      (σ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :=
    (hasMFDerivAt_halfLineCoord (halfLineMk 0)).const_smul σ
  have hνb : Bijective (mfderiv ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ν (halfLineMk 0, y)) := by
    rw [(hd.prodMap (p := (halfLineMk 0, y)) (hasMFDerivAt_id y)).mfderiv, hd.mfderiv, mfderiv_id]
    show Bijective (Prod.map (fun v : EuclideanSpace ℝ (Fin 1) => σ * v 0) (id : E' → E'))
    refine Bijective.prodMap ⟨fun v w hvw => PiLp.ext fun i => ?_, fun t => ?_⟩ bijective_id
    · rw [Subsingleton.elim i 0]
      exact mul_left_cancel₀ hσ hvw
    · refine ⟨EuclideanSpace.single 0 (σ⁻¹ * t), ?_⟩
      show σ * (EuclideanSpace.single (0 : Fin 1) (σ⁻¹ * t) : EuclideanSpace ℝ (Fin 1)) 0 = t
      simp [hσ]
  have hb := (hβ'.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hνb
  have h₁ := mfderiv_comp (halfLineMk 0, y) (hβ'.mdifferentiableAt (by simp))
    (hν.mdifferentiable (by simp) _)
  rw [← he, mfderiv_comp (halfLineMk 0, y) (hj.mdifferentiableAt (by simp))
    (hcl.mdifferentiableAt (by simp))] at h₁
  refine (Bijective.of_comp_iff _ (hcl.mfderivToContinuousLinearEquiv (by simp)).bijective).1 ?_
  have h₂ : mfderiv I I j (c (halfLineMk 0, y)) ∘ mfderiv ((𝓡∂ 1).prod J) I c (halfLineMk 0, y) =
      mfderiv (𝓘(ℝ, ℝ).prod J) I β (ν (halfLineMk 0, y)) ∘
        mfderiv ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ν (halfLineMk 0, y) :=
    funext fun v => DFunLike.congr_fun h₁ v
  exact h₂ ▸ hb

/-- The points of a face are limits of points off the face. -/
theorem IsFaceCollar.mem_closure_compl {c : EuclideanHalfSpace 1 × F → A}
    (hc : IsFaceCollar I J c) (y : F) :
    c (halfLineMk 0, y) ∈ closure (c '' {p | p.1.1 0 = 0})ᶜ := by
  have ht : Tendsto (fun s : ℝ => ((halfLineMk s, y) : EuclideanHalfSpace 1 × F)) (𝓝[>] 0)
      (𝓝 (halfLineMk 0, y)) :=
    ((continuous_halfLineMk.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto
    ((hc.isLocalDiffeomorphAt y).contMDiffAt.continuousAt.tendsto.comp ht) ?_
  filter_upwards [ht.eventually (hc.eventually_notMem_face y), self_mem_nhdsWithin] with s hs hs0
  rintro ⟨⟨t, z⟩, hz, he⟩
  obtain rfl : t = halfLineMk 0 := halfLine_ext (hz.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
  have := hs z he.symm
  rw [halfLineCoord_mk_of_nonneg (le_of_lt hs0)] at this
  exact (ne_of_gt hs0) this

/-- **A glued oriented manifold orients its pieces.**  If `j₁ : A → X` and `j₂ : B → X` present the
manifold `X` as `A` and `B` glued along the face `F`, without orientations, then for every
orientation of `X` there is exactly one orientation of `A` and one of `B` for which they present
the oriented manifold `X` as a gluing. -/
theorem existsUnique_isSeamGluing [FiniteDimensional ℝ E] [IsManifold J ∞ F] [IsManifold I ∞ A]
    [IsManifold I ∞ B] [IsManifold I ∞ X] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B} {j₁ : A → X}
    {j₂ : B → X} (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hi₁ : Injective j₁)
    (hi₂ : Injective j₂) (hcov : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    (hl₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₁ a)
    (hl₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₂ b)
    (hβ : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂) (0, y))
    (hc₁ : IsFaceCollar I J c₁) (hc₂ : IsFaceCollar I J c₂) (oX : Manifold.Orientation I X) :
    ∃! o : Manifold.Orientation I A × Manifold.Orientation I B,
      IsSeamGluing I J c₁ c₂ o.1 o.2 oX j₁ j₂ := by
  have key : ∀ {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
      {c : EuclideanHalfSpace 1 × F → P} {j : P → X} {σ : ℝ}, IsFaceCollar I J c → σ ≠ 0 →
      (∀ q, seamBicollar c₁ c₂ j₁ j₂ (σ * halfLineCoord q.1, q.2) = j (c q)) →
      (∀ a, a ∉ c '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j a) →
      ∃ o : Manifold.Orientation I P, o.Preserves oX j ∧ ∀ o' : Manifold.Orientation I P,
        (∀ a, a ∉ c '' {p | p.1.1 0 = 0} → o'.PreservesAt oX j a) → o' = o := by
    intro P _ _ _ c j σ hc hσ hb hl
    have hd : ∀ a, ContMDiffAt I I ∞ j a ∧ Bijective (mfderiv I I j a) := fun a => by
      by_cases ha : a ∈ c '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
        obtain rfl : t = halfLineMk 0 :=
          halfLine_ext (ht.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
        exact contMDiffAt_and_bijective_of_collar hc (hβ y) hσ hb
      · exact ⟨(hl a ha).contMDiffAt,
          ((hl a ha).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
    have hj : ContMDiff I I 1 j := fun a => (hd a).1.of_le (by simp)
    refine ⟨oX.comap j hj fun a => (hd a).2, Orientation.preserves_comap _ _ _ _, fun o' ho' =>
      Orientation.eq_comap_of_preserves hj (fun a => (hd a).2) fun a => ?_⟩
    by_cases ha : a ∈ c '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
      obtain rfl : t = halfLineMk 0 :=
        halfLine_ext (ht.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
      exact Orientation.preservesAt_of_mem_closure (hj _) (hd _).2
        (closure_mono (fun a ha => ho' a ha) (hc.mem_closure_compl y))
    · exact ho' a ha
  obtain ⟨oA, hA, hA'⟩ := key hc₁ (σ := -1) (by norm_num)
    (fun q => by rw [neg_one_mul, seamBicollar_neg_coord]) hl₁
  obtain ⟨oB, hB, hB'⟩ := key hc₂ (σ := 1) one_ne_zero (fun q => by
    obtain ⟨t, y⟩ := q
    rw [one_mul, seamBicollar]
    split_ifs with ht
    · have h0 : halfLineCoord t = 0 := le_antisymm ht (halfLineCoord_nonneg t)
      obtain rfl : t = halfLineMk 0 := by rw [← h0, halfLineMk_coord]
      rw [h0, neg_zero]
      exact (hmeet _ _).2 ⟨y, rfl, rfl⟩
    · rw [halfLineMk_coord]) hl₂
  exact ⟨(oA, oB), ⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hmeet⟩, fun a ha => ⟨hl₁ a ha, hA a⟩,
    fun b hb => ⟨hl₂ b hb, hB b⟩, hβ, hc₁, hc₂⟩, fun o ho =>
      Prod.ext (hA' _ fun a ha => (ho.2.2.2.1 a ha).2) (hB' _ fun b hb => (ho.2.2.2.2.1 b hb).2)⟩

end BordismB
