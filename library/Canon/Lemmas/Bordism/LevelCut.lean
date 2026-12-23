/-
A bordism cut at a regular level of any function with the ends as extreme levels.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.RegularBicollar
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Cutting at a regular level

A smooth function on a bordism which is zero on the incoming and one on the outgoing end cuts the
bordism at any regular value between zero and one.
The two parts are immersed onto the two sides of the level, orientations preserved also on the
seam; nothing is asked of the critical points or of the function near the ends.

## Main results

* `BordismB.exists_cut_of_regular_level`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- The negative and the positive parameter of a collar have injective differential. -/
theorem injective_mfderiv_signed_halfLine {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L] {σ : ℝ} (hσ : σ ≠ 0)
    (p : EuclideanHalfSpace 1 × L) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun q : EuclideanHalfSpace 1 × L => (σ * halfLineCoord q.1, q.2)) p) := by
  have h : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun q : EuclideanHalfSpace 1 × L => (σ * halfLineCoord q.1, q.2)) p
      (((σ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin m)))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _)) := by
    have h1 := ((hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 m)
      p)).const_smul σ
    exact h1.prodMk (hasMFDerivAt_snd p)
  rw [h.mfderiv]
  intro v w e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  refine Prod.ext ?_ e2
  ext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ hσ e1

/-- A map which on a collar is a signed parameter followed by a bicollar has injective
differential at the points of the collar. -/
theorem injective_mfderiv_of_comp_collar {A L : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A]
    [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]
    {c : EuclideanHalfSpace 1 × L → A} {j : A → W.carrier} {β : ℝ × L → W.carrier} {σ : ℝ}
    (hσ : σ ≠ 0) {p : EuclideanHalfSpace 1 × L}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c p)
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j)
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
      (σ * halfLineCoord p.1, p.2))
    (heq : j ∘ c =ᶠ[𝓝 p] fun q => β (σ * halfLineCoord q.1, q.2)) :
    Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j (c p)) := by
  have hs : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun q : EuclideanHalfSpace 1 × L => (σ * halfLineCoord q.1, q.2)) p :=
    ((((hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)).const_smul σ).prodMk
      (hasMFDerivAt_snd p)).mdifferentiableAt
  have e := heq.mfderiv_eq (I := (𝓡∂ 1).prod (𝓡 m)) (I' := 𝓡∂ (m + 1))
  rw [mfderiv_comp p (hj.mdifferentiable (by simp) _) (hc.mdifferentiableAt (by simp)),
    show (fun q : EuclideanHalfSpace 1 × L => β (σ * halfLineCoord q.1, q.2)) =
      β ∘ fun q => (σ * halfLineCoord q.1, q.2) from rfl,
    mfderiv_comp p (hβ.mdifferentiableAt (by simp)) hs] at e
  intro v w h
  obtain ⟨v', rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨w', rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective w
  refine congrArg _ ((injective_mfderiv_signed_halfLine hσ p) ?_)
  exact (hβ.mfderivToContinuousLinearEquiv (by simp)).injective
    ((DFunLike.congr_fun e v').symm.trans (h.trans (DFunLike.congr_fun e w')))

/-- An immersion which preserves orientation at the interior points preserves it everywhere. -/
theorem preserves_of_interior {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) A} {j : A → W.carrier}
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j x))
    (hint : ∀ x, (𝓡∂ (m + 1)).IsInteriorPoint x → o.PreservesAt W.orientation j x) :
    o.Preserves W.orientation j := by
  have : IsManifold (𝓡∂ (m + 1)) 1 A := IsManifold.of_le (n := ∞) (by simp)
  refine Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
  refine Orientation.preservesAt_of_mem_closure ((hj x).of_le (by simp))
    ⟨hd x, ?_⟩ ?_
  · let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j x
    exact (LinearMap.injective_iff_surjective (K := ℝ) (f := D.toLinearMap)).1 (hd x)
  · exact closure_mono (fun y hy => hint y hy) ((𝓡∂ (m + 1)).dense_interior x)

/-- **Cutting at a regular level.**  A smooth function which is zero on the incoming and one on
the outgoing end cuts a bordism at a regular value between into two bordisms immersed onto the two
sides of the level, with the orientations preserved. -/
theorem exists_cut_of_regular_level (f : W.carrier → ℝ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : ∀ x, f (W.inEnd x) = 0) (h1 : ∀ y, f (W.outEnd y) = 1) {c : ℝ} (hc₀ : 0 < c)
    (hc₁ : c < 1)
    (hreg : ∀ x, f x = c → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (W₁ : BordismB M L) (W₂ : BordismB L N)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier),
      IsGluing W₁ W₂ W j₁ j₂ ∧
      (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ ∧
        ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ x)) ∧
      (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧
        ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ x)) ∧
      (W₁.orientation.Preserves W.orientation j₁ ∧ W₂.orientation.Preserves W.orientation j₂) ∧
      (range j₁ = {x | f x ≤ c} ∧ range j₂ = {x | c ≤ f x}) ∧
      ((∀ x, j₁ (W₁.inEnd x) = W.inEnd x) ∧ (∀ y, j₂ (W₂.outEnd y) = W.outEnd y) ∧
        ∀ z, j₁ (W₁.outEnd z) = j₂ (W₂.inEnd z)) ∧
      ∀ z, f (j₁ (W₁.outEnd z)) = c := by
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hint₀ : ∀ x, f x ∈ Ioo (0 : ℝ) 1 → (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx => by
    refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
    have hb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩ <;>
      obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht)
    · exact hx.1.ne' (h0 y)
    · exact hx.2.ne (h1 y)
  obtain ⟨L, δ, β, hδ, hδ0, hδ1, hβ, hβinj, hβo, hfβ, hcover⟩ :=
    exists_bicollar_of_regular W hf hint₀ hc₀ hc₁ hreg
  obtain ⟨εi, hεi, hin⟩ := exists_forall_halfLineCoord_lt_mem
    ((isOpen_Iio (a := c - δ)).preimage (hf.continuous.comp
      W.isLocalDiffeomorph_inCollar.contMDiff.continuous)) fun x => by
      show f (W.inEnd x) < c - δ
      rw [h0]
      linarith
  obtain ⟨εo, hεo, hout⟩ := exists_forall_halfLineCoord_lt_mem
    ((isOpen_Ioi (a := c + δ)).preimage (hf.continuous.comp
      W.isLocalDiffeomorph_outCollar.contMDiff.continuous)) fun x => by
      show c + δ < f (W.outEnd x)
      rw [h1]
      linarith
  obtain ⟨W₁, W₂, j₁, j₂, hG, hj₁, hj₂, hr₁, hr₂, ⟨ε₁, hε₁, hb₁⟩, ε₂, hε₂, hb₂⟩ :=
    exists_isGluing_both_of_bicollar W β (fun x => f x - c) hδ
      (hf.continuous.sub continuous_const) hβ hβinj hβo
      (fun p hp => by rw [hfβ p hp]; ring)
      hcover
      ⟨εi, hεi, fun p hp => by linarith [show f (W.inCollar p) < c - δ from hin p hp]⟩
      ⟨εo, hεo, fun p hp => by linarith [show c + δ < f (W.outCollar p) from hout p hp]⟩
  obtain ⟨ε, hε, hG₁⟩ := hG.exists_inCollar
  obtain ⟨ε', hε', hG₂⟩ := hG.exists_outCollar
  have hopen : ∀ (ε : ℝ) (p : EuclideanHalfSpace 1 × L.carrier), halfLineCoord p.1 < ε →
      ∀ᶠ q in 𝓝 p, halfLineCoord q.1 < ε := fun ε p hp =>
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp
  have hd₁ : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ x) := fun x => by
    by_cases hx : x ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : halfLineCoord p.1 = 0 := hp
      refine injective_mfderiv_of_comp_collar (σ := -1) (β := β) (by norm_num)
        (W₁.isLocalDiffeomorph_outCollar p) hj₁ (hβ _ ?_) ?_
      · simpa [hp'] using hδ
      · filter_upwards [hopen ε₁ p (by rw [hp']; exact hε₁)] with q hq
        rw [comp_apply, hb₁ q hq, neg_one_mul]
        rfl
    · exact ((hG.isLocalDiffeomorphAt_left x hx).mfderivToContinuousLinearEquiv
        (by simp)).injective
  have hd₂ : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ x) := fun x => by
    by_cases hx : x ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : halfLineCoord p.1 = 0 := hp
      refine injective_mfderiv_of_comp_collar (σ := 1) (β := β) one_ne_zero
        (W₂.isLocalDiffeomorph_inCollar p) hj₂ (hβ _ ?_) ?_
      · simpa [hp'] using hδ
      · filter_upwards [hopen ε₂ p (by rw [hp']; exact hε₂)] with q hq
        rw [comp_apply, hb₂ q hq, one_mul]
        rfl
    · exact ((hG.isLocalDiffeomorphAt_right x hx).mfderivToContinuousLinearEquiv
        (by simp)).injective
  have hseam : ∀ z, j₁ (W₁.outEnd z) = j₂ (W₂.inEnd z) := fun z =>
    (hG.eq_iff _ _).2 ⟨z, rfl, rfl⟩
  refine ⟨L, W₁, W₂, j₁, j₂, hG, ⟨hj₁, hd₁⟩, ⟨hj₂, hd₂⟩,
    ⟨preserves_of_interior hj₁ hd₁ fun x hx => hG.preservesAt_left x fun hm => ?_,
      preserves_of_interior hj₂ hd₂ fun x hx => hG.preservesAt_right x fun hm => ?_⟩,
    ⟨hr₁.trans (Set.ext fun x => sub_nonpos (a := f x) (b := c)),
      hr₂.trans (Set.ext fun x => sub_nonneg (a := f x) (b := c))⟩,
    ⟨fun x => hG₁ _ (hz.trans_lt hε), fun y => hG₂ _ (hz.trans_lt hε'), hseam⟩, fun z => ?_⟩
  · exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (show x ∈ (𝓡∂ (m + 1)).boundary W₁.carrier from W₁.boundary_eq ▸ Or.inr hm)
  · exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (show x ∈ (𝓡∂ (m + 1)).boundary W₂.carrier from W₂.boundary_eq ▸ Or.inl hm)
  · show f (j₁ (W₁.outCollar (halfLineMk 0, z))) = c
    rw [hb₁ _ (hz.trans_lt hε₁), hfβ _ (by simpa [hz] using hδ)]
    simp [hz]

end BordismB

end
