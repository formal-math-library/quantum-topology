/-
Gradient-like fields of balanced sutured manifolds exist.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Adapter
import Canon.Bridge.Proofs.Sutured.EndFlow.Extremum
import Canon.Bridge.Proofs.Sutured.EndFlow.Levels
import Canon.Bridge.Proofs.Sutured.EndFlow.SaddleCount
import Canon.Bridge.Proofs.Sutured.MorseHeight
import Canon.Lemmas.Sutured.Balanced
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Canon.Lemmas.Sutured.Spinc.BallForm

/-!
# A gradient-like field on a balanced sutured manifold

The Morse height of a balanced sutured manifold is slowed at the ends, its sources and sinks are
cancelled and its saddles are levelled.  Where nothing was changed the first field is kept, and
elsewhere the new field is speeded up again, so the boundary condition holds; the Euler
characteristics of the two sides give as many saddles of each index.

## Main results

* `Sutured.SuturedManifold.IsBalanced.exists_isGradientLike_of_levelled`
* `Sutured.SuturedManifold.IsBalanced.exists_isGradientLike`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.SuturedManifold

universe u

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open EndFlow in
/-- A change of a slowed field, speeded up again where it changed, is a field with the boundary
condition that increases the new height and has standard zeros where the changed field has linear
ones. -/
theorem exists_speeded_field {γ : SuturedManifold o} (hT : γ.tori = ∅) {P : Type u}
    [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {ι : P → M} {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ)
    (hρpos : ∀ t, 0 < ρ t ↔ |t| < 1) {f f' : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {v' : M → EuclideanSpace ℝ (Fin 3)} (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hbv : ∀ q, γ.IsBoundaryVector q (w q)) (hz : ∀ q, w q = 0 → ∃ k ≤ 3, HasStandardZero w q k)
    (hinc : IncreasesAlong w f γ.edges) (hρ1 : ∀ q, w q = 0 → ∀ᶠ r in 𝓝 q, ρ (f r) = 1)
    (h : IsEndPair ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f)
    (h' : IsEndPair ι v' f')
    (hc : IsChange ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f v' f') :
    ∃ w' : ∀ q : M, TangentSpace (𝓡∂ 3) q,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w' q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q, w' q = 0 ↔ ∃ y, pullField ι v' y = 0 ∧ ι y = q) ∧
      (∀ y k, Canon.IsLinearZero (pullField ι v') y k → HasStandardZero w' (ι y) k) ∧
      IncreasesAlong w' f' γ.edges ∧ (∀ q, γ.IsBoundaryVector q (w' q)) ∧
      (∀ y, w' (ι y) = (ρ (f (ι y)))⁻¹ • v' (ι y)) ∧ ∀ q ∉ range ι, w' q = w q := by
  classical
  have hι := h.isInteriorModel
  obtain ⟨K, hK, hKe⟩ := hc.exists_compact
  have hρi : ∀ y, 0 < ρ (f (ι y)) := fun y => (hρpos _).2 (h.abs_lt y)
  have hKc : IsClosed (ι '' K) := (hK.image hι.contMDiff.continuous).isClosed
  have hKb : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → q ∉ ι '' K := by
    rintro q hq ⟨y, -, rfl⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y) hq
  let w' : M → EuclideanSpace ℝ (Fin 3) := fun q =>
    if q ∈ ι '' K then (ρ (f q))⁻¹ • v' q else w q
  have hw'w : ∀ q ∉ ι '' K, w' q = w q := fun q hq => if_neg hq
  have hw'v : ∀ y, w' (ι y) = (ρ (f (ι y)))⁻¹ • v' (ι y) := fun y => by
    by_cases hy : ι y ∈ ι '' K
    · exact if_pos hy
    · refine (if_neg hy).trans ?_
      rw [(hKe _ hy).1]
      exact (inv_smul_smul₀ (hρi y).ne' (show EuclideanSpace ℝ (Fin 3) from w (ι y))).symm
  have hzero : ∀ y, w' (ι y) = 0 ↔ pullField ι v' y = 0 := fun y => by
    rw [hι.pullField_eq_zero_iff, hw'v, smul_eq_zero, or_iff_right (inv_ne_zero (hρi y).ne')]
  refine ⟨w', fun q => ?_, fun q => ⟨fun hq => ?_, ?_⟩, fun y k hk => ?_, fun q hq hne => ?_,
    fun q => ?_, hw'v, fun q hq => hw'w q fun h => hq (image_subset_range _ _ h)⟩
  · by_cases hq : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hq
      refine (((hρs.contMDiff.comp h.contMDiff_height).contMDiffAt.inv₀ (hρi y).ne').smul_section
        h'.contMDiff_field.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hι.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self y)]
      rintro _ ⟨z, rfl⟩
      exact congrArg _ (hw'v z)
    · exact hw.contMDiffAt.congr_of_eventuallyEq
        (by filter_upwards [hKc.isOpen_compl.mem_nhds hq] with r hr; rw [hw'w r hr])
  · by_cases hi : q ∈ range ι
    · obtain ⟨y, rfl⟩ := hi
      exact ⟨y, (hzero y).1 hq, rfl⟩
    · have hb : (𝓡∂ 3).IsBoundaryPoint q :=
        ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).2 fun hi' => hi (hι.range_eq.ge hi')
      exact absurd ((hw'w q (hKb q hb)).symm.trans hq) ((hbv q).ne_zero hb (by simp [hT]))
  · rintro ⟨y, hy, rfl⟩
    exact (hzero y).2 hy
  · obtain ⟨hy0, hev⟩ := hc.of_zero y (pullField_eq_zero_of_isLinearZero hk)
    have hwy : w (ι y) = 0 :=
      (smul_eq_zero.1 ((hι.pullField_eq_zero_iff _ y).1 hy0)).resolve_left (hρi y).ne'
    obtain ⟨j, hj, hj'⟩ := hz _ hwy
    have hnear : ∀ᶠ r in 𝓝 (ι y), w' r = w r ∧ v' r = w r := by
      rw [← hι.isOpenEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [hev, hι.contMDiff.continuous.continuousAt.eventually (hρ1 _ hwy)]
        with z hz' hρz
      have e : v' (ι z) = ρ (f (ι z)) • (show EuclideanSpace ℝ (Fin 3) from w (ι z)) := by
        rw [← hι.mfderiv_pullField v' z, hz', hι.mfderiv_pullField]
      refine ⟨(hw'v z).trans ?_, e.trans ?_⟩
      · rw [e, hρz, inv_one, one_smul, one_smul]
      · rw [hρz, one_smul]
    obtain rfl := Canon.IsLinearZero.unique hk
      (hj'.isLinearZero_pullField hι hj (hnear.mono fun r hr => hr.2))
    obtain ⟨U, hUw, hU, hyU⟩ := eventually_nhds_iff.1 (hnear.mono fun r hr => hr.1)
    exact hj'.congr_on_open hU hyU hUw
  · by_cases hqK : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hqK
      have hv : v' (ι y) ≠ 0 := fun h0 =>
        hne ((hzero y).2 ((hι.pullField_eq_zero_iff v' y).2 h0))
      refine lt_of_lt_of_eq (mul_pos (inv_pos.2 (hρi y)) (h'.increases _ hv)) ?_
      rw [hw'v]
      exact (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' (ι y)) _ _).symm
    · have hev : f' =ᶠ[𝓝 q] f :=
        eventually_of_mem (hKc.isOpen_compl.mem_nhds hqK) fun r hr => (hKe r hr).2
      rw [hw'w q hqK] at hne ⊢
      rw [hev.mfderiv_eq]
      exact hinc q hq hne
  · by_cases hqK : q ∈ ι '' K
    · refine ⟨fun hp => absurd hqK (hKb q ?_), fun hm => absurd hqK (hKb q ?_),
        fun i z t _ he => absurd hqK (hKb q (he ▸ γ.collar_subset i (mem_range_self _)))⟩
      · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hp.1)))
      · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hm.1)))
    · rw [hw'w q hqK]
      exact hbv q

end

open EndFlow in
/-- A levelled change of a slowed field with saddles only, speeded up again, is gradient-like. -/
theorem IsBalanced.exists_isGradientLike_of_levelled {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (hγ : γ.IsBalanced) {P : Type}
    [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {ι : P → M} {ρ : ℝ → ℝ} (hρs : ContDiff ℝ ∞ ρ)
    (hρpos : ∀ t, 0 < ρ t ↔ |t| < 1) {f f₂ : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {v' : M → EuclideanSpace ℝ (Fin 3)} (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hbv : ∀ q, γ.IsBoundaryVector q (w q)) (hz : ∀ q, w q = 0 → ∃ k ≤ 3, HasStandardZero w q k)
    (hinc : IncreasesAlong w f γ.edges) (hρ1 : ∀ q, w q = 0 → ∀ᶠ r in 𝓝 q, ρ (f r) = 1)
    (hpair : IsEndPair ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f)
    (hmiff : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hpiff : ∀ q, f q = 1 ↔ q ∈ γ.rPlus)
    (hs : ∀ i z, f (γ.suture i z) = 0) (h₂ : IsEndPair ι v' f₂)
    (hc : IsChange ι (fun q => ρ (f q) • (show EuclideanSpace ℝ (Fin 3) from w q)) f v' f₂)
    (hsad : ∀ y, pullField ι v' y = 0 →
      Canon.IsLinearZero (pullField ι v') y 1 ∨ Canon.IsLinearZero (pullField ι v') y 2)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hfa : ∀ y, Canon.IsLinearZero (pullField ι v') y 1 → f₂ (ι y) = α)
    (hfb : ∀ y, Canon.IsLinearZero (pullField ι v') y 2 → f₂ (ι y) = β) :
    ∃ (d : ℕ) (w₂ : ∀ q : M, TangentSpace (𝓡∂ 3) q) (a b : Fin d → P),
      IsGradientLike γ w₂ f₂ (fun i => ι (a i)) (fun j => ι (b j)) ∧
      range a = {y | Canon.IsLinearZero (pullField ι v') y 1} ∧
      range b = {y | Canon.IsLinearZero (pullField ι v') y 2} ∧
      ((∀ y, w₂ (ι y) = (ρ (f (ι y)))⁻¹ • v' (ι y)) ∧ ∀ q ∉ range ι, w₂ q = w q) ∧
      (∀ q, f₂ q = -1 ↔ q ∈ γ.rMinus) ∧ ∀ q, f₂ q = 1 ↔ q ∈ γ.rPlus := by
  have hT := hγ.tori_eq_empty
  have hι := hpair.isInteriorModel
  obtain ⟨w₂, hw₂s, hzero, hsaddle, hinc₂, hbv₂, hw₂v, hw₂b⟩ :=
    exists_speeded_field hT hρs hρpos hw hbv hz hinc hρ1 hpair h₂ hc
  obtain ⟨K, -, hKe⟩ := hc.exists_compact
  -- the sides are still the ends
  have hiff : ∀ r : ℝ, |r| = 1 → ∀ q, f₂ q = r ↔ f q = r := fun r hr q => by
    by_cases hq : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hq
      exact iff_of_false (fun e => (h₂.abs_lt y).ne (e ▸ hr))
        fun e => (hpair.abs_lt y).ne (e ▸ hr)
    · rw [(hKe q hq).2]
  have hm₂ : ∀ q, f₂ q = -1 ↔ q ∈ γ.rMinus := fun q =>
    (hiff (-1) (by norm_num) q).trans (hmiff q)
  have hp₂ : ∀ q, f₂ q = 1 ↔ q ∈ γ.rPlus := fun q => (hiff 1 abs_one q).trans (hpiff q)
  -- the saddles
  set A := {y | Canon.IsLinearZero (pullField ι v') y 1}
  set B := {y | Canon.IsLinearZero (pullField ι v') y 2}
  have hA : A.Finite := h₂.finite_zero.subset fun y hy => pullField_eq_zero_of_isLinearZero hy
  have hB : B.Finite := h₂.finite_zero.subset fun y hy => pullField_eq_zero_of_isLinearZero hy
  have hcard : A.ncard = B.ncard := h₂.card_one_eq_card_two hγ hm₂ hp₂ hsad
  have := hA.to_subtype
  have := hB.to_subtype
  let eA : Fin A.ncard ≃ A := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq A)).symm
  let eB : Fin A.ncard ≃ B :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq B).trans hcard.symm)).symm
  have hinj := hι.isOpenEmbedding.injective
  refine ⟨A.ncard, w₂, fun i => (eA i).1, fun j => (eB j).1,
    ⟨hw₂s, h₂.contMDiff_height, ⟨?_, ?_, ?_⟩, fun q => ⟨fun hq => ?_, ?_⟩, fun i => ⟨?_, ?_⟩,
      fun j => ⟨?_, ?_⟩, ⟨fun q => abs_le.1 (h₂.abs_le q), fun q hq => (hm₂ q).2 hq,
        fun q hq => (hp₂ q).2 hq, fun i z => ?_⟩, hinc₂, hbv₂⟩,
    ?_, ?_, ⟨hw₂v, hw₂b⟩, hm₂, hp₂⟩
  · exact hinj.comp (Subtype.val_injective.comp eA.injective)
  · exact hinj.comp (Subtype.val_injective.comp eB.injective)
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have e : ((eB j).1 : P) = (eA i).1 := hinj hj
    exact absurd (Canon.IsLinearZero.unique (eA i).2 (e ▸ (eB j).2)) (by norm_num)
  · obtain ⟨y, hy, rfl⟩ := (hzero q).1 hq
    rcases hsad y hy with h | h
    · exact Or.inl ⟨eA.symm ⟨y, h⟩, by simp⟩
    · exact Or.inr ⟨eB.symm ⟨y, h⟩, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hzero _).2 ⟨_, pullField_eq_zero_of_isLinearZero (eA i).2, rfl⟩
    · exact (hzero _).2 ⟨_, pullField_eq_zero_of_isLinearZero (eB j).2, rfl⟩
  · exact hsaddle _ 1 (eA i).2
  · exact (hfa _ (eA i).2).trans_lt hα.2
  · exact hsaddle _ 2 (eB j).2
  · exact hβ.1.trans_eq (hfb _ (eB j).2).symm
  · refine (hKe _ fun ⟨y, _, hy⟩ => ?_).2.trans (hs i z)
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (γ.suture i z)).1 (hy ▸ hι.mem_interior y)
      (γ.collar_subset i (mem_range_self (z, 0)))
  · exact Set.ext fun y => ⟨by rintro ⟨i, rfl⟩; exact (eA i).2,
      fun hy => ⟨eA.symm ⟨y, hy⟩, by simp⟩⟩
  · exact Set.ext fun y => ⟨by rintro ⟨j, rfl⟩; exact (eB j).2,
      fun hy => ⟨eB.symm ⟨y, hy⟩, by simp⟩⟩

open EndFlow in
/-- A balanced sutured manifold has a gradient-like field with all zeros of index one at one height
and all of index two at another. -/
theorem IsBalanced.exists_isGradientLike {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (hγ : γ.IsBalanced) :
    ∃ (d : ℕ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (a b : Fin d → M) (α β : ℝ),
      IsGradientLike γ w f a b ∧ α ∈ Ioo (-1 : ℝ) 0 ∧ β ∈ Ioo (0 : ℝ) 1 ∧
        (∀ i, f (a i) = α) ∧ ∀ j, f (b j) = β := by
  have hT := hγ.tori_eq_empty
  obtain ⟨f, w, hf, hw, ⟨hm, hp, hs⟩, hI, hint, hbv, hfin, hz, hinc⟩ := γ.exists_morseHeight hT
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨ρ, hρs, -, hρpos, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed hT hι hf hw hm hp hI hint hbv hfin
      (fun q hq => (hz q hq).imp fun k h => ⟨h.1, h.2.hasStandardZero⟩) hinc
  obtain ⟨v₁, f₁, h₁, hc₁, hlo, hhi, hsad⟩ := hpair.exists_no_extremum
    (fun z => (hγ.exists_mem_connectedComponent z).1.imp fun b hb => ⟨hb.1, hm b hb.2⟩)
    (fun z => (hγ.exists_mem_connectedComponent z).2.imp fun b hb => ⟨hb.1, hp b hb.2⟩)
  obtain ⟨f₂, α, β, h₂, hc₂, hα, hβ, hfa, hfb⟩ := h₁.exists_levelled_height hsad hlo hhi
  obtain ⟨d, w₂, a, b, hgl, ha, hb, -⟩ := hγ.exists_isGradientLike_of_levelled hρs hρpos hw hbv
    (fun q hq => (hz q hq).imp fun k h => ⟨h.1, h.2.hasStandardZero⟩)
    hinc hρ1 hpair hmiff hpiff hs h₂ (hc₁.trans hc₂) hsad hα hβ hfa hfb
  exact ⟨d, w₂, f₂, fun i => ι (a i), fun j => ι (b j), α, β, hgl, hα, hβ,
    fun i => hfa _ (ha.subset (mem_range_self i)), fun j => hfb _ (hb.subset (mem_range_self j))⟩

end Sutured.SuturedManifold
