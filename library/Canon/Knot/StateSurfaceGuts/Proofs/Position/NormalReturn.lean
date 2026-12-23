/-
No arc of a middle disc returns to the side it starts on.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalWords
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# No returning arcs

Let a strip over the line, the unrolling of a band, carry an arc from its lower side back to it
into the middle of a slab.  Just beside the disc the stretch of the side between the two ends is
homotopic to a path off the middle discs, so its word is trivial; but it meets a middle disc.
So there is no such arc when the side never crosses a disc back directly.

## Main results

* `SkeinStructure.Guts.IsSideCurve.false_of_return`: the contradiction.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.IsSideCurve

open DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P T : Set X} {γ : ℝ → X} {J : Set ℝ}
  {m : ℕ} {D : DiscSystem P m}

/-- A map of a simply connected space carries paths with the same ends to homotopic paths. -/
private theorem homotopic_of_simplyConnected {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {Z : Type*} [TopologicalSpace Z] (F : C(Y, Z)) {x y : Y}
    (p q : Path x y) : (p.map F.continuous).Homotopic (q.map F.continuous) :=
  (SimplyConnectedSpace.paths_homotopic p q).map F

/-- An arc of a middle disc cannot leave a side and return to it, ordered along it. -/
private theorem false_of_return_lt (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hback : ∀ (i : Fin m) (z₁ z₂ : closedBall (0 : ℂ) 1) (d : Bool) (τ₁ τ₂ : ℝ → ℝ),
      D.IsCrossingInterval γ J i z₁ d τ₁ → D.IsCrossingInterval γ J i z₂ (!d) τ₂ →
      τ₁ 0 < τ₂ 0 → ∃ r ∈ Ioo (τ₁ 0) (τ₂ 0), γ r ∈ D.middle)
    (F : C(ℝ × I, X)) {e : I} (hF : ∀ s, F (s, e) = γ s) {i : Fin m}
    (α : C(I, closedBall (0 : ℂ) 1)) (θ : C(I, ℝ)) (v : C(I, I)) (h0 : v 0 = e) (h1 : v 1 = e)
    (hlift : ∀ s, F (θ s, v s) = D.slab i (α s, 0)) (hJ0 : θ 0 ∈ J) (hJ1 : θ 1 ∈ J)
    (hlt : θ 0 < θ 1) : False := by
  have hmid : ∀ s, γ (θ s) = D.slab i (α s, 0) → γ (θ s) ∈ D.middle := fun s h => by
    rw [h]
    exact mem_iUnion.2 ⟨i, _, rfl, rfl⟩
  have he0 : γ (θ 0) = D.slab i (α 0, 0) := by rw [← hF, ← h0, hlift]
  have he1 : γ (θ 1) = D.slab i (α 1, 0) := by rw [← hF, ← h1, hlift]
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have mn : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨d₀, τ₀, hτ₀, e₀⟩ := hγ.exists_crossingInterval hk hwid hJ0 m0 he0
  obtain ⟨d₁, τ₁, hτ₁, e₁⟩ := hγ.exists_crossingInterval hk hwid hJ1 m0 he1
  rw [mul_zero] at e₀ e₁
  obtain ⟨hc₀, hmono₀, hJ₀, -, hγ₀⟩ := id hτ₀
  obtain ⟨hc₁, hmono₁, hJ₁, -, hγ₁⟩ := id hτ₁
  -- the height beside the disc
  set t : ℝ := height d₀ * (-1) with ht
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ Icc (-1 : ℝ) 1, height d₁ * w = t := by
    refine ⟨height d₁ * t, ?_, ?_⟩
    · cases d₀ <;> cases d₁ <;> norm_num [ht, height]
    · cases d₀ <;> cases d₁ <;> norm_num [ht, height]
  have htne : t ≠ 0 := by cases d₀ <;> norm_num [ht, height]
  -- the two points beside the disc, one before the first end, one after it
  set A := τ₀ (-1)
  set B := τ₁ w
  have hA : A < θ 0 := e₀ ▸ hmono₀ mn m0 (by norm_num)
  have hB : θ 0 < B := by
    by_contra! hle
    rcases le_total w 0 with h | h
    · obtain ⟨u, hu, hue⟩ := intermediate_value_Icc h
        (hc₁.mono (Icc_subset_Icc hw.1 (by norm_num))) ⟨hle, e₁ ▸ hlt.le⟩
      have := eq_of_mem_middle hτ₁ ⟨hw.1.trans hu.1, by linarith [hu.2]⟩
        (by rw [hue]; exact hmid 0 he0)
      rw [this, e₁] at hue
      exact hlt.ne' hue
    · have := hmono₁.monotoneOn m0 hw h
      linarith [e₁]
  have hAm : γ A ∉ D.middle := fun h => by linarith [eq_of_mem_middle hτ₀ mn h]
  have hBm : γ B ∉ D.middle := fun h => by
    have := eq_of_mem_middle hτ₁ hw h
    rw [this, mul_zero] at hwt
    exact htne hwt.symm
  -- maps out of simply connected spaces
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let S : C(closedBall (0 : ℂ) 1 × ℝ, X) := ⟨D.slab i, (D.isOpenEmbedding_slab i).continuous⟩
  -- the straight stretch and its detour
  let δ : Path ((A, e) : ℝ × I) (B, e) :=
    ⟨⟨fun r => (A + (r : ℝ) * (B - A), e), by fun_prop⟩, by simp, by simp⟩
  have hl : ∀ r : I, (r : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  let p₁ : Path ((A, e) : ℝ × I) (θ 0, v 0) :=
    ⟨⟨fun r => (τ₀ ((r : ℝ) - 1), e), (hc₀.comp_continuous (by fun_prop) hl).prodMk continuous_const⟩,
      by simp [A], by simp [e₀, h0]⟩
  let p₂ : Path ((θ 0, v 0) : ℝ × I) (θ 1, v 1) :=
    ⟨⟨fun r => (θ r, v r), by fun_prop⟩, rfl, rfl⟩
  have hwr : ∀ r : I, (r : ℝ) * w ∈ Icc (-1 : ℝ) 1 := fun r =>
    ⟨by nlinarith [r.2.1, r.2.2, hw.1], by nlinarith [r.2.1, r.2.2, hw.2]⟩
  let p₃ : Path ((θ 1, v 1) : ℝ × I) (B, e) :=
    ⟨⟨fun r => (τ₁ ((r : ℝ) * w), e), (hc₁.comp_continuous (by fun_prop) hwr).prodMk
      continuous_const⟩, by simp [e₁, h1], by simp [B]⟩
  let g₁ : Path ((α 0, t) : closedBall (0 : ℂ) 1 × ℝ) (α 0, 0) :=
    ⟨⟨fun r => (α 0, height d₀ * ((r : ℝ) - 1)), by fun_prop⟩, by simp [ht], by simp⟩
  let g₂ : Path ((α 0, 0) : closedBall (0 : ℂ) 1 × ℝ) (α 1, 0) :=
    ⟨⟨fun r => (α r, 0), by fun_prop⟩, rfl, rfl⟩
  let g₃ : Path ((α 1, 0) : closedBall (0 : ℂ) 1 × ℝ) (α 1, t) :=
    ⟨⟨fun r => (α 1, height d₁ * ((r : ℝ) * w)), by fun_prop⟩, by simp, by simp [hwt]⟩
  let g : Path ((α 0, t) : closedBall (0 : ℂ) 1 × ℝ) (α 1, t) :=
    ⟨⟨fun r => (α r, t), by fun_prop⟩, rfl, rfl⟩
  have ha : F (A, e) = S (α 0, t) := by
    rw [hF]
    exact (hγ₀ _ mn).trans (by rw [ht]; rfl)
  have hb : F (B, e) = S (α 1, t) := by
    rw [hF]
    exact (hγ₁ _ hw).trans (by rw [hwt]; rfl)
  have hword : D.word (δ.map F.continuous) = D.word ((g.map S.continuous).cast ha hb) := by
    rw [D.word_eq_of_homotopic (homotopic_of_simplyConnected F δ ((p₁.trans p₂).trans p₃)),
      D.word_eq_of_homotopic ((homotopic_of_simplyConnected S g
        ((g₁.trans g₂).trans g₃)).pathCast ha hb)]
    refine congrArg _ (Path.ext (funext fun r => ?_))
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    all_goals first
      | exact (hF _).trans (hγ₀ _ (hl _))
      | exact hlift _
      | exact (hF _).trans (hγ₁ _ (hwr _))
  have hone : D.word ((g.map S.continuous).cast ha hb) = 1 := by
    refine D.word_eq_one_of_forall_notMem _ fun r hr => htne ?_
    obtain ⟨j, ⟨z, u⟩, hu, he⟩ := mem_iUnion.1 hr
    obtain rfl : u = 0 := hu
    change D.slab j (z, 0) = D.slab i (α r, t) at he
    obtain rfl : j = i := by_contra fun hne =>
      disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
    exact (congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective he)).symm
  have hsub : Icc A B ⊆ J := hγ.ordConnected.out (hJ₀ mn) (hJ₁ hw)
  have hlen := hγ.length_word_eq hk hwid hback (hJ₀ mn) (hJ₁ hw) (hA.trans hB) hAm hBm
    (δ.map F.continuous) fun r => hF _
  rw [hword, hone, FreeGroup.toWord_one, List.length_nil] at hlen
  have hfin := hγ.finite_crossings (D := D) hk hwid (hJ₀ mn) (hJ₁ hw)
  exact (eq_empty_iff_forall_notMem.1 ((ncard_eq_zero hfin).1 hlen.symm)) (θ 0)
    ⟨⟨hA.le, hB.le⟩, hmid 0 he0⟩

/-- **No arc returns.** An arc in the middle of a slab does not leave a side of an unrolled band
and return to it, when the side never crosses a disc back directly. -/
theorem false_of_return (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hback : ∀ (i : Fin m) (z₁ z₂ : closedBall (0 : ℂ) 1) (d : Bool) (τ₁ τ₂ : ℝ → ℝ),
      D.IsCrossingInterval γ J i z₁ d τ₁ → D.IsCrossingInterval γ J i z₂ (!d) τ₂ →
      τ₁ 0 < τ₂ 0 → ∃ r ∈ Ioo (τ₁ 0) (τ₂ 0), γ r ∈ D.middle)
    (F : C(ℝ × I, X)) {e : I} (hF : ∀ s, F (s, e) = γ s) {i : Fin m}
    (α : C(I, closedBall (0 : ℂ) 1)) (hα : Function.Injective α) (θ : C(I, ℝ)) (v : C(I, I))
    (h0 : v 0 = e) (h1 : v 1 = e) (hlift : ∀ s, F (θ s, v s) = D.slab i (α s, 0))
    (hJ0 : θ 0 ∈ J) (hJ1 : θ 1 ∈ J) : False := by
  rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
  · exact false_of_return_lt hγ hk hwid hback F hF α θ v h0 h1 hlift hJ0 hJ1 h
  · have he : D.slab i (α 0, 0) = D.slab i (α 1, 0) := by
      rw [← hlift, ← hlift, h0, h1, h]
    exact zero_ne_one (hα (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective he)).1)
  · let s : C(I, I) := ⟨σ, unitInterval.continuous_symm⟩
    refine false_of_return_lt hγ hk hwid hback F hF (α.comp s) (θ.comp s) (v.comp s)
      (by simp [s, h1]) (by simp [s, h0]) (fun r => hlift (s r)) ?_ ?_ ?_
    all_goals simp only [s, ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_zero,
      unitInterval.symm_one]
    exacts [hJ1, hJ0, h]

end SkeinStructure.Guts.IsSideCurve

end
