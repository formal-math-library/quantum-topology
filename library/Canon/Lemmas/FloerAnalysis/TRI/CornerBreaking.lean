/-
Breaking of a sequence of half paths into a half path followed by a chain of paths of the line.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Breaking at a corner

Near a corner a holomorphic polygon is, in strip coordinates, a path `t ↦ γ t` in a space `P` of
arcs, defined for `t` large, that tends to a point of a finite set `G`.  A sequence of such paths
which converges near its start breaks: after passing to a subsequence it is close to the limit
of the start, then to finitely many paths of the line whose centres drift to infinity, and close
to points of `G` in between.  This file proves that from abstract properties: translates far
from the start subconverge to paths with ends in `G`, a path of the line that stays near a point
of `G` is constant, and a non-constant limit takes a fixed positive quantum from the energy.

## Main results

* `FloerAnalysis.CornerBreaking.Chain`: the chain.
* `FloerAnalysis.CornerBreaking.exists_chain`: a subsequence breaks into a chain.
* `FloerAnalysis.CornerBreaking.Chain.end_eq`: the chain ends at the limit of the paths.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace FloerAnalysis

namespace CornerBreaking

variable {P : Type*} [MetricSpace P]

/-- The translates of the paths `γ n` by `τ n` converge to `v` uniformly on bounded intervals. -/
def TranslatesTo (γ : ℕ → ℝ → P) (τ : ℕ → ℝ) (v : ℝ → P) : Prop :=
  ∀ L δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc (-L) L, dist (γ n (τ n + t)) (v t) ≤ δ

/-- Convergence of translates passes to subsequences. -/
theorem TranslatesTo.comp {γ : ℕ → ℝ → P} {τ : ℕ → ℝ} {v : ℝ → P} (h : TranslatesTo γ τ v)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TranslatesTo (fun n => γ (φ n)) (fun n => τ (φ n)) v :=
  fun L δ hδ => hφ.tendsto_atTop.eventually (h L δ hδ)

/-- The limit of translates is the pointwise limit. -/
theorem TranslatesTo.tendsto {γ : ℕ → ℝ → P} {τ : ℕ → ℝ} {v : ℝ → P} (h : TranslatesTo γ τ v)
    (t : ℝ) : Tendsto (fun n => γ n (τ n + t)) atTop (𝓝 (v t)) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [h |t| (δ / 2) (by linarith)] with n hn
  exact lt_of_le_of_lt (hn t ⟨neg_abs_le t, le_abs_self t⟩) (by linarith)

/-- The paths `γ n` form, after the times `a n` and starting near `g`, a *chain* that ends at
`g'`: either they stay close to `g = g'`, or they stay close to `g` up to the centres `τ n`,
where they converge to a non-constant path `v` from `g` to `g₁`, and continue from there as a
chain from `g₁`.  The limits belong to the family `Line`. -/
inductive Chain (Line : (ℝ → P) → Prop) (γ : ℕ → ℝ → P) : (ℕ → ℝ) → P → P → Prop
  | nil {a : ℕ → ℝ} {g : P}
      (h : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t → dist (γ n t) g ≤ δ) :
      Chain Line γ a g g
  | cons {a τ : ℕ → ℝ} {g g₁ g' : P} {v : ℝ → P}
      (hτ : Tendsto (fun n => τ n - a n) atTop atTop) (hv : Line v)
      (hne : ∃ t, v t ≠ g) (hbot : Tendsto v atBot (𝓝 g)) (htop : Tendsto v atTop (𝓝 g₁))
      (hlim : TranslatesTo γ τ v)
      (h : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t → t ≤ τ n - L → dist (γ n t) g ≤ δ)
      (hrest : Chain Line γ τ g₁ g') : Chain Line γ a g g'

/-- A chain after the times `a n + c` is a chain after the times `a n`. -/
theorem Chain.of_add {Line : (ℝ → P) → Prop} {γ : ℕ → ℝ → P} {a b : ℕ → ℝ} {g g' : P}
    (h : Chain Line γ b g g') {c : ℝ} (hb : ∀ n, b n = a n + c) : Chain Line γ a g g' := by
  cases h with
  | nil h =>
    refine .nil fun δ hδ => ?_
    obtain ⟨L, hL⟩ := h δ hδ
    exact ⟨L + c, hL.mono fun n hn t ht => hn t (by rw [hb]; linarith)⟩
  | @cons _ τ _ g₁ _ v hτ hv hne hbot htop hlim h hrest =>
    refine .cons ?_ hv hne hbot htop hlim (fun δ hδ => ?_) hrest
    · refine (tendsto_atTop_add_const_right _ c hτ).congr fun n => ?_
      rw [hb]
      ring
    · obtain ⟨L, hL⟩ := h δ hδ
      refine ⟨L + |c|, hL.mono fun n hn t h1 h2 => hn t ?_ ?_⟩
      · rw [hb]
        linarith [le_abs_self c]
      · linarith [abs_nonneg c]

/-- A chain ends at the common limit of the paths. -/
theorem Chain.end_eq {Line : (ℝ → P) → Prop} {γ : ℕ → ℝ → P} {a : ℕ → ℝ} {g g' y : P}
    (h : Chain Line γ a g g') (hy : ∀ n, Tendsto (γ n) atTop (𝓝 y)) : g' = y := by
  induction h with
  | @nil a g h =>
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨L, hL⟩ := h δ hδ
    obtain ⟨n, hn⟩ := hL.exists
    rw [dist_comm]
    exact le_of_tendsto ((hy n).dist tendsto_const_nhds)
      ((eventually_ge_atTop (a n + L)).mono hn)
  | cons _ _ _ _ _ _ _ _ ih => exact ih

section Main

variable {Line : (ℝ → P) → Prop} {G : Set P} {ε κ : ℝ} {γ : ℕ → ℝ → P} {b : ℕ → ℝ}
  {E : ℕ → ℝ → ℝ}

/-- What the analysis gives for a sequence of half paths `γ n`, `t ≥ b n`, with energies `E n t`
after the time `t`: compactness of translates far from the start, ends of the limits, constancy
of limits that stay near a point of `G`, and a quantum `κ` of energy lost at a non-constant
limit. -/
structure Input (Line : (ℝ → P) → Prop) (G : Set P) (ε κ : ℝ) (γ : ℕ → ℝ → P) (b : ℕ → ℝ)
    (E : ℕ → ℝ → ℝ) : Prop where
  pos_radius : 0 < ε
  pos_quantum : 0 < κ
  continuousOn : ∀ n, ContinuousOn (γ n) (Ici (b n))
  nonneg : ∀ n t, b n ≤ t → 0 ≤ E n t
  antitone : ∀ n, AntitoneOn (E n) (Ici (b n))
  exists_translatesTo : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ τ : ℕ → ℝ,
    Tendsto (fun n => τ n - b (φ n)) atTop atTop →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v, Line v ∧
        TranslatesTo (fun n => γ (φ (ψ n))) (fun n => τ (ψ n)) v
  exists_tendsto_atBot : ∀ v, Line v → ∃ g ∈ G, Tendsto v atBot (𝓝 g)
  exists_tendsto_atTop : ∀ v, Line v → ∃ g ∈ G, Tendsto v atTop (𝓝 g)
  eq_of_forall_dist_le : ∀ v, Line v → ∀ g ∈ G, (∀ t, dist (v t) g ≤ ε) → ∀ t, v t = g
  separated : ∀ g ∈ G, ∀ g' ∈ G, dist g g' ≤ ε → g = g'
  exists_drop : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ τ v, Line v → (∃ s t, v s ≠ v t) →
    Tendsto (fun n => τ n - b (φ n)) atTop atTop → TranslatesTo (fun n => γ (φ n)) τ v →
      ∃ L, ∀ᶠ n in atTop, κ ≤ E (φ n) (τ n - L) - E (φ n) (τ n + L)

/-- Paths that stay near a point of `G` on sets of times are uniformly close to it deep inside
these sets. -/
theorem Input.exists_forall_dist_le (hI : Input Line G ε κ γ b E) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {g : P} (hg : g ∈ G) {S : ℕ → Set ℝ}
    (hS : ∀ᶠ n in atTop, ∀ t ∈ S n, b (φ n) ≤ t ∧ dist (γ (φ n) t) g ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ᶠ n in atTop, ∀ t, Icc (t - L) (t + L) ⊆ S n → dist (γ (φ n) t) g ≤ δ := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ j : ℕ, ∃ᶠ n in atTop,
      (∀ t ∈ S n, b (φ n) ≤ t ∧ dist (γ (φ n) t) g ≤ ε) ∧
        ∃ t : ℝ, Icc (t - j) (t + j) ⊆ S n ∧ δ < dist (γ (φ n) t) g := fun j =>
    (hS.and_frequently (hcon j))
  obtain ⟨ν, hν, hνt⟩ := extraction_forall_of_frequently hfr
  choose hball t ht hfar using hνt
  have hτ : Tendsto (fun j => t j - b (φ (ν j))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith [(hball j _ (ht j (left_mem_Icc.2 (by linarith)))).1]
  obtain ⟨ψ, hψ, v, hv, hlim⟩ := hI.exists_translatesTo _ (hφ.comp hν) t hτ
  have hle : ∀ s, dist (v s) g ≤ ε := fun s => by
    refine le_of_tendsto ((hlim.tendsto s).dist tendsto_const_nhds) ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually
      (eventually_ge_atTop |s|)] with j hj
    have h1 := neg_abs_le s
    have h2 := le_abs_self s
    simp only [Function.comp_apply] at hj
    exact (hball _ _ (ht (ψ j) ⟨by linarith, by linarith⟩)).2
  have h0 := (hlim.tendsto 0).dist (tendsto_const_nhds (x := g))
  rw [hI.eq_of_forall_dist_le v hv g hg hle 0, dist_self] at h0
  obtain ⟨j, hj⟩ := (h0.eventually_lt_const hδ).exists
  simp only [add_zero] at hj
  exact absurd hj (not_lt.2 (hfar (ψ j)).le)

/-- **Breaking at a corner.**  If the translates of the paths by their starts converge to a half
path with limit `g` and the energies after the starts are at most `k` quanta, then a
subsequence breaks into a chain from `g`. -/
theorem Input.exists_chain (hI : Input Line G ε κ γ b E) (k : ℕ) :
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (a : ℕ → ℝ) (g : P) (w : ℝ → P), g ∈ G →
      (∀ᶠ n in atTop, b (φ n) ≤ a n) →
      (∀ L δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) L,
        dist (γ (φ n) (a n + t)) (w t) ≤ δ) →
      Tendsto w atTop (𝓝 g) → (∀ᶠ n in atTop, E (φ n) (a n) ≤ k * κ) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g' ∈ G,
        Chain Line (fun n => γ (φ (ψ n))) (fun n => a (ψ n)) g g' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro φ hφ a g w hg hba hconv hw hE
  have hε := hI.pos_radius
  -- the start stays in the half ball after the time `R`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ t, R ≤ t → dist (w t) g ≤ ε / 4 := by
    obtain ⟨R, hR⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 hw) (ε / 4) (by linarith))
    exact ⟨R, fun t ht => (hR t ht).le⟩
  wlog hR0 : 0 ≤ R generalizing R
  · exact this 0 (fun t ht => hR t (le_trans (le_of_not_ge hR0) ht)) le_rfl
  have hearly : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc R M, dist (γ (φ n) (a n + t)) g < ε := by
    intro M
    filter_upwards [hconv M (ε / 4) (by linarith)] with n hn t ht
    have h1 := hn t ⟨hR0.trans ht.1, ht.2⟩
    have h2 := dist_triangle (γ (φ n) (a n + t)) (w t) g
    linarith [hR t ht.1]
  set A : ℕ → Set ℝ := fun n => {t | a n + R ≤ t ∧ ε ≤ dist (γ (φ n) t) g} with hA
  by_cases hexit : ∃ᶠ n in atTop, (A n).Nonempty
  · -- some paths leave the ball: the first exit is the first centre
    obtain ⟨ν, hν, hνA⟩ := extraction_of_frequently_atTop
      (hexit.and_eventually (hba.and (hE.and (hearly R))))
    set τ : ℕ → ℝ := fun n => sInf (A (ν n)) with hτdef
    have hbdd : ∀ n, BddBelow (A (ν n)) := fun n => ⟨a (ν n) + R, fun t ht => ht.1⟩
    have hclosed : ∀ n, IsClosed (A (ν n)) := by
      intro n
      have hc : ContinuousOn (fun t => dist (γ (φ (ν n)) t) g) (Ici (a (ν n) + R)) :=
        continuous_dist.comp_continuousOn (((hI.continuousOn (φ (ν n))).mono
          (Ici_subset_Ici.2 ((hνA n).2.1.trans (le_add_of_nonneg_right hR0)))).prodMk
          (continuousOn_const (c := g)))
      exact hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hτmem : ∀ n, τ n ∈ A (ν n) := fun n =>
      (hclosed n).csInf_mem (hνA n).1 (hbdd n)
    have hτmin : ∀ n t, a (ν n) + R ≤ t → t < τ n → dist (γ (φ (ν n)) t) g < ε :=
      fun n t h1 h2 => not_le.1 fun h3 => (csInf_le (hbdd n) ⟨h1, h3⟩).not_gt h2
    have hτa : Tendsto (fun n => τ n - a (ν n)) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      filter_upwards [hν.tendsto_atTop.eventually (hearly M)] with n hn
      by_contra hlt
      have h := hn (τ n - a (ν n)) ⟨by linarith [(hτmem n).1], (not_le.1 hlt).le⟩
      rw [add_sub_cancel] at h
      exact absurd h (not_lt.2 (hτmem n).2)
    have hτb : Tendsto (fun n => τ n - b ((φ ∘ ν) n)) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [Function.comp_apply]; linarith [(hνA n).2.1]) hτa
    obtain ⟨ψ, hψ, v, hv, hlim⟩ := hI.exists_translatesTo _ (hφ.comp hν) τ hτb
    have hleft : ∀ t < 0, dist (v t) g ≤ ε := fun t ht => by
      refine le_of_tendsto ((hlim.tendsto t).dist tendsto_const_nhds) ?_
      filter_upwards [(hτa.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop (R - t))]
        with n hn
      exact (hτmin _ _ (by simp only [Function.comp_apply] at hn; linarith) (by linarith)).le
    have hv0 : ε ≤ dist (v 0) g := by
      refine ge_of_tendsto ((hlim.tendsto 0).dist tendsto_const_nhds) (Eventually.of_forall ?_)
      intro n
      simpa using (hτmem (ψ n)).2
    obtain ⟨g₀, hg₀, hbot⟩ := hI.exists_tendsto_atBot v hv
    obtain rfl : g₀ = g := hI.separated _ hg₀ _ hg
      (le_of_tendsto (hbot.dist tendsto_const_nhds) ((eventually_lt_atBot 0).mono hleft))
    obtain ⟨g₁, hg₁, htop⟩ := hI.exists_tendsto_atTop v hv
    have hne : ∃ t, v t ≠ g₀ := ⟨0, fun h => by rw [h, dist_self] at hv0; linarith⟩
    obtain ⟨L, hL⟩ := hI.exists_drop _ ((hφ.comp hν).comp hψ) _ v hv (by
      by_contra hall
      push Not at hall
      refine hne.elim fun t ht => ht ?_
      refine (tendsto_nhds_unique hbot ?_).symm
      exact tendsto_const_nhds.congr fun s => hall t s) (hτb.comp hψ.tendsto_atTop) hlim
    -- one quantum is gone
    have hkey : ∀ᶠ n in atTop, b (φ (ν (ψ n))) ≤ τ (ψ n) + L ∧
        E (φ (ν (ψ n))) (τ (ψ n) + L) ≤ (k : ℝ) * κ - κ := by
      filter_upwards [hL, (hτa.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop |L|)]
        with n hn hn'
      simp only [Function.comp_apply] at hn hn'
      obtain ⟨-, hb', hEa, -⟩ := hνA (ψ n)
      have h1 : a (ν (ψ n)) ≤ τ (ψ n) - L := by linarith [le_abs_self L]
      have h2 : b (φ (ν (ψ n))) ≤ τ (ψ n) + L := by linarith [neg_abs_le L]
      refine ⟨h2, ?_⟩
      have h3 := hI.antitone (φ (ν (ψ n))) (mem_Ici.2 hb') (mem_Ici.2 (hb'.trans h1)) h1
      linarith
    have hk : 0 < k := by
      obtain ⟨n, h1, h2⟩ := hkey.exists
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := hI.nonneg _ _ h1
      rw [h0] at h2
      simp only [Nat.cast_zero, zero_mul] at h2
      linarith [hI.pos_quantum]
    obtain ⟨χ, hχ, g', hg', hchain⟩ := ih (k - 1) (by omega) _ ((hφ.comp hν).comp hψ)
      (fun n => τ (ψ n) + L) g₁ (fun t => v (L + t)) hg₁ (hkey.mono fun n h => h.1)
      (fun M δ hδ => by
        filter_upwards [hlim (|L| + |M|) δ hδ] with n hn t ht
        simp only [Function.comp_apply, add_assoc]
        exact hn (L + t) ⟨by linarith [neg_abs_le L, ht.1, abs_nonneg M],
          by linarith [le_abs_self L, le_abs_self M, ht.2]⟩)
      (htop.comp (tendsto_atTop_add_const_left _ L tendsto_id))
      (hkey.mono fun n h => by
        simp only [Function.comp_apply]
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_mul, one_mul]
        exact h.2)
    refine ⟨ν ∘ ψ ∘ χ, hν.comp (hψ.comp hχ), g', hg', ?_⟩
    refine .cons (τ := fun n => τ (ψ (χ n))) (hτa.comp (hψ.comp hχ).tendsto_atTop) hv hne hbot
      htop (hlim.comp hχ) (fun δ hδ => ?_) (hchain.of_add (c := L) fun n => rfl)
    obtain ⟨M, hM⟩ := hI.exists_forall_dist_le (φ := φ ∘ ν) (hφ.comp hν) hg
      (S := fun n => Ico (a (ν n) + R) (τ n)) (Eventually.of_forall fun n t ht =>
        ⟨(hνA n).2.1.trans (by linarith [ht.1]), (hτmin n t ht.1 ht.2).le⟩) hδ
    refine ⟨R + |M| + 1, ((hψ.comp hχ).tendsto_atTop.eventually hM).mono fun n hn t h1 h2 => ?_⟩
    refine hn t fun s hs => ?_
    simp only [Function.comp_apply] at h1 h2 ⊢
    exact ⟨by linarith [hs.1, le_abs_self M], by linarith [hs.2, le_abs_self M]⟩
  · -- no path leaves the ball
    refine ⟨id, strictMono_id, g, hg, .nil fun δ hδ => ?_⟩
    obtain ⟨M, hM⟩ := hI.exists_forall_dist_le hφ hg (S := fun n => Ici (a n + R)) (by
      filter_upwards [hba, not_frequently.1 hexit] with n hb hn t ht
      exact ⟨hb.trans (by linarith [mem_Ici.1 ht]),
        le_of_not_ge fun h => hn ⟨t, mem_Ici.1 ht, h⟩⟩) hδ
    refine ⟨R + |M|, hM.mono fun n hn t ht => ?_⟩
    exact hn t fun s hs => mem_Ici.2 (by simp only [id_eq] at ht; linarith [hs.1, le_abs_self M])

end Main

end CornerBreaking

end FloerAnalysis
