import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Patch
import Canon.Lemmas.CobordismLow.Generic.Sublevel
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Lemma
import Mathlib.Topology.MetricSpace.Thickening

/-!
# One colour of the engine

Over disjoint boxes of parameters, on which a family varies by at most `γ`, the zeros in a window
lie in short intervals below a level, at whose ends the current family is that at the start and
has no zero. There it is replaced by patched valid families. This makes it valid over the middles
of the boxes, keeps it valid over the parameters where it was and keeps it unchanged near a given
set of valid points; the change is small, with its derivative in `x` bounded.

## Main definitions

* `CobordismLow.DimensionTwo.IsValidPoint`: validity at a point of a family on lines.
* `CobordismLow.DimensionTwo.EngineState`: a family changed by some steps.

## Main results

* `CobordismLow.DimensionTwo.EngineState.exists_step`: one colour.
-/

open Set Filter Function Canon.Bordism MeasureTheory Metric
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The parameters of the line through a point. -/
def lineParam (q : (ℝ × ℝ) × P) : ℝ × P := (q.1.2, q.2)

/-- The point of a line at a time. -/
def linePoint (s : ℝ) (z : ℝ × P) : (ℝ × ℝ) × P := ((s, z.1), z.2)

omit [NormedSpace ℝ P] in
/-- The points of a line depend continuously on it and the time. -/
theorem continuous_linePoint : Continuous fun w : ℝ × (ℝ × P) ↦ linePoint w.1 w.2 := by
  unfold linePoint
  fun_prop

omit [NormedSpace ℝ P] in
/-- The parameters of the line through a point depend continuously on it. -/
theorem continuous_lineParam : Continuous (lineParam : (ℝ × ℝ) × P → ℝ × P) := by
  unfold lineParam
  fun_prop

omit [NormedSpace ℝ P] in
/-- The points of the lines over a compact set of parameters at the times of an interval are
compact. -/
theorem isCompact_rectangle {K : Set (ℝ × P)} (hK : IsCompact K) (a b : ℝ) :
    IsCompact {q : (ℝ × ℝ) × P | lineParam q ∈ K ∧ q.1.1 ∈ Icc a b} :=
  ((isCompact_Icc.prod hK).image (continuous_linePoint (P := P))).of_isClosed_subset
    ((hK.isClosed.preimage continuous_lineParam).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous fun q : (ℝ × ℝ) × P ↦ q.1.1)))
    fun q hq ↦ ⟨(q.1.1, lineParam q), ⟨hq.2, hq.1⟩, rfl⟩

/-- The family on lines `F` with label `gF` is valid at the point `q`. -/
def IsValidPoint (F gF : (ℝ × ℝ) × P → ℝ) (q : (ℝ × ℝ) × P) : Prop :=
  IsValidAt (fun u ↦ F ((u, q.1.2), q.2)) (fun u ↦ gF ((u, q.1.2), q.2)) q.1.1

omit [NormedSpace ℝ P] in
/-- Validity at a point depends only on the family near it and on the label there. -/
theorem IsValidPoint.congr {F gF F' gF' : (ℝ × ℝ) × P → ℝ} {q : (ℝ × ℝ) × P}
    (h : IsValidPoint F gF q) (hF : F' =ᶠ[𝓝 q] F) (hg : gF' q = gF q) :
    IsValidPoint F' gF' q := by
  refine IsValidAt.congr h ?_ hg
  have hc : Continuous fun u ↦ (((u, q.1.2), q.2) : (ℝ × ℝ) × P) := by fun_prop
  exact (hc.tendsto' q.1.1 q rfl).eventually hF

/-- A family and label obtained from `f` and `g` by some steps of the engine: changed only on
`changed`, where `f` is at most `β`, away from the `ρ`-neighbourhood of `V`, by at most `A` and
with derivative in `x` changed by at most `B`, and valid over `done` in the window of radius `r`. -/
structure EngineState (f g : (ℝ × ℝ) × P → ℝ) (V : Set ((ℝ × ℝ) × P)) (O : Set (ℝ × P))
    (R β ρ r A B : ℝ) where
  /-- The family. -/
  fam : (ℝ × ℝ) × P → ℝ
  /-- The label. -/
  lab : (ℝ × ℝ) × P → ℝ
  smooth : IsSmoothAlongFibres fam univ
  continuous_lab : Continuous lab
  /-- The points changed. -/
  changed : Set ((ℝ × ℝ) × P)
  isCompact_changed : IsCompact changed
  eq_of_notMem : ∀ q ∉ changed, fam q = f q ∧ lab q = g q
  changed_sub : ∀ q ∈ changed, q.1.1 ∈ Icc (-R) R ∧ lineParam q ∈ O ∧ |f q| ≤ β
  changed_far : Disjoint changed (cthickening ρ V)
  abs_sub_le : ∀ q, |fam q - f q| ≤ A
  abs_deriv_sub_le : ∀ q, |fibreDeriv fam q (0, 1) - fibreDeriv f q (0, 1)| ≤ B
  /-- The parameters over which the family has been made valid. -/
  done : Set (ℝ × P)
  isClosed_done : IsClosed done
  valid_done : ∀ z ∈ done, ∀ s ∈ Icc (-r) r, IsValidPoint fam lab (linePoint s z)

omit [NormedSpace ℝ P] in
/-- Where the starting family is above the level the current one has no zero. -/
theorem EngineState.fam_ne_zero {f g : (ℝ × ℝ) × P → ℝ} {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)}
    {R β ρ r A B : ℝ} (σ : EngineState f g V O R β ρ r A B) (hβ : 0 ≤ β) {q : (ℝ × ℝ) × P}
    (h : β < |f q|) : σ.fam q ≠ 0 := by
  rw [(σ.eq_of_notMem q fun hc ↦ (σ.changed_sub q hc).2.2.not_gt h).1]
  intro h0
  rw [h0, abs_zero] at h
  linarith

omit [NormedSpace ℝ P] in
/-- Near the given set the current family is valid where the starting one is. -/
theorem EngineState.isValidPoint_of_mem_cthickening {f g : (ℝ × ℝ) × P → ℝ}
    {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)} {R β ρ r A B : ℝ}
    (σ : EngineState f g V O R β ρ r A B) {ρ₀ : ℝ} (hρρ₀ : ρ ≤ ρ₀)
    (hV : ∀ q ∈ cthickening ρ₀ V, IsValidPoint f g q) {q : (ℝ × ℝ) × P}
    (hq : q ∈ cthickening ρ V) : IsValidPoint σ.fam σ.lab q := by
  have hn : q ∉ σ.changed := fun hc ↦ Set.disjoint_left.1 σ.changed_far hc hq
  exact (hV _ (cthickening_mono hρρ₀ V hq)).congr
    (eventually_of_mem (σ.isCompact_changed.isClosed.isOpen_compl.mem_nhds hn)
      fun x hx ↦ (σ.eq_of_notMem x hx).1) (σ.eq_of_notMem _ hn).2

omit [NormedSpace ℝ P] in
/-- The intervals of a box of parameters on which `f` varies by at most `γ`: they are short, cover
the times in the smaller window where `f` is at most `β + γ`, and `f` is at most `β + 4 * γ` on
them and at least `β + 2 * γ` at their ends. -/
theorem exists_box_intervals {f : (ℝ × ℝ) × P → ℝ} (hf : Continuous f) {Qk : Set (ℝ × P)}
    {R r r' β γ Δ : ℝ} (hrR : r ≤ R) (hγ : 0 < γ) (hΔ₀ : 0 ≤ Δ) (hr : Δ ≤ r - r')
    (hmeas : ∀ z ∈ Qk,
      volume {s | s ∈ Icc (-r) r ∧ |f (linePoint s z)| ≤ β + 3 * γ} < ENNReal.ofReal Δ)
    (hdiam : ∀ z ∈ Qk, ∀ z' ∈ Qk, ∀ s ∈ Icc (-R) R,
      |f (linePoint s z) - f (linePoint s z')| ≤ γ) :
    ∃ J : Finset (ℝ × ℝ), ∀ z ∈ Qk,
      (∀ j ∈ J, -r ≤ j.1 ∧ j.2 ≤ r ∧ j.1 < j.2 ∧ j.2 - j.1 ≤ Δ) ∧
      (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun j ↦ Ioo j.1 j.2) ∧
      (∀ j ∈ J, ∀ s ∈ Icc j.1 j.2, j.1 < s → s < j.2 → |f (linePoint s z)| < β + 4 * γ) ∧
      (∀ j ∈ J, β + 2 * γ ≤ |f (linePoint j.1 z)| ∧ β + 2 * γ ≤ |f (linePoint j.2 z)|) ∧
      ∀ s ∈ Icc (-r') r', |f (linePoint s z)| ≤ β + γ → ∃ j ∈ J, s ∈ Ioo j.1 j.2 := by
  rcases Qk.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨∅, fun z hz ↦ absurd hz (by simp [he])⟩
  have hφ : Continuous fun s ↦ f (linePoint s z₀) :=
    hf.comp (by unfold linePoint; fun_prop)
  obtain ⟨J, h₁, h₂, h₃, h₄, h₅⟩ := exists_sublevel_intervals hφ
    (lo := β + 2 * γ) (lvl := β + 3 * γ) (r := r') (r' := r) (by linarith)
    ((hmeas z₀ hz₀).trans_le (ENNReal.ofReal_le_ofReal hr))
  refine ⟨J, fun z hz ↦ ⟨fun j hj ↦ ⟨(h₁ j hj).1, (h₁ j hj).2.1, (h₁ j hj).2.2, ?_⟩, h₂,
    fun j hj s hs hs₁ hs₂ ↦ ?_, fun j hj ↦ ?_, fun s hs hsl ↦ h₅ s hs ?_⟩⟩
  · by_contra! hlt
    have hsub : Ioo j.1 j.2 ⊆ {s | s ∈ Icc (-r) r ∧ |f (linePoint s z₀)| ≤ β + 3 * γ} :=
      fun s hs ↦ ⟨⟨(h₁ j hj).1.trans hs.1.le, hs.2.le.trans (h₁ j hj).2.1⟩, (h₃ j hj s hs).le⟩
    refine absurd ((measure_mono hsub).trans_lt (hmeas z₀ hz₀)) ?_
    rw [Real.volume_Ioo, not_lt]
    exact ENNReal.ofReal_le_ofReal hlt.le
  all_goals
    first
      | (have hsR : s ∈ Icc (-R) R := ⟨by linarith [(h₁ j hj).1, hs.1],
          by linarith [(h₁ j hj).2.1, hs.2]⟩
         have := abs_le.1 ((hdiam z hz z₀ hz₀) s hsR)
         have := abs_lt.1 (h₃ j hj s ⟨hs₁, hs₂⟩)
         exact abs_lt.2 ⟨by linarith, by linarith⟩)
      | (have key : ∀ u ∈ Icc (-r) r, β + 3 * γ ≤ |f (linePoint u z₀)| →
            β + 2 * γ ≤ |f (linePoint u z)| := fun u hu h ↦ by
          have := (abs_sub_abs_le_abs_sub _ _).trans
            ((hdiam z₀ hz₀ z hz) u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          linarith
         obtain ⟨e₁, e₂, e₃⟩ := h₁ j hj
         exact ⟨key _ ⟨e₁, by linarith⟩ (h₄ j hj).1, key _ ⟨by linarith, e₂⟩ (h₄ j hj).2⟩)
      | (have := (abs_sub_abs_le_abs_sub _ _).trans ((hdiam z₀ hz₀ z hz) s
            ⟨by linarith [hs.1], by linarith [hs.2]⟩)
         linarith)

/-- One rectangle of a colour: over a box `Qk` and an interval of small values of `f` without
zeros of the current family at its ends, this family has a patch valid where it was valid and
where the cut-off of the box is one. -/
theorem EngineState.exists_rectangle_patch [FiniteDimensional ℝ P] {f g : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)}
    {R β ρ r A B : ℝ} (σ : EngineState f g V O R β ρ r A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrR : r ≤ R) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfx : ∀ z ∈ O, ∀ s ∈ Icc (-R) R, |fibreDeriv f (linePoint s z) (0, 1)| ≤ L₁)
    {Qk : Set (ℝ × P)} (hQc : IsCompact Qk) (hQO : Qk ⊆ O) {θ : ℝ × P → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1) (hθQ : ∀ z, z ∉ Qk → θ z = 0) {Cθ : ℝ}
    (hCθ : ∀ z : ℝ × P, |deriv (fun y ↦ θ (y, z.2)) z.1| ≤ Cθ) {a b : ℝ} (ha : -r ≤ a)
    (hb' : b ≤ r) (hab : a < b)
    (hend : ∀ z ∈ Qk, σ.fam (linePoint a z) ≠ 0 ∧ σ.fam (linePoint b z) ≠ 0)
    (hlt : ∀ z ∈ Qk, ∀ s ∈ Ioo a b, |f (linePoint s z)| < β + 4 * γ) :
    ∃ (F' gF' : (ℝ × ℝ) × P → ℝ) (ε : ℝ), 0 < ε ∧
      IsSmoothAlongFibres F' univ ∧ Continuous gF' ∧
      (∀ q : (ℝ × ℝ) × P, ¬(lineParam q ∈ Qk ∧ q.1.1 ∈ Icc (a + ε / 2) (b - ε / 2)) →
        F' q = σ.fam q ∧ gF' q = σ.lab q) ∧
      (∀ q, |F' q - σ.fam q| ≤ β + 4 * γ + A + γ) ∧
      (∀ q, |fibreDeriv F' q (0, 1) - fibreDeriv σ.fam q (0, 1)| ≤
        Cθ * (β + 4 * γ + A + γ) + (L₁ + B) + γ) ∧
      ∀ z ∈ Qk, z ∈ σ.done ∨ θ z = 1 → ∀ s ∈ Ioo a b,
        IsValidPoint F' gF' (linePoint s z) := by
  have hsub : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha hb'
  obtain ⟨G, gG, hG, hgG, ⟨ε, hε, heqG⟩, hvalid⟩ := exists_isValidAt_family σ.smooth
    σ.continuous_lab hab hQc σ.isClosed_done hend
    fun z hz s hs ↦ σ.valid_done z hz.1 s (hsub hs)
  have hends : ∀ z ∈ Qk, ∀ s ∈ Icc a (a + ε) ∪ Icc (b - ε) b,
      G (linePoint s z) = σ.fam (linePoint s z) ∧ gG (linePoint s z) = σ.lab (linePoint s z) :=
    fun z _ s hs ↦ heqG s z (hs.imp (·.2) fun h ↦ .inl h.1)
  have hfle : ∀ z ∈ Qk, ∀ s ∈ Icc a b, |f (linePoint s z)| ≤ β + 4 * γ := fun z hz s hs ↦ by
    have hc : Continuous fun u ↦ |f (linePoint u z)| :=
      ((continuousOn_univ.1 hf.continuousOn).comp (by unfold linePoint; fun_prop)).abs
    exact le_on_closure (fun u hu ↦ (hlt z hz u hu).le) hc.continuousOn continuousOn_const
      (by rwa [closure_Ioo hab.ne])
  obtain ⟨F', gF', hF', hgF', heq, hb₀, hb₁, hone, hAeq⟩ := exists_patch σ.smooth hG
    σ.continuous_lab hgG hθ hθ₀ hQc hθQ hε
    (B₀ := β + 4 * γ + A) (B₁ := L₁ + B) hends
    (fun z hz s hs ↦ by
      have := (abs_sub_abs_le_abs_sub _ _).trans (σ.abs_sub_le (linePoint s z))
      exact (by linarith [hfle z hz s hs] :
        |σ.fam (linePoint s z)| ≤ β + 4 * γ + A))
    (fun z hz s hs ↦ by
      have := (abs_sub_abs_le_abs_sub _ _).trans (σ.abs_deriv_sub_le (linePoint s z))
      have := hfx z (hQO hz) s ⟨by linarith [(hsub hs).1], by linarith [(hsub hs).2]⟩
      exact (by linarith : |fibreDeriv σ.fam (linePoint s z) (0, 1)| ≤ L₁ + B))
    (by linarith) (by linarith) hCθ hγ
  refine ⟨F', gF', ε, hε, hF', hgF', fun q hq ↦ heq q.1.1 q.1.2 q.2 hq, hb₀, hb₁, ?_⟩
  rintro z hz (hd | h1) s hs
  · exact hAeq z s hs (fun u _ ↦ heqG u z (.inr (.inr hd)))
      (σ.valid_done z hd s (hsub (Ioo_subset_Icc_self hs)))
  · exact hone z h1 s hs (hvalid z hz s (Ioo_subset_Icc_self hs))

omit [NormedSpace ℝ P] in
/-- Finitely many changes of a family on compact sets add up, near a point outside all but one of
these sets, to the change on that one, and near a point outside all of them to none. -/
theorem exists_sum_changes {ι : Type*} (t : Finset ι) {F g : (ℝ × ℝ) × P → ℝ}
    {F' g' : ι → (ℝ × ℝ) × P → ℝ} {S : ι → Set ((ℝ × ℝ) × P)}
    (hF : IsSmoothAlongFibres F univ) (hg : Continuous g)
    (hF' : ∀ i ∈ t, IsSmoothAlongFibres (F' i) univ) (hg' : ∀ i ∈ t, Continuous (g' i))
    (hS : ∀ i ∈ t, IsClosed (S i)) (heq : ∀ i ∈ t, ∀ q ∉ S i, F' i q = F q ∧ g' i q = g q) :
    ∃ Fn gn : (ℝ × ℝ) × P → ℝ, IsSmoothAlongFibres Fn univ ∧ Continuous gn ∧
      (∀ q, (∀ i ∈ t, q ∉ S i) → Fn =ᶠ[𝓝 q] F ∧ gn q = g q) ∧
      ∀ i ∈ t, ∀ q, (∀ j ∈ t, j ≠ i → q ∉ S j) → Fn =ᶠ[𝓝 q] F' i ∧ gn q = g' i q := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨F, g, hF, hg, fun q _ ↦ ⟨.rfl, rfl⟩, by simp⟩
  | insert i t hi ih =>
    simp only [Finset.forall_mem_insert] at hF' hg' hS heq
    obtain ⟨Fn, gn, hFn, hgn, h₀, h₁⟩ := ih hF'.2 hg'.2 hS.2 heq.2
    refine ⟨fun q ↦ Fn q + (F' i q - F q), fun q ↦ gn q + (g' i q - g q),
      IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (Fn q, F' i q, F q))
        (g := fun w : ℝ × ℝ × ℝ ↦ w.1 + (w.2.1 - w.2.2)) (by fun_prop)
        (hFn.prodMk (hF'.1.prodMk hF)) isOpen_univ,
      hgn.add (hg'.1.sub hg), fun q hq ↦ ?_, fun j hj q hq ↦ ?_⟩
    · simp only [Finset.forall_mem_insert] at hq
      obtain ⟨e, e'⟩ := h₀ q hq.2
      refine ⟨?_, by simp [e', (heq.1 q hq.1).2]⟩
      filter_upwards [e, hS.1.isOpen_compl.mem_nhds hq.1] with x hx hx'
      simp [hx, (heq.1 x hx').1]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨e, e'⟩ := h₀ q fun k hk ↦
          hq k (Finset.mem_insert_of_mem hk) fun h ↦ hi (h ▸ hk)
        exact ⟨e.mono fun x hx ↦ by simp [hx], by simp [e']⟩
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        have hqi := hq i (Finset.mem_insert_self _ _) hij
        obtain ⟨e, e'⟩ := h₁ j hj q fun k hk hne ↦ hq k (Finset.mem_insert_of_mem hk) hne
        refine ⟨?_, by simp [e', (heq.1 q hqi).2]⟩
        filter_upwards [e, hS.1.isOpen_compl.mem_nhds hqi] with x hx hx'
        simp [hx, (heq.1 x hx').1]

omit [NormedSpace ℝ P] in
/-- Families equal near a point have there the same derivative along the fibre. -/
theorem fibreDeriv_eq_of_eventuallyEq {F G : (ℝ × ℝ) × P → ℝ} {q : (ℝ × ℝ) × P}
    (h : F =ᶠ[𝓝 q] G) : fibreDeriv F q = fibreDeriv G q :=
  Filter.EventuallyEq.fderiv_eq (((Continuous.prodMk_left q.2).tendsto' q.1 q rfl).eventually h)

omit [NormedSpace ℝ P] in
/-- A rectangle of diameter at most `Δ` with a point in a thickening lies in a larger one. -/
theorem linePoint_mem_cthickening {V : Set ((ℝ × ℝ) × P)} {ρ ρ' Δ : ℝ} (hρ : ρ' + Δ ≤ ρ)
    (hρ' : 0 ≤ ρ') {Qk : Set (ℝ × P)} (hdiam : ∀ z ∈ Qk, ∀ z' ∈ Qk, dist z z' ≤ Δ) {a b : ℝ}
    (hab : b - a ≤ Δ) {z z' : ℝ × P} (hz : z ∈ Qk) (hz' : z' ∈ Qk) {s s' : ℝ}
    (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (hV : linePoint s' z' ∈ cthickening ρ' V) :
    linePoint s z ∈ cthickening ρ V := by
  have hd : dist (linePoint s z) (linePoint s' z') ≤ Δ := by
    have h1 := hdiam z hz z' hz'
    rw [Prod.dist_eq, max_le_iff] at h1
    simp only [linePoint, Prod.dist_eq, max_le_iff]
    refine ⟨⟨?_, h1.1⟩, h1.2⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  refine cthickening_mono (show Δ + ρ' ≤ ρ by linarith) V
    (cthickening_cthickening_subset (dist_nonneg.trans hd) hρ' V ?_)
  exact mem_cthickening_of_dist_le _ _ _ _ hV hd

/-- One rectangle of a colour, from the bounds of its box of parameters, which may be empty. -/
theorem EngineState.exists_interval_patch [FiniteDimensional ℝ P] {f g : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)}
    {R β ρ r A B : ℝ} (σ : EngineState f g V O R β ρ r A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrR : r ≤ R) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfx : ∀ z ∈ O, ∀ s ∈ Icc (-R) R, |fibreDeriv f (linePoint s z) (0, 1)| ≤ L₁)
    {Qk : Set (ℝ × P)} (hQc : IsCompact Qk) (hQO : Qk ⊆ O) {θ : ℝ × P → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1) (hθQ : ∀ z, z ∉ Qk → θ z = 0) {Cθ : ℝ} (hCθ₀ : 0 ≤ Cθ)
    (hCθ : ∀ z : ℝ × P, |deriv (fun y ↦ θ (y, z.2)) z.1| ≤ Cθ) {a b : ℝ}
    (hin : ∀ z ∈ Qk, -r ≤ a ∧ b ≤ r ∧ a < b)
    (hend : ∀ z ∈ Qk, β + 2 * γ ≤ |f (linePoint a z)| ∧ β + 2 * γ ≤ |f (linePoint b z)|)
    (hlt : ∀ z ∈ Qk, ∀ s ∈ Ioo a b, |f (linePoint s z)| < β + 4 * γ) :
    ∃ (F' gF' : (ℝ × ℝ) × P → ℝ) (ε : ℝ), 0 < ε ∧
      IsSmoothAlongFibres F' univ ∧ Continuous gF' ∧
      (∀ q : (ℝ × ℝ) × P, ¬(lineParam q ∈ Qk ∧ q.1.1 ∈ Icc (a + ε / 2) (b - ε / 2)) →
        F' q = σ.fam q ∧ gF' q = σ.lab q) ∧
      (∀ q, |F' q - σ.fam q| ≤ β + 4 * γ + A + γ) ∧
      (∀ q, |fibreDeriv F' q (0, 1) - fibreDeriv σ.fam q (0, 1)| ≤
        Cθ * (β + 4 * γ + A + γ) + (L₁ + B) + γ) ∧
      ∀ z ∈ Qk, z ∈ σ.done ∨ θ z = 1 → ∀ s ∈ Ioo a b,
        IsValidPoint F' gF' (linePoint s z) := by
  rcases Qk.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨σ.fam, σ.lab, 1, one_pos, σ.smooth, σ.continuous_lab, fun _ _ ↦ ⟨rfl, rfl⟩,
      fun q ↦ by simp only [sub_self, abs_zero]; linarith,
      fun q ↦ by simp only [sub_self, abs_zero]; positivity,
      fun z hz ↦ absurd hz (by simp [he])⟩
  obtain ⟨ha, hb, hab⟩ := hin z₀ hz₀
  exact σ.exists_rectangle_patch hf hA hB hrR hγ hβ hL₁ hfx hQc hQO hθ hθ₀ hθQ hCθ ha hb hab
    (fun z hz ↦ ⟨σ.fam_ne_zero hβ (by linarith [(hend z hz).1]),
      σ.fam_ne_zero hβ (by linarith [(hend z hz).2])⟩) hlt

/-- The patches of rectangles with no common point make one family: it differs from the current
one on a compact subset of the rectangles, by no more than one patch does, and is valid on each
rectangle where the current family was or the cut-off is one. -/
theorem EngineState.exists_patches [FiniteDimensional ℝ P] {f g : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)}
    {R β ρ r A B : ℝ} (σ : EngineState f g V O R β ρ r A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrR : r ≤ R) {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfx : ∀ z ∈ O, ∀ s ∈ Icc (-R) R, |fibreDeriv f (linePoint s z) (0, 1)| ≤ L₁)
    {ι : Type} (t : Finset ι) (Q : ι → Set (ℝ × P)) (θ : ι → ℝ × P → ℝ) (a b : ι → ℝ)
    (hQc : ∀ i ∈ t, IsCompact (Q i)) (hQO : ∀ i ∈ t, Q i ⊆ O)
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hθ₀ : ∀ i z, θ i z ∈ Icc (0 : ℝ) 1)
    (hθQ : ∀ i z, z ∉ Q i → θ i z = 0) {Cθ : ℝ} (hCθ₀ : 0 ≤ Cθ)
    (hCθ : ∀ (i : ι) (z : ℝ × P), |deriv (fun y ↦ θ i (y, z.2)) z.1| ≤ Cθ)
    (hin : ∀ i ∈ t, ∀ z ∈ Q i, -r ≤ a i ∧ b i ≤ r ∧ a i < b i)
    (hend : ∀ i ∈ t, ∀ z ∈ Q i,
      β + 2 * γ ≤ |f (linePoint (a i) z)| ∧ β + 2 * γ ≤ |f (linePoint (b i) z)|)
    (hlt : ∀ i ∈ t, ∀ z ∈ Q i, ∀ s ∈ Ioo (a i) (b i), |f (linePoint s z)| < β + 4 * γ)
    (hdisj : ∀ i ∈ t, ∀ i' ∈ t, ∀ z ∈ Q i, z ∈ Q i' → ∀ s ∈ Ioo (a i) (b i),
      s ∈ Ioo (a i') (b i') → i = i') :
    ∃ (Fn gn : (ℝ × ℝ) × P → ℝ) (Z : Set ((ℝ × ℝ) × P)),
      IsSmoothAlongFibres Fn univ ∧ Continuous gn ∧ IsCompact Z ∧
      (∀ q ∈ Z, ∃ i ∈ t, lineParam q ∈ Q i ∧ q.1.1 ∈ Ioo (a i) (b i)) ∧
      (∀ q ∉ Z, Fn =ᶠ[𝓝 q] σ.fam ∧ gn q = σ.lab q) ∧
      (∀ q, |Fn q - σ.fam q| ≤ β + 4 * γ + A + γ) ∧
      (∀ q, |fibreDeriv Fn q (0, 1) - fibreDeriv σ.fam q (0, 1)| ≤
        Cθ * (β + 4 * γ + A + γ) + (L₁ + B) + γ) ∧
      ∀ i ∈ t, ∀ z ∈ Q i, z ∈ σ.done ∨ θ i z = 1 → ∀ s ∈ Ioo (a i) (b i),
        IsValidPoint Fn gn (linePoint s z) := by
  have hpatch := fun i (hi : i ∈ t) ↦ σ.exists_interval_patch hf hA hB hrR hγ hβ hL₁ hfx
    (hQc i hi) (hQO i hi) (hθ i) (hθ₀ i) (hθQ i) hCθ₀ (hCθ i) (hin i hi) (hend i hi) (hlt i hi)
  choose! F' gF' ε hε hF' hgF' heq hb₀ hb₁ hval using hpatch
  let supp : ι → Set ((ℝ × ℝ) × P) := fun i ↦
    {q | lineParam q ∈ Q i ∧ q.1.1 ∈ Icc (a i + ε i / 2) (b i - ε i / 2)}
  have hIcc : ∀ i ∈ t, Icc (a i + ε i / 2) (b i - ε i / 2) ⊆ Ioo (a i) (b i) :=
    fun i hi s hs ↦ ⟨by linarith [hs.1, hε i hi], by linarith [hs.2, hε i hi]⟩
  have hsupp : ∀ i ∈ t, IsCompact (supp i) := fun i hi ↦ isCompact_rectangle (hQc i hi) _ _
  obtain ⟨Fn, gn, hFn, hgn, hsum₀, hsum'⟩ := exists_sum_changes t σ.smooth σ.continuous_lab
    hF' hgF' (fun i hi ↦ (hsupp i hi).isClosed) heq
  have hsum : ∀ i ∈ t, ∀ q, lineParam q ∈ Q i → q.1.1 ∈ Ioo (a i) (b i) →
      Fn =ᶠ[𝓝 q] F' i ∧ gn q = gF' i q := fun i hi q hz hs ↦ hsum' i hi q fun j hj hne hc ↦
    hne (hdisj j hj i hi _ hc.1 hz _ (hIcc j hj hc.2) hs)
  refine ⟨Fn, gn, ⋃ i ∈ t, supp i, hFn, hgn, t.isCompact_biUnion hsupp, fun q hq ↦ ?_,
    fun q hq ↦ hsum₀ q fun i hi hc ↦ hq (mem_iUnion₂.2 ⟨i, hi, hc⟩), fun q ↦ ?_, fun q ↦ ?_,
    fun i hi z hz hor s hs ↦
      (hval i hi z hz hor s hs).congr (hsum i hi (linePoint s z) hz hs).1
        (hsum i hi (linePoint s z) hz hs).2⟩
  · obtain ⟨i, hi, hz, hs⟩ := mem_iUnion₂.1 hq
    exact ⟨i, hi, hz, hIcc i hi hs⟩
  · by_cases h : ∃ i ∈ t, q ∈ supp i
    · obtain ⟨i, hi, hz, hs⟩ := h
      rw [(hsum i hi q hz (hIcc i hi hs)).1.eq_of_nhds]
      exact hb₀ i hi q
    · rw [(hsum₀ q fun i hi hc ↦ h ⟨i, hi, hc⟩).1.eq_of_nhds, sub_self, abs_zero]
      linarith
  · by_cases h : ∃ i ∈ t, q ∈ supp i
    · obtain ⟨i, hi, hz, hs⟩ := h
      rw [fibreDeriv_eq_of_eventuallyEq (hsum i hi q hz (hIcc i hi hs)).1]
      exact hb₁ i hi q
    · rw [fibreDeriv_eq_of_eventuallyEq (hsum₀ q fun i hi hc ↦ h ⟨i, hi, hc⟩).1, sub_self,
        abs_zero]
      positivity

omit [NormedSpace ℝ P] in
/-- A further change on a compact set of a state is a state, with the sums of the bounds, valid
where the new family is. -/
theorem EngineState.exists_extend {f g : (ℝ × ℝ) × P → ℝ} {V : Set ((ℝ × ℝ) × P)}
    {O : Set (ℝ × P)} {R β ρ r A B β' ρ' r' A' B' : ℝ} (σ : EngineState f g V O R β ρ r A B)
    (hβ : β ≤ β') (hρ : ρ' ≤ ρ) {Fn gn : (ℝ × ℝ) × P → ℝ} (hFn : IsSmoothAlongFibres Fn univ)
    (hgn : Continuous gn) {Z : Set ((ℝ × ℝ) × P)} (hZ : IsCompact Z)
    (heq : ∀ q ∉ Z, Fn =ᶠ[𝓝 q] σ.fam ∧ gn q = σ.lab q)
    (hsub : ∀ q ∈ Z, q.1.1 ∈ Icc (-R) R ∧ lineParam q ∈ O ∧ |f q| ≤ β')
    (hfar : Disjoint Z (cthickening ρ' V)) (hA' : ∀ q, |Fn q - σ.fam q| ≤ A')
    (hB' : ∀ q, |fibreDeriv Fn q (0, 1) - fibreDeriv σ.fam q (0, 1)| ≤ B')
    {D : Set (ℝ × P)} (hD : IsClosed D)
    (hval : ∀ z ∈ σ.done ∪ D, ∀ s ∈ Icc (-r') r', IsValidPoint Fn gn (linePoint s z)) :
    ∃ τ : EngineState f g V O R β' ρ' r' (A + A') (B + B'), τ.done = σ.done ∪ D :=
  ⟨{ fam := Fn
     lab := gn
     smooth := hFn
     continuous_lab := hgn
     changed := σ.changed ∪ Z
     isCompact_changed := σ.isCompact_changed.union hZ
     eq_of_notMem := fun q hq ↦
      ⟨(heq q fun h ↦ hq (.inr h)).1.eq_of_nhds.trans (σ.eq_of_notMem q fun h ↦ hq (.inl h)).1,
        (heq q fun h ↦ hq (.inr h)).2.trans (σ.eq_of_notMem q fun h ↦ hq (.inl h)).2⟩
     changed_sub := fun q hq ↦ hq.elim
      (fun h ↦ ⟨(σ.changed_sub q h).1, (σ.changed_sub q h).2.1,
        (σ.changed_sub q h).2.2.trans hβ⟩) (hsub q)
     changed_far := (σ.changed_far.mono_right (cthickening_mono hρ V)).union_left hfar
     abs_sub_le := fun q ↦ (_root_.abs_sub_le _ (σ.fam q) _).trans
      (by linarith [hA' q, σ.abs_sub_le q])
     abs_deriv_sub_le := fun q ↦ (_root_.abs_sub_le _ (fibreDeriv σ.fam q (0, 1)) _).trans
      (by linarith [hB' q, σ.abs_deriv_sub_le q])
     done := σ.done ∪ D
     isClosed_done := σ.isClosed_done.union hD
     valid_done := hval }, rfl⟩

/-- One colour of the engine: disjoint boxes with cut-offs, of diameter at most `Δ`, on which `f`
varies by at most `γ`. -/
theorem EngineState.exists_step [FiniteDimensional ℝ P] {f g : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {V : Set ((ℝ × ℝ) × P)} {O : Set (ℝ × P)}
    {R β ρ r A B : ℝ} (σ : EngineState f g V O R β ρ r A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrR : r ≤ R) {ρ₀ : ℝ} (hρρ₀ : ρ ≤ ρ₀)
    (hV : ∀ q ∈ cthickening ρ₀ V, IsValidPoint f g q)
    {γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) {r' ρ' : ℝ} (hr : Δ ≤ r - r')
    (hρ : ρ' + Δ ≤ ρ)
    (hρ' : 0 ≤ ρ') {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hfx : ∀ z ∈ O, ∀ s ∈ Icc (-R) R, |fibreDeriv f (linePoint s z) (0, 1)| ≤ L₁)
    (hmeas : ∀ z ∈ O,
      volume {s | s ∈ Icc (-r) r ∧ |f (linePoint s z)| ≤ β + 3 * γ} < ENNReal.ofReal Δ)
    {κ : Type} (cells : Finset κ) (Q : κ → Set (ℝ × P)) (θ : κ → ℝ × P → ℝ)
    (hQc : ∀ k ∈ cells, IsCompact (Q k)) (hQO : ∀ k ∈ cells, Q k ⊆ O)
    (hQd : (cells : Set κ).PairwiseDisjoint Q) (hQdiam : ∀ k ∈ cells, ∀ z ∈ Q k, ∀ z' ∈ Q k,
      dist z z' ≤ Δ ∧ ∀ s ∈ Icc (-R) R, |f (linePoint s z) - f (linePoint s z')| ≤ γ)
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k)) (hθ₀ : ∀ k z, θ k z ∈ Icc (0 : ℝ) 1)
    (hθQ : ∀ k z, z ∉ Q k → θ k z = 0) {Cθ : ℝ} (hCθ₀ : 0 ≤ Cθ)
    (hCθ : ∀ (k : κ) (z : ℝ × P), |deriv (fun y ↦ θ k (y, z.2)) z.1| ≤ Cθ) :
    ∃ τ : EngineState f g V O R (β + 4 * γ) ρ' r' (A + (β + 4 * γ + A + γ))
        (B + (Cθ * (β + 4 * γ + A + γ) + (L₁ + B) + γ)),
      σ.done ⊆ τ.done ∧ ∀ k ∈ cells, ∀ z, θ k z = 1 → z ∈ τ.done := by
  classical
  have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
  -- a centre and the intervals of each cell
  have hJ := fun k hk ↦ exists_box_intervals (Qk := Q k) (r' := r') (β := β) hfc hrR hγ hΔ₀ hr
    (fun z hz ↦ hmeas z (hQO k hk hz)) fun z hz z' hz' ↦ (hQdiam k hk z hz z' hz').2
  choose! J hJ using hJ
  -- the rectangles to be patched: those away from `V`
  let idx := (cells.sigma J).filter fun i ↦
    ∀ z ∈ Q i.1, ∀ s ∈ Icc i.2.1 i.2.2, linePoint s z ∉ cthickening ρ' V
  have hidx : ∀ i ∈ idx, i.1 ∈ cells ∧ i.2 ∈ J i.1 := fun i hi ↦
    Finset.mem_sigma.1 (Finset.mem_filter.1 hi).1
  obtain ⟨Fn, gn, Z, hFn, hgn, hZ, hZin, heq, hb₀, hb₁, hval⟩ := σ.exists_patches hf hA hB hrR
    hγ hβ hL₁ hfx idx (fun i ↦ Q i.1) (fun i ↦ θ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2)
    (fun i hi ↦ hQc _ (hidx i hi).1) (fun i hi ↦ hQO _ (hidx i hi).1) (fun i ↦ hθ i.1)
    (fun i ↦ hθ₀ i.1) (fun i ↦ hθQ i.1) hCθ₀ (fun i ↦ hCθ i.1)
    (fun i hi z hz ↦ have h := (hJ _ (hidx i hi).1 z hz).1 _ (hidx i hi).2
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun i hi z hz ↦ (hJ _ (hidx i hi).1 z hz).2.2.2.1 _ (hidx i hi).2)
    (fun i hi z hz s hs ↦
      (hJ _ (hidx i hi).1 z hz).2.2.1 _ (hidx i hi).2 s (Ioo_subset_Icc_self hs) hs.1 hs.2)
    fun ⟨k, j⟩ hi ⟨k', j'⟩ hi' z hz hz' s hs hs' ↦ by
      obtain rfl : k = k' := hQd.elim_set (hidx _ hi).1 (hidx _ hi').1 z hz hz'
      obtain rfl : j = j' :=
        (hJ k (hidx _ hi).1 z hz).2.1.elim_set (hidx _ hi).2 (hidx _ hi').2 s hs hs'
      rfl
  -- where no rectangle was patched the current family is already valid
  have hout : ∀ k ∈ cells, ∀ z ∈ Q k, ∀ s ∈ Icc (-r') r',
      (∀ i ∈ idx, z ∈ Q i.1 → s ∉ Ioo i.2.1 i.2.2) →
        IsValidPoint σ.fam σ.lab (linePoint s z) := by
    intro k hk z hzk s hs hp
    by_cases hj : ∃ j ∈ J k, s ∈ Ioo j.1 j.2
    · -- a rectangle near `V`, untouched so far
      obtain ⟨j, hj, hsj⟩ := hj
      have hn : ¬∀ z ∈ Q k, ∀ s ∈ Icc j.1 j.2, linePoint s z ∉ cthickening ρ' V := fun ha ↦
        hp ⟨k, j⟩ (Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hk, hj⟩, ha⟩) hzk hsj
      simp only [not_forall, not_not] at hn
      obtain ⟨z', hz', s', hs', hV'⟩ := hn
      exact σ.isValidPoint_of_mem_cthickening hρρ₀ hV (linePoint_mem_cthickening hρ hρ'
        (fun x hx y hy ↦ (hQdiam k hk x hx y hy).1) ((hJ k hk z hzk).1 j hj).2.2.2 hzk hz'
          (Ioo_subset_Icc_self hsj) hs' hV')
    · refine isValidAt_of_ne_zero (σ.fam_ne_zero hβ (q := linePoint s z) ?_)
      by_contra! h
      exact hj ((hJ k hk z hzk).2.2.2.2 s hs (h.trans (by linarith)))
  obtain ⟨τ, hτ⟩ := σ.exists_extend (β' := β + 4 * γ) (ρ' := ρ') (r' := r') (by linarith)
    (by linarith) hFn hgn hZ heq
    (fun q hq ↦ by
      obtain ⟨i, hi, hz, hs⟩ := hZin q hq
      obtain ⟨e₁, e₂, -, -⟩ := (hJ _ (hidx i hi).1 _ hz).1 _ (hidx i hi).2
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hQO _ (hidx i hi).1 hz,
        ((hJ _ (hidx i hi).1 _ hz).2.2.1 _ (hidx i hi).2 _ (Ioo_subset_Icc_self hs) hs.1 hs.2).le⟩)
    (Set.disjoint_left.2 fun q hq ↦ by
      obtain ⟨i, hi, hz, hs⟩ := hZin q hq
      exact (Finset.mem_filter.1 hi).2 _ hz _ (Ioo_subset_Icc_self hs))
    hb₀ hb₁ (D := ⋃ k ∈ cells, Q k ∩ θ k ⁻¹' {1}) ((cells.finite_toSet).isClosed_biUnion fun k hk ↦
      (hQc k hk).isClosed.inter (isClosed_singleton.preimage (hθ k).continuous))
    fun z hz s hs ↦ by
      by_cases hp : ∃ i ∈ idx, z ∈ Q i.1 ∧ s ∈ Ioo i.2.1 i.2.2
      · obtain ⟨i, hi, hzi, hsi⟩ := hp
        refine hval i hi z hzi (hz.imp_right fun h ↦ ?_) s hsi
        obtain ⟨k, hk, hzk, hk1⟩ := mem_iUnion₂.1 h
        rwa [hQd.elim_set (hidx i hi).1 hk z hzi hzk]
      · push Not at hp
        obtain ⟨hev, hlab⟩ := heq (linePoint s z) fun hc ↦ by
          obtain ⟨i, hi, h₁, h₂⟩ := hZin _ hc
          exact hp i hi h₁ h₂
        refine IsValidPoint.congr ?_ hev hlab
        rcases hz with hd | hz
        · exact σ.valid_done z hd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · obtain ⟨k, hk, hzk, -⟩ := mem_iUnion₂.1 hz
          exact hout k hk z hzk s hs hp
  refine ⟨τ, hτ ▸ subset_union_left, fun k hk z hz ↦ hτ ▸ .inr
    (mem_iUnion₂.2 ⟨k, hk, by_contra fun hc ↦ ?_, hz⟩)⟩
  rw [hθQ k z hc] at hz
  exact zero_ne_one hz

end CobordismLow.DimensionTwo
