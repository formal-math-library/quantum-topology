/-
Making the branches of the saddles of a pair come from the ends or from extrema.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Origins
import Canon.Bridge.Proofs.Sutured.EndFlow.Push

/-!
# Branches from below and to above

The field of a pair is changed on a compact part of the interior, away from its zeros, so that
every branch into a saddle of index one comes from the bottom end or from a source, and, for the
opposite pair, every branch out of a saddle of index two goes to the top end or to a sink.

## Main definitions

* `Sutured.EndFlow.IsChange ι v f v' f'`: the second pair differs from the first on a compact
  part of the interior and has only zeros of the first, near which the fields agree.
* `Sutured.EndFlow.HasLowBranches ι v f`: the branches into index one come from below.
* `Sutured.EndFlow.IsProtected ι v f K`: a closed invariant set that changes may leave fixed.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_branches_push`: one side.
* `Sutured.EndFlow.IsEndPair.exists_branches_to_ends_off`: both sides, off a protected set.
* `Sutured.EndFlow.IsEndPair.exists_branches_to_ends`: both sides.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v v' v'' : M → EuclideanSpace ℝ (Fin n)} {f f' f'' : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

/-- The pair `(v', f')` differs from `(v, f)` only on a compact part of the interior, and each of
its zeros there is a zero of `v` near which the fields agree. -/
structure IsChange (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ)
    (v' : M → EuclideanSpace ℝ (Fin n)) (f' : M → ℝ) : Prop where
  /-- The pairs agree off a compact part of the interior. -/
  exists_compact : ∃ K : Set P, IsCompact K ∧ ∀ q ∉ ι '' K, v' q = v q ∧ f' q = f q
  /-- The new zeros are old ones, with the same field around them. -/
  of_zero : ∀ y, pullField ι v' y = 0 →
    pullField ι v y = 0 ∧ ∀ᶠ z in 𝓝 y, pullField ι v' z = pullField ι v z

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡 n) ∞ P] in
/-- Changes compose. -/
theorem IsChange.trans (h : IsChange ι v f v' f') (h' : IsChange ι v' f' v'' f'') :
    IsChange ι v f v'' f'' := by
  obtain ⟨K, hK, hKe⟩ := h.exists_compact
  obtain ⟨K', hK', hKe'⟩ := h'.exists_compact
  refine ⟨⟨K ∪ K', hK.union hK', fun q hq => ?_⟩, fun y hy => ?_⟩
  · rw [image_union, mem_union, not_or] at hq
    exact ⟨(hKe' q hq.2).1.trans (hKe q hq.1).1, (hKe' q hq.2).2.trans (hKe q hq.1).2⟩
  · obtain ⟨h1, e1⟩ := h'.of_zero y hy
    obtain ⟨h2, e2⟩ := h.of_zero y h1
    exact ⟨h2, by filter_upwards [e1, e2] with z a b using a.trans b⟩

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡 n) ∞ P] in
/-- A pair is a change of itself. -/
theorem IsChange.refl : IsChange ι v f v f :=
  ⟨⟨∅, isCompact_empty, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ hy => ⟨hy, Eventually.of_forall fun _ => rfl⟩⟩

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡 n) ∞ P] in
/-- The opposite pairs of a change form a change. -/
theorem IsChange.neg (hι : IsInteriorModel (n := n) ι) (h : IsChange ι v f v' f') :
    IsChange ι (fun q => -v q) (fun q => -f q) (fun q => -v' q) fun q => -f' q := by
  obtain ⟨K, hK, hKe⟩ := h.exists_compact
  refine ⟨⟨K, hK, fun q hq => ⟨by rw [(hKe q hq).1], by rw [(hKe q hq).2]⟩⟩, fun y hy => ?_⟩
  rw [hι.pullField_neg, neg_eq_zero] at hy
  obtain ⟨h1, e1⟩ := h.of_zero y hy
  refine ⟨by rw [hι.pullField_neg, h1, neg_zero], e1.mono fun z hz => ?_⟩
  rw [hι.pullField_neg, hι.pullField_neg, hz]

/-- The branches into the saddles of index one come from the bottom end or from sources. -/
def HasLowBranches (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ) : Prop :=
  ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ q y, Canon.IsLinearZero (pullField ι v) q 1 → y ≠ q →
    Tendsto (fun t => φ t y) atTop (𝓝 q) → ComesFromBelow ι v f φ y

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A linear zero is a zero. -/
theorem pullField_eq_zero_of_isLinearZero {i : ℕ} {p : P}
    (hp : Canon.IsLinearZero (pullField ι v) p i) : pullField ι v p = 0 := by
  obtain ⟨e, he⟩ := hp.exists_chart
  exact (he.eq_zero_iff he.mem_source).2 rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The orbit of a shifted point comes from below with that of the point. -/
theorem ComesFromBelow.flow (hF : Canon.IsFlowOf φ (pullField ι v)) {y : P}
    (hy : ComesFromBelow ι v f φ y) (s : ℝ) : ComesFromBelow ι v f φ (φ s y) := by
  rcases hy with hy | ⟨p, hp, hlim⟩
  · refine Or.inl ((hy.comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr fun t => ?_)
    simp [hF.map_add]
  · refine Or.inr ⟨p, hp,
      (hlim.comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr fun t => ?_⟩
    simp [hF.map_add]

omit [NeZero n] [IsManifold (𝓡∂ n) ∞ M] in
/-- An orbit of a changed field tending to a point where nothing is changed is eventually one of
the given field. -/
theorem exists_tendsto_of_eventuallyEq [T2Space P] {X Y : P → EuclideanSpace ℝ (Fin n)}
    {ψ : ℝ → P → P} {p x : P} (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) P))
    (hXY : ∀ᶠ z in 𝓝 p, Y z = X z) (hlim : Tendsto (fun t => ψ t x) atTop (𝓝 p)) :
    ∃ T, Tendsto (fun t => φ t (ψ T x)) atTop (𝓝 p) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually hXY)
  refine ⟨T + 1, (hlim.comp (tendsto_atTop_add_const_right _ (T + 1) tendsto_id)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := hψ.eqOn_of_forall_eq hφ hX (x := ψ (T + 1) x) (a := -1) (b := t + 1)
    ⟨by linarith, by linarith⟩ (fun u hu => ?_) ⟨by linarith, by linarith⟩
  · simpa [← hψ.map_add] using h.symm
  · rw [← hψ.map_add]
    exact (hT _ (by linarith [hu.1])).symm

variable [T2Space M] [T2Space P] [CompactSpace M]

/-- The set `K` of the model is closed and invariant, has no extremum, its saddles of index one
lie below zero and those of index two above, and their branches lie in it and join them to the
ends.  A change that fixes field and height on such a set keeps it so. -/
structure IsProtected (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ) (K : Set P) :
    Prop where
  /-- The set is closed. -/
  isClosed : IsClosed K
  /-- The set consists of orbits. -/
  invariant : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ t, ∀ y ∈ K, φ t y ∈ K
  /-- Its zeros are saddles at their places. -/
  index : ∀ z ∈ K, pullField ι v z = 0 →
    IsLinearZero (pullField ι v) z 1 ∧ f (ι z) < 0 ∨ IsLinearZero (pullField ι v) z 2 ∧ 0 < f (ι z)
  /-- The branches into its saddles of index one lie in it and come from the bottom end. -/
  low : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ p ∈ K, IsLinearZero (pullField ι v) p 1 → ∀ x, x ≠ p →
    Tendsto (fun t => φ t x) atTop (𝓝 p) →
      x ∈ K ∧ Tendsto (fun t => f (ι (φ t x))) atBot (𝓝 (-1))
  /-- The branches out of its saddles of index two lie in it and go to the top end. -/
  high : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ p ∈ K, IsLinearZero (pullField ι v) p 2 → ∀ x, x ≠ p →
    Tendsto (fun t => φ t x) atBot (𝓝 p) →
      x ∈ K ∧ Tendsto (fun t => f (ι (φ t x))) atTop (𝓝 1)

namespace IsProtected

variable {K : Set P}

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [T2Space P] [CompactSpace M] in
/-- The empty set is protected. -/
theorem empty : IsProtected ι v f ∅ :=
  ⟨isClosed_empty, by simp, by simp, by simp, by simp⟩

/-- A change that fixes field and height on the set keeps it protected. -/
theorem of_isChange (hK : IsProtected ι v f K) (h : IsEndPair ι v f) (h' : IsEndPair ι v' f')
    (hc : IsChange ι v f v' f') (hv : EqOn (pullField ι v') (pullField ι v) K)
    (hf : EqOn (f' ∘ ι) (f ∘ ι) K) : IsProtected ι v' f' K := by
  obtain ⟨Θ₀, φ₀, hF₀⟩ := h.exists_isPairFlow
  have hinv := hK.invariant Θ₀ φ₀ hF₀
  have hsame : ∀ Θ ψ, IsPairFlow ι v' Θ ψ → ∀ y ∈ K, ∀ t, ψ t y = φ₀ t y := fun Θ ψ hψ y hy =>
    hF₀.isFlowOf.eq_of_forall_eq hψ.isFlowOf h'.contMDiff_pull fun t => hv (hinv t y hy)
  have hgerm : ∀ {p i}, p ∈ K → IsLinearZero (pullField ι v') p i →
      IsLinearZero (pullField ι v) p i ∧ ∀ᶠ z in 𝓝 p, pullField ι v' z = pullField ι v z :=
    fun {p i} _ hp =>
      have he := (hc.of_zero p (pullField_eq_zero_of_isLinearZero hp)).2
      ⟨hp.congr (he.mono fun z hz => hz.symm), he⟩
  refine ⟨hK.isClosed, fun Θ ψ hψ t y hy => hsame Θ ψ hψ y hy t ▸ hinv t y hy, fun z hz h0 => ?_,
    fun Θ ψ hψ p hp hp1 x hne hx => ?_, fun Θ ψ hψ p hp hp2 x hne hx => ?_⟩
  · obtain ⟨h0', he⟩ := hc.of_zero z h0
    rw [show f' (ι z) = f (ι z) from hf hz]
    exact (hK.index z hz h0').imp (And.imp_left fun h1 => h1.congr he)
      (And.imp_left fun h1 => h1.congr he)
  · obtain ⟨hp', he⟩ := hgerm hp hp1
    obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hF₀.isFlowOf hψ.isFlowOf h.contMDiff_pull he hx
    have hne' : ψ T x ≠ p := fun e => hne <| by
      rw [← hψ.isFlowOf.neg_apply T x, e,
        hψ.flow_eq_self h' (pullField_eq_zero_of_isLinearZero hp1)]
    obtain ⟨hK', hlim⟩ := hK.low Θ₀ φ₀ hF₀ p hp hp' _ hne' hT
    have hx0 : x = φ₀ (-T) (ψ T x) := by
      rw [← hsame Θ ψ hψ _ hK', hψ.isFlowOf.neg_apply]
    have hxK : x ∈ K := hx0 ▸ hinv _ _ hK'
    refine ⟨hxK, (hlim.comp (tendsto_atBot_add_const_right _ (-T) tendsto_id)).congr fun t => ?_⟩
    show f (ι (φ₀ (t + -T) (ψ T x))) = f' (ι (ψ t x))
    rw [hF₀.isFlowOf.map_add, ← hx0, hsame Θ ψ hψ x hxK]
    exact (hf (hinv _ _ hxK)).symm
  · obtain ⟨hp', he⟩ := hgerm hp hp2
    obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq (φ := fun t => φ₀ (-t)) (ψ := fun t => ψ (-t))
      (hF₀.neg h).isFlowOf (hψ.neg h').isFlowOf h.neg.contMDiff_pull
      (he.mono fun z hz => by simp [h.isInteriorModel.pullField_neg, hz])
      (hx.comp tendsto_neg_atTop_atBot)
    have hne' : ψ (-T) x ≠ p := fun e => hne <| by
      rw [← hψ.isFlowOf.neg_apply (-T) x, e,
        hψ.flow_eq_self h' (pullField_eq_zero_of_isLinearZero hp2)]
    have hT' : Tendsto (fun t => φ₀ t (ψ (-T) x)) atBot (𝓝 p) := by
      simpa [Function.comp_def] using hT.comp tendsto_neg_atBot_atTop
    obtain ⟨hK', hlim⟩ := hK.high Θ₀ φ₀ hF₀ p hp hp' _ hne' hT'
    have hx0 : x = φ₀ T (ψ (-T) x) := by
      rw [← hsame Θ ψ hψ _ hK', ← hψ.isFlowOf.map_add, add_neg_cancel, hψ.isFlowOf.map_zero]
    have hxK : x ∈ K := hx0 ▸ hinv _ _ hK'
    refine ⟨hxK, (hlim.comp (tendsto_atTop_add_const_right _ T tendsto_id)).congr fun t => ?_⟩
    show f (ι (φ₀ (t + T) (ψ (-T) x))) = f' (ι (ψ t x))
    rw [hF₀.isFlowOf.map_add, ← hx0, hsame Θ ψ hψ x hxK]
    exact (hf (hinv _ _ hxK)).symm

end IsProtected

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

omit [CompactSpace M] in
/-- A change of the field on a compact set which is slower than the field keeps a pair. -/
theorem add {Z : P → EuclideanSpace ℝ (Fin n)} {K : Set P}
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) P))
    (hK : IsCompact K) (hZK : ∀ y ∉ K, Z y = 0)
    (hlt : ∀ y ∈ K, |differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (Z y)| <
      differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y)) :
    IsEndPair ι (fun q => v q + extendField ι Z q) f ∧
      IsChange ι v f (fun q => v q + extendField ι Z q) f ∧
      (∀ y, pullField ι (fun q => v q + extendField ι Z q) y = pullField ι v y + Z y) ∧
      ∀ y, pullField ι v y = 0 → y ∉ K := by
  have hι := h.isInteriorModel
  have he : ∀ y, pullField ι (fun q => v q + extendField ι Z q) y = pullField ι v y + Z y :=
    fun y => by rw [hι.pullField_add, hι.pullField_extendField]
  have hne : ∀ y, pullField ι v y = 0 → y ∉ K := fun y h0 hy => by
    have := hlt y hy
    rw [h0, map_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg _))
  have hpos : ∀ y ∈ K,
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y + Z y) := fun y hy => by
    rw [map_add]
    linarith [hlt y hy, neg_abs_le (differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (Z y))]
  have hzero : ∀ y, pullField ι v y + Z y = 0 → y ∉ K ∧ pullField ι v y = 0 := fun y h0 => by
    have hyK : y ∉ K := fun hy => by
      have := hpos y hy
      rw [h0, map_zero] at this
      exact lt_irrefl _ this
    exact ⟨hyK, by rwa [hZK y hyK, add_zero] at h0⟩
  have hb : ∀ q, (𝓡∂ n).IsBoundaryPoint q → extendField ι Z q = 0 := fun q hq =>
    hι.extendField_eq_zero hZK fun ⟨y, _, hy⟩ =>
      ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint q).1 hq (hy ▸ hι.mem_interior y)
  have hnear : ∀ y ∉ K, ∀ᶠ z in 𝓝 y, pullField ι v z + Z z = pullField ι v z := fun y hy => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [hZK z hz, add_zero]
  refine ⟨⟨hι, h.contMDiff_field.add_section (hι.contMDiff_extendField hZ hK hZK),
    h.contMDiff_height, h.abs_le, h.abs_lt, fun q hq => ?_, fun q hq => ?_, fun y hy => ?_,
    h.finite_zero.subset fun y hy => ?_, fun q hq => ?_⟩, ⟨⟨K, hK, fun q hq => ?_⟩, fun y hy => ?_⟩,
    he, hne⟩
  · simp [hb q hq, h.tangent q hq]
  · rw [hb q hq, add_zero]
    exact h.eq_zero_iff q hq
  · rw [he] at hy
    obtain ⟨hyK, h0⟩ := hzero y hy
    obtain ⟨i, hi⟩ := h.linear y h0
    refine ⟨i, hi.congr ((hnear y hyK).mono fun z hz => ?_)⟩
    rw [he, hz]
  · exact (hzero y ((he y).symm.trans hy)).2
  · by_cases hqK : q ∈ ι '' K
    · obtain ⟨y, hy, rfl⟩ := hqK
      have := hpos y hy
      rw [← he, h.differential_comp] at this
      exact this
    · rw [hι.extendField_eq_zero hZK hqK, add_zero] at hq ⊢
      exact h.increases q hq
  · exact ⟨by rw [hι.extendField_eq_zero hZK hq, add_zero], rfl⟩
  · rw [he] at hy
    obtain ⟨hyK, h0⟩ := hzero y hy
    exact ⟨h0, (hnear y hyK).mono fun z hz => (he z).trans hz⟩

/-- Both branches into one saddle of index one are made to come from below. -/
theorem exists_branch_push {p : P} (hp : IsLinearZero (pullField ι v) p 1) {G : Set P}
    (hG : IsClosed G) (hpG : p ∉ G) :
    ∃ v', IsEndPair ι v' f ∧ IsChange ι v f v' f ∧ EqOn (pullField ι v') (pullField ι v) G ∧
      (∀ y, pullField ι v y = 0 → ∀ᶠ z in 𝓝 y, pullField ι v' z = pullField ι v z) ∧
      ∀ Θ ψ, IsPairFlow ι v' Θ ψ → ∀ x, x ≠ p → Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ComesFromBelow ι v' f ψ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  obtain ⟨Z, K, hZ, hK, hKG, hZK, hlt, hpush⟩ :=
    exists_push_into_branches h.contMDiff_pull h.contMDiff_comp hF.isFlowOf
      (fun z hz => h.differential_pos hz) (fun z => hF.monotone_comp h z)
      (fun z hz => by
        have h1 := hF.strictMono_height h
          (fun h0 => hz ((h.isInteriorModel.pullField_eq_zero_iff v z).2 h0)) one_pos
        show f (ι z) < f (ι (φ 1 z))
        rw [hF.map_flow]
        simpa using h1)
      (hF.dense_comesFromBelow h) (fun t y hy => hy.flow hF.isFlowOf t) hp hG hpG
  obtain ⟨h', hc, he, hne⟩ := h.add hZ hK hZK hlt
  have hz : ∀ y, pullField ι v y = 0 → ∀ᶠ z in 𝓝 y,
      pullField ι (fun q => v q + extendField ι Z q) z = pullField ι v z := fun y hy => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (hne y hy)] with z hz
    rw [he, hZK z hz, add_zero]
  refine ⟨_, h', hc, fun y hy => by rw [he, hZK y fun hyK => hKG.le_bot ⟨hyK, hy⟩, add_zero],
    hz, fun Θ' ψ hψ x hxp hx => ?_⟩
  obtain ⟨y, τ, hy, rfl, hpast⟩ :=
    hpush ψ (funext he ▸ hψ.isFlowOf) x hxp hx
  refine ComesFromBelow.flow hψ.isFlowOf ?_ τ
  rcases hy with hy | ⟨q, hq, hlim⟩
  · refine Or.inl (hy.congr' ?_)
    filter_upwards [eventually_le_atBot 0] with t ht
    simp [hpast t ht]
  · refine Or.inr ⟨q, hq.congr (hz q (pullField_eq_zero_of_isLinearZero hq)), hlim.congr' ?_⟩
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [hpast t ht]

/-- All branches into the saddles of index one are made to come from below, by a change that
fixes a closed set in which the branches into such saddles already do and stay. -/
theorem exists_branches_push {K : Set P} (hK : IsClosed K)
    (hKQ : ∀ Θ φ, IsPairFlow ι v Θ φ → ∀ p ∈ K, IsLinearZero (pullField ι v) p 1 → ∀ x, x ≠ p →
      Tendsto (fun t => φ t x) atTop (𝓝 p) → ComesFromBelow ι v f φ x) :
    ∃ v', IsEndPair ι v' f ∧ IsChange ι v f v' f ∧ EqOn (pullField ι v') (pullField ι v) K ∧
      (∀ y, pullField ι v y = 0 → ∀ᶠ z in 𝓝 y, pullField ι v' z = pullField ι v z) ∧
      HasLowBranches ι v' f := by
  have hfin : {p | IsLinearZero (pullField ι v) p 1}.Finite :=
    h.finite_zero.subset fun p hp => pullField_eq_zero_of_isLinearZero hp
  suffices H : ∀ Q ⊆ {p | IsLinearZero (pullField ι v) p 1}, Q.Finite → ∃ v', IsEndPair ι v' f ∧
      IsChange ι v f v' f ∧ EqOn (pullField ι v') (pullField ι v) K ∧
      (∀ y, pullField ι v y = 0 → ∀ᶠ z in 𝓝 y, pullField ι v' z = pullField ι v z) ∧
      ∀ Θ ψ, IsPairFlow ι v' Θ ψ → ∀ p ∈ Q ∪ {p ∈ K | IsLinearZero (pullField ι v) p 1},
        ∀ x, x ≠ p → Tendsto (fun t => ψ t x) atTop (𝓝 p) → ComesFromBelow ι v' f ψ x by
    obtain ⟨v', h', hc, hYK, hYc, hb⟩ := H _ subset_rfl hfin
    refine ⟨v', h', hc, hYK, hYc, fun Θ ψ hψ p x hp => hb Θ ψ hψ p (Or.inl ?_) x⟩
    exact hp.congr ((hc.of_zero p (pullField_eq_zero_of_isLinearZero hp)).2.mono fun z hz => hz.symm)
  intro Q hQ hQfin
  induction Q, hQfin using Set.Finite.induction_on with
  | empty => exact ⟨v, h, IsChange.refl, fun _ _ => rfl,
      fun q _ => Eventually.of_forall fun _ => rfl, fun Θ ψ hψ p hp => by
        rcases hp with hp | ⟨hp, hp1⟩
        exacts [hp.elim, hKQ Θ ψ hψ p hp hp1]⟩
  | @insert a D₀ ha₀ hD₀ ih =>
    obtain ⟨v₁, h₁, hc₁, hYK, hYc, hb⟩ := ih ((subset_insert _ _).trans hQ)
    set D := D₀ ∪ {p ∈ K | IsLinearZero (pullField ι v) p 1}
    by_cases haK : a ∈ K
    · refine ⟨v₁, h₁, hc₁, hYK, hYc, fun Θ ψ hψ p hp => hb Θ ψ hψ p ?_⟩
      rcases hp with (rfl | hp) | hp
      exacts [Or.inr ⟨haK, hQ (mem_insert p D₀)⟩, Or.inl hp, Or.inr hp]
    have ha : a ∉ D := fun h' => h'.elim ha₀ fun h'' => haK h''.1
    have hD : D.Finite := hD₀.union (hfin.subset fun p hp => hp.2)
    have hQ' : insert a D ⊆ {p | IsLinearZero (pullField ι v) p 1} :=
      insert_subset (hQ (mem_insert a D₀))
        (union_subset ((subset_insert _ _).trans hQ) fun p hp => hp.2)
    obtain ⟨Θ, φ, hF⟩ := h₁.exists_isPairFlow
    have hto : ∀ {q i}, IsLinearZero (pullField ι v) q i → IsLinearZero (pullField ι v₁) q i :=
      fun {q i} hq => hq.congr (hYc q (pullField_eq_zero_of_isLinearZero hq))
    have ha1 : IsLinearZero (pullField ι v₁) a 1 := hto (hQ' (mem_insert a D))
    have hD1 : ∀ q ∈ D, IsLinearZero (pullField ι v₁) q 1 :=
      fun q hq => hto (hQ' (mem_insert_of_mem a hq))
    set G₀ := lowBranches ι v₁ φ D
    have hG₀c : IsClosed G₀ := hF.isClosed_branches h₁ hD hD1
      fun x q hq hne hlim => hb Θ φ hF q hq x hne hlim
    have haG : a ∉ K ∪ G₀ := by
      rintro (hK' | h0 | ⟨q, hq, hlim⟩)
      · exact haK hK'
      · exact zero_ne_one (IsLinearZero.unique h0 ha1)
      · have : a = q := tendsto_nhds_unique
          (by simp [hF.flow_eq_self h₁ (pullField_eq_zero_of_isLinearZero ha1)]) hlim
        exact ha (this ▸ hq)
    obtain ⟨v₂, h₂, hc₂, hY'G, hY'c, hb'⟩ :=
      h₁.exists_branch_push ha1 (hK.union hG₀c) haG
    refine ⟨v₂, h₂, hc₁.trans hc₂, fun z hz => (hY'G (Or.inl hz)).trans (hYK hz), fun q hq => ?_,
      fun Θ' ψ hψ p hp x hne hlim => ?_⟩
    · filter_upwards [hYc q hq, hY'c q
        ((hYc q hq).self_of_nhds.trans hq)] with z e₁ e₂
      exact e₂.trans e₁
    rw [insert_union] at hp
    rcases hp with rfl | hp
    · exact hb' Θ' ψ hψ x hne hlim
    · have hpc := pullField_eq_zero_of_isLinearZero (hD1 p hp)
      obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hF.isFlowOf hψ.isFlowOf h₁.contMDiff_pull
        (hY'c p hpc) hlim
      have heq : ∀ t, ψ t (ψ T x) = φ t (ψ T x) :=
        hF.isFlowOf.eq_of_forall_eq hψ.isFlowOf h₂.contMDiff_pull fun t =>
          hY'G (Or.inr (Or.inr ⟨p, hp, (hT.comp
            (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u =>
              hF.isFlowOf.map_add u t _⟩))
      have hne' : ψ T x ≠ p := fun he => hne <| by
        have := congrArg (ψ (-T)) he
        rwa [hψ.isFlowOf.neg_apply, hψ.flow_eq_self h₂
          ((hY'c p hpc).self_of_nhds.trans hpc)] at this
      have hx' : x = ψ (-T) (ψ T x) := (hψ.isFlowOf.neg_apply T x).symm
      rw [hx']
      refine ComesFromBelow.flow hψ.isFlowOf ?_ (-T)
      rcases hb Θ φ hF p hp _ hne' hT with hy | ⟨q, hq, hq'⟩
      · exact Or.inl (hy.congr fun t => by simp [heq t])
      · exact Or.inr ⟨q, hq.congr (hY'c q (pullField_eq_zero_of_isLinearZero hq)),
          hq'.congr fun t => (heq t).symm⟩

end IsEndPair

/-! ## Both sides in dimension three -/

section Three

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} [T2Space M] [T2Space P] [CompactSpace M]

namespace IsProtected

variable {K : Set P}

/-- The set is protected for the opposite pair. -/
theorem neg (hK : IsProtected ι v f K) (h : IsEndPair ι v f) :
    IsProtected ι (fun q => -v q) (fun q => -f q) K := by
  have hn : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => h.isInteriorModel.pullField_neg v y
  have hflow : ∀ Θ φ, IsPairFlow ι (fun q => -v q) Θ φ →
      IsPairFlow ι v Θ.reverse fun t => φ (-t) := fun Θ φ hF => by
    simpa using hF.neg h.neg
  refine ⟨hK.isClosed, fun Θ φ hF t y hy => ?_, fun z hz h0 => ?_, fun Θ φ hF p hp hp1 x hne hx => ?_,
    fun Θ φ hF p hp hp2 x hne hx => ?_⟩
  · simpa using hK.invariant _ _ (hflow Θ φ hF) (-t) y hy
  · rw [hn] at h0 ⊢
    rcases hK.index z hz (neg_eq_zero.1 h0) with ⟨h', hs⟩ | ⟨h', hs⟩
    · exact Or.inr ⟨by simpa using h'.neg, neg_pos.2 hs⟩
    · exact Or.inl ⟨by simpa using h'.neg, neg_neg_iff_pos.2 hs⟩
  · rw [hn] at hp1
    obtain ⟨hxK, hlim⟩ := hK.high _ _ (hflow Θ φ hF) p hp (by simpa using hp1.neg) x hne
      (hx.comp tendsto_neg_atBot_atTop)
    exact ⟨hxK, by simpa [Function.comp_def] using (hlim.comp tendsto_neg_atBot_atTop).neg⟩
  · rw [hn] at hp2
    obtain ⟨hxK, hlim⟩ := hK.low _ _ (hflow Θ φ hF) p hp (by simpa using hp2.neg) x hne
      (hx.comp tendsto_neg_atTop_atBot)
    exact ⟨hxK, by simpa [Function.comp_def] using (hlim.comp tendsto_neg_atTop_atBot).neg⟩

end IsProtected

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

/-- The field is changed off a protected set so that both kinds of branches end at ends or
extrema. -/
theorem exists_branches_to_ends_off {K : Set P} (hK : IsProtected ι v f K) :
    ∃ v', IsEndPair ι v' f ∧ IsChange ι v f v' f ∧ EqOn (pullField ι v') (pullField ι v) K ∧
      HasLowBranches ι v' f ∧ HasLowBranches ι (fun q => -v' q) fun q => -f q := by
  obtain ⟨v₁, h₁, hc₁, hK₁, -, hlow⟩ := h.exists_branches_push hK.isClosed
    fun Θ φ hF p hp hp1 x hne hx => Or.inl (hK.low Θ φ hF p hp hp1 x hne hx).2
  have hKn := (hK.of_isChange h h₁ hc₁ hK₁ (fun _ _ => rfl)).neg h₁
  obtain ⟨Θ, φ, hF⟩ := h₁.exists_isPairFlow
  set G := lowBranches ι v₁ φ {q | IsLinearZero (pullField ι v₁) q 1}
  have hG : IsClosed G := hF.isClosed_branches h₁
    (h₁.finite_zero.subset fun q hq => pullField_eq_zero_of_isLinearZero hq) (fun q hq => hq)
    fun x q hq hne hlim => hlow Θ φ hF q x hq hne hlim
  have hι := h.isInteriorModel
  have hn : ∀ w : M → EuclideanSpace ℝ (Fin 3),
      pullField ι (fun q => -w q) = fun y => -pullField ι w y :=
    fun w => funext fun y => hι.pullField_neg w y
  obtain ⟨v₂, h₂, hc₂, hG₂, hz₂, hhigh⟩ := h₁.neg.exists_branches_push (hK.isClosed.union hG)
    fun Θ' φ' hF' p hpG hp x hne hx => by
    rcases hpG with hpK | hpG
    · exact Or.inl (hKn.low Θ' φ' hF' p hpK hp x hne hx).2
    exfalso
    rw [hn] at hp
    have hp2 : IsLinearZero (pullField ι v₁) p 2 := by simpa using hp.neg
    rcases hpG with h0 | ⟨q, hq, hlim⟩
    · exact absurd (IsLinearZero.unique h0 hp2) (by omega)
    · have : p = q := tendsto_nhds_unique
        (by simp [hF.flow_eq_self h₁ (pullField_eq_zero_of_isLinearZero hp2)]) hlim
      exact absurd (hp2.unique (this ▸ hq)) (by omega)
  have h₃ : IsEndPair ι (fun q => -v₂ q) f := by simpa using h₂.neg
  have hc₃ : IsChange ι v₁ f (fun q => -v₂ q) f := by simpa using hc₂.neg hι
  have hz₃ : ∀ y, pullField ι v₁ y = 0 →
      ∀ᶠ z in 𝓝 y, pullField ι (fun q => -v₂ q) z = pullField ι v₁ z := fun y hy => by
    filter_upwards [hz₂ y (by simp [hn, hy])] with z hz
    rw [hι.pullField_neg, hz, hι.pullField_neg, neg_neg]
  refine ⟨_, h₃, hc₁.trans hc₃, fun y hy => ?_, fun Θ' ψ hψ q x hq hne hlim => ?_,
    by simpa using hhigh⟩
  · rw [hι.pullField_neg, hG₂ (Or.inl hy), hι.pullField_neg, neg_neg, hK₁ hy]
  have hq0 := (hc₃.of_zero q (pullField_eq_zero_of_isLinearZero hq)).1
  have hq1 : IsLinearZero (pullField ι v₁) q 1 := hq.congr ((hz₃ q hq0).mono fun z hz => hz.symm)
  obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hF.isFlowOf hψ.isFlowOf h₁.contMDiff_pull
    (hz₃ q hq0) hlim
  have heq : ∀ t, ψ t (ψ T x) = φ t (ψ T x) :=
    hF.isFlowOf.eq_of_forall_eq hψ.isFlowOf h₃.contMDiff_pull fun t => by
      rw [hι.pullField_neg, hG₂ (Or.inr <| Or.inr ⟨q, hq1, (hT.comp
        (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u =>
          hF.isFlowOf.map_add u t _⟩), hι.pullField_neg, neg_neg]
  have hne' : ψ T x ≠ q := fun he => hne <| by
    have := congrArg (ψ (-T)) he
    rwa [hψ.isFlowOf.neg_apply, hψ.flow_eq_self h₃ (pullField_eq_zero_of_isLinearZero hq)] at this
  have hx' : x = ψ (-T) (ψ T x) := (hψ.isFlowOf.neg_apply T x).symm
  rw [hx']
  refine ComesFromBelow.flow hψ.isFlowOf ?_ (-T)
  rcases hlow Θ φ hF q _ hq1 hne' hT with hy | ⟨p, hp, hp'⟩
  · exact Or.inl (hy.congr fun t => by simp [heq t])
  · exact Or.inr ⟨p, hp.congr (hz₃ p (pullField_eq_zero_of_isLinearZero hp)),
      hp'.congr fun t => (heq t).symm⟩

/-- The field is changed so that both kinds of branches end at ends or extrema. -/
theorem exists_branches_to_ends :
    ∃ v', IsEndPair ι v' f ∧ IsChange ι v f v' f ∧ HasLowBranches ι v' f ∧
      HasLowBranches ι (fun q => -v' q) fun q => -f q := by
  obtain ⟨v', h', hc, -, hlo, hhi⟩ := h.exists_branches_to_ends_off IsProtected.empty
  exact ⟨v', h', hc, hlo, hhi⟩

end IsEndPair

end Three

end Sutured.EndFlow
