/-
The number of Z-paths between critical points of equal index over an interval.
-/
import Canon.Geometry.Manifold.MorseTheory.ZPath
import Canon.Lemmas.ComplementaryLemmas.ZPath.Regular
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Lemmas

/-!
# The number of Z-paths over an interval

Let the critical loci of a function on a trivial bundle over the line be constant sections, and let
there be only one flow line between critical points of equal index, over `0`, from `p` to `q`. We
count the Z-paths over `[-1, 1]` between critical points of equal index: one from each point to
itself, and one, up to sign, from `p` to `q`.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.HandleSlide

/-- The function on the base. -/
def h (b : ℝ) : ℝ := b ^ 3 / 3 - b

/-- Its gradient. -/
def η (b : ℝ) : TangentSpace 𝓘(ℝ) b := (b ^ 2 - 1 : ℝ)

/-- The flow line of `-η` from `-1` to `1`. -/
def α : PathSegment ℝ := ⟨-1, 1, fun t ↦ t⟩

theorem isBaseFlowLine {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    PathSegment.IsBaseFlowLine 𝓘(ℝ) η ⟨a, b, fun t ↦ t⟩ := by
  refine ⟨hab, ⟨hab.le, continuousOn_id, injOn_id _⟩, PathSegment.isRegular_of_hasDerivAt
    contDiff_id (fun t _ ↦ hasDerivAt_id t) fun _ _ _ ↦ one_ne_zero, fun t ht ↦ ?_⟩
  have ht : 0 < 1 - t ^ 2 := by nlinarith [ht.1.trans_le' ha, ht.2.trans_le hb]
  refine ⟨1 / (1 - t ^ 2), by positivity, hasMFDerivAt_iff_hasFDerivAt.2 ?_⟩
  have : HasDerivAt (fun t : ℝ ↦ t) (-((1 / (1 - t ^ 2)) * (t ^ 2 - 1))) t :=
    (hasDerivAt_id' t).congr_deriv (by field_simp; ring)
  exact this

/-- Two paths with the same end points are equal up to a change of the parameter if both run in a
set on which a function `x` is injective. -/
theorem reparam_of_injOn {X : Type*} {S : Set X} {x : X → ℝ} (hx : InjOn x S)
    {σ τ : PathSegment X} (hσ : σ.lo < σ.hi) (hτ : τ.lo < τ.hi)
    (hσS : MapsTo σ.toFun (Icc σ.lo σ.hi) S) (hτS : MapsTo τ.toFun (Icc τ.lo τ.hi) S)
    (hσi : InjOn σ.toFun (Icc σ.lo σ.hi)) (hτi : InjOn τ.toFun (Icc τ.lo τ.hi))
    (hσc : ContinuousOn (x ∘ σ.toFun) (Icc σ.lo σ.hi))
    (hτc : ContinuousOn (x ∘ τ.toFun) (Icc τ.lo τ.hi))
    (hlo : τ.toFun τ.lo = σ.toFun σ.lo) (hhi : τ.toFun τ.hi = σ.toFun σ.hi) : σ.Reparam τ := by
  wlog hg : StrictMonoOn (x ∘ σ.toFun) (Icc σ.lo σ.hi) generalizing x
  · exact this (x := fun z ↦ -x z) (fun a ha b hb hab ↦ hx ha hb (neg_inj.1 hab)) hσc.neg hτc.neg
      ((hσc.strictMonoOn_of_injOn_Icc' hσ.le (hx.comp hσi hσS)).resolve_left hg).neg
  have hg' : StrictMonoOn (x ∘ τ.toFun) (Icc τ.lo τ.hi) :=
    (hτc.strictMonoOn_of_injOn_Icc' hτ.le (hx.comp hτi hτS)).resolve_right fun h ↦ by
      have h1 := hg (left_mem_Icc.2 hσ.le) (right_mem_Icc.2 hσ.le) hσ
      have h2 := h (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le) hτ
      simp only [Function.comp_apply, hlo, hhi] at h1 h2
      exact lt_asymm h1 h2
  have hI : x ∘ τ.toFun '' Icc τ.lo τ.hi = x ∘ σ.toFun '' Icc σ.lo σ.hi := by
    rw [hσc.image_Icc_of_monotoneOn hσ.le hg.monotoneOn,
      hτc.image_Icc_of_monotoneOn hτ.le hg'.monotoneOn, Function.comp_apply, Function.comp_apply,
      hlo, hhi, Function.comp_apply, Function.comp_apply]
  let φ := fun t ↦ Function.invFunOn (x ∘ σ.toFun) (Icc σ.lo σ.hi) (x (τ.toFun t))
  have hφ {t : ℝ} (ht : t ∈ Icc τ.lo τ.hi) :
      φ t ∈ Icc σ.lo σ.hi ∧ x (σ.toFun (φ t)) = x (τ.toFun t) :=
    Function.invFunOn_pos (f := x ∘ σ.toFun) (hI.le ⟨t, ht, rfl⟩)
  refine ⟨φ, fun s hs t ht hst ↦ (hg.lt_iff_lt (hφ hs).1 (hφ ht).1).1 ?_, ?_,
    fun t ht ↦ hx (hτS ht) (hσS (hφ ht).1) (hφ ht).2.symm⟩
  · rw [Function.comp_apply, Function.comp_apply, (hφ hs).2, (hφ ht).2]
    exact hg' hs ht hst
  · refine Subset.antisymm (image_subset_iff.2 fun t ht ↦ (hφ ht).1) fun s hs ↦ ?_
    obtain ⟨t, ht, hts⟩ := hI.ge ⟨s, hs, rfl⟩
    exact ⟨t, ht, hg.injOn (hφ ht).1 hs ((hφ ht).2.trans hts)⟩

/-- Two constant paths at one point are equal up to a change of the parameter. -/
theorem reparam_const {X : Type*} {σ τ : PathSegment X} (hσ : σ.lo = σ.hi) (hτ : τ.lo = τ.hi)
    (h : τ.toFun τ.lo = σ.toFun σ.lo) : σ.Reparam τ := by
  refine ⟨fun _ ↦ σ.lo, fun a ha b hb hab ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [← hτ, Icc_self] at ha hb
    exact absurd hab (ha ▸ hb ▸ lt_irrefl _)
  · rw [← hτ, ← hσ, Icc_self, Icc_self, image_singleton]
  · rw [← hτ, Icc_self] at ht
    rw [ht, h]

variable {F : Type*}

theorem ext {z w : TotalSpace F (Trivial ℝ F)} (h1 : z.proj = w.proj) (h2 : z.2 = w.2) : z = w := by
  obtain ⟨a, u⟩ := z
  obtain ⟨b, v⟩ := w
  obtain rfl : a = b := h1
  obtain rfl : u = v := h2
  rfl

variable [NormedAddCommGroup F]

theorem continuous_mk : Continuous fun z : ℝ × F ↦ (⟨z.1, z.2⟩ : TotalSpace F (Trivial ℝ F)) :=
  (Bundle.Trivial.homeomorphProd ℝ F).symm.continuous

theorem continuous_snd : Continuous fun z : TotalSpace F (Trivial ℝ F) ↦ z.2 :=
  (Bundle.Trivial.homeomorphProd ℝ F).continuous.snd

theorem continuous_proj : Continuous fun z : TotalSpace F (Trivial ℝ F) ↦ z.proj :=
  (Bundle.Trivial.homeomorphProd ℝ F).continuous.fst

variable [NormedSpace ℝ F]
  {f : TotalSpace F (Trivial ℝ F) → ℝ} {ξ : TotalSpace F (Trivial ℝ F) → F} {c : Set F}

theorem isCriticalLocus_iff (hc : c.Countable)
    (hf : ∀ z, z ∈ fiberwiseCriticalSet f ↔ z.2 ∈ c) {p : Set (TotalSpace F (Trivial ℝ F))} :
    IsCriticalLocus f p ↔ ∃ e ∈ c, p = {z | z.2 = e} := by
  have key {z : TotalSpace F (Trivial ℝ F)} (hz : z.2 ∈ c) :
      connectedComponentIn (fiberwiseCriticalSet f) z = {w | w.2 = z.2} := by
    refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · exact hc.isTotallyDisconnected _
        (by rintro _ ⟨w, hw, rfl⟩; exact (hf w).1 (connectedComponentIn_subset _ _ hw))
        (isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn)
        (mem_image_of_mem _ hw) (mem_image_of_mem _ (mem_connectedComponentIn ((hf z).2 hz)))
    · have hr : {w : TotalSpace F (Trivial ℝ F) | w.2 = z.2} =
          range fun b ↦ (⟨b, z.2⟩ : TotalSpace F (Trivial ℝ F)) :=
        Subset.antisymm (fun w hw ↦ ⟨w.proj, ext rfl (Eq.symm hw)⟩) (range_subset_iff.2 fun _ ↦ rfl)
      refine IsPreconnected.subset_connectedComponentIn ?_ rfl fun w hw ↦ (hf w).2 ?_
      · rw [hr]
        exact isPreconnected_range (continuous_mk.comp (continuous_id.prodMk continuous_const))
      · rw [show w.2 = z.2 from hw]
        exact hz
  refine ⟨fun ⟨z, hz, hp⟩ ↦ ⟨z.2, (hf z).1 hz, hp.trans (key ((hf z).1 hz))⟩,
    fun ⟨e, he, hp⟩ ↦ ⟨⟨0, e⟩, (hf _).2 he, hp.trans (key (z := ⟨0, e⟩) he).symm⟩⟩

/-- A flow line over `0` from `p` to `q`. -/
def IsLink (ξ : TotalSpace F (Trivial ℝ F) → F) (p q : F)
    (σ : PathSegment (TotalSpace F (Trivial ℝ F))) : Prop :=
  σ.IsFlowLine ξ ∧ σ.lo < σ.hi ∧ σ.toFun σ.lo = ⟨0, p⟩ ∧ σ.toFun σ.hi = ⟨0, q⟩

/-- The critical loci of `f` are the constant sections with values in `c`. Along a flow line between
critical points the index `ind` does not rise, and it is constant only over `0`, from `p` to `q`,
where there is one flow line. -/
structure IsSlide (f : TotalSpace F (Trivial ℝ F) → ℝ) (ξ : TotalSpace F (Trivial ℝ F) → F)
    (c : Set F) (ind : F → ℕ) (p q : F) : Prop where
  countable : c.Countable
  mem_iff : ∀ z, z ∈ fiberwiseCriticalSet f ↔ z.2 ∈ c
  left_mem : p ∈ c
  right_mem : q ∈ c
  ne : p ≠ q
  ind_le : ∀ σ : PathSegment (TotalSpace F (Trivial ℝ F)), σ.IsFlowLine ξ → σ.lo < σ.hi →
    (σ.toFun σ.lo).2 ∈ c → (σ.toFun σ.hi).2 ∈ c → ind (σ.toFun σ.hi).2 ≤ ind (σ.toFun σ.lo).2
  isLink : ∀ σ : PathSegment (TotalSpace F (Trivial ℝ F)), σ.IsFlowLine ξ → σ.lo < σ.hi →
    (σ.toFun σ.lo).2 ∈ c → (σ.toFun σ.hi).2 ∈ c → ind (σ.toFun σ.lo).2 = ind (σ.toFun σ.hi).2 →
    IsLink ξ p q σ
  reparam : ∀ σ τ, IsLink ξ p q σ → IsLink ξ p q τ → σ.Reparam τ
  exists_isLink : ∃ σ, IsLink ξ p q σ
  le : f ⟨0, q⟩ ≤ f ⟨0, p⟩

variable {ind : F → ℕ} {p q x y : F}

theorem IsSlide.horizontal (H : IsSlide f ξ c ind p q)
    {σ : PathSegment (TotalSpace F (Trivial ℝ F))} (hσ : σ.IsHorizontal f) :
    ∃ e ∈ c, ∀ T ∈ Icc σ.lo σ.hi, (σ.toFun T).2 = e := by
  obtain ⟨-, P, hP, hm⟩ := hσ
  obtain ⟨e, he, rfl⟩ := (isCriticalLocus_iff H.countable H.mem_iff).1 hP
  exact ⟨e, he, hm⟩

/-- The start of the `j`-th segment of a Z-path, for `j = n` the end of the path. -/
def node (γ : ZPath 𝓘(ℝ) f ξ h η ⟨-1, x⟩ ⟨1, y⟩) (j : ℕ) : TotalSpace F (Trivial ℝ F) :=
  if hj : j < γ.n then (γ.seg ⟨j, hj⟩).toFun (γ.seg ⟨j, hj⟩).lo else ⟨1, y⟩

variable (γ : ZPath 𝓘(ℝ) f ξ h η ⟨-1, x⟩ ⟨1, y⟩)

theorem node_zero : node γ 0 = ⟨-1, x⟩ := (dif_pos γ.pos).trans (γ.start _ rfl)

theorem node_n : node γ γ.n = ⟨1, y⟩ := dif_neg (lt_irrefl _)

theorem toFun_lo {j : ℕ} (hj : j < γ.n) :
    (γ.seg ⟨j, hj⟩).toFun (γ.seg ⟨j, hj⟩).lo = node γ j :=
  (dif_pos hj : node γ j = _).symm

theorem toFun_hi {j : ℕ} (hj : j < γ.n) :
    (γ.seg ⟨j, hj⟩).toFun (γ.seg ⟨j, hj⟩).hi = node γ (j + 1) := by
  by_cases hj' : j + 1 < γ.n
  · exact (γ.chain _ ⟨j + 1, hj'⟩ rfl).trans (toFun_lo γ hj')
  · obtain h : j + 1 = γ.n := by omega
    rw [h, node_n]
    exact γ.finish _ h

theorem lo_le {j : ℕ} (hj : j < γ.n) : (γ.seg ⟨j, hj⟩).lo ≤ (γ.seg ⟨j, hj⟩).hi := by
  cases hv : γ.vertical ⟨j, hj⟩
  · exact (γ.horizontal _ hv).2.1.le
  · exact (γ.flowLine _ hv).1.1.1.1

theorem vertical_eq (h0 : γ.vertical ⟨0, γ.pos⟩ = true) :
    ∀ {j} (hj : j < γ.n), γ.vertical ⟨j, hj⟩ = decide (j % 2 = 0)
  | 0, _ => h0
  | j + 1, hj => by
    rw [γ.alternate ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl, vertical_eq h0 (by omega)]
    by_cases h : j % 2 = 0 <;> simp [h] <;> omega

theorem IsSlide.node_snd (H : IsSlide f ξ c ind p q) {j : ℕ} (hj : j < γ.n)
    (hv : γ.vertical ⟨j, hj⟩ = false) : (node γ j).2 ∈ c ∧ (node γ (j + 1)).2 = (node γ j).2 := by
  obtain ⟨e, he, h⟩ := H.horizontal (γ.horizontal _ hv).1
  have h1 := h _ (left_mem_Icc.2 (lo_le γ hj))
  have h2 := h _ (right_mem_Icc.2 (lo_le γ hj))
  rw [toFun_lo] at h1
  rw [toFun_hi] at h2
  exact ⟨h1 ▸ he, h2.trans h1.symm⟩

theorem IsSlide.node_mem (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true) {j : ℕ} (hj : j ≤ γ.n) : (node γ j).2 ∈ c := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [node_n]
    exact hy
  rcases j with _ | j
  · rw [node_zero]
    exact hx
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · exact (H.node_snd γ hj (by rw [vertical_eq γ h0]; simp; omega)).1
  · obtain ⟨h1, h2⟩ := H.node_snd γ (Nat.lt_of_succ_lt hj) (by rw [vertical_eq γ h0]; simp [h])
    exact h2 ▸ h1

/-- Along a Z-path the index does not fall if it is the same at both ends. -/
theorem IsSlide.ind_node (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true) {j : ℕ} (hj : j < γ.n) :
    ind (node γ j).2 = ind (node γ (j + 1)).2 := by
  have hle {j : ℕ} (hj : j < γ.n) : ind (node γ (j + 1)).2 ≤ ind (node γ j).2 := by
    cases hv : γ.vertical ⟨j, hj⟩
    · rw [(H.node_snd γ hj hv).2]
    · rcases (lo_le γ hj).eq_or_lt with h | h
      · rw [← toFun_hi γ hj, ← h, toFun_lo]
      · have := H.ind_le _ (γ.flowLine _ hv).1 h
        rw [toFun_lo, toFun_hi] at this
        exact this (H.node_mem γ hx hy h0 hj.le) (H.node_mem γ hx hy h0 hj)
  have h1 : ∀ {j}, j ≤ γ.n → ind (node γ j).2 ≤ ind x := by
    intro j
    induction j with
    | zero => exact fun _ ↦ by rw [node_zero]
    | succ j ih => exact fun hj ↦ (hle hj).trans (ih (Nat.le_of_succ_le hj))
  have h2 : ∀ {i j}, i + j = γ.n → ind y ≤ ind (node γ i).2 := by
    intro i j
    induction j generalizing i with
    | zero => exact fun hj ↦ by rw [show i = γ.n from hj, node_n]
    | succ j ih => exact fun hj ↦ (ih (i := i + 1) (by omega)).trans (hle (by omega))
  refine le_antisymm ((h1 hj.le).trans (hxy.le.trans (h2 (j := γ.n - (j + 1)) ?_))) (hle hj)
  omega

/-- A vertical segment of a Z-path between points of one index is a point or runs over `0` from `p`
to `q`. -/
theorem IsSlide.vertical (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true) {j : ℕ} (hj : j < γ.n)
    (hv : γ.vertical ⟨j, hj⟩ = true) (h : (γ.seg ⟨j, hj⟩).lo < (γ.seg ⟨j, hj⟩).hi) :
    IsLink ξ p q (γ.seg ⟨j, hj⟩) := by
  have := H.isLink _ (γ.flowLine _ hv).1 h
  rw [toFun_lo, toFun_hi] at this
  exact this (H.node_mem γ hx hy h0 hj.le) (H.node_mem γ hx hy h0 hj)
    (H.ind_node γ hx hy hxy h0 hj)

/-- A Z-path from `(-1, x)` to `(1, y)` between points of one index has three segments, and then
`x = y`, or it has five segments, and then `x = p` and `y = q`. -/
theorem IsSlide.shape (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true) :
    (γ.n = 3 ∧ x = y ∧ node γ 1 = ⟨-1, x⟩ ∧ node γ 2 = ⟨1, y⟩) ∨
      (γ.n = 5 ∧ x = p ∧ y = q ∧ node γ 1 = ⟨-1, x⟩ ∧ node γ 2 = ⟨0, p⟩ ∧ node γ 3 = ⟨0, q⟩ ∧
        node γ 4 = ⟨1, y⟩) := by
  have hpar : (γ.n - 1) % 2 = 0 := by
    rw [vertical_eq γ h0] at h1
    exact of_decide_eq_true h1
  have hpos := γ.pos
  have hh {j : ℕ} (hj : j < γ.n) (h : j % 2 = 1) : (node γ (j + 1)).2 = (node γ j).2 :=
    (H.node_snd γ hj (by rw [vertical_eq γ h0]; simp [h])).2
  have hv {j : ℕ} (hj : j < γ.n) (h : j % 2 = 0) : node γ (j + 1) = node γ j ∨
      node γ j = ⟨0, p⟩ ∧ node γ (j + 1) = ⟨0, q⟩ := by
    rcases (lo_le γ hj).eq_or_lt with he | hlt
    · left
      rw [← toFun_hi γ hj, ← he, toFun_lo]
    · have := (H.vertical γ hx hy hxy h0 hj (by rw [vertical_eq γ h0]; simp [h]) hlt).2.2
      rw [toFun_lo, toFun_hi] at this
      exact .inr this
  have hi {j : ℕ} (hj : j + 1 < γ.n) (h : j % 2 = 0) (h2 : j ≠ 0) :
      node γ j = ⟨0, p⟩ ∧ node γ (j + 1) = ⟨0, q⟩ := by
    have hj' : j < γ.n := by omega
    have hv : γ.vertical ⟨j, hj'⟩ = true := by rw [vertical_eq γ h0]; simp [h]
    have := (H.vertical γ hx hy hxy h0 hj' hv ((γ.flowLine _ hv).2 h2 hj.ne)).2.2
    rwa [toFun_lo, toFun_hi] at this
  have hfst : node γ 1 = ⟨-1, x⟩ := by
    rcases hv hpos rfl with h | ⟨h, -⟩
    · rw [h, node_zero]
    · rw [node_zero] at h
      exact absurd (congrArg TotalSpace.proj h) (by norm_num)
  have hlst : node γ (γ.n - 1) = ⟨1, y⟩ := by
    have e : γ.n - 1 + 1 = γ.n := Nat.sub_add_cancel hpos
    rcases hv (Nat.sub_lt hpos one_pos) hpar with h | ⟨-, h⟩
    · rw [← h, e, node_n]
    · rw [e, node_n] at h
      exact absurd (congrArg TotalSpace.proj h) (by norm_num)
  rcases (by omega : γ.n = 1 ∨ γ.n = 3 ∨ γ.n = 5 ∨ 7 ≤ γ.n) with hn | hn | hn | hn
  · have := node_n γ
    rw [hn, hfst] at this
    exact absurd (congrArg TotalSpace.proj this) (by norm_num)
  · rw [hn] at hlst
    have := hh (j := 1) (by omega) rfl
    rw [hfst, hlst] at this
    exact .inl ⟨hn, this.symm, hfst, hlst⟩
  · rw [hn] at hlst
    obtain ⟨h2, h3⟩ := hi (j := 2) (by omega) rfl two_ne_zero
    have e1 := hh (j := 1) (by omega) rfl
    have e3 := hh (j := 3) (by omega) rfl
    rw [hfst, h2] at e1
    rw [h3, hlst] at e3
    exact .inr ⟨hn, e1.symm, e3, hfst, h2, h3, hlst⟩
  · have e3 := hh (j := 3) (by omega) rfl
    rw [(hi (j := 2) (by omega) rfl two_ne_zero).2,
      (hi (j := 4) (by omega) rfl four_ne_zero).1] at e3
    exact absurd e3 H.ne

theorem isEmbedding {j : ℕ} (hj : j < γ.n) : (γ.seg ⟨j, hj⟩).IsEmbedding := by
  cases hv : γ.vertical ⟨j, hj⟩
  · exact (γ.horizontal _ hv).1.1
  · exact (γ.flowLine _ hv).1.1.1

/-- Two Z-paths between points of one index are equal up to a change of the parameters. -/
theorem IsSlide.equivalent (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) {γ γ' : ZPath 𝓘(ℝ) f ξ h η ⟨-1, x⟩ ⟨1, y⟩}
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true)
    (h0' : γ'.vertical ⟨0, γ'.pos⟩ = true)
    (h1' : γ'.vertical ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩ = true) : γ.Equivalent γ' := by
  have hn : γ.n = γ'.n ∧ ∀ j ≤ γ.n, node γ j = node γ' j := by
    have h00 := (node_zero γ).trans (node_zero γ').symm
    have hnn := (node_n γ).trans (node_n γ').symm
    rcases H.shape γ hx hy hxy h0 h1 with ⟨hn, e, a⟩ | ⟨hn, e, e', a⟩ <;>
      rcases H.shape γ' hx hy hxy h0' h1' with ⟨hn', u, a'⟩ | ⟨hn', u, u', a'⟩
    · refine ⟨hn.trans hn'.symm, fun j hj ↦ ?_⟩
      rw [hn, hn'] at hnn
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      exacts [h00, a.1.trans a'.1.symm, a.2.trans a'.2.symm, hnn]
    · exact absurd (u.symm.trans (e.trans u')) H.ne
    · exact absurd (e.symm.trans (u.trans e')) H.ne
    · refine ⟨hn.trans hn'.symm, fun j hj ↦ ?_⟩
      rw [hn, hn'] at hnn
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h00, a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, a.2.2.1.trans a'.2.2.1.symm,
        a.2.2.2.trans a'.2.2.2.symm, hnn]
  obtain ⟨hn, hnode⟩ := hn
  refine ⟨hn, fun ⟨j, hj⟩ ↦ ?_⟩
  have hj' : j < γ'.n := hn ▸ hj
  change (γ.seg ⟨j, hj⟩).Reparam (γ'.seg ⟨j, hj'⟩)
  have hlo : (γ'.seg ⟨j, hj'⟩).toFun (γ'.seg ⟨j, hj'⟩).lo =
      (γ.seg ⟨j, hj⟩).toFun (γ.seg ⟨j, hj⟩).lo := by
    rw [toFun_lo, toFun_lo, hnode j hj.le]
  have hhi : (γ'.seg ⟨j, hj'⟩).toFun (γ'.seg ⟨j, hj'⟩).hi =
      (γ.seg ⟨j, hj⟩).toFun (γ.seg ⟨j, hj⟩).hi := by
    rw [toFun_hi, toFun_hi, hnode (j + 1) hj]
  have hm := lo_le γ hj
  have hm' := lo_le γ' hj'
  have hi := (isEmbedding γ hj).2.2
  have hi' := (isEmbedding γ' hj').2.2
  rcases hm.eq_or_lt with he | hlt
  · refine reparam_const he (hi' (left_mem_Icc.2 hm') (right_mem_Icc.2 hm') ?_) hlo
    rw [hlo, hhi, ← he]
  have hlt' : (γ'.seg ⟨j, hj'⟩).lo < (γ'.seg ⟨j, hj'⟩).hi := hm'.lt_of_ne fun he ↦
    hlt.ne (hi (left_mem_Icc.2 hm) (right_mem_Icc.2 hm) (by rw [← hlo, ← hhi, he]))
  cases hv : γ.vertical ⟨j, hj⟩
  · have hv' : γ'.vertical ⟨j, hj'⟩ = false := by
      rw [vertical_eq γ' h0', ← vertical_eq γ h0 hj, hv]
    obtain ⟨e, he, hS⟩ := H.horizontal (γ.horizontal _ hv).1
    obtain ⟨e', he', hS'⟩ := H.horizontal (γ'.horizontal _ hv').1
    obtain rfl : e = e' := by
      rw [← hS _ (left_mem_Icc.2 hm), ← hS' _ (left_mem_Icc.2 hm'), hlo]
    exact reparam_of_injOn (S := {z : TotalSpace F (Trivial ℝ F) | z.2 = e})
      (x := TotalSpace.proj) (fun z hz w hw hzw ↦ ext hzw (hz.trans hw.symm)) hlt hlt' hS hS' hi hi'
      (continuous_proj.comp_continuousOn (isEmbedding γ hj).2.1)
      (continuous_proj.comp_continuousOn (isEmbedding γ' hj').2.1) hlo hhi
  · have hv' : γ'.vertical ⟨j, hj'⟩ = true := by
      rw [vertical_eq γ' h0', ← vertical_eq γ h0 hj, hv]
    exact H.reparam _ _ (H.vertical γ hx hy hxy h0 hj hv hlt)
      (H.vertical γ' hx hy hxy h0' hj' hv' hlt')

/-- A vertical segment that is a point has the sign `1`. -/
theorem IsSlide.sign_point (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (h0 : γ.vertical ⟨0, γ.pos⟩ = true) (d : IISignData f ξ α) {j : ℕ} (hj : j < γ.n)
    (hv : γ.vertical ⟨j, hj⟩ = true) (h : (γ.seg ⟨j, hj⟩).lo = (γ.seg ⟨j, hj⟩).hi) :
    d.sign (γ.seg ⟨j, hj⟩) = 1 := by
  refine d.sign_eq_one _ (γ.flowLine _ hv).1 fun T hT _ _ _ _ _ hz e ↦
    hz.2.2.2.2.2.2 (e ▸ (H.mem_iff _).2 ?_)
  rw [← h, Icc_self, mem_singleton_iff] at hT
  rw [hT, toFun_lo]
  exact H.node_mem γ hx hy h0 hj.le

/-- The sign of a Z-path between points of one index is that of the flow line from `p` to `q` on
it. -/
theorem IsSlide.sign_eq (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) (h0 : γ.vertical ⟨0, γ.pos⟩ = true)
    (h1 : γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true) (d : IISignData f ξ α) {e : ℤ}
    (hd : ∀ σ, IsLink ξ p q σ → d.sign σ = e) :
    (x = y → γ.sign 𝓘(ℝ) d = 1) ∧ (x ≠ y → γ.sign 𝓘(ℝ) d = e) := by
  have hone {j : ℕ} (hj : j < γ.n) (h : γ.vertical ⟨j, hj⟩ = true →
      ¬ (γ.seg ⟨j, hj⟩).lo < (γ.seg ⟨j, hj⟩).hi) :
      (if γ.vertical ⟨j, hj⟩ = true then d.sign (γ.seg ⟨j, hj⟩) else 1) = 1 :=
    ite_eq_right_iff.2 fun hv ↦
      H.sign_point γ hx hy h0 d hj hv ((lo_le γ hj).eq_of_not_lt (h hv))
  have hv {j : ℕ} (hj : j < γ.n) (h : γ.vertical ⟨j, hj⟩ = true)
      (hlt : (γ.seg ⟨j, hj⟩).lo < (γ.seg ⟨j, hj⟩).hi) : IsLink ξ p q (γ.seg ⟨j, hj⟩) :=
    H.vertical γ hx hy hxy h0 hj h hlt
  have hnode {j : ℕ} (hj : j < γ.n) (h : γ.vertical ⟨j, hj⟩ = true)
      (hlt : (γ.seg ⟨j, hj⟩).lo < (γ.seg ⟨j, hj⟩).hi) : node γ j = ⟨0, p⟩ := by
    have := (hv hj h hlt).2.2.1
    rwa [toFun_lo] at this
  have hz {b b' : ℝ} {u v : F} (h : (⟨b, u⟩ : TotalSpace F (Trivial ℝ F)) = ⟨b', v⟩) : b = b' :=
    congrArg TotalSpace.proj h
  have hodd {j : ℕ} (hj : j < γ.n) (h : γ.vertical ⟨j, hj⟩ = true) : j % 2 = 0 :=
    of_decide_eq_true ((vertical_eq γ h0 hj).symm.trans h)
  have h00 := node_zero γ
  rcases H.shape γ hx hy hxy h0 h1 with ⟨hn, he, a1, a2⟩ | ⟨hn, he, he', a1, a2, a3, a4⟩
  · refine ⟨fun _ ↦ Finset.prod_eq_one fun ⟨j, hj⟩ _ ↦ hone hj fun h hlt ↦ ?_, fun h ↦ absurd he h⟩
    have h2 := hnode hj h hlt
    have := hodd hj h
    rcases (by omega : j = 0 ∨ j = 2) with rfl | rfl
    · exact absurd (hz (h00.symm.trans h2)) (by norm_num)
    · exact absurd (hz (a2.symm.trans h2)) (by norm_num)
  · refine ⟨fun h ↦ absurd (he.symm.trans (h.trans he')) H.ne, fun _ ↦ ?_⟩
    have hj2 : 2 < γ.n := by omega
    have hv2 : γ.vertical ⟨2, hj2⟩ = true := by rw [vertical_eq γ h0]; rfl
    refine (Finset.prod_eq_single ⟨2, hj2⟩ (fun ⟨j, hj⟩ _ h2 ↦ hone hj fun h hlt ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ _) h).trans ?_
    · rw [if_pos hv2]
      exact hd _ (hv hj2 hv2 ((γ.flowLine _ hv2).2 two_ne_zero (show 2 + 1 ≠ γ.n by omega)))
    · have h3 := hnode hj h hlt
      have := hodd hj h
      rcases (by omega : j = 0 ∨ j = 2 ∨ j = 4) with rfl | rfl | rfl
      · exact absurd (hz (h00.symm.trans h3)) (by norm_num)
      · exact h2 rfl
      · exact absurd (hz (a4.symm.trans h3)) (by norm_num)

/-- A path that is a point. -/
def point (z : TotalSpace F (Trivial ℝ F)) : PathSegment (TotalSpace F (Trivial ℝ F)) :=
  ⟨0, 0, fun _ ↦ z⟩

theorem isFlowLine_point (z : TotalSpace F (Trivial ℝ F)) : (point z).IsFlowLine ξ :=
  ⟨⟨⟨le_rfl, continuousOn_const, by simp [point]⟩, z.proj, fun _ _ ↦ rfl⟩,
    PathSegment.isRegular_point 0 _, fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _)⟩

/-- The part over `[a, b]` of the critical locus of `e`. -/
def lift (a b : ℝ) (e : F) : PathSegment (TotalSpace F (Trivial ℝ F)) := ⟨a, b, fun t ↦ ⟨t, e⟩⟩

theorem IsSlide.isHorizontal_lift (H : IsSlide f ξ c ind p q) {a b : ℝ} (hab : a ≤ b) {e : F}
    (he : e ∈ c) : (lift a b e).IsHorizontal f :=
  ⟨⟨hab, (continuous_mk.comp (continuous_id.prodMk continuous_const)).continuousOn,
    fun _ _ _ _ h ↦ congrArg TotalSpace.proj h⟩, _,
    (isCriticalLocus_iff H.countable H.mem_iff).2 ⟨e, he, rfl⟩, fun _ _ ↦ rfl⟩

theorem h_le {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : h b ≤ h a := by
  have h1 : h a - h b = (b - a) * (3 - (a ^ 2 + a * b + b ^ 2)) / 3 := by rw [h, h]; ring
  have h2 : 0 ≤ 3 - (a ^ 2 + a * b + b ^ 2) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) h2]

/-- The Z-path along the critical locus of `x`. -/
def IsSlide.lift (H : IsSlide f ξ c ind p q) (hx : x ∈ c) :
    ZPath 𝓘(ℝ) f ξ h η ⟨-1, x⟩ ⟨1, x⟩ where
  n := 3
  seg := ![point ⟨-1, x⟩, HandleSlide.lift (-1) 1 x, point ⟨1, x⟩]
  vertical := ![true, false, true]
  pos := three_pos
  descending := Fin.forall_fin_succ.2 ⟨le_refl (f _), Fin.forall_fin_two.2
    ⟨h_le le_rfl (show (-1 : ℝ) ≤ 1 by norm_num) le_rfl, le_refl (f _)⟩⟩
  start := by
    rintro ⟨i, _⟩ (rfl : i = 0)
    rfl
  finish := by
    rintro ⟨i, _⟩ (hi : i + 1 = 3)
    obtain rfl : i = 2 := by omega
    rfl
  chain := by
    rintro ⟨i, _⟩ ⟨j, hj⟩ (rfl : j = i + 1)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  alternate := by
    rintro ⟨i, _⟩ ⟨j, hj⟩ (rfl : j = i + 1)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  flowLine := Fin.forall_fin_succ.2 ⟨fun _ ↦ ⟨isFlowLine_point _, fun h ↦ absurd rfl h⟩,
    Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨isFlowLine_point _, fun _ h ↦ absurd rfl h⟩⟩⟩
  horizontal := Fin.forall_fin_succ.2 ⟨fun h ↦ absurd h (by decide), Fin.forall_fin_two.2
    ⟨fun _ ↦ ⟨H.isHorizontal_lift (by norm_num) hx, show (-1 : ℝ) < 1 by norm_num,
      isBaseFlowLine le_rfl (show (-1 : ℝ) < 1 by norm_num) le_rfl⟩,
      fun h ↦ absurd h (by decide)⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

/-- The Z-path that follows the critical locus of `p` from `-1` to `0`, the flow line `σ` over `0`,
and the critical locus of `q` from `0` to `1`. -/
def IsSlide.slide (H : IsSlide f ξ c ind p q) {σ : PathSegment (TotalSpace F (Trivial ℝ F))}
    (hσ : IsLink ξ p q σ) : ZPath 𝓘(ℝ) f ξ h η ⟨-1, p⟩ ⟨1, q⟩ where
  n := 5
  seg := ![point ⟨-1, p⟩, HandleSlide.lift (-1) 0 p, σ, HandleSlide.lift 0 1 q, point ⟨1, q⟩]
  vertical := ![true, false, true, false, true]
  pos := Nat.succ_pos 4
  descending := by
    refine Fin.forall_fin_succ.2 ⟨le_refl (f _), Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2
      ⟨?_, Fin.forall_fin_two.2 ⟨?_, le_refl (f _)⟩⟩⟩⟩
    · exact h_le le_rfl (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one
    · change f (σ.toFun σ.hi) ≤ f (σ.toFun σ.lo)
      rw [hσ.2.2.1, hσ.2.2.2]
      exact H.le
    · exact h_le (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one le_rfl
  start := by
    rintro ⟨i, _⟩ (rfl : i = 0)
    rfl
  finish := by
    rintro ⟨i, _⟩ (hi : i + 1 = 5)
    obtain rfl : i = 4 := by omega
    rfl
  chain := by
    rintro ⟨i, _⟩ ⟨j, hj⟩ (rfl : j = i + 1)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    exacts [rfl, hσ.2.2.1.symm, hσ.2.2.2, rfl]
  alternate := by
    rintro ⟨i, _⟩ ⟨j, hj⟩ (rfl : j = i + 1)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  flowLine := Fin.forall_fin_succ.2 ⟨fun _ ↦ ⟨isFlowLine_point _, fun h ↦ absurd rfl h⟩,
    Fin.forall_fin_succ.2 ⟨fun h ↦ absurd h (by decide), Fin.forall_fin_succ.2
      ⟨fun _ ↦ ⟨hσ.1, fun _ _ ↦ hσ.2.1⟩, Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ ⟨isFlowLine_point _, fun _ h ↦ absurd rfl h⟩⟩⟩⟩⟩
  horizontal := Fin.forall_fin_succ.2 ⟨fun h ↦ absurd h (by decide), Fin.forall_fin_succ.2
    ⟨fun _ ↦ ⟨H.isHorizontal_lift (by norm_num) H.left_mem, show (-1 : ℝ) < 0 by norm_num,
      isBaseFlowLine le_rfl (show (-1 : ℝ) < 0 by norm_num) zero_le_one⟩, Fin.forall_fin_succ.2
      ⟨fun h ↦ absurd h (by decide), Fin.forall_fin_two.2 ⟨fun _ ↦
        ⟨H.isHorizontal_lift zero_le_one H.right_mem, show (0 : ℝ) < 1 from one_pos,
          isBaseFlowLine (show (-1 : ℝ) ≤ 0 by norm_num) one_pos le_rfl⟩,
        fun h ↦ absurd h (by decide)⟩⟩⟩⟩
  single := fun _ h ↦ absurd h (by norm_num)

theorem natCard_sub {Z : Type*} (r : Z → Z → Prop) (hr : ∀ z z', r z z') (s : Z → ℤ) (z₀ : Z)
    {e : ℤ} (he : e = 1 ∨ e = -1) (hs : ∀ z, s z = e) :
    (Nat.card (Quot.mk r '' {z | s z = 1}) : ℤ) - Nat.card (Quot.mk r '' {z | s z = -1}) = e := by
  have h1 : Quot.mk r '' univ = {Quot.mk r z₀} :=
    Subset.antisymm (image_subset_iff.2 fun z _ ↦ Quot.sound (hr z z₀))
      (singleton_subset_iff.2 ⟨z₀, trivial, rfl⟩)
  rcases he with rfl | rfl <;> simp [hs, h1]

open scoped Classical in
/-- The number of Z-paths between two critical points of one index. -/
theorem IsSlide.count_eq (H : IsSlide f ξ c ind p q) (hx : x ∈ c) (hy : y ∈ c)
    (hxy : ind x = ind y) (d : IISignData f ξ α) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hd : ∀ σ, IsLink ξ p q σ → d.sign σ = e) :
    Bundle.ZPath.count 𝓘(ℝ) f ξ h η α d ⟨-1, x⟩ ⟨1, y⟩ =
      if x = y then 1 else if x = p ∧ y = q then e else 0 := by
  dsimp only [Bundle.ZPath.count]
  split_ifs with h1 h2
  · subst h1
    exact natCard_sub _ (fun z z' ↦ H.equivalent hx hy hxy z.2.1 z.2.2.1 z'.2.1 z'.2.2.1) _
      ⟨H.lift hx, rfl, rfl, Fin.forall_fin_succ.2 ⟨fun _ _ ↦ ⟨-1, by norm_num [α], rfl⟩,
        Fin.forall_fin_two.2 ⟨fun t ht ↦ ⟨t, ht, rfl⟩, fun _ _ ↦ ⟨1, by norm_num [α], rfl⟩⟩⟩⟩
      (.inl rfl) fun z ↦ (H.sign_eq z.1 hx hy hxy z.2.1 z.2.2.1 d hd).1 rfl
  · obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨σ, hσ⟩ := H.exists_isLink
    refine natCard_sub _ (fun z z' ↦ H.equivalent hx hy hxy z.2.1 z.2.2.1 z'.2.1 z'.2.2.1) _
      ⟨H.slide hσ, rfl, rfl, Fin.forall_fin_succ.2 ⟨fun _ _ ↦ ⟨-1, by norm_num [α], rfl⟩,
        Fin.forall_fin_succ.2 ⟨fun t ht ↦ ⟨t, ⟨ht.1, ht.2.trans zero_le_one⟩, rfl⟩,
          Fin.forall_fin_succ.2 ⟨fun t ht ↦ ⟨0, by norm_num [α], ?_⟩, Fin.forall_fin_two.2
            ⟨fun t ht ↦ ⟨t, ⟨(show (-1 : ℝ) ≤ 0 by norm_num).trans ht.1, ht.2⟩, rfl⟩,
              fun _ _ ↦ ⟨1, by norm_num [α], rfl⟩⟩⟩⟩⟩⟩ he
      fun z ↦ (H.sign_eq z.1 hx hy hxy z.2.1 z.2.2.1 d hd).2 h1
    obtain ⟨b, hb⟩ := hσ.1.1.2
    have h0 := hb _ (left_mem_Icc.2 hσ.2.1.le)
    rw [hσ.2.2.1] at h0
    exact h0.trans (hb t ht).symm
  · have : IsEmpty {γ : ZPath 𝓘(ℝ) f ξ h η ⟨-1, x⟩ ⟨1, y⟩ // γ.vertical ⟨0, γ.pos⟩ = true ∧
        γ.vertical ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ = true ∧
        ∀ i, ∀ T ∈ Icc (γ.seg i).lo (γ.seg i).hi,
          ((γ.seg i).toFun T).proj ∈ α.toFun '' Icc α.lo α.hi} := ⟨fun z ↦ by
      rcases H.shape z.1 hx hy hxy z.2.1 z.2.2.1 with h | h
      exacts [h1 h.2.1, h2 ⟨h.2.1, h.2.2.1⟩]⟩
    simp [Set.eq_empty_of_isEmpty]

end ComplementaryLemmas.ZPath.HandleSlide
