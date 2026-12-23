import Canon.Lemmas.DecompositionSpace.BallToBall.Step
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The limit of admissible relations

An admissible relation is improved until all its fibres of both kinds are smaller than a given
number. A nested sequence of compact neighbourhoods of such relations meets in the graph of a
homeomorphism, and this approximates the map.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → X} {rim C₁ C₂ : Set X}

section Improve

variable (hS : Setting f rim)
  (hnull : ∀ ε > (0 : ℝ), (bigValues {p : X × X | f p.1 = p.2} ε).Finite)
  (hI : HasInsertions f rim)
include hS hnull hI

/-- All large fibres of one kind can be removed, gaining no large fibre of the other kind. -/
theorem exists_clear (hC₂ : IsClosed C₂) {A : Set (X × X)} (hA : Admissible f C₁ C₂ A)
    {N : Set (X × X)} (hN : IsOpen N) (hAN : A ⊆ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ A', Admissible f C₁ C₂ A' ∧ A' ⊆ N ∧
      (∀ x ∈ C₁, ∀ y, (x, y) ∈ A' ↔ (x, y) ∈ A) ∧ bigValues A' ε = ∅ ∧
      bigValues (transpose A') ε ⊆ bigValues (transpose A) ε := by
  induction hn : (bigValues A ε).ncard using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases (bigValues A ε).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact ⟨A, hA, hAN, fun _ _ _ => Iff.rfl, h, subset_rfl⟩
    obtain ⟨A₁, h₁, h₁N, h₁C, hbig, hbig'⟩ := exists_step hS hnull hI hC₂ hA hN hAN hε hv
    have hlt : (bigValues A₁ ε).ncard < n := hn ▸ (ncard_le_ncard hbig
      ((hA.null ε hε).subset sdiff_subset)).trans_lt
      (ncard_sdiff_singleton_lt_of_mem hv (hA.null ε hε))
    obtain ⟨A₂, h₂, h₂N, h₂C, he, he'⟩ := ih _ hlt h₁ h₁N rfl
    exact ⟨A₂, h₂, h₂N, fun x hx y => (h₂C x hx y).trans (h₁C x hx y), he, he'.trans hbig'⟩

/-- An admissible relation has, in each neighbourhood, one with all fibres of both kinds
small, and agreeing with it on the fixed set. -/
theorem exists_small (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {A : Set (X × X)}
    (hA : Admissible f C₁ C₂ A) {N : Set (X × X)} (hN : IsOpen N) (hAN : A ⊆ N) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ A', Admissible f C₁ C₂ A' ∧ A' ⊆ N ∧
      (∀ x ∈ C₁, ∀ y, (x, y) ∈ A' ↔ (x, y) ∈ A) ∧
      (∀ x x' y, (x, y) ∈ A' → (x', y) ∈ A' → dist x x' < ε) ∧
      ∀ x y y', (x, y) ∈ A' → (x, y') ∈ A' → dist y y' < ε := by
  obtain ⟨A₁, h₁, h₁N, h₁C, he₁, -⟩ := exists_clear hS hnull hI hC₂ hA hN hAN hε
  obtain ⟨B, hB, hBN, hBC, heB, heB'⟩ := exists_clear hS hnull hI hC₁ h₁.transpose
    (hN.preimage continuous_swap) (fun p hp => h₁N hp) hε
  have key : ∀ (T : Set (X × X)), bigValues T ε = ∅ →
      ∀ x x' y, (x, y) ∈ T → (x', y) ∈ T → dist x x' < ε := by
    intro T hT x x' y hx hx'
    by_contra h
    have hne : x ≠ x' := fun he => h (by rw [he, dist_self]; exact hε)
    exact eq_empty_iff_forall_notMem.1 hT y ⟨⟨x, x', hx, hx', hne⟩,
      (not_lt.1 h).trans (dist_le_diam_of_mem isBounded_of_compactSpace hx hx')⟩
  refine ⟨transpose B, hB.transpose, fun p hp => hBN hp, fun x hx y => ?_,
    key _ (subset_empty_iff.1 (heB'.trans he₁.subset)), fun x y y' hy hy' =>
      key _ heB y y' x hy hy'⟩
  rw [← h₁C x hx y]
  exact ⟨fun h => (hBC y ((hB.mem_iff (y, x) h).2 hx) x).1 h,
    fun h => (hBC y ((h₁.mem_iff (x, y) h).1 hx) x).2 h⟩

end Improve

/-- A compact relation with small fibres in both directions has arbitrarily small closed
neighbourhoods with small fibres. -/
theorem exists_closed_nhd {A : Set (X × X)} (hA : IsClosed A) {N : Set (X × X)} (hN : IsOpen N)
    (hAN : A ⊆ N) {ε : ℝ} (hε : 0 < ε)
    (h₁ : ∀ x x' y, (x, y) ∈ A → (x', y) ∈ A → dist x x' < ε)
    (h₂ : ∀ x y y', (x, y) ∈ A → (x, y') ∈ A → dist y y' < ε) :
    ∃ M, IsClosed M ∧ A ⊆ interior M ∧ M ⊆ N ∧
      (∀ x x' y, (x, y) ∈ M → (x', y) ∈ M → dist x x' ≤ 3 * ε) ∧
      ∀ x y y', (x, y) ∈ M → (x, y') ∈ M → dist y y' ≤ 3 * ε := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isClosed_empty, empty_subset _, empty_subset _, by simp, by simp⟩
  obtain ⟨r, hr, hrN⟩ := hA.isCompact.exists_cthickening_subset_open hN hAN
  have hcomp : IsCompact (A ×ˢ A) := hA.isCompact.prod hA.isCompact
  obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn (hne.prod hne)
    (f := fun q : (X × X) × (X × X) =>
      max (ε - dist q.1.1 q.2.1) (dist q.1.2 q.2.2) ⊓
        max (ε - dist q.1.2 q.2.2) (dist q.1.1 q.2.1)) (by fun_prop)
  set m := max (ε - dist q.1.1 q.2.1) (dist q.1.2 q.2.2) ⊓
    max (ε - dist q.1.2 q.2.2) (dist q.1.1 q.2.1)
  have hpos : 0 < m := by
    refine lt_min ?_ ?_
    · by_cases h : q.1.2 = q.2.2
      · exact lt_max_of_lt_left (sub_pos.2 (h₁ _ _ q.2.2 (h ▸ hq.1) hq.2))
      · exact lt_max_of_lt_right (dist_pos.2 h)
    · by_cases h : q.1.1 = q.2.1
      · exact lt_max_of_lt_left (sub_pos.2 (h₂ q.2.1 _ _ (h ▸ hq.1) hq.2))
      · exact lt_max_of_lt_right (dist_pos.2 h)
  set η := min r (min (ε / 2) (m / 8))
  have hη : 0 < η := lt_min hr (lt_min (half_pos hε) (by linarith))
  have hnear : ∀ p ∈ cthickening η A, ∃ a ∈ A, dist p.1 a.1 ≤ η ∧ dist p.2 a.2 ≤ η := by
    intro p hp
    rw [hA.isCompact.cthickening_eq_biUnion_closedBall hη.le, mem_iUnion₂] at hp
    obtain ⟨a, ha, hpa⟩ := hp
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hpa
    exact ⟨a, ha, hpa.1, hpa.2⟩
  refine ⟨cthickening η A, isClosed_cthickening, ?_,
    (cthickening_mono (min_le_left _ _) A).trans hrN, ?_, ?_⟩
  · exact (self_subset_thickening hη A).trans
      (isOpen_thickening.subset_interior_iff.2 (thickening_subset_cthickening η A))
  all_goals
    have hη₁ : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη₂ : η ≤ m / 8 := (min_le_right _ _).trans (min_le_right _ _)
    intro a b c hb hc
    obtain ⟨p, hp, hp1, hp2⟩ := hnear _ hb
    obtain ⟨p', hp', hp1', hp2'⟩ := hnear _ hc
    have hm' : m ≤ max (ε - dist p.1 p'.1) (dist p.2 p'.2) ⊓
        max (ε - dist p.2 p'.2) (dist p.1 p'.1) := hmin (show (p, p') ∈ A ×ˢ A from ⟨hp, hp'⟩)
    dsimp only at hp1 hp2 hp1' hp2'
  · have h := le_max_iff.1 (hm'.trans (min_le_left _ _))
    have t1 := dist_triangle4 a p.1 p'.1 b
    have t2 := dist_triangle4 p.2 c c p'.2
    rw [dist_comm] at hp2 hp1'
    simp only [dist_self, add_zero] at t2
    rcases h with h | h <;> nlinarith [dist_comm c p.2, dist_comm p'.2 c]
  · have h := le_max_iff.1 (hm'.trans (min_le_right _ _))
    have t1 := dist_triangle4 b p.2 p'.2 c
    have t2 := dist_triangle4 p.1 a a p'.1
    rw [dist_comm] at hp1 hp2'
    simp only [dist_self, add_zero] at t2
    rcases h with h | h <;> nlinarith [dist_comm a p.1, dist_comm p'.1 a]

/-- In a decreasing sequence of closed relations surjective to the right, some point is related
to a given one in all of them. -/
theorem exists_mem_iInter {M : ℕ → Set (X × X)} (hM : ∀ n, IsClosed (M n))
    (hanti : ∀ n, M (n + 1) ⊆ M n) (hs : ∀ n x, ∃ y, (x, y) ∈ M n) (x : X) :
    ∃ y, ∀ n, (x, y) ∈ M n := by
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {y | (x, y) ∈ M n}) (fun n y hy => hanti n hy) (fun n => hs n x)
    ((hM 0).preimage (continuous_const.prodMk continuous_id)).isCompact
    fun n => (hM n).preimage (continuous_const.prodMk continuous_id)
  exact ⟨y, fun n => mem_iInter.1 hy n⟩

/-- The abstract ball to ball theorem: a surjection with a null family of nondegenerate point
inverses and enough insertions is approximated by homeomorphisms that agree with it over a
closed set containing no singular value. -/
theorem exists_homeomorph_of_insertions (hS : Setting f rim) (hI : HasInsertions f rim)
    (hnull : ∀ ε > (0 : ℝ), {y | y ∈ singularValues f ∧ ε ≤ diam (f ⁻¹' {y})}.Finite)
    {C : Set X} (hC : IsClosed C) (hinj : InjOn f (f ⁻¹' C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, dist (h x) (f x) ≤ ε) ∧ ∀ x ∈ f ⁻¹' C, h x = f x := by
  have hf : Continuous f := hS.continuous
  set G₀ : Set (X × X) := {p | f p.1 = p.2} with hG₀
  have hT : singular (transpose G₀) = ∅ := eq_empty_iff_forall_notMem.2
    fun _ ⟨y, y', hy, hy', hne⟩ => hne (hy.symm.trans hy')
  have hA₀ : Admissible f (f ⁻¹' C) C G₀ :=
    { isClosed := isClosed_eq (hf.comp continuous_fst) continuous_snd
      exists_right := fun x => ⟨f x, rfl⟩
      exists_left := fun y => hS.surjective y
      model := fun y hy => ⟨OpenPartialHomeomorph.refl X, OpenPartialHomeomorph.refl X, y,
        ⟨rfl, fun u _ => rfl, fun p hp _ => ⟨p.1, trivial, Prod.ext rfl (Eq.symm hp)⟩⟩,
        hy, trivial, rfl⟩
      modelTranspose := fun x hx => by rw [hT] at hx; exact hx.elim
      null := hnull
      nullTranspose := fun δ _ => finite_empty.subset fun x hx => hT.subset hx.1
      mem_iff := fun p hp => by rw [mem_preimage, show f p.1 = p.2 from hp]
      not_singular := fun y hy ⟨x, x', hx, hx', hne⟩ => hne (hinj
        (show f x ∈ C from (show f x = y from hx) ▸ hy)
        (show f x' ∈ C from (show f x' = y from hx') ▸ hy)
        ((show f x = y from hx).trans (show f x' = y from hx').symm))
      not_singularTranspose := fun x _ => by rw [hT]; exact notMem_empty x }
  let Good : Set (X × X) × Set (X × X) → Prop := fun st =>
    Admissible f (f ⁻¹' C) C st.1 ∧ IsClosed st.2 ∧ st.1 ⊆ interior st.2 ∧
      ∀ x ∈ f ⁻¹' C, (x, f x) ∈ st.1
  have hstep : ∀ (n : ℕ) (st : {st // Good st}), ∃ st' : {st' // Good st'},
      st'.1.2 ⊆ st.1.2 ∧
      (∀ x x' y, (x, y) ∈ st'.1.2 → (x', y) ∈ st'.1.2 → dist x x' ≤ 3 / (n + 1)) ∧
      ∀ x y y', (x, y) ∈ st'.1.2 → (x, y') ∈ st'.1.2 → dist y y' ≤ 3 / (n + 1) := by
    rintro n ⟨⟨A, M⟩, hA, -, hAM, hAC⟩
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨A', hA', hA'M, hA'C, h₁, h₂⟩ := exists_small hS hnull hI (hC.preimage hf) hC hA
      isOpen_interior hAM hn
    obtain ⟨M', hM', hA'M', hM'M, h₁', h₂'⟩ :=
      exists_closed_nhd hA'.isClosed isOpen_interior hA'M hn h₁ h₂
    have h3 : (3 : ℝ) * (1 / (n + 1)) = 3 / (n + 1) := by ring
    exact ⟨⟨(A', M'), hA', hM', hA'M', fun x hx => (hA'C x hx _).2 (hAC x hx)⟩,
      hM'M.trans interior_subset, h3 ▸ h₁', h3 ▸ h₂'⟩
  choose next hnext using hstep
  let M₀ : Set (X × X) := {p | dist p.2 (f p.1) ≤ ε}
  have hM₀ : G₀ ⊆ interior M₀ := by
    refine fun p hp => interior_maximal (s := M₀) (fun q (hq : dist q.2 (f q.1) < ε) => hq.le)
      (isOpen_lt (continuous_snd.dist (hf.comp continuous_fst)) continuous_const) ?_
    show dist p.2 (f p.1) < ε
    rw [show f p.1 = p.2 from hp, dist_self]
    exact hε
  let st : ℕ → {st // Good st} := fun n => Nat.rec ⟨(G₀, M₀), hA₀,
    isClosed_le (continuous_snd.dist (hf.comp continuous_fst)) continuous_const, hM₀,
    fun x _ => rfl⟩ (fun k s => next k s) n
  set M : ℕ → Set (X × X) := fun n => (st n).1.2 with hMdef
  have hanti : ∀ n, M (n + 1) ⊆ M n := fun n => (hnext n (st n)).1
  have hin : ∀ n, (st n).1.1 ⊆ M n := fun n => (st n).2.2.2.1.trans interior_subset
  have hright := exists_mem_iInter (fun n => (st n).2.2.1) hanti fun n x =>
    ((st n).2.1.exists_right x).imp fun y hy => hin n hy
  have hleft := exists_mem_iInter (M := fun n => transpose (M n))
    (fun n => (st n).2.2.1.preimage continuous_swap) (fun n p hp => hanti n hp)
    fun n y => ((st n).2.1.exists_left y).imp fun x hx => hin n hx
  choose h hh using hright
  choose g hg using hleft
  have hsmall : ∀ a b : X, (∀ n : ℕ, dist a b ≤ 3 / (n + 1)) → a = b := by
    intro a b hab
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (dist_pos.2 hne) three_pos)
    have := hab n
    have h3 : (3 : ℝ) / (n + 1) = 3 * (1 / (n + 1)) := by ring
    linarith
  have huniq : ∀ x y, (∀ n, (x, y) ∈ M n) → y = h x := fun x y hy => hsmall _ _ fun n =>
    (hnext n (st n)).2.2 x y (h x) (hy (n + 1)) (hh x (n + 1))
  have huniq' : ∀ x y, (∀ n, (x, y) ∈ M n) → x = g y := fun x y hy => hsmall _ _ fun n =>
    (hnext n (st n)).2.1 x (g y) y (hy (n + 1)) (hg y (n + 1))
  have hcont : Continuous h := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    have heq : h ⁻¹' K = Prod.fst '' ((⋂ n, M n) ∩ Prod.snd ⁻¹' K) := by
      ext x
      refine ⟨fun hx => ⟨(x, h x), ⟨mem_iInter.2 (hh x), hx⟩, rfl⟩, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨hab, hbK⟩, rfl⟩
      rwa [mem_preimage, ← huniq a b (mem_iInter.1 hab)]
    rw [heq]
    exact (((isClosed_iInter fun n => (st n).2.2.1).inter
      (hK.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  let H : X ≃ X := ⟨h, g, fun x => (huniq' x (h x) (hh x)).symm,
    fun y => (huniq (g y) y (hg y)).symm⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := H) hcont, fun x => hh x 0, fun x hx => ?_⟩
  exact (huniq x (f x) fun n => hin n ((st n).2.2.2.2 x hx)).symm

end DecompositionSpace.BallToBall
