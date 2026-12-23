/-
The Euler characteristics of the sublevel sets on both sides of a critical level.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.LevelBoxes
import Canon.Lemmas.SingularHomology.PuncturedBallEuler

/-!
# Passing a critical level

A height increases along a flow on a compact space, and between two levels the fixed points are
finitely many linear rest points at one level.  Without the expanded factors of their boxes the
space below the upper level deforms onto the lower sublevel set, and putting a box back adds
`1 - (1 - (-1)^k)`, where `k` is the number of contracted directions.

## Main results

* `Sutured.EndFlow.hasFiniteEuler_sublevel_of_level`: the change at a level.
-/

open Set Filter Topology Metric Module HandleCalculus AlgebraicTopology
open Canon.FlowAttractor

noncomputable section

namespace Sutured.EndFlow

variable {X : Type} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ}

/-- The number of a space passes to the set it deforms onto. -/
theorem hasFiniteEuler_of_deformsTo {N C : Set X} (h : DeformsTo N C) {e : ℤ}
    (hN : HasFiniteEuler N e) : HasFiniteEuler C e := by
  obtain ⟨hsub, H, h0, h1, hfix⟩ := h
  exact hN.of_homotopyEquiv (homotopyEquivOfDeformation hsub H h0 h1 hfix)

/-- Inclusion–exclusion for two open subsets. -/
theorem hasFiniteEuler_union_open {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {a b c : ℤ}
    (fU : HasFiniteEuler U a) (fV : HasFiniteEuler V b) (fI : HasFiniteEuler ↥(U ∩ V) c) :
    HasFiniteEuler ↥(U ∪ V) (a + b - c) := by
  obtain ⟨m, hm, rfl⟩ := fU
  obtain ⟨n, hn, rfl⟩ := fV
  obtain ⟨p, hp, rfl⟩ := fI
  obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen hU hV
    (hm.mono (le_max_left m (max n p))) (hn.mono ((le_max_left n p).trans (le_max_right m _)))
    (hp.mono ((le_max_right n p).trans (le_max_right m _)))
  exact ⟨_, h1, h2⟩

variable [T2Space X] [CompactSpace X] {J : Type} [Fintype J] {p : J → X} {Eu Es : J → Type}
  [∀ j, NormedAddCommGroup (Eu j)] [∀ j, NormedSpace ℝ (Eu j)]
  [∀ j, NormedAddCommGroup (Es j)] [∀ j, NormedSpace ℝ (Es j)]
  [∀ j, FiniteDimensional ℝ (Eu j)] [∀ j, FiniteDimensional ℝ (Es j)]

omit [CompactSpace X] [∀ j, FiniteDimensional ℝ (Es j)] in
/-- The space with some cores cut out is open. -/
theorem isOpen_levelCut {ψ : ∀ j, LinearRestPoint φ (p j) (Eu j) (Es j)}
    (hf : Continuous f) {r : J → ℝ} {top : ℝ} (K : Finset J) :
    IsOpen (levelCut ψ f r top K) := by
  have := fun j => FiniteDimensional.proper ℝ (Eu j)
  exact (isOpen_levelSpace hf).sdiff ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (((isCompact_closedBall _ _).prod isCompact_singleton).image
      (ψ j).isOpenEmbedding.continuous).isClosed)

omit [CompactSpace X] in
/-- Putting back the box at `p j` adds `(-1)^k`. -/
theorem IsLevel.hasFiniteEuler_insert [DecidableEq J]
    {ψ : ∀ j, LinearRestPoint φ (p j) (Eu j) (Es j)} {a b c : ℝ} {r s : J → ℝ} {top bot : ℝ}
    (hL : IsLevel ψ f a b c r s top bot) (hf : Continuous f) {K : Finset J} {j : J} (hjK : j ∉ K)
    {e : ℤ} (ih : HasFiniteEuler (levelCut ψ f r top K) e) :
    HasFiniteEuler (levelCut ψ f r top (insert j K)) (e + (-1) ^ finrank ℝ (Es j)) := by
  have hunion : levelCut ψ f r top (insert j K) = levelCut ψ f r top K ∪ openBox ψ r j := by
    ext x
    constructor
    · intro hx
      by_cases hj : x ∈ boxCore ψ r j
      · exact .inr (hL.mem_openBox_of_mem_core hj hx.1)
      · refine .inl ⟨hx.1, fun h => ?_⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        rcases eq_or_ne i j with rfl | hij
        · exact hj hxi
        · exact hx.2 (mem_iUnion₂.2 ⟨i, by simp_all, hxi⟩)
    · rintro (hx | hx)
      · refine ⟨hx.1, fun h => hx.2 ?_⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        exact mem_iUnion₂.2 ⟨i, by simp_all, hxi⟩
      · refine ⟨openBox_subset j hx, fun h => ?_⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hL.disjoint_core i j (by simp_all)) hxi hx
  have hinter : levelCut ψ f r top K ∩ openBox ψ r j =
      (ψ j).toFun '' (ball 0 (r j) ×ˢ (ball 0 (r j) \ {0})) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩
      exact ⟨(a', b'), ⟨ha', hb', fun h => hx.2 (mem_iUnion₂.2 ⟨j, by simpa using hjK,
        (a', b'), ⟨ball_subset_closedBall ha', h⟩, rfl⟩)⟩, rfl⟩
    · rintro ⟨⟨a', b'⟩, ⟨ha', hb', hne⟩, rfl⟩
      refine ⟨⟨openBox_subset j ⟨_, ⟨ha', hb'⟩, rfl⟩, fun h => ?_⟩, _, ⟨ha', hb'⟩, rfl⟩
      obtain ⟨i, -, hxi⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne i j with rfl | hij
      · obtain ⟨⟨a'', b''⟩, ⟨-, hb''⟩, he⟩ := hxi
        exact hne (congrArg Prod.snd ((ψ i).isOpenEmbedding.injective he) ▸ hb'')
      · exact Set.disjoint_left.1 (hL.disjoint_core i j hij) hxi ⟨_, ⟨ha', hb'⟩, rfl⟩
  have fV : HasFiniteEuler (openBox ψ r j) 1 := by
    have : ContractibleSpace ↥(ball (0 : Eu j) (r j) ×ˢ ball (0 : Es j) (r j)) :=
      ((convex_ball _ _).prod (convex_ball _ _)).contractibleSpace
        ⟨0, mem_ball_self (hL.pos j), mem_ball_self (hL.pos j)⟩
    exact (hasFiniteEuler_of_contractibleSpace _).of_homeomorph
      ((ψ j).isOpenEmbedding.isEmbedding.homeomorphImage _).symm
  have fI : HasFiniteEuler ↥(levelCut ψ f r top K ∩ openBox ψ r j)
      (1 - (-1) ^ finrank ℝ (Es j)) := by
    have : ContractibleSpace ↥(ball (0 : Eu j) (r j)) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self (hL.pos j)⟩
    rw [hinter]
    exact (((hasFiniteEuler_puncturedBall (hL.pos j)).prod_contractible
      (Y := ↥(ball (0 : Eu j) (r j)))).of_homeomorph
      ((Homeomorph.Set.prod _ _).trans (Homeomorph.prodComm _ _))).of_homeomorph
        ((ψ j).isOpenEmbedding.isEmbedding.homeomorphImage _).symm
  rw [hunion]
  have hbox : IsOpen (openBox ψ r j) :=
    (ψ j).isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have := hasFiniteEuler_union_open (isOpen_levelCut hf K) hbox ih fV fI
  rwa [show e + 1 - (1 - (-1) ^ finrank ℝ (Es j)) = e + (-1) ^ finrank ℝ (Es j) by ring] at this

/-- **Passing a critical level.**  If the fixed points between the levels `a` and `b` are linear
rest points `p j` at the level `c`, then the Euler characteristic of the sublevel set grows from
`a` to `b` by `(-1)^k` for each of them, with `k` its number of contracted directions. -/
theorem hasFiniteEuler_sublevel_of_level (ψ : ∀ j, LinearRestPoint φ (p j) (Eu j) (Es j))
    (hf : Continuous f) (hφ : φ.Increases f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hp : Function.Injective p) (hlevel : ∀ j, f (p j) = c)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∈ Icc a b → z ∈ range p) {e : ℤ}
    (ha : HasFiniteEuler {x | f x ≤ a} e) :
    HasFiniteEuler {x | f x ≤ b} (e + ∑ j, (-1) ^ finrank ℝ (Es j)) := by
  classical
  obtain ⟨r, s, top, bot, hL⟩ := exists_isLevel ψ hf hφ hac hcb hp hlevel hfix
  have hnofix : ∀ {l u : ℝ}, a ≤ l → u ≤ b → (c < l ∨ u < c) →
      ∀ z, (∀ t, φ t z = z) → f z ∉ Icc l u := fun hl hu hor z hz h => by
    obtain ⟨j, rfl⟩ := hfix z hz ⟨hl.trans h.1, h.2.trans hu⟩
    rw [hlevel] at h
    rcases hor with hor | hor <;> linarith [h.1, h.2]
  have hbase : HasFiniteEuler {x | f x ≤ bot} e :=
    (hφ.deformsTo_of_band hf (fun x hx => (show f x ≤ a from hx).trans hL.le_bot) subset_rfl
      (fun x hx t ht => (hφ.le_self (by linarith) x).trans hx)
      (hnofix le_rfl (hL.bot_lt.le.trans hcb.le) (.inr hL.bot_lt))).hasFiniteEuler ha
  have hsum : ∀ K : Finset J,
      HasFiniteEuler (levelCut ψ f r top K) (e + ∑ j ∈ K, (-1) ^ finrank ℝ (Es j)) := by
    intro K
    induction K using Finset.induction_on with
    | empty => simpa using (hL.deformsTo_levelCut hf hφ hfix).hasFiniteEuler hbase
    | insert j K hjK ih =>
      rw [Finset.sum_insert hjK, add_comm ((-1 : ℤ) ^ _), ← add_assoc]
      exact hL.hasFiniteEuler_insert hf hjK ih
  have hTY : levelCut ψ f r top Finset.univ = levelSpace ψ f r top := by simp [levelCut]
  have hmid : c < (c + top) / 2 ∧ (c + top) / 2 < top := by
    have := hL.lt_top; constructor <;> linarith
  have hn := hnofix (hac.trans hmid.1).le le_rfl (.inl hmid.1)
  have hlow := hasFiniteEuler_of_deformsTo (hφ.deformsTo_of_band hf
    (fun x hx => .inl ((show f x ≤ _ from hx).trans_lt hmid.2)) (hL.levelSpace_le hφ)
    (fun x hx t ht => flow_neg_mem_levelSpace hφ hx ht) hn) (hTY ▸ hsum Finset.univ)
  exact (hφ.deformsTo_of_band hf
    (fun x hx => (show f x ≤ _ from hx).trans (hmid.2.le.trans hL.top_le)) subset_rfl
    (fun x hx t ht => (hφ.le_self (by linarith) x).trans hx) hn).hasFiniteEuler hlow

end Sutured.EndFlow

end
