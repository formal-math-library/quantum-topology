import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.PunctureFan
import Canon.QuantumTeichmuller.CuspElements
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination

/-!
# The kernel of the adjacency matrix

For an ideal triangulation all whose edges are inner, a weight `w` on the edges is annihilated
by the adjacency matrix exactly when `w` is `r a + r b` on the edge with lift `a b` for a
`G`-invariant function `r` on the cusps.  In terms of a choice `c j` of one cusp over each
puncture, the kernel has as a basis the vectors of numbers of ends of the edges at the punctures,
and the rank is the number of edges minus the number of punctures.

The function `r` is the corner number `(w vx + w vy - w xy) / 2` of any corner `v x y`: the
equation at the edge `vy` says that the two corners along it have the same corner number, and
the corners at a cusp form one fan.

## Main results

* `FareySet.IdealTriangulation.sum_adjacency_mul_eq_zero_iff`: the kernel.
* `FareySet.IdealTriangulation.sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount`,
  `FareySet.IdealTriangulation.eq_zero_of_sum_cuspEndCount`: the basis.
* `FareySet.IdealTriangulation.rank_adjacency_add_card`: the rank.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
variable {T : IdealTriangulation G p cusp ι}

omit [IsFareyAction G C] in
/-- An inner edge is the diagonal of a lifted square. -/
theorem exists_isLiftedSquare_of_isInnerEdge {i : ι} (hi : T.IsInnerEdge i) {a b : C}
    (h : T.label s(a, b) = some i) : ∃ v₁ v₃ : C, T.IsLiftedSquare v₁ a v₃ b := by
  have hab : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some h
  obtain ⟨c, hc⟩ := hi a b h
  obtain ⟨c', hc'⟩ := hi b a (by rw [Sym2.eq_swap]; exact h)
  obtain ⟨v₃, f1, e23, e34⟩ := T.exists_face hab hc
  obtain ⟨v₁, f2, e41, e12⟩ := T.exists_face (T.isEdge_comm.mp hab) hc'
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
  have := hbot v₁
  have := hbot v₃
  have := hbot b
  refine ⟨v₁, v₃, ?_, ?_, e12, e23, e34, e41, hab⟩ <;>
    simp only [hL] at * <;> grind

variable [Fintype ι] {K : Type*} [Field K]

/-- The adjacency matrix against a weight, read on a square. -/
theorem IsLiftedSquare.sum_adjacency_mul {v₁ v₂ v₃ v₄ : C} {i a b c d : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (ha : T.label s(v₁, v₂) = some a) (hb : T.label s(v₂, v₃) = some b)
    (hc : T.label s(v₃, v₄) = some c) (hd : T.label s(v₄, v₁) = some d) (w : ι → K) :
    ∑ k, (T.adjacency i k : K) * w k = w a + w c - (w b + w d) := by
  classical
  simp only [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Int.cast_sub, Int.cast_add,
    Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [CharZero K]

/-- **The kernel of the adjacency matrix.**  A weight is annihilated exactly when it is the sum of
the values at the two ends of an invariant function on the cusps. -/
theorem sum_adjacency_mul_eq_zero_iff (hin : ∀ i, T.IsInnerEdge i) (w : ι → K) :
    (∀ i, ∑ k, (T.adjacency i k : K) * w k = 0) ↔
      ∃ r : C → K, (∀ (g : G) (c : C), r (g • c) = r c) ∧
        ∀ (a b : C) (i : ι), T.label s(a, b) = some i → w i = r a + r b := by
  constructor
  · intro hw
    let W : C → C → K := fun a b => (T.label s(a, b)).elim 0 w
    have W_comm : ∀ a b, W a b = W b a := fun a b => by simp only [W, Sym2.eq_swap]
    have W_eq : ∀ {a b : C} {i : ι}, T.label s(a, b) = some i → W a b = w i := fun h => by
      simp only [W, h, Option.elim_some]
    let X : C → C × C → K := fun v q => (W v q.1 + W v q.2 - W q.1 q.2) / 2
    -- two corners along a common side have the same corner number
    have step : ∀ {v x y z : C}, IsCorner T.label v x y → IsCorner T.label v y z →
        X v (x, y) = X v (y, z) := by
      intro v x y z h h'
      obtain ⟨h1, evx, exy, eyv⟩ := h
      obtain ⟨h1', evy, eyz, ezv⟩ := h'
      have hq : T.IsLiftedSquare z v x y := by
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
        have := hbot x
        have := hbot y
        have := hbot z
        refine ⟨?_, ?_, ezv, evx, exy, eyz, evy⟩ <;> simp only [hL] at * <;> grind
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.2
      obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
      obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
      obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
      obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
      have e := hw i
      rw [hq.sum_adjacency_mul hi ha hb hc hd] at e
      simp only [X, W_eq hi, W_eq hb, W_eq hc, W_comm v z, W_eq ha, W_eq hd]
      linear_combination (-(1 : K) / 2) * e
    have const : ∀ {v : C} {q q' : C × C}, IsCorner T.label v q.1 q.2 →
        IsCorner T.label v q'.1 q'.2 → X v q = X v q' := by
      intro v q q' h h'
      have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h h'
      simp only [Prod.mk.eta] at hchain
      clear h'
      induction hchain with
      | refl => rfl
      | @tail q₁ q₂ _ hadj ih =>
        rw [ih]
        obtain ⟨c1, c2, e | e⟩ := hadj
        · obtain ⟨x₁, y₁⟩ := q₁
          obtain ⟨x₂, y₂⟩ := q₂
          simp only at c1 c2 e
          subst e
          exact step c1 c2
        · obtain ⟨x₁, y₁⟩ := q₁
          obtain ⟨x₂, y₂⟩ := q₂
          simp only at c1 c2 e
          subst e
          exact (step c2 c1).symm
    have hex : ∀ v : C, ∃ q : C × C, IsCorner T.label v q.1 q.2 := by
      intro v
      obtain ⟨a, x, y, h, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
        T.exists_crosses T.exists_three v
      rcases e with rfl | rfl | rfl
      exacts [⟨(x, y), h⟩, ⟨(y, a), h.rotate⟩, ⟨(a, x), h.rotate.rotate⟩]
    choose q hq using hex
    refine ⟨fun v => X v (q v), fun g v => ?_, fun a b i h => ?_⟩
    · beta_reduce
      have hc : IsCorner T.label (g • v) (g • (q v).1) (g • (q v).2) :=
        (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).2 (hq v)
      rw [const (hq (g • v)) (q' := (g • (q v).1, g • (q v).2)) hc]
      simp only [X, W, T.label_smul_mk]
    · beta_reduce
      obtain ⟨c, hc⟩ := hin i a b h
      obtain ⟨z, hz, e1, e2⟩ := T.exists_face (T.isEdge_of_label_eq_some h) hc
      have hab : (T.label s(a, b)).isSome := T.isEdge_of_label_eq_some h
      have hba : (T.label s(b, a)).isSome := by rwa [Sym2.eq_swap]
      have ca : IsCorner T.label a z b := ⟨hz, e1, e2, hba⟩
      have cb : IsCorner T.label b a z := ca.rotate.rotate
      rw [const (hq a) (q' := (z, b)) ca, const (hq b) (q' := (a, z)) cb]
      simp only [X, W_eq h, W_comm b a, W_comm b z]
      ring
  · rintro ⟨r, -, hr⟩ i
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hq⟩ := exists_isLiftedSquare_of_isInnerEdge (hin i) hs
      obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
      obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
      obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
      obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
      rw [hq.sum_adjacency_mul hs ha hb hc hd, hr _ _ _ ha, hr _ _ _ hb, hr _ _ _ hc, hr _ _ _ hd]
      ring

variable {κ : Type*} [Fintype κ] {c : κ → C}

omit [IsFareyAction G C] [Fintype ι] [CharZero K] in
/-- A combination of the numbers of ends at the chosen punctures, read at the ends of an edge. -/
theorem sum_mul_cuspEndCount (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) (r : κ → K)
    {a b : C} {i : ι} (h : T.label s(a, b) = some i) {j k : κ}
    (hj : a ∈ MulAction.orbit G (c j)) (hk : b ∈ MulAction.orbit G (c k)) :
    ∑ l, r l * (T.cuspEndCount (c l) i : K) = r j + r k := by
  classical
  have ha : ∀ l, a ∈ MulAction.orbit G (c l) ↔ l = j := fun l =>
    ⟨fun hl => (hc a).unique hl hj, fun hl => hl ▸ hj⟩
  have hb : ∀ l, b ∈ MulAction.orbit G (c l) ↔ l = k := fun l =>
    ⟨fun hl => (hc b).unique hl hk, fun hl => hl ▸ hk⟩
  simp [T.cuspEndCount_eq _ h, ha, hb, mul_add, Finset.sum_add_distrib]

/-- The kernel of the adjacency matrix is spanned by the vectors of numbers of ends at the
punctures. -/
theorem sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount (hin : ∀ i, T.IsInnerEdge i)
    (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) (w : ι → K) :
    (∀ i, ∑ k, (T.adjacency i k : K) * w k = 0) ↔
      ∃ r : κ → K, ∀ i, w i = ∑ j, r j * (T.cuspEndCount (c j) i : K) := by
  have hc' := hc
  choose J hJ hJ' using hc'
  rw [sum_adjacency_mul_eq_zero_iff hin]
  constructor
  · rintro ⟨r, hr, hw⟩
    refine ⟨fun j => r (c j), fun i => ?_⟩
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      have key : ∀ d : C, r (c (J d)) = r d := fun d => by
        obtain ⟨g, hg⟩ := hJ d
        conv_rhs => rw [← hg]
        exact (hr g _).symm
      rw [sum_mul_cuspEndCount hc _ hs (hJ a) (hJ b), hw a b i hs, key, key]
  · rintro ⟨r, hw⟩
    refine ⟨fun d => r (J d), fun g d => congrArg r ((hJ' (g • d) (J d) ?_).symm), fun a b i h => ?_⟩
    · beta_reduce
      rw [← MulAction.orbit_eq_iff.mpr (hJ d)]
      exact MulAction.mem_orbit d g
    · rw [hw i, sum_mul_cuspEndCount hc r h (hJ a) (hJ b)]

omit [IsFareyAction G C] [Fintype ι] in
/-- The vectors of numbers of ends at different punctures are independent. -/
theorem eq_zero_of_sum_cuspEndCount (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j))
    (r : κ → K) (h : ∀ i, ∑ j, r j * (T.cuspEndCount (c j) i : K) = 0) : r = 0 := by
  have hc' := hc
  choose J hJ hJ' using hc'
  funext j
  obtain ⟨a, x, y, hcor, e⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three (c j)
  have hj : J (c j) = j := (hJ' (c j) j (MulAction.mem_orbit_self _)).symm
  obtain ⟨-, e1, e2, e3⟩ := hcor
  obtain ⟨i₁, h1⟩ := T.isEdge_iff_exists.mp e1
  obtain ⟨i₂, h2⟩ := T.isEdge_iff_exists.mp e2
  obtain ⟨i₃, h3⟩ := T.isEdge_iff_exists.mp e3
  have s1 := h i₁
  have s2 := h i₂
  have s3 := h i₃
  rw [sum_mul_cuspEndCount hc r h1 (hJ a) (hJ x)] at s1
  rw [sum_mul_cuspEndCount hc r h2 (hJ x) (hJ y)] at s2
  rw [sum_mul_cuspEndCount hc r h3 (hJ y) (hJ a)] at s3
  rw [← hj]
  simp only [Pi.zero_apply]
  rcases e with e | e | e <;> rw [← e]
  · linear_combination (s1 - s2 + s3) / 2
  · linear_combination (s1 + s2 - s3) / 2
  · linear_combination (-s1 + s2 + s3) / 2

/-- **The rank of the adjacency matrix** is the number of edges minus the number of punctures. -/
theorem rank_adjacency_add_card (hin : ∀ i, T.IsInnerEdge i)
    (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) :
    (Matrix.of fun i k => (T.adjacency i k : K)).rank + Fintype.card κ = Fintype.card ι := by
  classical
  let A : Matrix ι ι K := Matrix.of fun i k => (T.adjacency i k : K)
  let M : Matrix ι κ K := Matrix.of fun i j => (T.cuspEndCount (c j) i : K)
  have hrange : LinearMap.ker A.mulVecLin = LinearMap.range M.mulVecLin := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, funext_iff,
      Matrix.mulVec, dotProduct, A, M, Matrix.of_apply, Pi.zero_apply]
    rw [sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount hin hc]
    refine exists_congr fun r => forall_congr' fun i => ?_
    rw [eq_comm]
    simp only [mul_comm]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    refine eq_zero_of_sum_cuspEndCount (T := T) hc r fun i => ?_
    have := congrFun hr i
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  exact h

end IdealTriangulation

end FareySet
