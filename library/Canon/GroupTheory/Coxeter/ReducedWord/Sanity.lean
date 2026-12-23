import Canon.GroupTheory.Coxeter.ReducedWord
import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace CoxeterSystem.ReducedWordSanity

open CoxeterMatrix

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For `m_{ii'} = 2` the braid word is `(i, i')`. -/
theorem braidWord_of_eq_two {i i' : B} (h : M i i' = 2) : braidWord M i i' = [i, i'] := by
  show alternatingWord i i' (M i i') = _
  rw [h]; rfl

/-- For `m_{ii'} = 3` the braid word is `(i', i, i')`. -/
theorem braidWord_of_eq_three {i i' : B} (h : M i i' = 3) : braidWord M i i' = [i', i, i'] := by
  show alternatingWord i i' (M i i') = _
  rw [h]; rfl

/-- A braid move preserves the length of a word and its product in `W`. -/
theorem isBraidMove_invariant {i i' : B} {ω ω' : List B} (h : M.IsBraidMove i i' ω ω') :
    ω.length = ω'.length ∧ cs.wordProd ω = cs.wordProd ω' := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, braidWord, length_alternatingWord]
    rw [M.symmetric]
  · simp only [wordProd_append, cs.wordProd_braidWord_eq i i']

/-- For `m_{ii'} = 3`, `(i, i', i)` and `(i', i, i')` are joined by a braid move.
Catalogue: rt-con-braid-moves-reduced-words. -/
theorem braidMoveGraph_adj_three {i i' : B} (hM : M i i' = 3) :
    M.braidMoveGraph.Adj [i, i', i] [i', i, i'] := by
  have hne : i ≠ i' := by rintro rfl; rw [M.diagonal] at hM; omega
  have hM' : M i' i = 3 := (M.symmetric i i').symm.trans hM
  rw [braidMoveGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [hne], Or.inl ⟨i', i, [], [],
    by simp [braidWord_of_eq_three hM'], by simp [braidWord_of_eq_three hM]⟩⟩

/-- A genuine braid move inside a word is an edge of the braid-move graph. -/
theorem braidMoveGraph_adj_of {i j : B} (h : braidWord M i j ≠ braidWord M j i)
    (p q : List B) :
    M.braidMoveGraph.Adj (p ++ braidWord M i j ++ q) (p ++ braidWord M j i ++ q) := by
  rw [braidMoveGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun e ↦ h (List.append_cancel_left (List.append_cancel_right e)),
    Or.inl ⟨i, j, p, q, rfl, rfl⟩⟩

/-- For `m_{ii'} = 3`, `(i, i', i)` has no factor `braidWord M j j'` with `m_{jj'} = 2`. -/
theorem ne_append_braidWord_append {i i' j j' : B} (hM : M i i' = 3) (hj : M j j' = 2)
    (a b : List B) : [i, i', i] ≠ a ++ braidWord M j j' ++ b := by
  have hj' : M j' j = 2 := (M.symmetric j j').symm.trans hj
  rw [braidWord_of_eq_two hj]
  intro h
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, a⟩⟩⟩
  · simp at h; obtain ⟨rfl, rfl, -⟩ := h; omega
  · simp at h; obtain ⟨-, rfl, rfl, -⟩ := h; omega
  · simp at h
  · simp at h

/-- For `m_{ii'} = 3`, no distant (`m = 2`) move starts at `(i, i', i)`.
Catalogue: rt-def-contracted-rex-graph. -/
theorem not_distantMoveGraph_adj {i i' : B} (hM : M i i' = 3) (ω : List B) :
    ¬ M.distantMoveGraph.Adj [i, i', i] ω := by
  simp only [distantMoveGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨j, j', hj, a, b, h, -⟩ | ⟨j, j', hj, a, b, -, h⟩⟩
  · exact ne_append_braidWord_append hM hj a b h
  · exact ne_append_braidWord_append hM ((M.symmetric j j').symm.trans hj) a b h

/-- Braid-equivalent words have the same length and the same product in `W` (Lusztig §1.8:
`s ~ s'` forces `q = q'` and `s₁ ⋯ s_q = s'₁ ⋯ s'_{q'}`).
Catalogue: rt-con-braid-moves-reduced-words. -/
theorem isBraidEquivalent_length_wordProd {ω ω' : List B} (h : cs.IsBraidEquivalent ω ω') :
    ω.length = ω'.length ∧ cs.wordProd ω = cs.wordProd ω' := by
  obtain ⟨h, h', r⟩ := h
  have key : ∀ x y : {ω : List B | cs.IsReduced ω}, cs.reducedWordGraph.Reachable x y →
      x.1.length = y.1.length ∧ cs.wordProd x.1 = cs.wordProd y.1 := by
    intro x y hxy
    have r := (cs.reducedWordGraph.reachable_iff_reflTransGen x y).1 hxy
    clear hxy
    induction r with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ hbc ih =>
      have hm : M.braidMoveGraph.Adj _ _ := hbc
      rw [braidMoveGraph, SimpleGraph.fromRel_adj] at hm
      obtain ⟨-, ⟨i, i', hm⟩ | ⟨i, i', hm⟩⟩ := hm
      · obtain ⟨h1, h2⟩ := isBraidMove_invariant cs hm
        exact ⟨ih.1.trans h1, ih.2.trans h2⟩
      · obtain ⟨h1, h2⟩ := isBraidMove_invariant cs hm
        exact ⟨ih.1.trans h1.symm, ih.2.trans h2.symm⟩
  exact key _ _ r

/-- Every reduced word is braid-equivalent to itself (`~` is reflexive on `X`).
Catalogue: rt-con-braid-moves-reduced-words. -/
theorem isBraidEquivalent_refl {ω : List B} (h : cs.IsReduced ω) : cs.IsBraidEquivalent ω ω :=
  ⟨h, h, SimpleGraph.Reachable.refl _⟩

/-- The non-reduced word `(s, s)` is not a vertex of `X`, so not braid-equivalent to itself.
Catalogue: rt-con-braid-moves-reduced-words. -/
theorem not_isBraidEquivalent_pair (i : B) : ¬ cs.IsBraidEquivalent [i, i] [i, i] := by
  rintro ⟨h, -⟩
  unfold IsReduced at h
  simp [cs.wordProd_cons, cs.simple_mul_simple_self] at h

/-- For `m_{ii'} = 3`, a reduced `(i, i', i)` is braid-equivalent to `(i', i, i')`.
Catalogue: rt-con-braid-moves-reduced-words. -/
theorem isBraidEquivalent_three {i i' : B} (hM : M i i' = 3) (h : cs.IsReduced [i, i', i]) :
    cs.IsBraidEquivalent [i, i', i] [i', i, i'] := by
  have hM' : M i' i = 3 := (M.symmetric i i').symm.trans hM
  have e : cs.wordProd [i', i, i'] = cs.wordProd [i, i', i] := by
    rw [← braidWord_of_eq_three hM, cs.wordProd_braidWord_eq, braidWord_of_eq_three hM']
  have h' : cs.IsReduced [i', i, i'] := by
    show cs.length (cs.wordProd [i', i, i']) = 3
    rw [e]; exact h
  exact ⟨h, h', SimpleGraph.Adj.reachable (braidMoveGraph_adj_three hM)⟩

/-- `Rex(1)` has exactly one vertex, the empty word.
Catalogue: rt-def-graph-reduced-words. -/
theorem reducedExpressions_one :
    ([] : List B) ∈ cs.reducedExpressions 1 ∧ ∀ x : cs.reducedExpressions 1, x.1 = [] := by
  refine ⟨⟨by simp [IsReduced], by simp⟩, fun x ↦ ?_⟩
  have hx : cs.IsReduced x.1 ∧ cs.wordProd x.1 = 1 := x.2
  have := hx.1
  unfold IsReduced at this
  rw [hx.2, length_one] at this
  exact List.eq_nil_of_length_eq_zero this.symm

/-- For `m_{ii'} = 3` the reduced expressions `(i, i', i)` and `(i', i, i')` of `w` are joined in
`Rex(w)`.
Catalogue: rt-def-graph-reduced-words. -/
theorem rexGraph_adj_three {w : W} {i i' : B} (hM : M i i' = 3) (x y : cs.reducedExpressions w)
    (hx : x.1 = [i, i', i]) (hy : y.1 = [i', i, i']) : (cs.rexGraph w).Adj x y := by
  show M.braidMoveGraph.Adj x.1 y.1
  rw [hx, hy]
  exact braidMoveGraph_adj_three hM

/-- For `m_{ii'} = 2` the reduced expressions `(i, i')`, `(i', i)` of `w` become one vertex of
`Γ̄_w`.
Catalogue: rt-def-contracted-rex-graph. -/
theorem contracted_eq_two {w : W} {i i' : B} (hM : M i i' = 2) (x y : cs.reducedExpressions w)
    (hx : x.1 = [i, i']) (hy : y.1 = [i', i]) :
    (cs.rexDistantGraph w).connectedComponentMk x =
      (cs.rexDistantGraph w).connectedComponentMk y := by
  have hne : i ≠ i' := by rintro rfl; rw [M.diagonal] at hM; omega
  have hM' : M i' i = 2 := (M.symmetric i i').symm.trans hM
  apply SimpleGraph.ConnectedComponent.sound
  apply SimpleGraph.Adj.reachable
  show M.distantMoveGraph.Adj x.1 y.1
  rw [hx, hy, distantMoveGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp [hne], Or.inl ⟨i, i', hM, [], [],
    by simp [braidWord_of_eq_two hM], by simp [braidWord_of_eq_two hM']⟩⟩

/-- For `m_{ii'} = 3` the reduced expressions `(i, i', i)`, `(i', i, i')` of `w` give two distinct,
adjacent vertices of `Γ̄_w` (the edge is not distant, so it is not contracted).
Catalogue: rt-def-contracted-rex-graph. -/
theorem contractedRexGraph_adj_three {w : W} {i i' : B} (hM : M i i' = 3)
    (x y : cs.reducedExpressions w) (hx : x.1 = [i, i', i]) (hy : y.1 = [i', i, i']) :
    (cs.contractedRexGraph w).Adj ((cs.rexDistantGraph w).connectedComponentMk x)
      ((cs.rexDistantGraph w).connectedComponentMk y) := by
  have hne : i ≠ i' := by rintro rfl; rw [M.diagonal] at hM; omega
  rw [contractedRexGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ ?_, Or.inl ⟨x, y, rfl, rfl, rexGraph_adj_three cs hM x y hx hy⟩⟩
  have r := SimpleGraph.ConnectedComponent.exact h
  rw [SimpleGraph.reachable_iff_reflTransGen] at r
  rcases r.cases_head with hxy | ⟨c, hxc, -⟩
  · have := congrArg Subtype.val hxy
    rw [hx, hy] at this
    simp [hne] at this
  · have hxc' : M.distantMoveGraph.Adj x.1 c.1 := hxc
    rw [hx] at hxc'
    exact not_distantMoveGraph_adj hM _ hxc'

/-- The four sides of a disjoint square are edges of `Rex(w)`.
Catalogue: rt-def-disjoint-square. -/
theorem isDisjointSquare_adj {w : W} {ω₀ ω₁ ω₂ ω₃ : cs.reducedExpressions w}
    (h : cs.IsDisjointSquare w ω₀ ω₁ ω₂ ω₃) :
    (cs.rexGraph w).Adj ω₀ ω₁ ∧ (cs.rexGraph w).Adj ω₁ ω₂ ∧ (cs.rexGraph w).Adj ω₂ ω₃ ∧
      (cs.rexGraph w).Adj ω₃ ω₀ := by
  obtain ⟨a, b, c, i, j, k, l, hij, hkl, h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show M.braidMoveGraph.Adj ω₀.1 ω₁.1
    rw [h0, h1]
    simpa only [List.append_assoc] using braidMoveGraph_adj_of hij a (b ++ braidWord M k l ++ c)
  · show M.braidMoveGraph.Adj ω₁.1 ω₂.1
    rw [h1, h2]
    simpa only [List.append_assoc] using braidMoveGraph_adj_of hkl (a ++ braidWord M j i ++ b) c
  · show M.braidMoveGraph.Adj ω₂.1 ω₃.1
    rw [h2, h3]
    simpa only [List.append_assoc] using
      braidMoveGraph_adj_of (Ne.symm hij) a (b ++ braidWord M l k ++ c)
  · show M.braidMoveGraph.Adj ω₃.1 ω₀.1
    rw [h3, h0]
    simpa only [List.append_assoc] using
      braidMoveGraph_adj_of (Ne.symm hkl) (a ++ braidWord M i j ++ b) c

/-- A disjoint square may use the same colour twice: for `m_{ii'} = 2`, the commutations of the
two factors `i i'` of `(i, i', k, i, i')` form a disjoint square.
Catalogue: rt-def-disjoint-square. -/
theorem isDisjointSquare_same_colour {w : W} {i i' k : B} (hM : M i i' = 2)
    (ω₀ ω₁ ω₂ ω₃ : cs.reducedExpressions w) (h0 : ω₀.1 = [i, i', k, i, i'])
    (h1 : ω₁.1 = [i', i, k, i, i']) (h2 : ω₂.1 = [i', i, k, i', i])
    (h3 : ω₃.1 = [i, i', k, i', i]) : cs.IsDisjointSquare w ω₀ ω₁ ω₂ ω₃ := by
  have hne : i ≠ i' := by rintro rfl; rw [M.diagonal] at hM; omega
  have hM' : M i' i = 2 := (M.symmetric i i').symm.trans hM
  have huu : braidWord M i i' ≠ braidWord M i' i := by
    rw [braidWord_of_eq_two hM, braidWord_of_eq_two hM']; simp [hne]
  refine ⟨[], [k], [], i, i', i, i', huu, huu, ?_, ?_, ?_, ?_⟩ <;>
    simp [h0, h1, h2, h3, braidWord_of_eq_two hM, braidWord_of_eq_two hM']

/-- `U_s` is an involution, `U_s² = 1`.
Catalogue: rt-con-sign-cocycle-permutation-us-r-1-1-t. -/
theorem reflectionCocycleMap_involutive (i : B) :
    Function.Involutive (cs.reflectionCocycleMap i) := by
  rintro ⟨ε, t, ht⟩
  have key : cs.simple i * t * cs.simple i = cs.simple i ↔ t = cs.simple i := by
    constructor
    · intro h
      have e : t = cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i := by
        simp [mul_assoc, cs.simple_mul_simple_self, cs.simple_mul_simple_cancel_left]
      rw [h] at e
      simpa [cs.simple_mul_simple_self] using e
    · rintro rfl
      simp [cs.simple_mul_simple_self]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · by_cases h : t = cs.simple i
    · simp [reflectionCocycleMap, h, cs.simple_mul_simple_self]
    · simp [reflectionCocycleMap, h, key]
  · simp [reflectionCocycleMap, mul_assoc, cs.simple_mul_simple_self,
      cs.simple_mul_simple_cancel_left]

/-- `U_s(ε, s) = (-ε, s)`.
Catalogue: rt-con-sign-cocycle-permutation-us-r-1-1-t. -/
theorem reflectionCocycleMap_simple (i : B) (ε : ℤˣ) :
    cs.reflectionCocycleMap i (ε, ⟨cs.simple i, cs.isReflection_simple i⟩) =
      (-ε, ⟨cs.simple i, cs.isReflection_simple i⟩) := by
  simp [reflectionCocycleMap, cs.simple_mul_simple_self]

/-- For a reflection `t ≠ s`, `U_s` keeps the sign: the first coordinate of `U_s(ε, t)` is `ε`.
Catalogue: rt-con-sign-cocycle-permutation-us-r-1-1-t. -/
theorem reflectionCocycleMap_fst_of_ne (i : B) (ε : ℤˣ) (t : cs.reflections)
    (h : t.1 ≠ cs.simple i) : (cs.reflectionCocycleMap i (ε, t)).1 = ε := by
  simp [reflectionCocycleMap, h]

/-- The permutations `(0 1)`, `(1 2)` of `Fin 3`. -/
def a₂Perm : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- `(0 1)`, `(1 2)` satisfy the Coxeter relations of type `A₂`. -/
theorem a₂Perm_isLiftable : (CoxeterMatrix.A 2).IsLiftable a₂Perm := by
  unfold CoxeterMatrix.IsLiftable
  decide

/-- In type `A₂`, `U_{s₀}` moves the reflection `s₁` to `s₀ s₁ s₀ ≠ s₁` (it conjugates).
Catalogue: rt-con-sign-cocycle-permutation-us-r-1-1-t. -/
theorem reflectionCocycleMap_snd_ne_A₂ :
    ((CoxeterMatrix.A 2).toCoxeterSystem.reflectionCocycleMap 0
      (1, ⟨_, (CoxeterMatrix.A 2).toCoxeterSystem.isReflection_simple 1⟩)).2.1 ≠
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 := by
  set cs₀ := (CoxeterMatrix.A 2).toCoxeterSystem
  intro h
  have h' : cs₀.simple 0 * cs₀.simple 1 * cs₀.simple 0 = cs₀.simple 1 := h
  have h2 := congrArg (cs₀.lift ⟨a₂Perm, a₂Perm_isLiftable⟩) h'
  rw [map_mul, map_mul, cs₀.lift_apply_simple, cs₀.lift_apply_simple] at h2
  exact absurd h2 (by decide)

/-- Type `A₁` is tame: `(e, e) = a²` (the diagonal entry is `-cos π = 1`).
Catalogue: rt-def-tame-coxeter-group. -/
theorem isTame_A₁ : (CoxeterMatrix.A 1).IsTame := by
  intro e
  simp [Finsupp.sum_fintype, CoxeterMatrix.A]
  nlinarith [mul_self_nonneg (e 0)]

/-- The infinite dihedral group (affine `Ã₁`) is tame: `(e, e) = (a - b)²`; its form is
degenerate, so tameness is semidefiniteness, not definiteness.
Catalogue: rt-def-tame-coxeter-group. -/
theorem isTame_infiniteDihedral : CoxeterMatrix.infiniteDihedral.IsTame := by
  intro e
  simp [Finsupp.sum_fintype, Fin.sum_univ_two, CoxeterMatrix.infiniteDihedral]
  nlinarith [sq_nonneg (e 0 - e 1)]

/-- The Coxeter matrix of rank 3 with `m_{ij} = ∞` for all `i ≠ j`. -/
def infiniteTriangle : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

/-- The rank-3 group with all `m_{ij} = ∞` is not tame: `(e, e) = 3 - 6 < 0` for
`e = e₀ + e₁ + e₂`.
Catalogue: rt-def-tame-coxeter-group. -/
theorem not_isTame_infiniteTriangle : ¬ infiniteTriangle.IsTame := by
  intro h
  have := h (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)
  simp [Finsupp.sum_fintype, Fin.sum_univ_three, infiniteTriangle] at this
  norm_num at this

/-- Agreement with the geometric Cartan matrix: the form of `IsTame` is half of
`M.geometricCartanMatrix` (entries `-2 cos(π / m_{ss'})`, `-2` for `m_{ss'} = ∞`), so `M` is tame
iff that matrix is positive semidefinite on `B →₀ ℝ`.
Catalogue: rt-def-tame-coxeter-group. -/
theorem isTame_iff_geometricCartanMatrix {B : Type*} (M : CoxeterMatrix B) :
    M.IsTame ↔ ∀ e : B →₀ ℝ,
      0 ≤ e.sum fun s a ↦ e.sum fun s' b ↦ a * b * (M.geometricCartanMatrix s s' / 2) := by
  have h (s s' : B) (a b : ℝ) :
      -(a * b * if M s s' = 0 then 1 else Real.cos (Real.pi / M s s')) =
        a * b * (M.geometricCartanMatrix s s' / 2) := by
    simp only [geometricCartanMatrix, Matrix.of_apply]
    split_ifs <;> ring
  simp only [IsTame, h]

/-- Agreement with Mathlib: `M` is tame iff its geometric Cartan matrix is
`Matrix.PosSemidef` (Hermitian, and `0 ≤ Σ_{s,s'} e_s e_{s'} a_{ss'}` for every `e : B →₀ ℝ`);
Lusztig's form is half of that matrix.
Catalogue: rt-def-tame-coxeter-group. -/
theorem isTame_iff_posSemidef {B : Type*} (M : CoxeterMatrix B) :
    M.IsTame ↔ M.geometricCartanMatrix.PosSemidef := by
  rw [isTame_iff_geometricCartanMatrix, Matrix.PosSemidef]
  have hH : M.geometricCartanMatrix.IsHermitian := by
    ext s t
    simp only [Matrix.conjTranspose_apply, star_trivial, geometricCartanMatrix, Matrix.of_apply,
      M.symmetric t s]
  have h2 (e : B →₀ ℝ) :
      (e.sum fun s a ↦ e.sum fun s' b ↦ a * b * (M.geometricCartanMatrix s s' / 2)) =
        (e.sum fun i xi ↦ e.sum fun j xj ↦ star xi * M.geometricCartanMatrix i j * xj) *
          (1 / 2) := by
    simp only [Finsupp.sum, Finset.sum_mul, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [h2, hH, true_and]
  exact forall_congr' fun e ↦ by constructor <;> intro h <;> linarith

end CoxeterSystem.ReducedWordSanity
