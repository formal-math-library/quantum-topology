import Canon.Lemmas.Coxeter.Deligne.WeakOrder
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The complexified arrangement of a finite Coxeter group in dual coordinates

A point of the complexification of `V*` is a pair `p = (x, y)` of coordinate vectors. The action
of the group is diagonal. The pairs all of whose coordinates `(x_s, y_s)` are lexicographically
positive are a strict fundamental domain of the complement of the arrangement.

* `CoxeterMatrix.pairAct`: the diagonal action.
* `CoxeterMatrix.arrangementComplementDual`, `CoxeterMatrix.fundamentalPairs`,
  `CoxeterMatrix.chamberStar`: the complement, the fundamental domain and the open star of the
  chamber of the imaginary part.
* `CoxeterMatrix.chamberOf`: the element carrying the fundamental domain to a point.
* `CoxeterMatrix.eventually_chamberOf`: near a point the element changes by a factor whose length
  adds.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- A pair of reals is lexicographically positive. -/
def LexPos (a b : ℝ) : Prop := 0 < a ∨ a = 0 ∧ 0 < b

/-- The diagonal action on pairs of coordinate vectors of `V*`. -/
noncomputable def pairAct (w : M.Group) (p : (B → ℝ) × (B → ℝ)) : (B → ℝ) × (B → ℝ) :=
  (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2)

/-- The identity acts trivially. -/
theorem pairAct_one (p : (B → ℝ) × (B → ℝ)) : M.pairAct 1 p = p := by simp [pairAct]

/-- The diagonal action is an action. -/
theorem pairAct_mul (v w : M.Group) (p : (B → ℝ) × (B → ℝ)) :
    M.pairAct (v * w) p = M.pairAct v (M.pairAct w p) := by simp [pairAct]

/-- Acting by `w⁻¹` undoes the action of `w`. -/
theorem pairAct_inv_self (w : M.Group) (p : (B → ℝ) × (B → ℝ)) :
    M.pairAct w⁻¹ (M.pairAct w p) = p := by
  rw [← pairAct_mul, inv_mul_cancel, pairAct_one]

/-- The complement of the complexified arrangement, in coordinates of `V*`. -/
def arrangementComplementDual : Set ((B → ℝ) × (B → ℝ)) :=
  {p | ∀ w s, ¬((M.pairAct w p).1 s = 0 ∧ (M.pairAct w p).2 s = 0)}

/-- The pairs all of whose coordinates are lexicographically positive. -/
def fundamentalPairs : Set ((B → ℝ) × (B → ℝ)) := {p | ∀ s : B, LexPos (p.1 s) (p.2 s)}

/-- The pairs for which every positive root is non-zero on the real part or positive on the
imaginary part. -/
def chamberStar : Set ((B → ℝ) × (B → ℝ)) :=
  {p | ∀ w s, ¬M.toCoxeterSystem.IsLeftDescent w s →
    (M.pairAct w p).1 s ≠ 0 ∨ 0 < (M.pairAct w p).2 s}

/-- The complement is invariant. -/
theorem pairAct_mem_arrangementComplementDual (w : M.Group) {p : (B → ℝ) × (B → ℝ)}
    (hp : p ∈ M.arrangementComplementDual) : M.pairAct w p ∈ M.arrangementComplementDual :=
  fun v s => by rw [← pairAct_mul]; exact hp _ _

variable [Fintype B] [DecidableEq B]

/-- The action of `s w` at the coordinate `s` is minus that of `w`. -/
theorem pairAct_simple_mul_self (w : M.Group) (s : B) (p : (B → ℝ) × (B → ℝ)) :
    (M.pairAct (M.simple s * w) p).1 s = -(M.pairAct w p).1 s ∧
      (M.pairAct (M.simple s * w) p).2 s = -(M.pairAct w p).2 s := by
  simp only [pairAct, M.dualTitsRepresentation_apply, M.root_simple_mul_self, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, and_self]

/-- The star of the chamber lies in the complement. -/
theorem chamberStar_subset : M.chamberStar ⊆ M.arrangementComplementDual := by
  intro p hp w s h
  by_cases hd : M.toCoxeterSystem.IsLeftDescent w s
  · obtain ⟨h1, h2⟩ := M.pairAct_simple_mul_self w s p
    have := hp (M.simple s * w) s
      (M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hd)
    simp [h1, h2, h.1, h.2] at this
  · simpa [h.1, h.2] using hp w s hd

omit [DecidableEq B] in
/-- A non-negative non-zero combination of lexicographically positive pairs is positive. -/
theorem lexPos_sum {e : B → ℝ} (he : 0 ≤ e) (he' : e ≠ 0) {p : (B → ℝ) × (B → ℝ)}
    (hp : p ∈ fundamentalPairs (B := B)) :
    LexPos (∑ r, e r * p.1 r) (∑ r, e r * p.2 r) := by
  have hx : ∀ r, 0 ≤ e r * p.1 r := fun r => mul_nonneg (he r) <| by
    rcases hp r with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  rcases (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => hx r).lt_or_eq with h | h
  · exact Or.inl h
  refine Or.inr ⟨h.symm, ?_⟩
  have h0 := fun r => (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hx r).1 h.symm r
    (Finset.mem_univ r)
  have hy : ∀ r, e r ≠ 0 → 0 < e r * p.2 r := fun r hr => by
    rcases hp r with h1 | ⟨-, h2⟩
    · exact absurd (h0 r) (mul_ne_zero hr h1.ne')
    · exact mul_pos ((he r).lt_of_ne' hr) h2
  obtain ⟨r, hr⟩ := Function.ne_iff.1 he'
  refine Finset.sum_pos' (fun r' _ => ?_) ⟨r, Finset.mem_univ r, hy r hr⟩
  by_cases hr' : e r' = 0
  · simp [hr']
  · exact (hy r' hr').le

/-- A coordinate of a moved point of the fundamental domain is positive exactly in the absence
of a descent. -/
theorem lexPos_pairAct_iff {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ fundamentalPairs (B := B))
    (u : M.Group) (s : B) :
    LexPos ((M.pairAct u q).1 s) ((M.pairAct u q).2 s) ↔
      ¬M.toCoxeterSystem.IsLeftDescent u s := by
  simp only [pairAct, M.dualTitsRepresentation_apply]
  constructor
  · intro h hd
    have h' := lexPos_sum (neg_nonneg.2 (M.root_nonpos u s hd))
      (neg_ne_zero.2 (M.root_ne_zero u s)) hq
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h'
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩ <;> linarith
  · exact fun hd => lexPos_sum (M.root_nonneg u s hd) (M.root_ne_zero u s) hq

/-- The fundamental domain lies in the star of the chamber. -/
theorem fundamentalPairs_subset : fundamentalPairs (B := B) ⊆ M.chamberStar := by
  intro q hq w s hd
  rcases (M.lexPos_pairAct_iff hq w s).2 hd with h | ⟨-, h⟩
  · exact Or.inl h.ne'
  · exact Or.inr h

/-- The fundamental domain is strict: two of its points in one orbit differ by the identity. -/
theorem eq_one_of_pairAct_mem {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ fundamentalPairs (B := B))
    {u : M.Group} (hu : M.pairAct u q ∈ fundamentalPairs (B := B)) : u = 1 := by
  by_contra h
  obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one h
  exact (M.lexPos_pairAct_iff hq u s).1 (hu s) hs

variable [Finite M.Group]

/-- A vector fixed by the finite Coxeter group is zero. -/
theorem eq_zero_of_forall_titsRepresentation_eq {v : B → ℝ}
    (hv : ∀ w, M.titsRepresentation w v = v) : v = 0 := by
  have := Fintype.ofFinite M.Group
  let I : (B → ℝ) → (B → ℝ) → ℝ := fun a b =>
    ∑ w : M.Group, ∑ r, M.titsRepresentation w a r * M.titsRepresentation w b r
  have hI : ∀ (g : M.Group) a b,
      I (M.titsRepresentation g a) (M.titsRepresentation g b) = I a b := fun g a b => by
    simp only [I, ← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => by simp
  have h0 : ∀ s, I v (Pi.single s 1) = 0 := fun s => by
    have h := hI (M.simple s) v (Pi.single s 1)
    have hs : M.titsRepresentation (M.simple s) (Pi.single s 1) = -Pi.single s 1 := by
      have h' := M.root_simple_mul_self 1 s
      have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
      simpa [root, hinv] using h'
    rw [hv, hs] at h
    simp only [I, map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
    simp only [I]
    linarith
  have hvv : I v v = 0 := by
    have hlin : I v v = ∑ s, v s * I v (Pi.single s 1) := by
      have he : ∀ w r, M.titsRepresentation w v r =
          ∑ s, v s * M.titsRepresentation w (Pi.single s 1) r := fun w r => by
        conv_lhs => rw [pi_eq_sum_univ' v]
        simp [Finset.sum_apply]
      calc I v v = ∑ w : M.Group, ∑ r, ∑ s,
            v s * (M.titsRepresentation w v r * M.titsRepresentation w (Pi.single s 1) r) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun r _ => by
              nth_rw 2 [he w r]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s, ∑ w : M.Group, ∑ r,
            v s * (M.titsRepresentation w v r * M.titsRepresentation w (Pi.single s 1) r) := by
              rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
              exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ s, v s * I v (Pi.single s 1) := by simp only [I, Finset.mul_sum]
    simpa [h0] using hlin
  simp only [I] at hvv
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    Finset.sum_nonneg fun r _ => mul_self_nonneg _).1 hvv 1 (Finset.mem_univ _)
  funext r
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg _).1 h1 r
    (Finset.mem_univ _)

/-- The map `x ↦ (⟨e_s, x⟩)_s` from `V` to the coordinates of `V*`. -/
noncomputable def toDualCoords : (B → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun v := fun s => ∑ r, v r * M.geometricCartanMatrix r s
  map_add' a b := by funext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by funext s; simp [mul_assoc, Finset.mul_sum]

omit [DecidableEq B] [Finite M.Group] in
/-- The map to the dual coordinates, evaluated. -/
theorem toDualCoords_apply (v : B → ℝ) (s : B) :
    M.toDualCoords v s = ∑ r, v r * M.geometricCartanMatrix r s := rfl

omit [Finite M.Group] in
/-- The map to the dual coordinates is equivariant. -/
theorem toDualCoords_titsRepresentation (w : M.Group) (v : B → ℝ) :
    M.toDualCoords (M.titsRepresentation w v) =
      M.dualTitsRepresentation w (M.toDualCoords v) := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    rw [M.toCoxeterSystem_simple, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← ih]
    funext r
    rw [M.dualTitsRepresentation_simple_apply']
    simp only [toDualCoords_apply, M.titsRepresentation_simple_apply' i, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [M.geometricCartanMatrix_comm r i]
    ring

/-- For a finite Coxeter group the map to the dual coordinates is injective. -/
theorem toDualCoords_injective : Function.Injective M.toDualCoords := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine M.eq_zero_of_forall_titsRepresentation_eq fun w => ?_
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    rw [map_mul, Module.End.mul_apply, ih, M.toCoxeterSystem_simple]
    funext r
    have h := congrFun hv i
    rw [M.toDualCoords_apply] at h
    simp [M.titsRepresentation_simple_apply' i, h]

/-- Every point of the complement is moved into the fundamental domain. -/
theorem exists_pairAct_mem_fundamentalPairs {p : (B → ℝ) × (B → ℝ)}
    (hp : p ∈ M.arrangementComplementDual) :
    ∃ u : M.Group, M.pairAct u⁻¹ p ∈ fundamentalPairs (B := B) := by
  obtain ⟨a, ha⟩ :=
    LinearMap.injective_iff_surjective.1 M.toDualCoords_injective (fun _ => (1 : ℝ))
  let φ : (B → ℝ) → ℝ := fun f => ∑ r, a r * f r
  let Φ : M.Group → ℝ ×ₗ ℝ := fun w => toLex (φ (M.pairAct w p).1, φ (M.pairAct w p).2)
  obtain ⟨w, hw⟩ := Finite.exists_max Φ
  refine ⟨w⁻¹, ?_⟩
  rw [inv_inv]
  intro s
  have hmove : ∀ f : B → ℝ, φ (M.dualTitsRepresentation (M.simple s) f) = φ f - f s := by
    intro f
    have h1 := congrFun ha s
    rw [M.toDualCoords_apply] at h1
    calc φ (M.dualTitsRepresentation (M.simple s) f)
        = φ f - f s * ∑ r, a r * M.geometricCartanMatrix r s := by
          simp only [φ, M.dualTitsRepresentation_simple_apply' s, mul_sub,
            Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = φ f - f s := by rw [h1, mul_one]
  have h := hw (M.simple s * w)
  simp only [Φ, M.pairAct_mul, Prod.Lex.le_iff, ofLex_toLex] at h
  simp only [pairAct] at h
  rw [hmove, hmove] at h
  have hne := hp w s
  simp only [pairAct] at hne ⊢
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by linarith)
  · have hx : M.dualTitsRepresentation w p.1 s = 0 := by linarith
    refine Or.inr ⟨hx, lt_of_le_of_ne (by linarith) fun hy => hne ⟨hx, hy.symm⟩⟩

open Classical in
/-- The element `u` for which `u⁻¹ p` lies in the fundamental domain (the identity off the
complement). -/
noncomputable def chamberOf (p : (B → ℝ) × (B → ℝ)) : M.Group :=
  if h : p ∈ M.arrangementComplementDual then (M.exists_pairAct_mem_fundamentalPairs h).choose
  else 1

/-- The defining property of `chamberOf`. -/
theorem pairAct_chamberOf_mem {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.arrangementComplementDual) :
    M.pairAct (M.chamberOf p)⁻¹ p ∈ fundamentalPairs (B := B) := by
  rw [chamberOf, dif_pos hp]
  exact (M.exists_pairAct_mem_fundamentalPairs hp).choose_spec

/-- Only one element moves a point into the fundamental domain. -/
theorem chamberOf_eq {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.arrangementComplementDual)
    {u : M.Group} (hu : M.pairAct u⁻¹ p ∈ fundamentalPairs (B := B)) : M.chamberOf p = u := by
  have h : M.pairAct (u⁻¹ * M.chamberOf p) (M.pairAct (M.chamberOf p)⁻¹ p) = M.pairAct u⁻¹ p := by
    rw [← pairAct_mul, mul_assoc, mul_inv_cancel, mul_one]
  exact (inv_mul_eq_one.1
    (M.eq_one_of_pairAct_mem (M.pairAct_chamberOf_mem hp) (h ▸ hu))).symm

/-- The element of a translate. -/
theorem chamberOf_pairAct {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.arrangementComplementDual)
    (w : M.Group) : M.chamberOf (M.pairAct w p) = w * M.chamberOf p :=
  M.chamberOf_eq (M.pairAct_mem_arrangementComplementDual w hp) <| by
    rw [mul_inv_rev, pairAct_mul, pairAct_inv_self]
    exact M.pairAct_chamberOf_mem hp

/-- The action on the complement is free. -/
theorem eq_one_of_pairAct_eq {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.arrangementComplementDual)
    {w : M.Group} (h : M.pairAct w p = p) : w = 1 := by
  have h' := M.chamberOf_pairAct hp w
  rw [h] at h'
  exact mul_eq_right.1 h'.symm

/-- Sign of a coordinate in terms of the element. -/
theorem lexPos_iff_chamberOf {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.arrangementComplementDual)
    (s : B) : LexPos (p.1 s) (p.2 s) ↔ ¬M.toCoxeterSystem.IsLeftDescent (M.chamberOf p) s := by
  have h := M.lexPos_pairAct_iff (M.pairAct_chamberOf_mem hp) (M.chamberOf p) s
  rwa [← pairAct_mul, mul_inv_cancel, pairAct_one] at h

/-- In the star of the chamber the element of a point is shortest among those adjacent to its
real part. -/
theorem not_isRightDescent_chamberOf {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.chamberStar) {s : B}
    (hs : (M.pairAct (M.chamberOf p)⁻¹ p).1 s = 0) :
    ¬M.toCoxeterSystem.IsRightDescent (M.chamberOf p) s := by
  intro hd
  rw [← M.toCoxeterSystem.isLeftDescent_inv_iff] at hd
  have h := hp (M.simple s * (M.chamberOf p)⁻¹) s
    (M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hd)
  obtain ⟨h1, h2⟩ := M.pairAct_simple_mul_self (M.chamberOf p)⁻¹ s p
  rw [h1, h2, hs, neg_zero] at h
  rcases M.pairAct_chamberOf_mem (M.chamberStar_subset hp) s with h' | ⟨-, h'⟩
  · exact h'.ne' hs
  · rcases h with h | h
    · exact h rfl
    · linarith

omit [Finite M.Group] in
/-- A word in `J` moves a basis vector only in the coordinates of `J` and its own. -/
theorem root_wordProd_apply_eq_zero {J : Set B} {ω : List B} (hω : ∀ a ∈ ω, a ∈ J) (s : B)
    {r : B} (hr : r ∉ J) (hrs : r ≠ s) : M.root (M.toCoxeterSystem.wordProd ω)⁻¹ s r = 0 := by
  rw [root, inv_inv]
  induction ω with
  | nil => simp [hrs]
  | cons a ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Module.End.mul_apply, M.toCoxeterSystem_simple,
      M.titsRepresentation_simple_apply' a]
    have hra : r ≠ a := fun h => hr (h ▸ hω a (List.mem_cons_self ..))
    rw [if_neg hra, sub_zero]
    exact ih fun b hb => hω b (List.mem_cons_of_mem _ hb)

omit [Finite M.Group] in
/-- The lengths add in `u v` when `v` is a reduced word in `J` and `u` has no right descent in
`J`. -/
theorem length_mul_wordProd {u : M.Group} {J : Set B}
    (hu : ∀ s ∈ J, ¬M.toCoxeterSystem.IsRightDescent u s) (ω : List B) (hω : ∀ a ∈ ω, a ∈ J)
    (hred : M.toCoxeterSystem.IsReduced ω) :
    M.toCoxeterSystem.length (u * M.toCoxeterSystem.wordProd ω) =
      M.toCoxeterSystem.length u + ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω s ih =>
    have hω' : ∀ a ∈ ω, a ∈ J := fun a ha => hω a (List.mem_append_left _ ha)
    have hs : s ∈ J := hω s (by simp)
    have hred' : M.toCoxeterSystem.IsReduced ω := by simpa using hred.take ω.length
    have ih' := ih hω' hred'
    have hdesc : ¬M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd ω) s := by
      intro h
      have h1 := M.toCoxeterSystem.isRightDescent_iff.1 h
      have h2 : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) = ω.length := hred'
      have h3 : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (ω ++ [s])) =
          (ω ++ [s]).length := hred
      rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
        List.length_append, List.length_singleton] at h3
      omega
    have hroot := M.root_nonneg _ s (mt M.toCoxeterSystem.isLeftDescent_inv_iff.1 hdesc)
    have hnn : 0 ≤ M.root ((u * M.toCoxeterSystem.wordProd ω))⁻¹ s := by
      rw [mul_inv_rev, M.root_mul, inv_inv,
        ← Finset.univ_sum_single (M.root (M.toCoxeterSystem.wordProd ω)⁻¹ s), map_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      rw [← mul_one (M.root _ s r), ← smul_eq_mul, Pi.single_smul, map_smul]
      by_cases hrJ : r ∈ J
      · refine smul_nonneg (hroot r) ?_
        have := M.root_nonneg _ r (mt M.toCoxeterSystem.isLeftDescent_inv_iff.1 (hu r hrJ))
        rwa [root, inv_inv] at this
      · rw [M.root_wordProd_apply_eq_zero hω' s hrJ (fun h => hrJ (h ▸ hs)), zero_smul]
    have hnd : ¬M.toCoxeterSystem.IsRightDescent (u * M.toCoxeterSystem.wordProd ω) s := fun h =>
      M.root_ne_zero _ _ (le_antisymm
        (M.root_nonpos _ s (M.toCoxeterSystem.isLeftDescent_inv_iff.2 h)) hnn)
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← mul_assoc,
      M.toCoxeterSystem.not_isRightDescent_iff.1 hnd, ih', List.length_append,
      List.length_singleton]
    omega

omit [DecidableEq B] [Finite M.Group] in
/-- The action is continuous. -/
theorem continuous_pairAct (w : M.Group) : Continuous (M.pairAct w) :=
  ((M.dualTitsRepresentation w).continuous_of_finiteDimensional.comp continuous_fst).prodMk
    ((M.dualTitsRepresentation w).continuous_of_finiteDimensional.comp continuous_snd)

omit [DecidableEq B] in
/-- The star of the chamber is open. -/
theorem isOpen_chamberStar : IsOpen M.chamberStar := by
  have h : M.chamberStar = ⋂ (w : M.Group) (s : B), {p | ¬M.toCoxeterSystem.IsLeftDescent w s →
      (M.pairAct w p).1 s ≠ 0 ∨ 0 < (M.pairAct w p).2 s} := by
    ext p; simp [chamberStar]
  rw [h]
  refine isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun s => ?_
  by_cases hd : M.toCoxeterSystem.IsLeftDescent w s
  · simp [hd]
  · simp only [hd, not_false_eq_true, forall_const, Set.ofPred_or]
    exact (isOpen_ne_fun ((continuous_apply s).comp
        (continuous_fst.comp (M.continuous_pairAct w))) continuous_const).union
      (isOpen_lt continuous_const ((continuous_apply s).comp
        (continuous_snd.comp (M.continuous_pairAct w))))

open Filter Topology in
/-- Near a point of the fundamental domain the elements are products of reduced words in the
indices whose real coordinate vanishes. -/
theorem eventually_exists_word {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ fundamentalPairs (B := B)) :
    ∀ᶠ q' in 𝓝 q, q' ∈ M.arrangementComplementDual →
      ∃ ω : List B, (∀ a ∈ ω, q.1 a = 0) ∧ M.toCoxeterSystem.IsReduced ω ∧
        M.chamberOf q' = M.toCoxeterSystem.wordProd ω := by
  have hev : ∀ᶠ q' in 𝓝 q, ∀ w : M.Group, M.dualTitsRepresentation w q.1 = q.1 →
      ∀ s, q.1 s ≠ 0 → 0 < (M.pairAct w q').1 s := by
    refine eventually_all.2 fun w => ?_
    by_cases hw : M.dualTitsRepresentation w q.1 = q.1
    swap
    · simp [hw]
    refine ((eventually_all.2 fun s => ?_ :
      ∀ᶠ q' in 𝓝 q, ∀ s, q.1 s ≠ 0 → 0 < (M.pairAct w q').1 s)).mono fun q' h _ => h
    by_cases hs : q.1 s = 0
    · simp [hs]
    have hpos : 0 < (M.pairAct w q).1 s := by
      rw [pairAct, hw]
      rcases hq s with h | ⟨h, -⟩
      · exact h
      · exact absurd h hs
    exact (((continuous_apply s).comp (continuous_fst.comp (M.continuous_pairAct w))).continuousAt
      |>.eventually (lt_mem_nhds hpos)).mono fun q' h _ => h
  refine hev.mono fun q' h hq' => ?_
  suffices H : ∀ (n : ℕ) (g : M.Group), M.dualTitsRepresentation g q.1 = q.1 →
      M.toCoxeterSystem.length (M.chamberOf (M.pairAct g q')) = n →
      ∃ ω : List B, (∀ a ∈ ω, q.1 a = 0) ∧ ω.length = n ∧
        M.chamberOf (M.pairAct g q') = M.toCoxeterSystem.wordProd ω by
    obtain ⟨ω, h1, h2, h3⟩ := H _ 1 (by simp) rfl
    rw [pairAct_one] at h2 h3
    exact ⟨ω, h1, by rw [CoxeterSystem.IsReduced, ← h3, h2], h3⟩
  intro n
  induction n with
  | zero =>
    intro g _ hn
    exact ⟨[], by simp, rfl, by simpa using M.toCoxeterSystem.length_eq_zero_iff.1 hn⟩
  | succ n ih =>
    intro g hg hn
    have hmem := M.pairAct_mem_arrangementComplementDual g hq'
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one
      (w := M.chamberOf (M.pairAct g q')) (by intro h1; simp [h1] at hn)
    have hJ : q.1 s = 0 := by
      by_contra hne
      exact (M.lexPos_iff_chamberOf hmem s).1 (Or.inl (h g hg s hne)) hs
    have hfix : M.dualTitsRepresentation (M.simple s * g) q.1 = q.1 := by
      rw [map_mul, Module.End.mul_apply, hg]
      funext r
      simp [M.dualTitsRepresentation_simple_apply' s, hJ]
    have hch : M.chamberOf (M.pairAct (M.simple s * g) q') =
        M.simple s * M.chamberOf (M.pairAct g q') := by
      rw [pairAct_mul, M.chamberOf_pairAct hmem]
    obtain ⟨ω, h1, h2, h3⟩ := ih (M.simple s * g) hfix (by
      rw [hch, ← M.toCoxeterSystem_simple]
      have := M.toCoxeterSystem.isLeftDescent_iff.1 hs
      omega)
    refine ⟨s :: ω, by simpa [hJ] using h1, by simp [h2], ?_⟩
    rw [CoxeterSystem.wordProd_cons, ← h3, hch, ← M.toCoxeterSystem_simple,
      M.toCoxeterSystem.simple_mul_simple_cancel_left]

open Filter Topology in
/-- Near a point of the star of the chamber the element changes by a right factor whose length
adds, for the point and for each of its translates in the star. -/
theorem eventually_chamberOf {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.chamberStar) :
    ∀ᶠ p' in 𝓝 p, p' ∈ M.arrangementComplementDual →
      ∃ v, M.chamberOf p' = M.chamberOf p * v ∧
        ∀ w, M.pairAct w p ∈ M.chamberStar →
          M.toCoxeterSystem.length (w * M.chamberOf p * v) =
            M.toCoxeterSystem.length (w * M.chamberOf p) + M.toCoxeterSystem.length v := by
  set u := M.chamberOf p with hu
  have hq := M.pairAct_chamberOf_mem (M.chamberStar_subset hp)
  refine ((M.continuous_pairAct u⁻¹).continuousAt.eventually (M.eventually_exists_word hq)).mono
    fun p' h hp' => ?_
  have hmem := M.pairAct_mem_arrangementComplementDual u⁻¹ hp'
  obtain ⟨ω, hω, hred, hv⟩ := h hmem
  rw [M.chamberOf_pairAct hp'] at hv
  refine ⟨_, eq_mul_of_inv_mul_eq hv, fun w hw => ?_⟩
  have hw' : M.chamberOf (M.pairAct w p) = w * u := M.chamberOf_pairAct (M.chamberStar_subset hp) w
  rw [M.length_mul_wordProd (J := {a | (M.pairAct u⁻¹ p).1 a = 0}) (fun s hs => ?_) ω hω hred,
    hred.eq]
  rw [← hw']
  refine M.not_isRightDescent_chamberOf hw ?_
  rw [hw', mul_inv_rev, pairAct_mul, pairAct_inv_self]
  exact hs

end CoxeterMatrix
