/-
The linking matrix of a star of chains: its signature and its determinant.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.ChainSign
import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Inertia.Reindex
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The star of chains

Numbering the vertices of a star by the centre and the pairs of a leg and a place on it, the
linking matrix is the diagonal of the weights plus the incidence of each vertex with its parent.
Completing the squares from the ends of the chains makes it congruent to the diagonal of the
quotients of successive continuants, with minus the sum of the `Q / P` at the centre.  So it has
the signature `∑ chainSign` less the sign of that sum, and the determinant
`-(∑ Q / P) ∏ P`.

## Main results

* `ChernSimons.signature_seifertStar`, `ChernSimons.det_linkingMatrix_seifertStar`
* `ChernSimons.linkingMatrix_seifertStar_mulVec`: the equations of the linking matrix.
* `ChernSimons.degree_seifertStar`: the degrees.
-/

noncomputable section

open Finset Matrix
open Canon (chainMatrix)
open WRT (chainSign chainMatrix_cons)

namespace ChernSimons

/-- The first column of the matrix of a chain is its pair. -/
theorem chainPair_eq_chainMatrix : ∀ a : List ℤ,
    Plumbing.chainPair a = (chainMatrix a 0 0, chainMatrix a 1 0)
  | [] => by simp [Plumbing.chainPair, chainMatrix]
  | c :: cs => by
    obtain ⟨h₁, h₂, -, -⟩ := chainMatrix_cons c cs
    rw [Plumbing.chainPair, chainPair_eq_chainMatrix cs, h₁, h₂]

variable {n : ℕ} (a : Fin n → List ℤ)

/-- The vertices of a star, by leg and place. -/
abbrev StarVertex : Type := Fin 1 ⊕ Σ j, Fin (a j).length

/-- The numbering of the vertices. -/
def starVertex : StarVertex a ≃ Fin (1 + ∑ j, (a j).length) :=
  ((Equiv.refl _).sumCongr finSigmaFinEquiv).trans finSumFinEquiv

/-- The neighbour on the side of the centre. -/
def starParent (s : Σ j, Fin (a j).length) : StarVertex a :=
  if (s.2 : ℕ) = 0 then .inl 0 else .inr ⟨s.1, ⟨(s.2 : ℕ) - 1, by omega⟩⟩

/-- The centre is at `(0, 0)`. -/
theorem starPosition_inl (x : Fin 1) : starPosition a (starVertex a (.inl x)) = (0, 0) := by
  simp [starPosition, starVertex]

/-- The place of a vertex of a leg. -/
theorem starPosition_inr (s : Σ j, Fin (a j).length) :
    starPosition a (starVertex a (.inr s)) = ((s.1 : ℕ) + 1, (s.2 : ℕ) + 1) := by
  simp only [starPosition, starVertex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply]
  exact Prod.ext rfl (congrArg (fun t : Σ j, Fin (a j).length => (t.2 : ℕ) + 1)
    (finSigmaFinEquiv.symm_apply_apply s))

variable {p q : Fin n → ℤ} (hch : ∀ j, IsSurgeryChain (p j) (q j) (a j))

/-- The weight of the centre. -/
theorem weight_inl (x : Fin 1) : (seifertStar 0 hch).weight (starVertex a (.inl x)) = 0 := by
  simp [seifertStar, starVertex]

/-- The weight of a vertex of a leg. -/
theorem weight_inr (s : Σ j, Fin (a j).length) :
    (seifertStar 0 hch).weight (starVertex a (.inr s)) = (a s.1).get s.2 := by
  simp only [seifertStar, starVertex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.symm_apply_apply]
  exact congrArg (fun t : Σ j, Fin (a j).length => (a t.1).get t.2)
    (finSigmaFinEquiv.symm_apply_apply s)

/-- A parent comes before its child. -/
theorem starVertex_parent_lt (s : Σ j, Fin (a j).length) :
    starVertex a (starParent a s) < starVertex a (.inr s) := by
  obtain ⟨j, i⟩ := s
  rw [Fin.lt_def]
  unfold starParent
  split_ifs with h
  · simp [starVertex]
  · simp [starVertex, finSigmaFinEquiv_apply] at h ⊢
    omega

/-- No vertex is its own parent. -/
theorem starParent_ne (s : Σ j, Fin (a j).length) : starParent a s ≠ .inr s := fun h =>
  (starVertex_parent_lt a s).ne (congrArg (starVertex a) h)

/-- Two vertices are joined when one is the parent of the other. -/
theorem adj_seifertStar (x y : StarVertex a) :
    (seifertStar 0 hch).graph.Adj (starVertex a x) (starVertex a y) ↔
      (∃ s, y = .inr s ∧ starParent a s = x) ∨ (∃ s, x = .inr s ∧ starParent a s = y) := by
  have hr : ∀ x y : StarVertex a,
      ((starPosition a (starVertex a y)).2 = (starPosition a (starVertex a x)).2 + 1 ∧
        ((starPosition a (starVertex a x)).2 = 0 ∨
          (starPosition a (starVertex a x)).1 = (starPosition a (starVertex a y)).1)) ↔
        ∃ s, y = .inr s ∧ starParent a s = x := by
    rintro (x | ⟨j, i⟩) (y | ⟨j', i'⟩) <;>
      simp only [starPosition_inl, starPosition_inr]
    · simp
    · constructor
      · rintro ⟨h, -⟩
        refine ⟨⟨j', i'⟩, rfl, ?_⟩
        rw [starParent, if_pos (show (i' : ℕ) = 0 by omega), Subsingleton.elim x 0]
      · rintro ⟨s, hs, hp⟩
        obtain rfl := Sum.inr.inj hs.symm
        unfold starParent at hp
        split_ifs at hp with h
        simpa using h
    · simp
    · constructor
      · rintro ⟨h, h'⟩
        obtain rfl : j = j' := Fin.ext (by omega)
        refine ⟨⟨j, i'⟩, rfl, ?_⟩
        rw [starParent, if_neg (show (i' : ℕ) ≠ 0 by omega)]
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      · rintro ⟨s, hs, hp⟩
        obtain rfl := Sum.inr.inj hs.symm
        unfold starParent at hp
        split_ifs at hp with h
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj hp)
        dsimp only at h1 h2
        subst h1
        have := congrArg Fin.val (eq_of_heq h2)
        dsimp only at this h
        exact ⟨by omega, Or.inr rfl⟩
  change starVertex a x ≠ starVertex a y ∧ (_ ∨ _) ↔ _
  beta_reduce
  rw [hr, hr, and_iff_right_iff_imp]
  rintro (⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
  · exact (starVertex_parent_lt a s).ne
  · exact (starVertex_parent_lt a s).ne'

/-- The incidence of a vertex with its children. -/
def starIncidence {R : Type*} [Zero R] [One R] : Matrix (StarVertex a) (StarVertex a) R :=
  Matrix.of fun u v => match v with
    | .inl _ => 0
    | .inr s => if u = starParent a s then 1 else 0

/-- The weights on the vertices. -/
def starWeight : StarVertex a → ℤ
  | .inl _ => 0
  | .inr s => (a s.1).get s.2

/-- The weights on the vertices are those of the graph. -/
theorem weight_starVertex (u : StarVertex a) :
    (seifertStar 0 hch).weight (starVertex a u) = starWeight a u := by
  rcases u with x | s
  · exact weight_inl a hch x
  · exact weight_inr a hch s

/-- The linking matrix is the weights and the incidence. -/
theorem linkingMatrix_seifertStar_eq :
    (seifertStar 0 hch).linkingMatrix.submatrix (starVertex a) (starVertex a) =
      diagonal (starWeight a) + starIncidence a + (starIncidence a)ᵀ := by
  classical
  ext u v
  simp only [submatrix_apply, Plumbing.Graph.linkingMatrix, of_apply,
    (starVertex a).injective.eq_iff, adj_seifertStar, Matrix.add_apply, transpose_apply]
  by_cases h : u = v
  · subst h
    rw [if_pos rfl, diagonal_apply_eq]
    rcases u with u | s
    · simp [weight_starVertex, starWeight, starIncidence]
    · simp [weight_starVertex, starWeight, starIncidence, (starParent_ne a s).symm]
  · rw [if_neg h, diagonal_apply_ne _ h]
    rcases u with u | s <;> rcases v with v | t
    · simp [starIncidence]
    · simp [starIncidence, eq_comm]
    · simp [starIncidence, eq_comm]
    · by_cases h1 : starParent a t = .inr s <;> by_cases h2 : starParent a s = .inr t
      · exact absurd ((starVertex_parent_lt a t).trans_eq' (by rw [h1]))
          (fun h' => (starVertex_parent_lt a s).asymm (by rw [h2]; exact h'))
      all_goals simp [starIncidence, h1, h2, eq_comm]

/-- A sum over the children of a vertex: the first vertices of the legs at the centre, the next
vertex on its leg elsewhere. -/
theorem sum_children {M : Type*} [AddCommMonoid M] (f : (Σ j, Fin (a j).length) → M)
    (u : StarVertex a) :
    (∑ s, if u = starParent a s then f s else 0) = match u with
      | .inl _ => ∑ j, if h : 0 < (a j).length then f ⟨j, ⟨0, h⟩⟩ else 0
      | .inr t => if h : (t.2 : ℕ) + 1 < (a t.1).length then f ⟨t.1, ⟨(t.2 : ℕ) + 1, h⟩⟩ else 0 := by
  rcases u with u | ⟨j, i⟩
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨0, h⟩ fun i hi => if_neg fun hp => hi (Fin.ext ?_), if_pos]
      · simp [starParent, Subsingleton.elim u 0]
      · unfold starParent at hp
        split_ifs at hp with h'
        exact h'
    · exact Fintype.sum_eq_zero _ fun i => absurd i.isLt (by omega)
  · dsimp only
    have key : ∀ s, (Sum.inr ⟨j, i⟩ : StarVertex a) = starParent a s →
        ∃ h : (i : ℕ) + 1 < (a j).length, s = ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ := by
      rintro ⟨j', i'⟩ hp
      unfold starParent at hp
      split_ifs at hp with h'
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj hp)
      dsimp only at h1 h2
      subst h1
      have := congrArg Fin.val (eq_of_heq h2)
      dsimp only at this h'
      refine ⟨by have := i'.isLt; omega, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (show (i' : ℕ) = (i : ℕ) + 1 by omega)))
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨j, ⟨(i : ℕ) + 1, h⟩⟩ fun s hs => if_neg fun hp =>
        hs (key s hp).2, if_pos]
      simp [starParent]
    · exact Fintype.sum_eq_zero _ fun s => if_neg fun hp => h (key s hp).1

/-- The equations of the linking matrix. -/
theorem linkingMatrix_seifertStar_mulVec (x : Fin (1 + ∑ j, (a j).length) → ℤ)
    (u : StarVertex a) :
    (seifertStar 0 hch).linkingMatrix.mulVec x (starVertex a u) =
      starWeight a u * x (starVertex a u) +
        (match u with
          | .inl _ => 0
          | .inr s => x (starVertex a (starParent a s))) +
        ∑ s, if u = starParent a s then x (starVertex a (.inr s)) else 0 := by
  have h : (seifertStar 0 hch).linkingMatrix.mulVec x (starVertex a u) =
      ((seifertStar 0 hch).linkingMatrix.submatrix (starVertex a) (starVertex a)).mulVec
        (x ∘ starVertex a) u := by
    rw [submatrix_mulVec_equiv]
    simp [Function.comp_assoc]
  rw [h, linkingMatrix_seifertStar_eq, add_mulVec, add_mulVec]
  simp only [Pi.add_apply, mulVec_diagonal, Function.comp_apply]
  rw [add_assoc, add_assoc, add_comm ((starIncidence a).mulVec _ u)]
  congr 2
  · rcases u with u | s
    · simp [mulVec, dotProduct, starIncidence]
    · simp [mulVec, dotProduct, starIncidence]
  · simp [mulVec, dotProduct, starIncidence, Fintype.sum_sum_type]

/-- The number of neighbours: the legs at the centre, one or two on a leg. -/
theorem degree_seifertStar (hne : ∀ j, a j ≠ []) (u : StarVertex a) :
    (seifertStar 0 hch).degree (starVertex a u) = match u with
      | .inl _ => n
      | .inr s => if (s.2 : ℕ) + 1 < (a s.1).length then 2 else 1 := by
  classical
  have hset : (seifertStar 0 hch).graph.neighborSet (starVertex a u) =
      starVertex a '' {v | (∃ s, v = .inr s ∧ starParent a s = u) ∨
        (∃ s, u = .inr s ∧ starParent a s = v)} := by
    ext w
    obtain ⟨v, rfl⟩ := (starVertex a).surjective w
    rw [SimpleGraph.mem_neighborSet, adj_seifertStar, (starVertex a).injective.mem_set_image,
      Set.mem_ofPred_eq]
  rw [Plumbing.Graph.degree, hset, Set.ncard_image_of_injective _ (starVertex a).injective]
  have hpar : ∀ v : StarVertex a, (∃ s, v = .inr s ∧ starParent a s = u) ↔
      ∃ s ∈ univ.filter (fun s => u = starParent a s), Sum.inr s = v := fun v => by
    simp [eq_comm, and_comm]
  have hcard := sum_children a (fun _ => 1) u
  rw [← sum_filter, ← card_eq_sum_ones] at hcard
  rcases u with u | t
  · have : {v : StarVertex a | (∃ s, v = .inr s ∧ starParent a s = .inl u) ∨
        (∃ s, (Sum.inl u : StarVertex a) = .inr s ∧ starParent a s = v)} =
        Sum.inr '' (univ.filter fun s => (Sum.inl u : StarVertex a) = starParent a s : Finset _) := by
      ext v
      simp [hpar]
    rw [this, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, hcard]
    simp [List.length_pos_iff.2 (hne _)]
  · have : {v : StarVertex a | (∃ s, v = .inr s ∧ starParent a s = .inr t) ∨
        (∃ s, (Sum.inr t : StarVertex a) = .inr s ∧ starParent a s = v)} =
        insert (starParent a t) (Sum.inr ''
          (univ.filter fun s => (Sum.inr t : StarVertex a) = starParent a s : Finset _)) := by
      ext v
      simp [hpar, eq_comm, or_comm]
    rw [this, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_coe_finset, hcard]
    · dsimp only
      split_ifs <;> rfl
    · rintro ⟨s, hs, he⟩
      have h1 := congrArg (starVertex a) (mem_filter.1 hs).2
      have h2 := starVertex_parent_lt a t
      have h3 := starVertex_parent_lt a s
      rw [← he] at h2
      rw [← h1] at h3
      exact h2.asymm h3

/-- The quotient of successive continuants at a vertex of a leg, minus `∑ Q / P` at the centre. -/
def starPivot : StarVertex a → ℝ
  | .inl _ => -∑ j, (chainMatrix (a j) 1 0 : ℝ) / chainMatrix (a j) 0 0
  | .inr s => (chainMatrix ((a s.1).drop s.2) 0 0 : ℝ) /
      chainMatrix ((a s.1).drop ((s.2 : ℕ) + 1)) 0 0

variable (hcs : ∀ j t, t <:+ a j → chainMatrix t 0 0 ≠ 0)
include hcs

/-- No inner tail of a chain has a vanishing continuant. -/
theorem chainMatrix_drop_ne_zero (j : Fin n) (i : ℕ) :
    (chainMatrix ((a j).drop i) 0 0 : ℝ) ≠ 0 :=
  Int.cast_ne_zero.2 (hcs j _ (List.drop_suffix i _))

/-- The pivots of the legs do not vanish. -/
theorem starPivot_inr_ne_zero (s : Σ j, Fin (a j).length) : starPivot a (.inr s) ≠ 0 :=
  div_ne_zero (chainMatrix_drop_ne_zero a hcs _ _) (chainMatrix_drop_ne_zero a hcs _ _)

/-- The inverses of the pivots of the children complete the weight. -/
theorem starPivot_add_children (u : StarVertex a) :
    starPivot a u + ∑ s, (if u = starParent a s then (starPivot a (.inr s))⁻¹ else 0) =
      starWeight a u := by
  have hq : ∀ j i, (if h : i < (a j).length then (starPivot a (.inr ⟨j, ⟨i, h⟩⟩))⁻¹ else 0) =
      (chainMatrix ((a j).drop i) 1 0 : ℝ) / chainMatrix ((a j).drop i) 0 0 := by
    intro j i
    split_ifs with h
    · rw [starPivot, inv_div]
      conv_rhs => rw [List.drop_eq_getElem_cons h, (chainMatrix_cons _ _).2.1,
        ← List.drop_eq_getElem_cons h]
    · simp [List.drop_eq_nil_of_le (not_lt.1 h), chainMatrix]
  rw [sum_children a (fun s => (starPivot a (.inr s))⁻¹) u]
  rcases u with u | ⟨j, i⟩
  · dsimp only
    rw [sum_congr rfl fun j _ => hq j 0]
    simp [starPivot, starWeight]
  · dsimp only
    rw [hq j ((i : ℕ) + 1), starPivot, starWeight, ← add_div,
      div_eq_iff (chainMatrix_drop_ne_zero a hcs _ _), List.drop_eq_getElem_cons i.isLt,
      (chainMatrix_cons _ _).1]
    push_cast
    simp

/-- **The squares completed.** -/
theorem linkingMatrix_seifertStar_congr :
    let F : Matrix (StarVertex a) (StarVertex a) ℝ :=
      diagonal (fun v => (starPivot a v)⁻¹) * (starIncidence a)ᵀ
    ((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).submatrix (starVertex a)
      (starVertex a) = (1 + F)ᵀ * diagonal (starPivot a) * (1 + F) := by
  intro F
  have hDF : diagonal (starPivot a) * F = (starIncidence a)ᵀ := by
    ext v u
    simp only [F, diagonal_mul]
    rcases v with v | s
    · simp [starIncidence]
    · rw [mul_inv_cancel_left₀ (starPivot_inr_ne_zero a hcs s)]
  have hFD : Fᵀ * diagonal (starPivot a) = starIncidence a := by
    have h := congrArg transpose hDF
    rwa [transpose_mul, diagonal_transpose, transpose_transpose] at h
  have hFF : starIncidence a * F = diagonal (fun u =>
      ∑ s, if u = starParent a s then (starPivot a (.inr s))⁻¹ else 0) := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [F, diagonal_mul, transpose_apply, starIncidence, of_apply, zero_mul,
      sum_const_zero, zero_add]
    by_cases h : u = v
    · subst h
      rw [diagonal_apply_eq]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    · rw [diagonal_apply_ne _ h]
      refine sum_eq_zero fun s _ => ?_
      split_ifs with h1 h2 <;> simp_all
  rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, hFD, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, hDF, hFF]
  ext u v
  have h := congrFun (congrFun (linkingMatrix_seifertStar_eq a hch) u) v
  simp only [submatrix_apply, map_apply, Matrix.add_apply, transpose_apply] at h ⊢
  rw [h]
  push_cast
  have hi : ∀ x y, ((starIncidence a x y : ℤ) : ℝ) = starIncidence a x y := fun x y => by
    simp only [starIncidence, of_apply]
    rcases y with y | s
    · simp
    · dsimp only; split_ifs <;> simp
  rw [hi, hi]
  by_cases huv : u = v
  · subst huv
    simp only [diagonal_apply_eq, ← starPivot_add_children a hcs u]
    ring
  · simp [diagonal_apply_ne _ huv]

omit hcs in
/-- The change of variables is unitriangular. -/
theorem det_one_add_starShift :
    (1 + diagonal (fun v => (starPivot a v)⁻¹) * (starIncidence a)ᵀ :
      Matrix (StarVertex a) (StarVertex a) ℝ).det = 1 := by
  rw [← det_submatrix_equiv_self (starVertex a).symm, det_of_isLowerTriangular]
  · refine prod_eq_one fun v _ => ?_
    obtain ⟨u, rfl⟩ := (starVertex a).surjective v
    rw [submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, one_apply_eq, diagonal_mul]
    rcases u with u | s
    · simp [starIncidence]
    · simp [starIncidence, (starParent_ne a s).symm]
  · intro v w hvw
    obtain ⟨x, rfl⟩ := (starVertex a).surjective v
    obtain ⟨y, rfl⟩ := (starVertex a).surjective w
    simp only [OrderDual.toDual_lt_toDual] at hvw
    rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.add_apply,
      one_apply_ne fun h => hvw.ne (by rw [h]), diagonal_mul]
    rcases x with x | s
    · simp [starIncidence]
    · simp only [transpose_apply, starIncidence, of_apply]
      rw [if_neg, mul_zero, add_zero]
      rintro rfl
      exact hvw.asymm (starVertex_parent_lt a s)

omit hcs in
/-- The signs of the pivots of a chain add up to its sign, and their product is its continuant. -/
theorem sum_sign_pivot : ∀ cs : List ℤ, (∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0) →
    (∑ i : Fin cs.length, (SignType.sign ((chainMatrix (cs.drop i) 0 0 : ℝ) /
        chainMatrix (cs.drop ((i : ℕ) + 1)) 0 0) : ℤ)) = chainSign cs ∧
      ∏ i : Fin cs.length, ((chainMatrix (cs.drop i) 0 0 : ℝ) /
        chainMatrix (cs.drop ((i : ℕ) + 1)) 0 0) = chainMatrix cs 0 0
  | [], _ => by simp [chainSign, chainMatrix]
  | c :: cs, h => by
    have h' : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0 := fun t ht =>
      h t (ht.trans (List.suffix_cons c cs))
    obtain ⟨hs, hp⟩ := sum_sign_pivot cs h'
    constructor
    · refine (Fin.sum_univ_succ (n := cs.length) _).trans ?_
      simp only [Fin.val_succ, Fin.val_zero, List.drop_succ_cons, List.drop_zero, zero_add, hs,
        chainSign]
      congr 1
      have hz := h' cs List.suffix_rfl
      have hy := h _ (List.suffix_refl (c :: cs))
      rcases lt_or_gt_of_ne hy with hy | hy <;> rcases lt_or_gt_of_ne hz with hz | hz
      · rw [sign_pos (div_pos_of_neg_of_neg (Int.cast_lt_zero.2 hy) (Int.cast_lt_zero.2 hz)),
          Int.sign_eq_one_of_pos (mul_pos_of_neg_of_neg hy hz)]; rfl
      · rw [sign_neg (div_neg_of_neg_of_pos (Int.cast_lt_zero.2 hy) (Int.cast_pos.2 hz)),
          Int.sign_eq_neg_one_of_neg (mul_neg_of_neg_of_pos hy hz)]; rfl
      · rw [sign_neg (div_neg_of_pos_of_neg (Int.cast_pos.2 hy) (Int.cast_lt_zero.2 hz)),
          Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg hy hz)]; rfl
      · rw [sign_pos (div_pos (Int.cast_pos.2 hy) (Int.cast_pos.2 hz)),
          Int.sign_eq_one_of_pos (mul_pos hy hz)]; rfl
    · refine (Fin.prod_univ_succ (n := cs.length) _).trans ?_
      simp only [Fin.val_succ, Fin.val_zero, List.drop_succ_cons, List.drop_zero, zero_add, hp]
      exact div_mul_cancel₀ _ (Int.cast_ne_zero.2 (h' cs List.suffix_rfl))

/-- **The determinant of a star.** -/
theorem det_linkingMatrix_seifertStar :
    ((seifertStar 0 hch).linkingMatrix.det : ℝ) =
      -(∑ j, (chainMatrix (a j) 1 0 : ℝ) / chainMatrix (a j) 0 0) *
        ∏ j, (chainMatrix (a j) 0 0 : ℝ) := by
  rw [Int.cast_det, ← det_submatrix_equiv_self (starVertex a),
    linkingMatrix_seifertStar_congr a hch hcs, det_mul, det_mul, det_transpose,
    det_one_add_starShift a, det_diagonal, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [starPivot, one_mul, mul_one, Finset.univ_unique, Finset.prod_singleton]
  congr 1
  exact prod_congr rfl fun j _ => (sum_sign_pivot (a j) (hcs j)).2

/-- **The signature of a star.** -/
theorem signature_seifertStar :
    ((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature =
      ∑ j, chainSign (a j) -
        (SignType.sign (∑ j, (chainMatrix (a j) 1 0 : ℝ) / chainMatrix (a j) 0 0) : ℤ) := by
  have hsub : ((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature =
      (((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).submatrix (starVertex a)
        (starVertex a)).signature := by
    rw [signature, signature, posInertia_submatrix_equiv, negInertia_submatrix_equiv]
  rw [hsub, linkingMatrix_seifertStar_congr a hch hcs,
    IsHermitian.signature_congr (isHermitian_diagonal _) _
      (by rw [det_one_add_starShift a]; exact isUnit_one),
    signature_diagonal, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [starPivot, Finset.univ_unique, Finset.sum_singleton, Left.sign_neg, SignType.coe_neg]
  rw [sum_congr rfl fun j _ => (sum_sign_pivot (a j) (hcs j)).1]
  ring

end ChernSimons

end
