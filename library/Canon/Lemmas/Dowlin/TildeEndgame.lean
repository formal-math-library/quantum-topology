/-
The tilde homology of a knot from the weighted grid complex modulo one variable.
-/
import Canon.Lemmas.Dowlin.PolyOp
import Canon.Lemmas.Dowlin.TildeDelta
import Canon.Lemmas.Dowlin.WeightedMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tilde homology from the weighted complex modulo one variable

To a grid diagram attach the weights `U_i` at the `O` of column `i`, `U_i + U_j` at the `X` of
column `i` for the column `j` of the `O` in the same row, and `1` at the other cells.  The weighted
grid complex over the polynomial ring then has square zero and lowers `g = M - A` by one, every
variable having degree `-1`.  The derivative in the weight of the `X` of column `i` is a homotopy
between multiplication by `U_j` and by `U_i`, so for a knot every variable is null-homotopic
modulo any one of them.  Hence in every `δ`-grading `2 a` the tilde homology has `2 ^ (n - 1)`
times the dimension of the homology of the complex modulo `U_c` in degree `a`.

## Main results

* `Grid.Diagram.weightedMatrix_markWeight_mul_self`,
  `Grid.Diagram.isShift_weightedMatrix_markWeight`: the complex.
* `Grid.Diagram.exists_homotopy_markWeight`: the homotopies between the variables.
* `KnotFloer.finrank_tilde_eq_pieceHomology`: the comparison.
-/

open scoped Manifold DirectSum
open Finset

namespace SubquotientHomology

/-- An injective chain map carries the homology in two submodules isomorphically onto that in
their images. -/
theorem nonempty_homologyIn_map {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (hf : Function.Injective f) (d : V →ₗ[k] V)
    (d' : W →ₗ[k] W) (h : d' ∘ₗ f = f ∘ₗ d) (A B : Submodule k V) :
    Nonempty (homologyIn d A B ≃ₗ[k] homologyIn d' (A.map f) (B.map f)) := by
  have hd : ∀ v, d' (f v) = f (d v) := fun v => LinearMap.congr_fun h v
  have hp : (cyclesIn d A).map f = cyclesIn d' (A.map f) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h0, hA⟩ := mem_cyclesIn.1 hv
      exact mem_cyclesIn.2 ⟨by rw [hd, h0, map_zero], v, hA, rfl⟩
    · intro hw
      obtain ⟨h0, v, hA, rfl⟩ := mem_cyclesIn.1 hw
      rw [hd] at h0
      exact ⟨v, mem_cyclesIn.2 ⟨hf (h0.trans (map_zero f).symm), hA⟩, rfl⟩
  refine ⟨Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective f hf _).trans (LinearEquiv.ofEq _ _ hp)) ?_⟩
  ext ⟨w, hw⟩
  constructor
  · rintro ⟨v, hv, hvw⟩
    obtain ⟨b, hb, hbv⟩ := mem_boundariesIn.1 hv
    refine mem_boundariesIn.2 ⟨f b, ⟨b, hb, rfl⟩, ?_⟩
    rw [hd, hbv]
    exact congrArg Subtype.val hvw
  · intro hv
    obtain ⟨-, ⟨b, hb, rfl⟩, hbv⟩ := mem_boundariesIn.1 hv
    rw [hd] at hbv
    obtain ⟨v, hvA, hvw⟩ := hp.symm ▸ hw
    have hv' : d b = v := hf (hbv.trans hvw.symm)
    exact ⟨⟨v, hvA⟩, mem_boundariesIn.2 ⟨b, hb, hv'⟩, Subtype.ext hvw⟩

end SubquotientHomology

namespace Grid

open MvPolynomial

variable {n : ℕ} {k ι : Type*} [CommRing k]

/-- A product of homogeneous weights is homogeneous. -/
theorem isHomogeneous_cellWeight {w : Fin n × Fin n → MvPolynomial ι k} {d : Fin n × Fin n → ℕ}
    (hw : ∀ p, (w p).IsHomogeneous (d p)) (C : Fin n × Fin n → ℤ) :
    (cellWeight w C).IsHomogeneous (∑ p, d p * (C p).toNat) :=
  IsHomogeneous.prod _ _ _ fun p _ => (hw p).pow _

/-- The matrix of a count of rectangles is a shift when every coefficient is homogeneous of the
degree by which its rectangle moves the grading. -/
theorem isShift_rectMatrix [Fintype ι] (S : SignAssignment n) {g : Equiv.Perm (Fin n) → ℤ} {δ : ℤ}
    {c : EmptyRectB n → MvPolynomial ι k}
    (hc : ∀ r : EmptyRectB n,
      c r = 0 ∨ ∃ N : ℕ, (c r).IsHomogeneous N ∧ g r.tgt - (N : ℤ) = g r.src + δ) :
    IsShift g g δ (rectMatrix S c) := fun x y e he => by
  rw [rectMatrix_apply, coeff_sum] at he
  obtain ⟨r, hr, he⟩ := exists_ne_zero_of_sum_ne_zero he
  split_ifs at he with hy
  · rcases hc r with h0 | ⟨N, hN, hg⟩
    · simp [h0] at he
    · have h1 : Finsupp.weight 1 e = N := hN fun h => he (by
        rw [coeff_smul, h, smul_zero])
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => by simp] at h1
      rw [← hy, ← (mem_filter.1 hr).2, ← hg, ← h1]
      simp
  · simp at he

namespace Diagram

/-- The weights of the cells: `U_i` at the `O` of column `i`, `U_i + U_j` at the `X` of column
`i`, for the column `j` of the `O` in the same row, and `1` elsewhere. -/
noncomputable def markWeight (G : Diagram n) (k : Type*) [CommRing k] (p : Fin n × Fin n) : MvPolynomial (Fin n) k :=
  if p.2 = G.O p.1 then MvPolynomial.X p.1
  else if p.2 = G.X p.1 then MvPolynomial.X p.1 + MvPolynomial.X (G.O.symm p.2) else 1

variable (G : Diagram n)

/-- The weight of an `O`. -/
theorem markWeight_O (i : Fin n) : G.markWeight k (i, G.O i) = MvPolynomial.X i := if_pos rfl

/-- The weight of an `X`. -/
theorem markWeight_X (i : Fin n) :
    G.markWeight k (i, G.X i) = MvPolynomial.X i + MvPolynomial.X (G.O.symm (G.X i)) := by
  rw [markWeight, if_neg (G.O_ne_X i).symm, if_pos rfl]

/-- The weight of a cell without a mark. -/
theorem markWeight_of_ne {p : Fin n × Fin n} (hO : p.2 ≠ G.O p.1) (hX : p.2 ≠ G.X p.1) :
    G.markWeight k p = 1 := by rw [markWeight, if_neg hO, if_neg hX]

/-- The column of the `O` in the row of the `X` of a column is another column. -/
theorem symm_O_X_ne (i : Fin n) : G.O.symm (G.X i) ≠ i := fun h =>
  G.O_ne_X i (G.O.symm.injective (by rw [Equiv.symm_apply_apply, h]))

/-- A cell in the row of the `X` of column `i`, in neither of the two marked columns, carries
no mark. -/
theorem markWeight_row {i c : Fin n} (hi : c ≠ i) (hj : c ≠ G.O.symm (G.X i)) :
    G.markWeight k (c, G.X i) = 1 :=
  G.markWeight_of_ne (fun h : G.X i = G.O c => hj (by rw [h, Equiv.symm_apply_apply]))
    fun h => hi (G.X.injective h).symm

/-- The potential of these weights vanishes. -/
theorem potential_markWeight : potential (G.markWeight k) = 0 := by
  have hrow : ∀ i, ∏ c, G.markWeight k (c, G.X i) =
      (MvPolynomial.X i + MvPolynomial.X (G.O.symm (G.X i))) * MvPolynomial.X (G.O.symm (G.X i)) := fun i => by
    rw [Fintype.prod_eq_mul i (G.O.symm (G.X i)) (G.symm_O_X_ne i).symm
      (fun c hc => G.markWeight_row hc.1 hc.2), markWeight_X]
    congr 1
    conv_lhs => rw [← G.O.apply_symm_apply (G.X i)]
    rw [markWeight, if_pos (by simp)]
    simp
  have hcol : ∀ i, ∏ r, G.markWeight k (i, r) = MvPolynomial.X i * (MvPolynomial.X i + MvPolynomial.X (G.O.symm (G.X i))) := fun i => by
    rw [Fintype.prod_eq_mul (G.O i) (G.X i) (G.O_ne_X i)
      (fun r hr => G.markWeight_of_ne hr.1 hr.2), markWeight_O, markWeight_X]
  have hperm := Equiv.sum_comp (G.X.trans G.O.symm)
    fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) * MvPolynomial.X i
  rw [potential, sum_sub_distrib, ← Equiv.sum_comp G.X]
  simp only [hrow, hcol, add_mul, mul_add, sum_add_distrib]
  simp only [Equiv.trans_apply] at hperm
  rw [hperm]
  ring

/-- The derivative of the potential at the `X` of column `i`. -/
theorem potentialDerivative_markWeight (i : Fin n) :
    potentialDerivative (G.markWeight k) (i, G.X i) = MvPolynomial.X (G.O.symm (G.X i)) - MvPolynomial.X i := by
  unfold potentialDerivative
  congr 1
  · rw [Fintype.prod_eq_single (G.O.symm (G.X i)) fun c hc => ?_,
      Function.update_of_ne (by simp [G.symm_O_X_ne i])]
    · conv_lhs => rw [← G.O.apply_symm_apply (G.X i)]
      rw [markWeight, if_pos (by simp)]
      simp
    · by_cases hi : c = i
      · subst hi
        exact Function.update_self ..
      · rw [Function.update_of_ne (by simp [hi]), G.markWeight_row hi hc]
  · rw [Fintype.prod_eq_single (G.O i) fun r hr => ?_,
      Function.update_of_ne (by simp [G.O_ne_X i]), markWeight_O]
    by_cases hX : r = G.X i
    · subst hX
      exact Function.update_self ..
    · rw [Function.update_of_ne (by simp [hX]), G.markWeight_of_ne hr hX]

/-- The degrees of the weights. -/
theorem isHomogeneous_markWeight (p : Fin n × Fin n) :
    (G.markWeight k p).IsHomogeneous
      ((if p.2 = G.O p.1 then 1 else 0) + if p.2 = G.X p.1 then 1 else 0) := by
  unfold markWeight
  split_ifs with hO hX hX
  · exact absurd (hO.symm.trans hX) (G.O_ne_X p.1)
  · exact isHomogeneous_X _ _
  · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
  · exact isHomogeneous_one _ _

variable {G} (hG : ∀ i j, G.comp i = G.comp j)
include hG

/-- For a knot, crossing an empty rectangle lowers `M - A` by one, less the number of the marks
inside. -/
theorem maslov_sub_totalAlexander_tgt (r : EmptyRectB n) :
    G.maslov r.tgt - G.totalAlexander r.tgt =
      G.maslov r.src - G.totalAlexander r.src - 1 +
        (∑ i, r.rect.chain (i, G.O i) + ∑ i, r.rect.chain (i, G.X i)) := by
  have hM := G.maslov_src r
  have hA := G.alexander_src_sub_tgt r (G.comp r.rect.left)
  rw [G.alexander_eq_totalAlexander hG, G.alexander_eq_totalAlexander hG] at hA
  have hcol : G.columns (G.comp r.rect.left) = univ := eq_univ_iff_forall.2 fun i =>
    mem_filter.2 ⟨mem_univ i, hG _ _⟩
  rw [hcol, sum_sub_distrib, ← Int.cast_sub, Int.cast_inj] at hA
  omega

variable (S : SignAssignment n)

/-- The weighted complex lowers `M - A` by one, every variable having degree `-1`. -/
theorem isShift_weightedMatrix_markWeight :
    IsShift (fun x => G.maslov x - G.totalAlexander x) (fun x => G.maslov x - G.totalAlexander x)
      (-1) (weightedMatrix S (G.markWeight k)) :=
  isShift_rectMatrix S fun r => Or.inr ⟨_, isHomogeneous_cellWeight G.isHomogeneous_markWeight _,
    by
      have h := maslov_sub_totalAlexander_tgt hG r
      have hpos := fun p => Int.toNat_of_nonneg (r.rect.chain_nonneg p)
      push_cast [hpos]
      simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, Fintype.sum_prod_type,
        sum_ite_eq', mem_univ, if_true]
      omega⟩

/-- The derivative at the `X` of a column keeps `M - A`. -/
theorem isShift_cellDerivative_markWeight (i : Fin n) :
    IsShift (fun x => G.maslov x - G.totalAlexander x) (fun x => G.maslov x - G.totalAlexander x)
      0 (cellDerivative S (G.markWeight k) (i, G.X i)) :=
  isShift_rectMatrix S fun r => by
    rcases RectB.chain_eq_zero_or_eq_one r.rect (i, G.X i) with h0 | h1
    · exact Or.inl (by rw [h0, Int.cast_zero, zero_mul])
    rw [h1, Int.cast_one, one_mul]
    let d : Fin n × Fin n → ℕ :=
      fun p => (if p.2 = G.O p.1 then 1 else 0) + if p.2 = G.X p.1 then 1 else 0
    refine Or.inr ⟨_, isHomogeneous_cellWeight (d := Function.update d (i, G.X i) 0) (fun p => ?_)
      _, ?_⟩
    · rcases eq_or_ne p (i, G.X i) with rfl | hp
      · rw [Function.update_self, Function.update_self]
        exact isHomogeneous_one _ _
      · rw [Function.update_of_ne hp, Function.update_of_ne hp]
        exact G.isHomogeneous_markWeight p
    · have h := maslov_sub_totalAlexander_tgt hG r
      have hsum : (∑ p, Function.update d (i, G.X i) 0 p * (r.rect.chain p).toNat) + 1 =
          ∑ p, d p * (r.rect.chain p).toNat := by
        rw [← add_sum_erase univ _ (mem_univ (i, G.X i)),
          ← add_sum_erase univ _ (mem_univ (i, G.X i)), Function.update_self, zero_mul, zero_add,
          add_comm]
        congr 1
        · simp [d, h1, (G.O_ne_X i).symm]
        · exact sum_congr rfl fun p hp => by rw [Function.update_of_ne (mem_erase.1 hp).1]
      have hcast := congrArg (Nat.cast (R := ℤ)) hsum
      have hpos := fun p => Int.toNat_of_nonneg (r.rect.chain_nonneg p)
      simp only [d, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul, hpos, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
        Fintype.sum_prod_type, sum_ite_eq', mem_univ, if_true] at hcast ⊢
      omega

omit hG in
/-- The weighted complex squares to zero. -/
theorem weightedMatrix_markWeight_mul_self (hn : 2 ≤ n) :
    weightedMatrix S (G.markWeight k) * weightedMatrix S (G.markWeight k) = 0 := by
  rw [weightedMatrix_mul_self S hn, potential_markWeight, zero_smul]

/-- For a knot, any two variables are homotopic. -/
theorem exists_homotopy_markWeight (hn : 2 ≤ n) (c j : Fin n) :
    ∃ H : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (MvPolynomial (Fin n) k),
      IsShift (fun x => G.maslov x - G.totalAlexander x)
        (fun x => G.maslov x - G.totalAlexander x) 0 H ∧
      weightedMatrix S (G.markWeight k) * H + H * weightedMatrix S (G.markWeight k) =
        (MvPolynomial.X j - MvPolynomial.X c : MvPolynomial (Fin n) k) • 1 := by
  have hcj : Equiv.Perm.SameCycle G.next c j := Quotient.exact (hG c j)
  obtain ⟨m, rfl⟩ := hcj.exists_nat_pow_eq
  induction m with
  | zero =>
    exact ⟨0, fun x y e he => absurd (by simp) he, by simp⟩
  | succ m ih =>
    obtain ⟨H, hH, hE⟩ := ih ⟨m, by simp⟩
    have hnext : (G.next ^ (m + 1)) c = G.X.symm (G.O ((G.next ^ m) c)) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      rfl
    generalize (G.next ^ m) c = a at *
    refine ⟨H + -cellDerivative S (G.markWeight k) (G.X.symm (G.O a), G.X (G.X.symm (G.O a))),
      hH.add fun x y e he => isShift_cellDerivative_markWeight hG S _ x y e fun h => he (by
        rw [Matrix.neg_apply, coeff_neg, h, neg_zero]), ?_⟩
    rw [mul_add, add_mul, Matrix.mul_neg, Matrix.neg_mul, add_add_add_comm, hE, ← neg_add,
      weightedMatrix_mul_cellDerivative_add S hn, potentialDerivative_markWeight, hnext,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring

end Diagram

end Grid

namespace KnotFloer

open MvPolynomial MonomialGenerators

variable {n : ℕ} {G : Grid.Diagram n}

/-- With all variables put to zero the complex is the weighted complex of `ℚ` with weight zero on
the marks and one elsewhere. -/
theorem nonempty_pieceHomology_univ (S : Grid.SignAssignment n) {w : Fin n × Fin n → ℚ}
    (hw : killHom univ ∘ G.markWeight ℚ = MvPolynomial.C ∘ w) (g : Equiv.Perm (Fin n) → ℤ) (a : ℤ) :
    Nonempty (pieceHomology
        (polyOp ((Grid.weightedMatrix S (G.markWeight ℚ)).map (killHom univ)))
        (fun p => g p.1 - ∑ i, (p.2 i : ℤ)) (-1) univ a ≃ₗ[ℚ]
      SubquotientHomology.homologyIn (Grid.weightedBoundary S w)
        (Finsupp.supported ℚ ℚ {x | g x = a}) (Finsupp.supported ℚ ℚ {x | g x = a + 1})) := by
  let j : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) × (Fin n → ℕ) := fun x => (x, 0)
  have hj : Function.Injective j := fun x y h => congrArg Prod.fst h
  have hC : (Grid.weightedMatrix S (G.markWeight ℚ)).map (killHom univ) =
      (Grid.weightedMatrix S w).map MvPolynomial.C := by
    rw [Grid.weightedMatrix_map, Grid.weightedMatrix_map, hw]
  have hinter : polyOp ((Grid.weightedMatrix S (G.markWeight ℚ)).map (killHom univ)) ∘ₗ
      Finsupp.lmapDomain ℚ ℚ j = Finsupp.lmapDomain ℚ ℚ j ∘ₗ Grid.weightedBoundary S w := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, hC, j, polyOp_single, one_smul, Matrix.map_apply]
    conv_rhs => rw [← Finsupp.univ_sum_single (Grid.weightedBoundary S w (Finsupp.single x 1))]
    rw [Finsupp.mapDomain_finsetSum]
    refine sum_congr rfl fun y _ => ?_
    rw [Finsupp.mapDomain_single, ← monomial_zero', generatorMap_monomial, Finsupp.coe_zero,
      add_zero]
    rfl
  have hpiece : ∀ b, piece ℚ (fun p : Equiv.Perm (Fin n) × (Fin n → ℕ) =>
      g p.1 - ∑ i, (p.2 i : ℤ)) univ b =
        (Finsupp.supported ℚ ℚ {x | g x = b}).map (Finsupp.lmapDomain ℚ ℚ j) := fun b => by
    rw [Finsupp.lmapDomain_supported, piece]
    refine congrArg (Finsupp.supported ℚ ℚ) (Set.ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨h0, hb⟩
      have hp : p.2 = 0 := funext fun i => h0 i (mem_univ i)
      exact ⟨p.1, by simpa [hp] using hb, Prod.ext rfl hp.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i _ => rfl, by simpa [j] using hx⟩
  obtain ⟨e⟩ := SubquotientHomology.nonempty_homologyIn_map (Finsupp.lmapDomain ℚ ℚ j)
    (Finsupp.mapDomain_injective hj) (Grid.weightedBoundary S w) _ hinter
    (Finsupp.supported ℚ ℚ {x | g x = a}) (Finsupp.supported ℚ ℚ {x | g x = a + 1})
  dsimp only [pieceHomology]
  rw [hpiece, hpiece, sub_neg_eq_add]
  exact ⟨e.symm⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Tilde homology from the complex modulo one variable.** -/
theorem finrank_tilde_eq_pieceHomology (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n)
    (a : ℤ) :
    Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = 2 * a},
        G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) =
      2 ^ (n - 1) * Module.finrank ℚ (pieceHomology
        (polyOp ((Grid.weightedMatrix S (G.markWeight ℚ)).map (killHom {c})))
        (fun p => G.maslov p.1 - G.totalAlexander p.1 - ∑ i, (p.2 i : ℤ)) (-1) {c} a) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  let g : Equiv.Perm (Fin (m + 2)) → ℤ := fun x => G.maslov x - G.totalAlexander x
  let deg : Equiv.Perm (Fin (m + 2)) × (Fin (m + 2) → ℕ) → ℤ := fun p => g p.1 - ∑ i, (p.2 i : ℤ)
  let M := Grid.weightedMatrix S (G.markWeight ℚ)
  let d : Finset (Fin (m + 2)) → _ := fun Z => polyOp (M.map (killHom Z))
  have hkX : ∀ (Z : Finset (Fin (m + 2))) (i), killHom Z (X i : MvPolynomial (Fin (m + 2)) ℚ) =
      if i ∈ Z then 0 else X i := fun Z i => by simp [killHom]
  have hfix : ∀ (Z : Finset (Fin (m + 2))) (N : Matrix _ _ (MvPolynomial (Fin (m + 2)) ℚ)),
      (N.map (killHom Z)).map (killHom Z) =
        (N.map (killHom Z) : Matrix (Equiv.Perm (Fin (m + 2))) (Equiv.Perm (Fin (m + 2))) _) :=
    fun Z N => by ext x y; simp [killHom_killHom]
  have hS := Grid.Diagram.isShift_weightedMatrix_markWeight (k := ℚ) hG.comp_eq S
  have hstep : ∀ Z : Finset (Fin (m + 2)), {c} ⊆ Z → ∀ j, j ∉ Z →
      d Z ∘ₗ d Z = 0 ∧ mulVar ℚ _ j ∘ₗ d Z = d Z ∘ₗ mulVar ℚ _ j ∧
      killVar ℚ _ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar ℚ _ j ∧
      (∀ b, ∀ v ∈ piece ℚ deg Z b, d Z v ∈ piece ℚ deg Z (b + -1)) ∧
      ∃ H, d Z ∘ₗ H + H ∘ₗ d Z = mulVar ℚ _ j ∧
        ∀ b, ∀ v ∈ piece ℚ deg Z b, H v ∈ piece ℚ deg Z (b + ((-1 : ℤ) - -1)) := by
    intro Z hcZ j hj
    refine ⟨?_, mulVar_comp_polyOp _ j, ?_,
      fun b v hv => polyOp_mem_piece (hS.killHom Z) Z (hfix Z M) b hv, ?_⟩
    · simp only [d, M]
      rw [← polyOp_mul, ← Matrix.map_mul, G.weightedMatrix_markWeight_mul_self S (by omega),
        Matrix.map_zero _ (map_zero _), polyOp_zero]
    · simp only [d]
      rw [killVar_comp_polyOp]
      congr 2
      ext x y
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, killHom_killHom, insert_eq,
        union_comm]
    · obtain ⟨H, hH, hE⟩ := Grid.Diagram.exists_homotopy_markWeight (k := ℚ) hG.comp_eq S
        (by omega) c j
      refine ⟨polyOp (H.map (killHom Z)), ?_, fun b v hv => ?_⟩
      · have hE' := congrArg (fun N : Matrix _ _ _ => N.map (killHom Z)) hE
        simp only [Matrix.map_add _ (map_add _), Matrix.map_mul] at hE'
        simp only [d, M]
        rw [← polyOp_mul, ← polyOp_mul, ← polyOp_add, add_comm (H.map (killHom Z) * _), hE', ← polyOp_X_smul_one]
        congr 1
        ext x y
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_mul,
          map_sub, hkX, if_neg hj, if_pos (singleton_subset_iff.1 hcZ), sub_zero,
          apply_ite (killHom Z), map_one, map_zero]
      · simpa using polyOp_mem_piece (hH.killHom Z) Z (hfix Z H) b hv
  have hw' : ∀ (j : Fin (m + 2)) (p : Equiv.Perm (Fin (m + 2)) × (Fin (m + 2) → ℕ)),
      deg (p.1, p.2 + Pi.single j 1) = deg p + -1 := fun j p => by
    simp [deg, sum_add_distrib, Pi.single_apply]
    ring
  obtain ⟨e⟩ := nonempty_linearEquiv_pi_subsets d (fun _ => (-1 : ℤ)) (-1) hw' {c} hstep
    (univ.erase c) (by simp) a
  rw [show ({c} : Finset _) ∪ univ.erase c = univ by ext i; simp] at e
  let w : Fin (m + 2) × Fin (m + 2) → ℚ :=
    fun p => if p.2 = G.O p.1 ∨ p.2 = G.X p.1 then 0 else 1
  have hw : killHom univ ∘ G.markWeight ℚ = MvPolynomial.C ∘ w := funext fun p => by
    simp only [Function.comp_apply, w, Grid.Diagram.markWeight]
    split_ifs <;> simp_all
  obtain ⟨e'⟩ := nonempty_pieceHomology_univ S hw g a
  have hδ : ∀ b : ℤ, {x | g x = b} =
      {x | 2 * G.maslov x - 2 * G.totalAlexander x = 2 * b} := fun b => by
    ext x; simp only [Set.mem_ofPred_eq, g]; omega
  rw [← finrank_weightedBoundary_homology hG S (w := w) (fun i => by simp [w])
    (fun i => by simp [w]) (fun p h h' => by simp [w, h, h']) (2 * a),
    show 2 * a + 2 = 2 * (a + 1) by ring, ← hδ, ← hδ]
  change Module.finrank ℚ (SubquotientHomology.homologyIn _ _ _) = _
  refine e'.finrank_eq.symm.trans ?_
  have : Module.Finite ℚ (pieceHomology (d univ) deg (-1) univ a) := Module.Finite.equiv e'.symm
  have := Module.Finite.equiv e
  have : ∀ T : {T : Finset (Fin (m + 2)) // T ⊆ univ.erase c}, Module.Finite ℚ
      (pieceHomology (d {c}) deg (-1) {c} (a - ∑ j ∈ T.1, ((-1 : ℤ) - -1))) := fun T =>
    Module.Finite.of_surjective
      (LinearMap.proj (R := ℚ) (φ := fun T : {T : Finset (Fin (m + 2)) // T ⊆ univ.erase c} =>
        pieceHomology (d {c}) deg (-1) {c} (a - ∑ j ∈ T.1, ((-1 : ℤ) - -1))) T)
      (LinearMap.proj_surjective T)
  refine e.finrank_eq.trans ?_
  refine (Module.finrank_pi_fintype ℚ).trans ?_
  rw [Finset.sum_congr rfl fun T _ => (nonempty_pieceHomology_congr (deg := deg) (d {c}) (-1) {c}
    (show a - ∑ j ∈ T.1, ((-1 : ℤ) - -1) = a by simp)).some.finrank_eq, Finset.sum_const,
    smul_eq_mul, Finset.card_univ,
    Fintype.card_of_subtype (univ.erase c).powerset (fun T => mem_powerset), card_powerset,
    card_erase_of_mem (mem_univ c), Finset.card_univ, Fintype.card_fin]

/-- Tilde homology lives in even `δ`-gradings. -/
theorem finrank_tilde_of_odd (S : Grid.SignAssignment n) {δ : ℤ} (hδ : Odd δ) :
    Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
      G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) = 0 := by
  have : IsEmpty {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ} := ⟨fun MA => by
    obtain ⟨b, hb⟩ := hδ
    have := MA.2
    omega⟩
  exact Module.finrank_zero_of_subsingleton

end KnotFloer
