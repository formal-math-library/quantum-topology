import Canon.AlgebraicTopology.CellularHomology.Product

open CategoryTheory Opposite Bundle TopPair
open scoped MonoidalCategory TensorProduct

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

universe u

namespace Cube

/-- The class of `-e₁, e₂, …, eₙ₊₁`, the orientation opposite to the standard one. -/
noncomputable def reversedStandard (n : ℕ) : Orientation (n + 1) :=
  Quotient.mk _ ((Pi.basisFun ℝ (Fin (n + 1))).unitsSMul (Function.update 1 0 (-1)))

/-- A point (`I⁰`) has exactly one orientation, the canonical one.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.eq_standard_zero (o : Orientation 0) : o = Orientation.standard 0 :=
  Quot.inductionOn o fun b =>
    Quot.sound (show b.orientation = (Pi.basisFun ℝ (Fin 0)).orientation by simp)

/-- In positive dimension the reversed orientation differs from the standard one.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.reversedStandard_ne_standard (n : ℕ) :
    reversedStandard n ≠ Orientation.standard (n + 1) := by
  intro h
  have h' : ((Pi.basisFun ℝ (Fin (n + 1))).unitsSMul (Function.update 1 0 (-1))).orientation =
      (Pi.basisFun ℝ (Fin (n + 1))).orientation := Quotient.exact h
  rw [Module.Basis.orientation_neg_single] at h'
  exact Module.Ray.ne_neg_self _ h'.symm

/-- The determinant of concatenated bases is the product of the determinants.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem basisAppend_det {i j : ℕ} (b b' : Module.Basis (Fin i) ℝ (Fin i → ℝ))
    (c c' : Module.Basis (Fin j) ℝ (Fin j → ℝ)) :
    (basisAppend b c).det (basisAppend b' c') = b.det b' * c.det c' := by
  have h : ⇑(b'.prod c') = LinearMap.prodMap (b.equiv b' (Equiv.refl _)).toLinearMap
      (c.equiv c' (Equiv.refl _)).toLinearMap ∘ ⇑(b.prod c) := by
    funext k; cases k <;> simp
  have h' : ∀ f, f = ⇑(b'.prod c') → (b.prod c).det f = b.det b' * c.det c' := by
    rintro f rfl
    rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_prodMap,
      Module.Basis.det_basis, Module.Basis.det_basis]
  rw [basisAppend, basisAppend, Module.Basis.det_map, Module.Basis.det_reindex]
  exact h' _ (funext fun k => by
        simp only [Function.comp_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
          Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply])

/-- The product of the standard orientations of `Iⁱ` and `Iʲ` is the standard orientation of
`Iⁱ⁺ʲ` (the basis of `Iⁱ` comes first).
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.standard_prod_standard (i j : ℕ) :
    (Orientation.standard i).prod (Orientation.standard j) = Orientation.standard (i + j) := by
  change Quotient.mk _ (basisAppend (Pi.basisFun ℝ (Fin i)) (Pi.basisFun ℝ (Fin j))) =
    Quotient.mk _ (Pi.basisFun ℝ (Fin (i + j)))
  congr 1
  refine Module.Basis.eq_of_apply_eq fun k => funext fun l => ?_
  induction k using Fin.addCases with
  | left a =>
    induction l using Fin.addCases with
    | left a' => simp [basisAppend, Pi.single_apply]
    | right b' =>
      have := a.isLt
      simp [basisAppend, Pi.single_apply, Fin.ext_iff]
      omega
  | right b =>
    induction l using Fin.addCases with
    | left a' =>
      have := a'.isLt
      simp [basisAppend, Pi.single_apply, Fin.ext_iff]
      omega
    | right b' => simp [basisAppend, Pi.single_apply, Fin.ext_iff]

/-- Reversing the orientation of the second factor reverses the product orientation.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.prod_reversedStandard_ne (i n : ℕ) :
    (Orientation.standard i).prod (reversedStandard n) ≠
      (Orientation.standard i).prod (Orientation.standard (n + 1)) := by
  intro h
  have h' := Quotient.exact h.symm
  change (basisAppend _ _).orientation = (basisAppend _ _).orientation at h'
  rw [Module.Basis.orientation_eq_iff_det_pos, basisAppend_det, Module.Basis.det_self, one_mul,
    Module.Basis.det_unitsSMul_self, ← Units.coe_prod,
    Finset.prod_update_of_mem (Finset.mem_univ _)] at h'
  norm_num at h'

/-- The units by which `-` scales a representing basis multiply to `-1` in positive
dimension. -/
theorem prod_negFirst {n : ℕ} (hn : n ≠ 0) :
    ∏ k : Fin n, ((if (k : ℕ) = 0 then -1 else 1 : ℝˣ) : ℝ) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Fin.prod_univ_succ]
  simp

/-- A basis whose determinant against `e₁` is negative has the opposite orientation. -/
theorem orientation_eq_neg_of_det_neg {n : ℕ} (e₁ e₂ : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (h : e₁.det e₂ < 0) : e₂.orientation = -e₁.orientation :=
  (e₁.orientation_ne_iff_eq_neg _).1 fun h' =>
    lt_asymm h ((e₁.orientation_eq_iff_det_pos e₂).1 h'.symm)

/-- In positive dimension, negating the first vector of `e` reverses its orientation. -/
theorem orientation_negFirst {n : ℕ} (hn : n ≠ 0) (e : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    (e.unitsSMul fun k => if (k : ℕ) = 0 then -1 else 1).orientation = -e.orientation :=
  orientation_eq_neg_of_det_neg _ _ (by
    rw [Module.Basis.det_unitsSMul_self, prod_negFirst hn]
    norm_num)

/-- In positive dimension the opposite of the standard orientation is not the standard one (`-` is
not the identity).
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.neg_standard_ne (n : ℕ) :
    -(Orientation.standard (n + 1)) ≠ Orientation.standard (n + 1) := by
  intro h
  have h' := Quotient.exact h.symm
  change (Pi.basisFun ℝ (Fin (n + 1))).orientation =
    ((Pi.basisFun ℝ (Fin (n + 1))).unitsSMul _).orientation at h'
  rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul_self,
    prod_negFirst (Nat.succ_ne_zero n)] at h'
  norm_num at h'

/-- Degenerate case: `I⁰` has a single orientation, so `-o = o`.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.neg_eq_self_zero (o : Orientation 0) : -o = o :=
  (Orientation.eq_standard_zero _).trans (Orientation.eq_standard_zero o).symm

/-- Reversing an orientation twice gives it back.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.neg_neg {n : ℕ} (o : Orientation n) : -(-o) = o := by
  rcases n with _ | n
  · exact (Orientation.eq_standard_zero _).trans (Orientation.eq_standard_zero o).symm
  induction o using Quotient.ind with | _ b => ?_
  apply Quotient.sound
  change ((b.unitsSMul _).unitsSMul _).orientation = b.orientation
  rw [orientation_negFirst (by omega), orientation_negFirst (by omega)]
  exact _root_.neg_neg b.orientation

/-- Two ordered bases determine the same orientation iff the change of basis has positive
determinant.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.mk_eq_mk_iff {n : ℕ} (b b' : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    Orientation.mk b = Orientation.mk b' ↔ 0 < b.det b' :=
  Quotient.eq.trans (b.orientation_eq_iff_det_pos b')

/-- The comparison with Mathlib's orientations is injective.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.toOrientation_injective (n : ℕ) :
    Function.Injective (Orientation.toOrientation (n := n)) := by
  intro x y
  induction x using Quotient.ind with | _ b => ?_
  induction y using Quotient.ind with | _ c => ?_
  exact fun h => Quotient.sound h

/-- The comparison sends the standard orientation to Mathlib's orientation of the standard basis.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem Orientation.toOrientation_standard (n : ℕ) :
    (Orientation.standard n).toOrientation = (Pi.basisFun ℝ (Fin n)).orientation :=
  rfl

/-- Reversing the orientation of the first factor reverses the product orientation.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.neg_prod {n j : ℕ} (x : Orientation (n + 1)) (y : Orientation j) :
    (-x).prod y = -(x.prod y) := by
  induction x using Quotient.ind with | _ b => ?_
  induction y using Quotient.ind with | _ c => ?_
  apply Quotient.sound
  change (basisAppend (b.unitsSMul _) c).orientation = ((basisAppend b c).unitsSMul _).orientation
  rw [orientation_negFirst (by omega)]
  refine orientation_eq_neg_of_det_neg _ _ ?_
  rw [basisAppend_det, Module.Basis.det_self, mul_one, Module.Basis.det_unitsSMul_self,
    prod_negFirst (by omega)]
  norm_num

/-- Reversing the orientation of the second factor reverses the product orientation.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.prod_neg {i n : ℕ} (x : Orientation i) (y : Orientation (n + 1)) :
    x.prod (-y) = -(x.prod y) := by
  induction x using Quotient.ind with | _ b => ?_
  induction y using Quotient.ind with | _ c => ?_
  apply Quotient.sound
  change (basisAppend b (c.unitsSMul _)).orientation = ((basisAppend b c).unitsSMul _).orientation
  rw [orientation_negFirst (by omega)]
  refine orientation_eq_neg_of_det_neg _ _ ?_
  rw [basisAppend_det, Module.Basis.det_self, one_mul, Module.Basis.det_unitsSMul_self,
    prod_negFirst (by omega)]
  norm_num

/-- Reversing the orientation of the first factor (against the standard second factor) reverses
the product orientation.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.reversedStandard_prod_ne (n j : ℕ) :
    (reversedStandard n).prod (Orientation.standard j) ≠
      (Orientation.standard (n + 1)).prod (Orientation.standard j) := by
  intro h
  have h' := Quotient.exact h.symm
  change (basisAppend _ _).orientation = (basisAppend _ _).orientation at h'
  rw [Module.Basis.orientation_eq_iff_det_pos, basisAppend_det, Module.Basis.det_self, mul_one,
    Module.Basis.det_unitsSMul_self, ← Units.coe_prod,
    Finset.prod_update_of_mem (Finset.mem_univ _)] at h'
  norm_num at h'

/-- The `k`-th vector of `basisAppend b c`, for `k` among the first `i` indices, is `b k`
followed by zeros. -/
theorem basisAppend_castAdd {i j : ℕ} (b : Module.Basis (Fin i) ℝ (Fin i → ℝ))
    (c : Module.Basis (Fin j) ℝ (Fin j → ℝ)) (k : Fin i) :
    basisAppend b c (Fin.castAdd j k) = Fin.append (b k) 0 := by
  unfold basisAppend
  simp
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m <;>
    simp [LinearMap.funLeft_apply, Fin.append_left, Fin.append_right]

/-- Degenerate case: a factor `I⁰` (a point, with its unique orientation) on the right changes
nothing, `x × I⁰ = x`.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
theorem Orientation.prod_standard_zero {i : ℕ} (x : Orientation i) :
    x.prod (Orientation.standard 0) = x := by
  induction x using Quotient.ind with | _ b => ?_
  apply Quotient.sound
  change (basisAppend b (Pi.basisFun ℝ (Fin 0))).orientation = b.orientation
  congr 1
  exact Module.Basis.eq_of_apply_eq fun k =>
    (basisAppend_castAdd b _ k).trans (by funext m; simp [Fin.append_right_nil])

/-- `n = 0` (degenerate: `I⁰` is a point): the oriented volume form is the constant `1` on the
empty family (sign `(-1)^0`).
Catalogue: ht-not-sign-convention-for-the-oriented-volume-form-on-the-standard. -/
theorem orientedVolumeForm_zero : orientedVolumeForm 0 (Pi.basisFun ℝ (Fin 0)) = 1 := by
  rw [orientedVolumeForm, AlternatingMap.smul_apply, Module.Basis.det_self]
  norm_num

/-- `n = 1`: the oriented volume form is `-dt₁` (sign `(-1)^1`).
Catalogue: ht-not-sign-convention-for-the-oriented-volume-form-on-the-standard. -/
theorem orientedVolumeForm_one : orientedVolumeForm 1 (Pi.basisFun ℝ (Fin 1)) = -1 := by
  rw [orientedVolumeForm, AlternatingMap.smul_apply, Module.Basis.det_self]
  norm_num

/-- `n = 2`: the oriented volume form is `-dt₁ ∧ dt₂` (sign `(-1)^3`).
Catalogue: ht-not-sign-convention-for-the-oriented-volume-form-on-the-standard. -/
theorem orientedVolumeForm_two : orientedVolumeForm 2 (Pi.basisFun ℝ (Fin 2)) = -1 := by
  rw [orientedVolumeForm, AlternatingMap.smul_apply, Module.Basis.det_self]
  norm_num

/-- `n = 3`: the oriented volume form is `dt₁ ∧ dt₂ ∧ dt₃` (sign `(-1)^6`).
Catalogue: ht-not-sign-convention-for-the-oriented-volume-form-on-the-standard. -/
theorem orientedVolumeForm_three : orientedVolumeForm 3 (Pi.basisFun ℝ (Fin 3)) = 1 := by
  rw [orientedVolumeForm, AlternatingMap.smul_apply, Module.Basis.det_self]
  norm_num

end Cube

namespace Topology.CWComplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (C : Set X) (D : Set Y)
  [CWComplex C] [CWComplex D]

/-- A `0`-cell has a unique orientation.
Catalogue: ht-def-orientation-of-a-cell. -/
theorem CellOrientation.eq_of_dim_zero (e : RelCWComplex.cell C 0) (o o' : CellOrientation C e) :
    o = o' :=
  (Cube.Orientation.eq_standard_zero o).trans (Cube.Orientation.eq_standard_zero o').symm

/-- The chain cross product of two oriented cells is the product cell, with no sign.
Catalogue: ht-con-cross-product. -/
theorem cellularChainCross_single (R : Type*) [CommRing R] {i j : ℕ} (α : RelCWComplex.cell C i)
    (β : RelCWComplex.cell D j) (r s : R) :
    cellularChainCross C D R i j (Finsupp.single α r) (Finsupp.single β s) =
      Finsupp.single ⟨⟨(i, j), rfl⟩, α, β⟩ (r * s) := by
  simp [cellularChainCross, finsuppTensorFinsupp'_single_tmul_single]

/-- Degenerate case `Y` a point: crossing with the `0`-cell `β` relabels every `i`-cell `α` of `X`
as the product cell `α × β`, coefficients unchanged.
Catalogue: ht-con-cross-product. -/
theorem cellularChainCross_point (R : Type*) [CommRing R] (i : ℕ) (a : RelCWComplex.cell C i →₀ R)
    (β : RelCWComplex.cell (Set.univ : Set Unit) 0) :
    cellularChainCross C (Set.univ : Set Unit) R i 0 a (Finsupp.single β 1) =
      Finsupp.mapDomain (fun α => (⟨⟨(i, 0), rfl⟩, α, β⟩ :
        ProdCell C (Set.univ : Set Unit) (i + 0))) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.mapDomain_add]
  | single α r => rw [cellularChainCross_single, Finsupp.mapDomain_single, mul_one]

/-- The cross product of two basis cells determines both cells.
Catalogue: ht-con-cross-product. -/
theorem cellularChainCross_single_injective (R : Type*) [CommRing R] [Nontrivial R] {i j : ℕ}
    {α α' : RelCWComplex.cell C i} {β β' : RelCWComplex.cell D j}
    (h : cellularChainCross C D R i j (Finsupp.single α 1) (Finsupp.single β 1) =
      cellularChainCross C D R i j (Finsupp.single α' 1) (Finsupp.single β' 1)) :
    α = α' ∧ β = β' := by
  rw [cellularChainCross_single, cellularChainCross_single, mul_one,
    Finsupp.single_left_inj one_ne_zero] at h
  simpa using h

/-- The product `0`-cells are exactly the pairs of `0`-cells.
Catalogue: ht-con-cross-product. -/
theorem ProdCell.nonempty_equiv_zero :
    Nonempty (ProdCell C D 0 ≃ RelCWComplex.cell C 0 × RelCWComplex.cell D 0) := by
  have h0 (e : ProdCell C D 0) : e.1.1.1 = 0 ∧ e.1.1.2 = 0 := by have := e.1.2; omega
  refine ⟨⟨fun e => (cast (congrArg (RelCWComplex.cell C) (h0 e).1) e.2.1,
      cast (congrArg (RelCWComplex.cell D) (h0 e).2) e.2.2),
    fun ab => ⟨⟨(0, 0), rfl⟩, ab⟩, ?_, fun _ => rfl⟩⟩
  rintro ⟨⟨⟨p, q⟩, h⟩, a, b⟩
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using h
  rfl

/-- For `X = Y` a point, the cochain cross product on the product `0`-cell is the multiplication of
`R` in the order `φ · ψ` (`R` need not be commutative).
Catalogue: ht-def-cross-product-cellular-cohomology. -/
theorem cellularCochainCross_point {R : Type*} [Ring R]
    (φ ψ : RelCWComplex.cell (Set.univ : Set Unit) 0 → R)
    (α β : RelCWComplex.cell (Set.univ : Set Unit) 0) :
    cellularCochainCross (Set.univ : Set Unit) (Set.univ : Set Unit) φ ψ ⟨⟨(0, 0), rfl⟩, α, β⟩ =
      φ α * ψ β := by
  simp [cellularCochainCross]

/-- Bidegree `(1, 1)`: `(φ × ψ)(e¹_α × e¹_β) = φ(e¹_α) ψ(e¹_β)`, with no Koszul sign.
Catalogue: ht-def-cross-product-cellular-cohomology. -/
theorem cellularCochainCross_one_one {R : Type*} [Ring R] (φ : RelCWComplex.cell C 1 → R)
    (ψ : RelCWComplex.cell D 1 → R) (α : RelCWComplex.cell C 1) (β : RelCWComplex.cell D 1) :
    cellularCochainCross C D φ ψ ⟨⟨(1, 1), rfl⟩, α, β⟩ = φ α * ψ β := by
  simp [cellularCochainCross]

/-- `φ ∈ C¹(X)`, `ψ ∈ C⁰(Y)`: `φ × ψ` vanishes on the `1`-cells `e⁰ × e¹` of bidegree `(0, 1)`.
Catalogue: ht-def-cross-product-cellular-cohomology. -/
theorem cellularCochainCross_off_bidegree {R : Type*} [Ring R] (φ : RelCWComplex.cell C 1 → R)
    (ψ : RelCWComplex.cell D 0 → R) (α : RelCWComplex.cell C 0) (β : RelCWComplex.cell D 1) :
    cellularCochainCross C D φ ψ ⟨⟨(0, 1), rfl⟩, α, β⟩ = 0 := by
  simp [cellularCochainCross]

/-- The dual cochain of `e` takes the value `1` on `e`.
Catalogue: ht-con-dual-cellular-cochain-i-to-the-cell-ei-in-so-n. -/
theorem cellDualCochain_self (R : Type*) [Zero R] [One R] {i : ℕ} (e : RelCWComplex.cell C i) :
    cellDualCochain C R e e = 1 := by
  simp [cellDualCochain]

/-- The dual cochain of `e` vanishes on every other cell of the same dimension.
Catalogue: ht-con-dual-cellular-cochain-i-to-the-cell-ei-in-so-n. -/
theorem cellDualCochain_of_ne (R : Type*) [Zero R] [One R] {i : ℕ} {e e' : RelCWComplex.cell C i}
    (h : e' ≠ e) : cellDualCochain C R e e' = 0 := by
  simp [cellDualCochain, h]

end Topology.CWComplex

namespace Bundle

variable {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T) (n : ℕ) {B : Type}
  [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E]
  [VectorBundle ℂ ℂ^n E]

/-- Degenerate case `i = 0`: May's and the house (Milnor–Stasheff) conventions agree on `c₀`.
Catalogue: ht-not-sign-convention-inconsistency-for-the-first-chern-class. -/
theorem ChernClasses.chernClassMay_zero : c.chernClassMay 0 n E = c.chernClass 0 n E := by
  simp [ChernClasses.chernClassMay]

/-- May's and the house conventions differ by a sign on `c₁`.
Catalogue: ht-not-sign-convention-inconsistency-for-the-first-chern-class. -/
theorem ChernClasses.chernClassMay_one : c.chernClassMay 1 n E = -c.chernClass 1 n E := by
  simp [ChernClasses.chernClassMay]

/-- May's and the house conventions agree on `c₂`.
Catalogue: ht-not-sign-convention-inconsistency-for-the-first-chern-class. -/
theorem ChernClasses.chernClassMay_two : c.chernClassMay 2 n E = c.chernClass 2 n E := by
  simp [ChernClasses.chernClassMay]

end Bundle
