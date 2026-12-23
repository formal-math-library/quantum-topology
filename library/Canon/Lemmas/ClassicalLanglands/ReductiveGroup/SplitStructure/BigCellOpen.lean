/-
The big cell of a root decomposition is an open immersion.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellDensity
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Triangular
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive

/-!
# The big cell is open

In a faithful representation with a weight basis, graded by `2ρ̌`, a point of the big cell is a
product of a lower unitriangular, a diagonal and an upper unitriangular matrix.  So some function
`f` invertible on the cell gives the three factors as fractions of functions on the group; the
diagonal gives the coordinates of the torus and, by induction on the degree, the entries linear in
a root coordinate give that coordinate.

## Main results

* `HopfAlgebra.RootDecomposition.isDenseBasicOpenImmersion_bigCellMap`: the statement.
-/

noncomputable section

open Coalgebra WithConv RootPairing
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.RootDecomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R) {n : ℕ}
  (V : WeightRep φ n)

/-- The matrix of a root vector in a weight basis. -/
def rootMat (i : ι) : Matrix (Fin n) (Fin n) k :=
  V.formMat (toConv (PointDerivation.toForm k H (F.rootVec i)))

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
/-- The coefficients of a matrix coefficient along a root curve. -/
theorem coeff_rootCurve_c (i : ι) (p q : Fin n) (l : ℕ) :
    (F.rootCurve i (V.c p q)).coeff l = (l.factorial : k)⁻¹ * (F.rootMat V i ^ l) p q := by
  rw [rootCurve, coeff_expCurve, rootMat, ← V.formMat_pow]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The powers of the matrix of a root vector shift the weights by multiples of the root. -/
theorem rootMat_pow_eq_zero_or (i : ι) (l : ℕ) (p q : Fin n) :
    (F.rootMat V i ^ l) p q = 0 ∨ V.χ p = V.χ q + l • R.root i := by
  induction l generalizing p q with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · exact .inr (by rw [h, zero_smul, add_zero])
    · exact .inl rfl
  | succ l ih =>
    refine or_iff_not_imp_left.2 fun h ↦ ?_
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [(ih p r).resolve_left (left_ne_zero_of_mul hr),
      (V.formMat_eq_zero_or (fun m ↦ F.lie_torus m i) r q).resolve_left (right_ne_zero_of_mul hr),
      succ_nsmul]
    abel

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A product of root points is unitriangular for a grading positive on its roots, with the sum
of the linear terms as leading term. -/
theorem hasLeadingTerm_mat_prod {A : Type*} [CommRing A] [Algebra k A] (g : X →+ ℤ)
    (S : Subalgebra k A) {e : ℤ} (he : 0 < e) (x : ι → A) (l : List ι)
    (hl : ∀ i ∈ l, 0 < g (R.root i)) (hx : ∀ i ∈ l, g (R.root i) < e → x i ∈ S) :
    Matrix.HasLeadingTerm (fun p ↦ g (V.χ p)) S e
      (Matrix.of fun p q ↦ (l.map fun i ↦ F.rootMat V i p q • x i).sum)
      (V.mat (l.map fun i ↦ rootPoint (F.rootCurve i) (x i)).prod) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, V.mat_one]
    convert Matrix.hasLeadingTerm_one (deg := fun p ↦ g (V.χ p)) (S := S) (e := e) using 1
    ext p q
    simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, V.mat_mul]
    have h1 : Matrix.HasLeadingTerm (fun p ↦ g (V.χ p)) S e
        (fun p q ↦ (F.rootCurve i (V.c p q)).coeff 1 • x i)
        (V.mat (rootPoint (F.rootCurve i) (x i))) := by
      have e1 : V.mat (rootPoint (F.rootCurve i) (x i)) =
          Matrix.of fun p q ↦ Polynomial.aeval (x i) (F.rootCurve i (V.c p q)) := by
        ext p q
        rw [WeightRep.mat_apply, ← Points.toAlgHom, rootPoint, Points.toAlgHom_ofAlgHom]
        rfl
      rw [e1]
      refine Matrix.hasLeadingTerm_aeval (hl i List.mem_cons_self) (fun p q j hj ↦ ?_)
        (fun p q ↦ ?_) (hx i List.mem_cons_self)
      · rw [F.coeff_rootCurve_c] at hj
        rw [(F.rootMat_pow_eq_zero_or V i j p q).resolve_left (right_ne_zero_of_mul hj), map_add,
          map_nsmul, nsmul_eq_mul]
        ring
      · simp [F.coeff_rootCurve_c, Matrix.one_apply]
    convert h1.mul he (ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
      fun j hj ↦ hx j (List.mem_cons_of_mem _ hj)) using 1
    ext p q
    change _ = (F.rootCurve i (V.c p q)).coeff 1 • x i + _
    simp [F.coeff_rootCurve_c]

variable [Finite ι]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- There are linear forms on matrices dual to the root vectors. -/
theorem exists_rootMat_dual [DecidableEq ι] :
    ∃ ψ : ι → (Matrix (Fin n) (Fin n) k →ₗ[k] k),
      ∀ i j, ψ i (F.rootMat V j) = if j = i then 1 else 0 := by
  have := Fintype.ofFinite ι
  let T := Fintype.linearCombination k (F.rootMat V)
  have hT : LinearMap.ker T = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc ↦ ?_
    refine (F.eq_zero_of_torusLie_add_sum_eq_zero (l := 0) ?_).2
    refine V.ext_formMat ?_
    rw [← torusLieHom_apply, map_zero, zero_add, map_zero, WithConv.toConv_zero, map_zero]
    simp only [map_sum, map_smul, WithConv.toConv_sum, WithConv.toConv_smul]
    simpa [T, Fintype.linearCombination_apply, rootMat] using hc
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective T hT
  refine ⟨fun i ↦ LinearMap.proj i ∘ₗ L, fun i j ↦ ?_⟩
  have h : L (T (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hL _
  rw [Fintype.linearCombination_apply_single, one_smul] at h
  simp [h, Pi.single_apply, eq_comm]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The coordinates of a product of root points are fractions of the entries of its matrix. -/
theorem mem_of_forall_mat_prod_mem {A : Type*} [CommRing A] [Algebra k A] (g : X →+ ℤ)
    (S : Subalgebra k A) (x : ι → A) (l : List ι) (hnd : l.Nodup)
    (hl : ∀ i ∈ l, 0 < g (R.root i))
    (hS : ∀ p q, V.mat (l.map fun i ↦ rootPoint (F.rootCurve i) (x i)).prod p q ∈ S) :
    ∀ i ∈ l, x i ∈ S := by
  classical
  obtain ⟨ψ, hψ⟩ := F.exists_rootMat_dual V
  suffices h : ∀ d : ℕ, ∀ i ∈ l, (g (R.root i)).toNat < d → x i ∈ S from
    fun i hi ↦ h _ i hi (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun i _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro i hi hid
    set e := g (R.root i)
    have hv : ∀ p q, g (V.χ p) - g (V.χ q) = e →
        (l.map fun j ↦ F.rootMat V j p q • x j).sum ∈ S := fun p q hpq ↦ by
      have h := (F.hasLeadingTerm_mat_prod V g S (hl i hi) x l hl fun j hj hje ↦
        ih j hj (by have := hl j hj; omega)).2.2 p q hpq
      simpa using sub_mem (hS p q) h
    have key : x i = ∑ p, ∑ q, if g (V.χ p) - g (V.χ q) = e then
        ψ i (Matrix.single p q 1) • (l.map fun j ↦ F.rootMat V j p q • x j).sum else 0 := by
      have hsel : ∀ j, ∑ p, ∑ q, (if g (V.χ p) - g (V.χ q) = e then
          ψ i (Matrix.single p q 1) * F.rootMat V j p q else 0) = if j = i then 1 else 0 := by
        intro j
        have hM := congrArg (ψ i) (Matrix.matrix_eq_sum_single (F.rootMat V j))
        simp only [map_sum] at hM
        rw [hψ] at hM
        by_cases hje : g (R.root j) = e
        · rw [hM]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [show Matrix.single p q (F.rootMat V j p q) =
            F.rootMat V j p q • Matrix.single p q (1 : k) by simp, map_smul, smul_eq_mul, mul_comm]
          split_ifs with h
          · rfl
          · rcases F.rootMat_pow_eq_zero_or V j 1 p q with h0 | h1
            · rw [pow_one] at h0; simp [h0]
            · refine absurd ?_ h
              rw [h1, one_smul, map_add, hje]; ring
        · rw [if_neg (fun h ↦ hje (by rw [h]))]
          refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
          split_ifs with h
          · rcases F.rootMat_pow_eq_zero_or V j 1 p q with h0 | h1
            · rw [pow_one] at h0; simp [h0]
            · refine absurd ?_ hje
              rw [h1, one_smul, map_add] at h; linarith
          · rfl
      symm
      calc _ = ∑ j ∈ l.toFinset, (∑ p, ∑ q, if g (V.χ p) - g (V.χ q) = e then
              ψ i (Matrix.single p q 1) * F.rootMat V j p q else 0) • x j := by
            simp only [Finset.sum_smul, ← List.sum_toFinset _ hnd, Finset.smul_sum]
            rw [Finset.sum_comm (s := l.toFinset)]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm (s := l.toFinset)]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            split_ifs <;> simp [smul_smul]
        _ = x i := by simp [hsel, List.mem_toFinset.2 hi]
    rw [key]
    refine sum_mem fun p _ ↦ sum_mem fun q _ ↦ ?_
    split_ifs with h
    · exact S.smul_mem (hv p q h) _
    · exact zero_mem _

variable [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)]

/-- **The big cell is an open immersion onto a dense principal open.** -/
theorem isDenseBasicOpenImmersion_bigCellMap (b : R.Base) (lneg lpos : List ι) (hn : lneg.Nodup)
    (hp : lpos.Nodup) (hneg : ∀ i, i ∈ lneg ↔ ¬ b.IsPos i) (hpos : ∀ i, i ∈ lpos ↔ b.IsPos i) :
    IsDenseBasicOpenImmersion
      (bigCellMap (φ : H →ₐ[k] AddMonoidAlgebra k X) F.rootCurve lneg lpos) := by
  classical
  refine ⟨F.bigCellMap_injective lneg lpos hn hp fun i ↦ by rw [hneg, hpos], ?_⟩
  obtain ⟨n, -, V, -⟩ := exists_weightRep φ
  set m := bigCellMap (φ : H →ₐ[k] AddMonoidAlgebra k X) F.rootCurve lneg lpos
  let h : X →+ ℤ :=
    (R.toLinearMap.flip (∑ᶠ (l) (_ : b.IsPos l), R.coroot l)).toAddMonoidHom
  have hroot : ∀ i, h (R.root i) = 2 * b.height i := fun i ↦ b.toLinearMap_root_sum_posCoroot i
  have hp' : ∀ i ∈ lpos, 0 < h (R.root i) := fun i hi ↦ by
    have := (Base.isPos_iff b).1 ((hpos i).1 hi)
    rw [hroot]; omega
  have hn' : ∀ i ∈ lneg, 0 < (-h) (R.root i) := fun i hi ↦ by
    have h1 : ¬ 0 < b.height i := fun h ↦ (hneg i).1 hi ((Base.isPos_iff b).2 h)
    have h2 := b.height_ne_zero i
    rw [AddMonoidHom.neg_apply, hroot]; omega
  -- the generic point of the cell
  let t₀ : Multiplicative X →* MvPolynomial ι (AddMonoidAlgebra k X) :=
    (MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)
  set PL := (lneg.map fun i ↦ rootPoint (F.rootCurve i)
    (MvPolynomial.X i : MvPolynomial ι (AddMonoidAlgebra k X))).prod
  set PU := (lpos.map fun i ↦ rootPoint (F.rootCurve i)
    (MvPolynomial.X i : MvPolynomial ι (AddMonoidAlgebra k X))).prod
  set T₀ := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t₀
  let d : Fin n → MvPolynomial ι (AddMonoidAlgebra k X) := fun r ↦ t₀ (ofAdd (V.χ r))
  have hdinv : ∀ r, d r * t₀ (ofAdd (-V.χ r)) = 1 := fun r ↦ by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have hL : ∀ p r, h (V.χ r) ≤ h (V.χ p) → V.mat PL p r = if p = r then 1 else 0 := fun p r hpr ↦
    (F.hasLeadingTerm_mat_prod V (-h) ⊤ one_pos _ lneg hn' fun _ _ _ ↦ trivial).1 p r (by
      simpa using hpr)
  have hU : ∀ r q, h (V.χ r) ≤ h (V.χ q) → V.mat PU r q = if r = q then 1 else 0 := fun r q hrq ↦
    (F.hasLeadingTerm_mat_prod V h ⊤ one_pos _ lpos hp' fun _ _ _ ↦ trivial).1 r q hrq
  obtain ⟨f, hf, hS⟩ := AlgHom.exists_fraction_mem_of_mul_diagonal_mul (m := m)
    (fun r ↦ h (V.χ r)) (V.mat PL) (V.mat PU) d
    (fun r ↦ .of_mul_eq_one _ (hdinv r)) hL hU fun p q ↦ ⟨V.c p q, by
      rw [← V.mat_torusPoint, ← V.mat_mul, ← V.mat_mul]; rfl⟩
  refine ⟨f, hf, ?_⟩
  set S := m.fractionSubalgebra f
  -- the functions on the torus
  let C' : AddMonoidAlgebra k X →ₐ[k] MvPolynomial ι (AddMonoidAlgebra k X) :=
    IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) _
  have hC : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X t₀ = C' :=
    algHom_ext_single fun x ↦ by simp [t₀, C', MvPolynomial.algebraMap_eq]
  have hT : ∀ a, T₀.toAlgHom a = C' (φ a) := fun a ↦ by
    rw [show T₀ = Points.ofAlgHom k H _ from rfl, Points.toAlgHom_ofAlgHom, ← hC]
    rfl
  have htop : (S.comap (C'.comp (φ : H →ₐ[k] AddMonoidAlgebra k X))) = ⊤ := by
    rw [← top_le_iff, ← V.adjoin_eq_top]
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · change C' (φ (V.c i j)) ∈ S
      rw [← hT]
      change V.mat T₀ i j ∈ S
      rw [V.mat_torusPoint, Matrix.diagonal_apply]
      split_ifs
      · exact (hS i).1
      · exact zero_mem _
    · change C' (φ (antipode k (V.c i j))) ∈ S
      rw [← hT]
      have hinv : V.mat T₀⁻¹ = Matrix.diagonal fun r ↦ t₀ (ofAdd (-V.χ r)) := by
        refine left_inv_eq_right_inv (V.mat_inv_mul T₀) ?_
        rw [V.mat_torusPoint, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext hdinv)
      change T₀.val.ofConv (antipode k (V.c i j)) ∈ S
      rw [← V.mat_inv_apply, hinv, Matrix.diagonal_apply]
      split_ifs
      · obtain ⟨a, haS, ha⟩ := (hS i).2.1
        rwa [show t₀ (ofAdd (-V.χ i)) = a from left_inv_eq_right_inv
          ((mul_comm _ _).trans (hdinv i)) ha]
      · exact zero_mem _
  have hCmem : ∀ a, MvPolynomial.C a ∈ S := fun a ↦ by
    obtain ⟨b, rfl⟩ := F.surjective a
    have : b ∈ S.comap (C'.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) := htop ▸ Algebra.mem_top
    exact this
  -- the root coordinates
  have hXmem : ∀ i, MvPolynomial.X i ∈ S := fun i ↦ by
    by_cases hi : b.IsPos i
    · exact F.mem_of_forall_mat_prod_mem V h S _ lpos hp hp'
        (fun p q ↦ ((hS p).2.2 q).2) i ((hpos i).2 hi)
    · exact F.mem_of_forall_mat_prod_mem V (-h) S _ lneg hn hn'
        (fun p q ↦ ((hS q).2.2 p).1) i ((hneg i).2 hi)
  intro a
  change a ∈ S
  induction a using MvPolynomial.induction_on with
  | C a => exact hCmem a
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (hXmem i)

end HopfAlgebra.RootDecomposition
