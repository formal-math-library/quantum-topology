import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.RepresentationTheory.QuantumGroup.PBW
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic

/-!
# Real points of `GL₂` as a pinned split group

Computations with the split reductive group `GL₂` over `ℝ` (`gl2Split`) and its standard pinning
(`gl2Pinning`): a real point is the matrix of its values on the coordinate functions `x i j`, the
real points of the diagonal torus are the matrices `diag(a, b)`, the one-parameter subgroup of the
simple root is `x_α(t) = (1 t; 0 1)`, and the Weyl group has the single reduced expression `s_α`
of its longest element. A second pinning with the same base, `x'(t) = x_α(-t)`, is constructed.

The last section is about the one-parameter subgroup opposite to `x_α`: a family that is additive
and matched with `x_α` as the lower unitriangular subgroup `x_{-α}(t) = (1 0; t 1)` is, takes the
value `(1 0; -1 1)` at `-1` (`rootPoint_neg_one_eq_of_matched`); the rescaled family
`t ↦ (1 0; 2t 1)` is a root homomorphism that is not matched, and the family
`t ↦ (1 1; t 1 + t)` is matched but not additive.
-/

namespace HopfAlgebra.GL2RealPoints

open ReductivePinningSanity.GL2 RootPairing

/-- The `(i, j)` matrix entry of a real point of `GL₂`. -/
noncomputable abbrev entry (g : Points ℝ (GL2 ℝ) ℝ) (i j : Fin 2) : ℝ := g.val.ofConv (x i j)

/-- The root datum of `GL₂`, with roots `±(e₁ - e₂)`, is reduced. -/
instance gl2Datum_isReduced : (gl2Datum).IsReduced :=
  ⟨fun i j _ => by cases i <;> cases j <;> simp [gl2Datum_root]⟩

/-- The root datum of the split group `GL₂` over `ℝ` is reduced. -/
instance gl2Split_isReduced : (gl2Split (k := ℝ)).rootDatum.IsReduced := gl2Datum_isReduced

/-- The simple reflection of `GL₂` exchanges the two roots. -/
theorem weylGroupToPerm_ofIdx_gl2 (i j : Bool) :
    gl2Datum.weylGroupToPerm (weylGroup.ofIdx gl2Datum i) j = !j := by
  simp only [MonoidHom.domRestrict_apply, Equiv.indexHom_apply, weylGroup.ofIdx,
    Equiv.reflection_indexEquiv]
  cases j <;> rfl

/-- In `GL₂` the only reduced expression of the longest element of the Weyl group is the word
`s_α` of length one. -/
theorem isReducedWordOfLongest_gl2_iff (w : List Bool) :
    gl2Base.IsReducedWordOfLongest w ↔ w = [true] := by
  have hcard : Nat.card {i // gl2Base.IsPos i} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight gl2Base_isPos_iff), Nat.card_eq_fintype_card]
    rfl
  constructor
  · rintro ⟨hs, -, hl⟩
    rw [hcard, List.length_eq_one_iff] at hl
    obtain ⟨a, rfl⟩ := hl
    have := hs a (List.mem_singleton_self a)
    simp only [gl2Base, Finset.mem_singleton] at this
    rw [this]
  · rintro rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_, by rw [hcard]; rfl⟩
    · simp only [List.mem_singleton] at hi
      simp only [gl2Base, Finset.mem_singleton, hi]
    · rw [List.map_singleton, List.prod_singleton, weylGroupToPerm_ofIdx_gl2,
        gl2Base_isPos_iff]
      rw [gl2Base_isPos_iff] at hi
      simp [hi]

/-- A reduced word of the longest element of `GL₂`, in the simple roots of the standard pinning,
is `[α]`. -/
theorem eq_singleton_of_isReducedWordOfLongest {w : List (gl2Pinning (k := ℝ)).base.support}
    (hw : (gl2Pinning (k := ℝ)).base.IsReducedWordOfLongest (w.map fun i => i.1)) :
    w = [⟨true, Finset.mem_singleton_self true⟩] :=
  List.map_injective_iff.mpr Subtype.val_injective
    (((isReducedWordOfLongest_gl2_iff _).1 hw).trans rfl)

/-- The matrix of `x_α(t)` is the upper unitriangular matrix with off-diagonal entry `t`. -/
theorem entry_rootPoint_true (t : ℝ) (i j : Fin 2) :
    entry (rootPoint (rootHomGL2 ℝ true) t) i j = !![1, t; 0, 1] i j := by
  rw [entry, rootPoint_val, rootHomGL2_true_x]
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of `x_{-α}(t)` is the lower unitriangular matrix with off-diagonal entry `t`. -/
theorem entry_rootPoint_false (t : ℝ) (i j : Fin 2) :
    entry (rootPoint (rootHomGL2 ℝ false) t) i j = !![1, 0; t, 1] i j := by
  rw [entry, rootPoint_val, rootHomGL2_false_x]
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of a real point `t` of the torus is the diagonal matrix with entries `t(e₁)` and
`t(e₂)`. -/
theorem entry_torusPoint (t : Multiplicative XG →* ℝ) (i j : Fin 2) :
    entry (torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t) i j =
      !![t (Multiplicative.ofAdd e₁), 0; 0, t (Multiplicative.ofAdd e₂)] i j := by
  rw [entry, torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [AddMonoidAlgebra.lift_single]

/-- The real point `diag(a, b)` of the diagonal torus of `GL₂`, as a homomorphism from the
character lattice: `χ ↦ a^{χ(1,0)} b^{χ(0,1)}`. -/
noncomputable def diagHom (a b : ℝˣ) : Multiplicative XG →* ℝ :=
  (Units.coeHom ℝ).comp
    { toFun := fun χ => a ^ (Multiplicative.toAdd χ (1, 0)) * b ^ (Multiplicative.toAdd χ (0, 1))
      map_one' := by simp
      map_mul' := fun χ ψ => by
        simp only [toAdd_mul, LinearMap.add_apply, zpow_add]
        exact mul_mul_mul_comm _ _ _ _ }

/-- The value of `diagHom a b` at a character `χ` is `a ^ χ (1, 0) * b ^ χ (0, 1)`. -/
theorem diagHom_apply (a b : ℝˣ) (χ : Multiplicative XG) :
    diagHom a b χ = (a : ℝ) ^ (Multiplicative.toAdd χ (1, 0)) *
      (b : ℝ) ^ (Multiplicative.toAdd χ (0, 1)) := by
  simp [diagHom]

/-- The matrix of the identity of `GL₂(ℝ)` is the identity matrix. -/
theorem entry_one (i j : Fin 2) : entry (1 : Points ℝ (GL2 ℝ) ℝ) i j = if i = j then 1 else 0 := by
  rw [entry, Units.val_one, AlgHom.convOne_def]
  change algebraMap ℝ ℝ (Bialgebra.counitAlgHom ℝ (GL2 ℝ) (x i j)) = _
  rw [counit_x]
  split_ifs <;> simp

/-- The matrix of a product of real points of `GL₂` is the product of the matrices. -/
theorem entry_mul (g g' : Points ℝ (GL2 ℝ) ℝ) (i j : Fin 2) :
    entry (g * g') i j = entry g i 0 * entry g' 0 j + entry g i 1 * entry g' 1 j := by
  rw [entry, mul_val, Fin.sum_univ_two]

/-- The root homomorphism `u'(y) = (1 -y; 0 1)` of `GL₂`. -/
noncomputable def rootHomNeg : GL2 ℝ →ₐ[ℝ] Polynomial ℝ :=
  liftGL2 ![![1, -Polynomial.X], ![0, 1]] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
      isUnit_one])

/-- The map `rootHomNeg` sends the coordinate function `x i j` to the `(i, j)` entry of the matrix
`(1 -X; 0 1)`. -/
theorem rootHomNeg_x (i j : Fin 2) :
    rootHomNeg (x i j) = ![![1, -Polynomial.X], ![0, 1]] i j := by
  rw [rootHomNeg, liftGL2_x]

/-- `x'(t) = x_α(-t)`. -/
theorem rootPoint_rootHomNeg (t : ℝ) :
    rootPoint rootHomNeg t = rootPoint (rootHomGL2 ℝ true) (-t) := by
  refine point_ext fun i j => ?_
  rw [rootPoint_val, rootPoint_val, rootHomNeg_x, rootHomGL2_true_x]
  fin_cases i <;> fin_cases j <;> simp

/-- `u'` is a root homomorphism for the simple root `α = e₁ - e₂`. -/
theorem isRootHom_rootHomNeg :
    IsRootHom (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) (gl2Datum.root true)
      rootHomNeg := by
  refine ⟨fun p => ⟨Polynomial.aeval (-x 0 1) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, map_neg, rootHomNeg_x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
    exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val]
    fin_cases i <;> fin_cases j <;> simp [rootHomNeg_x]
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint ℝ XG (Multiplicative.ofAdd (gl2Datum.root true)) *
        universalTorusPoint ℝ XG (Multiplicative.ofAdd e₂) =
        universalTorusPoint ℝ XG (Multiplicative.ofAdd e₁) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      simp [gl2Datum_root]
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp [rootHomNeg_x, AddMonoidAlgebra.lift_single] at hα ⊢
    linear_combination Polynomial.X * hα

/-- A second pinning of `GL₂` over `ℝ` with the same base (the same Borel subgroups and torus) as
`gl2Pinning`, whose one-parameter subgroup is `x'(t) = x_α(-t)`. -/
noncomputable def gl2PinningNeg : (gl2Split (k := ℝ)).Pinning :=
  ⟨gl2Base, fun _ => rootHomNeg, fun i => by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = true := Finset.mem_singleton.mp hi
    exact isRootHom_rootHomNeg⟩

section Opposite

open Polynomial

/-- A real polynomial `P` with `P(-1/u) = α u + β` for all `u ≠ 0` has `α = 0` and `P(0) = β`. -/
theorem eval_zero_of_eval_neg_inv {P : ℝ[X]} {α β : ℝ}
    (h : ∀ u : ℝ, u ≠ 0 → P.eval (-u⁻¹) = α * u + β) : α = 0 ∧ P.eval 0 = β := by
  have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  have key : ∀ s : ℝ, 0 < s → P.eval s = -α * s⁻¹ + β := by
    intro s hs
    have := h (-s⁻¹) (by simpa using hs.ne')
    simp only [inv_neg, neg_neg, inv_inv] at this
    rw [this]
    ring
  have hQ : X * P + C α - C β * X = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => ?_)
    have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_add, eval_mul, eval_X, eval_C,
      key s hs]
    field_simp
    ring
  have hα : α = 0 := by
    have := congrArg (Polynomial.eval 0) hQ
    simpa using this
  refine ⟨hα, ?_⟩
  subst hα
  have hP : P - C β = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => ?_)
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, key s hs]
    ring
  have := congrArg (Polynomial.eval 0) hP
  simpa [sub_eq_zero] using this

/-- Evaluation of real Laurent polynomials at a nonzero real number. -/
noncomputable def evalUnit (u : ℝˣ) : LaurentPolynomial ℝ →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℤ ((Units.coeHom ℝ).comp (zpowersHom ℝˣ u))

/-- Evaluation at a nonzero real number `u` sends the variable of the Laurent polynomials to `u`. -/
theorem evalUnit_universalUnit (u : ℝˣ) :
    evalUnit u (universalUnit ℝ : LaurentPolynomial ℝ) = u := by
  change AddMonoidAlgebra.lift ℝ ℝ ℤ ((Units.coeHom ℝ).comp (zpowersHom ℝˣ u))
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℝ)) = u
  rw [AddMonoidAlgebra.lift_single]
  simp

/-- A real `2 × 2` matrix `(a b; c d)` that is idempotent and invertible is the identity. -/
theorem eq_one_of_idempotent {a b c d e : ℝ} (h1 : a = a * a + b * c) (h2 : b = a * b + b * d)
    (h3 : c = c * a + d * c) (h4 : d = c * b + d * d) (he : (a * d - b * c) * e = 1) :
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  have hne : a + d ≠ 1 := by
    intro h
    have h0 : a * d - b * c = 0 := by linear_combination h1 + a * h
    rw [h0, zero_mul] at he
    exact zero_ne_one he
  have hne' : a + d - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hb : b = 0 := by
    have : b * (a + d - 1) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_right hne'
  have hc : c = 0 := by
    have : c * (a + d - 1) = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp this).resolve_right hne'
  subst hb hc
  simp only [mul_zero, add_zero, sub_zero, zero_add] at h1 h4 he
  have ha0 : a ≠ 0 := by rintro rfl; simp at he
  have hd0 : d ≠ 0 := by rintro rfl; simp at he
  refine ⟨?_, rfl, rfl, ?_⟩
  · have : a * (a - 1) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0)
  · have : d * (d - 1) = 0 := by linear_combination -h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd0)

/-- The matrix of a one-parameter subgroup of `GL₂` at the parameter `0` is the identity. -/
theorem eval_zero_of_add (v : GL2 ℝ →ₐ[ℝ] ℝ[X])
    (hadd : rootPoint v (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      rootPoint v (MvPolynomial.X 0) * rootPoint v (MvPolynomial.X 1)) :
    (v (x 0 0)).eval 0 = 1 ∧ (v (x 0 1)).eval 0 = 0 ∧ (v (x 1 0)).eval 0 = 0 ∧
      (v (x 1 1)).eval 0 = 1 := by
  have key : ∀ i j, (v (x i j)).eval 0 =
      (v (x i 0)).eval 0 * (v (x 0 j)).eval 0 + (v (x i 1)).eval 0 * (v (x 1 j)).eval 0 := by
    intro i j
    have h := congrArg
      (fun p : Points ℝ (GL2 ℝ) (MvPolynomial (Fin 2) ℝ) => p.val.ofConv (x i j)) hadd
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val] at h
    have h2 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℝ))) h
    simp only [map_add, map_mul, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
      add_zero, Polynomial.coe_aeval_eq_eval] at h2
    exact h2
  have hdet := congrArg (fun p => (v p).eval 0) (det_mul_dinv (k := ℝ))
  simp only [map_mul, map_sub, map_one, eval_mul, eval_sub, eval_one] at hdet
  exact eq_one_of_idempotent (key 0 0) (key 0 1) (key 1 0) (key 1 1) hdet

/-- Uniqueness of the opposite one-parameter subgroup of `GL₂` at the parameter `-1`: a
one-parameter family `v` that is additive and matched with `x_α` (the upper unitriangular
subgroup) takes at `-1` the value `(1 0; -1 1)` of the lower unitriangular subgroup. -/
theorem rootPoint_neg_one_eq_of_matched (v : GL2 ℝ →ₐ[ℝ] ℝ[X])
    (hadd : rootPoint v (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      rootPoint v (MvPolynomial.X 0) * rootPoint v (MvPolynomial.X 1))
    (hm : rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint v (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl2Datum.coroot' true) (universalUnit ℝ)) *
        (rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ) *
          rootPoint v (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ))) :
    rootPoint v (-1 : ℝ) = rootPoint (rootHomGL2 ℝ false) (-1 : ℝ) := by
  obtain ⟨hA0, hB0, hC0, hD0⟩ := eval_zero_of_add v hadd
  have e : ∀ (i j : Fin 2) (u : ℝˣ), evalUnit u
      ((rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint v (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ)).val.ofConv (x i j)) =
      evalUnit u ((torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl2Datum.coroot' true) (universalUnit ℝ)) *
        (rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ) *
          rootPoint v (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ))).val.ofConv (x i j)) :=
    fun i j u => by rw [hm]
  have e10 := e 1 0
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x] at e10
  simp [rootHomGL2_true_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
    ← Polynomial.aeval_algHom_apply, evalUnit_universalUnit, Polynomial.coe_aeval_eq_eval] at e10
  have e11 := e 1 1
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x] at e11
  simp [rootHomGL2_true_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
    ← Polynomial.aeval_algHom_apply, evalUnit_universalUnit, Polynomial.coe_aeval_eq_eval] at e11
  have e00 := e 0 0
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x] at e00
  simp [rootHomGL2_true_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
    ← Polynomial.aeval_algHom_apply, evalUnit_universalUnit, Polynomial.coe_aeval_eq_eval] at e00
  have e01 := e 0 1
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x] at e01
  simp [rootHomGL2_true_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
    ← Polynomial.aeval_algHom_apply, evalUnit_universalUnit, Polynomial.coe_aeval_eq_eval] at e01
  have hA := eval_zero_of_eval_neg_inv (P := v (x 0 0))
    (α := eval (-1) (v (x 0 0)) + eval (-1) (v (x 1 0))) (β := -eval (-1) (v (x 1 0)))
    (fun u hu => by
      have h1 := e10 (Units.mk0 u hu)
      have h2 := e00 (Units.mk0 u hu)
      simp only [Units.val_mk0] at h1 h2
      rw [h1, ← mul_assoc, mul_inv_cancel₀ hu, one_mul] at h2
      linear_combination h2)
  obtain ⟨hac, hc⟩ := hA
  rw [hA0] at hc
  have hB := eval_zero_of_eval_neg_inv (P := v (x 0 1))
    (α := eval (-1) (v (x 0 1)) + eval (-1) (v (x 1 1)) + eval (-1) (v (x 1 0)))
    (β := -(eval (-1) (v (x 1 0)) + eval (-1) (v (x 1 1))))
    (fun u hu => by
      have h1 := e10 (Units.mk0 u hu)
      have h2 := e00 (Units.mk0 u hu)
      have h3 := e11 (Units.mk0 u hu)
      have h4 := e01 (Units.mk0 u hu)
      simp only [Units.val_mk0] at h1 h2 h3 h4
      rw [h1] at h2 h3 h4
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at h2 h4
      rw [mul_comm u⁻¹, mul_assoc, inv_mul_cancel₀ hu, mul_one] at h3
      have h7 : u * (u⁻¹ * (eval (-1) (v (x 1 0)) + eval (-1) (v (x 1 1)))) =
          eval (-1) (v (x 1 0)) + eval (-1) (v (x 1 1)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      linear_combination h4 - u * h2 - u * h3 + (u - u * u) * hac - h7)
  obtain ⟨hbdc, hcd⟩ := hB
  rw [hB0] at hcd
  have hc' : eval (-1) (v (x 1 0)) = -1 := by linear_combination hc
  have ha' : eval (-1) (v (x 0 0)) = 1 := by linear_combination hac - hc
  have hd' : eval (-1) (v (x 1 1)) = 1 := by linear_combination hcd - hc
  have hb' : eval (-1) (v (x 0 1)) = 0 := by linear_combination hbdc - hcd
  refine point_ext fun i j => ?_
  rw [rootPoint_val, rootPoint_val, rootHomGL2_false_x, Polynomial.coe_aeval_eq_eval]
  fin_cases i <;> fin_cases j <;> simp [ha', hb', hc', hd']

/-- The lower unitriangular subgroup `x_{-α}(t) = (1 0; t 1)` is a root homomorphism for the root
`-α` of `GL₂`. -/
theorem isRootHom_lower :
    IsRootHom (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) (-gl2Datum.root true)
      (rootHomGL2 ℝ false) := by
  have h := isRootHom_gl2 (k := ℝ) false
  have e : gl2Datum.root false = -gl2Datum.root true := by
    simp [gl2Datum_root]
  rw [e] at h
  exact h

/-- The lower unitriangular subgroup `x_{-α}` is matched with the upper one `x_α`:
`x_α(T) x_{-α}(-T⁻¹) x_α(T) = α^∨(T) · x_α(1) x_{-α}(-1) x_α(1)` over the Laurent polynomials. -/
theorem matched_lower :
    rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint (rootHomGL2 ℝ false) (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl2Datum.coroot' true) (universalUnit ℝ)) *
        (rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ false) (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ)) := by
  have h := coroot_gl2 (k := ℝ) true
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The variable `T` of the Laurent polynomials is not `1`. -/
theorem universalUnit_ne_one :
    ((universalUnit ℝ : (LaurentPolynomial ℝ)ˣ) : LaurentPolynomial ℝ) ≠ 1 := by
  intro h
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) = LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero]
    exact h
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact absurd h2 (by decide)

/-- The rescaled lower unitriangular one-parameter subgroup `t ↦ (1 0; 2t 1)` of `GL₂`. -/
noncomputable def scaledLower : GL2 ℝ →ₐ[ℝ] ℝ[X] :=
  liftGL2 ![![1, 0], ![2 * X, 1]] (by simp)

/-- The map `scaledLower` sends the coordinate function `x i j` to the `(i, j)` entry of the matrix
`(1 0; 2X 1)`. -/
theorem scaledLower_x (i j : Fin 2) :
    scaledLower (x i j) = ![![1, 0], ![2 * X, 1]] i j := by
  rw [scaledLower, liftGL2_x]

/-- `t ↦ (1 0; 2t 1)` is a root homomorphism for the root `-α` of `GL₂`. -/
theorem isRootHom_scaledLower :
    IsRootHom (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) (-gl2Datum.root true)
      scaledLower := by
  refine ⟨fun p => ⟨Polynomial.aeval ((2⁻¹ : ℝ) • x 1 0) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, map_smul, scaledLower_x]
    have : (2⁻¹ : ℝ) • (![![(1 : ℝ[X]), 0], ![2 * X, 1]] 1 0) = X := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Algebra.smul_def, ← mul_assoc]
      have : algebraMap ℝ ℝ[X] 2⁻¹ * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℝ ℝ[X]) 2, ← map_mul]
        norm_num
      rw [this, one_mul]
    rw [this]
    exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val]
    fin_cases i <;> fin_cases j <;> simp [scaledLower_x, map_ofNat] <;> ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint ℝ XG (Multiplicative.ofAdd (-gl2Datum.root true)) *
        universalTorusPoint ℝ XG (Multiplicative.ofAdd e₁) =
        universalTorusPoint ℝ XG (Multiplicative.ofAdd e₂) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      simp [gl2Datum_root]
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp [scaledLower_x, AddMonoidAlgebra.lift_single, map_ofNat] at hα ⊢
    linear_combination (-2 * Polynomial.X) * hα

/-- `t ↦ (1 0; 2t 1)` is not matched with the upper unitriangular subgroup `x_α` of `GL₂`. -/
theorem not_matched_scaledLower :
    ¬ (rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint scaledLower (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl2Datum.coroot' true) (universalUnit ℝ)) *
        (rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ) *
          rootPoint scaledLower (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ))) := by
  intro h
  have h00 := congrArg
    (fun p : Points ℝ (GL2 ℝ) (LaurentPolynomial ℝ) => p.val.ofConv (x 0 0)) h
  have hU : ((universalUnit ℝ : (LaurentPolynomial ℝ)ˣ) : LaurentPolynomial ℝ) *
      ↑(universalUnit ℝ)⁻¹ = 1 := Units.mul_inv _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x] at h00
  simp [rootHomGL2_true_x, scaledLower_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
    map_ofNat] at h00
  exact universalUnit_ne_one (by linear_combination h00 + 2 * hU)

/-- The family `t ↦ (1 0; t 1) (1 1; 0 1) = (1 1; t 1 + t)` of elements of `GL₂`. -/
noncomputable def shiftedLower : GL2 ℝ →ₐ[ℝ] ℝ[X] :=
  liftGL2 ![![1, 1], ![X, 1 + X]] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [add_sub_cancel_right]
    exact isUnit_one)

/-- The map `shiftedLower` sends the coordinate function `x i j` to the `(i, j)` entry of the matrix
`(1 1; X 1 + X)`. -/
theorem shiftedLower_x (i j : Fin 2) :
    shiftedLower (x i j) = ![![1, 1], ![X, 1 + X]] i j := by
  rw [shiftedLower, liftGL2_x]

/-- The family `t ↦ (1 1; t 1 + t)` is not additive: it is not a one-parameter subgroup. -/
theorem not_add_shiftedLower :
    ¬ (rootPoint shiftedLower (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      rootPoint shiftedLower (MvPolynomial.X 0) * rootPoint shiftedLower (MvPolynomial.X 1)) := by
  intro h
  have h01 := congrArg
    (fun p : Points ℝ (GL2 ℝ) (MvPolynomial (Fin 2) ℝ) => p.val.ofConv (x 0 1)) h
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val] at h01
  simp [shiftedLower_x] at h01
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℝ))) h01
  simp at h2

/-- The family `t ↦ (1 1; t 1 + t)` satisfies the matching law with the upper unitriangular
subgroup `x_α` of `GL₂`. -/
theorem matched_shiftedLower :
    rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint shiftedLower (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL2 ℝ true) (universalUnit ℝ : LaurentPolynomial ℝ) =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl2Datum.coroot' true) (universalUnit ℝ)) *
        (rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ) *
          rootPoint shiftedLower (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL2 ℝ true) (1 : LaurentPolynomial ℝ)) := by
  refine point_ext fun i j => ?_
  have hX : ((universalUnit ℝ : (LaurentPolynomial ℝ)ˣ) : LaurentPolynomial ℝ) *
      ↑(universalUnit ℝ)⁻¹ = 1 := Units.mul_inv _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, shiftedLower_x, AddMonoidAlgebra.lift_single, cocharacterPoint] <;>
    first | ring1 | linear_combination hX | linear_combination -hX

end Opposite

end HopfAlgebra.GL2RealPoints
