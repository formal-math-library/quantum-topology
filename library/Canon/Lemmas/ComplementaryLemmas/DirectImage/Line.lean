import Canon.Lemmas.ComplementaryLemmas.DirectImage.RightExact
import Canon.Lemmas.ComplementaryLemmas.DirectImage.TwoTerm
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The direct image of the functions along the map from the line to the point

The functions on the line are the differential operators modulo the left multiples of `∂`. So the
left derived functors of the direct image along the map to the point are the homology of the complex
`k[x] → k[x]` given by the derivative: the first one takes the functions on the line to the
functions on the point (`nonempty_directImageCohomology_line_iso`), and the other ones take them to
zero (`isZero_directImageCohomology_line`).
-/

noncomputable section

open CategoryTheory MulOpposite Polynomial

universe u

namespace ComplementaryLemmas.DirectImage

section functions

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The functions as a module over the differential operators. -/
abbrev functionModule : ModuleCat.{u} (Algebra.diffOp k A) :=
  ModuleCat.of (Algebra.diffOp k A) A

/-- The differential operators as a module over themselves. -/
abbrev operatorModule : ModuleCat.{u} (Algebra.diffOp k A) :=
  ModuleCat.of (Algebra.diffOp k A) (Algebra.diffOp k A)

/-- The map from operators to functions that takes an operator to its value at one. -/
def valueAtOne : operatorModule k A ⟶ functionModule k A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton _ A 1)

/-- Multiplication with an operator from the right. -/
def mulRight (P : Algebra.diffOp k A) : operatorModule k A ⟶ operatorModule k A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ P)

end functions

section line

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
variable {k} in
/-- Every polynomial is a derivative, in characteristic zero. -/
theorem exists_derivative_eq [CharZero k] (p : k[X]) : ∃ q : k[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add_one, div_mul_cancel₀]
    exact Nat.cast_add_one_ne_zero n

omit [CharZero k] in
/-- The derivative `∂` as a differential operator on the line. -/
abbrev lineDeriv : Algebra.diffOp k k[X] := derOp derivative'

/-- Every operator on the line is the sum of a function and a left multiple of `∂`. -/
theorem exists_eq_funOp_add (P : Algebra.diffOp k k[X]) :
    ∃ Q : Algebra.diffOp k k[X], P = funOp k (P.1 1) + Q * lineDeriv k := by
  induction P using diffOp_induction with
  | one => exact ⟨0, by rw [zero_mul, add_zero]; exact funOp_one.symm⟩
  | add P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    have h1 : funOp k ((P + Q).1 1) = funOp k (P.1 1) + funOp k (Q.1 1) :=
      Subtype.ext (map_add (Algebra.lmul k k[X]) _ _)
    exact ⟨P' + Q', by rw [h1, add_mul, add_add_add_comm, ← hP', ← hQ']⟩
  | fun_mul a P hP =>
    obtain ⟨Q, hQ⟩ := hP
    have h1 : funOp k ((funOp k a * P).1 1) = funOp k a * funOp k (P.1 1) := funOp_mul _ _
    exact ⟨funOp k a * Q, by rw [h1, mul_assoc, ← mul_add, ← hQ]⟩
  | der_mul θ P hP =>
    obtain ⟨Q, hQ⟩ := hP
    have h1 : θ = θ X • (derivative' : Derivation k k[X] k[X]) := derivation_ext (by simp)
    have h2 : derOp θ = funOp k (θ X) * lineDeriv k :=
      Subtype.ext (LinearMap.ext fun b => DFunLike.congr_fun h1 b)
    have h3 : derOp θ * funOp k (P.1 1) =
        funOp k (P.1 1) * derOp θ + funOp k ((derOp θ * P).1 1) :=
      Subtype.ext (derEnd_mul_lmul θ (P.1 1))
    refine ⟨derOp θ * Q + funOp k (P.1 1) * funOp k (θ X), ?_⟩
    conv_lhs => rw [hQ, mul_add, h3]
    rw [add_mul, mul_assoc _ _ (lineDeriv k), mul_assoc _ _ (lineDeriv k), ← h2]
    abel

/-- The sequence `D → D → k[x]`, given by multiplication with `∂` from the right and by the value at
one. -/
def lineSequence : ShortComplex (ModuleCat.{u} (Algebra.diffOp k k[X])) :=
  .mk (mulRight k k[X] (lineDeriv k)) (valueAtOne k k[X]) <| by
    refine ModuleCat.hom_ext (LinearMap.ext fun P => ?_)
    change P.1 (derivative 1) = 0
    rw [derivative_one, map_zero]

instance : Projective (lineSequence k).X₁ := inferInstanceAs (Projective (operatorModule k k[X]))

instance : Projective (lineSequence k).X₂ := inferInstanceAs (Projective (operatorModule k k[X]))

/-- The functions on the line are the operators modulo the left multiples of `∂`, and no operator
is killed by `∂`. -/
theorem shortExact_lineSequence : (lineSequence k).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun P hP => by
    obtain ⟨Q, hQ⟩ := exists_eq_funOp_add k P
    change P.1 1 = 0 at hP
    have h1 : funOp k (0 : k[X]) = 0 := Subtype.ext (map_zero (Algebra.lmul k k[X]))
    rw [hP, h1, zero_add] at hQ
    exact ⟨Q, hQ.symm⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun P hP =>
    Subtype.ext <| LinearMap.ext fun p => by
      obtain ⟨q, rfl⟩ := exists_derivative_eq p
      exact congrArg (fun P => P.1 q) hP
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun p => ⟨funOp k p, mul_one (M := k[X]) p⟩

end line

section point

variable {k : Type u} [Field k] {s : Algebra.SideChange k k[X]} {t : Algebra.SideChange k k}

/-- An operator on the point is a scalar. -/
theorem symm_adjoint_point (Q : Algebra.diffOp k k) : t.adjoint.symm Q = op Q := by
  rw [AlgEquiv.symm_apply_eq]
  refine (t.adjoint_of_mul (Q.1 1) Q fun c => ?_).symm
  rw [← mul_one c, ← smul_eq_mul, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- A polynomial as an operator from the functions on the point. -/
def pointOp (s : Algebra.SideChange k k[X]) (t : Algebra.SideChange k k) :
    k[X] →+ Algebra.TransferLeft s t (Algebra.ofId k k[X]) where
  toFun q := ⟨LinearMap.toSpanSingleton k k[X] q, Submodule.mem_iSup_of_mem 1 <|
    (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun c => ?_
      simp [Algebra.diffOpCommutator, Algebra.ofId_apply, Algebra.smul_def, mul_assoc]⟩
  map_zero' := Subtype.ext <| LinearMap.ext_ring <| smul_zero (1 : k)
  map_add' p q := Subtype.ext <| LinearMap.ext_ring <| smul_add (1 : k) p q

theorem pointOp_apply_one (q : k[X]) : (pointOp s t q).1 1 = q := one_smul k q

theorem eq_pointOp (T : Algebra.TransferLeft s t (Algebra.ofId k k[X])) :
    T = pointOp s t (T.1 1) :=
  Subtype.ext <| LinearMap.ext_ring (pointOp_apply_one _).symm

/-- An operator of the line acts on `k[x]`, from the right, by its transpose. -/
theorem op_smul_pointOp (P : Algebra.diffOp k k[X]) (q : k[X]) :
    op P • pointOp s t q = pointOp s t ((s.adjoint (op P)).1 q) := by
  refine (eq_pointOp _).trans (congrArg _ ?_)
  change (s.adjoint (op P)).1 ((1 : k) • q) = _
  rw [one_smul]

end point

section regular

variable {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]

/-- The tensor product of a bimodule with the ring itself maps to the bimodule. -/
def balancedRegular :
    (ModuleCat.balancedTensor (D := D) (E := E) T).obj (ModuleCat.of D D) →ₗ[E] T :=
  balancedLift (M := ModuleCat.of D D)
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun d : D => op d • t) fun _ _ => add_smul _ _ t)
      fun t s => AddMonoidHom.ext fun d : D => smul_add (op d) t s)
    (fun e t d => (smul_comm e (op (show D from d)) t).symm)
    fun d t m => (mul_smul (op (show D from m)) (op d) t).symm

theorem balancedMk_balancedRegular
    (x : (ModuleCat.balancedTensor (D := D) (E := E) T).obj (ModuleCat.of D D)) :
    balancedMk (M := ModuleCat.of D D) (balancedRegular x) (1 : D) = x := by
  induction x using balanced_induction with
  | zero => exact (congrArg (balancedMk · _) (map_zero balancedRegular)).trans (zero_balancedMk _)
  | mk t d =>
    exact (balancedMk_smul (M := ModuleCat.of D D) (show D from d) t (1 : D)).symm.trans
      (congrArg (balancedMk t) (mul_one (show D from d)))
  | add x y hx hy =>
    exact (congrArg (balancedMk · _) (map_add balancedRegular x y)).trans
      ((add_balancedMk _ _ _).trans (congrArg₂ (· + ·) hx hy))

end regular

section line

variable {k : Type u} [Field k] {s : Algebra.SideChange k k[X]} (t : Algebra.SideChange k k)
  (hs : s.adjoint (op (lineDeriv k)) = -lineDeriv k)

section

variable (s)

/-- A polynomial as an element of the direct image of the operators on the line. -/
def pointMk (q : k[X]) :
    (Algebra.directImage s t (Algebra.ofId k k[X])).obj (operatorModule k k[X]) :=
  balancedMk (M := operatorModule k k[X]) (pointOp s t q) (1 : Algebra.diffOp k k[X])

theorem pointMk_zero : pointMk s t 0 = 0 := by
  rw [pointMk, map_zero]
  exact zero_balancedMk _

theorem exists_pointMk_eq
    (x : (Algebra.directImage s t (Algebra.ofId k k[X])).obj (operatorModule k k[X])) :
    ∃ q, pointMk s t q = x :=
  ⟨(balancedRegular x).1 1, (congrArg (balancedMk (M := operatorModule k k[X]) · _)
    (eq_pointOp _).symm).trans (balancedMk_balancedRegular x)⟩

theorem pointMk_injective : Function.Injective (pointMk s t) := by
  refine Function.LeftInverse.injective (g := fun x => (balancedRegular x).1 1) fun q => ?_
  exact (congrArg (fun T : Algebra.TransferLeft s t (Algebra.ofId k k[X]) => T.1 1)
    (one_smul (Algebra.diffOp k k[X])ᵐᵒᵖ (pointOp s t q))).trans (pointOp_apply_one q)

/-- The constant functions in the direct image of the operators on the line. -/
def constantMap : functionModule k k ⟶
    (Algebra.directImage s t (Algebra.ofId k k[X])).obj (operatorModule k k[X]) :=
  ModuleCat.ofHom
    { toFun := fun c => pointMk s t (C c)
      map_add' := fun c d => by
        rw [C_add, pointMk, map_add, add_balancedMk]
        rfl
      map_smul' := fun Q c => by
        have h1 : Q • pointOp s t (C c) = pointOp s t (C (Q.1 c)) := by
          refine (eq_pointOp _).trans (congrArg _ ?_)
          change (pointOp s t (C c)).1 ((t.adjoint.symm Q).unop.1 1) = _
          rw [symm_adjoint_point]
          change Q.1 1 • C c = _
          rw [smul_C, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        exact congrArg (balancedMk (M := operatorModule k k[X]) · (1 : Algebra.diffOp k k[X]))
          h1.symm }

end

include hs

/-- Multiplication of the operators with `∂` from the right is minus the derivative on the direct
image. -/
theorem map_mulRight_pointMk (p : k[X]) :
    ((Algebra.directImage s t (Algebra.ofId k k[X])).map (mulRight k k[X] (lineDeriv k))).hom
      (pointMk s t p) = pointMk s t (-derivative p) := by
  have h1 : op (lineDeriv k) • pointOp s t p = pointOp s t (-derivative p) := by
    rw [op_smul_pointOp, hs]
    rfl
  have h2 := balancedMk_smul (E := Algebra.diffOp k k) (M := operatorModule k k[X]) (lineDeriv k)
    (pointOp s t p) (1 : Algebra.diffOp k k[X])
  rw [h1] at h2
  refine Eq.trans ?_ h2
  exact congrArg (balancedMk (M := operatorModule k k[X]) (pointOp s t p))
    ((one_mul (lineDeriv k)).trans (mul_one (lineDeriv k)).symm)

/-- Every polynomial is a derivative, so multiplication with `∂` from the right is onto on the
direct image of the operators. -/
theorem epi_map_mulRight [CharZero k] :
    Epi ((Algebra.directImage s t (Algebra.ofId k k[X])).map (mulRight k k[X] (lineDeriv k))) :=
  (ModuleCat.epi_iff_surjective _).2 fun x => by
    obtain ⟨q, rfl⟩ := exists_pointMk_eq s t x
    obtain ⟨p, rfl⟩ := exists_derivative_eq q
    exact ⟨pointMk s t (-p), by rw [map_mulRight_pointMk t hs, derivative_neg, neg_neg]⟩

/-- The direct image functor along the map from the line to the point takes the functions to zero,
because every polynomial is a derivative. -/
theorem isZero_directImage_line [CharZero k] : Limits.IsZero
    ((Algebra.directImage s t (Algebra.ofId k k[X])).obj (functionModule k k[X])) := by
  have := epi_map_mulRight t hs
  have : Epi (valueAtOne k k[X]) := (shortExact_lineSequence k).epi_g
  refine Limits.IsZero.of_epi_eq_zero
    ((Algebra.directImage s t (Algebra.ofId k k[X])).map (valueAtOne k k[X])) ?_
  rw [← cancel_epi ((Algebra.directImage s t (Algebra.ofId k k[X])).map
    (mulRight k k[X] (lineDeriv k))), ← Functor.map_comp, Limits.comp_zero]
  exact (congrArg _ (lineSequence k).zero).trans (Functor.map_zero _ _ _)

/-- The constants are the kernel of the multiplication with `∂` from the right. -/
theorem exists_constantMap_eq [CharZero k]
    {x : (Algebra.directImage s t (Algebra.ofId k k[X])).obj (operatorModule k k[X])}
    (hx : ((Algebra.directImage s t (Algebra.ofId k k[X])).map
      (mulRight k k[X] (lineDeriv k))).hom x = 0) : ∃ c, (constantMap s t).hom c = x := by
  obtain ⟨q, rfl⟩ := exists_pointMk_eq s t x
  have h1 : derivative q = 0 := neg_eq_zero.1 <| pointMk_injective s t <|
    ((map_mulRight_pointMk t hs q).symm.trans hx).trans (pointMk_zero s t).symm
  exact ⟨q.coeff 0, congrArg (pointMk s t)
    (eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h1)).symm⟩

/-- The first left derived functor of the direct image along the map from the line to the point
takes the functions on the line to the functions on the point. -/
theorem nonempty_directImageCohomology_line_iso [CharZero k] :
    Nonempty ((Algebra.directImageCohomology s t (Algebra.ofId k k[X]) 1).obj
      (functionModule k k[X]) ≅ functionModule k k) := by
  let F := Algebra.directImage s t (Algebra.ofId k k[X])
  have w : constantMap s t ≫ F.map (mulRight k k[X] (lineDeriv k)) = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun c => (map_mulRight_pointMk t hs (C c)).trans <| by
      rw [derivative_C, neg_zero, pointMk_zero]
      rfl
  have h : (ShortComplex.mk _ _ w).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => exists_constantMap_eq t hs hx
  have : Mono (constantMap s t) :=
    (ModuleCat.mono_iff_injective _).2 fun c d e => C_injective (pointMk_injective s t e)
  have e₁ : (F.leftDerived 1).obj (lineSequence k).X₃ ≅ Limits.kernel (F.map (lineSequence k).f) :=
    leftDerivedOneIso F (shortExact_lineSequence k)
  have e₂ : Limits.kernel (F.map (mulRight k k[X] (lineDeriv k))) ≅ functionModule k k :=
    (Limits.kernelIsKernel _).conePointUniqueUpToIso h.fIsKernel
  have e₃ : (F.leftDerived 1).obj (functionModule k k[X]) ≅
      Limits.kernel (F.map (mulRight k k[X] (lineDeriv k))) := e₁
  exact ⟨e₃ ≪≫ e₂⟩

/-- The other left derived functors of the direct image along the map from the line to the point
take the functions on the line to zero. -/
theorem isZero_directImageCohomology_line [CharZero k] {i : ℕ} (hi : i ≠ 1) :
    Limits.IsZero ((Algebra.directImageCohomology s t (Algebra.ofId k k[X]) i).obj
      (functionModule k k[X])) := by
  let F := Algebra.directImage s t (Algebra.ofId k k[X])
  match i with
  | 0 => exact (isZero_directImage_line t hs).of_iso (F.leftDerivedZeroIsoSelf.app _)
  | 1 => exact absurd rfl hi
  | i + 2 =>
    have h : Limits.IsZero ((F.leftDerived (i + 2)).obj (lineSequence k).X₃) :=
      isZero_leftDerived_add_two F (shortExact_lineSequence k) i
    exact h

end line

end ComplementaryLemmas.DirectImage
