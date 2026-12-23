/-
The Jacobian of the equations of a surface group at an irreducible representation.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.PresentedRepRing
import Canon.Lemmas.CharacterVariety.SurfaceGroup.TraceWords
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Jacobian of the equations of a surface group

The representations of the surface group of genus `g` in `SL₂(ℂ)` are the zeros of `2 g + 3`
polynomials in the entries of `2 g` matrices. At a representation that commutes with scalar matrices
only, their Jacobian is surjective: the derivative of the relator in a direction that keeps the
determinants is the value of a cocycle, and these values are all the matrices of trace zero.

## Main definitions

* `ComparisonTheorems.GoldmanBracket.conjugation φ`: the conjugation by the values of `φ`, on matrices.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_relatorDifferential_eq`: the values of the cocycles at the
  relator.
* `ComparisonTheorems.GoldmanBracket.exists_cocycle_map_dirDeriv`: the derivatives of the matrices of
  words are the values of a cocycle.
* `ComparisonTheorems.GoldmanBracket.surjective_jacobian_surfaceEquations`: the Jacobian is surjective.
-/

open Matrix MvPolynomial CharacterVariety
open Surface (surfaceRelator)

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {k : Type*} [Field k]

/-- The value of a polynomial at the point `x + ε v` over the dual numbers. -/
theorem aeval_dualNumber {σ : Type*} [Fintype σ] (x v : σ → k) (p : MvPolynomial σ k) :
    aeval (fun s => (TrivSqZeroExt.inl (x s) + TrivSqZeroExt.inr (v s) : DualNumber k)) p =
      TrivSqZeroExt.inl (eval x p) + TrivSqZeroExt.inr (dirDeriv x v p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [dirDeriv_apply]
    rfl
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  | mul_X p n hp =>
    rw [map_mul, hp, aeval_X]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [dirDeriv_mul, dirDeriv_X]

section Conjugation

variable {Γ : Type*} [Group Γ] (φ : Γ →* SpecialLinearGroup (Fin 2) k)

/-- The conjugation of matrices by the values of a homomorphism to `SL₂`. -/
def conjugation : Representation k Γ (Matrix (Fin 2) (Fin 2) k) :=
  (Representation.ofDistribMulAction k (ConjAct (Matrix (Fin 2) (Fin 2) k)ˣ)
    (Matrix (Fin 2) (Fin 2) k)).comp
    (ConjAct.toConjAct.toMonoidHom.comp (SpecialLinearGroup.toGL.comp φ))

/-- The conjugation of a matrix, written out. -/
theorem conjugation_apply (w : Γ) (X : Matrix (Fin 2) (Fin 2) k) :
    conjugation φ w X = (φ w).1 * X * (φ w)⁻¹.1 :=
  rfl

/-- The matrix of the inverse is a left inverse. -/
theorem coe_inv_mul (w : Γ) : (φ w)⁻¹.1 * (φ w).1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- The matrix of the inverse is a right inverse. -/
theorem coe_mul_inv (w : Γ) : (φ w).1 * (φ w)⁻¹.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

variable {φ}

/-- For a representation that commutes with scalar matrices only, the cocycles with values of trace
zero take every value of trace zero at a product of commutators of generators. -/
theorem exists_relatorDifferential_eq (h2 : (2 : k) ≠ 0) {g : ℕ} (a b : Fin g → Γ)
    (hφ : ∀ X : Matrix (Fin 2) (Fin 2) k, (∀ i, (φ (a i)).1 * X = X * (φ (a i)).1) →
      (∀ i, (φ (b i)).1 * X = X * (φ (b i)).1) → ∃ t : k, X = t • 1)
    {z : Matrix (Fin 2) (Fin 2) k} (hz : z.trace = 0) :
    ∃ ξ : (Fin g → Matrix (Fin 2) (Fin 2) k) × (Fin g → Matrix (Fin 2) (Fin 2) k),
      (∀ i, (ξ.1 i).trace = 0) ∧ (∀ i, (ξ.2 i).trace = 0) ∧
        Goldman.relatorDifferential (conjugation φ) a b ξ = z := by
  let B : LinearMap.BilinForm k (Matrix (Fin 2) (Fin 2) k) :=
    (LinearMap.mul k (Matrix (Fin 2) (Fin 2) k)).compr₂ (traceLinearMap (Fin 2) k k)
  have hB : ∀ X Y, B X Y = (X * Y).trace := fun X Y => rfl
  have hinv : ∀ (w : Γ) (X Y : Matrix (Fin 2) (Fin 2) k),
      B (conjugation φ w X) (conjugation φ w Y) = B X Y := by
    intro w X Y
    rw [conjugation_apply, conjugation_apply, hB, hB,
      show (φ w).1 * X * (φ w)⁻¹.1 * ((φ w).1 * Y * (φ w)⁻¹.1) =
        (φ w).1 * X * ((φ w)⁻¹.1 * (φ w).1) * Y * (φ w)⁻¹.1 by simp only [Matrix.mul_assoc],
      coe_inv_mul, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      coe_inv_mul, Matrix.one_mul]
  have hsymm : ∀ X Y, B X Y = B Y X := fun X Y => trace_mul_comm X Y
  have hnd : B.Nondegenerate :=
    ⟨fun X h => ext_iff_trace_mul_right.2 fun Y => (h Y).trans (by rw [zero_mul, trace_zero]),
      fun X h => ext_iff_trace_mul_right.2 fun Y =>
        (hsymm X Y).trans ((h Y).trans (by rw [zero_mul, trace_zero]))⟩
  obtain ⟨ξ, hξ⟩ : z ∈ LinearMap.range (Goldman.relatorDifferential (conjugation φ) a b) := by
    rw [Goldman.range_relatorDifferential hinv hnd fun X Y h => (hsymm Y X).trans h,
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro X hX
    have hX' := Goldman.mem_fixedSpace.1 hX
    have hcomm : ∀ w : Γ, conjugation φ w X = X → (φ w).1 * X = X * (φ w).1 := by
      intro w hw
      conv_rhs => rw [← hw]
      rw [conjugation_apply, Matrix.mul_assoc _ _ (φ w).1, coe_inv_mul, Matrix.mul_one]
    obtain ⟨t, rfl⟩ := hφ X (fun i => hcomm _ (hX' i).1) fun i => hcomm _ (hX' i).2
    show ((t • (1 : Matrix (Fin 2) (Fin 2) k)) * z).trace = 0
    rw [smul_mul_assoc, one_mul, trace_smul, hz, smul_zero]
  -- scalar matrices do not contribute
  let p : Matrix (Fin 2) (Fin 2) k → Matrix (Fin 2) (Fin 2) k := fun X => X - (X.trace / 2) • 1
  have hp : ∀ X, (p X).trace = 0 := fun X => by
    simp only [p, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  refine ⟨(fun i => p (ξ.1 i), fun i => p (ξ.2 i)), fun i => hp _, fun i => hp _, ?_⟩
  have hone : ∀ w : Γ, conjugation φ w 1 = 1 := fun w => by
    rw [conjugation_apply, Matrix.mul_one, coe_mul_inv]
  rw [← hξ, ← sub_eq_zero, ← map_sub]
  simp [Goldman.relatorDifferential, p, hone]

end Conjugation

/-- In a direction of matrices `ξ a * x a`, with `ξ a` of trace zero, the derivative of the matrix
of a word is the value at the word of a cocycle, times the matrix. -/
theorem exists_cocycle_map_dirDeriv {α : Type*} [Fintype α] [DecidableEq α]
    {x v : α × Fin 2 × Fin 2 → k} {φ : FreeGroup α →* SpecialLinearGroup (Fin 2) k}
    (hφ : ∀ a, (φ (FreeGroup.of a)).1 = pointMatrix x a) {ξ : α → Matrix (Fin 2) (Fin 2) k}
    (hξ : ∀ a, (ξ a).trace = 0) (hv : ∀ a, pointMatrix v a = ξ a * pointMatrix x a) :
    ∃ u : FreeGroup α → Matrix (Fin 2) (Fin 2) k,
      (∀ w w', u (w * w') = u w + conjugation φ w (u w')) ∧ (∀ a, u (FreeGroup.of a) = ξ a) ∧
        ∀ w, (relatorMatrix k w).map (dirDeriv x v) = u w * (φ w).1 := by
  let f : MvPolynomial (α × Fin 2 × Fin 2) k →ₐ[k] DualNumber k :=
    aeval fun s => TrivSqZeroExt.inl (x s) + TrivSqZeroExt.inr (v s)
  have hf : ∀ p, f p = TrivSqZeroExt.inl (eval x p) + TrivSqZeroExt.inr (dirDeriv x v p) :=
    aeval_dualNumber x v
  have hx : ∀ a, (pointMatrix x a).det = 1 := fun a => by rw [← hφ]; exact (φ _).2
  have hdet : ∀ a, ((generatorMatrix k a).map f).det = 1 := by
    intro a
    have h1 : ((generatorMatrix k a).map f).det = f (generatorMatrix k a).det :=
      (RingHom.map_det f.toRingHom _).symm
    have h2 : eval x (generatorMatrix k a).det = 1 := by
      rw [← hx a, ← map_eval_generatorMatrix]
      exact RingHom.map_det _ _
    have h3 : dirDeriv x v (generatorMatrix k a).det = 0 := by
      have h := dirDeriv_det_generatorMatrix_sub_one x v a
      rw [map_sub, dirDeriv_one, sub_zero, hv, trace_mul_comm, Matrix.mul_assoc, mul_adjugate,
        hx, one_smul, Matrix.mul_one, hξ] at h
      exact h
    rw [h1, hf, h2, h3, TrivSqZeroExt.inl_one, TrivSqZeroExt.inr_zero, add_zero]
  -- the representation at `x + ε v`
  let F : α → SpecialLinearGroup (Fin 2) (DualNumber k) := fun a =>
    ⟨(generatorMatrix k a).map f, hdet a⟩
  let ψ : FreeGroup α →* SpecialLinearGroup (Fin 2) (DualNumber k) := FreeGroup.lift F
  have hψ : ∀ w, (relatorMatrix k w).map f = (ψ w).1 :=
    map_relatorMatrix k (f : MvPolynomial (α × Fin 2 × Fin 2) k →+* DualNumber k) ψ fun a =>
      (congrArg Subtype.val (FreeGroup.lift_apply_of : ψ (FreeGroup.of a) = F a)).symm
  have hfst : ∀ w, (ψ w).1.map TrivSqZeroExt.fst = (φ w).1 := by
    intro w
    rw [← hψ, ← map_relatorMatrix k (eval x) φ (fun a => by rw [hφ, map_eval_generatorMatrix]) w]
    ext i j
    simp [hf]
  have hsnd : ∀ w, (ψ w).1.map TrivSqZeroExt.snd = (relatorMatrix k w).map (dirDeriv x v) := by
    intro w
    rw [← hψ]
    ext i j
    simp [hf]
  have hmul : ∀ w w', (relatorMatrix k (w * w')).map (dirDeriv x v) =
      (φ w).1 * (relatorMatrix k w').map (dirDeriv x v) +
        (relatorMatrix k w).map (dirDeriv x v) * (φ w').1 := by
    intro w w'
    rw [← hsnd, ← hsnd, ← hsnd, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← hfst, ← hfst]
    ext i j
    simp [Matrix.mul_apply]
    ring
  refine ⟨fun w => (relatorMatrix k w).map (dirDeriv x v) * (φ w)⁻¹.1, fun w w' => ?_, fun a => ?_,
    fun w => ?_⟩
  · show (relatorMatrix k (w * w')).map (dirDeriv x v) * (φ (w * w'))⁻¹.1 =
      (relatorMatrix k w).map (dirDeriv x v) * (φ w)⁻¹.1 +
        (φ w).1 * ((relatorMatrix k w').map (dirDeriv x v) * (φ w')⁻¹.1) * (φ w)⁻¹.1
    rw [hmul, map_mul, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.add_mul,
      add_comm]
    congr 1
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (φ w').1, coe_mul_inv, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  · have h : (relatorMatrix k (FreeGroup.of a)).map (dirDeriv x v) =
        ξ a * (φ (FreeGroup.of a)).1 := by
      rw [hφ, ← hv, ← map_dirDeriv_generatorMatrix x v]
      simp [relatorMatrix]
    show (relatorMatrix k (FreeGroup.of a)).map (dirDeriv x v) * (φ (FreeGroup.of a))⁻¹.1 = ξ a
    rw [h, Matrix.mul_assoc, coe_mul_inv, Matrix.mul_one]
  · show _ = (relatorMatrix k w).map (dirDeriv x v) * (φ w)⁻¹.1 * (φ w).1
    rw [Matrix.mul_assoc, coe_inv_mul, Matrix.mul_one]

/-- At a solution of the equations of the surface group that commutes with scalar matrices only,
the Jacobian of the equations is surjective. -/
theorem surjective_jacobian_surfaceEquations {g : ℕ} {x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ}
    (hx : ∀ i, eval x (surfaceEquations ℂ g i) = 0)
    (hirr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ a, pointMatrix x a * X = X * pointMatrix x a) →
      ∃ t : ℂ, X = t • 1) :
    Function.Surjective fun (v : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ)
        (i : (Fin g ⊕ Fin g) ⊕ Fin 3) =>
      ∑ j, v j * eval x (pderiv j (surfaceEquations ℂ g i)) := by
  obtain ⟨hdet, hrel⟩ := (forall_eval_surfaceEquations_iff x).1 hx
  let F : Fin g ⊕ Fin g → SpecialLinearGroup (Fin 2) ℂ := fun a => ⟨pointMatrix x a, hdet a⟩
  let φ : FreeGroup (Fin g ⊕ Fin g) →* SpecialLinearGroup (Fin 2) ℂ := FreeGroup.lift F
  have hφ : ∀ a, (φ (FreeGroup.of a)).1 = pointMatrix x a := fun a =>
    congrArg Subtype.val (FreeGroup.lift_apply_of : φ (FreeGroup.of a) = F a)
  have hφr : (φ (surfaceRelator g)).1 = 1 := by
    rw [← hrel, ← FreeGroup.mk_toWord (x := surfaceRelator g)]
    exact (listMatrix_eq_lift F _).symm.trans (by rw [FreeGroup.mk_toWord])
  intro t
  -- a direction with the right values at the determinants
  let v₁ : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ := fun s => t (Sum.inl s.1) / 2 * x s
  have hv₁ : ∀ a, pointMatrix v₁ a = (t (Sum.inl a) / 2) • pointMatrix x a := fun a => rfl
  obtain ⟨W, hW⟩ : ∃ W, W = (relatorMatrix ℂ (surfaceRelator g)).map (dirDeriv x v₁) := ⟨_, rfl⟩
  -- a direction that corrects the values at the relator
  obtain ⟨ξ, hξ1, hξ2, hξ⟩ := exists_relatorDifferential_eq (φ := φ) two_ne_zero
    (fun i : Fin g => FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g)) (fun i => FreeGroup.of (Sum.inr i))
    (fun X hX hX' => hirr X fun a => by
      rw [← hφ]
      rcases a with i | i
      · exact hX i
      · exact hX' i)
    (z := !![t (Sum.inr 0) - W 0 0, t (Sum.inr 1) - W 0 1;
      t (Sum.inr 2) - W 1 0, -(t (Sum.inr 0) - W 0 0)]) (by simp [trace_fin_two])
  let v₂ : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ := fun s =>
    (Sum.elim ξ.1 ξ.2 s.1 * pointMatrix x s.1) s.2.1 s.2.2
  have hv₂ : ∀ a, pointMatrix v₂ a = Sum.elim ξ.1 ξ.2 a * pointMatrix x a := fun a => rfl
  have hξtr : ∀ a, (Sum.elim ξ.1 ξ.2 a).trace = 0 := Sum.rec hξ1 hξ2
  obtain ⟨u, hu, huof, huW⟩ := exists_cocycle_map_dirDeriv hφ hξtr hv₂
  have hW₂ : (relatorMatrix ℂ (surfaceRelator g)).map (dirDeriv x v₂) =
      !![t (Sum.inr 0) - W 0 0, t (Sum.inr 1) - W 0 1;
        t (Sum.inr 2) - W 1 0, -(t (Sum.inr 0) - W 0 0)] := by
    rw [huW, hφr, Matrix.mul_one, Goldman.surfaceRelator_eq_relator, SurfaceGroup.relator,
      ← Goldman.commutatorPrefix_self, Goldman.relatorDifferential_apply_cocycle hu, ← hξ]
    congr 1
    exact Prod.ext (funext fun i => huof _) (funext fun i => huof _)
  refine ⟨v₁ + v₂, funext fun i => ?_⟩
  have hadd : ∀ p, ∑ j, (v₁ + v₂) j * eval x (pderiv j p) = dirDeriv x v₁ p + dirDeriv x v₂ p :=
    fun p => by simp [dirDeriv_apply, add_mul, Finset.sum_add_distrib]
  show ∑ j, (v₁ + v₂) j * eval x (pderiv j (surfaceEquations ℂ g i)) = t i
  rw [hadd]
  rcases i with a | i
  · rw [surfaceEquations, Sum.elim_inl, dirDeriv_det_generatorMatrix_sub_one,
      dirDeriv_det_generatorMatrix_sub_one, hv₁, hv₂, trace_mul_comm _ (_ * _), Matrix.mul_assoc,
      mul_adjugate, hdet, one_smul, Matrix.mul_one, hξtr, add_zero, Matrix.mul_smul, adjugate_mul,
      hdet, one_smul, trace_smul, trace_one]
    simp
  · have hent : ∀ i j, dirDeriv x v₂ (relatorMatrix ℂ (surfaceRelator g) i j) =
        (!![t (Sum.inr 0) - W 0 0, t (Sum.inr 1) - W 0 1;
          t (Sum.inr 2) - W 1 0, -(t (Sum.inr 0) - W 0 0)] : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      fun i j => congrFun (congrFun hW₂ i) j
    fin_cases i <;> simp [surfaceEquations, dirDeriv_one, hent, hW]

end ComparisonTheorems.GoldmanBracket
