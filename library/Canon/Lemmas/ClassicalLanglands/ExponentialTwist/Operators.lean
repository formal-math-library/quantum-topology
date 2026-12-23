import Canon.ClassicalLanglands.DModule.Constants
import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.ClassicalLanglands.DModule.OrderFiltration
import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Setting
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf

/-!
# Conjugation of differential operators by the exponential of a function

On a noetherian scheme over a field of characteristic zero the bracket with a function is a
locally nilpotent derivation of the differential operators. Its exponential is an automorphism of
the sheaf `D_X`, the conjugation by the exponential of the function: it fixes the functions and
sends a vector field `v` to `v + v (F)`.

## Main definitions

* `ClassicalLanglands.expConjugation`: the automorphism of the operators on an open.
* `ClassicalLanglands.expAutomorphism`: the automorphism of the sheaf of operators.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A function as an operator on an open. -/
abbrev globalOperator (F : Γ(X.left, ⊤)) (U : X.left.Opens) : differentialOperatorsOn X U :=
  mulOn X U (restrictSections X le_top F)

variable (F : Γ(X.left, ⊤)) {U : X.left.Opens}

/-- The bracket of a function with functions. -/
theorem rightBracket_mulOn (a : Γ(X.left, U)) :
    Module.End.rightBracket k (globalOperator F U) (mulOn X U a) = 0 := by
  rw [Module.End.rightBracket_apply, ← map_mul, ← map_mul, mul_comm]
  exact sub_self _

theorem rightBracket_globalOperator_apply (P : differentialOperatorsOn X U)
    (V : {V : X.left.Opens // V ≤ U}) :
    (Module.End.rightBracket k (globalOperator F U) P).1 V =
      P.1 V ∘ₗ mulHom X V.1 (restrictSections X le_top F) -
        mulHom X V.1 (restrictSections X le_top F) ∘ₗ P.1 V := by
  refine LinearMap.ext fun s => ?_
  change P.1 V (restrictSections X V.2 (restrictSections X le_top F) * s) -
    restrictSections X V.2 (restrictSections X le_top F) * P.1 V s = _
  rw [restrictSections_restrictSections]
  rfl

theorem restrictOperators_globalOperator {U' : X.left.Opens} (h : U' ≤ U) :
    restrictOperators X h (globalOperator F U) = globalOperator F U' :=
  Subtype.ext (funext fun V => LinearMap.ext fun s => by
    change restrictSections X _ (restrictSections X le_top F) * s =
      restrictSections X V.2 (restrictSections X le_top F) * s
    rw [restrictSections_restrictSections, restrictSections_restrictSections])

theorem restrictOperators_rightBracket {U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) :
    restrictOperators X h (Module.End.rightBracket k (globalOperator F U) P) =
      Module.End.rightBracket k (globalOperator F U') (restrictOperators X h P) := by
  rw [Module.End.rightBracket_apply, Module.End.rightBracket_apply, map_sub, map_mul, map_mul,
    restrictOperators_globalOperator]

theorem rightBracket_pow_apply (P : differentialOperatorsOn X U) (n : ℕ)
    (V : {V : X.left.Opens // V ≤ U}) :
    ((Module.End.rightBracket k (globalOperator F U) ^ n) P).1 V =
      (fun ψ : Module.End k Γ(X.left, V.1) => ψ ∘ₗ mulHom X V.1 (restrictSections X le_top F) -
        mulHom X V.1 (restrictSections X le_top F) ∘ₗ ψ)^[n] (P.1 V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, rightBracket_globalOperator_apply, ih,
      Function.iterate_succ_apply']

/-- On a noetherian scheme the bracket with a function is locally nilpotent. -/
theorem exists_rightBracket_pow_eq_zero [NoetherianSpace X.left] (U : X.left.Opens)
    (P : differentialOperatorsOn X U) :
    ∃ n, (Module.End.rightBracket k (globalOperator F U) ^ n) P = 0 := by
  obtain ⟨n, hn⟩ := exists_uniform_nhds U (B := fun n W => ∀ V : {V : X.left.Opens // V ≤ U},
      V.1 ≤ W → IsOrderLE (mulHom X V.1) (mulHom X V.1) n (P.1 V))
    (fun hmn h V hV => (h V hV).mono hmn) (exists_order_operator P)
  refine ⟨n + 1, Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)⟩
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨W, hxW, hW⟩ := hn x (V.2 hx)
  refine ⟨V.1 ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
  rw [((Module.End.rightBracket k (globalOperator F U) ^ (n + 1)) P).2.1 V
      ⟨V.1 ⊓ W, inf_le_left.trans V.2⟩ inf_le_left,
    rightBracket_pow_apply, (hW ⟨V.1 ⊓ W, _⟩ inf_le_right).iterate_commutator]
  exact (map_zero _).symm

variable [CharZero k] [NoetherianSpace X.left]

/-- Conjugation of the operators on an open by the exponential of a function. -/
def expConjugation (U : X.left.Opens) :
    differentialOperatorsOn X U ≃ₐ[k] differentialOperatorsOn X U :=
  Module.End.bracketExp (exists_rightBracket_pow_eq_zero F U)

/-- Conjugation by an exponential fixes the functions. -/
@[simp]
theorem expConjugation_mulOn (a : Γ(X.left, U)) :
    expConjugation F U (mulOn X U a) = mulOn X U a :=
  Module.End.locExp_apply_of_eq_zero (exists_rightBracket_pow_eq_zero F U) (rightBracket_mulOn F a)

theorem restrictOperators_expConjugation {U' : X.left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn X U) :
    restrictOperators X h (expConjugation F U P) = expConjugation F U' (restrictOperators X h P) :=
  (Module.End.map_locExp (exists_rightBracket_pow_eq_zero F U)
    (exists_rightBracket_pow_eq_zero F U') (restrictOperators X h).toLinearMap
    (fun P => (restrictOperators_rightBracket F h P).symm) P).symm

/-- Conjugation by an exponential adds to a vector field the derivative of the function. -/
theorem expConjugation_of_isVectorField {v : differentialOperatorsOn X U} (hv : IsVectorField v) :
    expConjugation F U v = v + mulOn X U (v.1 ⟨U, le_rfl⟩ (restrictSections X le_top F)) := by
  have h : Module.End.rightBracket k (globalOperator F U) v =
      mulOn X U (v.1 ⟨U, le_rfl⟩ (restrictSections X le_top F)) := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    rw [rightBracket_globalOperator_apply]
    change v.1 V (restrictSections X le_top F * s) - restrictSections X le_top F * v.1 V s =
      restrictSections X V.2 (v.1 ⟨U, le_rfl⟩ (restrictSections X le_top F)) * s
    rw [hv V, v.2.1 ⟨U, le_rfl⟩ V V.2, restrictSections_restrictSections]
    ring
  refine (Module.End.locExp_apply_of_sq_eq_zero (exists_rightBracket_pow_eq_zero F U) ?_).trans
    (congrArg (v + ·) h)
  rw [h, rightBracket_mulOn]

/-- Conjugations by exponentials compose. -/
theorem expConjugation_add (G : Γ(X.left, ⊤)) (P : differentialOperatorsOn X U) :
    expConjugation (F + G) U P = expConjugation F U (expConjugation G U P) := by
  have h : globalOperator (F + G) U = globalOperator F U + globalOperator G U := by
    rw [← map_add, ← map_add]
  have hs := exists_rightBracket_pow_eq_zero (F + G) U
  refine (Module.End.locExp_congr (h ▸ hs) (by rw [h]) hs P).trans
    (Module.End.bracketExp_add (exists_rightBracket_pow_eq_zero F U)
      (exists_rightBracket_pow_eq_zero G U) (h ▸ hs) ((Commute.all _ _).map (mulOn X U)) P)

/-- The exponentials of constants are central. -/
theorem expConjugation_algebraMap (c : k) (P : differentialOperatorsOn X U) :
    expConjugation (algebraMap k Γ(X.left, ⊤) c) U P = P := by
  refine Module.End.locExp_apply_of_eq_zero
    (exists_rightBracket_pow_eq_zero (algebraMap k Γ(X.left, ⊤) c) U) ?_
  have h : globalOperator (algebraMap k Γ(X.left, ⊤) c) U =
      algebraMap k (differentialOperatorsOn X U) c :=
    Subtype.ext (funext fun V => LinearMap.ext fun s => by
      change restrictSections X V.2 (restrictSections X le_top (algebraMap k _ c)) * s = c • s
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.smul_def])
  rw [Module.End.rightBracket_apply, h, Algebra.commutes]
  exact sub_self _

/-- Conjugations by the exponentials of opposite functions are inverse. -/
theorem expConjugation_neg (P : differentialOperatorsOn X U) :
    expConjugation F U (expConjugation (-F) U P) = P := by
  rw [← expConjugation_add, add_neg_cancel, ← map_zero (algebraMap k Γ(X.left, ⊤)),
    expConjugation_algebraMap]

/-- Conjugation by the exponential of a function, on the sheaf of operators. -/
def expAutomorphism : differentialOperatorSheaf X ≅ differentialOperatorSheaf X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun U => (expConjugation F U.unop).toRingEquiv.toRingCatIso) fun i =>
      RingCat.hom_ext (RingHom.ext fun P => (restrictOperators_expConjugation F i.unop.le P).symm))

end ClassicalLanglands

end
