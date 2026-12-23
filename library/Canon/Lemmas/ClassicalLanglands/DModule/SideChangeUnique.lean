/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorsTensorDual
import Canon.Lemmas.SatakeTheory.DModuleFoundations.Generation

/-!
# The second action on `D_X ⊗ ω⁻¹` is unique

On a smooth scheme over a field of characteristic zero functions and vector fields generate the
differential operators, so the rules for them determine the left action obtained from
multiplication from the right.

## Main results

* `ClassicalLanglands.IsSideChange.unique`: there is at most one such action.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- Actions which agree on every open are equal. -/
theorem CommutingAction.ext_act {Y : TopCat.{u}}
    {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {N : SheafOfModules.{u} S}
    {a a' : CommutingAction P N} (h : ∀ V p, a.act V p = a'.act V p) : a = a' := by
  obtain ⟨a, _⟩ := a
  obtain ⟨a', _⟩ := a'
  obtain rfl : a = a' := funext fun V => RingHom.ext (h V)
  rfl

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {a a' : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X)}

/-- Two actions of an operator agree if they do on the sections `P ⊗ l`. -/
theorem act_eq_of_operatorTmul {U : X.left.Opens} {Q : differentialOperatorsOn X U}
    (h : ∀ (V : X.left.Opens) (hV : V ≤ U) (P : differentialOperatorsOn X V) (l : FormDual X V),
      a.act V (restrictOperators X hV Q) (operatorTmul P l) =
        a'.act V (restrictOperators X hV Q) (operatorTmul P l)) : a.act U Q = a'.act U Q := by
  refine LinearMap.ext fun y => ?_
  let φ (a : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X))
      (V : X.left.Opens) (hV : V ≤ U) :
      (operatorsTensorDual X).val.obj (op V) →+ (operatorsTensorDual X).val.obj (op V) :=
    (a.act V (restrictOperators X hV Q)).toAddMonoidHom
  have hφ (a : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X))
      (V W : X.left.Opens) (hV : V ≤ U) (i : W ≤ V) (y : (operatorsTensorDual X).val.obj (op V)) :
      resHom (operatorsTensorDual X) i (φ a V hV y) =
        φ a W (i.trans hV) (resHom (operatorsTensorDual X) i y) :=
    a.map_act i (restrictOperators X hV Q) y
  refine (operatorsOverFunctions X).sheafTensor_hom_ext_sections
    (M := Scheme.Modules.dual (topFormSheaf X)) (φ a) (φ a') (hφ a) (hφ a') (fun V hV W P l => ?_) y
  have e := ((operatorsOverFunctions X).tmul_map (M := (Scheme.Modules.dual (topFormSheaf X)).val) W
    (V' := ⟨V, le_rfl⟩) (homOfLE W.2) P l).symm
  rw [e]
  exact h V hV P _

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {a a' : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X)}

/-- **The second action on `D_X ⊗ ω⁻¹`**, obtained from multiplication from the right, is determined
by the rules for functions and vector fields. -/
theorem IsSideChange.unique (h : IsSideChange a) (h' : IsSideChange a') : a = a' := by
  have h₁ (W : X.left.Opens) (b : Γ(X.left, W)) : a.act W (mulOn X W b) = a'.act W (mulOn X W b) :=
    act_eq_of_operatorTmul fun V hV P l => by
      have e : restrictOperators X hV (mulOn X W b) = mulOn X V (restrictSections X hV b) :=
        Subtype.ext (funext fun T => congrArg (Algebra.lsmul k k Γ(X.left, T.1))
          (restrictSections_restrictSections X hV T.2 b).symm)
      rw [e]
      exact (h.function _ P l).trans (h'.function _ P l).symm
  have h₂ (W : X.left.Opens) (θ : vectorFields X W) : a.act W θ.1 = a'.act W θ.1 :=
    act_eq_of_operatorTmul fun V hV P l =>
      (h.vectorField (restrictVectorField hV θ) P l).trans
        (h'.vectorField (restrictVectorField hV θ) P l).symm
  have h₃ (W : X.left.Opens) (Q : differentialOperatorsOn X W)
      (hQ : Q ∈ Algebra.adjoin k (Set.range (mulOn X W) ∪ (vectorFields X W : Set _))) :
      a.act W Q = a'.act W Q := by
    induction hQ using Algebra.adjoin_induction with
    | mem Q hQ =>
      rcases hQ with ⟨b, rfl⟩ | hθ
      · exact h₁ W b
      · exact h₂ W ⟨Q, hθ⟩
    | algebraMap r =>
      have e : algebraMap k (differentialOperatorsOn X W) r = mulOn X W (algebraMap k _ r) :=
        Subtype.ext (funext fun V => LinearMap.ext fun b => by
          change r • b = restrictSections X V.2 (algebraMap k Γ(X.left, W) r) * b
          rw [AlgHom.commutes, ← Algebra.smul_def])
      exact e ▸ h₁ W _
    | add P Q _ _ hP hQ =>
      exact (map_add (a.act W) P Q).trans
        ((congrArg₂ (· + ·) hP hQ).trans (map_add (a'.act W) P Q).symm)
    | mul P Q _ _ hP hQ =>
      exact (map_mul (a.act W) P Q).trans
        ((congrArg₂ (· * ·) hP hQ).trans (map_mul (a'.act W) P Q).symm)
  refine CommutingAction.ext_act fun U Q => LinearMap.ext fun y =>
    TopCat.Presheaf.IsSheaf.section_ext (operatorsTensorDual X).isSheaf fun x hx => ?_
  obtain ⟨W, hW, hxW, hQ⟩ := exists_restrictOperators_mem_adjoin (X := X) Q hx
  exact ⟨W, hW, hxW, (a.map_act hW Q y).trans ((DFunLike.congr_fun (h₃ W _ hQ) _).trans
    (a'.map_act hW Q y).symm)⟩

end ClassicalLanglands
