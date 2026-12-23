/-
Modules with a weight as graded modules with a single piece.
-/
import Canon.Bridge.Proofs.Stendhal.GeneralLift

/-!
# Modules with a weight, without degrees

The modules of a weight over the tensor product algebras of all contents become graded modules
when every piece is the whole module; all maps then keep degrees. So the evaluation of the
2-category of Khovanov and Lauda, stated for graded modules, serves for all maps of modules with
a weight.

* `KacMoody.ActionBridge.weightLift`: the lift.
* `Canon.Stendhal.Components.kills_weightLift`: the relations of the 2-category act by zero.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open RouquierBridge
open Canon.TwoKacMoody (Action)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {B : Type v'}
  [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I} {α : I → X} {h : I → X →+ ℤ}
  {D : QuantumGroup.CartanDatum I} {W : ModuleCat.{v'} B → X → Prop}
  (hW : (model A h).IsWeighted (act α) (Gen.reg (invReg h)) W)

/-- The whole module in every degree. -/
abbrev topPiece (M : ModuleCat.{v'} B) : ℤ → Submodule k M := fun _ => ⊤

/-- The modules with a weight, graded by the whole module in every degree. -/
def weightLift : (model A h).GradedLift (act α) (Gen.reg (invReg h))
    (Gen.deg D h (invDeg D h)) where
  IsGraded x M Pc := W M x ∧ Pc = topPiece M
  piece _ _ _ _ := topPiece _
  isGraded_sub hM _ := ⟨hM.1, funext fun p => congrFun hM.2 _⟩
  piece_sub _ _ _ _ _ := rfl
  isGraded_piece l _ _ _ hM := ⟨hW.map_weight l hM.1, rfl⟩
  isHomogeneous_map _ _ _ _ _ _ _ _ _ := fun _ _ _ => Submodule.mem_top
  isHomogeneous_app g {M Pc} hM p m _ := by
    have htop : ∀ (u : List (Letter I)) (x : X) (P : ℤ → Submodule k M), P = topPiece M →
        (model A h).wordPiece (act α) (fun _ _ _ _ => topPiece _) u x P
          (p + Gen.deg D h (invDeg D h) g)
          = ⊤ := by
      rintro (_ | ⟨l, u⟩) x P rfl <;> rfl
    show _ ∈ (model A h).wordPiece (act α) (fun _ _ _ _ => topPiece _) _ _ Pc _
    rw [htop _ _ _ hM.2]
    exact Submodule.mem_top

/-- A module with a weight, as one of the lift. -/
def weightObj {x : X} (M : ModuleCat.{v'} B) (hM : W M x) : (weightLift (D := D) hW).Modules x :=
  ⟨M, topPiece M, hM, rfl⟩

/-- Every map of modules with a weight is one of the lift. -/
def weightHom {x : X} {M N : (weightLift (D := D) hW).Modules x} (f : M.module ⟶ N.module) :
    M ⟶ N :=
  ⟨f, fun p m _ => by rw [N.isGraded.2]; exact Submodule.mem_top⟩

/-- The evaluations are natural. -/
theorem isNaturalOn_weightLift : IsNaturalOn (weightLift (D := D) hW) :=
  ⟨W, hW, fun M => M.isGraded.1⟩

end KacMoody.ActionBridge

namespace Canon.Stendhal.Components

open KacMoody (act)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X}

/-- The relations of the 2-category of Khovanov and Lauda act by zero on all the modules with a
weight. -/
theorem kills_weightLift (hw : IsHighestWeight C lam α h Λ) (hQ₀ : ∀ i, P.Q i i = 0)
    (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P.Q i j) = P.Q j i)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (P.Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (P.Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (c : X → I → kˣ) (hc : ∀ μ i j, c (μ + α j) i = t i j * c μ i) :
    KacMoody.ActionBridge.Kills
      (KacMoody.ActionBridge.weightLift (D := C)
        (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted)
      P.Q c :=
  fun M _ _ _ hσ =>
    (isRepresentationOn_action hw).eval_subst_eq_zero C hw.coroot_root hQ₀ hQs hQ t ht ht₁ c hc
      M.isGraded.1 hσ

end Canon.Stendhal.Components

end
