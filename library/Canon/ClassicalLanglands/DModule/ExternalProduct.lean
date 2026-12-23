import Canon.DerivedGeometry.DModulePullback
import Mathlib.Data.Fin.Tuple.Basic

/-!
# External products of D-modules

For maps `p : Z → X` and `q : Z → Y`, a pairing of D-modules `M` on `X` and `N` on `Y` with values
in `E` on `Z` is a biadditive map `(m, n) ↦ m ⊠ n`, linear over functions in each argument, with
`∇ (m ⊠ n) = ∇m ⊠ n + m ⊠ ∇n`.  The universal one is `p^*M ⊗ q^*N` with its connection; for the
two projections of `Z = X × Y` it is the external product `M ⊠ N`.

## Main definitions

* `DerivedGeometry.DModulePairing p q M N E`.
* `DerivedGeometry.DModulePairing.IsExternalProduct`: the universal pairings.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k] {X Y Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- A pairing of left D-modules `M` on `X` and `N` on `Y` with values in `E` on `Z`, over maps
`p : Z ⟶ X` and `q : Z ⟶ Y`: biadditive maps `M(U) × N(V) → E(p⁻¹U ∩ q⁻¹V)` that commute with
restriction, are semilinear over functions in each argument, and carry covariant derivatives by
the Leibniz rule.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Miličić, Lectures on Algebraic Theory of D-Modules, Chapter I, §9
Convention: on smooth schemes over a field of characteristic zero, the usual setting, these are the maps `p^*M ⊗ q^*N → E` linear over all differential operators; elsewhere the same conditions are a stated default. -/
@[ext]
structure DModulePairing (p : Z ⟶ X) (q : Z ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (E : SheafOfModules.{u} (differentialOperatorSheaf Z)) where
  /-- The value on a pair of sections. -/
  app (U : X.left.Opens) (V : Y.left.Opens) :
    DSections M U →+ DSections N V →+ DSections E (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)
  /-- The pairing commutes with restriction. -/
  app_restrict {U U' : X.left.Opens} {V V' : Y.left.Opens} (h : U' ≤ U) (h' : V' ≤ V)
    (m : DSections M U) (n : DSections N V) :
    app U' V' (restrictDSection M h m) (restrictDSection N h' n) =
      restrictDSection E (inf_le_inf ((Opens.map p.left.base).map (homOfLE h)).le
        ((Opens.map q.left.base).map (homOfLE h')).le) (app U V m n)
  /-- The pairing is semilinear over functions in the first argument. -/
  app_smul_left (U : X.left.Opens) (V : Y.left.Opens) (a : Γ(X.left, U)) (m : DSections M U)
    (n : DSections N V) :
    app U V (functionSMul M a m) n =
      functionSMul E (restrictSections Z inf_le_left ((p.left.app U).hom a)) (app U V m n)
  /-- The pairing is semilinear over functions in the second argument. -/
  app_smul_right (U : X.left.Opens) (V : Y.left.Opens) (b : Γ(Y.left, V)) (m : DSections M U)
    (n : DSections N V) :
    app U V m (functionSMul N b n) =
      functionSMul E (restrictSections Z inf_le_right ((q.left.app V).hom b)) (app U V m n)
  /-- The Leibniz rule `∇ (m ⊠ n) = ∇m ⊠ n + m ⊠ ∇n`. -/
  app_derivative (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V)
    {r s : ℕ} (a : Fin r → Γ(X.left, U)) (m' : Fin r → DSections M U) (b : Fin s → Γ(Y.left, V))
    (n' : Fin s → DSections N V) :
    RepresentsDerivative M U m a m' → RepresentsDerivative N V n b n' →
      RepresentsDerivative E (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) (app U V m n)
        (Fin.append (fun i => restrictSections Z inf_le_left ((p.left.app U).hom (a i)))
          fun j => restrictSections Z inf_le_right ((q.left.app V).hom (b j)))
        (Fin.append (fun i => app U V (m' i) n) fun j => app U V m (n' j))

namespace DModulePairing

variable {p : Z ⟶ X} {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- A pairing exhibits `E` as `p^*M ⊗ q^*N`, the external product `M ⊠ N` when `p` and `q` are the
projections of a product, if every pairing of `M` and `N` over `p` and `q` is its composite with
exactly one map of D-modules out of `E`.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I (Spring 2024), Lecture 11, Construction 4.1; Fact 5.17
Convention: this is the underived product; it is the derived one for the projections of a product over a field. -/
def IsExternalProduct (φ : DModulePairing p q M N E) : Prop :=
  ∀ (E' : SheafOfModules.{u} (differentialOperatorSheaf Z)) (ψ : DModulePairing p q M N E'),
    ∃! g : E ⟶ E', ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
      (g.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))).hom (φ.app U V m n) = ψ.app U V m n

end DModulePairing

end DerivedGeometry

end
