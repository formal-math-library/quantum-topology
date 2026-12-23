/-
The category of the quantum group at a level, in the form of the theorem on moduli algebras.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.ReshetikhinTuraev.Tilting.Proofs.LevelQuotient

/-!
# The modular category of a level

* `AGS.exists_modular_levelCategory`: the first assertion of
  `AGS.moduliAlgebra_iso_end_stateSpace`: the tilting modules at the root of unity of a level are
  braided and twisted by the R-matrix and their quotient by the negligible morphisms is a modular
  fusion category with finite biproducts, whose simple classes the weights of the level index.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AGS

/-- The category of a level is modular, with simple objects indexed by the weights of the
level. -/
theorem exists_modular_levelCategory {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (_hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      ∃ (_ : TensorCat.IsFusion ℂ N.Quotient) (_ : HasFiniteBiproducts N.Quotient)
        (_ : Finite (TensorCat.SimpleClass N.Quotient)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
            Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
              Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hD, hM, br, θ, hβ, hθ, -, -, hmod, hfus, he⟩ :=
    ReshetikhinTuraev.exists_isModular_levelQuotient C hC k s hs
  exact ⟨hD, hM, br, θ, hβ w₀ hw, hθ w₀ hw, hfus, TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ _,
    hmod.2.1, hmod, he⟩

end AGS
