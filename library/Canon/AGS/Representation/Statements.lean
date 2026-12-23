import Canon.AGS.ModuliAlgebra
import Canon.QuantumGroup.RestrictedBraiding
import Canon.ReshetikhinTuraev.StateSpace
import Canon.RootSystem.LacingNumber
import Canon.RootSystem.LevelWeights
import Canon.RootSystem.ReducedWord
import Canon.TensorCat.Modular
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.Tilting.Category
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The truncated moduli algebra of a closed surface

The theorem of Alekseev, Grosse and Schomerus and of Alekseev and Schomerus: in the semisimple
modular category of a quantum group at level `k`, the moduli algebra of a closed surface is the
full algebra of endomorphisms of the Reshetikhin–Turaev state space.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AGS

/-- **The truncated moduli algebra of a closed surface is a full matrix algebra.**

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `m` and index `D`, let
`k ≥ 1` and `s = exp(π i / (m (k + h^∨) D))`, so that `q = s ^ D = exp(π i / (m (k + h^∨)))`, with
short roots of squared length `2`; this is `exp(π i / (k + h^∨))` when long roots have squared
length `2`.  The tilting modules of the quantum group at `q` are braided and have a twist, those
of the R-matrix along a reduced word `w₀` of the longest element of the Weyl group, and
their quotient `Q` by the negligible morphisms is modular, with simple objects indexed by the
dominant weights of level `k`.  The inverse of the twist, the action of the ribbon element, has a
square root `κ`.  For every coend algebra `F` of `Q`, every such root and every genus `g`, in the
loop algebra of the standard graph of genus `g`:

* the quantum monodromy `M` of the loop around the cilium exists;
* its quantum characters `c(a) = κ_a tr_q(M^a)` are central among the invariant elements,
  multiply by the fusion rules, and act on `χ⁰` by the dimensions `d(a)`;
* `χ⁰` is a central idempotent and the moduli algebra that it cuts out is `End(V_g)` for the
  Reshetikhin–Turaev space `V_g`;
* `dim V_g = ∑ (d(a)/√w)^(2 - 2g)`, the Verlinde number, where `w = ∑ d(a)²`.

Catalogue: qt-thm-w-agsalekseevschomerus-the-truncated-moduli-algebr
Convention: the weak quasi-Hopf algebra is read through its category of representations: `L` is an algebra object of `Q`, its invariant elements the maps from the unit; the `c(a)` span the image of the fusion algebra, smaller than it for `g = 0` or a non-trivial centre.
First proved or stated (we believe): Alekseev, Schomerus (1995), Representation theory of Chern–Simons observables. -/
theorem moduliAlgebra_iso_end_stateSpace {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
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
              Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      (∃ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm) ∧
      Nonempty (BraidedCategory.CoendAlgebra N.Quotient) ∧
      ∀ F : BraidedCategory.CoendAlgebra N.Quotient,
        ∃ _ : ∀ X : N.Quotient, (tensorLeft X).IsLeftAdjoint,
          ∀ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm → ∀ g : ℕ,
            ∃ M : Monodromy (graphAlgebra F g).X,
              IsBoundaryMonodromy κ F g 0 M ∧
              (∀ (a : TensorCat.SimpleClass N.Quotient) x,
                invariantMul (quantumCharacter κ M a.out) x =
                  invariantMul x (quantumCharacter κ M a.out)) ∧
              (∀ a b : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
                  ∑ᶠ c : TensorCat.SimpleClass N.Quotient,
                    (TensorCat.fusionCoeff ℂ a.out b.out c.out : ℂ) •
                      quantumCharacter κ M c.out) ∧
              (∀ a : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (flatnessProjection ℂ κ M) =
                  TensorCat.ribbonScalarDim ℂ θQ a.out • flatnessProjection ℂ κ M) ∧
              IsModuliAlgebra ℂ κ F g Fin.elim0
                (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g)) ∧
              (Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g) : ℂ) =
                TensorCat.premodularDim ℂ θQ ^ ((g : ℤ) - 1) *
                  ∑ᶠ a : TensorCat.SimpleClass N.Quotient,
                    TensorCat.ribbonScalarDim ℂ θQ a.out ^ (2 - 2 * (g : ℤ)) :=
  sorry

end AGS
