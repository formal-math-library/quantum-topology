import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Associator.Drinfeld
import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Monoidal
import Canon.Hadic.Antipode
import Canon.Hadic.Bialgebra
import Canon.Hadic.ModuleCategory
import Canon.Hadic.Quasitriangular
import Canon.Hadic.TensorSquare
import Canon.Lie.Casimir
import Canon.Lie.LegPair
import Canon.Lie.SplitSemisimple
import Canon.QuantumGroup.UhCompHopf
import Canon.QuantumGroup.UhCompRMatrix
import Canon.RootSystem.Basic
import Canon.RootSystem.ReducedWord

/-!
# Drinfeld's twist equivalence: statement
-/

universe u

open CategoryTheory
open scoped TensorProduct

/-- **Drinfeld's twist equivalence.**  Let `k` be a commutative `ℚ`-algebra, `C` a Cartan
datum, and `g` a finite free Lie algebra over `k` that is split semisimple with Chevalley
generators `hᵢ`, `eᵢ`, `fᵢ` for the Cartan subalgebra `H` and the Cartan matrix of `C`
(`LieAlgebra.IsSplitSemisimpleWith`).
Let `B` be a nondegenerate invariant symmetric bilinear form on `g`, `t` the Casimir tensor of
`B` and `Φ` a Drinfeld associator with parameter `μ = 1`.  Then there is an invertible series
`F` in `(U(g) ⊗ U(g))[[ℏ]]`, with constant term `1` and with `(ε ⊗ id)F = (id ⊗ ε)F = 1`, such
that:

* the twist of the associator `Φ(ℏ t₁₂, ℏ t₂₃)` by `F⁻¹`, which is
  `F₂₃ · (id ⊗ Δ₀)(F) · Φ(ℏ t₁₂, ℏ t₂₃) · (Δ₀ ⊗ id)(F)⁻¹ · F₁₂⁻¹`, is `1`;
* the topologically free `g`-modules over `k[[ℏ]]`, with the associativity constraint of
  `Φ(ℏ t₁₂, ℏ t₂₃)` and the braiding of `exp(ℏ t / 2)`, form a braided monoidal category;
* `U(g)[[ℏ]]` is a bialgebra with a coproduct `Δ`, where `Δ(x) = F Δ₀(x) F⁻¹` for the
  cocommutative coproduct `Δ₀`, and a counit `ε` (a coproduct has at most one counit); it has a
  universal R-matrix `R = F₂₁ exp(ℏ t / 2) F⁻¹` for `Δ` and an antipode `S` for `Δ` and `ε`,
  which is bijective; its topologically free modules, with the associativity constraint of
  `k`-modules and the braiding of `R`, form a braided monoidal category, to which there is an
  equivalence from the category of the second point whose functor is braided monoidal;
* `C` is of finite type, and there are an invariant form `(·,·)` on the simple roots, that is
  a symmetric function `Bf` with `2 Bf i j = Bf i i · aᵢⱼ`, the `Bf i i` invertible,
  with `(αᵢ, αᵢ) · B(hᵢ, hᵢ) = 4` for every node `i`, and a reduced word `w`
  of the longest element of the Weyl group, for which the following holds.  The Drinfeld–Jimbo
  algebra `U_ℏ(g)` of this form, with
  `qᵢ = exp(ℏ (αᵢ, αᵢ) / 4)`, is a bialgebra with its coproduct `Δ'` and a counit `ε'`, and its
  universal R-matrix, formed along `w`, is a universal R-matrix for `Δ'`; there is an isomorphism
  `ψ` of `k[[ℏ]]`-algebras from `U_ℏ(g)` onto `U(g)[[ℏ]]` that carries `Δ'`, `ε'`, the antipode
  `S'` and the universal R-matrix of `U_ℏ(g)` to `Δ`, `ε`, `S` and `R`; the topologically free
  `U_ℏ(g)`-modules, with the associativity constraint of `k`-modules and the braiding of the
  universal R-matrix, form a braided monoidal category, and there is an equivalence from the
  category of the second point to it whose functor is braided monoidal.

Over a field of characteristic zero the Chevalley generators alone make `g` split semisimple,
so that no Lie algebra of the source is left out.  The simple factors of `g` are the
connected components of the Dynkin diagram, and the invariant form `B` has its own scale on each of
them; `(·,·)` is the form that `B` induces on the simple roots, `(αᵢ, αᵢ) = 4 / B(hᵢ, hᵢ)`, and with
it the universal R-matrix of `U_ℏ(g)` corresponds to `exp(ℏ t / 2)` up to the twist `F`.  Its
constant `τ_κ = (αᵢ, αᵢ) / (4 dᵢ)` on a component `κ` is the deformation parameter of that
factor, `qᵢ = exp(τ_κ dᵢ ℏ)` at the nodes `i` of `κ`.  That `C` is of finite type is concluded, from the finite rank of
`g`, and not assumed; over the zero ring `g` is zero, so that there are no nodes, as `hᵢ ≠ 0`.  The universal R-matrix
of `U_ℏ(g)` is the element `D Θ⁻¹` of Habiro and Lê, formed along the reduced word `w` of the
longest element of the Weyl group; it does not depend on the word.

Convention: `k` a ℚ-algebra; `g` finite free and split semisimple with Chevalley generators `b`. `U_ℏ(g)`: `qᵢ = exp(ℏ Bf i i / 4)`, `Bf i i · B(hᵢ, hᵢ) = 4`. Modules: topologically free.

Catalogue: qt-thm-newst-045
First proved or stated (we believe): Drinfeld (1989), Quasi-Hopf algebras; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q). -/
theorem QuantumGroup.UhComp.exists_twist_equivalence
    {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I)
    {g : Type u} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Free k g]
    {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H)
    (hg : LieAlgebra.IsSplitSemisimpleWith b C)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (hΦ : Associator.IsDrinfeldAssociator 1 Φ) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 0).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹
        (Associator.eval Φ
          (UniversalEnvelopingAlgebra.legPair k g 3 0 1 (LieAlgebra.casimirTensor B))
          (UniversalEnvelopingAlgebra.legPair k g 3 1 2 (LieAlgebra.casimirTensor B))) = 1 ∧
      ∃ (M₁ : MonoidalCategory (TopologicallyFreeLieModule k g))
        (B₁ : @BraidedCategory (TopologicallyFreeLieModule k g) _ M₁)
        (Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[PowerSeries k]
          Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
        (ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[PowerSeries k] PowerSeries k)
        (R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
        (S : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₗ[PowerSeries k]
          Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (hΔ : Hadic.IsBialgebra k Δ ε)
        (M₂ : MonoidalCategory (Hadic.TopologicallyFreeModule k
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))
        (B₂ : @BraidedCategory (Hadic.TopologicallyFreeModule k
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂),
        TopologicallyFreeLieModule.IsDrinfeldMonoidal k g
          (Associator.eval Φ
            (UniversalEnvelopingAlgebra.legPair k g 3 0 1 (LieAlgebra.casimirTensor B))
            (UniversalEnvelopingAlgebra.legPair k g 3 1 2 (LieAlgebra.casimirTensor B))) M₁ ∧
        (∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M₁ B₁ X Y).hom
            (TopologicallyFreeLieModule.braidHom k g (LieAlgebra.casimirTensor B) X Y)) ∧
        (∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
          Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
              PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x *
              ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
                PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) ∧
        Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R =
          PowerSeries.map
              (UniversalEnvelopingAlgebra.legs k g
                (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
              (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
            UniversalEnvelopingAlgebra.expHalf k g (LieAlgebra.casimirTensor B) *
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∧
        Hadic.IsAntipode k Δ ε S ∧
        Hadic.IsUniversalRMatrix k Δ R ∧
        M₂.toMonoidalCategoryStruct = Hadic.TopologicallyFreeModule.monoidalStruct hΔ ∧
        (∀ X Y : Hadic.TopologicallyFreeModule k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
          HEq (@BraidedCategory.braiding (Hadic.TopologicallyFreeModule k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂ B₂ X Y).hom
            (Hadic.TopologicallyFreeModule.braidHom Δ R X Y)) ∧
        (∃ e : TopologicallyFreeLieModule k g ≌ Hadic.TopologicallyFreeModule k
            (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
          Nonempty (@Functor.Braided (TopologicallyFreeLieModule k g) _ M₁ B₁
            (Hadic.TopologicallyFreeModule k
              (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂ B₂ e.functor)) ∧
        ∃ (hC : C.IsFiniteType)
          (Bf : {B : I → I → k // (∀ i j, B i j = B j i) ∧
            (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧ ∀ i, IsUnit (B i i)})
          (w : List I) (hw : C.IsLongestWord w),
          (∀ i, Bf.1 i i * B (b.h i) (b.h i) = 4) ∧
        ∃ (Δ' : QuantumGroup.UhComp k C Bf →ₐ[PowerSeries k]
            Hadic.completedTensor k (QuantumGroup.UhComp k C Bf)
              (QuantumGroup.UhComp k C Bf))
          (S' : QuantumGroup.UhComp k C Bf →ₗ[PowerSeries k]
            QuantumGroup.UhComp k C Bf),
          Δ' = QuantumGroup.UhComp.comul k C Bf ∧ S' = QuantumGroup.UhComp.antipode k C Bf ∧
        ∃ (ε' : QuantumGroup.UhComp k C Bf →ₐ[PowerSeries k] PowerSeries k)
          (hΔ' : Hadic.IsBialgebra k Δ' ε')
          (M₃ : MonoidalCategory
            (Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp k C Bf)))
          (B₃ : @BraidedCategory
            (Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp k C Bf)) _ M₃),
          (∃ ψ : QuantumGroup.UhComp k C Bf ≃ₐ[PowerSeries k]
              Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
            (∀ x : QuantumGroup.UhComp k C Bf,
              Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ' x) = Δ (ψ x)) ∧
            (∀ x : QuantumGroup.UhComp k C Bf, ε (ψ x) = ε' x) ∧
            (∀ x : QuantumGroup.UhComp k C Bf, ψ (S' x) = S (ψ x)) ∧
            Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
              (QuantumGroup.UhComp.rMatrixOp k C Bf hC w hw) = R) ∧
          Hadic.IsUniversalRMatrix k Δ' (QuantumGroup.UhComp.rMatrixOp k C Bf hC w hw) ∧
          M₃.toMonoidalCategoryStruct = Hadic.TopologicallyFreeModule.monoidalStruct hΔ' ∧
          (∀ X Y : Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp k C Bf),
            HEq (@BraidedCategory.braiding (Hadic.TopologicallyFreeModule k
                (QuantumGroup.UhComp k C Bf)) _ M₃ B₃ X Y).hom
              (Hadic.TopologicallyFreeModule.braidHom Δ'
                (QuantumGroup.UhComp.rMatrixOp k C Bf hC w hw) X Y)) ∧
          ∃ e : TopologicallyFreeLieModule k g ≌
              Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp k C Bf),
            Nonempty (@Functor.Braided (TopologicallyFreeLieModule k g) _ M₁ B₁
              (Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp k C Bf)) _ M₃ B₃
              e.functor) :=
  sorry
