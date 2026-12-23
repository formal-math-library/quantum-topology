import Canon.DrinfeldCategory.TwistEquivalence.Statements
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.ComponentCasimirPackage
import Canon.Lemmas.DrinfeldCategory.TwistFunctor
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.ModuleRestrict
import Canon.Lemmas.Hadic.Transport
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.RationalForm.ComponentScalar
import Canon.Lemmas.QuantumGroup.UhComp.Antipode
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.Lie.Split.SplitSemisimple
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.QuantumGroup.UhComp.FormOfScale
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.UhRMatrix.Proofs

/-!
# Drinfeld's twist equivalence: proof
-/

universe u

open CategoryTheory
open scoped TensorProduct

/-- An associator of `(g, t)` in the tensor powers of `U(g)` gives a braided monoidal structure
on the topologically free `g`-modules, with its associativity constraint and the braiding of
`exp(ℏ t / 2)`. -/
theorem LieAlgebra.IsAlgAssociator.exists_braidedCategory {k : Type u} [CommRing k] [Algebra ℚ k]
    {g : Type u} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : LieAlgebra.IsAlgAssociator k g t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      TopologicallyFreeLieModule.IsDrinfeldMonoidal k g Φ M ∧
      ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
          (TopologicallyFreeLieModule.braidHom k g t X Y) := by
  have hu : IsUnit Φ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.coeff_zero]
    exact isUnit_one
  exact ⟨TopologicallyFreeLieModule.monoidalOfPentagon hu h.invariant h.pentagon (h.counit 1),
    TopologicallyFreeLieModule.braidedOfHexagon ht.2 hu h.invariant h.pentagon (h.counit 1)
      h.mul_swap h.swap_mul h.hexagon (LieAlgebra.hexagon_reverse_of_hexagon ht.1 h.hexagon),
    ⟨h.invariant, h.pentagon, h.counit 1, hu, rfl⟩, fun _ _ => HEq.rfl⟩

/-- The coproduct, the counit and a linear map of an algebra over `k⟦X⟧`, carried along an
isomorphism of algebras. -/
theorem Hadic.exists_transport_algEquiv {k : Type*} [CommRing k] {A : Type*} [Ring A]
    [Algebra (PowerSeries k) A] {A' : Type*} [Ring A'] [Algebra (PowerSeries k) A']
    (ψ : A ≃ₐ[PowerSeries k] A') (Δ : A →ₐ[PowerSeries k] Hadic.completedTensor k A A)
    (ε : A →ₐ[PowerSeries k] PowerSeries k) (S : A →ₗ[PowerSeries k] A) :
    ∃ (Δ' : A' →ₐ[PowerSeries k] Hadic.completedTensor k A' A')
      (ε' : A' →ₐ[PowerSeries k] PowerSeries k) (S' : A' →ₗ[PowerSeries k] A'),
      (∀ x : A, Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ x) = Δ' (ψ x)) ∧
      (∀ x : A, ε' (ψ x) = ε x) ∧ ∀ x : A, ψ (S x) = S' (ψ x) :=
  ⟨(Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom).comp (Δ.comp ψ.symm.toAlgHom),
    ε.comp ψ.symm.toAlgHom, ψ.toLinearMap ∘ₗ S ∘ₗ ψ.symm.toLinearMap,
    fun x => by
      change _ = Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ (ψ.symm (ψ x)))
      rw [AlgEquiv.symm_apply_apply],
    fun x => by
      change ε (ψ.symm (ψ x)) = _
      rw [AlgEquiv.symm_apply_apply],
    fun x => by
      change _ = ψ (S (ψ.symm (ψ x)))
      rw [AlgEquiv.symm_apply_apply]⟩

/-- **Drinfeld's twist equivalence.**  For a split semisimple Lie algebra `g` over a commutative
`ℚ`-algebra, with Chevalley generators of the type of a Cartan datum `C`, a nondegenerate
invariant symmetric form `B`, its Casimir tensor `t` and a Drinfeld associator `Φ`, there is a
twist `F` that carries the associator `Φ(ℏ t₁₂, ℏ t₂₃)` to `1`; the Drinfeld category of `g`, the
modules over `U(g)[[ℏ]]` with the coproduct `F Δ₀ F⁻¹` and the R-matrix
`F₂₁ exp(ℏ t / 2) F⁻¹`, and the modules over the Drinfeld–Jimbo algebra `U_ℏ(g)` of the invariant
form `(·,·)` on the simple roots with `(αᵢ, αᵢ) · B(hᵢ, hᵢ) = 4` for every node `i`, where
`qᵢ = exp(ℏ (αᵢ, αᵢ) / 4)`, are braided monoidal categories, equivalent by braided monoidal
functors.

Route: Drinfeld's argument on each simple factor, glued over the components of the Dynkin diagram,
with three departures from it on a factor: a reduction to `ℚ`, a normalisation of the R-matrix by
its action on highest weight vectors of the adjoint representation, and a passage from the product
form `R̃ R̊` of the universal R-matrix to the form `D Θ⁻¹`. The matrix of the Chevalley generators
is that of `C`, which is therefore of finite type (`LieAlgebra.Basis.isFiniteType`; over the zero
ring it has no node); such a datum has a reduced word `w` of the longest element of the Weyl
group (`QuantumGroup.CartanDatum.IsFiniteType.exists_isLongestWord`), along which the R-matrices
below are formed. The product `B(hᵢ, hᵢ) dᵢ` is a unit and is the same for adjacent nodes, which
gives invertible scalars `c_κ`, one for each component `κ` of the Dynkin diagram, with
`B(hᵢ, hᵢ) c_κ dᵢ = 1` for the nodes `i` of `κ` (`LieAlgebra.Basis.exists_component_scalar`); the
form on the simple roots is `(αᵢ, αⱼ) = 2 c_κ dᵢ aᵢⱼ` (`QuantumGroup.CartanDatum.formOfScale`),
for which `(αᵢ, αᵢ) B(hᵢ, hᵢ) = 4`, and its constants are the `c_κ`
(`QuantumGroup.CartanDatum.C_eq_C_formOfScale`), so that `U_ℏ(g)` is the algebra with
`q = exp(c_κ ℏ)` on the component `κ`. The components cut `g` into blocks: there are endomorphisms
`π_κ` of the Lie algebra `g`, idempotent, with commuting images and adding up to the identity,
where `π_κ` fixes the generators of the nodes of `κ` and kills the others, and for each `κ` there
is a nondegenerate invariant symmetric form `B_κ` on the whole of `g` that is matched to `C` by
the single scalar `c_κ` and whose Casimir tensor `t_κ` has the same component in the block `κ` as
`t`, the sum of these components being `t` (`LieAlgebra.Basis.exists_isBlockFamily_blockForm`).
For `(g, B_κ)` the one-parameter algebra `U_ℏ(g)` at `q = exp(c_κ ℏ)` has an isomorphism `ψ_κ`
onto `U(g)[[ℏ]]` with `ψ_κ(Hᵢ) ≡ hᵢ` modulo `ℏ` and a twist `F_κ` such that `ψ_κ` carries the
coproduct and the universal R-matrix `D Θ⁻¹` to `F_κ Δ₀ F_κ⁻¹` and `F_κ,₂₁ exp(ℏ t_κ / 2) F_κ⁻¹`,
and the twist by `F_κ` of the trivial associator is an associator of `(g, t_κ)`
(`QuantumGroup.UhB.exists_isTwistPackageOp_of_rat`). This is obtained first at `q = exp(-c_κ ℏ)`
for the form `R̃ R̊` of the R-matrix (`QuantumGroup.UhB.exists_isTwistPackage_of_rat`): over a
field, `U_ℏ(g)` is isomorphic to `U(g)[[ℏ]]` as an algebra
(`QuantumGroup.UhB.exists_algEquiv_formalSeries`); its coproduct, carried to `U(g)[[ℏ]]`, is the
cocommutative coproduct modulo `ℏ` and so is conjugate to it by a series `F₁`, because the
derivations of `g` into `U(g) ⊗ U(g)` are inner
(`UniversalEnvelopingAlgebra.exists_isQuasitriangularTwist`); the twist by `F₁` of the trivial
associator and the series `R₁ = F₁,₂₁⁻¹ R F₁` are invariant and satisfy the pentagon and hexagon
relations, the R-matrix being universal by the theorem of Drinfeld and Jimbo
(`QuantumGroup.UhB.isUniversalRMatrix_rMatrix_proved`); `R₁,₂₁ R₁` acts on the tensor square of a
highest weight vector of the adjoint representation as `exp(ℏ t_κ)` does
(`QuantumGroup.UhB.exists_topScalar_of_top`), which gives an invariant series `J` with
`J₂₁⁻¹ R₁ J = exp(ℏ t_κ / 2)` for which the twist by `F₁ J` of the trivial associator is an
associator (`UniversalEnvelopingAlgebra.IsQuasitriangularTwist.exists_isAlgAssociator`); Drinfeld
works over a field of characteristic zero, and over `k` the twist and the isomorphism are extended
from the rational span of the Chevalley generators, a form over `ℚ` of `g` and of `c_κ B_κ`
(`QuantumGroup.UhB.exists_isTwistPackage_of_isUnit`). It is then carried to `q = exp(c_κ ℏ)` and
the form `D Θ⁻¹` by the isomorphism of the two algebras that fixes the generators and the twist
`D F₂₁` (`QuantumGroup.UhB.IsTwistPackage.exists_isTwistPackageOp`). The maps `U(π_κ) ∘ ψ_κ` have
commuting images and glue to an isomorphism `ψ` of `U_ℏ(g)` onto `U(g)[[ℏ]]`
(`QuantumGroup.UhComp.ofSeries.exists_algEquiv_formalSeries`); with the product `F₀` of the images
of the `F_κ` in the blocks, `ψ` carries the coproduct to `F₀ Δ₀ F₀⁻¹` and the universal R-matrix,
the product of those of the components, to `F₀,₂₁ exp(ℏ t / 2) F₀⁻¹`, and the twist by `F₀` of the
trivial associator is an associator of `(g, t)`
(`QuantumGroup.UhComp.ofSeries.exists_isTwistPackage`,
`QuantumGroup.UhComp.ofSeries.exists_isTwistPackage_of_rat`; over the zero ring all the algebras
are zero); the universal R-matrix is one for the coproduct because those of the components are
(`QuantumGroup.UhB.isUniversalRMatrix_rMatrixOp_of_rat`,
`QuantumGroup.UhComp.ofSeries.isUniversalRMatrix_rMatrixOp`). The series of `Φ` is another
associator of `(g, t)` (`Associator.IsDrinfeldAssociator.isAlgAssociator_eval`), and two
associators differ by the twist by an invariant symmetric series (`LieAlgebra.twistBetween_spec`,
the uniqueness in Drinfeld's quantization theorem), which gives `F`
(`QuantumGroup.UhComp.ofSeries.IsTwistPackage.exists_twistedAssociator_eq_one`). The functor that
keeps the underlying module and lets `F⁻¹` act on tensor products is a braided monoidal
equivalence from the Drinfeld category to the modules over the twisted `U(g)[[ℏ]]`
(`TopologicallyFreeLieModule.exists_equivalence_braided_toModule`), and restriction along `ψ` is
one to the modules over `U_ℏ(g)`
(`Hadic.TopologicallyFreeModule.exists_equivalence_braided_restrict`). -/
theorem QuantumGroup.UhComp.exists_twist_equivalence_proved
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
              e.functor) := by
  -- the matrix of `b` is that of `C`, which is of finite type
  have := hg.isKilling
  have := hg.isCartanSubalgebra
  have := hg.isTriangularizable
  have hb : ∀ i j, b.A i j = C.cartan j i := b.A_eq_of_lie_h_e hg.lie_h_e
  have hC : C.IsFiniteType := by
    rcases subsingleton_or_nontrivial k with hk | hk
    · -- over the zero ring there is no `sl₂`-triple, so no node
      have := Module.subsingleton k g
      have : IsEmpty I := ⟨fun i => (b.sl2 i).e_ne_zero (Subsingleton.elim _ _)⟩
      exact fun v hv => absurd (Subsingleton.elim v 0) hv
    · exact LieAlgebra.Basis.isFiniteType b C hb
  -- a reduced word of the longest element of the Weyl group, along which the R-matrix is formed
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hτ : LieAlgebra.IsSymmInvariantTensor k (LieAlgebra.casimirTensor B) :=
    LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm B hsymm hinv
  have hΦev := Associator.IsDrinfeldAssociator.isAlgAssociator_eval hΦ hτ
  -- the universal R-matrix of `U_h(𝔤)` over the rational numbers
  have hRℚ : Hadic.IsUniversalRMatrix ℚ (QuantumGroup.UhB.comul ℚ C (-1))
      (QuantumGroup.UhB.rMatrix.quasi ℚ C (-1) w * QuantumGroup.UhB.rMatrix.cartan ℚ C (-1) 1) := by
    have e : QuantumGroup.UhB.rMatrix.cartan ℚ C (-1) (-(-1)) =
        QuantumGroup.UhB.rMatrix.cartan ℚ C (-1) 1 :=
      congrArg (QuantumGroup.UhB.rMatrix.cartan ℚ C (-1)) (neg_neg 1)
    rw [← e]
    exact QuantumGroup.UhB.isUniversalRMatrix_rMatrix_proved ℚ C hC w hw
  -- the units of the components; every existence statement below is named before it is
  -- taken apart, which keeps the large goal out of the way
  have hcu := b.exists_component_scalar C hb B hB hsymm hinv
  obtain ⟨cu, hcu⟩ := hcu
  have hc : ∃ c : C.Component → k, c = (fun κ => (cu κ : k)) ∧
      ∀ i, B (b.h i) (b.h i) * (c (C.component i) * C.d i) = 1 := ⟨_, rfl, hcu⟩
  obtain ⟨c, hcc, hc⟩ := hc
  have h₀ :=
    QuantumGroup.UhComp.ofSeries.exists_isTwistPackage_of_rat C hC b hb B hB hsymm hinv c hc w hw
      hRℚ
  -- the series of the components are the constants of that form
  have hcc' : (PowerSeries.C ∘ c : C.Component → PowerSeries k) =
      C.formConstant k (QuantumGroup.CartanDatum.formOfScale k C cu) :=
    QuantumGroup.CartanDatum.family_eq_of_form k C _ _ _
      (fun i => by rw [hcc]; exact QuantumGroup.CartanDatum.C_eq_C_formOfScale k C cu i)
      (fun _ => rfl)
  rw [hcc'] at h₀
  obtain ⟨⟨F₀, ψ, h₀⟩, hUR⟩ := h₀
  have hF := h₀.exists_twistedAssociator_eq_one hτ hΦev
  obtain ⟨F, hF, htw⟩ := hF
  have hM₁ := hΦev.exists_braidedCategory hτ
  obtain ⟨M₁, B₁, hM₁, hB₁⟩ := hM₁
  -- the structure of `U_ℏ(g)` carried to `U(g)[[ℏ]]` along `ψ`
  have hΔψ := Hadic.exists_transport_algEquiv ψ
      (QuantumGroup.UhComp.ofSeries.comul k C (C.formConstant k
          (QuantumGroup.CartanDatum.formOfScale k C cu)))
    (QuantumGroup.UhComp.ofSeries.counit k C (C.formConstant k
        (QuantumGroup.CartanDatum.formOfScale k C cu)))
    (QuantumGroup.UhComp.ofSeries.antipode k C (C.formConstant k
        (QuantumGroup.CartanDatum.formOfScale k C cu)))
  obtain ⟨Δ, ε, S, hΔψ, hεψ, hSψ⟩ := hΔψ
  have hbi := QuantumGroup.UhComp.ofSeries.isBialgebra k C (C.formConstant k
      (QuantumGroup.CartanDatum.formOfScale k C cu))
  have hΔ : Hadic.IsBialgebra k Δ ε := hbi.of_algEquiv ψ hΔψ hεψ
  have hR := hUR.of_algEquiv ψ hΔψ rfl
  have hS : Hadic.IsAntipode k Δ ε S :=
    (QuantumGroup.UhComp.ofSeries.isAntipode_antipode k C (C.formConstant k
        (QuantumGroup.CartanDatum.formOfScale k C cu))).of_algEquiv ψ hΔψ
      hεψ hSψ
  -- the formulas for the transported structure
  have hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := fun x => by
    have h := hF.comul (ψ.symm x)
    rw [hΔψ, AlgEquiv.apply_symm_apply] at h
    exact h
  have hεU : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x := fun x => by
    have h := hF.counit (ψ.symm x)
    rw [AlgEquiv.apply_symm_apply, ← hεψ, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hRF : Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
          (QuantumGroup.UhComp.rMatrixOp.ofSeries k C (C.formConstant k
              (QuantumGroup.CartanDatum.formOfScale k C cu)) hC w)) =
      PowerSeries.map
          (UniversalEnvelopingAlgebra.legs k g
            (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        UniversalEnvelopingAlgebra.expHalf k g (LieAlgebra.casimirTensor B) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := hF.rMatrix
  -- the categories
  have hM₂ := Hadic.TopologicallyFreeModule.exists_braidedCategory hΔ hR
  obtain ⟨M₂, B₂, hM₂, hB₂⟩ := hM₂
  have hM₃ := Hadic.TopologicallyFreeModule.exists_braidedCategory hbi hUR
  obtain ⟨M₃, B₃, hM₃, hB₃⟩ := hM₃
  have h₁₂ := TopologicallyFreeLieModule.exists_equivalence_braided_toModule
    (hF.counit_twist 0) (hF.counit_twist 1) hΦev.invariant htw hτ.2 hΔF hεU hRF hR.mul_comul hΔ
    M₁ B₁ hM₁.struct hB₁ M₂ B₂ hM₂ hB₂
  have h₂₃ := Hadic.TopologicallyFreeModule.exists_equivalence_braided_restrict ψ
    hΔψ hεψ rfl hR.mul_comul hUR.mul_comul hΔ hbi M₂ B₂ hM₂ hB₂ M₃ B₃ hM₃ hB₃
  obtain ⟨e, ⟨he⟩⟩ := h₁₂
  obtain ⟨e', ⟨he'⟩⟩ := h₂₃
  have he'' : Nonempty (@Functor.Braided (TopologicallyFreeLieModule k g) _ M₁ B₁
      (Hadic.TopologicallyFreeModule k (QuantumGroup.UhComp.ofSeries k C (C.formConstant k
          (QuantumGroup.CartanDatum.formOfScale k C cu)))) _
      M₃ B₃ (e.trans e').functor) := by
    let _ := M₁
    let _ := B₁
    let _ := M₂
    let _ := B₂
    let _ := M₃
    let _ := B₃
    let _ := he
    let _ := he'
    exact ⟨(inferInstance : (e.functor ⋙ e'.functor).Braided)⟩
  -- the invariant form on the simple roots dual to `B`, with the constants `cu`
  have hBf : ∀ i, (QuantumGroup.CartanDatum.formOfScale k C cu).1 i i * B (b.h i) (b.h i) = 4 :=
    fun i => by
      rw [QuantumGroup.CartanDatum.formOfScale_apply, C.cartan_diag, map_mul, map_mul, map_ofNat,
        map_natCast, map_intCast, Int.cast_ofNat]
      linear_combination 4 * hcu i
  exact ⟨F, hF.coeff_zero, hF.counit_twist 0, hF.counit_twist 1, htw, M₁, B₁, Δ, ε,
    Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
      (QuantumGroup.UhComp.rMatrixOp.ofSeries k C _ hC w), S, hΔ, M₂, B₂, hM₁, hB₁, hΔF, hRF,
    hS, hR, hM₂, hB₂, ⟨e, ⟨he⟩⟩, hC, QuantumGroup.CartanDatum.formOfScale k C cu,
    w, hw, hBf,
    QuantumGroup.UhComp.comul k C _, QuantumGroup.UhComp.antipode k C _, rfl, rfl,
    QuantumGroup.UhComp.ofSeries.counit k C _, hbi, M₃, B₃,
    ⟨ψ, hΔψ, hεψ, hSψ, rfl⟩, hUR, hM₃, hB₃, e.trans e', he''⟩
