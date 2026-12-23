import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe u

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace TopPair

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The relative singular cohomology group `Hⁿ(X, A; M)` of a pair `(X, A)`: the cohomology in
degree `n` of the relative cochain complex `S^*(X, A; M) = Hom_R(S_*(X, A; R), M)` of cochains on
`X` vanishing on `A`, with the restricted coboundary `δφ = φ ∘ ∂`.
Coefficients: an `R`-module `M` over a commutative ring `R` (Hatcher: an abelian group `G`,
i.e. `R = ℤ`). The pair enters through the map `P.map : P.snd ⟶ P.fst`, and `S_*(X, A; R)` is
the cokernel of the chain map it induces; Hatcher's pairs are the subspace inclusions
`TopPair.ofSubset A`. `P.map` is a topological embedding (field `P.prop`;
`TopPair.RelativeCohomologyFurtherChecks2.isEmbedding_map`), so every pair is a subspace
inclusion up to a homeomorphism of `A` onto its image; nothing lies off Hatcher's domain.
Here ⸢vanishing on `A`⸣ means vanishing on every
singular simplex `P.map ∘ τ` of `X` with `τ` a singular simplex of `A`.
The map `j*` from relative to absolute cochains, precomposition with the quotient map
`S_*(X; R) → S_*(X, A; R)`, is injective, its image in degree `n` is exactly these cochains,
and it commutes with `δ`: see
`TopPair.RelativeCohomologyFurtherChecks.cochainRestriction_f_injective`,
`TopPair.RelativeCohomologyFurtherChecks.mem_range_cochainRestriction_f_iff` and
`TopPair.RelativeCohomologyFurtherChecks.cochainRestriction_comm`.
See more: Friedl, Algebraic topology I-VI, §73.4, first Definition; Anschütz, Lecture notes on étale
cohomology, Definition 2.14.
Catalogue: ht-def-relative-cohomology-group. -/
abbrev singularCohomology (P : TopPair.{u}) (n : ℕ) : ModuleCat.{u} R :=
  (singularCochainComplex R M P).homology n

end TopPair

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The second Kronecker-type pairing at the level of modules,
`Hom_R(A, R) × (A ⊗_R M) → M`, `(f, a ⊗ m) ↦ f(a) • m`: the map `f ⊗ id : A ⊗ M → R ⊗ M`
followed by `R ⊗_R M ≅ M`; written curried, linear in each variable. Applied to `A = C_q` it is the
chain-level pairing `Hom_R(C_*, R) × (C_* ⊗ M) → M`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 50.
See more: Friedl, Algebraic topology I-VI.
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
def kroneckerTensorPairing (A M : ModuleCat.{u} R) :
    (A ⟶ ModuleCat.of R R) →ₗ[R] A ⊗[R] M →ₗ[R] M where
  toFun f := (TensorProduct.lid R M).toLinearMap ∘ₗ f.hom.rTensor M
  map_add' f g := by
    simp only [hom_add, LinearMap.rTensor_add, LinearMap.comp_add]
  map_smul' r f := by
    simp only [hom_smul, LinearMap.rTensor_smul, LinearMap.comp_smul, RingHom.id_apply]

end ModuleCat

namespace ChainComplex

variable {R : Type u} [CommRing R] {ι : Type*} [AddRightCancelSemigroup ι] [One ι]
  (C : ChainComplex (ModuleCat.{u} R) ι) (M : ModuleCat.{u} R)

/-- The adjoint `α : H_q(C ⊗ M) → Hom_R(H^q(C^*), M)` of the second Kronecker-type pairing
`H^q(C^*) × H_q(C ⊗ M) → M`, `([f], [z]) ↦ (f ⊗ id)(z)`, where `C^* = Hom_R(C, R)`: on classes,
`α[z][f] = ModuleCat.kroneckerTensorPairing (C.X q) M f z`. It is well defined because
`⟨f ∘ ∂, z⟩ = ⟨f, ∂z⟩`: a coboundary pairs to zero with a cycle, a cocycle with a boundary.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 50.
See more: Friedl, Algebraic topology I-VI.
Catalogue: ht-con-adjoint-of-the-second-kronecker-type-pairing. -/
def kroneckerTensorAdjoint (q : ι) :
    (((tensorRight M).mapHomologicalComplex _).obj C).homology q ⟶ ModuleCat.of R
      (((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
        _).obj C.op).homology q →ₗ[R] M) :=
  let D := (((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex
    _).obj C.op
  let T := ((tensorRight M).mapHomologicalComplex _).obj C
  have nat : ∀ {A B : ModuleCat.{u} R} (d : A ⟶ B) (g : B ⟶ ModuleCat.of R R) (y : A ⊗[R] M),
      ModuleCat.kroneckerTensorPairing A M (d ≫ g) y =
        ModuleCat.kroneckerTensorPairing B M g (d.hom.rTensor M y) := fun d g y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a m => simp [ModuleCat.kroneckerTensorPairing]
    | add x y hx hy => simp only [map_add, hx, hy]
  let Ψ₁ : D.cycles q ⟶ ModuleCat.of R (T.cycles q →ₗ[R] M) := ModuleCat.ofHom
    (LinearMap.lcomp R M (T.iCycles q).hom ∘ₗ ModuleCat.kroneckerTensorPairing (C.X q) M ∘ₗ
      (D.iCycles q).hom)
  let Ψ₂ : D.homology q ⟶ ModuleCat.of R (T.cycles q →ₗ[R] M) :=
    (D.sc q).descHomology Ψ₁ (ModuleCat.hom_ext <| LinearMap.ext fun g => LinearMap.ext fun z => by
      have key : ∀ (g' : C.X ((ComplexShape.down ι).symm.prev q) ⟶ ModuleCat.of R R)
          (y : C.X q ⊗[R] M), (C.d q ((ComplexShape.down ι).symm.prev q)).hom.rTensor M y = 0 →
          ModuleCat.kroneckerTensorPairing (C.X q) M (C.d q _ ≫ g') y = 0 := fun g' y hy => by
        rw [nat, hy, map_zero]
      have h1 : (D.sc q).iCycles.hom ((D.sc q).toCycles.hom g) = (D.sc q).f.hom g :=
        congrArg (fun φ => φ.hom g) (D.sc q).toCycles_i
      have h2 : (C.d q ((ComplexShape.down ι).symm.prev q)).hom.rTensor M
          ((T.sc q).iCycles.hom z) = 0 := by
        have := congrArg (fun φ => φ.hom z) (T.sc q).iCycles_g
        simp only [ModuleCat.hom_zero] at this
        exact this
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
      change ModuleCat.kroneckerTensorPairing (C.X q) M
        ((D.sc q).iCycles.hom ((D.sc q).toCycles.hom g)) ((T.sc q).iCycles.hom z) = 0
      rw [h1]
      exact key _ _ h2)
  (T.sc q).descHomology (ModuleCat.ofHom Ψ₂.hom.flip) (ModuleCat.hom_ext <| LinearMap.ext fun w =>
    LinearMap.ext fun x => by
      obtain ⟨f, rfl⟩ := (ModuleCat.epi_iff_surjective (D.sc q).homologyπ).1 inferInstance x
      have h3 : Ψ₂.hom ((D.sc q).homologyπ.hom f) = Ψ₁.hom f :=
        congrArg (fun φ => φ.hom f) ((D.sc q).π_descHomology Ψ₁ _)
      have h1 : (T.sc q).iCycles.hom ((T.sc q).toCycles.hom w) = (T.sc q).f.hom w :=
        congrArg (fun φ => φ.hom w) (T.sc q).toCycles_i
      have h2 : C.d ((ComplexShape.down ι).symm.next q) q ≫
          ((D.sc q).iCycles.hom f : C.X q ⟶ ModuleCat.of R R) = 0 := by
        have := congrArg (fun φ => φ.hom f) (D.sc q).iCycles_g
        simp only [ModuleCat.hom_zero] at this
        exact this
      have key : ∀ (f' : C.X q ⟶ ModuleCat.of R R)
          (y : C.X ((ComplexShape.down ι).symm.next q) ⊗[R] M),
          C.d ((ComplexShape.down ι).symm.next q) q ≫ f' = 0 →
          ModuleCat.kroneckerTensorPairing (C.X q) M f' ((C.d _ q).hom.rTensor M y) = 0 :=
        fun f' y hf' => by
        rw [← nat, hf', map_zero, LinearMap.zero_apply]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
      change Ψ₂.hom ((D.sc q).homologyπ.hom f) ((T.sc q).toCycles.hom w) = 0
      rw [h3]
      change ModuleCat.kroneckerTensorPairing (C.X q) M ((D.sc q).iCycles.hom f)
        ((T.sc q).iCycles.hom ((T.sc q).toCycles.hom w)) = 0
      rw [h1]
      exact key _ _ h2)

end ChainComplex
