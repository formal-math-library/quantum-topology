import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalColours
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalTrace
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass

/-!
# The dualising sheaf and its trace on the self-product

Let pushforward along `f : X ⟶ Y` be a left adjoint, let base change and the projection formula
hold for the maps of the square of `fibreProduct f f` and let the pushforward `Q` of the unit along
the diagonal have a dual.  Then some sheaf `E` represents the maps from pushforwards to the unit
and comes with a map `τ : Q ⟶ q^* E` on the self-product that, after every monoidal functor `F`,
turns maps `c ⊗ F Q ⟶ F (q^* E)` into maps `c ⟶ F Q`, itself going to the unit of the diagonal.

## Main results

* `DerivedGeometry.Prestack.exists_dualising_trace`: the statement.
-/

universe u w w'

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Functor.OplaxMonoidal (η)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)

/-- **The dualising sheaf and its trace.** -/
theorem exists_dualising_trace
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    {R : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adjR : InfinityCat.Adjunction G R)
    {G₁ : underlyingQCat (qcohMonoidal hq (fibreProduct f f)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj₁ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f f)) G₁)
    {G₂ : underlyingQCat (qcohMonoidal hq (fibreProduct f f)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj₂ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.snd f f)) G₂)
    {GΔ : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq (fibreProduct f f))}
    (adjΔ : InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) GΔ)
    {G'' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj f) f)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement f))}
    (adj'' : InfinityCat.Adjunction
      (qcatPullback hq (fibreProduct.fst (pathReplacement.proj f) f)) G'')
    (hbc : IsExchangeEquivalence adj adj₁ (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f f)) (fibreProduct.pullbackTransformation f f))
    (hbc' : IsExchangeEquivalence adj adj'' (qcatPullback hq (pathReplacement.proj f))
      (qcatPullback hq (fibreProduct.snd (pathReplacement.proj f) f))
      (fibreProduct.pullbackTransformation (pathReplacement.proj f) f))
    (hpf : SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hq f) adj)
    (hpf₁ : SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f f)) adj₁)
    (hpf₂ : SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f f)) adj₂)
    (hpfΔ : SatisfiesProjectionFormula
      (isSymmetricMonoidalFunctor_pullback hq (selfDiagonal f)) adjΔ)
    {Γ} (adjπ : colourPullback hq f ⊣ Γ)
    {p'} (adjp : colourPullback hq (fibreProduct.fst f f) ⊣ p')
    {Δ'} (adjC : colourPullback hq (selfDiagonal f) ⊣ Δ') {D'}
    (hdual : Nonempty (ExactPairing (Δ'.obj (𝟙_ _)) D'))
    (hgen : ∀ (Z) (tr : p'.obj Z ⟶ 𝟙_ _), (∀ a b b' V,
      Nonempty (ExactPairing b b') → Nonempty (ExactPairing V (Γ.obj b')) →
        Function.Bijective fun g : (colourPullback hq (fibreProduct.snd f f)).obj a ⊗
          (colourPullback hq (fibreProduct.fst f f)).obj b ⟶ Z => p'.map g ≫ tr) →
      ∀ N, Function.Bijective fun g : N ⟶ Z => p'.map g ≫ tr) :
    ∃ (E : _) (ε : Γ.obj E ⟶ 𝟙_ _),
      (∀ c, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε) ∧
      ∃ τ : Δ'.obj (𝟙_ _) ⟶ (colourPullback hq (fibreProduct.snd f f)).obj E,
        ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
          (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))) ⥤ M)
          [F.Monoidal],
        ∃ Φ : ∀ c : M, (c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
            F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)) ≃
          (c ⟶ F.obj (Δ'.obj (𝟙_ _))),
        (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
            F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)),
          Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
        Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) = Functor.LaxMonoidal.ε F ≫
          F.map (adjC.homEquiv _ _ (η (colourPullback hq (selfDiagonal f)))) := by
  obtain ⟨dual⟩ := hdual
  have := isLeftAdjoint_colourFunctor_rightAdjoint
    (isSymmetricMonoidalFunctor_pullback hq f) adj adjR adjπ
  let adjΓ := CategoryTheory.Adjunction.ofIsLeftAdjoint Γ
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq
    (fibreProduct.snd f f)) adj₂
  let adjq := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (colourPullback hq (fibreProduct.snd f f))
  obtain ⟨w, hw, hexp, hexq⟩ := exists_selfSquare f hq adj adj₁ hbc adj'' hbc' adjπ adjp adjq
  obtain ⟨i⟩ := nonempty_colourPullback_selfDiagonal_fst f hq
  let j : Δ' ⋙ p' ≅ 𝟭 _ :=
    ((adjp.comp adjC).ofNatIsoLeft i).rightAdjointUniq CategoryTheory.Adjunction.id
  refine ⟨Γ.rightAdjoint.obj (𝟙_ _), adjΓ.counit.app _,
    fun c => adjΓ.bijective_map_comp_counit (𝟙_ _) c, ?_⟩
  exact ProperPushforward.exists_diagonal_trace adjq adjp adjπ w _ adjC hexp hexq
    (isIso_projectionMapRight _ adj hpf adjπ) (isIso_projectionMap _ adj₂ hpf₂ adjq)
    (isIso_projectionMapRight _ adj₁ hpf₁ adjp)
    (fun c => isIso_projectionMap _ adjΔ hpfΔ adjC c _)
    (adjΓ.bijective_map_comp_counit (𝟙_ _)) j D' hgen

end DerivedGeometry.Prestack
