import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.BoxGeneration
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingTrace

/-!
# The dualising sheaf of a map of perfect stacks

Let `f : X ⟶ Y` be a map of perfect Artin stacks with `fibreProduct f f` perfect, over a field of
characteristic zero.  Pushforward along `f` is then a left adjoint, base change holds for the
squares of the self-product and the projection formula for `f`, the two projections and the
diagonal (Ben-Zvi, Francis and Nadler, Proposition 3.10).  So the dualising sheaf and its trace
exist once the pushforward of the unit along the diagonal has a dual, exterior products detect
zero objects and pushforward to `Y` keeps dualisable objects.

## Main results

* `DerivedGeometry.Prestack.exists_dualising_inputs`: the functors and their properties.
* `DerivedGeometry.Prestack.exists_dualising_trace_of_perfect`: the dualising sheaf and its trace.
-/

universe u w w'

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Functor.OplaxMonoidal (η)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback along a map of perfect Artin stacks has a right adjoint, with the projection formula,
and on homotopy categories. -/
theorem exists_pushforward_perfect {S T : Prestack k} (g : S ⟶ T) (hS : IsPerfectArtinStack S)
    (hT : IsPerfectArtinStack T) :
    ∃ (G : underlyingQCat (qcohMonoidal hq S) ⟶ underlyingQCat (qcohMonoidal hq T))
      (adj : InfinityCat.Adjunction (qcatPullback hq g) G),
      SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hq g) adj ∧
        (colourPullback hq g).IsLeftAdjoint := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange g hS.2.1.1 hT.2.1.1 hS hT
  exact ⟨G, adj, satisfiesProjectionFormula_pullback hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory isStableCategory_moduleCategory
    isCompatibleWithColimitsOfShape_modProj exists_adjunction_baseChange g hS hT adj,
    isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq g) adj⟩

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pushforward along a map of perfect Artin stacks has a right adjoint. -/
theorem exists_rightAdjoint_pushforward (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G) :
    ∃ R, Nonempty (InfinityCat.Adjunction G R) := by
  have : Quasicategory (QCoh X : SSet.{u + 1}) := hX.2.1.1
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := hY.2.1.1
  exact exists_adjunction_of_overObjects _ fun d =>
    exists_isStronglyFinal_overObjects hX.2.1.isPresentable
      (hasSmallFillers_of_locallySmall hY.2.1.2.2.1) _
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_of_adjunction hq
        exists_isPresentable_moduleCategory isStableCategory_moduleCategory
        exists_adjunction_baseChange f hX.2.1.1 hY.2.1.1 adj hX hY)) d

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The inputs of the dualising sheaf.** -/
theorem exists_dualising_inputs (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    (hT : IsPerfectArtinStack (fibreProduct f f)) :
    ∃ (G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y))
      (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
      (R : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq X))
      (_ : InfinityCat.Adjunction G R)
      (G₁ : underlyingQCat (qcohMonoidal hq (fibreProduct f f)) ⟶
        underlyingQCat (qcohMonoidal hq X))
      (adj₁ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f f)) G₁)
      (G₂ : underlyingQCat (qcohMonoidal hq (fibreProduct f f)) ⟶
        underlyingQCat (qcohMonoidal hq X))
      (adj₂ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.snd f f)) G₂)
      (GΔ : underlyingQCat (qcohMonoidal hq X) ⟶
        underlyingQCat (qcohMonoidal hq (fibreProduct f f)))
      (adjΔ : InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) GΔ)
      (G'' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj f) f)) ⟶
        underlyingQCat (qcohMonoidal hq (pathReplacement f)))
      (adj'' : InfinityCat.Adjunction
        (qcatPullback hq (fibreProduct.fst (pathReplacement.proj f) f)) G''),
      IsExchangeEquivalence adj adj₁ (qcatPullback hq f)
          (qcatPullback hq (fibreProduct.snd f f)) (fibreProduct.pullbackTransformation f f) ∧
      IsExchangeEquivalence adj adj'' (qcatPullback hq (pathReplacement.proj f))
          (qcatPullback hq (fibreProduct.snd (pathReplacement.proj f) f))
          (fibreProduct.pullbackTransformation (pathReplacement.proj f) f) ∧
      SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hq f) adj ∧
      SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f f)) adj₁ ∧
      SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f f)) adj₂ ∧
      SatisfiesProjectionFormula (isSymmetricMonoidalFunctor_pullback hq (selfDiagonal f)) adjΔ ∧
      (colourPullback hq f).IsLeftAdjoint ∧
      (colourPullback hq (fibreProduct.fst f f)).IsLeftAdjoint ∧
      (colourPullback hq (selfDiagonal f)).IsLeftAdjoint := by
  obtain ⟨G, adj, hpf, hl⟩ := exists_pushforward_perfect hq f hX hY
  obtain ⟨R, ⟨adjR⟩⟩ := exists_rightAdjoint_pushforward hq f hX hY adj
  obtain ⟨G₁, adj₁, hpf₁, hl₁⟩ := exists_pushforward_perfect hq (fibreProduct.fst f f) hT hX
  obtain ⟨G₂, adj₂, hpf₂, -⟩ := exists_pushforward_perfect hq (fibreProduct.snd f f) hT hX
  obtain ⟨GΔ, adjΔ, hpfΔ, hlΔ⟩ := exists_pushforward_perfect hq (selfDiagonal f) hX hT
  obtain ⟨G'', ⟨adj''⟩⟩ := exists_adjunction_fibreProduct hq f hX hY (pathReplacement.proj f)
    (underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj f) f))).property
    (underlyingQCat (qcohMonoidal hq (pathReplacement f))).property
  exact ⟨G, adj, R, adjR, G₁, adj₁, G₂, adj₂, GΔ, adjΔ, G'', adj'',
    isExchangeEquivalence_of_isPerfectArtinStack hq f hX hY f adj adj₁,
    isExchangeEquivalence_of_isPerfectArtinStack hq f hX hY (pathReplacement.proj f) adj adj'',
    hpf, hpf₁, hpf₂, hpfΔ, hl, hl₁, hlΔ⟩

/-- **The dualising sheaf and its trace for perfect stacks**, when the pushforward of the unit
along the diagonal has a dual, exterior products detect zero objects and pushforward to `Y` keeps
dualisable objects. -/
theorem exists_dualising_trace_of_perfect (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    (hT : IsPerfectArtinStack (fibreProduct f f))
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq (fibreProduct.fst f f)).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd f f)).obj (n j) ⟶ Z)) → Limits.IsZero Z)
    {Γ} (adjπ : colourPullback hq f ⊣ Γ)
    (hΓ : ∀ b b', Nonempty (ExactPairing b b') → ∃ V, Nonempty (ExactPairing V (Γ.obj b')))
    {p'} (adjp : colourPullback hq (fibreProduct.fst f f) ⊣ p')
    {Δ'} (adjC : colourPullback hq (selfDiagonal f) ⊣ Δ') {D'}
    (hdual : Nonempty (ExactPairing (Δ'.obj (𝟙_ _)) D')) :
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
  obtain ⟨G, adj, R, adjR, G₁, adj₁, G₂, adj₂, GΔ, adjΔ, G'', adj'', hbc, hbc', hpf, hpf₁, hpf₂,
    hpfΔ, -, -, -⟩ := exists_dualising_inputs hq f hX hY hT
  exact exists_dualising_trace hq f adj adjR adj₁ adj₂ adjΔ adj'' hbc hbc' hpf hpf₁ hpf₂ hpfΔ
    adjπ adjp adjC hdual fun Z tr hbox N => bijective_trace_of_boxes hq
      (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
      isStableCategory_moduleCategory isCompatibleWithColimitsOfShape_modProj
      exists_adjunction_baseChange f hX hT hdet hΓ adjp Z tr hbox N

end DerivedGeometry.Prestack
