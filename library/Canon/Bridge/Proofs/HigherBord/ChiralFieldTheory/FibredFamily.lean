import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesOfGood

/-!
# The fibration of composite algebras over framed bordisms

In a good target the diagram of choices for the chiral homology of an algebra over little discs has
a trivial fibration onto the framed bordisms and a map to composite algebras under which every
bordism goes to its chiral homology.

## Main results

* `Canon.DiscAlgebra.exists_chiralHomologyFibration`
-/

universe u

open CategoryTheory Opposite Simplicial

namespace Canon

open Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- Chiral homology as a map on a diagram with a trivial fibration onto the framed bordisms. -/
theorem DiscAlgebra.exists_chiralHomologyFibration (hS : S.IsGood) (D : DiscAlgebra n S) :
    ∃ (P : GammaSpace.{u + 1} n) (π : P ⟶ PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0})
      (T : P ⟶ (S.moritaGamma n).truncate),
      (∀ p, (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (π.app p)) ∧
      ∀ (v : MultiSimplex (n + 1))
        (p : (P.obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌),
        D.IsChiralHomologyOfBordism v
          ((π.app (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))).app (op ⦋0⦌) p).down
          (((GammaSpace.intoAmbient T).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) p) := by
  obtain ⟨Ψ, hr, hc⟩ := DiscsAndFamilies.exists_universalExtension hS D
  let Φ := Ψ.toNerveSection
  have hext : ∀ {N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
      D.IsChiralHomologyExtension M (DiscsAndOpens.restrictSection Φ M) :=
    DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder hr hc
  have hiso : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T'), IsIso φ.map →
      (∀ X, IsWeakEquivalence (DiscsAndFamilies.postcompMap φ X)) →
        PieceValues.InvertsTupleMap Φ φ :=
    fun φ _ ↦ DiscsAndFamilies.invertsTupleMap_of_isWeakEquivalence hc φ
  have hinert : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → SegalGamma.IsInert φ.map → PieceValues.Covers φ →
        PieceValues.InvertsTupleMap Φ φ := DiscsAndFamilies.invertsTupleMap_of_isInert hr hc
  have hunion : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → (∀ i, φ.map.toFun i ≠ none) → PieceValues.Covers φ →
        PieceValues.InvertsTupleMap Φ φ := DiscsAndFamilies.invertsTupleMap_of_covers hc
  let V := PieceValues.ofSection Φ
  have hI : V.InvertsOverIdentities := PieceValues.invertsOverIdentities_ofSection Φ hiso
  exact ⟨choices V, choices.forget V, choices.toMorita V,
    choices.rlp_forget_app (V := V) @hI
      (PieceValues.invertsMerging_ofSection Φ hinert hunion)
      fun _ P ↦ P.isMoritaFamily hI (PieceValues.invertsInert_ofSection Φ hinert) fun v _ Q r ↦
        CategoryTheory.Functor.map_id (S.gridDiagram n) (SegalGamma.mk 1) ▸
          PreChoice.isCompositeAlgebra_atVertex hext hiso hunion Q (𝟙 _)
            (MultiSimplex.toSnocZero v) r 0,
    fun v c ↦ D.isChiralHomologyOfBordism_intoAmbient Φ v c (hext _) fun f hf ↦
      CutBoxes.isEquivalenceEdge_restrictSection_pieces Φ hiso f hf⟩

end Canon
