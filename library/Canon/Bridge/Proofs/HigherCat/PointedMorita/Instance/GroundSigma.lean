import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CellsDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.GroundReversal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround

/-!
# The reversal of the ground of cells of composite algebras

An endomorphism of the ground diagram of a Segal diagram acts on the families of ground chains,
naturally in maps of diagrams. For the cells of composite algebras the reversal of the second
direction gives the map which the reversal of a ground asks for, natural in maps of ambients.

## Main definitions and results

* `HigherCat.GammaFibred.groundEndo`, `HigherCat.GammaFibred.families_groundEndo_naturality`
* `HigherCat.Bridge.cellsGround`, `HigherCat.Bridge.groundSigma`
* `HigherCat.Bridge.gammaGroundMap_groundSigma`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace GammaFibred

open PointedMorita

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B)

/-- The map of ground calculi of an endomorphism of the ground diagram. -/
noncomputable def groundEndo (σ : ground A ⟶ ground A) :
    (groundCalculus hA).Hom (groundCalculus hA) where
  toHom := chainsMap (isSegalDiagram_ground hA) (isSegalDiagram_ground hA) σ
  isPath_mor _ := trivial

/-- Endomorphisms commuting with a map of diagrams commute with it on families. -/
theorem families_groundEndo_naturality (φ : A ⟶ B) {σ : ground A ⟶ ground A}
    {σ' : ground B ⟶ ground B} (h : groundDiagramMap φ ≫ σ' = σ ≫ groundDiagramMap φ) :
    (groundEndo hA σ).families.comp (groundCalculusMap hA hB φ).families =
      (groundCalculusMap hA hB φ).families.comp (groundEndo hB σ').families := by
  rw [← WeakCalculus.Hom.families_comp, ← WeakCalculus.Hom.families_comp]
  have e : ((groundEndo hA σ).comp (groundCalculusMap hA hB φ)).toHom =
      ((groundCalculusMap hA hB φ).comp (groundEndo hB σ')).toHom :=
    ((chainsMap_comp _ _ _ σ (groundDiagramMap φ)).symm.trans
      (congrArg (chainsMap _ _) h.symm)).trans (chainsMap_comp _ _ _ (groundDiagramMap φ) σ')
  revert e
  generalize (groundEndo hA σ).comp (groundCalculusMap hA hB φ) = F
  generalize (groundCalculusMap hA hB φ).comp (groundEndo hB σ') = F'
  obtain ⟨F, _⟩ := F
  obtain ⟨F', _⟩ := F'
  rintro rfl
  rfl

end GammaFibred

namespace Bridge

open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

/-- The ground of the cells of degree `j` of composite algebras. -/
noncomputable abbrev cellsGround : Ground.{u} :=
  gammaGround (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))

/-- **The reversal of the ground of cells of composite algebras.** -/
noncomputable def groundSigma :
    (cellsGround S hn hgood hj₀ hj).base.toSquareData.Hom
      (cellsGround S hn hgood hj₀ hj).base.toSquareData :=
  (groundEndo (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
    (groundReversal S hj)).families

variable {S} {S' : Canon.SymmetricMonoidalQuasicategory.{u}}

open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap)

/-- **The reversal commutes with maps of diagrams.** -/
theorem gammaGroundMap_groundSigma (η : S.diagram ⟶ S'.diagram)
    (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n))
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) s →
          Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p))) :
    (groundSigma S hn hgood hj₀ hj).comp
        (gammaGroundMap (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
          (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))
          (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))).base =
      (gammaGroundMap (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
          (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))
          (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))).base.comp
        (groundSigma S' hn hgood' hj₀ hj) :=
  families_groundEndo_naturality _ _ _ (groundReversal_naturality η hj h)

end Bridge

end HigherCat
