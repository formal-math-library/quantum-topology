/-
The disk algebra of coherent data on families of planes with standard readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesSelections
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Module
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionAgreement
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesFusing
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanesInput
import Canon.Lemmas.FactorizationHomology.MarkedLoop

/-!
# The disk algebra of data on planes

* `PlanesPseudo.exists_isDiskAlgebraOf`: data on families of planes with standard readings give
  the disk algebra of their balanced braided category, over any commutative ring.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.PlanesPseudo

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (V : PlanesPseudo A)
  (hV : V.HasSelections) {hcoc : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  {pick : ∀ (n : ℕ) (j : Fin n),
    (V.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶ Hom.proj (planesPower A n) j}
  (D : V.StandardReadings hcoc θ pick) (hθ : TensorCat.IsTwist θ)

include hV D hθ in
/-- Data on planes with standard readings give the disk algebra of their category. -/
theorem exists_isDiskAlgebraOf :
    ∃ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k,
      IsDiskAlgebraOf 𝔸 A θ := by
  let hP := V.hasProjections_toDiskPseudo hV
  let K := (V.toDiskAgreement hV).extend hP
  obtain ⟨ι, hK⟩ := (V.toDiskAgreement hV).exists_isInert_extend (hV := hP) pick
  exact ⟨_, FamPseudo.isDiskAlgebraOf_moduleMap hP (toDiskPseudo_isFusing V) hθ (K.planeMul D) ι
    (FamPseudo.isAlgebra_planeMul D K hK) (FamPseudo.isBalanced_planeMul D K hK)
    Surface.isProperAtEnd_id⟩

end FactorizationHomology.Bridge.PlanesPseudo

end
