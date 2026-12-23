/-
Bicolimits of representations are universal cocones for an algebra of comodules with the cells.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.PlanesValue
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Forms
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingLaws

/-!
# Universality from the cells of the generators

For the disk algebra of comodules with trivial twist, the cells of the generators in the
coordinate of one plane make bicolimits of the representations of powers universal cocones of the
functor read from the algebra.

## Main results

* `FactorizationHomology.Bridge.PlanesCells.exists_isCoherent`: coherent partitions from cells.
* `FactorizationHomology.Bridge.exists_universal_of_planesCells`: the universal cocone.
-/

universe w

open CategoryTheory Limits InfinityCat PrTensor PrTensor.PrOp.Fam
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]

section Cells

variable {hC : ContinuousComp
    (OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {hP : ∀ n, P (planes.{w + 1} n)} {hF : PlanesLaws F hP}
  {u : F.obj (planesObj hP 1) ⥤ Comod.{w, w, w} k H} [u.IsEquivalence]

/-- The cells of the generators make the partitions coherent. -/
theorem PlanesCells.exists_isCoherent (S : PlanesCells hF u) :
    ∃ Q : PlanesProduct hF u, Q.IsCoherent :=
  let ⟨Q, h₃, h₂, h₁⟩ := S.exists_planesProduct
  ⟨Q, ⟨h₃, h₂, h₁⟩⟩

end Cells

/-- **The universal cocone from the cells of the generators**, in a coordinate of one plane
isomorphic to the only member. -/
theorem exists_universal_of_planesCells [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)]
    {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebraOf A ⟨Comod.{w, w, w} k H⟩ (Iso.refl _))
    (eA : readObj (diskData A) (planesObj isDiskFamily_planes.{w} 1) = single (comodPr k H))
    (u : (readFunctor (diskData A)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤
      Comod.{w, w, w} k H) [u.IsEquivalence] (hu : Nonempty (u ≅ oneEval eA))
    (hS : Nonempty (PlanesCells (planesLaws_readFunctor hA) u))
    {M : Surface.{w + 1} false} [BoundarylessManifold M.corners M] {M₀ : Type w}
    [TopologicalSpace M₀] (q : M ≃ₜ M₀) {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {hobj : ∀ U : Canon.DiscOpens 2 M₀, IsLocallyPresentable.{w} (Canon.AlgebraicRep
      (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components))}
    {hmap : ∀ ⦃U V : Canon.DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (Canon.discRestrict (Canon.affineGroupPoints k H) 2 M₀ h)}
    {σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 M₀ hobj hmap ⟶
      Canon.constPseudofunctor _ D}
    (hσ : Canon.IsBicolimit σ) :
    ∃ K : (diskReading hA.1).PathCocone M D.carrier,
      (diskReadingLinear hA.1).IsUniversal K := by
  obtain ⟨S⟩ := hS
  obtain ⟨Q, hQ⟩ := S.exists_isCoherent
  let e : u.inv ⋙ oneEval eA ≅ 𝟭 (comodPr k H).carrier :=
    Functor.isoWhiskerLeft u.inv hu.some.symm ≪≫ u.asEquivalence.counitIso
  exact exists_universal_of_planesProduct hA.1 eA (Functor.isEquivalence_of_iso e.symm)
    (isCocontinuousLinear_of_iso e.symm ⟨inferInstance, inferInstance, inferInstance⟩)
    Q hQ q hσ

end FactorizationHomology.Bridge

end
