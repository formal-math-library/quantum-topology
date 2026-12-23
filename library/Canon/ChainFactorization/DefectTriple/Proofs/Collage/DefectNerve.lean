/-
The symmetric monoidal ∞-category of formal unions of pieces with a marked subset.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PartExtension
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SelectionCylinders
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SliceShapes
import Canon.ChainFactorization.DefectTriple.Proofs.Good
import Canon.InfinityCat.TensorPresentable
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DefectPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FormalSelections

/-!
# Extensions to unions of pieces with a marked subset

The formal unions of pieces with a marked subset form a symmetric monoidal ∞-category with
selections.  For a property of pieces invariant under isomorphism, a symmetric monoidal functor
on the families of unions of such pieces extends by colimits to all unions; the extension is left
adjoint to restriction and its unit is invertible.

See more: Lurie, *Higher algebra*, proof of Proposition 3.1.3.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.defectNerve d n`, `defectProj d n`: the ∞-category over `N(Fin_*)`.
* `FieldTheoryResults.DefectTriple.piecesPart`: the families of unions of pieces with a property.
* `FieldTheoryResults.DefectTriple.exists_adjunction_piecesPart`: the extension.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat ChainFactorization MonoidalCategory
open InfinityCat.OperadicNerve (Objects)
open InfinityCat.Rectification InfinityCat.DiskKanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (d n : ℕ)

/-- The ∞-category of operators of formal unions of pieces with a marked subset. -/
abbrev defectNerve : SSet.{1} :=
  OperadicNerve (FormalUnion.points (DefectPiece.points d n))
    (FormalUnion.continuous_comp DefectPiece.continuous_comp)

/-- Its structure map to the nerve of pointed finite sets. -/
abbrev defectProj : defectNerve d n ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

/-- Unions of pieces with a marked subset form a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_defectProj : IsSymmetricMonoidal (defectProj d n) :=
  FormalUnion.isSymmetricMonoidal_proj DefectPiece.continuous_comp

/-- Unions of pieces have selections. -/
theorem hasSelections_defectPoints : HasSelections (FormalUnion.points (DefectPiece.points d n)) :=
  FormalUnion.hasSelections_points (fun a => a.nonempty) DefectPiece.continuous_comp

variable {d n}

/-- The families of unions all whose pieces have a property. -/
abbrev piecesPart (P : DefectPiece d n → Prop) : (defectNerve d n) _⦋0⦌ → Prop :=
  allMembers (DefectUnion.All P)

variable {P : DefectPiece d n → Prop} (hP : ∀ a b, Nonempty (a ≅ b) → P a → P b)

include hP in
/-- All pieces of a disjoint union have the property exactly when all pieces of the parts do. -/
theorem all_iff_of_isDisjointUnion {ι : Type} [Finite ι] {M : ι → DefectUnion d n}
    {S : DefectUnion d n} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (FormalUnion.points (DefectPiece.points d n)) M S inc) :
    DefectUnion.All P S ↔ ∀ i, DefectUnion.All P (M i) :=
  FormalUnion.forall_atom_iff_of_isDisjointUnion DefectPiece.continuous_comp hP h

include hP in
/-- CoCartesian lifts keep the families of unions of pieces with the property. -/
theorem exists_isCoCartesianEdge_piecesPart (v : (defectNerve d n) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (defectProj d n).app _ v) (hv : piecesPart P v) :
    ∃ e : (defectNerve d n) _⦋1⦌, (defectNerve d n).δ 1 e = v ∧
      (defectProj d n).app _ e = f ∧ IsCoCartesianEdge (defectProj d n) e ∧
      piecesPart P ((defectNerve d n).δ 0 e) :=
  exists_isCoCartesianEdge_members (hsel := hasSelections_defectPoints d n) _
    (fun h => all_iff_of_isDisjointUnion hP h) v f hf hv

/-- **The unions of pieces with the property over one union are a small weakly contractible
shape.** -/
theorem isSmallContractibleShape_piecesPart (y : (defectNerve d n) _⦋0⦌)
    (hy : (defectProj d n).app _ y = NFin.pt 1) :
    IsSmallContractibleShape.{0} (idPart (defectProj d n) (piecesPart P) y : SSet.{1}) :=
  isSmallContractibleShape_idPart_single (i := FormalUnion.empty (DefectPiece.points d n))
    (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map (piecesPart P)
    FormalUnion.nonempty_unique_empty_hom
    (fun _ hv _ => (congrArg (DefectUnion.All P) hv).mpr fun i => i.elim0) y hy

include hP in
/-- **Functors on the unions of pieces with the property extend to all unions**, left adjoint to
restriction and with invertible unit. -/
theorem exists_adjunction_piecesPart {C : SymmetricMonoidalInfinityCategory.{1}}
    {κ : Cardinal.{0}} (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    ∃ (_ : Quasicategory (FunTensor (((defectNerve d n).fullSubcomplex_o (piecesPart P)).ι ≫
        defectProj d n) C.proj : SSet.{1}))
      (_ : Quasicategory (FunTensor (defectProj d n) C.proj : SSet.{1}))
      (G : (FunTensor (((defectNerve d n).fullSubcomplex_o (piecesPart P)).ι ≫ defectProj d n)
        C.proj : SSet.{1}) ⟶ (FunTensor (defectProj d n) C.proj : SSet.{1}))
      (res : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (((defectNerve d n).fullSubcomplex_o (piecesPart P)).ι ≫ defectProj d n)
          C.proj : SSet.{1})),
      res ≫ (FunTensor _ C.proj).ι = (FunTensor (defectProj d n) C.proj).ι ≫
        (MonoidalClosed.pre ((defectNerve d n).fullSubcomplex_o (piecesPart P)).ι).app _ ∧
      AreNaturallyEquivalent (𝟙 _) (G ≫ res) ∧
      ∀ a, IsExtendedFrom (defectProj d n) (piecesPart P) C.proj
          ((homVertexEquiv _ _).symm (G.app _ a).1) ∧
        ∃ e : Edge a (res.app _ (G.app _ a)), IsInvertibleEdge e ∧ IsUniversalArrow res e :=
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  exists_adjunction_part hq (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
    (exists_isCoCartesianEdge_piecesPart hP) (isGoodShapes_isSmallContractibleShape hq hC.2.2.2)
    (fun hK k => exists_isColimitCylinder_underlying hq hC.2.2.1.1 hK k)
    (fun x _ => splitsInto_members _ (FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (DefectUnion.All P) _ (fun y hy => isSmallContractibleShape_piecesPart y hy) x)
    fun x f hf hf₀ => exists_lift_hasCofinalCylinder (hasSelections_defectPoints d n)
      (DefectUnion.All P) (fun h => all_iff_of_isDisjointUnion hP h)
      (fun y hy => (isSmallContractibleShape_piecesPart y hy).2) x f hf hf₀

end FieldTheoryResults.DefectTriple

end
