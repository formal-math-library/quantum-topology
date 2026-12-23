/-
The signature weights of composites of good cells add.
-/
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.Model.ContractibleParts
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodCells
import Canon.Lemmas.BordismPresentation.Signature.Model.TensorWeight
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.BordismPresentation.Signature.Wall.PieceEdge

/-!
# Weights of composites of good cells

Along an end at which a representative is good the outside retracts onto the piece, so the
weights of a composite are the sums of those of its parts.  Hence the cells of weight zero good at
their targets are closed under composition.  Tensor products of objects whose bounding surfaces
have contractible parts, and the unit, have such bounding surfaces too.

## Main results

* `isSignature_add_of_isTargetGood`, `isSignature_add_of_isSourceGood`.
* `hasZeroSignature_comp_of_isTargetGood`, `hasZeroSignature_comp_of_isSourceGood`.
* `hasContractibleParts_tensorObj`, `hasContractibleParts_tensorUnit`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace AlgebraicTopology CategoryTheory Bicategory
open BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {A B C : Obj}

/-- **Weights add along a good target.** -/
theorem isSignature_add_of_isTargetGood {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h}
    {z : TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier} (hx : IsTargetGood x)
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (V : Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i₁ ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i₂ ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  obtain ⟨r, hr, hT, -, -⟩ := hx
  exact IsPieceGluing.isSignature_add_of_retraction (e := x.inclTarget) (e' := y.inclSource)
    finrank_closedModel hg x.isRetractiblePiece_inclTarget y.isRetractiblePiece_inclSource
    (x.isRetractiblePiece_inclTarget.mapsTo_closure_compl x.bounding)
    ⟨fun q => r q.1, hr.comp continuous_subtype_val⟩ (fun w _ => hT w) V hV hs ht

/-- **Weights add along a good source.** -/
theorem isSignature_add_of_isSourceGood {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h}
    {z : TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier} (hy : IsSourceGood y)
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (V : Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier)) {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i₁ ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i₂ ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  obtain ⟨r, hr, hS, -, -⟩ := hy
  rw [add_comm s t]
  exact IsPieceGluing.isSignature_add_of_retraction (e := y.inclSource) (e' := x.inclTarget)
    finrank_closedModel hg.symm y.isRetractiblePiece_inclSource x.isRetractiblePiece_inclTarget
    (y.isRetractiblePiece_inclSource.mapsTo_closure_compl y.bounding)
    ⟨fun q => r q.1, hr.comp continuous_subtype_val⟩ (fun w _ => hS w) V hV ht hs

section Cells

variable {M : ComponentwiseSignatureBordismBicategory} {a b c : M.toSymMonBicat.carrier}

/-- A composite of cells of weight zero, the first good at its target, has weight zero. -/
theorem hasZeroSignature_comp_of_isTargetGood {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : (M.hom₂ η).HasZeroSignature) (hθ : (M.hom₂ θ).HasZeroSignature)
    (hgood : IsTargetGoodCell (B := M) η) : (M.hom₂ (η ≫ θ)).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ :=
    M.bicategoryCells.isVComp η θ
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_isTargetGood (hgood x hx) hg U hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη) _ (hU.preimage hg.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ) _ (hU.preimage hg.1.2))

/-- A composite of cells of weight zero, the second good at its source, has weight zero. -/
theorem hasZeroSignature_comp_of_isSourceGood {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : (M.hom₂ η).HasZeroSignature) (hθ : (M.hom₂ θ).HasZeroSignature)
    (hgood : IsSourceGoodCell (B := M) θ) : (M.hom₂ (η ≫ θ)).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ :=
    M.bicategoryCells.isVComp η θ
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_isSourceGood (hgood y hy) hg U hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη) _ (hU.preimage hg.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ) _ (hU.preimage hg.1.2))

/-- The tensor product of two objects whose bounding surfaces have contractible parts has one
too. -/
theorem hasContractibleParts_tensorObj (ha : HasContractibleParts (M.obj a).bounding.carrier)
    (hb : HasContractibleParts (M.obj b).bounding.carrier) :
    HasContractibleParts
      (M.obj (M.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier := by
  obtain ⟨⟨⟨hi, hi'⟩, hc, ⟨hd, -⟩, hd', -⟩, -⟩ := M.obj_tensor a b
  exact ha.of_disjointUnion hb (hd.contMDiff.continuous.isClosedEmbedding hi)
    (hd'.contMDiff.continuous.isClosedEmbedding hi') hc

variable (M) in
/-- The bounding surface of the unit object is empty. -/
theorem hasContractibleParts_tensorUnit :
    HasContractibleParts
      (M.obj M.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier := by
  have : IsEmpty (M.obj M.toSymMonBicat.monoidal.tensorUnit.unit).bounding.carrier := by
    refine ⟨fun p => ?_⟩
    obtain ⟨y, -⟩ := (M.obj M.toSymMonBicat.monoidal.tensorUnit.unit).componentwise.1 p
    exact isEmptyElim (cast (congrArg (fun N : ClosedOrientedManifold 1 => N.carrier)
      M.cells.obj_monoidal.2) y : (ClosedOrientedManifold.empty 1).carrier)
  exact .of_isEmpty

end Cells

end BordismPresentation.Signature
