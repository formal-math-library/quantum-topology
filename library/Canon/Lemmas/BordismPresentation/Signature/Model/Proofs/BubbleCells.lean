/-
The parts of the bubbles and of the counit after its dagger in good data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CellClosed
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleExtend
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The parts of a bubble

A bubble opens by `ε†` and continues by a cell which is good at its target and of weight zero as
soon as the two cells inside are.  A vertical composite through a 1-cell whose bounding
3-manifold has no classes of degree one adds weights, so `μ†` followed by `μ`, which meets in two
balls, has weight zero.

## Main results

* `BordismPresentation.Signature.bubble_eq_comp`.
* `BordismPresentation.Signature.isSignature_add_of_subsingleton_target`.
* `BordismPresentation.Signature.IsGoodData.isGoodZero_bubbleTail`.
* `BordismPresentation.Signature.hasZeroSignature_comp_of_hasContractibleParts`.
* `BordismPresentation.Signature.IsGoodData.hasZeroSignature_muDagger_comp_mu`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

/-- The part of a bubble after `ε†`: the cells `x` and `y` on the two legs, then `ε`. -/
abbrev bubbleTail {M : SymMonBicat} (D : ModularObjectData M) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.comul ≫ D.mul ⟶ 𝟙 D.obj :=
  D.comul ◁ ((λ_ D.mul).inv ≫
      ((M.monoidal.tensorIdIso D.obj D.obj).inv ≫ tensorMap₂ M.monoidal.tensor x y ≫
        (M.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom) ≫ D.epsilon

/-- A bubble is `ε†` followed by the rest. -/
theorem bubble_eq_comp {M : SymMonBicat} (D : ModularObjectData M) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.bubble x y = D.epsilonDagger ≫ bubbleTail D x y := by
  unfold ModularObjectData.bubble bubbleTail
  bicategory

open AlgebraicTopology
open scoped Manifold ContDiff

/-- Weights add along a middle bounding 3-manifold without classes of degree one. -/
theorem isSignature_add_of_subsingleton_target {A C : Obj} {f g h : CSig.Hom A C} {x : TwoHom f g}
    {y : TwoHom g h} {z : TwoHom f h} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hH : Subsingleton (singularCohomologyB ℝ g.bounding.carrier ℝ 1))
    (hg : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂)
    (V : TopologicalSpace.Opens z.bounding.carrier) (hV : IsClosed (V : Set z.bounding.carrier))
    {s t : ℤ}
    (hs : Manifold.IsSignature 1
      (x.bounding.orientation.restrictOpens ⟨i₁ ⁻¹' V, V.2.preimage hg.1.1⟩) s)
    (ht : Manifold.IsSignature 1
      (y.bounding.orientation.restrictOpens ⟨i₂ ⁻¹' V, V.2.preimage hg.1.2⟩) t) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (s + t) := by
  refine IsPieceGluing.isSignature_add_of_range_le (F := g.bounding.carrier) (e := x.inclTarget)
    (e' := y.inclSource) finrank_closedModel hg x.isRetractiblePiece_inclTarget
    y.isRetractiblePiece_inclSource
    (x.isRetractiblePiece_inclTarget.mapsTo_closure_compl x.bounding) ?_ V hV hs ht
  rintro _ ⟨c, rfl⟩
  rw [@Subsingleton.elim _ hH c 0, map_zero]
  exact Submodule.zero_mem _

variable {B : ComponentwiseSignatureBordismBicategory}

/-- A vertical composite of cells of weight zero through a 1-cell whose bounding 3-manifold has
contractible parts has weight zero. -/
theorem hasZeroSignature_comp_of_hasContractibleParts {a b : B.toSymMonBicat.carrier}
    {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hg : HasContractibleParts (B.hom g).bounding.carrier)
    (hη : (B.hom₂ η).HasZeroSignature) (hθ : (B.hom₂ θ).HasZeroSignature) :
    (B.hom₂ (η ≫ θ)).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hgl, -⟩ :=
    B.bicategoryCells.isVComp η θ
  refine ⟨z, hz, fun U hU => ?_⟩
  simpa using isSignature_add_of_subsingleton_target
    (hg.subsingleton_singularCohomologyB one_ne_zero) hgl U hU
    ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη) _ (hU.preimage hgl.1.1))
    ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ) _ (hU.preimage hgl.1.2))

/-- A composite of 1-cells through the unit object is bounded by those of the two. -/
theorem hasContractibleParts_comp_unit {a c : B.toSymMonBicat.carrier}
    (f : a ⟶ B.toSymMonBicat.monoidal.tensorUnit.unit)
    (g : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ c)
    (hf : HasContractibleParts (B.hom f).bounding.carrier)
    (hg : HasContractibleParts (B.hom g).bounding.carrier) :
    HasContractibleParts (B.hom (f ≫ g)).bounding.carrier := by
  obtain ⟨-, hl, -⟩ := B.bicategoryCells.isGluing f g
  obtain ⟨⟨c₁, c₂⟩, ⟨h₁, h₂⟩, ⟨hcov, heq⟩, -⟩ := hl
  refine hf.of_disjointUnion hg (c₁.isClosedEmbedding h₁) (c₂.isClosedEmbedding h₂)
    ⟨Set.disjoint_iff_inter_eq_empty.2 (Set.eq_empty_of_forall_notMem ?_),
      codisjoint_iff.2 hcov⟩
  rintro _ ⟨⟨p, rfl⟩, q, hq⟩
  obtain ⟨y, -⟩ := (heq p q).1 hq.symm
  obtain ⟨m, -⟩ := (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).componentwise.1 y
  exact isEmptyElim (cast (congrArg (fun N : ClosedOrientedManifold 1 => N.carrier)
    B.cells.obj_monoidal.2) m : (ClosedOrientedManifold.empty 1).carrier)

/-- A 1-cell bounded by a ball is bounded by contractible parts. -/
theorem hasContractibleParts_of_isBallBounded {A C : Obj} {f : CSig.Hom A C}
    (h : IsBallBounded f) : HasContractibleParts f.bounding.carrier := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact HasContractibleParts.of_contractibleSpace.of_homeomorph e

variable {D : ModularObjectData B.toSymMonBicat}

/-- The part of a bubble after `ε†` is good at its target and of weight zero. -/
theorem IsGoodData.isGoodZero_bubbleTail (hD : IsGoodData D)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) {x y : 𝟙 D.obj ⟶ 𝟙 D.obj} (hx : IsGoodZero (B := B) x)
    (hy : IsGoodZero (B := B) y) : IsGoodZero (B := B) (bubbleTail D x y) := by
  have h := isCellClosed_isGoodZero hdet hgood
  have hA := HasContractibleParts.of_isDiscBounded hD.disc
  have hAA := h.small_tensor hA hA
  exact h.comp (h.whiskerLeft _ hAA (h.comp (h.leftUnitor _).2 (h.comp
    (h.whiskerRight _ hAA (h.comp (h.tensorId _ _).2 (h.comp (h.tensor hx hy) (h.tensorId _ _).1)))
    (h.leftUnitor _).1))) hD.epsilon

/-- **The dagger of the counit of the disc followed by the counit has weight zero.** -/
theorem IsGoodData.hasZeroSignature_muDagger_comp_mu (hD : IsGoodData D) :
    (B.hom₂ (D.muDagger ≫ D.mu)).HasZeroSignature :=
  hasZeroSignature_comp_of_hasContractibleParts (hasContractibleParts_comp_unit D.counit D.unit
    (hasContractibleParts_of_isBallBounded hD.counit)
    (hasContractibleParts_of_isBallBounded hD.unit)) hD.muDagger.1 hD.mu.1

end BordismPresentation.Signature
