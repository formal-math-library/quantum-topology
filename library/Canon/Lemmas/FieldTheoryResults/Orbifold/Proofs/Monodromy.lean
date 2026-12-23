/-
Monodromy and kinks of `C_A` as diagrams in `C`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Twist

/-!
# Monodromy and kinks of `C_A` in `C`

The entries of the S-matrix of `C_A` and the trace of the inverse twist are read from bubble
diagrams in `C`: the monodromy is two bubbles one after the other, weighted by `ω²` of the pair,
and the inverse twist closes up to a single bubble between an object and its dual.

## Main results

* `FieldTheoryResults.Orbifold.pairProj_weightSq`: the weight of a product on a pair.
* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_pair`: the trace formula on a product.
* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_sPairing`: the S-matrix of `C_A`.
* `FieldTheoryResults.Orbifold.ribbonTrace_inv_orbifoldTwist_fst`: the trace of the inverse twist.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- The weight of the regions beside a pair: on the left of the first and on the right of the
second object. -/
def pairWeightSq : X.X ⊗ Y.X ⟶ X.X ⊗ Y.X :=
  actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ Y.X ≫
    X.X ◁ actRightBy Y.bimodule.actRight (D.psi.hom ≫ D.psi.hom)

/-- The weight of a product on a pair. -/
@[reassoc]
theorem pairProj_weightSq :
    pairProj X Y ≫ (pairObject X Y).weightSq = pairWeightSq X Y ≫ pairProj X Y := by
  unfold weightSq pairWeightSq
  have h1 := actLeftBy_naturality (pairProj_left X Y) (D.psi.hom ≫ D.psi.hom)
  have h2 := actRightBy_naturality (pairProj_right X Y) (D.psi.hom ≫ D.psi.hom)
  rw [actLeftBy_actFirstLeft] at h1
  rw [actRightBy_actSecondRight] at h2
  rw [← reassoc_of% h1, Category.assoc, ← h2]

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- The trace formula on a product: an endomorphism that comes from the map `g` of the pair has
as trace the weighted trace of `g` after the contraction. -/
theorem smul_ribbonTrace_psi_pair (hD : D.IsSimple) {f : X ⊗ Y ⟶ X ⊗ Y}
    {g : X.X ⊗ Y.X ⟶ X.X ⊗ Y.X} (hg : pairProj X Y ≫ f.1 = g ≫ pairProj X Y) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D) f) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ
        (contraction X.bimodule.actRight Y.bimodule.actLeft ≫ g ≫ pairWeightSq X Y) := by
  rw [smul_ribbonTrace_psi_eq hD]
  have h : f.1 ≫ (pairObject X Y).weightSq =
      pairIncl X Y ≫ g ≫ pairWeightSq X Y ≫ pairProj X Y := by
    rw [← pairProj_weightSq, ← reassoc_of% hg]
    exact (pairIncl_proj_assoc X Y _).symm
  refine (congrArg (TensorCat.ribbonTrace θ) h).trans ?_
  rw [TensorCat.ribbonTrace_comm, Category.assoc, Category.assoc, pairProj_incl,
    ← Category.assoc g, TensorCat.ribbonTrace_comm]

/-- The entry of the S-matrix of `C_A` is the weighted trace in `C` of two bubbles. -/
theorem smul_ribbonTrace_psi_sPairing (hD : D.IsSimple) :
    TensorCat.endScalar k (TensorCat.sPairing (orbifoldTwist D) X Y) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (bubbleBraiding X Y ≫ bubbleBraiding Y X ≫ pairWeightSq X Y) := by
  refine (smul_ribbonTrace_psi_pair X Y hD (g := bubbleBraiding X Y ≫ bubbleBraiding Y X) ?_).trans ?_
  · refine ((congrArg (pairProj X Y ≫ ·) (comp_fst _ _)).trans ?_)
    erw [pairProj_pairBraiding_assoc, pairProj_pairBraiding]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, reassoc_of% contraction_bubbleBraiding X Y]

/-- The trace of the inverse twist is the bubble between an object and its dual, closed up. -/
theorem ribbonTrace_inv_orbifoldTwist_fst :
    Subtype.val (TensorCat.ribbonTrace (orbifoldTwist D) ((orbifoldTwist D).inv.app X)) =
      X.cupLeft ≫ bubbleBraiding X X.dualObject ≫ X.capLeft := by
  have h : TensorCat.ribbonTrace (orbifoldTwist D) ((orbifoldTwist D).inv.app X) =
      η_ X (Xᘁ : D.CrossingObject) ≫ (β_ X (Xᘁ : D.CrossingObject)).hom ≫
        ε_ X (Xᘁ : D.CrossingObject) := by
    rw [TensorCat.ribbonTrace]
    erw [Iso.inv_hom_id_app_assoc]
    rw [quantumTraceB]
    erw [TensorCat.drinfeldMorphism_whiskerRight_comp_evaluation]
    rfl
  refine (congrArg Subtype.val h).trans ?_
  change (X.cupLeft ≫ pairProj X X.dualObject) ≫ _ = _
  refine (Category.assoc _ _ _).trans (congrArg (X.cupLeft ≫ ·) ?_)
  rw [comp_fst]
  erw [pairProj_pairBraiding_assoc, map_evaluation X]
  rfl

end FieldTheoryResults.Orbifold

end
