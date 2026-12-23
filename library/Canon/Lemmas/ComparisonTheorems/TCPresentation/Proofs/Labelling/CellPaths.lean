/-
Paths of 2-morphisms from diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomPaths
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.UnitCells

/-!
# Paths of 2-morphisms from diagrams

Two 2-morphisms of a space of algebras are homotopic if a diagram over a cylinder joins their
diagrams that is constant along the cylinder at the ends, at the source and at the target.

## Main results

* `ComparisonTheorems.TCPresentation.isUnitCell_of_comap_ι_eq`: the 1-cells along the cylinder are
  equivalences over identities.
* `ComparisonTheorems.TCPresentation.π₀_mk_eq_of_homDiagram`: the result.
-/

universe w u v

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open Canon.MultiSimplicialSpace InfinityCat HigherCat HigherCat.Bridge
open Published2.DuskinNerve
open SSet (ι₀ ι₁)

namespace ComparisonTheorems.TCPresentation

section Units

variable {k : Type w} [Field k] {l : SimplexCategory}

/-- The identities are equivalences over identities. -/
theorem isUnitCell_id (x : Chains (RexOp.{w} k) l) : IsUnitCell (𝟙 x) :=
  isUnitCell_const (f := 𝟙 x.as) rfl (inferInstanceAs (𝟭 _).IsEquivalence) fun _ => rfl

/-- A 1-cell equal to an identity is an equivalence over an identity. -/
theorem isUnitCell_of_heq {x y z : Chains (RexOp.{w} k) l} (hx : z = x) (hy : z = y) {f : x ⟶ y}
    (h : 𝟙 z ≍ f) : IsUnitCell f := by
  subst hx hy h
  exact isUnitCell_id _

/-- The 1-cells of a diagram over a cylinder along the cylinder are equivalences over identities
where it is constant along the cylinder. -/
theorem isUnitCell_of_comap_eq {K A : SSet.{w + 2}}
    {Z : Diagram (MonoidalCategoryStruct.tensorObj K Δ[1]) (Chains (RexOp.{w} k) l)} {g : A ⟶ K}
    {W : Diagram A (Chains (RexOp.{w} k) l)} (h : Z.comap (g ▷ Δ[1]) = W.comap (fst _ _))
    (a : A _⦋0⦌) : IsUnitCell (Z.map (prodEdge (.id (g.app _ a)) edge₁)) := by
  have h' (t : (Δ[1] : SSet.{w + 2}) _⦋0⦌) : W.obj a = Z.obj (g.app _ a, t) :=
    congrArg (fun D : Diagram (MonoidalCategoryStruct.tensorObj A Δ[1]) (Chains (RexOp.{w} k) l) =>
      D.obj (a, t)) h.symm
  refine isUnitCell_of_heq (h' _) (h' _) ?_
  exact (heq_of_eq (W.map_id a).symm).trans ((congr_arg_heq (fun D : Diagram
    (MonoidalCategoryStruct.tensorObj A Δ[1]) (Chains (RexOp.{w} k) l) =>
      D.map (prodEdge (.id a) edge₁)) h.symm).trans
        (Z.map_heq (Prod.ext (SSet.σ_naturality_apply g 0 a) rfl)))

/-- The 1-cells of a diagram over a cylinder of a cylinder that is constant at the ends of the
cylinder are equivalences over identities. -/
theorem isUnitCell_of_comap_ι_eq {K : SSet.{w + 2}} {Z : Diagram (MonoidalCategoryStruct.tensorObj
      (MonoidalCategoryStruct.tensorObj K Δ[1]) Δ[1]) (Chains (RexOp.{w} k) l)}
    {W W' : Diagram K (Chains (RexOp.{w} k) l)} (h : Z.comap (ι₀ ▷ Δ[1]) = W.comap (fst _ _))
    (h' : Z.comap (ι₁ ▷ Δ[1]) = W'.comap (fst _ _)) (x) :
    IsUnitCell (Z.map (prodEdge (.id x) edge₁)) := by
  obtain ⟨a, t⟩ := x
  obtain ⟨t, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  revert t
  exact Fin.forall_fin_two.2 ⟨isUnitCell_of_comap_eq h a, isUnitCell_of_comap_eq h' a⟩

end Units

section Sides

variable {B : Type v} [Bicategory.{w, u} B] {K : SSet.{v}} {Z : Diagram
  (MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj K Δ[1]) Δ[1]) B}

/-- A diagram over a cylinder that is constant over an end of a cylinder. -/
theorem comap_whiskerRight_fst_comp {W : Diagram K B}
    {f : K ⟶ MonoidalCategoryStruct.tensorObj K Δ[1]} (h : Z.comap (f ▷ Δ[1]) = W.comap (fst _ _))
    (L : SSet.{v}) :
    Z.comap ((fst K L ≫ f) ▷ Δ[1]) = (W.comap (fst K L)).comap (fst _ _) := by
  rw [MonoidalCategory.comp_whiskerRight]
  refine (congrArg (Diagram.comap (fst K L ▷ Δ[1])) h).trans ?_
  exact congrArg (fun f => W.comap f) (CartesianMonoidalCategory.whiskerRight_fst _ _)

/-- A diagram over a cylinder of a cylinder that is constant at the ends of the cylinder. -/
theorem comap_whiskerLeft_δ_eq {W W' : Diagram K B} (h : Z.comap (ι₀ ▷ Δ[1]) = W.comap (fst _ _))
    (h' : Z.comap (ι₁ ▷ Δ[1]) = W'.comap (fst _ _)) (e : Fin 2) :
    Z.comap ((K ◁ SSet.stdSimplex.{v}.δ (n := 0) e) ▷ Δ[1]) =
      ((![W', W] e).comap (fst _ _)).comap (fst _ _) := by
  revert e
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [(whiskerLeft_δ_eq K).2]
    exact comap_whiskerRight_fst_comp h' _
  · rw [(whiskerLeft_δ_eq K).1]
    exact comap_whiskerRight_fst_comp h _

end Sides

section Paths

variable {k : Type w} [Field k]
  {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  (hi : ∀ K, CobordismLow.DualLink.IsComponentInclusion ((i.app (1 : ℕ)).app K))
  {x y : ((toGammaSpace T).level 1).Object} {f g : (Hom x y).Object} {H H' : (Hom f g).Object}

include hι hi

/-- Two 2-morphisms are homotopic if a diagram over a cylinder joins their diagrams that is constant
along the cylinder at the ends, at the source and at the target. -/
theorem π₀_mk_eq_of_homDiagram
    {Z : Diagram (MonoidalCategoryStruct.tensorObj (MonoidalCategoryStruct.tensorObj
      (chainShape.{w + 2} 1) Δ[1]) Δ[1]) (Chains (RexOp.{w} k) ⦋0⦌)}
    (h₀ : Z.comap ι₀ = homDiagram ι i H) (h₁ : Z.comap ι₁ = homDiagram ι i H')
    {X X' : Diagram (chainShape.{w + 2} 1) (Chains (RexOp.{w} k) ⦋0⦌)}
    (h : Z.comap (ι₀ ▷ Δ[1]) = X.comap (fst _ _)) (h' : Z.comap (ι₁ ▷ Δ[1]) = X'.comap (fst _ _))
    {L : Fin 2 → Diagram (MonoidalCategoryStruct.tensorObj (chainShape.{w + 2} 0) Δ[1])
      (Chains (RexOp.{w} k) ⦋0⦌)}
    (hL : ∀ e, Z.comap (endMap e ▷ Δ[1] ▷ Δ[1]) = (L e).comap (fst _ _)) :
    SSet.π₀.mk H = SSet.π₀.mk H' := by
  let l := Canon.MultiSimplex.zero 1
  obtain ⟨e, he⟩ := exists_edge_of_diagram hι hi (K := cellIndex l) (y := H.1.1) (y' := H'.1.1)
    h₀ h₁ (isUnitCell_of_comap_ι_eq h h')
  have hT {K : Fin (1 + 1 + 1) → SimplexCategory} (u : K ⟶ cellIndex l) :=
    toGammaSpace_level_map (A := T) 1 u.op
  refine π₀_mk_hom_hom_eq e (fun j => ?_) fun j => ?_
  · have : IsIso (endIndexMap l j 2) := inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
    have hH (H : (Hom f g).Object) := (congrArg (fun φ => φ.app (op ⦋0⦌) H.1.1)
      (hT (endIndexMap l j))).symm.trans (map_hom_eq H.1 j)
    have h := he (endIndexMap l j) (L j) ((hH H).trans (hH H').symm) (by
      rw [cellShapeMap_endIndexMap]
      exact hL j)
    exact (congrArg (SSet.yonedaEquiv.symm e.edge ≫ ·) (hT (endIndexMap l j))).trans
      (h.trans (congrArg SSet.const (hH H)))
  · have : IsIso (sideIndexMap l j 2) := inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
    have hH (H : (Hom f g).Object) := (congrArg (fun φ => φ.app (op ⦋0⦌) H.1.1)
      (hT (sideIndexMap l j))).symm.trans (congrArg Subtype.val (map_hom_eq H j))
    have h := he (sideIndexMap l j) ((![X', X] j).comap (fst _ _)) ((hH H).trans (hH H').symm) (by
      rw [cellShapeMap_sideIndexMap]
      exact comap_whiskerLeft_δ_eq h h' j)
    exact (congrArg (SSet.yonedaEquiv.symm e.edge ≫ ·) (hT (sideIndexMap l j))).trans
      (h.trans (congrArg SSet.const (hH H)))

end Paths

end ComparisonTheorems.TCPresentation
