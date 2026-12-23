/-
The interchange of closed manifolds in the oriented bordism bicategory is their twist.
-/
import Canon.Bordism.CornerTQFT
import Canon.Lemmas.Bicategory.Companions.Composites
import Canon.Lemmas.Bordism.Oriented.BordismData
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap

/-!
# The interchange of closed manifolds

A closed manifold is a 1-morphism from the empty manifold to itself in the bordism bicategory.  Two
endomorphisms of the unit of a monoidal bicategory are interchanged through their tensor product.
Here this is the disjoint union `f ⊔ g`, which is read as `f ≫ g` and as `g ≫ f` by the inclusions
of the two pieces, so the interchange is the mapping cylinder of the diffeomorphism `f ≫ g ≅ g ≫ f`
which fixes the pieces.

## Main results

* `Oriented.CobBicat.IsTwist.eq_endSwap`: a twist of two closed manifolds is their interchange.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism HigherFusion.UnitBraiding

variable {m : ℕ}

/-- The left and the right unitor of the empty manifold are cylinders of the same map. -/
theorem emptySum_emptyObj (m : ℕ) : Tight.emptySum (emptyObj m) = Tight.sumEmpty (emptyObj m) :=
  ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with x | x <;> exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x

/-- The comparison of the two unitors of the empty manifold. -/
def emptyComparison (m : ℕ) : (tensorUnit m).lApp (tensorUnit m).unit ≅
    (tensorUnit m).rApp (tensorUnit m).unit :=
  eqToIso (congrArg companion (emptySum_emptyObj m))

/-- The unitor of the empty manifold is marked by its map. -/
instance markedSumEmpty (m : ℕ) :
    (companions m).Marked (companion (Tight.sumEmpty (emptyObj m))) :=
  (companions m).markedCompanion (Tight.sumEmpty (emptyObj m))

variable (f g : emptyObj m ⟶ emptyObj m)

/-- The right unitor at a closed manifold is a square. -/
theorem isSquare_rightSquare :
    (companions m).IsSquare (mx := markedSumEmpty m) (mx' := markedSumEmpty m)
      (rightSquare (tensorUnit m) f) (homSumEmpty f : _ → _) :=
  (companions m).isSquare_cell (isCellMap_of_isOver (isOver_homSumEmpty f))

/-- The left unitor at a closed manifold, read on the right one, is a square. -/
theorem isSquare_leftSquare :
    (companions m).IsSquare (mx := markedSumEmpty m) (mx' := markedSumEmpty m)
      (leftSquare (tensorUnit m) (emptyComparison m) g) (emptyHomSum g : _ → _) := by
  have h := (companions m).isSquare_cell (isCellMap_of_isOver (isOver_emptyHomSum g))
  have hθ : (companions m).IsCanonical
      (mf := (companions m).markedCompanion (Tight.emptySum (emptyObj m)))
      (mg := markedSumEmpty m) (emptyComparison m).hom :=
    (companions m).isCanonical_eqToHom (emptySum_emptyObj m)
  refine Companions.IsSquare.transport h (emptyComparison m) (emptyComparison m)
    (mx := (companions m).markedCompanion (Tight.emptySum (emptyObj m)))
    (mx' := (companions m).markedCompanion (Tight.emptySum (emptyObj m)))
    (my := markedSumEmpty m) (my' := markedSumEmpty m) (hμ := hθ) (hμ' := hθ) ?_
  exact (whiskerLeftIso _ (emptyComparison m)).hom_inv_id_assoc _

/-- A closed manifold composed with the empty cylinder is the manifold. -/
theorem rightUnitDiffeo_glueL_empty (p : BordismB.carrier f) :
    rightUnitDiffeo (M := (emptyObj m).as) (N := (emptyObj m).as) f 1 one_pos
      (glueL f (BordismB.cylinder (emptyObj m).as) p) = p := by
  obtain ⟨σ, β, -, -, h⟩ :=
    exists_rightUnitDiffeo_form (M := (emptyObj m).as) (N := (emptyObj m).as) f one_pos
  exact h p fun ⟨q, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) q.2

/-- The empty cylinder composed with a closed manifold is the manifold. -/
theorem leftUnitDiffeo_glueR_empty (p : BordismB.carrier f) :
    leftUnitDiffeo (M := (emptyObj m).as) (N := (emptyObj m).as) f 1 one_pos
      (glueR (BordismB.cylinder (emptyObj m).as) f p) = p := by
  obtain ⟨σ, β, -, -, h⟩ :=
    exists_leftUnitDiffeo_form (M := (emptyObj m).as) (N := (emptyObj m).as) f one_pos
  exact h p fun ⟨q, _⟩ => isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) q.2

/-- The disjoint union of a closed manifold and the empty cylinder. -/
abbrev sumCylinder : BordismB ((emptyObj m).sum (emptyObj m)) ((emptyObj m).sum (emptyObj m)) :=
  BordismB.sum f (BordismB.cylinder (emptyObj m))

/-- The disjoint union of the empty cylinder and a closed manifold. -/
abbrev cylinderSum : BordismB ((emptyObj m).sum (emptyObj m)) ((emptyObj m).sum (emptyObj m)) :=
  BordismB.sum (BordismB.cylinder (emptyObj m)) g

/-- The disjoint union of two closed manifolds, glued from them, the first one first. -/
def leftFirstDiffeo :
    CollarDiffeo (BordismB.sum f g) (BordismB.glue (sumCylinder f) (cylinderSum g)) :=
  ((rightUnitDiffeo f 1 one_pos).symm.sum (leftUnitDiffeo g 1 one_pos).symm).trans
    (sumGlueDiffeo f (BordismB.cylinder (emptyObj m)) (BordismB.cylinder (emptyObj m)) g).symm

/-- The disjoint union of two closed manifolds, glued from them, the second one first. -/
def rightFirstDiffeo :
    CollarDiffeo (BordismB.sum f g) (BordismB.glue (cylinderSum g) (sumCylinder f)) :=
  ((leftUnitDiffeo f 1 one_pos).symm.sum (rightUnitDiffeo g 1 one_pos).symm).trans
    (sumGlueDiffeo (BordismB.cylinder (emptyObj m)) g f (BordismB.cylinder (emptyObj m))).symm

theorem leftFirstDiffeo_inl (p : BordismB.carrier f) :
    leftFirstDiffeo f g (Sum.inl p) = glueL (sumCylinder f) (cylinderSum g) (Sum.inl p) := by
  have e : (leftFirstDiffeo f g).symm (glueL (sumCylinder f) (cylinderSum g) (Sum.inl p)) =
      Sum.inl p :=
    (congrArg (Sum.map (rightUnitDiffeo f 1 one_pos) (leftUnitDiffeo g 1 one_pos))
      (sumGlueDiffeo_glueL_inl f _ _ g p)).trans
        (congrArg Sum.inl (rightUnitDiffeo_glueL_empty f p))
  exact (congrArg (leftFirstDiffeo f g) e).symm.trans
    ((leftFirstDiffeo f g).toDiffeomorph.apply_symm_apply _)

theorem leftFirstDiffeo_inr (q : BordismB.carrier g) :
    leftFirstDiffeo f g (Sum.inr q) = glueR (sumCylinder f) (cylinderSum g) (Sum.inr q) := by
  have e : (leftFirstDiffeo f g).symm (glueR (sumCylinder f) (cylinderSum g) (Sum.inr q)) =
      Sum.inr q :=
    (congrArg (Sum.map (rightUnitDiffeo f 1 one_pos) (leftUnitDiffeo g 1 one_pos))
      (sumGlueDiffeo_glueR_inr f _ _ g q)).trans
        (congrArg Sum.inr (leftUnitDiffeo_glueR_empty g q))
  exact (congrArg (leftFirstDiffeo f g) e).symm.trans
    ((leftFirstDiffeo f g).toDiffeomorph.apply_symm_apply _)

theorem rightFirstDiffeo_inl (p : BordismB.carrier f) :
    rightFirstDiffeo f g (Sum.inl p) = glueR (cylinderSum g) (sumCylinder f) (Sum.inl p) := by
  have e : (rightFirstDiffeo f g).symm (glueR (cylinderSum g) (sumCylinder f) (Sum.inl p)) =
      Sum.inl p :=
    (congrArg (Sum.map (leftUnitDiffeo f 1 one_pos) (rightUnitDiffeo g 1 one_pos))
      (sumGlueDiffeo_glueR_inl _ g f _ p)).trans
        (congrArg Sum.inl (leftUnitDiffeo_glueR_empty f p))
  exact (congrArg (rightFirstDiffeo f g) e).symm.trans
    ((rightFirstDiffeo f g).toDiffeomorph.apply_symm_apply _)

theorem rightFirstDiffeo_inr (q : BordismB.carrier g) :
    rightFirstDiffeo f g (Sum.inr q) = glueL (cylinderSum g) (sumCylinder f) (Sum.inr q) := by
  have e : (rightFirstDiffeo f g).symm (glueL (cylinderSum g) (sumCylinder f) (Sum.inr q)) =
      Sum.inr q :=
    (congrArg (Sum.map (leftUnitDiffeo f 1 one_pos) (rightUnitDiffeo g 1 one_pos))
      (sumGlueDiffeo_glueL_inr _ g f _ q)).trans
        (congrArg Sum.inr (rightUnitDiffeo_glueL_empty g q))
  exact (congrArg (rightFirstDiffeo f g) e).symm.trans
    ((rightFirstDiffeo f g).toDiffeomorph.apply_symm_apply _)

/-- The first reading of the tensor product of two closed manifolds is the square on the
inclusions of `f` and `g` in `f ≫ g`. -/
theorem exists_isSquare_leftFirst :
    ∃ n : homSum f g ≫ companion (Tight.sumEmpty (emptyObj m)) ≅
        companion (Tight.sumEmpty (emptyObj m)) ≫ f ≫ g,
      n.hom = ((tensorUnit m).endTensorLeftFirst (emptyComparison m) f g).inv ∧
      (companions m).IsSquare n (Sum.elim (glueL f g) (glueR f g)) := by
  have h : (companions m).IsTwoCell
      ((CobBicat.tensor m).map₂Iso (Iso.prod (ρ_ f).symm (λ_ g).symm :
          (f ×ₘ g : (emptyObj m, emptyObj m) ⟶ (emptyObj m, emptyObj m)) ≅
            ((f ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ g))) ≪≫
        (CobBicat.tensor m).mapComp (f ×ₘ 𝟙 (emptyObj m)) (𝟙 (emptyObj m) ×ₘ g))
      (leftFirstDiffeo f g : _ → _) :=
    isTwoCell_of_hom (leftFirstDiffeo f g)
      (sum_comp_ofDiffeo (rightUnitDiffeo f 1 one_pos).symm (leftUnitDiffeo g 1 one_pos).symm rfl
        rfl _)
  refine ⟨_, (endTensorLeftFirst_inv_eq (tensorUnit m) (emptyComparison m) f g).symm,
    (h.comp_isSquare ((isSquare_rightSquare f).glue (isSquare_leftSquare g))).congr
      (funext fun x => ?_)⟩
  obtain ⟨hf, -⟩ := isSquare_rightSquare f
  obtain ⟨hg, -⟩ := isSquare_leftSquare g
  rcases x with p | q
  · exact (congrArg (mapGlue (homSumEmpty f) (emptyHomSum g)) (leftFirstDiffeo_inl f g p)).trans
      (mapGlue_glueL hf hg (Sum.inl p))
  · exact (congrArg (mapGlue (homSumEmpty f) (emptyHomSum g)) (leftFirstDiffeo_inr f g q)).trans
      (mapGlue_glueR hf hg (Sum.inr q))

/-- The second reading of the tensor product of two closed manifolds is the square on the
inclusions of `f` and `g` in `g ≫ f`. -/
theorem exists_isSquare_rightFirst :
    ∃ n : homSum f g ≫ companion (Tight.sumEmpty (emptyObj m)) ≅
        companion (Tight.sumEmpty (emptyObj m)) ≫ g ≫ f,
      n.hom = ((tensorUnit m).endTensorRightFirst (emptyComparison m) f g).inv ∧
      (companions m).IsSquare n (Sum.elim (glueR g f) (glueL g f)) := by
  have h : (companions m).IsTwoCell
      ((CobBicat.tensor m).map₂Iso (Iso.prod (λ_ f).symm (ρ_ g).symm :
          (f ×ₘ g : (emptyObj m, emptyObj m) ⟶ (emptyObj m, emptyObj m)) ≅
            ((𝟙 _ ≫ f) ×ₘ (g ≫ 𝟙 _))) ≪≫
        (CobBicat.tensor m).mapComp (𝟙 (emptyObj m) ×ₘ g) (f ×ₘ 𝟙 (emptyObj m)))
      (rightFirstDiffeo f g : _ → _) :=
    isTwoCell_of_hom (rightFirstDiffeo f g)
      (sum_comp_ofDiffeo (leftUnitDiffeo f 1 one_pos).symm (rightUnitDiffeo g 1 one_pos).symm rfl
        rfl _)
  refine ⟨_, (endTensorRightFirst_inv_eq (tensorUnit m) (emptyComparison m) f g).symm,
    (h.comp_isSquare ((isSquare_leftSquare g).glue (isSquare_rightSquare f))).congr
      (funext fun x => ?_)⟩
  obtain ⟨hf, -⟩ := isSquare_rightSquare f
  obtain ⟨hg, -⟩ := isSquare_leftSquare g
  rcases x with p | q
  · exact (congrArg (mapGlue (emptyHomSum g) (homSumEmpty f)) (rightFirstDiffeo_inl f g p)).trans
      (mapGlue_glueR hg hf (Sum.inl p))
  · exact (congrArg (mapGlue (emptyHomSum g) (homSumEmpty f)) (rightFirstDiffeo_inr f g q)).trans
      (mapGlue_glueL hg hf (Sum.inr q))

variable {f g}

/-- **The interchange of two closed manifolds is their twist**, for any identification `θ` of the
unitors. -/
theorem IsTwist.eq_endSwap {η : f ≫ g ⟶ g ≫ f} (h : IsTwist η)
    (θ : (tensorUnit m).lApp (tensorUnit m).unit ≅ (tensorUnit m).rApp (tensorUnit m).unit) :
    η = ((tensorUnit m).endSwap θ f g).hom := by
  rw [endSwap_eq_endSwap (tensorUnit m) (emptyComparison m) θ]
  obtain ⟨Θ, ⟨Ψ, hΨ, hin, hout, hΘ, rfl⟩, hl, hr⟩ := h
  obtain ⟨n, hn, sn⟩ := exists_isSquare_leftFirst f g
  obtain ⟨n', hn', sn'⟩ := exists_isSquare_rightFirst f g
  let p : CollarDiffeo (glue f g) (glue g f) := ⟨Ψ, hΨ, hin, hout⟩
  have key : n ≪≫ whiskerLeftIso _ (mapCyl p) = n' :=
    ((sn.comp_isTwoCell (isTwoCell_of_hom p rfl)).congr (funext fun x => by
      rcases x with x | x
      · exact (hΘ _).trans (hl x)
      · exact (hΘ _).trans (hr x))).eq sn'
  have h₁ : ((tensorUnit m).endTensorLeftFirst (emptyComparison m) f g).inv ≫
      (tensorUnit m).rApp (tensorUnit m).unit ◁ (mapCyl p).hom =
      ((tensorUnit m).endTensorLeftFirst (emptyComparison m) f g).inv ≫
        (tensorUnit m).rApp (tensorUnit m).unit ◁
          ((tensorUnit m).endSwap (emptyComparison m) f g).hom :=
    (congrArg (· ≫ _) hn.symm).trans ((congrArg Iso.hom key).trans (hn'.trans
      (endTensorLeftFirst_inv_endSwap (tensorUnit m) (emptyComparison m) f g).symm))
  exact (precompEquivalenceOfIso ((tensorUnit m).rUnitIso (tensorUnit m).unit).symm
    ((tensorUnit m).rCounitIso (tensorUnit m).unit) (tensorUnit m).unit).functor.map_injective
      ((Iso.cancel_iso_inv_left _ _ _).1 h₁)

end Oriented.CobBicat
