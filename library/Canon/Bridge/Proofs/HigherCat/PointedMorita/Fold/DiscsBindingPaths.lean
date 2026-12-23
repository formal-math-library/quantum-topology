import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsData

/-!
# Paths from the binding edges of an object to its caps and cups

For disc data of a point over the one-point shape, each of the two binding edges is joined to a
cap of the point, and each of the two reversed edges to a cup. Over the vertex of the corner the
path is the fold of a path at `⟨2⟩` from the two signs to the two sides.

## Main results

* `Canon.FoldGrid.DiscData.exists_path_edgeFst`, `Canon.FoldGrid.DiscData.exists_path_edgeSnd`
* `Canon.FoldGrid.DiscData.exists_path_edgeFstRev`,
  `Canon.FoldGrid.DiscData.exists_path_edgeSndRev`
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

set_option maxHeartbeats 1600000

namespace Canon.FoldGrid

open MultiSimplex Planar

theorem bindingShape_len_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (i : Fin 2) :
    (bindingShape a b i.castSucc).len ≤ 1 :=
  bindingPair_len_le_one ha hb i

/-- The vertices of the pair of points all lie in the corner set. -/
theorem mem_upTo_zero_zero (x : ∀ i, Fin ((bindingPair 0 0 i).len + 1)) :
    x ∈ upTo (bindingPair 0 0) 0 := by
  rw [upTo_eq_top (by decide)]
  trivial

/-- The vertices of the reversed pair of points all lie in the corner set. -/
theorem mem_upTo_zero_zero_rev (x : ∀ i, Fin ((bindingPairRev 0 0 i).len + 1)) :
    x ∈ upTo (bindingPairRev 0 0) 0 := by
  rw [upTo_eq_top (by decide)]
  trivial

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  {x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌} (c : DiscData x)

/-- The map from the one-point shape to an edge in the first index. -/
abbrev fstVertex (i : Fin 2) : bindingShape 0 0 ⟶ bindingShape 1 0 :=
  bindingMap (SimplexCategory.δ i) (𝟙 ⦋0⦌)

/-- The map from the one-point shape to an edge in the second index. -/
abbrev sndVertex (i : Fin 2) : bindingShape 0 0 ⟶ bindingShape 0 1 :=
  bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ i)

/-- The collapse of an edge in the first index. -/
abbrev fstCollapse : bindingShape 1 0 ⟶ bindingShape 0 0 :=
  bindingMap (SimplexCategory.σ 0) (𝟙 ⦋0⦌)

/-- The collapse of an edge in the second index. -/
abbrev sndCollapse : bindingShape 0 1 ⟶ bindingShape 0 0 :=
  bindingMap (𝟙 ⦋0⦌) (SimplexCategory.σ 0)

/-- **The edge in the first index is joined to a cap.** -/
theorem DiscData.exists_path_edgeFst :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))).δ 1 γ =
        edgeFst hgood c.straight c.straight_inert ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))).δ 0 γ =
        curveVertex (Curve.cap (𝟙 (SegalGamma.mk 1))) (Curve.isValid_cap _) fstCollapse 0 (𝟙 ⦋1⦌)
          hgood (bindingShape_len_le_one le_rfl zero_le_one) x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 1 ζ =
        pairPoint hgood c.straight c.straight_inert (bindingShape 0 0)
          (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 0 ζ =
        curveVertex sideCurve (Curve.isValid_pair true _ _) (fstVertex 1 ≫ fstCollapse) 0 (𝟙 ⦋0⦌)
          hgood (bindingShape_len_le_one zero_le_one zero_le_one) x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op (bindingShape 0 0))))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) (fstVertex 1).op)).app _ γ := by
  obtain ⟨γ, ζ, h₁, h₂, h₃, h₄, h₅⟩ := c.disc.exists_edgePaths hgood c.lift c.lift_base c.straight
    c.straight_app c.straight_inert c.restrictsTo (v := bindingShape 1 0) (v' := bindingShape 0 0)
    (bindingShape_len_le_one le_rfl zero_le_one) (bindingShape_len_le_one zero_le_one zero_le_one)
    fstCollapse 0 (𝟙 ⦋1⦌) (fstVertex 1) (𝟙 ⦋0⦌) ((Category.id_comp _).trans ((SimplexCategory.δ_one_eq_const).symm.trans (Category.comp_id _).symm))
    (upTo _ 0) ((congrArg (pullLower · _) edgeSet_eq_upTo_fst).trans
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)))
    mem_upTo_zero_zero x (atVertex_app_eq_pointAlgebra x)
  refine ⟨γ, ζ, h₁.trans ?_, h₂, h₃, h₄, h₅⟩
  simp only [edgeFst, shortPoint, edgeSet_eq_upTo_fst]

/-- **The edge in the second index is joined to a cap.** -/
theorem DiscData.exists_path_edgeSnd :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))).δ 1 γ =
        edgeSnd hgood c.straight c.straight_inert ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))).δ 0 γ =
        curveVertex (Curve.cap (𝟙 (SegalGamma.mk 1))) (Curve.isValid_cap _) sndCollapse 1 (𝟙 ⦋1⦌)
          hgood (bindingShape_len_le_one zero_le_one le_rfl) x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 1 ζ =
        pairPoint hgood c.straight c.straight_inert (bindingShape 0 0)
          (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 0 ζ =
        curveVertex sideCurve (Curve.isValid_pair true _ _) (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌)
          hgood (bindingShape_len_le_one zero_le_one zero_le_one) x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op (bindingShape 0 0))))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) (sndVertex 1).op)).app _ γ := by
  obtain ⟨γ, ζ, h₁, h₂, h₃, h₄, h₅⟩ := c.disc.exists_edgePaths hgood c.lift c.lift_base c.straight
    c.straight_app c.straight_inert c.restrictsTo (v := bindingShape 0 1) (v' := bindingShape 0 0)
    (bindingShape_len_le_one zero_le_one le_rfl) (bindingShape_len_le_one zero_le_one zero_le_one)
    sndCollapse 1 (𝟙 ⦋1⦌) (sndVertex 1) (𝟙 ⦋0⦌) ((Category.id_comp _).trans ((SimplexCategory.δ_one_eq_const).symm.trans (Category.comp_id _).symm))
    (upTo _ 0) ((congrArg (pullLower · _) edgeSet_eq_upTo_snd).trans
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)))
    mem_upTo_zero_zero x (atVertex_app_eq_pointAlgebra x)
  refine ⟨γ, ζ, h₁.trans ?_, h₂, h₃, h₄, h₅⟩
  simp only [edgeSnd, shortPoint, edgeSet_eq_upTo_snd]

/-- **The reversed edge in the first index is joined to a cup.** -/
theorem DiscData.exists_path_edgeFstRev :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))).δ 1 γ =
        edgeFstRev hgood c.negated c.negated_inert ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 1 0))).δ 0 γ =
        curveVertex cupCurve (Curve.isValid_cup _) fstCollapse 0 (𝟙 ⦋1⦌)
          hgood (bindingShape_len_le_one le_rfl zero_le_one) x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 1 ζ =
        reversedPairPoint hgood c.negated c.negated_inert (bindingShape 0 0)
          (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero_rev ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 0 ζ =
        curveVertex cupSideCurve (Curve.isValid_pair false _ _) (fstVertex 0 ≫ fstCollapse) 0
          (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op (bindingShape 0 0))))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) (fstVertex 0).op)).app _ γ := by
  obtain ⟨γ, ζ, h₁, h₂, h₃, h₄, h₅⟩ := c.disc.exists_cupPaths hgood c.lift c.lift_base c.negated
    c.negated_app c.negated_inert c.restrictsTo (v := bindingShape 1 0) (v' := bindingShape 0 0)
    (bindingShape_len_le_one le_rfl zero_le_one) (bindingShape_len_le_one zero_le_one zero_le_one)
    fstCollapse 0 (𝟙 ⦋1⦌) (fstVertex 0) (𝟙 ⦋0⦌) ((Category.id_comp _).trans ((SimplexCategory.δ_zero_eq_const).symm.trans (Category.comp_id _).symm))
    (upTo _ 0) ((congrArg (pullLower · _) edgeSet_eq_upTo_fstRev).trans
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)))
    mem_upTo_zero_zero_rev x (atVertex_app_eq_pointAlgebra x)
  refine ⟨γ, ζ, h₁.trans ?_, h₂, h₃, h₄, h₅⟩
  simp only [edgeFstRev, shortPointRev, edgeSet_eq_upTo_fstRev]

/-- **The reversed edge in the second index is joined to a cup.** -/
theorem DiscData.exists_path_edgeSndRev :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))).δ 1 γ =
        edgeSndRev hgood c.negated c.negated_inert ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 1))).δ 0 γ =
        curveVertex cupCurve (Curve.isValid_cup _) sndCollapse 1 (𝟙 ⦋1⦌)
          hgood (bindingShape_len_le_one zero_le_one le_rfl) x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 1 ζ =
        reversedPairPoint hgood c.negated c.negated_inert (bindingShape 0 0)
          (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero_rev ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op (bindingShape 0 0))).δ 0 ζ =
        curveVertex cupSideCurve (Curve.isValid_pair false _ _) (sndVertex 0 ≫ sndCollapse) 1
          (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op (bindingShape 0 0))))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) (sndVertex 0).op)).app _ γ := by
  obtain ⟨γ, ζ, h₁, h₂, h₃, h₄, h₅⟩ := c.disc.exists_cupPaths hgood c.lift c.lift_base c.negated
    c.negated_app c.negated_inert c.restrictsTo (v := bindingShape 0 1) (v' := bindingShape 0 0)
    (bindingShape_len_le_one zero_le_one le_rfl) (bindingShape_len_le_one zero_le_one zero_le_one)
    sndCollapse 1 (𝟙 ⦋1⦌) (sndVertex 0) (𝟙 ⦋0⦌) ((Category.id_comp _).trans ((SimplexCategory.δ_zero_eq_const).symm.trans (Category.comp_id _).symm))
    (upTo _ 0) ((congrArg (pullLower · _) edgeSet_eq_upTo_sndRev).trans
      (pullLower_upTo_of_interval _ ![0, 0]
        (fun i ↦ match i with | 0 => by decide | 1 => by decide) (by decide)))
    mem_upTo_zero_zero_rev x (atVertex_app_eq_pointAlgebra x)
  refine ⟨γ, ζ, h₁.trans ?_, h₂, h₃, h₄, h₅⟩
  simp only [edgeSndRev, shortPointRev, edgeSet_eq_upTo_sndRev]

end Canon.FoldGrid
