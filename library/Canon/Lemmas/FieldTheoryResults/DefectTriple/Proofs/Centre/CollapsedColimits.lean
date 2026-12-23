/-
Colimits on slices that are cofinal in a slice over a vertex of a target.
-/
import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.PushedColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Colimits on slices over the targets

Let the part on `P` of the slice over `h` be cofinal in the slice over `π h` of the target.  Then
maps through `π` are extended from `P` at `h`, and so are maps over such a map whose edges are
coCartesian: their cylinder is pushed to a constant one.

## Main results

* `FieldTheoryResults.DefectTriple.latest`, with `FieldTheoryResults.DefectTriple.collapse_collapse`
* `FieldTheoryResults.DefectTriple.isColimitCylinder_collapse`
* `FieldTheoryResults.DefectTriple.isExtendedAt_comp`
* `FieldTheoryResults.DefectTriple.isExtendedAt_of_coCartesian`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open InfinityCat.KanExtensions (IsExtendedAt sliceCylinder sliceProj)
open Canon.RelativeExtension (slice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {L O Y V S : SSet.{u}}

/-- The collapse starts at the identity. -/
theorem ι₀_collapse (y : O _⦋0⦌) : ι₀ ≫ overVertex.collapse y = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
  refine (congrArg (fun f => O.map (Quiver.Hom.op f) σ.1) ?_).trans (O.map_id_apply _ _)
  ext i : 3
  induction i using Fin.lastCases with
  | last => exact overVertex.collapseExtend_last _
  | cast i => exact (overVertex.collapseExtend_castSucc _ i).trans (if_pos rfl)

/-- The collapse ends at the degenerate edge. -/
theorem ι₁_collapse (y : O _⦋0⦌) :
    ι₁ ≫ overVertex.collapse y = SSet.const (overVertex.idVertex y) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    overVertex.collapse_app_one y σ _ fun _ => rfl

/-- The collapse forgets to the cone. -/
theorem collapse_forget (y : O _⦋0⦌) :
    overVertex.collapse y ≫ overVertex.forget y = (overVertex.toConst y).h := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
  change O.map _ (O.map _ p.1.1) = O.map _ p.1.1
  rw [← Functor.map_comp_apply]
  refine congrArg (fun f => O.map f p.1.1) (Quiver.Hom.unop_inj ?_)
  ext i : 3
  exact overVertex.collapseExtend_castSucc _ i

/-- The later of two times. -/
def laterTime : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun a => stdSimplex.objMk
    ⟨fun i => max (stdSimplex.asOrderHom a.1 i) (stdSimplex.asOrderHom a.2 i),
      fun _ _ hij => max_le_max ((stdSimplex.asOrderHom a.1).monotone hij)
        ((stdSimplex.asOrderHom a.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- A cylinder on a cylinder runs at the later time. -/
def latest (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] :=
  (α_ K Δ[1] Δ[1]).hom ≫ K ◁ laterTime

/-- Simplices of the interval are equal when their values are. -/
private theorem interval_ext {d : SimplexCategoryᵒᵖ} (a b : (Δ[1] : SSet.{u}).obj d)
    (he : ∀ i, stdSimplex.asOrderHom a i = stdSimplex.asOrderHom b i) : a = b :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext he)))

/-- The later time at the start. -/
theorem ι₀_latest (K : SSet.{u}) : ι₀ ≫ latest K = 𝟙 _ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine Prod.ext rfl ?_
  exact interval_ext _ _ fun i => max_eq_left (Fin.zero_le _)

/-- The later time at the end. -/
theorem ι₁_latest (K : SSet.{u}) : ι₁ ≫ latest K = fst _ _ ≫ ι₁ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine Prod.ext rfl ?_
  exact interval_ext _ _ fun i => max_eq_right (Fin.le_last _)

/-- The later time over the end. -/
theorem ι₁_whiskerRight_latest (K : SSet.{u}) :
    (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ latest K = fst _ _ ≫ ι₁ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine Prod.ext rfl ?_
  exact interval_ext _ _ fun i => max_eq_left (Fin.le_last _)

/-- The later time is natural. -/
theorem whiskerRight_latest {K K' : SSet.{u}} (f : K ⟶ K') :
    (f ▷ Δ[1]) ▷ Δ[1] ≫ latest K' = latest K ≫ f ▷ Δ[1] :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Collapsing twice is collapsing at the later time. -/
theorem collapse_collapse (y : O _⦋0⦌) :
    overVertex.collapse y ▷ Δ[1] ≫ overVertex.collapse y =
      latest (overVertex y) ≫ overVertex.collapse y := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
  change O.map _ (O.map _ p.1.1.1) = O.map _ p.1.1.1
  rw [← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun f => O.map (Quiver.Hom.op f) p.1.1.1) ?_
  ext i : 3
  induction i using Fin.lastCases with
  | last =>
    exact (congrArg _ (overVertex.collapseExtend_last _)).trans
      ((overVertex.collapseExtend_last _).trans (overVertex.collapseExtend_last _).symm)
  | cast i =>
    show (overVertex.collapseExtend (stdSimplex.objEquiv p.1.2)).toOrderHom
      ((overVertex.collapseExtend (stdSimplex.objEquiv p.2)).toOrderHom i.castSucc) =
        (overVertex.collapseExtend _).toOrderHom i.castSucc
    rw [overVertex.collapseExtend_castSucc, overVertex.collapseExtend_castSucc]
    have hmax : (stdSimplex.objEquiv (laterTime.{u}.app d (p.1.2, p.2))).toOrderHom i =
        max ((stdSimplex.objEquiv p.1.2).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom i) :=
      rfl
    generalize ha : (stdSimplex.objEquiv p.1.2).toOrderHom i = a at hmax
    generalize hb : (stdSimplex.objEquiv p.2).toOrderHom i = b at hmax
    refine Eq.trans ?_ (if_congr (iff_of_eq (congrArg (· = (0 : Fin 2)) hmax.symm)) rfl rfl)
    by_cases hb' : b = 0
    · rw [if_pos hb', overVertex.collapseExtend_castSucc, ha, hb']
      exact if_congr (iff_of_eq (congrArg (· = (0 : Fin 2)) (max_eq_left (Fin.zero_le a)).symm))
        rfl rfl
    · rw [if_neg hb', overVertex.collapseExtend_last, if_neg]
      exact fun h => hb' (le_antisymm ((le_max_right a b).trans h.le) (Fin.zero_le b))

variable (π : L ⟶ O) (P : L _⦋0⦌ → Prop) (h : L _⦋0⦌)

/-- The slice of the part in the slice of the target. -/
abbrev toTargetSlice : (slice P h : SSet.{u}) ⟶ overVertex (π.app _ h) :=
  (slice P h).ι ≫ overVertex.mapTo π h

/-- The cylinder of the slice of the part, collapsed. -/
abbrev collapsedSlice : (slice P h : SSet.{u}) ⊗ Δ[1] ⟶ overVertex (π.app _ h) :=
  toTargetSlice π P h ▷ Δ[1] ≫ overVertex.collapse (π.app _ h)

/-- The collapsed cylinder lies over the cylinder of the slice. -/
theorem collapsedSlice_forget :
    collapsedSlice π P h ≫ overVertex.forget _ = sliceCylinder P h ≫ π := by
  rw [Category.assoc, collapse_forget, comp_whiskerRight_assoc, sliceCylinder, Category.assoc]
  refine congrArg (_ ≫ ·) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact (NatTrans.naturality_apply π _ p.1.1).symm

variable [Quasicategory Y] {π P h}

/-- **Maps on the slice of the target give colimit cylinders** on a cofinal slice of a part. -/
theorem isColimitCylinder_collapse (hj : SSet.IsCofinal (toTargetSlice π P h))
    (f : overVertex (π.app _ h) ⟶ Y) :
    SSet.IsColimitCylinder (collapsedSlice π P h ≫ f)
      (f.app _ (overVertex.idVertex _)) := by
  rw [Category.assoc]
  have h₁ : ι₁ ≫ overVertex.collapse (π.app _ h) ≫ f =
      SSet.const (f.app _ (overVertex.idVertex _)) := by
    rw [← Category.assoc, ι₁_collapse, SSet.const_comp]
  refine (hj.isColimitCylinder_precomp_iff h₁).2 ?_
  let W := overVertex.fullSlice (π.app _ h) fun _ => True
  have : IsIso W.ι := by
    rw [show W = ⊤ from top_le_iff.1 fun d x _ => fun _ => trivial]
    infer_instance
  have hk := overVertex.isColimitCylinder_fullSlice (Q := fun _ => True) trivial
    (h := W.ι ▷ Δ[1] ≫ overVertex.collapse _ ≫ f)
    (z := f.app _ (overVertex.idVertex (π.app _ h)))
    (by rw [ι₁_comp_assoc, h₁, comp_const]) ?_
  · have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv W.ι) hk
    rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at this
  refine isEquivalenceEdge_of_edge_eq (e := Edge.id (f.app _ (overVertex.idVertex _))) ?_
    ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  rw [SSet.Edge.id_edge, ← σ_naturality_apply]
  refine congrArg (f.app _) (Subtype.ext ?_)
  show O.map _ (O.map _ (π.app _ h)) = O.map _ (O.map _ (O.map _ (π.app _ h)))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun g => O.map g (π.app _ h))
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- **Maps through the target are extended** at the vertex. -/
theorem isExtendedAt_comp (hj : SSet.IsCofinal (toTargetSlice π P h)) (F : O ⟶ Y) :
    IsExtendedAt P (π ≫ F) h := by
  have := isColimitCylinder_collapse hj (overVertex.forget _ ≫ F)
  rw [← Category.assoc, collapsedSlice_forget, Category.assoc, NatTrans.comp_app,
    ConcreteCategory.comp_apply, overVertex.forget_idVertex] at this
  exact this

/-- **Maps with coCartesian edges over a map through the target are extended** at the vertex. -/
theorem isExtendedAt_of_coCartesian [Quasicategory V] [Quasicategory S] (q : V ⟶ S)
    [InnerFibration q] (hj : SSet.IsCofinal (toTargetSlice π P h)) (v : O ⟶ S) (G : L ⟶ V)
    (hGq : G ≫ q = π ≫ v) (hG : ∀ l, IsCoCartesianEdge q (G.app _ l)) :
    IsExtendedAt P G h := by
  let K : SSet.{u} := slice P h
  let cyl := sliceCylinder P h ≫ G
  let G' : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ V := latest K ≫ cyl
  have hend : ι₁ ≫ cyl = SSet.const (G.app _ h) := by
    rw [← Category.assoc, KanExtensions.ι₁_sliceCylinder, SSet.const_comp]
  have hG₁ : ι₁ ▷ Δ[1] ≫ G' = SSet.const (G.app _ h) := by
    simp only [G', reassoc_of% ι₁_whiskerRight_latest K, hend, comp_const]
  have hG₀ : ι₀ ≫ G' = cyl := by simp only [G', reassoc_of% ι₀_latest K]
  have hG₂ : ι₁ ≫ G' = SSet.const (G.app _ h) := by
    simp only [G', reassoc_of% ι₁_latest K, hend, comp_const]
  refine isColimitCylinder_of_pushed q G' (fst _ _ ≫ ι₁ ≫ G') hG₀ hG₁ (fun k => ?_) ?_
    (by rw [ι₀_fst_assoc]) ?_ (fun y => ?_) ?_
  · have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ G' =
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ latest K ≫ sliceCylinder P h) ≫ G := by
      simp only [G', cyl, Category.assoc]
    rw [e, SSet.yonedaEquiv_comp]
    exact hG _
  · rw [Category.assoc, hGq, ← Category.assoc, ← collapsedSlice_forget, Category.assoc]
    have := isColimitCylinder_collapse hj (overVertex.forget _ ≫ v)
    refine (congrArg (SSet.IsColimitCylinder _) ?_).mp this
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, overVertex.forget_idVertex]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGq _) h).symm
  · rw [whiskerRight_fst_assoc, hG₂, comp_const, comp_const]
  · rw [lift_fst_assoc, hG₂, comp_const]
    exact (congrArg V.IsInvertibleEdge (SSet.yonedaEquiv_const_one _)).mpr
      ⟨(Edge.InvStruct.invStructId (G.app _ h)).ofEq rfl⟩
  · rw [ι₁_fst_assoc, hG₂]
    have := isColimitCylinder_collapse hj (SSet.const (G.app _ h) : _ ⟶ V)
    rw [comp_const] at this
    exact (congrArg (SSet.IsColimitCylinder _) (InfinityCat.const_app_vertex _ _)).mp this

end FieldTheoryResults.DefectTriple

end
