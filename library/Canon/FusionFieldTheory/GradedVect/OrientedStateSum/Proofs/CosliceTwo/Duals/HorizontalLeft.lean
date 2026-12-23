import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Composites
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Fibration
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.PinnedFactor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.PinnedLifts

/-!
# Left adjoints of horizontal edges along a map of bisimplicial spaces

Let a map of bisimplicial spaces have homotopy pullback squares at the target ends of the cells,
and let a class of edges of its source, the horizontal ones, lift triangles, be closed under
completing triangles and be determined up to invertible edges by source and image. A horizontal
edge has a left adjoint as soon as every edge of the target has one.

## Main results

* `FusionFieldTheory.CosliceTwo.isInvertible_valueArr`: invertible edges are invertible
  1-morphisms.
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_of_horizontal`: **left adjoints of horizontal
  edges.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Invertible

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An invertible first factor can be cancelled. -/
theorem isInvertible_of_comp_left {j : a ⟶ b} {w : b ⟶ c}
    (hj : CobordismLow.DimensionTwo.DualPart.IsInvertible j)
    (h : CobordismLow.DimensionTwo.DualPart.IsInvertible (j ≫ w)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible w := by
  obtain ⟨j', ⟨i⟩, ⟨k⟩⟩ := hj
  exact (CobordismLow.DimensionTwo.DualPart.IsInvertible.comp ⟨j, ⟨k.symm⟩, ⟨i.symm⟩⟩ h).of_iso
    ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso k w ≪≫ λ_ w)

/-- An invertible second factor can be cancelled. -/
theorem isInvertible_of_comp_right {w : a ⟶ b} {j : b ⟶ c}
    (hj : CobordismLow.DimensionTwo.DualPart.IsInvertible j)
    (h : CobordismLow.DimensionTwo.DualPart.IsInvertible (w ≫ j)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible w := by
  obtain ⟨j', ⟨i⟩, ⟨k⟩⟩ := hj
  exact (h.comp ⟨j, ⟨k.symm⟩, ⟨i.symm⟩⟩).of_iso
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso w i.symm ≪≫ ρ_ w)

/-- A 1-morphism with composites on both sides invertible is invertible. -/
theorem isInvertible_of_both_sides {c' : B} {p : c' ⟶ a} {w : a ⟶ b} {q : b ⟶ c}
    (hr : CobordismLow.DimensionTwo.DualPart.IsInvertible (w ≫ q))
    (hl : CobordismLow.DimensionTwo.DualPart.IsInvertible (p ≫ w)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible w := by
  obtain ⟨I, ⟨i⟩, -⟩ := hr
  obtain ⟨I', -, ⟨k⟩⟩ := hl
  let g := q ≫ I
  let e : 𝟙 a ≅ w ≫ g := i ≪≫ α_ _ _ _
  let e' : (I' ≫ p) ≫ w ≅ 𝟙 b := α_ _ _ _ ≪≫ k
  exact ⟨g, ⟨e⟩, ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso e'.symm (g ≫ w) ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso (I' ≫ p) ((α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.symm w ≪≫ λ_ w) ≪≫ e'⟩⟩

end Invertible

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- A left adjoint of a 1-morphism gives one of an edge in the component of its image. -/
theorem exists_leftAdjoint_valueArr_of_π₀ {a b : MarkedBicat (isMarked_pinned hr hc)}
    {f : a ⟶ b} (hf : ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) {e : levelPoint Y 1}
    (he : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk e) :
    ∃ l, Nonempty (Bicategory.Adjunction l
      (valueArr hr hc e (rfl : startOf e = _) (rfl : endOf e = _))) := by
  obtain ⟨j, k, hj, hk, ⟨i⟩⟩ := exists_conj_valueArr hr hc e rfl rfl f he
  obtain ⟨j', ⟨u⟩, ⟨v⟩⟩ := hj
  obtain ⟨k', ⟨u'⟩, ⟨v'⟩⟩ := hk
  let w := valueArr hr hc e (rfl : startOf e = _) (rfl : endOf e = _)
  exact exists_leftAdjoint_conj ⟨j, ⟨v.symm⟩, ⟨u.symm⟩⟩ ⟨k, ⟨v'.symm⟩, ⟨u'.symm⟩⟩ hf
    (Bicategory.whiskerLeftIso j' (Bicategory.whiskerRightIso i k' ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso j (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso w u'.symm ≪≫ ρ_ w)) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso v w ≪≫ λ_ w)

/-- The marks of the ends of two sides of a triangle agree. -/
theorem endOf_edgeOf_eq_startOf (t : levelPoint Y 2) :
    endOf (edgeOf Y t 0 1) = startOf (edgeOf Y t 1 2) ∧
      startOf (edgeOf Y t 0 1) = startOf (edgeOf Y t 0 2) ∧
      endOf (edgeOf Y t 1 2) = endOf (edgeOf Y t 0 2) := by
  obtain ⟨a₁, b₁⟩ := IsPinned.levelMap_edge_vertex t (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨a₂, b₂⟩ := IsPinned.levelMap_edge_vertex t (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨a₃, b₃⟩ := IsPinned.levelMap_edge_vertex t (by decide : (0 : Fin 3) ≤ 2)
  exact ⟨b₁.trans a₂.symm, a₁.trans a₃.symm, b₂.trans b₃.symm⟩

/-- The named edges of a triangle are its faces. -/
theorem edgeOf_two {W : SimplicialObject (SimplicialObject SSet.{0})} (t : levelPoint W 2) :
    edgeOf W t 0 1 = levelMap (SimplexCategory.δ (2 : Fin 3)) t ∧
      edgeOf W t 1 2 = levelMap (SimplexCategory.δ (0 : Fin 3)) t ∧
      edgeOf W t 0 2 = levelMap (SimplexCategory.δ (1 : Fin 3)) t :=
  ⟨congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide),
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide),
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide)⟩

/-- **Invertible edges are invertible 1-morphisms.** -/
theorem isInvertible_valueArr {e : levelPoint Y 1}
    (he : HigherCat.IsInvertible (Y ⋙ (evaluation _ _).obj (op ⦋0⦌)) e) {x y : levelPoint Y 0}
    (hx : startOf e = x) (hy : endOf e = y) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible (valueArr hr hc e hx hy) := by
  obtain ⟨⟨t, ht₂, ht₁⟩, t', ht'₀, ht'₁⟩ := exists_triangles_of_isInvertible he
  have deg : ∀ (s : levelPoint Y 2) (z : levelPoint Y 0),
      SSet.π₀.mk (levelMap (SimplexCategory.δ (1 : Fin 3)) s) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z) →
      ∀ {p q : levelPoint Y 0} (hp : startOf (edgeOf Y s 0 2) = p)
        (hq : endOf (edgeOf Y s 0 2) = q),
      CobordismLow.DimensionTwo.DualPart.IsInvertible
        (valueArr hr hc (edgeOf Y s 0 2) hp hq) := fun s z hz p q hp hq =>
    isInvertible_of_π₀_eq_degenerate hr hc _ z ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)).trans
      ((congrArg SSet.π₀.mk (edgeOf_two s).2.2).trans hz))
  obtain ⟨a₁, a₂, a₃⟩ := endOf_edgeOf_eq_startOf t
  obtain ⟨b₁, b₂, b₃⟩ := endOf_edgeOf_eq_startOf t'
  let v := valueArr hr hc e hx hy
  obtain ⟨c⟩ := nonempty_valueArr_comp_iso hr hc t (hx := a₂) (hy := a₁) (hy' := rfl) (hz := a₃)
    (hx' := rfl) (hz' := rfl)
  obtain ⟨c'⟩ := nonempty_valueArr_comp_iso hr hc t' (hx := b₂) (hy := b₁) (hy' := rfl) (hz := b₃)
    (hx' := rfl) (hz' := rfl)
  obtain ⟨j, k, hj, hk, ⟨i⟩⟩ := exists_conj_valueArr hr hc e hx hy
    (valueArr hr hc (edgeOf Y t 0 1) a₂ a₁) ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)).trans
      ((congrArg SSet.π₀.mk (edgeOf_two t).1).trans ht₂))
  obtain ⟨j', k', hj', hk', ⟨i'⟩⟩ := exists_conj_valueArr hr hc e hx hy
    (valueArr hr hc (edgeOf Y t' 1 2) rfl b₃) ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)).trans
      ((congrArg SSet.π₀.mk (edgeOf_two t').2.1).trans ht'₀))
  refine isInvertible_of_both_sides (q := k ≫ valueArr hr hc (edgeOf Y t 1 2) rfl a₃)
    (p := valueArr hr hc (edgeOf Y t' 0 1) b₂ b₁ ≫ j') ?_ ?_
  · exact isInvertible_of_comp_left hj ((deg t _ ht₁ rfl rfl).of_iso (c ≪≫
      Bicategory.whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso j (α_ _ _ _)))
  · refine isInvertible_of_comp_right hk' ((deg t' _ ht'₁ rfl rfl).of_iso (c' ≪≫
      Bicategory.whiskerLeftIso _ i' ≪≫ ?_))
    exact (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm

/-- In a homotopy fibre product over a base equivalent to a discrete one, components are
determined by the two projections. -/
theorem π₀_eq_of_hoPullback_discrete {A B C : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex C] {S : Type} (f : A ⟶ C) (g : B ⟶ C) (s : C ⟶ discrete.obj S)
    (hs : IsWeakEquivalence s) {p q : (hoPullback f g) _⦋0⦌}
    (e₁ : SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) q))
    (e₂ : SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) q)) : SSet.π₀.mk p = SSet.π₀.mk q := by
  have := discrete_kanComplex S
  have sq := IsPullback.of_hasPullback (f ≫ s) (g ≫ s)
  have := isIso_hoPullback_lift_of_isPullback (hasConstantPaths_discrete S) sq
  let M := hoPullback.map (f := f) (g := g) (f' := f ≫ s) (g' := g ≫ s) (𝟙 A) (𝟙 B) s
    (by simp) (by simp) ≫ inv (hoPullback.lift sq.w)
  have hM : IsWeakEquivalence M := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hs _ _).comp (isWeakEquivalence_of_isIso _)
  have hfst : inv (hoPullback.lift sq.w) ≫ Limits.pullback.fst (f ≫ s) (g ≫ s) =
      hoPullback.fst _ _ := by
    rw [IsIso.inv_comp_eq, hoPullback.lift_fst]
  have hsnd : inv (hoPullback.lift sq.w) ≫ Limits.pullback.snd (f ≫ s) (g ≫ s) =
      hoPullback.snd _ _ := by
    rw [IsIso.inv_comp_eq, hoPullback.lift_snd]
  refine hM.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm))
  refine π₀_eq_of_discrete (𝟙 _) (isWeakEquivalence_id _)
    (.of_isWeakEquivalence_lift sq.w (isWeakEquivalence_of_isIso _)) ?_ ?_
  · simp only [← NatTrans.comp_app_apply, M, Category.assoc, hfst, hoPullback.map_fst,
      Category.comp_id]
    exact e₁
  · simp only [← NatTrans.comp_app_apply, M, Category.assoc, hsnd, hoPullback.map_snd,
      Category.comp_id]
    exact e₂

variable {Y₁ : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y₁)
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}

/-- The comparison of edges with their first vertices and images. -/
abbrev sourceImage : (Y _⦋1⦌) _⦋0⦌ ⟶ hoPullback ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))
    ((Y₁.δ (1 : Fin 2)).app (op ⦋0⦌)) :=
  hoPullback.lift (congrArg (fun k => k.app (op ⦋0⦌))
    (φ.naturality (SimplexCategory.δ (1 : Fin 2)).op))

include hr hc hr₁ in
/-- Edges with one source mark and images in one pinned component agree up to paths with their
first vertices and images. -/
theorem π₀_sourceImage_eq {e e' : levelPoint (pinned Y) 1} (w : levelPoint (pinned Y₁) 1)
    (hw : mapPoint (pinnedι Y₁) w = mapPoint φ (mapPoint (pinnedι Y) e))
    (hw₀ : startOf w = mapPoint (pinnedMap φ) (startOf e))
    (hm : markOf (pinnedMark Y) (startOf e) = markOf (pinnedMark Y) (startOf e'))
    (hπ : SSet.π₀.mk w = SSet.π₀.mk (mapPoint (pinnedMap φ) e')) :
    SSet.π₀.mk ((sourceImage φ).app (op ⦋0⦌) (mapPoint (pinnedι Y) e)) =
      SSet.π₀.mk ((sourceImage φ).app (op ⦋0⦌) (mapPoint (pinnedι Y) e')) := by
  let f₀ := ((pinnedMap φ).app (op ⦋0⦌)).app (op ⦋0⦌)
  let g₀ := ((pinned Y₁).δ (1 : Fin 2)).app (op ⦋0⦌)
  have := (isSegalSpace_pinned_row hr (op ⦋0⦌)).1 0
  have := (isSegalSpace_pinned_row hr₁ (op ⦋0⦌)).1 0
  have := (isSegalSpace_pinned_row hr₁ (op ⦋1⦌)).1 0
  let L : ((pinned Y) _⦋1⦌) _⦋0⦌ ⟶ hoPullback f₀ g₀ :=
    hoPullback.lift (congrArg (fun k => k.app (op ⦋0⦌))
    ((pinnedMap φ).naturality (SimplexCategory.δ (1 : Fin 2)).op))
  let p : Δ[0] ⟶ hoPullback f₀ g₀ :=
    hoPullback.mk (SSet.const (startOf e)) (SSet.const w)
      (SSet.const ((pathSpace.const _).app (op ⦋0⦌) (startOf w)))
      (by rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const (hw₀.symm.trans
            (congrArg (fun k => k.app (op ⦋0⦌) (startOf w)) (pathSpace.const_ev _ 0)).symm))
      (by rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const
            (congrArg (fun k => k.app (op ⦋0⦌) (startOf w)) (pathSpace.const_ev _ 1)).symm)
  have hp : ∀ {A : SSet.{0}} (k : hoPullback f₀ g₀ ⟶ A) (z : A _⦋0⦌),
      p ≫ k = SSet.const z → k.app (op ⦋0⦌) (SSet.yonedaEquiv p) = z := fun k z hz =>
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hz).trans
      (SSet.yonedaEquiv_const _))
  have hLf : L ≫ hoPullback.fst f₀ g₀ = ((pinned Y).δ (1 : Fin 2)).app (op ⦋0⦌) :=
    hoPullback.lift_fst _
  have hLs : L ≫ hoPullback.snd f₀ g₀ = ((pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌) :=
    hoPullback.lift_snd _
  have h : SSet.π₀.mk (SSet.yonedaEquiv p) = SSet.π₀.mk (L.app (op ⦋0⦌) e') := by
    refine π₀_eq_of_hoPullback_discrete f₀ g₀ ((pinnedMark Y₁).app (op ⦋0⦌))
      (isWeakEquivalence_pinnedMark hr₁ _) ?_ ?_
    · rw [hp _ _ (hoPullback.mk_fst _ _ _ _ _)]
      exact ((isMarked_pinned hr hc).π₀_eq_of_mark_eq hm).trans (congrArg SSet.π₀.mk
        (congrArg (fun k => k.app (op ⦋0⦌) e') hLf).symm)
    · rw [hp _ _ (hoPullback.mk_snd _ _ _ _ _)]
      exact hπ.trans (congrArg SSet.π₀.mk
        (congrArg (fun k => k.app (op ⦋0⦌) e') hLs).symm)
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let ι₁ := ((pinnedι Y₁).app (op ⦋1⦌)).app (op ⦋0⦌)
  let ι₂ := ((pinnedι Y₁).app (op ⦋0⦌)).app (op ⦋0⦌)
  have s₁ : f₀ ≫ ι₂ = ι₀ ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) :=
    congrArg (fun k => (k.app (op ⦋0⦌)).app (op ⦋0⦌)) (pinnedMap_comp_pinnedι φ)
  have s₂ : g₀ ≫ ι₂ = ι₁ ≫ (Y₁.δ (1 : Fin 2)).app (op ⦋0⦌) :=
    congrArg (fun k => k.app (op ⦋0⦌)) ((pinnedι Y₁).naturality (SimplexCategory.δ (1 : Fin 2)).op)
  let N := hoPullback.map ι₀ ι₁ ι₂ s₁ s₂
  have hL : L ≫ N = ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ≫ sourceImage φ := by
    refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
    refine hoPullback.lift_congr _ ?_ ?_
    · exact congrArg (fun k => k.app (op ⦋0⦌))
        ((pinnedι Y).naturality (SimplexCategory.δ (1 : Fin 2)).op)
    · exact congrArg (fun k => (k.app (op ⦋1⦌)).app (op ⦋0⦌)) (pinnedMap_comp_pinnedι φ)
  refine Eq.trans ?_ ((π₀_mk_app_eq N h).trans (congrArg SSet.π₀.mk
    (congrArg (fun k => k.app (op ⦋0⦌) e') hL)))
  have key : SSet.const (mapPoint (pinnedι Y) e) ≫ sourceImage φ = p ≫ N := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.lift_fst _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
        (hoPullback.map_fst _ _ _ _ _)).trans (hoPullback.mk_fst_assoc _ _ _ _ _ _))).symm
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (levelMap_mapPoint (pinnedι Y) _ e)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.lift_snd _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
        (hoPullback.map_snd _ _ _ _ _)).trans (hoPullback.mk_snd_assoc _ _ _ _ _ _))).symm
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const hw.symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.lift_path _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
        (hoPullback.map_path _ _ _ _ _)).trans (hoPullback.mk_path_assoc _ _ _ _ _ _))).symm
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      refine congrArg SSet.const ?_
      refine Eq.trans ?_ (congrArg (fun k => k.app (op ⦋0⦌) (startOf w))
        (pathSpace.const_map ι₂)).symm
      refine congrArg ((pathSpace.const _).app (op ⦋0⦌)) ?_
      exact ((levelMap_mapPoint φ _ _).symm.trans
        (congrArg (levelMap (SimplexCategory.δ (1 : Fin 2))) hw.symm)).trans
          (levelMap_mapPoint (pinnedι Y₁) _ w)
  exact congrArg SSet.π₀.mk (((SSet.yonedaEquiv_const _).symm.trans
    (congrArg SSet.yonedaEquiv (SSet.const_comp _ (sourceImage φ)).symm)).trans
      ((congrArg SSet.yonedaEquiv key).trans (SSet.yonedaEquiv_comp _ _)))

/-- An equation of composites, read between other names of the outer ends. -/
theorem comp_eq_of_names {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p p' q r r' : HoPoint hZ} (ep : p = p') (er : r = r') (u : p ⟶ q) (u' : p' ⟶ q) (v : q ⟶ r')
    (w : p ⟶ r) (w' : p' ⟶ r') (hu : HoPoint.arrow u = HoPoint.arrow u')
    (hw : HoPoint.arrow w = HoPoint.arrow w') (h : u ≫ v ≫ eqToHom er.symm = w) :
    u' ≫ v = w' := by
  subst ep er
  obtain rfl := HoPoint.arrow_injective hu
  obtain rfl := HoPoint.arrow_injective hw
  rw [← h]
  simp

section Main

variable (hk : ∀ a, IsCompleteSegalSpace (Y.obj a)) (hk₁ : ∀ a, IsCompleteSegalSpace (Y₁.obj a))
  (h₁ : IsHomotopyPullback ((Y _⦋1⦌).δ (n := 0) 0) ((φ.app (op ⦋1⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((Y _⦋0⦌).δ (n := 0) 0) ((φ.app (op ⦋0⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))
  {Hor : levelPoint Y 1 → Prop}
  (hHor : ∀ e e', SSet.π₀.mk e = SSet.π₀.mk e' → Hor e → Hor e')
  (hid : ∀ x, Hor (levelMap (SimplexCategory.σ (0 : Fin 1)) x))
  (hA : ∀ p : (hoPullback ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))
      ((Y₁.δ (1 : Fin 3)).app (op ⦋0⦌))) _⦋0⦌,
    ∃ T : levelPoint Y 2, Hor (levelMap (SimplexCategory.δ (2 : Fin 3)) T) ∧
      SSet.π₀.mk ((hoPullback.lift (congrArg (fun k => k.app (op ⦋0⦌))
        (φ.naturality (SimplexCategory.δ (1 : Fin 3)).op))).app (op ⦋0⦌) T) = SSet.π₀.mk p)
  (hI : ∀ T : levelPoint Y 2, Hor (levelMap (SimplexCategory.δ (2 : Fin 3)) T) →
    Hor (levelMap (SimplexCategory.δ (1 : Fin 3)) T) →
    Hor (levelMap (SimplexCategory.δ (0 : Fin 3)) T))
  (hU : ∀ e e', Hor e → Hor e' →
    SSet.π₀.mk ((sourceImage φ).app (op ⦋0⦌) e) = SSet.π₀.mk ((sourceImage φ).app (op ⦋0⦌) e') →
    ∃ T : levelPoint Y 2, SSet.π₀.mk (levelMap (SimplexCategory.δ (2 : Fin 3)) T) = SSet.π₀.mk e ∧
      SSet.π₀.mk (levelMap (SimplexCategory.δ (1 : Fin 3)) T) = SSet.π₀.mk e' ∧
      HigherCat.IsInvertible (Y ⋙ (evaluation _ _).obj (op ⦋0⦌))
        (levelMap (SimplexCategory.δ (0 : Fin 3)) T))

include hk in
/-- Edges of isomorphic 1-morphisms lie in one component. -/
theorem π₀_edge_eq_of_iso {a b : MarkedBicat (isMarked_pinned hr hc)} {f g : a ⟶ b} (i : f ≅ g) :
    SSet.π₀.mk f.edge = SSet.π₀.mk g.edge := by
  let F : MarkedArr.point f ⟶ MarkedArr.point g := i.hom
  have : IsIso F := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  exact π₀_eq_of_isIso_arrow (isCompleteSegalSpace_pinned_row hk (op ⦋1⦌)) (HoPoint.arrow F)
    ((HoPoint.isIso_iff F).1 inferInstance)

include hk hk₁ hHor hid hI hU in
/-- An endomorphism over an identity absorbed by a horizontal 1-morphism is invertible. -/
theorem isInvertible_of_absorbed {a m : MarkedBicat (isMarked_pinned hr hc)} {f : a ⟶ m}
    (hf : Hor (mapPoint (pinnedι Y) f.edge)) (s : m ⟶ m)
    (hs : Nonempty ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map s ≅ 𝟙 _))
    (hfs : Nonempty (f ≫ s ≅ f)) : CobordismLow.DimensionTwo.DualPart.IsInvertible s := by
  obtain ⟨i⟩ := hs
  obtain ⟨i'⟩ := hfs
  let H := isMarked_pinned hr hc
  have hcomp := isCompleteSegalSpace_pinned_row hk (op ⦋1⦌)
  have hfill : ∀ {x y : levelPoint (pinned Y) 1} (c : (⟨x⟩ : HoPoint (H.isPinned.segal 1)) ≅ ⟨y⟩),
      SSet.π₀.mk x = SSet.π₀.mk y := fun c =>
    π₀_eq_of_isIso_arrow hcomp (HoPoint.arrow c.hom) ((HoPoint.isIso_iff c.hom).1 inferInstance)
  -- the endomorphism is horizontal
  let T' := mapPoint (pinnedι Y) (filler f s)
  obtain ⟨u₂, u₀, u₁⟩ := edgeOf_two T'
  have hπ : ∀ (p q : Fin 3) {x : levelPoint (pinned Y) 1},
      SSet.π₀.mk (edgeOf (pinned Y) (filler f s) p q) = SSet.π₀.mk x →
      SSet.π₀.mk (edgeOf Y T' p q) = SSet.π₀.mk (mapPoint (pinnedι Y) x) := fun p q x e =>
    (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf _ (filler f s) p q).symm).trans
      (π₀_mk_app_eq (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) e)
  have e₂ := (congrArg SSet.π₀.mk u₂).symm.trans (hπ 0 1 (hfill (fillerFirst f s)))
  have e₀ := (congrArg SSet.π₀.mk u₀).symm.trans (hπ 1 2 (hfill (fillerSecond f s)))
  have hfs : SSet.π₀.mk (edgeOf (pinned Y) (filler f s) 0 2) = SSet.π₀.mk f.edge :=
    π₀_edge_eq_of_iso (hr := hr) (hc := hc) hk i'
  have e₁ := (congrArg SSet.π₀.mk u₁).symm.trans (hπ 0 2 hfs)
  have hsHor : Hor (mapPoint (pinnedι Y) s.edge) :=
    hHor _ _ e₀ (hI T' (hHor _ _ e₂.symm hf) (hHor _ _ e₁.symm hf))
  -- compare it with the identity
  let d := (𝟙 m : m ⟶ m)
  obtain ⟨x, hx⟩ : ∃ x, mapPoint (pinnedι Y) d.edge =
      levelMap (SimplexCategory.σ (0 : Fin 1)) x :=
    ⟨mapPoint (pinnedι Y) (basePoint m), by
      refine (IsPinned.mapPoint_edgeOf _ (basePoint m) 0 0).trans ?_
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => levelMap θ (mapPoint (pinnedι Y) (basePoint m)))
        (Subsingleton.elim _ _)⟩
  have hπs : SSet.π₀.mk (mapPoint (pinnedMap φ) s.edge) =
      SSet.π₀.mk (mapPoint (pinnedMap φ) d.edge) :=
    π₀_edge_eq_of_iso (hr := hr₁) (hc := hc₁) hk₁
      (i ≪≫ ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.mapId m).symm)
  obtain ⟨T, hT₂, hT₁, hT₀⟩ := hU _ _ hsHor (hx ▸ hid x)
    (π₀_sourceImage_eq φ (hr := hr) (hc := hc) (hr₁ := hr₁)
      (mapPoint (pinnedMap φ) s.edge)
      (congrArg (fun k => ((k.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s.edge)
        (pinnedMap_comp_pinnedι φ))
      (levelMap_mapPoint _ _ _) (s.start_eq.trans d.start_eq.symm) hπs)
  obtain ⟨w₂, w₀, w₁⟩ := edgeOf_two T
  obtain ⟨a₁, a₂, a₃⟩ := endOf_edgeOf_eq_startOf T
  obtain ⟨c⟩ := nonempty_valueArr_comp_iso hr hc T (hx := a₂) (hy := a₁) (hy' := rfl) (hz := a₃)
    (hx' := rfl) (hz' := rfl)
  have h₀₂ := isInvertible_of_π₀_eq_degenerate hr hc (valueArr hr hc (edgeOf Y T 0 2) rfl rfl) x
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinAt _)).trans
      ((congrArg SSet.π₀.mk w₁).trans (hT₁.trans (congrArg SSet.π₀.mk hx))))
  have h₁₂ : CobordismLow.DimensionTwo.DualPart.IsInvertible
      (valueArr hr hc (edgeOf Y T 1 2) rfl a₃) := isInvertible_valueArr (w₀ ▸ hT₀) rfl a₃
  have h₀₁ := isInvertible_of_comp_right h₁₂ (h₀₂.of_iso c)
  obtain ⟨j, k, hj, hk', ⟨l⟩⟩ := exists_conj_valueArr hr hc (edgeOf Y T 0 1) a₂ a₁ s
    (hT₂.symm.trans (congrArg SSet.π₀.mk w₂).symm)
  exact (hj.comp (h₀₁.comp hk')).of_iso l.symm

include hk hk₁ h₁ h₀ hHor hid hA hI hU in
/-- **Left adjoints of horizontal edges.** -/
theorem exists_leftAdjoint_of_horizontal
    (hleft : ∀ {x y : MarkedBicat (isMarked_pinned hr₁ hc₁)} (g : x ⟶ y),
      ∃ h : y ⟶ x, Nonempty (Bicategory.Adjunction h g))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b)
    (hcHor : Hor (mapPoint (pinnedι Y) c.edge)) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l c) := by
  let H := isMarked_pinned hr hc
  let H' := isMarked_pinned hr₁ hc₁
  let F := pinnedMarkMap φ hr hc hr₁ hc₁
  obtain ⟨h, ⟨adj⟩⟩ := hleft (F.pseudofunctor.map c)
  -- lift the counit
  obtain ⟨e, φ₀, i, hφ₀⟩ := exists_cell_lift_of_target φ hr hc hr₁ hc₁ h₁ h₀ (𝟙 a)
    (adj.counit ≫ (F.pseudofunctor.mapId a).inv)
  let k : F.obj a ⟶ F.obj b := F.pseudofunctor.map c
  let x₀ := filler k h
  have hq : levelMap (SimplexCategory.δ (1 : Fin 3)) x₀ = (compArr k h).edge :=
    (edgeOf_two x₀).2.2.symm
  let ic : H'.isPinned.Cell (mapPoint (pinnedMap φ) e.edge) (compArr k h).edge := i.hom
  have : IsIso ic := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  let j₀ : H'.isPinned.Cell (mapPoint (pinnedMap φ) e.edge)
      (levelMap (SimplexCategory.δ (1 : Fin 3)) x₀) :=
    ic ≫ eqToHom (congrArg HoPoint.mk hq).symm
  have : IsIso j₀ := IsIso.comp_isIso' inferInstance inferInstance
  -- lift the triangle with a horizontal first side
  obtain ⟨T, e', x, hw, κ, lam, hT, he', hx, hκ, hlam, hjj⟩ :=
    exists_pinned_triangle_lift φ hr hc hr₁ hc₁
      (P := fun T => Hor (levelMap (SimplexCategory.δ (2 : Fin 3)) T))
      (fun T T' eT => hHor _ _ (π₀_mk_app_eq ((Y.map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋0⦌)) eT))
      hA e.edge x₀ j₀ (isPath_of_isIso (isCompleteSegalSpace_pinned_row hk₁ _) j₀)
  obtain ⟨t, ht, htv⟩ := exists_pinned_point T
    ![startOf e', pinPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) T), endOf e'] fun v => by
      fin_cases v
      · exact (levelMap_mapPoint (pinnedι Y) _ e').symm.trans
          ((congrArg (levelMap (SimplexCategory.δ (1 : Fin 2))) he').trans
            (IsPinned.levelMap_levelMap (by decide) T))
      · exact mapPoint_pinnedι_pinPoint _
      · exact (levelMap_mapPoint (pinnedι Y) _ e').symm.trans
          ((congrArg (levelMap (SimplexCategory.δ (0 : Fin 2))) he').trans
            (IsPinned.levelMap_levelMap (by decide) T))
  have hte : levelMap (SimplexCategory.δ (1 : Fin 3)) t = e' := by
    refine pinned_point_ext ((levelMap_mapPoint (pinnedι Y) _ t).symm.trans
      ((congrArg (levelMap (SimplexCategory.δ (1 : Fin 3))) ht).trans he'.symm)) fun v => ?_
    fin_cases v
    · refine (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide) t).trans
        ((htv 0).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ e') (by decide)))
    · refine (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (by decide) t).trans
        ((htv 2).trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ e') (by decide)))
  have hι : mapPoint (pinnedι Y₁) (mapPoint (pinnedMap φ) t) = mapPoint (pinnedι Y₁) x :=
    (congrArg (fun k => ((k.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
      (pinnedMap_comp_pinnedι φ)).trans ((congrArg (mapPoint φ) ht).trans hx.symm)
  have hδ : levelMap (SimplexCategory.δ (1 : Fin 3)) (mapPoint (pinnedMap φ) t) =
      levelMap (SimplexCategory.δ (1 : Fin 3)) x :=
    (levelMap_mapPoint (pinnedMap φ) _ t).trans ((congrArg (mapPoint (pinnedMap φ)) hte).trans hw)
  have h02 : edgeOf (pinned Y) t 0 2 = e' := (edgeOf_two t).2.2.trans hte
  let κt : H.isPinned.Cell (edgeOf (pinned Y) t 0 2) e.edge :=
    eqToHom (congrArg HoPoint.mk h02) ≫ κ
  have := hκ.isIso
  have hlamI : IsIso lam := hlam.isIso
  have : IsIso κt := IsIso.comp_isIso' inferInstance inferInstance
  have hx' : levelMap (SimplexCategory.δ (1 : Fin 3)) x =
      edgeOf (pinned Y₁) (mapPoint (pinnedMap φ) t) 0 2 :=
    hδ.symm.trans (edgeOf_two _).2.2.symm
  have hj : F.toArr κt ≫ ic = H'.isPinned.face _ hx' hq lam := by
    refine comp_eq_of_names (congrArg HoPoint.mk hx') (congrArg HoPoint.mk hq)
      (H.isPinned.mapCell H'.isPinned (pinnedMap φ) hw rfl κ) _ ic
      (H'.isPinned.face _ rfl rfl lam) _ ?_ ?_ hjj
    · exact (IsPinned.arrow_mapCell _ _ _ κ).trans
        ((congrArg (fun A : HoArrow _ => A.map _) (HoPoint.arrow_eqToHom_comp _ κ).symm).trans
          (IsPinned.arrow_mapCell _ _ _ κt).symm)
    · exact (IsPinned.arrow_face _ _ _ _ lam).trans (IsPinned.arrow_face _ _ _ _ lam).symm
  obtain ⟨m, f, g, v, γ, δ, ψ, hf, hv, hψ⟩ :=
    @exists_factor_of_triangles _ _ φ hr hc hr₁ hc₁ a b k h e t x hι hδ κt inferInstance lam hlamI
      ic hx' hq hj φ₀ adj.counit hφ₀
  -- the first side is horizontal
  obtain ⟨u₂, -, -⟩ := edgeOf_two T
  have hfT : mapPoint (pinnedι Y) f.edge = levelMap (SimplexCategory.δ (2 : Fin 3)) T :=
    (congrArg (mapPoint (pinnedι Y)) hf).trans ((IsPinned.mapPoint_edgeOf _ t 0 1).trans
      ((congrArg (fun s => edgeOf Y s 0 1) ht).trans u₂))
  have hfHor : Hor (mapPoint (pinnedι Y) f.edge) := hfT ▸ hT
  obtain ⟨adj'⟩ := exists_adjunction_of_factor F.pseudofunctor
    (fun {_ _} f {_} θ => exists_cell_lift_of_target φ hr hc hr₁ hc₁ h₁ h₀ f θ)
    (fun {_ _ _ _} v hv => isIso_of_isIso_pinnedMap φ hr hc hr₁ hc₁ h₁ h₀ v hv) adj hv γ δ ψ hψ
    fun s hs hfs => isInvertible_of_absorbed φ hk hk₁ hHor hid hI hU hfHor s hs hfs
  -- compare the first side with the given edge
  let w := edgeOf (pinned Y₁) x 0 1
  have hw₁ : mapPoint (pinnedι Y₁) w = mapPoint φ (mapPoint (pinnedι Y) f.edge) :=
    (IsPinned.mapPoint_edgeOf _ x 0 1).trans ((congrArg (fun s => edgeOf Y₁ s 0 1) hx).trans
      ((IsPinned.mapPoint_edgeOf φ T 0 1).symm.trans (congrArg (mapPoint φ) (u₂.trans hfT.symm))))
  have hw₀ : startOf w = mapPoint (pinnedMap φ) (startOf f.edge) := by
    refine Eq.trans (IsPinned.levelMap_edge_vertex x (by decide : (0 : Fin 3) ≤ 1)).1 ?_
    refine Eq.trans (IsPinned.levelMap_levelMap (θ := SimplexCategory.δ (1 : Fin 3))
      (φ := SimplexCategory.δ (1 : Fin 2)) (by decide) x).symm ?_
    refine (congrArg (levelMap (SimplexCategory.δ (1 : Fin 2))) hw.symm).trans
      ((levelMap_mapPoint (pinnedMap φ) _ e').trans (congrArg (mapPoint (pinnedMap φ)) ?_))
    exact ((congrArg startOf hf).trans ((IsPinned.levelMap_edge_vertex t
      (by decide : (0 : Fin 3) ≤ 1)).1.trans (htv 0))).symm
  have hπ : SSet.π₀.mk w = SSet.π₀.mk (mapPoint (pinnedMap φ) c.edge) := by
    have hcomp := isCompleteSegalSpace_pinned_row hk₁ (op ⦋1⦌)
    let lf := H'.isPinned.face (SimplexCategory.δ (2 : Fin 3)) (edgeOf_two x).1.symm
      (edgeOf_two x₀).1.symm lam
    have : IsIso lf := IsPinned.isIso_face _ _ _ _ _
    exact (π₀_eq_of_isIso_arrow hcomp (HoPoint.arrow lf)
      ((HoPoint.isIso_iff lf).1 inferInstance)).trans
        (π₀_eq_of_isIso_arrow hcomp (HoPoint.arrow (fillerFirst k h).hom)
          ((HoPoint.isIso_iff (fillerFirst k h).hom).1 inferInstance))
  obtain ⟨T', hT₂, hT₁, hT₀⟩ := hU _ _ hfHor hcHor (π₀_sourceImage_eq φ (hr := hr) (hc := hc)
    (hr₁ := hr₁) w hw₁ hw₀ (f.start_eq.trans c.start_eq.symm) hπ)
  obtain ⟨w₂, w₀, w₁⟩ := edgeOf_two T'
  obtain ⟨j, ⟨u⟩, ⟨u'⟩⟩ := isInvertible_valueArr (hr := hr) (hc := hc) (w₀ ▸ hT₀)
    (rfl : startOf (edgeOf Y T' 1 2) = _) (rfl : endOf (edgeOf Y T' 1 2) = _)
  exact exists_leftAdjoint_of_triangle T'
    (exists_leftAdjoint_valueArr_of_π₀ ⟨g, ⟨adj'⟩⟩
      (hT₂.symm.trans (congrArg SSet.π₀.mk w₂).symm))
    ⟨j, Bicategory.nonempty_adjunction_of_iso_id u'.symm u.symm⟩ c
    (hT₁.symm.trans (congrArg SSet.π₀.mk w₁).symm)

end Main

end FusionFieldTheory.CosliceTwo
