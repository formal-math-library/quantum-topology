import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CounitClass

/-!
# Maps, isomorphic data and squares of counit classes

A counit class does not change along isomorphic data, its image under a map is a counit class, and
a square carrying a counit gives one on its triangle.

## Main definitions and results

* `CobordismProgram.Noncompact.IsCounitClassBetween`: a counit class with given marks, with
  `isCounitClass_iff_exists_between`.
* `CobordismProgram.Noncompact.isCounitClass_congr`, `IsCounitClass.map`
* `CobordismProgram.Noncompact.isCounitClass_of_isCounitSquare`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

/-- An arrow whose source is the given point is the arrow of a morphism out of it. -/
theorem exists_arrow_eq_out {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    (u : HoArrow Z) {p : HoPoint hZ} (hs : u.src = p.point) :
    ∃ (q : HoPoint hZ) (f : p ⟶ q), HoPoint.arrow f = u := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hZ) (⟨x, y, c⟩ : HoArrow Z) (p := p)
    (q := ⟨y⟩) hs rfl
  exact ⟨_, f, hf⟩

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {t t' : levelPoint Y 2}
  {v v' : HoArrow (Y _⦋1⦌)}

/-- A counit on a triangle is one on isomorphic data. -/
theorem isCounitClass_congr {W : HoArrow (Y _⦋2⦌)} (hW : W.IsIso) (hs : W.src = t) (ht : W.tgt = t')
    {r q : HoArrow (Y _⦋1⦌)} (hr : HoArrow.IsComposite (W.map (Y.δ 1)) v' r) (hq : q.IsIso)
    (hv : HoArrow.IsComposite v q r) :
    IsCounitClass hrows hcols t v ↔ IsCounitClass hrows hcols t' v' := by
  refine ⟨fun h ↦ h.of_iso W hW hs ht hq hr hv, fun h ↦ ?_⟩
  let δ := HoPoint.map (hZ := hrows (op ⦋2⦌)) (hZ' := hrows (op ⦋1⦌)) (Y.δ (1 : Fin 3))
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋2⦌)) W (p := ⟨t⟩) (q := ⟨t'⟩) hs ht
  have := (HoPoint.isIso_iff w).2 hW
  obtain ⟨y', v₁, rfl⟩ := exists_arrow_eq_out v' (p := δ.obj ⟨t'⟩) hr.endpoints.1.symm
  obtain ⟨y, v₀, rfl⟩ := exists_arrow_eq_out v (p := δ.obj ⟨t⟩)
    (hv.endpoints.2.1.symm.trans hr.endpoints.2.1)
  obtain ⟨q₁, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) q (p := y) (q := y')
    hv.endpoints.1.symm (hv.endpoints.2.2.symm.trans hr.endpoints.2.2)
  obtain ⟨r₁, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) r (p := δ.obj ⟨t⟩) (q := y')
    hr.endpoints.2.1 hr.endpoints.2.2
  have := (HoPoint.isIso_iff q₁).2 hq
  have e₂ : δ.map w ≫ v₁ = r₁ := (HoPoint.isComposite_arrow_iff _ _ _).1 hr
  have e₃ : v₀ ≫ q₁ = r₁ := (HoPoint.isComposite_arrow_iff _ _ _).1 hv
  refine h.of_iso (q₀ := HoPoint.arrow (inv q₁)) (m := HoPoint.arrow (δ.map (inv w) ≫ v₀))
    (HoPoint.arrow (inv w)) ((HoPoint.isIso_iff _).1 inferInstance) rfl rfl
    ((HoPoint.isIso_iff _).1 inferInstance) (HoPoint.isComposite_arrow (δ.map (inv w)) v₀)
    ((HoPoint.isComposite_arrow_iff v₁ (inv q₁) _).2 ?_)
  rw [Functor.map_inv, IsIso.eq_inv_comp, ← Category.assoc, e₂, ← e₃, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- The image of a counit at pins is a counit at the image pins. -/
theorem bracket_comp_counit_map {W W' : SimplicialObject (SimplicialObject SSet.{0})}
    {S S' : Type} {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'}
    {h : IsMarked σ} {h' : IsMarked σ'} (F : MarkMap h h') {L : levelPoint W 2}
    {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a}
    (i : h.isPinned.Cell (edgeOf W L 0 1) g.edge) (j : h.isPinned.Cell (edgeOf W L 1 2) f.edge)
    (adj : Bicategory.Adjunction f g) :
    bracket (i := 0) (j := 1) (k := 2) (f := F.mapHom g) (g := F.mapHom f) (by decide) (by decide)
        (F.toArr i) (F.toArr j) ≫ (F.pseudofunctor.mapAdjunction adj).counit =
      F.toArr (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i j ≫
          adj.counit) ≫ F.idCell b := by
  refine Eq.symm (Eq.trans ?_ (congrArg (· ≫ _) (F.toArr_bracket _ _ i j)))
  refine (congrArg (· ≫ F.idCell b) (F.toArr_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans
    (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  rw [Pseudofunctor.mapAdjunction]
  exact (IsIso.hom_inv_id_assoc (F.compCell g f) _).symm

variable (hrows hcols) in
/-- A counit class given by an adjunction between the two given objects. -/
def IsCounitClassBetween (a b : MarkedBicat (isMarked_pinned hrows hcols)) (t : levelPoint Y 2)
    (e : HoArrow (Y _⦋1⦌)) : Prop :=
  ∃ (L : levelPoint (pinned Y) 2) (f : a ⟶ b) (g : b ⟶ a)
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge)
    (adj : Bicategory.Adjunction f g) (W : HoArrow (Y _⦋2⦌)) (v q : HoArrow (Y _⦋1⦌)),
    IsIso i₀₁ ∧ IsIso i₁₂ ∧ W.IsIso ∧ W.src = mapPoint (pinnedι Y) L ∧ W.tgt = t ∧
      HoArrow.IsComposite (W.map (Y.δ 1)) e v ∧ q.IsIso ∧
      HoArrow.IsComposite (pinnedImage (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1)
        (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
          adj.counit)) q v

/-- A counit class is one between some two objects. -/
theorem isCounitClass_iff_exists_between :
    IsCounitClass hrows hcols t v ↔ ∃ a b, IsCounitClassBetween hrows hcols a b t v :=
  ⟨fun ⟨L, a, b, h⟩ ↦ ⟨a, b, L, h⟩, fun ⟨a, b, L, h⟩ ↦ ⟨L, a, b, h⟩⟩

/-- Maps keep counit classes between two objects. -/
theorem IsCounitClassBetween.map {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (h : IsCounitClassBetween hrows hcols a b t v) (φ : Y ⟶ Y')
    (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
    (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) :
    IsCounitClassBetween hrows' hcols' ((pinnedMarkMap φ hrows hcols hrows' hcols').obj a)
      ((pinnedMarkMap φ hrows hcols hrows' hcols').obj b) (mapPoint φ t)
      (v.map (φ.app (op ⦋1⦌))) := by
  obtain ⟨L, f, g, i, j, adj, W, r, q, hi, hj, hW, hs, ht, hr, hq, hc⟩ := h
  let h₀ := isMarked_pinned hrows hcols
  let h₁ := isMarked_pinned hrows' hcols'
  let F : MarkMap h₀ h₁ := pinnedMarkMap φ hrows hcols hrows' hcols'
  let ι₀ := (pinnedι Y).app (op ⦋1⦌)
  let ι₁ := (pinnedι Y').app (op ⦋1⦌)
  let x : h₀.isPinned.Cell (edgeOf (pinned Y) L 0 2) (idArr b).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) i j ≫ adj.counit
  have hsq : F.space.app (op ⦋1⦌) ≫ ι₁ = ι₀ ≫ φ.app (op ⦋1⦌) :=
    congrArg (fun k ↦ k.app (op ⦋1⦌)) (pinnedMap_comp_pinnedι φ)
  have hx : (HoPoint.arrow (F.toArr x)).map ι₁ =
      ((HoPoint.arrow x).map ι₀).map (φ.app (op ⦋1⦌)) := by
    refine (congrArg (fun u ↦ HoArrow.map ι₁ u)
      (h₀.isPinned.arrow_mapCell h₁.isPinned F.space x)).trans ?_
    rw [HoArrow.map_map, HoArrow.map_map, hsq]
  let ι := HoPoint.map (hZ := h₁.isPinned.segal 1) (hZ' := hrows' (op ⦋1⦌)) ι₁
  let k := ι.map (F.idCell b)
  let d : ι.obj ⟨edgeOf (pinned Y') (mapPoint F.space L) 0 2⟩ ⟶
      ι.obj (F.arr (idArr b)).point := ι.map (F.toArr x)
  have hd : HoPoint.arrow d = ((HoPoint.arrow x).map ι₀).map (φ.app (op ⦋1⦌)) := hx
  obtain ⟨he₁, he₂, he₃⟩ := hc.endpoints
  obtain ⟨y, q₁, hq₁⟩ := exists_arrow_eq_out (hZ := hrows' (op ⦋1⦌))
    (q.map (φ.app (op ⦋1⦌))) (p := ι.obj (F.arr (idArr b)).point)
    ((congrArg (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) he₁.symm).trans
      (congrArg HoArrow.tgt hd).symm)
  have := (HoPoint.isIso_iff q₁).2 (hq₁.symm ▸ hq.map (φ.app (op ⦋1⦌)))
  have hW' : (W.map (φ.app (op ⦋2⦌))).map (Y'.δ 1) =
      (W.map (Y.δ 1)).map (φ.app (op ⦋1⦌)) :=
    HoArrow.map_map_op φ (SimplexCategory.δ (1 : Fin 3)) W
  refine ⟨mapPoint F.space L, F.mapHom f, F.mapHom g, F.toArr i, F.toArr j,
    F.pseudofunctor.mapAdjunction adj, W.map (φ.app (op ⦋2⦌)), r.map (φ.app (op ⦋1⦌)),
    HoPoint.arrow (inv k ≫ q₁), F.isIso_toArr i, F.isIso_toArr j, hW.map _, ?_, ?_,
    hW' ▸ hr.map _, (HoPoint.isIso_iff _).1 inferInstance, ?_⟩
  · exact (congrArg (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) hs).trans
      (mapPoint_pinnedMap φ L).symm
  · exact congrArg (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht
  · have e : r.map (φ.app (op ⦋1⦌)) = HoPoint.arrow (d ≫ q₁) := by
      refine HoArrow.IsComposite.unique (hrows' (op ⦋1⦌)) (hc.map (φ.app (op ⦋1⦌))) ?_
      rw [← hd, ← hq₁]
      exact HoPoint.isComposite_arrow _ _
    rw [e]
    refine (congrArg (fun c ↦ HoArrow.IsComposite ((HoPoint.arrow c).map ι₁) _ _)
      (bracket_comp_counit_map F i j adj)).mpr ?_
    refine (HoPoint.isComposite_arrow_iff (ι.map (F.toArr x ≫ F.idCell b)) _ _).2 ?_
    rw [ι.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/-- **Maps keep counit classes.** -/
theorem IsCounitClass.map (h : IsCounitClass hrows hcols t v) (φ : Y ⟶ Y')
    (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
    (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)) :
    IsCounitClass hrows' hcols' (mapPoint φ t) (v.map (φ.app (op ⦋1⦌))) := by
  obtain ⟨a, b, h⟩ := isCounitClass_iff_exists_between.1 h
  exact isCounitClass_iff_exists_between.2 ⟨_, _, h.map φ hrows' hcols'⟩

/-- A square carrying a counit is a counit class on its triangle. -/
theorem isCounitClass_of_isCounitSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (h : IsCounitSquare hrows hcols U z) : IsCounitClass hrows hcols z (HoArrow.ofEdge U) := by
  obtain ⟨L, Q, k, w, a, b, f, g, i, j, ψ, adj, rfl, rfl, hw, hi, hj, hψ, hε⟩ := h
  let h₀ := isMarked_pinned hrows hcols
  let δ := HoPoint.map (hZ := hrows (op ⦋2⦌)) (hZ' := hrows (op ⦋1⦌)) (Y.δ (1 : Fin 3))
  let ι := HoPoint.map (hZ := h₀.isPinned.segal 1) (hZ' := hrows (op ⦋1⦌))
    ((pinnedι Y).app (op ⦋1⦌))
  have hL : δ.obj ⟨mapPoint (pinnedι Y) L⟩ = ι.obj ⟨edgeOf (pinned Y) L 0 2⟩ :=
    congrArg HoPoint.mk ((levelMap_mapPoint (pinnedι Y) (SimplexCategory.δ (1 : Fin 3)) L).trans
      (congrArg (mapPoint (pinnedι Y)) ((congrArg (levelMap _) (triangleOf_self L).symm).trans
        (IsPinned.levelMap_δ_one L (i := 0) (j := 1) (k := 2) (by decide) (by decide)))))
  have hU : HoPoint.arrow (ι.map w) = HoArrow.ofEdge
      ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) := by
    rw [← HoArrow.map_ofEdge, ← hw]
    rfl
  refine ⟨L, a, b, f, g, i, j, adj, HoPoint.arrow (𝟙 (⟨mapPoint (pinnedι Y) L⟩ :
      HoPoint (hrows (op ⦋2⦌)))), HoArrow.ofEdge (imageAt (pinnedι Y) k),
    HoPoint.arrow (ι.map (inv ψ)), hi, hj,
    (HoPoint.isIso_iff _).1 inferInstance, rfl, rfl, ?_,
    (HoPoint.isIso_iff _).1 inferInstance, ?_⟩
  · have e : (HoPoint.arrow (𝟙 (⟨mapPoint (pinnedι Y) L⟩ : HoPoint (hrows (op ⦋2⦌))))).map
        (Y.δ 1) = HoPoint.arrow (𝟙 (ι.obj ⟨edgeOf (pinned Y) L 0 2⟩)) := by
      rw [← HoPoint.arrow_map (hZ' := hrows (op ⦋1⦌)), CategoryTheory.Functor.map_id, hL]
    rw [e]
    erw [← hU]
    exact (HoPoint.isComposite_arrow_iff _ _ _).2 (Category.id_comp _)
  · rw [hε]
    erw [← hU]
    refine (HoPoint.isComposite_arrow_iff (ι.map (w ≫ ψ)) _ _).2 ?_
    rw [ι.map_comp, Category.assoc, ← ι.map_comp, IsIso.hom_inv_id, ι.map_id, Category.comp_id]

end CobordismProgram.Noncompact

end
