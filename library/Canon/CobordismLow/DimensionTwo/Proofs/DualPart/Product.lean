import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ReversedPinned
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor

/-!
# Edges and cells of a product

When two maps exhibit a bisimplicial space as levelwise equivalent to a product, the homotopy
bicategory of its pinned space has as categories of edges between two marks the products of
those of the two factors.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.pinnedMarkMap`: the map of marks of a map.
* `CobordismLow.DimensionTwo.DualPart.MarkMap.homFunctor`: the functor on edges between two marks.
* `CobordismLow.DimensionTwo.DualPart.bijective_pinnedCell_pair`
* `CobordismLow.DimensionTwo.DualPart.isEquivalence_pairFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory Limits
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{u})}

/-- A map of bisimplicial Segal spaces maps marks to the images of marks. -/
noncomputable def pinnedMarkMap (φ : Y ⟶ Y₁) (hr : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a))
    (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)) :
    MarkMap (isMarked_pinned hr hc) (isMarked_pinned hr₁ hc₁) where
  space := pinnedMap φ
  marks := mapPoint φ
  markOf_mapPoint x := marksOf_mapPoint x 0

/-- The functor on edges between two marks. -/
noncomputable def MarkMap.homFunctor {W W' : SimplicialObject (SimplicialObject SSet.{u})}
    {S S' : Type u} {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S}
    {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'} {h : IsMarked σ} {h' : IsMarked σ'}
    (F : MarkMap h h') (a b : MarkedBicat h) : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b) :=
  F.pseudofunctor.toPrelaxFunctor.mapFunctor a b

/-- The pinned space of a product is the product of the pinned spaces. -/
theorem isIso_lift_pinnedMap_fst_snd (Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{u}))
    (a b : SimplexCategoryᵒᵖ) :
    IsIso (lift (((pinnedMap (fst Y₁ Y₂)).app a).app b)
        (((pinnedMap (snd Y₁ Y₂)).app a).app b)) := by
  have hlev : ∀ c d, IsIso (lift (((fst Y₁ Y₂).app c).app d) (((snd Y₁ Y₂).app c).app d)) := by
    intro c d
    change IsIso (lift (fst ((Y₁.obj c).obj d) ((Y₂.obj c).obj d))
      (snd ((Y₁.obj c).obj d) ((Y₂.obj c).obj d)))
    rw [lift_fst_snd]
    infer_instance
  have hpts : IsIso (lift ((pointsSpaceMap ((fst Y₁ Y₂).app (op ⦋0⦌))).app b)
      ((pointsSpaceMap ((snd Y₁ Y₂).app (op ⦋0⦌))).app b)) :=
    ⟨{ app := fun _ => ↾fun z => z }, rfl, rfl⟩
  exact isIso_lift_hoPullback_map _ _ _
    (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality (fst Y₁ Y₂)))
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality (fst Y₁ Y₂))) _ _ _
    (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality (snd Y₁ Y₂)))
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality (snd Y₁ Y₂))) (hlev a b)
    (isIso_lift_vertexPower_map a _ _ hpts)
    (isIso_lift_vertexPower_map a _ _ (hlev (op ⦋0⦌) b))

/-- Arrows of a simplicial space which is a product are the pairs of arrows. -/
theorem bijective_map_pair_of_isIso {M M₁ M₂ : SimplicialObject SSet.{u}} (p : M ⟶ M₁)
    (q : M ⟶ M₂) [IsIso (lift p q)] (hM : IsSegalSpace M) (h₁ : IsSegalSpace M₁)
    (h₂ : IsSegalSpace M₂) (x y : HoPoint hM) :
    Function.Bijective fun g : x ⟶ y =>
      ((HoPoint.map (hZ' := h₁) p).map g, (HoPoint.map (hZ' := h₂) q).map g) := by
  have key : ∀ u : HoArrow M, (u.map (lift p q)).map (inv (lift p q)) = u := fun u => by
    rw [HoArrow.map_map, IsIso.hom_inv_id]
    exact HoPoint.map_id_arrow_eq u
  constructor
  · intro g g' e
    have e₁ := congrArg (fun t => HoPoint.arrow t) (congrArg Prod.fst e)
    have e₂ := congrArg (fun t => HoPoint.arrow t) (congrArg Prod.snd e)
    simp only [HoPoint.arrow_map] at e₁ e₂
    apply HoPoint.arrow_injective
    rw [← key (HoPoint.arrow g), ← key (HoPoint.arrow g')]
    refine congrArg (HoArrow.map (inv (lift p q))) (HoArrow.eq_of_map_fst_snd rfl rfl ?_ ?_)
    · rw [HoArrow.map_map, HoArrow.map_map, lift_fst]
      exact e₁
    · rw [HoArrow.map_map, HoArrow.map_map, lift_snd]
      exact e₂
  · rintro ⟨f₁, f₂⟩
    obtain ⟨w, hs, ht, hw₁, hw₂⟩ := HoArrow.exists_map_fst_snd (HoPoint.arrow f₁)
      (HoPoint.arrow f₂) (x := ((lift p q).app (op ⦋0⦌)).app (op ⦋0⦌) x.point)
      (y := ((lift p q).app (op ⦋0⦌)).app (op ⦋0⦌) y.point) rfl rfl rfl rfl
    have hinv : ∀ z, ((inv (lift p q)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((lift p q).app (op ⦋0⦌)).app (op ⦋0⦌) z) = z := fun z =>
      congrArg (fun φ : M ⟶ M => (φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) (IsIso.hom_inv_id (lift p q))
    obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hM) (w.map (inv (lift p q)))
      (p := x) (q := y) ((congrArg _ hs).trans (hinv x.point))
          ((congrArg _ ht).trans (hinv y.point))
    refine ⟨g, Prod.ext (HoPoint.arrow_injective ?_) (HoPoint.arrow_injective ?_)⟩
    · show HoPoint.arrow ((HoPoint.map (hZ' := h₁) p).map g) = _
      rw [HoPoint.arrow_map, hg, HoArrow.map_map, ← hw₁,
        show inv (lift p q) ≫ p = fst _ _ by rw [IsIso.inv_comp_eq, lift_fst]]
    · show HoPoint.arrow ((HoPoint.map (hZ' := h₂) q).map g) = _
      rw [HoPoint.arrow_map, hg, HoArrow.map_map, ← hw₂,
        show inv (lift p q) ≫ q = snd _ _ by rw [IsIso.inv_comp_eq, lift_snd]]

section Pair

variable (p : Y ⟶ Y₁) (q : Y ⟶ Y₂) (hr : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (hr₂ : ∀ a, IsSegalSpace (Y₂.obj a)) (hc₂ : ∀ b, IsSegalSpace (Y₂ ⋙ (evaluation _ _).obj b))
  (hpq : ∀ a b, IsWeakEquivalence (lift ((p.app a).app b) ((q.app a).app b)))

/-- The pairs of images of edges between two marks. -/
noncomputable def pairFunctor (a b : MarkedBicat (isMarked_pinned hr hc)) :
    (a ⟶ b) ⥤ ((pinnedMarkMap p hr hc hr₁ hc₁).obj a ⟶ (pinnedMarkMap p hr hc hr₁ hc₁).obj b) ×
      ((pinnedMarkMap q hr hc hr₂ hc₂).obj a ⟶ (pinnedMarkMap q hr hc hr₂ hc₂).obj b) :=
  ((pinnedMarkMap p hr hc hr₁ hc₁).homFunctor a b).prod'
    ((pinnedMarkMap q hr hc hr₂ hc₂).homFunctor a b)

/-- The edges of a mark have the marks of its ends. -/
theorem marksOf_edge {a b : MarkedBicat (isMarked_pinned hr hc)}
    (f : MarkedArr (isMarked_pinned hr hc) a b) : marksOf f.edge = ![a.mark, b.mark] := by
  funext v
  fin_cases v
  · exact ((marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) f.edge 0).symm.trans f.start_eq)
  · exact ((marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) f.edge 0).symm.trans f.end_eq)

include hpq in
/-- Cells of the pinned space between points with equal marks are the pairs of cells of the
pinned factors. -/
theorem bijective_pinnedCell_pair {n : ℕ} (x y : levelPoint (pinned Y) n)
    (hxy : marksOf x = marksOf y) :
    Function.Bijective fun g : (⟨x⟩ : HoPoint ((isPinned_pinned hr hc).segal n)) ⟶ ⟨y⟩ =>
      ((HoPoint.map (hZ' := (isPinned_pinned hr₁ hc₁).segal n)
          ((pinnedMap p).app (op ⦋n⦌))).map g,
        (HoPoint.map (hZ' := (isPinned_pinned hr₂ hc₂).segal n)
          ((pinnedMap q).app (op ⦋n⦌))).map g) := by
  have hP : ∀ a, IsSegalSpace ((Y₁ ⊗ Y₂).obj a) := fun a => isSegalSpace_tensor (hr₁ a) (hr₂ a)
  have hPc : ∀ b, IsSegalSpace ((Y₁ ⊗ Y₂) ⋙ (evaluation _ _).obj b) := fun b =>
    isSegalSpace_tensor (hc₁ b) (hc₂ b)
  have hψ : ∀ a b, IsWeakEquivalence (((lift p q).app a).app b) := hpq
  let hW := isPinned_pinned hr hc
  let hW' := isPinned_pinned hP hPc
  let L : HoPoint (hW.segal n) ⥤ HoPoint (hW'.segal n) :=
    HoPoint.map ((pinnedMap (lift p q)).app (op ⦋n⦌))
  have h₁ : Function.Bijective (L.map : ((⟨x⟩ : HoPoint (hW.segal n)) ⟶ ⟨y⟩) → _) :=
    ⟨fun g g' e => pinnedCell_ext hP hr hψ hW hW' rfl rfl e,
      fun f => exists_pinnedCell_lift hP hr hψ hW hW' rfl rfl hxy f⟩
  have : ∀ b, IsIso ((lift ((pinnedMap (fst Y₁ Y₂)).app (op ⦋n⦌))
      ((pinnedMap (snd Y₁ Y₂)).app (op ⦋n⦌))).app b) := fun b =>
    isIso_lift_pinnedMap_fst_snd Y₁ Y₂ (op ⦋n⦌) b
  have := NatIso.isIso_of_isIso_app (lift ((pinnedMap (fst Y₁ Y₂)).app (op ⦋n⦌))
      ((pinnedMap (snd Y₁ Y₂)).app (op ⦋n⦌)))
  have h₂ := (bijective_map_pair_of_isIso ((pinnedMap (fst Y₁ Y₂)).app (op ⦋n⦌))
    ((pinnedMap (snd Y₁ Y₂)).app (op ⦋n⦌)) (hW'.segal n) ((isPinned_pinned hr₁ hc₁).segal n)
    ((isPinned_pinned hr₂ hc₂).segal n) (L.obj ⟨x⟩) (L.obj ⟨y⟩)).comp h₁
  rw [← lift_fst p q, ← lift_snd p q, ← pinnedMap_comp, ← pinnedMap_comp, NatTrans.comp_app,
    NatTrans.comp_app, HoPoint.map_comp, HoPoint.map_comp]
  exact h₂

variable (a b : MarkedBicat (isMarked_pinned hr hc))

include hpq in
/-- The pairs of images are full and faithful on edges between two marks. -/
theorem fullyFaithful_pairFunctor :
    (pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ a b).Full ∧
      (pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ a b).Faithful := by
  have hb := fun f g : MarkedArr (isMarked_pinned hr hc) a b =>
    bijective_pinnedCell_pair p q hr hc hr₁ hc₁ hr₂ hc₂ hpq f.edge g.edge
      ((marksOf_edge hr hc f).trans (marksOf_edge hr hc g).symm)
  exact ⟨⟨fun {f g} k => (hb f g).2 k⟩, ⟨fun {f g} _ _ e => (hb f g).1 e⟩⟩

include hpq in
/-- Pairs of edges between the images of two marks come from edges between them. -/
theorem essSurj_pairFunctor : (pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ a b).EssSurj := by
  refine ⟨fun ⟨f₁, f₂⟩ => ?_⟩
  have hP : ∀ a, IsSegalSpace ((Y₁ ⊗ Y₂).obj a) := fun a => isSegalSpace_tensor (hr₁ a) (hr₂ a)
  have hψ : ∀ a b, IsWeakEquivalence (((lift p q).app a).app b) := hpq
  have := isIso_lift_pinnedMap_fst_snd Y₁ Y₂ (op ⦋1⦌) (op ⦋0⦌)
  let θ := lift (((pinnedMap (fst Y₁ Y₂)).app (op ⦋1⦌)).app (op ⦋0⦌))
    (((pinnedMap (snd Y₁ Y₂)).app (op ⦋1⦌)).app (op ⦋0⦌))
  let ω : levelPoint (pinned (Y₁ ⊗ Y₂)) 1 := (inv θ).app (op ⦋0⦌) (f₁.edge, f₂.edge)
  have hω : θ.app (op ⦋0⦌) ω = (f₁.edge, f₂.edge) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (f₁.edge, f₂.edge)) (IsIso.inv_hom_id θ)
  have hω₁ : mapPoint (pinnedMap (fst Y₁ Y₂)) ω = f₁.edge := congrArg Prod.fst hω
  have hω₂ : mapPoint (pinnedMap (snd Y₁ Y₂)) ω = f₂.edge := congrArg Prod.snd hω
  obtain ⟨e, he, hπ⟩ := exists_pinnedPoint_lift hP hr hψ ω ![a.mark, b.mark] fun v => by
    refine Prod.ext ?_ ?_
    · have h := congrFun (marksOf_edge hr₁ hc₁ f₁) v
      rw [← hω₁, marksOf_mapPoint] at h
      refine Eq.trans ?_ h.symm
      fin_cases v <;> rfl
    · have h := congrFun (marksOf_edge hr₂ hc₂ f₂) v
      rw [← hω₂, marksOf_mapPoint] at h
      refine Eq.trans ?_ h.symm
      fin_cases v <;> rfl
  let E : MarkedArr (isMarked_pinned hr hc) a b :=
    ⟨e, (marksOf_levelMap _ e _).trans (congrFun he 0),
        (marksOf_levelMap _ e _).trans (congrFun he 1)⟩
  have key : ∀ {Z : SimplicialObject (SimplicialObject SSet.{u})} (t : Y ⟶ Z) (s : Y₁ ⊗ Y₂ ⟶ Z),
      lift p q ≫ s = t → SSet.π₀.mk (mapPoint (pinnedMap t) e) =
        SSet.π₀.mk (mapPoint (pinnedMap s) ω) := by
    rintro Z t s rfl
    rw [← pinnedMap_comp]
    exact π₀_mk_app_eq (((pinnedMap s).app (op ⦋1⦌)).app (op ⦋0⦌)) hπ
  obtain ⟨i₁⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (isPinned_pinned hr₁ hc₁).segal 1)
    (p := ⟨mapPoint (pinnedMap p) e⟩) (q := f₁.point)
    ((key p _ (lift_fst p q)).trans (congrArg SSet.π₀.mk hω₁))
  obtain ⟨i₂⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (isPinned_pinned hr₂ hc₂).segal 1)
    (p := ⟨mapPoint (pinnedMap q) e⟩) (q := f₂.point)
    ((key q _ (lift_snd p q)).trans (congrArg SSet.π₀.mk hω₂))
  exact ⟨E, ⟨(isoOfCell i₁).prod (isoOfCell i₂)⟩⟩

include hpq in
/-- The edges between two marks are the pairs of edges of the two factors. -/
theorem isEquivalence_pairFunctor :
    (pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ a b).IsEquivalence where
  full := (fullyFaithful_pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ hpq a b).1
  faithful := (fullyFaithful_pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ hpq a b).2
  essSurj := essSurj_pairFunctor p q hr hc hr₁ hc₁ hr₂ hc₂ hpq a b

end Pair

end CobordismLow.DimensionTwo.DualPart
