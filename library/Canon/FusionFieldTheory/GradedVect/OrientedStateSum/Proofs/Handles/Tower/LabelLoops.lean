/-
The loops of slides under a change of label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlideTriangles

/-!
# Loops of slides under maps of values

Let maps of the surfaces and of the values carry one pair of values and head to another, as the
maps of a change of label do, and let them carry the joins of lines of length zero to those of
their image lines.  A filler of the join over lines forgotten to one then has as image a filler
over the image lines, and its reading the reading there.  So the circle of a slide is carried to
the circle of the image slide: a pair of circles has the loops of its two circles as projections
and their fold as image, wherever the joins follow the changes of label.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller.map`: **images of fillers.**
* `FusionFieldTheory.CosliceTwo.SquareValues.IsCircleFiller.reading_map`: their readings.
* `FusionFieldTheory.CosliceTwo.SquareValues.map_circleLoop`: **images of circles.**
* `FusionFieldTheory.CosliceTwo.SquareValues.map_circleLoop_of_readings`: with joins of lines.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m m' : ℕ}
  {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {z' : ((levelsTotal Z m' ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y}
  {V' : SquareValues (endsDomain Z m' (totalPoint Z m' z')) Y'}
  {φ : endsDomain Z m (totalPoint Z m z) ⟶ endsDomain Z m' (totalPoint Z m' z')} {ψ : Y ⟶ Y'}
  (hV : IsCarried V V' φ ψ)
  {σ : (surfaces Z m z).obj (op ⦋0⦌) ⟶ (surfaces Z m' z').obj (op ⦋0⦌)}
  (hσ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋0⦌) (g : b ⟶ ⦋0⦌) (h : IsBelow f g),
    σ ≫ surfaceRestrict Z m' z' f g h = surfaceRestrict Z m z f g h ≫ φ.app (op (pairIndex a b)))

include hV in
/-- The values along one chain are carried. -/
theorem valueMap_comp_map {q : (Fin 2 → SimplexCategory)ᵒᵖ} (c : q.unop 1 ⟶ ⦋1⦌) :
    V.valueMap c ≫ ψ.app q = φ.app q ≫ V'.valueMap c := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (NatTrans.congr_app hV.value q).symm).trans ((Category.assoc _ _ _).symm.trans
      (Eq.trans ?_ (Category.assoc _ _ _))))
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerLeft_fst _ _)).trans
        ((CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (CartesianMonoidalCategory.lift_fst _ _))).symm)))
    exact (SSet.comp_const _ _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerLeft_snd _ _)).trans
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.id_comp _))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm))

include hV hσ in
/-- The values of the image surfaces along one chain. -/
theorem imageValues {W : SSet.{0}} (γ : W ⟶ (surfaces Z m z).obj (op ⦋0⦌))
    {a b : SimplexCategory} (f : a ⟶ ⦋0⦌) (g : b ⟶ ⦋0⦌) (h : IsBelow f g) (c : b ⟶ ⦋1⦌) :
    (γ ≫ surfaceRestrict Z m z f g h ≫ V.valueMap (q := op (pairIndex a b)) c) ≫
        ψ.app (op (pairIndex a b)) =
      (γ ≫ σ) ≫ surfaceRestrict Z m' z' f g h ≫ V'.valueMap (q := op (pairIndex a b)) c :=
  ((Category.assoc _ _ _).trans (congrArg (γ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (valueMap_comp_map hV (q := op (pairIndex a b)) c))))).trans
      ((congrArg (γ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hσ f g h).symm).trans (Category.assoc _ _ _)))).trans
          (Category.assoc _ _ _).symm)

variable {W : SSet.{0}} {γ : W ⟶ (surfaces Z m z).obj (op ⦋0⦌)} {w₀ : W _⦋0⦌}

include hσ in
/-- The base family of the image. -/
theorem baseData_map : baseData (γ ≫ σ) w₀ = (baseData γ w₀).map φ := by
  have h : ∀ {D D' : RectangleData (endsDomain Z m' (totalPoint Z m' z')) ⦋0⦌},
      (∀ {a b : SimplexCategory} (f : a ⟶ ⦋0⦌) (g : b ⟶ ⦋0⦌) (h : IsBelow f g),
        D.point f g h = D'.point f g h) → D = D' := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ e
    have : @p = @q := by
      funext a b f g h
      exact e f g h
    subst this
    rfl
  exact h fun f g hb ↦ congrArg (fun t ↦ t.app (op ⦋0⦌) (γ.app (op ⦋0⦌) w₀)) (hσ f g hb)

variable {B : W ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
  {G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}

/-- The map of the values at a vertex. -/
abbrev vertexValueMap (ψ : Y ⟶ Y') :
    ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌) ⟶ ((stepSpace Y') _⦋0⦌).obj (op ⦋0⦌) :=
  ((stepSpaceMap ψ).app (op ⦋0⦌)).app (op ⦋0⦌)

include hV hσ in
/-- **The image of a filler** is a filler over the image surfaces. -/
theorem IsCircleFiller.map (C : V.IsCircleFiller γ w₀ B G) :
    V'.IsCircleFiller (γ ≫ σ) w₀ (B ≫ vertexValueMap ψ) (G ≫ vertexValueMap ψ) where
  fill_start := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) C.fill_start)
  fill_mark := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.fill_mark).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
    rw [V.baseMark_eq, V'.baseMark_eq, baseData_map hσ]
    exact map_rectValue_eq hV _ _ _ _ _
  fill_base := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.fill_base).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    rw [baseLoop, baseLoop, baseData_map hσ]
    exact map_headPath hV _ _ _ _ _
  fill_end := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.fill_end).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    rw [baseLoop, baseLoop, baseData_map hσ]
    exact map_headPath hV _ _ _ _ _
  values_start := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.values_start).trans ?_)
    exact imageValues hV hσ γ _ _ _ _

include hV hσ in
/-- **The reading of the image filler** is the image of the reading. -/
theorem IsCircleFiller.reading_map (C : V.IsCircleFiller γ w₀ B G) :
    C.reading ≫ ((HigherCat.Bridge.pinnedMap (stepSpaceMap ψ)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      (C.map hV hσ).reading := by
  refine pinFamily_pinnedMap (stepSpaceMap ψ) C.vertices (C.map hV hσ).vertices ?_ (fun v ↦ ?_)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact imageValues hV hσ γ _ _ _ _
  · change mapPoint (stepSpaceMap ψ) _ = V'.vertexMark (baseData (γ ≫ σ) w₀) _ _
    rw [baseData_map hσ]
    exact map_rectValue_eq hV _ _ _ _ _
  · exact Category.assoc _ _ _
  · change (fst _ _ ≫ V.headPath (baseData γ w₀) secondVertex _ _ _) ≫ _ =
      fst _ _ ≫ V'.headPath (baseData (γ ≫ σ) w₀) secondVertex _ _ _
    rw [baseData_map hσ, Category.assoc]
    exact congrArg (_ ≫ ·) (map_headPath hV _ _ _ _ _)

section Slide

variable {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((stepSpace Y').obj a)}
  {hc' : ∀ b, IsSegalSpace (stepSpace Y' ⋙ (evaluation _ _).obj b)}
  {P : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
  {P' : RectanglePath (endsDomain Z m' (totalPoint Z m' z')) ⦋1⦌}
  {hfix : P.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _))}
  {hfix' : P'.path secondVertex secondVertex (isBelow_self _) =
    SSet.const ((P'.at_ 0).point secondVertex secondVertex (isBelow_self _))}
  {S : V.SlidePins P} {S' : V'.SlidePins P'} {δ : Δ[1] ⟶ W}

include hV hσ in
/-- **The image of a circle**: slides read by one loop, through a filler and its image. -/
theorem map_circleLoop (C : V.IsCircleFiller γ w₀ B G) (hS : S.IsReadBy hfix (δ ≫ C.reading))
    (hS' : S'.IsReadBy hfix' (δ ≫ (C.map hV hσ).reading))
    {a o : MarkedBicat (isMarked_pinned hr hc)} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 1) 0 0 le_rfl).edge) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map₂
        (S.circleLoop hfix hi hi') = S'.circleLoop hfix' hj hj' := by
  obtain ⟨a₀, a₁, e⟩ := hS hi hi'
  obtain ⟨b₀, b₁, e'⟩ := hS' hj hj'
  rw [e, e']
  refine HoPoint.arrow_injective ?_
  change HoPoint.arrow ((isMarked_pinned hr hc).isPinned.mapCell
    (isMarked_pinned hr' hc').isPinned (HigherCat.Bridge.pinnedMap (stepSpaceMap ψ))
    rfl rfl (HoPoint.pathCell (p := fi.point) (q := fi.point) (δ ≫ C.reading) a₀ a₁)) = _
  refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
  rw [HoPoint.arrow_pathCell, HoPoint.arrow_pathCell, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathArrow_map, Category.assoc]
  exact congrArg (fun t ↦ (pathArrow (δ ≫ t)).map (constMap _)) (C.reading_map hV hσ)

variable {L L' K : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {g : L ⟶ surfaces Z m z} {χ : L ⟶ L}
  {g₀ : L' ⟶ L} {q : L ⟶ Canon.pathDiagram (values Y)} {g' : K ⟶ surfaces Z m' z'}
  {q' : K ⟶ Canon.pathDiagram (values Y')} {l : L.obj (op ⦋0⦌) ⟶ K.obj (op ⦋0⦌)}

include hV hσ in
/-- **The image of the circle of a slide.**  Where a map of lines of length zero commutes with
the surfaces and with the joins of their values, the circle of a slide read at its loop is
carried to the circle of a slide read at the image loop. -/
theorem map_circleLoop_of_readings [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    [SSet.KanComplex (((stepSpace Y') _⦋0⦌).obj (op ⦋0⦌))]
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = (χ ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hqι : g₀ ≫ q = (g₀ ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    (hl : g.app (op ⦋0⦌) ≫ σ = l ≫ g'.app (op ⦋0⦌))
    (hlq : vertexJoin q ≫ vertexValueMap ψ = l ▷ Δ[1] ≫ vertexJoin q')
    {x₀ : Δ[1] ⟶ L.obj (op ⦋0⦌)} (hends : pathEnd x₀ 1 = pathEnd x₀ 0)
    {η₀ : (L'.obj (op ⦋0⦌)) _⦋0⦌} (hη : pathEnd x₀ 0 = (g₀.app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    {v : (L.obj (op ⦋0⦌)) _⦋0⦌} (hv : x₀ ≫ χ.app (op ⦋0⦌) = SSet.const v)
    (hS : V.IsReadAt g q x₀ hfix S) (hS' : V'.IsReadAt g' q' (x₀ ≫ l) hfix' S')
    {a o : MarkedBicat (isMarked_pinned hr hc)} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := isMarked_pinned hr hc) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map fi).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (P'.at_ 1) 0 0 le_rfl).edge) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map₂
        (S.circleLoop hfix hi hi') = S'.circleLoop hfix' hj hj' := by
  let pt : Δ[0] ⟶ L.obj (op ⦋0⦌) := SSet.const v
  let u : pullback (χ.app (op ⦋0⦌)) pt ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _
  let d : Δ[1] ⟶ pullback (χ.app (op ⦋0⦌)) pt :=
    pullback.lift x₀ (SSet.stdSimplex.isTerminalObj₀.from _) (hv.trans (SSet.comp_const _ _).symm)
  have hd : d ≫ u = x₀ := pullback.lift_fst _ _ _
  have hloop : intervalVertex 1 ≫ d = intervalVertex 0 ≫ d := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, d, pullback.lift_fst]
    exact SSet.yonedaEquiv.injective hends
  have hld : ∀ j, pathEnd d j = pathEnd d 0 :=
    Fin.forall_fin_two.2 ⟨rfl, congrArg SSet.yonedaEquiv hloop⟩
  have hw : u.app (op ⦋0⦌) (pathEnd d 0) = pathEnd x₀ 0 := by rw [← hd]; rfl
  have hu : u ≫ χ.app (op ⦋0⦌) =
      SSet.const ((χ.app (op ⦋0⦌)).app (op ⦋0⦌) (u.app (op ⦋0⦌) (pathEnd d 0))) := by
    refine pullback.condition.trans ((SSet.comp_const _ _).trans (congrArg SSet.const ?_))
    rw [hw]
    exact ((congrArg (fun t => pathEnd t 0) hv).trans
      (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))).symm
  obtain ⟨G, C⟩ := V.exists_sliceFiller hq₀ hq₁ hqι u (hw.trans hη) hu
  refine map_circleLoop hV hσ C (hS u hd hld C) ?_ hi hi' hj hj'
  have hγ : (u ≫ g.app (op ⦋0⦌)) ≫ σ = (u ≫ l) ≫ g'.app (op ⦋0⦌) := by
    rw [Category.assoc, hl, ← Category.assoc]
  have hB : (u ▷ Δ[1] ≫ vertexJoin q) ≫ vertexValueMap ψ = (u ≫ l) ▷ Δ[1] ≫ vertexJoin q' := by
    rw [Category.assoc, hlq, comp_whiskerRight_assoc]
  have key : ∀ {γ' : pullback (χ.app (op ⦋0⦌)) pt ⟶ (surfaces Z m' z').obj (op ⦋0⦌)}
      {B' : pullback (χ.app (op ⦋0⦌)) pt ⊗ Δ[1] ⟶ ((stepSpace Y') _⦋0⦌).obj (op ⦋0⦌)},
      (u ≫ g.app (op ⦋0⦌)) ≫ σ = γ' → (u ▷ Δ[1] ≫ vertexJoin q) ≫ vertexValueMap ψ = B' →
      (∀ C' : V'.IsCircleFiller γ' (pathEnd d 0) B' (G ≫ vertexValueMap ψ),
        S'.IsReadBy hfix' (d ≫ C'.reading)) →
      S'.IsReadBy hfix' (d ≫ (C.map hV hσ).reading) := by
    rintro _ _ rfl rfl h
    exact h _
  refine @key _ _ hγ hB fun C' => ?_
  intro hW a o fi hi hi'
  exact hS' (u ≫ l) (by rw [← Category.assoc, hd]) hld C' hi hi'

end Slide

end FusionFieldTheory.CosliceTwo.SquareValues
