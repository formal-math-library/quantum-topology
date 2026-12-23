import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths

/-!
# The classes of the 1-morphisms of the pinned space

An edge of the pinned space between two marks is the same as a point of the space of arrows
between them in the column of edges: an arrow with paths from its ends.  So in a bisimplicial
Segal space with complete rows the isomorphism classes of 1-morphisms between two marks are the
morphisms of the homotopy category of that column, compatibly with composition.

## Main definitions and results

* `CobordismGeneral.Values.arrowPins`: the edges between two marks.
* `CobordismGeneral.Values.edgeClass`, `edgeClass_eq_iff`, `exists_edgeClass_eq`
* `CobordismGeneral.Values.edgeClass_comp`, `edgeClass_id`, `arrow_map_edgeClass`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {H H' : SimplicialObject (SimplicialObject SSet.{0})}

/-- The column of edges of a bisimplicial space (`DualPart.pinnedColumn Y` is that of `pinned Y`). -/
abbrev zeroColumn (H : SimplicialObject (SimplicialObject SSet.{0})) : SimplicialObject SSet.{0} :=
  H ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- Two marks as a family of marks. -/
abbrev pairMarks (x y : levelPoint H 0) :
    (Δ[0] : SSet.{0}) ⟶ (vertexPower.obj (op ⦋1⦌)).obj (discrete.obj (levelPoint H 0)) :=
  vertexPower.lift _ fun v => SSet.const (![x, y] v)

/-- Three marks as a family of marks. -/
abbrev tripleMarks (x y z : levelPoint H 0) :
    (Δ[0] : SSet.{0}) ⟶ (vertexPower.obj (op ⦋2⦌)).obj (discrete.obj (levelPoint H 0)) :=
  vertexPower.lift _ fun v => SSet.const (![x, y, z] v)

/-- A family of marks is a component. -/
theorem isComponentInclusion_marks {n : ℕ} {S : Type} (g : Fin (n + 1) → S) :
    IsComponentInclusion (vertexPower.lift (op ⦋n⦌) fun v =>
      (SSet.const (g v) : (Δ[0] : SSet.{0}) ⟶ discrete.obj S)) := by
  refine ⟨fun l x y _ => (SSet.stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _),
    ?_⟩
  rintro m s v ⟨x, hx⟩
  exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0), hx⟩

/-- A pair as a family on the vertices of an edge. -/
abbrev pairPower (A : SSet.{0}) : A ⊗ A ⟶ (vertexPower.obj (op ⦋1⦌)).obj A :=
  vertexPower.lift _ fun v => ![fst A A, snd A A] v

/-- A triple as a family on the vertices of a triangle. -/
abbrev triplePower (A : SSet.{0}) : A ⊗ (A ⊗ A) ⟶ (vertexPower.obj (op ⦋2⦌)).obj A :=
  vertexPower.lift _ fun v => ![fst A _, snd A _ ≫ fst A A, snd A _ ≫ snd A A] v

instance (A : SSet.{0}) : IsIso (pairPower A) :=
  ⟨lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2)), rfl,
    vertexPower.hom_ext fun v => match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl⟩

instance (A : SSet.{0}) : IsIso (triplePower A) :=
  ⟨lift (vertexPower.π (op ⦋2⦌) A (0 : Fin 3))
      (lift (vertexPower.π (op ⦋2⦌) A (1 : Fin 3)) (vertexPower.π (op ⦋2⦌) A (2 : Fin 3))), rfl,
    vertexPower.hom_ext fun v => match v with
      | (0 : Fin 3) => rfl
      | (1 : Fin 3) => rfl
      | (2 : Fin 3) => rfl⟩

/-- The vertices of an edge are its source and target. -/
theorem vertexLeg_one :
    (lift ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) ≫ pairPower _ =
      𝟙 ((H _⦋1⦌) _⦋0⦌) ≫ ((vertexLeg H).app (op ⦋1⦌)).app (op ⦋0⦌) :=
  vertexPower.hom_ext fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl

/-- The vertices of a triangle. -/
theorem vertexLeg_two :
    (lift ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        ((zeroColumn H).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))) ≫ triplePower _ =
      𝟙 ((H _⦋2⦌) _⦋0⦌) ≫ ((vertexLeg H).app (op ⦋2⦌)).app (op ⦋0⦌) :=
  vertexPower.hom_ext fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl

/-- Marks go to their points. -/
theorem markLeg_zero {n : ℕ} (g : Fin (n + 1) → levelPoint H 0) (v : Fin (n + 1)) :
    vertexPower.lift (op ⦋n⦌) (fun v => (SSet.const (g v) :
        (Δ[0] : SSet.{0}) ⟶ discrete.obj (levelPoint H 0))) ≫
      ((markLeg H).app (op ⦋n⦌)).app (op ⦋0⦌) ≫ vertexPower.π (op ⦋n⦌) _ v = SSet.const (g v) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (pointsMap_app_zero (H _⦋0⦌) (g v)))

/-- The points of two marks. -/
theorem pairMarks_markLeg (x y : levelPoint H 0) :
    (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ (H _⦋0⦌) _⦋0⦌ ⊗ (H _⦋0⦌) _⦋0⦌) ≫ pairPower _ =
      pairMarks x y ≫ ((markLeg H).app (op ⦋1⦌)).app (op ⦋0⦌) :=
  vertexPower.hom_ext fun v => match v with
    | (0 : Fin 2) => (markLeg_zero ![x, y] 0).symm
    | (1 : Fin 2) => (markLeg_zero ![x, y] 1).symm

/-- The points of three marks. -/
theorem tripleMarks_markLeg (x y z : levelPoint H 0) :
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
        Δ[0] ⟶ (H _⦋0⦌) _⦋0⦌ ⊗ ((H _⦋0⦌) _⦋0⦌ ⊗ (H _⦋0⦌) _⦋0⦌)) ≫ triplePower _ =
      tripleMarks x y z ≫ ((markLeg H).app (op ⦋2⦌)).app (op ⦋0⦌) :=
  vertexPower.hom_ext fun v => match v with
    | (0 : Fin 3) => (markLeg_zero ![x, y, z] 0).symm
    | (1 : Fin 3) => (markLeg_zero ![x, y, z] 1).symm
    | (2 : Fin 3) => (markLeg_zero ![x, y, z] 2).symm

/-- The space of arrows between two points as edges of the pinned space. -/
def arrowPins (x y : levelPoint H 0) :
    mapSpace (zeroColumn H) x y ⟶ ((pinned H) _⦋1⦌) _⦋0⦌ :=
  hoPullback.map (𝟙 _) (pairMarks x y) (pairPower _) vertexLeg_one (pairMarks_markLeg x y)

/-- It is an inclusion of components. -/
theorem isComponentInclusion_arrowPins (x y : levelPoint H 0) :
    IsComponentInclusion (arrowPins x y) :=
  (IsComponentInclusion.of_isIso (𝟙 ((H _⦋1⦌) _⦋0⦌))).hoPullback_map
    (isComponentInclusion_marks ![x, y]) (.of_isIso (pairPower _)) vertexLeg_one
    (pairMarks_markLeg x y)

/-- The marks of these edges. -/
theorem marksOf_arrowPins {x y : levelPoint H 0} (t : (mapSpace (zeroColumn H) x y) _⦋0⦌) :
    marksOf ((arrowPins x y).app (op ⦋0⦌) t) = ![x, y] :=
  congrArg (fun k => k.app (op ⦋0⦌) t) (hoPullback.map_snd (𝟙 _) (pairMarks x y) (pairPower _)
    vertexLeg_one (pairMarks_markLeg x y))

/-- The edges with two marks are those of the space of arrows. -/
theorem exists_arrowPins_eq {x y : levelPoint H 0} (e : levelPoint (pinned H) 1)
    (he : marksOf e = ![x, y]) : ∃ t, (arrowPins x y).app (op ⦋0⦌) t = e := by
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (IsComponentInclusion.of_isIso (𝟙 ((H _⦋1⦌) _⦋0⦌))) (isComponentInclusion_marks ![x, y])
    (.of_isIso (pairPower _)) vertexLeg_one (pairMarks_markLeg x y) (SSet.yonedaEquiv.symm e)
    (fun t => ⟨_, rfl⟩) fun t => ⟨t, (((congrArg (fun k : Δ[0] ⟶ _ => k.app (op ⦋0⦌) t)
      (symm_comp_eq_const e (hoPullback.snd (((vertexLeg H).app (op ⦋1⦌)).app (op ⦋0⦌))
        (((markLeg H).app (op ⦋1⦌)).app (op ⦋0⦌))))).trans (const_app_vertex _ t)).trans
          he).symm⟩
  exact ⟨SSet.yonedaEquiv k, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))⟩

/-- The edges between two points are natural. -/
theorem mapSpace_map_arrowPins (φ : H ⟶ H') (x y : levelPoint H 0) :
    mapSpace.map (Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌))) x y ≫
        arrowPins (mapPoint φ x) (mapPoint φ y) =
      arrowPins x y ≫ ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  simp only [arrowPins, mapSpace.map, Bridge.pinnedMap, hoPullbackRows.map, hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _
    _ _ _ (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (markLeg_naturality φ))).symm)
  refine hoPullback.map_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
  · refine vertexPower.hom_ext (a := op ⦋1⦌) fun v => ?_
    match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  · refine vertexPower.hom_ext (a := op ⦋1⦌) fun v => ?_
    match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl

/-- The triangles over three points as triangles of the pinned space. -/
def trianglePins (x y z : levelPoint H 0) :
    compSpace (zeroColumn H) x y z ⟶ ((pinned H) _⦋2⦌) _⦋0⦌ :=
  hoPullback.map (𝟙 _) (tripleMarks x y z) (triplePower _) vertexLeg_two (tripleMarks_markLeg x y z)

/-- The edges of the triangles over three points. -/
theorem map_comp_arrowPins {x y z p q : levelPoint H 0} (θ : ⦋1⦌ ⟶ ⦋2⦌)
    (γ : (H _⦋0⦌) _⦋0⦌ ⊗ ((H _⦋0⦌) _⦋0⦌ ⊗ (H _⦋0⦌) _⦋0⦌) ⟶ (H _⦋0⦌) _⦋0⦌ ⊗ (H _⦋0⦌) _⦋0⦌) (h₁) (h₂)
    (hγ : triplePower _ ≫ (vertexPower.map θ.op).app _ = γ ≫ pairPower _)
    (hm : tripleMarks x y z ≫ (vertexPower.map θ.op).app _ = pairMarks p q) :
    hoPullback.map ((zeroColumn H).map θ.op) (𝟙 _) γ h₁ h₂ ≫ arrowPins p q =
      trianglePins x y z ≫ ((pinned H).map θ.op).app (op ⦋0⦌) := by
  simp only [arrowPins, trianglePins, Bridge.pinned, hoPullbackRows, hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans hm.symm) hγ.symm

/-- The marks of the edges of three marks. -/
theorem tripleMarks_face (θ : ⦋1⦌ ⟶ ⦋2⦌) {x y z p q : levelPoint H 0}
    (hp : ![x, y, z] (θ.toOrderHom 0) = p) (hq : ![x, y, z] (θ.toOrderHom 1) = q) :
    tripleMarks x y z ≫ (vertexPower.map θ.op).app _ = pairMarks p q :=
  vertexPower.hom_ext fun v => match v with
    | (0 : Fin 2) => congrArg SSet.const hp
    | (1 : Fin 2) => congrArg SSet.const hq

/-- The first side of a triangle over three points. -/
theorem first_comp_arrowPins (x y z : levelPoint H 0) :
    compSpace.first (zeroColumn H) x y z ≫ arrowPins x y =
      trianglePins x y z ≫ ((pinned H).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) :=
  map_comp_arrowPins (SimplexCategory.δ (2 : Fin 3)) _ _ _
    (vertexPower.hom_ext fun v => match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl)
    (tripleMarks_face _ rfl rfl)

/-- The second side of a triangle over three points. -/
theorem second_comp_arrowPins (x y z : levelPoint H 0) :
    compSpace.second (zeroColumn H) x y z ≫ arrowPins y z =
      trianglePins x y z ≫ ((pinned H).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) :=
  map_comp_arrowPins (SimplexCategory.δ (0 : Fin 3)) _ _ _
    (vertexPower.hom_ext fun v => match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl)
    (tripleMarks_face _ rfl rfl)

/-- The long side of a triangle over three points. -/
theorem composite_comp_arrowPins (x y z : levelPoint H 0) :
    compSpace.composite (zeroColumn H) x y z ≫ arrowPins x z =
      trianglePins x y z ≫ ((pinned H).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) :=
  map_comp_arrowPins (SimplexCategory.δ (1 : Fin 3)) _ _ _
    (vertexPower.hom_ext fun v => match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl)
    (tripleMarks_face _ rfl rfl)

variable (hr : ∀ m, IsSegalSpace (H.obj m))
  (hc : ∀ m, IsSegalSpace (H ⋙ (evaluation _ _).obj m))
  (hr' : ∀ m, IsSegalSpace (H'.obj m))
  (hc' : ∀ m, IsSegalSpace (H' ⋙ (evaluation _ _).obj m))

/-- The homotopy category of the column of edges. -/
abbrev edgeHoPoint (x : levelPoint H 0) : HoPoint (hc (op ⦋0⦌)) :=
  ⟨x⟩

variable {a b c : MarkedBicat (isMarked_pinned hr hc)}

/-- The morphism of a 1-morphism between two marks. -/
def edgeClass (f : a ⟶ b) : edgeHoPoint hc a.mark ⟶ edgeHoPoint hc b.mark :=
  SSet.π₀.mk (exists_arrowPins_eq f.edge (marksOf_edge hr hc f)).choose

/-- It is the class of any arrow giving the edge. -/
theorem edgeClass_eq_mk {f : a ⟶ b} {t : (mapSpace (zeroColumn H) a.mark b.mark) _⦋0⦌}
    (ht : (arrowPins a.mark b.mark).app (op ⦋0⦌) t = f.edge) : edgeClass hr hc f = SSet.π₀.mk t :=
  congrArg SSet.π₀.mk ((isComponentInclusion_arrowPins _ _).injective _
    ((exists_arrowPins_eq f.edge (marksOf_edge hr hc f)).choose_spec.trans ht.symm))

/-- Every morphism is that of a 1-morphism. -/
theorem exists_edgeClass_eq (u : edgeHoPoint hc a.mark ⟶ edgeHoPoint hc b.mark) :
    ∃ f : a ⟶ b, edgeClass hr hc f = u := by
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  have hm := marksOf_arrowPins t
  exact ⟨⟨(arrowPins a.mark b.mark).app (op ⦋0⦌) t,
    (marksOf_levelMap _ _ 0).trans (congrFun hm 0),
    (marksOf_levelMap _ _ 0).trans (congrFun hm 1)⟩, edgeClass_eq_mk hr hc rfl⟩

/-- **1-morphisms are isomorphic exactly when their morphisms are equal**, for complete rows. -/
theorem edgeClass_eq_iff (hcomp : ∀ m, IsCompleteSegalSpace (H.obj m)) {f g : a ⟶ b} :
    edgeClass hr hc f = edgeClass hr hc g ↔ Nonempty (f ≅ g) := by
  obtain ⟨s, hs⟩ := exists_arrowPins_eq f.edge (marksOf_edge hr hc f)
  obtain ⟨t, ht⟩ := exists_arrowPins_eq g.edge (marksOf_edge hr hc g)
  rw [edgeClass_eq_mk hr hc hs, edgeClass_eq_mk hr hc ht]
  let hP := isMarked_pinned hr hc
  refine ⟨fun e => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hP.isPinned.segal 1) (p := MarkedArr.point f)
      (q := MarkedArr.point g) ((congrArg SSet.π₀.mk hs.symm).trans
        ((π₀_mk_app_eq (arrowPins a.mark b.mark) e).trans (congrArg SSet.π₀.mk ht)))
    exact ⟨isoOfCell j⟩
  · let φ : MarkedArr.point f ⟶ MarkedArr.point g := i.hom
    have : IsIso φ := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
    have := (isSegalSpace_pinned_row (Y := H) hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
    obtain ⟨u, us, ut, -⟩ :=
      isPath_of_isIso (isCompleteSegalSpace_pinned_row (Y := H) hcomp (op ⦋1⦌)) φ
    obtain ⟨R, h₀, h₁, -⟩ := exists_pathArrow_eq u
    refine injective_mapπ₀_of_componentInclusion (isComponentInclusion_arrowPins _ _) ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hs, ht]
    have e := π₀_mk_intervalVertex_comp R 0 1
    rw [h₀, h₁, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, us, ut] at e
    exact e

/-- The morphism of a side of a triangle over three points. -/
theorem edgeClass_eq_face {x y z : levelPoint H 0} {K : (compSpace (zeroColumn H) x y z) _⦋0⦌}
    {t : levelPoint (pinned H) 2} (hK : (trianglePins x y z).app (op ⦋0⦌) K = t)
    {θ : ⦋1⦌ ⟶ ⦋2⦌} {P : compSpace (zeroColumn H) x y z ⟶ mapSpace (zeroColumn H) a.mark b.mark}
    (hP : P ≫ arrowPins a.mark b.mark =
      trianglePins x y z ≫ ((pinned H).map θ.op).app (op ⦋0⦌))
    {e : a ⟶ b} (he : e.edge = levelMap θ t) :
    edgeClass hr hc e = SSet.π₀.mk (P.app (op ⦋0⦌) K) :=
  edgeClass_eq_mk hr hc <| (congrArg (fun k => k.app (op ⦋0⦌) K) hP).trans
    ((congrArg (levelMap θ) hK).trans he.symm)

omit hr in
/-- A witness of a composite gives the composite morphism. -/
theorem composite_eq_of_point {x y z : levelPoint H 0}
    (K : (compSpace (zeroColumn H) x y z) _⦋0⦌) {u : edgeHoPoint hc x ⟶ edgeHoPoint hc y}
    {v : edgeHoPoint hc y ⟶ edgeHoPoint hc z} {w : edgeHoPoint hc x ⟶ edgeHoPoint hc z}
    (hu : SSet.π₀.mk ((compSpace.first (zeroColumn H) x y z).app (op ⦋0⦌) K) = u)
    (hv : SSet.π₀.mk ((compSpace.second (zeroColumn H) x y z).app (op ⦋0⦌) K) = v)
    (hw : SSet.π₀.mk ((compSpace.composite (zeroColumn H) x y z).app (op ⦋0⦌) K) = w) :
    u ≫ v = w :=
  HoPoint.composite_eq _ ⟨K, hu, hv, hw⟩

/-- **Composites go to composites.** -/
theorem edgeClass_comp (hcomp : ∀ m, IsCompleteSegalSpace (H.obj m)) (f : a ⟶ b) (g : b ⟶ c) :
    edgeClass hr hc (f ≫ g) = edgeClass hr hc f ≫ edgeClass hr hc g := by
  let hP := isMarked_pinned hr hc
  let t := filler f g
  have h₁ := markAt_eq_of_cell (h := hP) (by decide : (0 : Fin 3) ≤ 1) (fillerFirst f g).hom
  have h₂ := markAt_eq_of_cell (h := hP) (by decide : (1 : Fin 3) ≤ 2) (fillerSecond f g).hom
  have hm : marksOf t = ![a.mark, b.mark, c.mark] := funext fun v =>
    match v with
    | (0 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) t 0).symm.trans h₁.1
    | (1 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) t 0).symm.trans h₁.2
    | (2 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) t 0).symm.trans h₂.2
  obtain ⟨k, hk⟩ := IsComponentInclusion.exists_lift_hoPullback
    (IsComponentInclusion.of_isIso (𝟙 ((H _⦋2⦌) _⦋0⦌)))
    (isComponentInclusion_marks ![a.mark, b.mark, c.mark])
    (.of_isIso (triplePower _)) vertexLeg_two (tripleMarks_markLeg a.mark b.mark c.mark)
    (SSet.yonedaEquiv.symm t) (fun p => ⟨_, rfl⟩) fun p => ⟨p,
      (((congrArg (fun k : Δ[0] ⟶ _ => k.app (op ⦋0⦌) p)
      (symm_comp_eq_const t (hoPullback.snd (((vertexLeg H).app (op ⦋2⦌)).app (op ⦋0⦌))
        (((markLeg H).app (op ⦋2⦌)).app (op ⦋0⦌))))).trans (const_app_vertex _ p)).trans
          hm).symm⟩
  let K : (compSpace (zeroColumn H) a.mark b.mark c.mark) _⦋0⦌ := SSet.yonedaEquiv k
  have hK : (trianglePins a.mark b.mark c.mark).app (op ⦋0⦌) K = t :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hk).trans (Equiv.apply_symm_apply _ _))
  let f' : a ⟶ b := ⟨edgeOf (pinned H) t 0 1,
    (markOf_eq_of_cell (h := hP) (fillerFirst f g).hom).1.trans f.start_eq,
    (markOf_eq_of_cell (h := hP) (fillerFirst f g).hom).2.trans f.end_eq⟩
  let g' : b ⟶ c := ⟨edgeOf (pinned H) t 1 2,
    (markOf_eq_of_cell (h := hP) (fillerSecond f g).hom).1.trans g.start_eq,
    (markOf_eq_of_cell (h := hP) (fillerSecond f g).hom).2.trans g.end_eq⟩
  rw [← (edgeClass_eq_iff hr hc hcomp).2
      ⟨isoOfCell (f := f') (g := f) (fillerFirst f g)⟩,
    ← (edgeClass_eq_iff hr hc hcomp).2 ⟨isoOfCell (f := g') (g := g) (fillerSecond f g)⟩]
  refine (composite_eq_of_point hc K ?_ ?_ ?_).symm
  · exact (edgeClass_eq_face hr hc hK (first_comp_arrowPins a.mark b.mark c.mark)
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide))).symm
  · exact (edgeClass_eq_face hr hc hK (second_comp_arrowPins a.mark b.mark c.mark)
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide))).symm
  · exact (edgeClass_eq_face hr hc hK (composite_comp_arrowPins a.mark b.mark c.mark)
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ t) (by decide))).symm

/-- **Identities go to identities.** -/
theorem edgeClass_id (hcomp : ∀ m, IsCompleteSegalSpace (H.obj m))
    (a : MarkedBicat (isMarked_pinned hr hc)) :
    edgeClass hr hc (𝟙 a) = 𝟙 (edgeHoPoint hc a.mark) := by
  obtain ⟨f, hf⟩ := exists_edgeClass_eq hr hc (𝟙 (edgeHoPoint hc a.mark))
  have h := edgeClass_comp hr hc hcomp f (𝟙 a)
  rw [(edgeClass_eq_iff hr hc hcomp).2 ⟨Bicategory.rightUnitor f⟩, hf] at h
  simpa using h.symm

/-- **Naturality.** A map of bisimplicial spaces carries the morphism of a 1-morphism to that of
its image. -/
theorem arrow_map_edgeClass (φ : H ⟶ H') {a' b' : MarkedBicat (isMarked_pinned hr' hc')}
    (ha : mapPoint φ a.mark = a'.mark) (hb : mapPoint φ b.mark = b'.mark) (f : a ⟶ b)
    (f' : a' ⟶ b') (hf : mapPoint (Bridge.pinnedMap φ) f.edge = f'.edge) :
    (HoPoint.arrow (edgeClass hr hc f)).map
        (Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌))) =
      HoPoint.arrow (edgeClass hr' hc' f') := by
  obtain ⟨x'⟩ := a'
  obtain ⟨y'⟩ := b'
  subst ha hb
  let ψ := Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨t, ht⟩ := exists_arrowPins_eq f.edge (marksOf_edge hr hc f)
  rw [edgeClass_eq_mk hr hc ht,
    edgeClass_eq_mk hr' hc' (t := (mapSpace.map ψ a.mark b.mark).app (op ⦋0⦌) t) ?_]
  · rfl
  · refine Eq.trans ?_ (hf ▸ congrArg (mapPoint (Bridge.pinnedMap φ)) ht)
    exact congrArg (fun k => k.app (op ⦋0⦌) t) (mapSpace_map_arrowPins φ a.mark b.mark)

end CobordismGeneral.Values
