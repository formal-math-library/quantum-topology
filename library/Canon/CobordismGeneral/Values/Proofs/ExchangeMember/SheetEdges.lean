import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Sheets

/-!
# Edges of fibres from parts of a sheet

An admissible part of a sheet gives, besides a point at each parameter, one map from the singular
simplices of the parameters to the fibre over its objects, with the slides at the vertices.  This
map restricts to the points and commutes with the faces of the first two directions, so a path of
parameters gives an edge between two points, and faces of this edge are the edges of smaller
parts.

## Main definitions

* `CobordismGeneral.Exchange.parameterCylinder`: paths at all parameters at once.
* `CobordismGeneral.Exchange.Sheet.partMap`: the map of a part.
* `CobordismGeneral.Exchange.Sheet.pathEdge`: the edge of a path.

## Main results

* `CobordismGeneral.Exchange.Sheet.imageAt_pathEdge_eq_faceAt`: two faces of edges that are one
  part agree.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Canon
  Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Sites (squeezeTime squeezeTime_ends)
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-- A simplex of the interval and one of the parameters as one of their product. -/
def parameterCylinder (P : Type) [TopologicalSpace P] :
    (Δ[1] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of P) ⟶
      TopCat.toSSet.obj (TopCat.of (P × I)) where
  app L := ↾fun z ↦ ((TopCat.of (P × I)).toSSetObjEquiv L).symm
    (((TopCat.of P).toSSetObjEquiv L z.2).prodMk
      ((TopCat.of I).toSSetObjEquiv L ((parameterPath (ContinuousMap.id I)).app L z.1)))
  naturality L L' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have h : (parameterPath (ContinuousMap.id I)).app L' ((Δ[1] : SSet.{0}).map φ z.1) =
        (TopCat.toSSet.obj (TopCat.of I)).map φ ((parameterPath (ContinuousMap.id I)).app L z.1) :=
      congrArg (fun t ↦ t z.1) ((parameterPath (ContinuousMap.id I)).naturality φ)
    refine ((TopCat.of (P × I)).toSSetObjEquiv L').injective (ContinuousMap.ext fun s ↦ ?_)
    exact congrArg (fun t ↦ ((TopCat.of P).toSSetObjEquiv L'
      ((TopCat.toSSet.obj (TopCat.of P)).map φ z.2) s, (TopCat.of I).toSSetObjEquiv L' t s)) h

/-- The cylinder at a parameter is its path. -/
theorem whiskerLeft_parameterPoint_cylinder (p : P) :
    (Δ[1] ◁ parameterPoint p) ≫ parameterCylinder P =
      fst Δ[1] Δ[0] ≫ parameterPath (slideLine p) := by
  refine Eq.trans ?_ (congrArg (fst Δ[1] Δ[0] ≫ ·)
    (parameterPath_map (slideLine p) (ContinuousMap.id I)))
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine ((TopCat.of (P × I)).toSSetObjEquiv L).injective (ContinuousMap.ext fun s ↦ ?_)
  rfl

/-- The ends of the cylinder. -/
theorem incl_parameterCylinder (i : Fin 2) :
    pathSpace.incl (TopCat.toSSet.obj (TopCat.of P)) i ≫ parameterCylinder P =
      TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P (![0, 1] i)))) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine ((TopCat.of (P × I)).toSSetObjEquiv L).injective (ContinuousMap.ext fun s ↦ ?_)
  have h : intervalVertex i ≫ parameterPath (ContinuousMap.id I) =
      parameterPoint ((![0, 1] : Fin 2 → I) i) := by
    fin_cases i
    exacts [(intervalVertex_parameterPath _).1, (intervalVertex_parameterPath _).2]
  have h' := congrArg (fun t ↦ (TopCat.of I).toSSetObjEquiv L
    (t.app L ((SSet.stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj (TopCat.of P))).app L z)) s) h
  exact Prod.ext rfl h'

variable [T2Space P] {a b e : SimplexCategory} {Q : CriticalData (j + 2 + 1) → Prop}
  {Z : Local.Diagram (j + 3)} (y : (criticalSub Q).toDiagram ⟶ Z)

/-- Models with the same intervals, function, framing and label have the same values. -/
theorem planarValue_congr {D D' : MovingGrid P (levelLens j a b e)} {q q' : Coord 2 × P → ℝ}
    {B B' : C(P, FramingSpace (c + 2) (j + 3))}
    {tag tag' : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
    {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q)
    {h' : IsPlanarModel D' q' B'} (hQ' : HasPlanarCriticalPoints h' tag' Q)
    (eD : D = D') (eq : q = q') (eB : B = B') (et : tag = tag') :
    planarValue y h hQ = planarValue y h' hQ' := by
  subst eD eq eB et
  rfl

/-- Slides of the same intervals to the same object have the same values. -/
theorem slideValue_congr {D D' : MovingGrid P (levelLens j ⦋0⦌ b e)}
    {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
    {B : C(P, FramingSpace (c + 2) (j + 3))}
    {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} {v m M m' M' : ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (hs' : IsSlidable D' (targetGrid P D₀ b e) q c v m' M') (hD : D = D') :
    slideValue y hs B tag = slideValue y hs' B tag := by
  subst hD
  rfl

/-- The values of a slide read along a face are those of the slide of the face. -/
theorem planarValue_slide_reindex {D : MovingGrid P (levelLens j ⦋0⦌ b e)} {b' e' : SimplexCategory}
    {D' : MovingGrid P (levelLens j ⦋0⦌ b' e')}
    {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
    {B : C(P, FramingSpace (c + 2) (j + 3))}
    {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} {v m M m' M' : ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (hs' : IsSlidable D' (targetGrid P D₀ b' e') q c v m' M') (g : b' ⟶ b) (k : e' ⟶ e)
    (hD : D.reindex (levelFace j (𝟙 _) g k) = D')
    (hQ : HasPlanarCriticalPoints
      ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex (levelFace j (𝟙 _) g k))
        (slideTag tag) Q) :
    planarValue y ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
      (levelFace j (𝟙 _) g k)) hQ = slideValue y hs' B tag := by
  subst hD
  have h := slideValue_face y hs hs' (ContinuousMap.id P) g k (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hQ
  rw [← h]
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (TopCat.toSSet.map_id _).symm)

/-- At all parameters at once a slide ends at the object. -/
theorem toSSetMap_one_slideValue {D : MovingGrid P (levelLens j ⦋0⦌ b e)}
    {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
    {B : C(P, FramingSpace (c + 2) (j + 3))}
    {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} {v m M : ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))} {h : IsPlanarModel D₀ (fun _ ↦ v) B₀}
    (hQ : HasPlanarCriticalPoints h 0 Q) (hB : ∀ p, B p = B₀ PUnit.unit) :
    TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))) ≫ slideValue y hs B tag =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        objectValue (modelObject y h hQ) (op b) (op e) := by
  let t : C(P, PUnit.{1}) := ContinuousMap.const P PUnit.unit
  have hb : HasPlanarCriticalPoints ((h.reindex
      (levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _))).reindex
        (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0))) 0 Q :=
    HasPlanarCriticalPoints.reindex (HasPlanarCriticalPoints.reindex hQ _ _ _) _ _ _
  have ht : HasPlanarCriticalPoints (isPlanarModel_comap ((h.reindex
      (levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _))).reindex
        (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0))) t)
      ((0 : C(Coord (j + 3) × PUnit.{1}, Fin (j + 3) → Coord (j + 3))).comp
        ((ContinuousMap.id _).prodMap t)) Q := HasPlanarCriticalPoints.comap hb t
  let φ : C(P, P × I) := (ContinuousMap.id P).prodMk (ContinuousMap.const P 1)
  have e₁ := toSSetMap_planarValue y ht (hs.hasPlanarCriticalPoints B tag) φ
    (fun r x p ↦ (slideGrid_one _ _ r x p).1) (fun r x p ↦ (slideGrid_one _ _ r x p).2)
    (fun z p ↦ slideFunction_one q v z p) (fun p ↦ hB p)
    (fun u p ↦ by simp [φ, slideTag, (squeezeTime_ends 1).2])
  have e₂ := toSSetMap_planarValue y ht hb t (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [objectValue_modelObject y hQ b e hb, slideValue]
  refine e₁.trans (e₂.symm.trans ?_)
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    @Subsingleton.elim _ ((TopCat.of PUnit.{1}).toSSetObjEquiv L).subsingleton _ _)

namespace Sheet

variable {ι : Type} {O : ObjectModels j c Q ι} {A G E : ℕ} {S : Sheet O P A G E}
  {a a' b b' e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
  (h : S.IsPiece f g k) {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
  (hmk : ∀ i, O.object y (S.word (f.toOrderHom i)) = mk i)

/-- The paths to the objects at all parameters. -/
abbrev slideFamily : TopCat.toSSet.obj (TopCat.of P) ⟶ (vertexPower.obj (op ⦋a⦌)).obj
    (pathSpace ((((diagramTriple (lastThree j ⋙ Z)) _⦋0⦌) _⦋b⦌) _⦋e⦌)) :=
  vertexPower.lift (op ⦋a⦌) fun v ↦ MonoidalClosed.curry
    (parameterCylinder P ≫ slideValue y (h.slidable_slice v) S.framing S.tag)

/-- The components of the paths of the slides. -/
theorem slideFamily_map_π (v : Fin (a + 1)) :
    (slideFamily y h ≫ vertexPower.toPathSpace _ _) ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) =
      MonoidalClosed.curry
        (parameterCylinder P ≫ slideValue y (h.slidable_slice v) S.framing S.tag) := by
  rw [Category.assoc, vertexPower.toPathSpace_map_π]
  exact vertexPower.lift_π _ _

/-- The ends of the paths of the slides. -/
theorem slideFamily_ev (i : Fin 2) (v : Fin (a + 1)) :
    ((slideFamily y h ≫ vertexPower.toPathSpace _ _) ≫ pathSpace.ev _ i) ≫
        vertexPower.π (op ⦋a⦌) _ v =
      TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P (![0, 1] i)))) ≫
        slideValue y (h.slidable_slice v) S.framing S.tag := by
  rw [Category.assoc, Category.assoc, ← pathSpace.map_ev, vertexPower.toPathSpace_map_π_assoc,
    ← Category.assoc, slideFamily]
  rw [vertexPower.lift_π, pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
  rw [← Category.assoc, incl_parameterCylinder]

/-- The paths of the slides start at the slices. -/
theorem slide_start (v : Fin (a + 1)) :
    TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) ≫
        slideValue y (h.slidable_slice v) S.framing S.tag =
      planarValue y h.isModel h.hasCritical ≫
        vertexValue (a := op ⦋a⦌) v (op ⦋b⦌) (op ⦋e⦌) := by
  have hv : HasPlanarCriticalPoints (h.isModel.reindex
      (levelFace j (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 _) (𝟙 _))) S.tag Q :=
    HasPlanarCriticalPoints.reindex h.hasCritical _ _ _
  refine Eq.trans ?_ (planarValue_fst y h.hasCritical _ hv).symm
  exact toSSetMap_planarValue y hv ((h.slidable_slice v).hasPlanarCriticalPoints _ S.tag) _
    (fun r x p ↦ (slideGrid_zero _ _ r x p).1) (fun r x p ↦ (slideGrid_zero _ _ r x p).2)
    (fun z p ↦ slideFunction_zero _ _ z p) (fun _ ↦ rfl)
    (fun u p ↦ by simp [slideTag, (squeezeTime_ends 1).1])

include hmk in
/-- The paths of the slides end at the objects. -/
theorem slide_finish (v : Fin (a + 1)) :
    TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))) ≫
        slideValue y (h.slidable_slice v) S.framing S.tag =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ objectValue (mk v) (op ⦋b⦌) (op ⦋e⦌) :=
  (toSSetMap_one_slideValue y (h.slidable_slice v) (O.hasCritical (S.word (f.toOrderHom v)))
    S.framing_eq).trans (congrArg (fun o ↦ SSet.stdSimplex.isTerminalObj₀.from _ ≫
      objectValue o (op ⦋b⦌) (op ⦋e⦌)) (hmk v))

/-- **The map of the singular simplices of the parameters to the fibre** given by a part. -/
def partMap : TopCat.toSSet.obj (TopCat.of P) ⟶
    (((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj ⟨a, mk⟩) _⦋b⦌) _⦋e⦌ :=
  hoPullback.mk (planarValue y h.isModel h.hasCritical) (SSet.stdSimplex.isTerminalObj₀.from _)
    (slideFamily y h ≫ vertexPower.toPathSpace _ _)
    (vertexPower.hom_ext fun v ↦ by
      refine Eq.trans ?_ ((slideFamily_ev y h 0 v).trans (slide_start y h v)).symm
      exact (Category.assoc _ _ _).trans
        (congrArg (planarValue y h.isModel h.hasCritical ≫ ·) (vertexPower.lift_π _ _)))
    (vertexPower.hom_ext fun v ↦ by
      refine Eq.trans ?_ ((slideFamily_ev y h 1 v).trans (slide_finish y h hmk v)).symm
      exact (Category.assoc _ _ _).trans
        (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
          (pointRows_chainPoint_π (⟨a, mk⟩ : ChainShape (Objects _)) (op ⦋b⦌) (op ⦋e⦌) v)))

/-- The map of a part restricts to its points. -/
theorem parameterPoint_partMap (p : P) :
    parameterPoint p ≫ partMap y h hmk = (paths y h p hmk).point := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans (paths y h p hmk).point_fst.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _)).trans
      (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm))
    refine pathSpace_power_hom_ext fun v ↦ ?_
    rw [Category.assoc, Category.assoc, vertexPower.toPathSpace_map_π, vertexPower.lift_π,
      pathSpace.ofHom_map, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
      whiskerLeft_parameterPoint_cylinder, Category.assoc]
    rw [vertexPower.lift_π]
    rfl

/-- The map of a part commutes with faces in the first direction. -/
theorem partMap_map {mk' : Fin (a' + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (θ : (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) ⟶ ⟨a', mk'⟩)
    (h' : S.IsPiece (ChainShape.Hom.index θ ≫ f) g k)
    (hmk' : ∀ i, O.object y (S.word ((ChainShape.Hom.index θ ≫ f).toOrderHom i)) = mk' i) :
    partMap y h hmk ≫
        (((chainFibre (diagramTriple (lastThree j ⋙ Z))).map θ).app (op ⦋b⦌)).app (op ⦋e⦌) =
      partMap y h' hmk' := by
  have h₁ := congrArg
    (fun t : (diagramTriple (lastThree j ⋙ Z)).obj (op ⦋a⦌) ⟶
        objectPower (diagramTriple (lastThree j ⋙ Z)) (op ⦋a'⦌) =>
      (t.app (op ⦋b⦌)).app (op ⦋e⦌))
    (objectLeg_naturality (W := diagramTriple (lastThree j ⋙ Z)) (ChainShape.Hom.index θ).op)
  have h₂ := congrArg
    (fun t : terminalRows ⟶ objectPower (diagramTriple (lastThree j ⋙ Z)) (op ⦋a'⦌) =>
      (t.app (op ⦋b⦌)).app (op ⦋e⦌))
    (pointRows_chainPoint θ)
  have hD : S.part (ChainShape.Hom.index θ ≫ f) g k =
      (S.part f g k).reindex (levelFace j (ChainShape.Hom.index θ) (𝟙 _) (𝟙 _)) := by
    rw [S.part_reindex, Category.id_comp, Category.id_comp]
  have hQ : HasPlanarCriticalPoints (h.isModel.reindex
      (levelFace j (ChainShape.Hom.index θ) (𝟙 _) (𝟙 _))) S.tag Q :=
    HasPlanarCriticalPoints.reindex h.hasCritical _ _ _
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partMap y h hmk ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_fst _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm)
    exact (planarValue_fst y h.hasCritical _ hQ).trans
      (planarValue_congr y hQ h'.hasCritical hD.symm rfl rfl rfl)
  · refine (Category.assoc _ _ _).trans ((congrArg (partMap y h hmk ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_power_hom_ext fun u ↦ ?_
    rw [Category.assoc, ← Functor.map_comp]
    let Y : SSet.{0} := (((diagramTriple (lastThree j ⋙ Z)) _⦋0⦌) _⦋b⦌) _⦋e⦌
    have eπ : (vertexPower.map (ChainShape.Hom.index θ).op).app Y ≫
          vertexPower.π (op ⦋a'⦌) Y u =
        vertexPower.π (op ⦋a⦌) Y ((ChainShape.Hom.index θ).toOrderHom u) :=
      SSet.hom_ext fun _ ↦ rfl
    refine (congrArg (fun t ↦ (slideFamily y h ≫ vertexPower.toPathSpace _ _) ≫
      (ihom Δ[1]).map t) eπ).trans ?_
    rw [slideFamily_map_π y h ((ChainShape.Hom.index θ).toOrderHom u)]
    refine Eq.trans ?_ (slideFamily_map_π y h' u).symm
    refine congrArg (fun t ↦ MonoidalClosed.curry (parameterCylinder P ≫ t)) ?_
    refine slideValue_congr y (h.slidable_slice ((ChainShape.Hom.index θ).toOrderHom u))
      (h'.slidable_slice u) ?_
    simp only [sliceGrid, S.part_reindex, ← Category.assoc, SimplexCategory.const_comp,
      Category.id_comp]

/-- The map of a part commutes with faces in the middle direction. -/
theorem partMap_face (θ : ⦋b'⦌ ⟶ ⦋b⦌) (h' : S.IsPiece f (θ ≫ g) k) :
    partMap y h hmk ≫ (((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj ⟨a, mk⟩).map
        θ.op).app (op ⦋e⦌) =
      partMap y h' hmk := by
  have h₁ := congrArg (fun t => t.app (op ⦋e⦌))
    ((objectLeg (diagramTriple (lastThree j ⋙ Z)) (op ⦋a⦌)).naturality θ.op).symm
  have h₂ := congrArg (fun t => t.app (op ⦋e⦌)) ((pointRows (chainPoint
    (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))))).naturality θ.op).symm
  have hQ : HasPlanarCriticalPoints (h.isModel.reindex
      (levelFace j (𝟙 _) θ (𝟙 _))) S.tag Q :=
    HasPlanarCriticalPoints.reindex h.hasCritical _ _ _
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partMap y h hmk ≫ ·)
      (hoPullback.map_fst _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_fst _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm)
    refine (planarValue_snd y h.hasCritical _ hQ).trans
      (planarValue_congr y hQ h'.hasCritical ?_ rfl rfl rfl)
    rw [S.part_reindex, Category.id_comp, Category.id_comp]
  · refine (Category.assoc _ _ _).trans ((congrArg (partMap y h hmk ≫ ·)
      (hoPullback.map_path _ _ _ h₁ h₂)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (hoPullback.mk_path _ _ _ _ _))).trans (Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm)
    refine pathSpace_power_hom_ext fun u ↦ ?_
    rw [Category.assoc, ← Functor.map_comp]
    refine (congrArg (fun t ↦ (slideFamily y h ≫ vertexPower.toPathSpace _ _) ≫
      (ihom Δ[1]).map t) (vertexPower.map_π _ _)).trans
        (Eq.trans ?_ (slideFamily_map_π y h' u).symm)
    rw [Functor.map_comp, ← Category.assoc]
    refine ((congrArg (· ≫ _) (slideFamily_map_π y h u)).trans
      (MonoidalClosed.curry_natural_right _ _).symm).trans ?_
    rw [Category.assoc]
    refine congrArg (fun t ↦ MonoidalClosed.curry (parameterCylinder P ≫ t)) ?_
    have hs : HasPlanarCriticalPoints
        (((h.slidable_slice u).isPlanarModel (S.framing.comp ContinuousMap.fst)).reindex
          (levelFace j (𝟙 _) θ (𝟙 _))) (slideTag S.tag) Q :=
      HasPlanarCriticalPoints.reindex ((h.slidable_slice u).hasPlanarCriticalPoints _ _) _ _ _
    refine (planarValue_snd y _ θ hs).trans
      (planarValue_slide_reindex y (h.slidable_slice u) (h'.slidable_slice u) θ (𝟙 _) ?_ hs)
    simp only [sliceGrid, S.part_reindex, Category.id_comp]

/-- **A path of parameters gives an edge of the fibre.** -/
def pathEdge (γ : C(I, P)) : SSet.Edge (point y h (γ 0) hmk) (point y h (γ 1) hmk) :=
  SSet.Edge.mk (SSet.yonedaEquiv (parameterPath γ ≫ partMap y h hmk))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, point, ← parameterPoint_partMap,
        ← (intervalVertex_parameterPath γ).1, Category.assoc]
      exact congrArg (fun t ↦ SSet.yonedaEquiv (t ≫ _)) SSet.stdSimplex.δ_one_eq_const)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, point, ← parameterPoint_partMap,
        ← (intervalVertex_parameterPath γ).2, Category.assoc]
      exact congrArg (fun t ↦ SSet.yonedaEquiv (t ≫ _)) SSet.stdSimplex.δ_zero_eq_const)

/-- **Two edges agree on a common face**: one read along a map of sequences, the other along an
operator of the middle direction. -/
theorem imageAt_pathEdge_eq_faceAt {a₁ : ℕ} {f₁ : ⦋a₁⦌ ⟶ ⦋A⦌}
    {mk₁ : Fin (a₁ + 1) → Objects (diagramTriple (lastThree j ⋙ Z))} {g₁ : ⦋b'⦌ ⟶ ⦋G⦌}
    (h₁ : S.IsPiece f₁ g₁ k) (hmk₁ : ∀ i, O.object y (S.word (f₁.toOrderHom i)) = mk₁ i)
    (θ : (⟨a₁, mk₁⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))) ⟶ ⟨a, mk⟩)
    (β : ⦋b'⦌ ⟶ ⦋b⦌) (hf : ChainShape.Hom.index θ ≫ f₁ = f) (hg : β ≫ g = g₁) (γ : C(I, P)) :
    imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map θ) (pathEdge y h₁ hmk₁ γ).edge =
      faceAt β (pathEdge y h hmk γ).edge := by
  subst hf hg
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
  refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm))
  exact congrArg (parameterPath γ ≫ ·) ((partMap_map y h₁ hmk₁ θ
    (by simpa only [Category.id_comp] using h₁.comp (ChainShape.Hom.index θ) (𝟙 _) (𝟙 _))
    hmk).trans (partMap_face y h hmk β _).symm)

end Sheet

end CobordismGeneral.Exchange
