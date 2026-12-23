import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Coherent
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SliceMix
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Cover

/-!
# Paths from the slices of a member to objects

At a vertex of the first direction the slice of a planar model avoids the window of the last
intervals, so it slides to the intervals of a model over a point with a constant value.  The slide
is a family over the parameters times an interval, whose singular simplices are contractible when
the parameters are: its values give coherent paths from the values of the slice to the degenerate
points on the object of that model.

## Main definitions

* `CobordismGeneral.Exchange.targetGrid`: the intervals of the object at a level.
* `CobordismGeneral.Exchange.slideValue`, `slidePath`: the values of a slide and its paths.

## Main results

* `CobordismGeneral.Exchange.rlp_toUnit_toSSet`: the contractible spaces.
* `CobordismGeneral.Exchange.intervalVertex_zero_slidePath`, `intervalVertex_one_slidePath`: ends.
* `CobordismGeneral.Exchange.slidePath_snd`, `slidePath_last`: naturality.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Canon
  Canon.Bordism HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Sites (squeezeTime squeezeTime_ends)
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

/-- **The singular simplices of a contractible space have all fillers.** -/
theorem rlp_toUnit_toSSet (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (toUnit (TopCat.toSSet.obj (TopCat.of X))) := by
  let e : ContinuousMap.HomotopyEquiv X PUnit := (ContractibleSpace.hequiv X PUnit).some
  have h₁ : Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom e.toFun)) :=
    Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of X) (Y := TopCat.of PUnit) e
  have : ∀ l, IsIso ((toUnit (TopCat.toSSet.obj (TopCat.of PUnit))).app l) := fun l ↦
    (isIso_iff_bijective _).2
      ⟨fun f g _ ↦ ((TopCat.of PUnit).toSSetObjEquiv l).injective
        (ContinuousMap.ext fun _ ↦ rfl),
      fun y ↦ ⟨((TopCat.of PUnit).toSSetObjEquiv l).symm (ContinuousMap.const _ PUnit.unit),
        @Subsingleton.elim PUnit _ _ y⟩⟩
  have : IsIso (toUnit (TopCat.toSSet.obj (TopCat.of PUnit))) := NatIso.isIso_of_isIso_app _
  have h₂ : Canon.IsWeakEquivalence (toUnit (TopCat.toSSet.obj (TopCat.of X))) :=
    (congrArg Canon.IsWeakEquivalence (toUnit_unique
      (TopCat.toSSet.map (TopCat.ofHom e.toFun) ≫ toUnit _) _)).mp
        (h₁.comp (Canon.IsWeakEquivalence.of_isIso _))
  have : Fibration (toUnit (TopCat.toSSet.obj (TopCat.of X))) :=
    (isFibrant_iff_of_isTerminal _ (CartesianMonoidalCategory.isTerminalTensorUnit)).1 inferInstance
  exact h₂.rlp_of_fibration

variable {j c : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {b b' e e' : SimplexCategory}

/-- **The intervals of an object at a level**: those of its model, repeated. -/
abbrev targetGrid (P : Type) [TopologicalSpace P]
    (D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)) (b e : SimplexCategory) :
    MovingGrid P (levelLens j ⦋0⦌ b e) :=
  (repeatedGrid D₀ b e).comap (ContinuousMap.const P PUnit.unit)

/-- The label of a slide: that of the slice, moving to zero. -/
def slideTag (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) :
    C(Coord (j + 3) × (P × I), Fin (j + 3) → Coord (j + 3)) :=
  ⟨fun z ↦ (1 - (squeezeTime 1 z.2.2 : ℝ)) • tag (z.1, z.2.1), by fun_prop⟩

/-- Faces of levels compose. -/
theorem levelFace_comp {a a' a'' b'' e'' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) (k : e' ⟶ e)
    (f' : a'' ⟶ a') (g' : b'' ⟶ b') (k' : e'' ⟶ e') (r : Fin (j + 3))
    (x : Fin (levelLens j a'' b'' e'' r + 1)) :
    levelFace j f g k r (levelFace j f' g' k' r x) =
      levelFace j (f' ≫ f) (g' ≫ g) (k' ≫ k) r x := by
  have h : tripleMap (f' ≫ f) (g' ≫ g) (k' ≫ k) = tripleMap f' g' k' ≫ tripleMap f g k := by
    funext i
    fin_cases i <;> rfl
  change _ = ((cubeVector j).map (tripleMap (f' ≫ f) (g' ≫ g) (k' ≫ k)) r).toOrderHom x
  rw [h, CategoryTheory.Functor.map_comp]
  rfl

/-- Faces of repeated intervals repeat the same intervals. -/
theorem repeatedGrid_face (D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)) (g : b' ⟶ b)
    (k : e' ⟶ e) (r : Fin (j + 3)) (x : Fin (levelLens j ⦋0⦌ b' e' r + 1)) :
    (repeatedGrid D₀ b e).lo r (levelFace j (𝟙 _) g k r x) PUnit.unit =
        (repeatedGrid D₀ b' e').lo r x PUnit.unit ∧
      (repeatedGrid D₀ b e).hi r (levelFace j (𝟙 _) g k r x) PUnit.unit =
        (repeatedGrid D₀ b' e').hi r x PUnit.unit := by
  have h : levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _) r
      (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0) r (levelFace j (𝟙 _) g k r x)) =
      levelFace j (𝟙 _) (SimplexCategory.const b' ⦋0⦌ 0) (𝟙 _) r
        (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e' ⦋0⦌ 0) r x) := by
    simp only [levelFace_comp, Category.id_comp, Category.comp_id,
      SimplexCategory.isTerminalZero.hom_ext (g ≫ SimplexCategory.const b ⦋0⦌ 0)
        (SimplexCategory.const b' ⦋0⦌ 0),
      SimplexCategory.isTerminalZero.hom_ext (k ≫ SimplexCategory.const e ⦋0⦌ 0)
        (SimplexCategory.const e' ⦋0⦌ 0)]
  exact ⟨congrArg (fun i ↦ D₀.lo r i PUnit.unit) h, congrArg (fun i ↦ D₀.hi r i PUnit.unit) h⟩

variable {D : MovingGrid P (levelLens j ⦋0⦌ b e)}
  {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))}
  {v m M : ℝ} {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- A slide has no critical points. -/
theorem IsSlidable.hasPlanarCriticalPoints (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) :
    HasPlanarCriticalPoints (hs.isPlanarModel (B.comp ContinuousMap.fst)) (slideTag tag) Q :=
  fun g ↦ (hs.isPlanarModel _).hasCriticalPointsIn (slideTag tag).continuous.continuousOn g
    fun _ p _ _ _ hz hl _ _ _ _ _ ↦ absurd hl (hs.notMem_lastSpan p hz)

/-- **The values of a slide.** -/
def slideValue (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) :
    TopCat.toSSet.obj (TopCat.of (P × I)) ⟶
      (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).obj (op e) :=
  planarValue y (hs.isPlanarModel (B.comp ContinuousMap.fst)) (hs.hasPlanarCriticalPoints B tag)

/-- The path of parameters of a slide at a parameter. -/
abbrev slideLine (p : P) : C(I, P × I) :=
  (ContinuousMap.const I p).prodMk (ContinuousMap.id I)

/-- **The path from the value of a slice to an object.** -/
def slidePath (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) (p : P) :
    (Δ[1] : SSet.{0}) ⟶
      (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).obj (op e) :=
  parameterPath (slideLine p) ≫ slideValue y hs B tag

/-- A slide starts at the slice. -/
theorem intervalVertex_zero_slidePath (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q) (p : P) :
    intervalVertex 0 ≫ slidePath y hs B tag p = parameterPoint p ≫ planarValue y h hQ := by
  rw [slidePath, slideValue, ← Category.assoc, (intervalVertex_parameterPath _).1,
    ← toSSetMap_planarValue y hQ (hs.hasPlanarCriticalPoints B tag)
      ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))
      (fun r x p ↦ (slideGrid_zero D _ r x p).1) (fun r x p ↦ (slideGrid_zero D _ r x p).2)
      (fun z p ↦ slideFunction_zero q v z p) (fun _ ↦ rfl)
      (fun u p ↦ by simp [slideTag, (squeezeTime_ends 1).1]),
    ← Category.assoc, parameterPoint_map]
  rfl

/-- A slide ends at the object. -/
theorem intervalVertex_one_slidePath (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))} {h : IsPlanarModel D₀ (fun _ ↦ v) B₀}
    (hQ : HasPlanarCriticalPoints h 0 Q) (p : P) (hB : B p = B₀ PUnit.unit) :
    intervalVertex 1 ≫ slidePath y hs B tag p =
      objectValue (modelObject y h hQ) (op b) (op e) := by
  rw [objectValue_modelObject y hQ b e
      (h' := (h.reindex _).reindex _)
      (HasPlanarCriticalPoints.reindex (HasPlanarCriticalPoints.reindex hQ _ _ _) _ _ _),
    slidePath, slideValue, ← Category.assoc, (intervalVertex_parameterPath _).2,
    ← toSSetMap_planarValue y
      (HasPlanarCriticalPoints.reindex (HasPlanarCriticalPoints.reindex hQ (𝟙 _) _ (𝟙 _))
      (𝟙 _) (𝟙 _) _)
      (hs.hasPlanarCriticalPoints B tag) (ContinuousMap.const PUnit (p, 1))
      (fun r x _ ↦ (slideGrid_one D _ r x p).1) (fun r x _ ↦ (slideGrid_one D _ r x p).2)
      (fun z _ ↦ slideFunction_one q v z p) (fun _ ↦ hB)
      (fun u _ ↦ by simp [slideTag, (squeezeTime_ends 1).2]),
    ← Category.assoc, parameterPoint_map]
  rfl

variable {D' : MovingGrid P' (levelLens j ⦋0⦌ b' e')} {q' : Coord 2 × P' → ℝ}

/-- Slides agreeing along a map of parameters and faces have the same values. -/
theorem slideValue_face (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {m' M' : ℝ} (hs' : IsSlidable D' (targetGrid P' D₀ b' e') q' c v m' M')
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))}
    (φ : C(P', P)) (g : b' ⟶ b) (k : e' ⟶ e)
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) g k r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) g k r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p))
    (hQ : HasPlanarCriticalPoints
      ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex (levelFace j (𝟙 _) g k))
        (slideTag tag) Q) :
    TopCat.toSSet.map (TopCat.ofHom (φ.prodMap (ContinuousMap.id I))) ≫
        planarValue y ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
          (levelFace j (𝟙 _) g k)) hQ =
      slideValue y hs' B' tag' := by
  refine toSSetMap_planarValue y (hs'.hasPlanarCriticalPoints B' tag') hQ _
    (fun r x p ↦ ?_) (fun r x p ↦ ?_) (fun z p ↦ ?_) (fun p ↦ hB p.1) fun u p ↦ ?_
  · change (1 - (squeezeTime 0 p.2 : ℝ)) * D.lo r _ (φ p.1) +
      (squeezeTime 0 p.2 : ℝ) * (repeatedGrid D₀ b e).lo r _ PUnit.unit = _
    rw [hlo r x p.1, (repeatedGrid_face D₀ g k r x).1]
    rfl
  · change (1 - (squeezeTime 0 p.2 : ℝ)) * D.hi r _ (φ p.1) +
      (squeezeTime 0 p.2 : ℝ) * (repeatedGrid D₀ b e).hi r _ PUnit.unit = _
    rw [hhi r x p.1, (repeatedGrid_face D₀ g k r x).2]
    rfl
  · simp [slideFunction, hq]
  · simp [slideTag, htag]

/-- **Paths to objects commute with the middle direction.** -/
theorem slidePath_snd {D' : MovingGrid P' (levelLens j ⦋0⦌ b' e)} {q' : Coord 2 × P' → ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {m' M' : ℝ} (hs' : IsSlidable D' (targetGrid P' D₀ b' e) q' c v m' M')
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} (φ : C(P', P)) (g : b' ⟶ b)
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    slidePath y hs B tag (φ p) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).map g.op).app (op e) =
      slidePath y hs' B' tag' p := by
  have hQ : HasPlanarCriticalPoints ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
      (levelFace j (𝟙 _) g (𝟙 e))) (slideTag tag) Q :=
    HasPlanarCriticalPoints.reindex (hs.hasPlanarCriticalPoints B tag) (𝟙 ⦋0⦌) g (𝟙 e)
  rw [slidePath, Category.assoc, slideValue, planarValue_snd y _ g hQ, slidePath,
    ← slideValue_face y hs hs' φ g (𝟙 e) hlo hhi hq hB htag hQ, ← Category.assoc,
    parameterPath_map]
  rfl

/-- **Paths to objects commute with the last direction.** -/
theorem slidePath_last {D' : MovingGrid P' (levelLens j ⦋0⦌ b e')} {q' : Coord 2 × P' → ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {m' M' : ℝ} (hs' : IsSlidable D' (targetGrid P' D₀ b e') q' c v m' M')
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} (φ : C(P', P)) (k : e' ⟶ e)
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    slidePath y hs B tag (φ p) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).map k.op =
      slidePath y hs' B' tag' p := by
  have hQ : HasPlanarCriticalPoints ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
      (levelFace j (𝟙 _) (𝟙 b) k)) (slideTag tag) Q :=
    HasPlanarCriticalPoints.reindex (hs.hasPlanarCriticalPoints B tag) (𝟙 ⦋0⦌) (𝟙 b) k
  rw [slidePath, Category.assoc, slideValue, planarValue_last y _ k hQ, slidePath,
    ← slideValue_face y hs hs' φ (𝟙 b) k hlo hhi hq hB htag hQ, ← Category.assoc,
    parameterPath_map]
  rfl

end CobordismGeneral.Exchange
