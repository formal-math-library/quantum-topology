import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.VertexSlices
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.PlanarPoints
import Canon.CobordismProgram.Host.Proofs.LevelModels

/-!
# Paths from the slices of a member to objects, in a host

At a vertex of the first direction the slice of a planar model avoids the window of the last
intervals, so it slides to the intervals of a model over a point with a constant value. The slide is
a family over the parameters times an interval, whose singular simplices are contractible when the
parameters are: its values give coherent paths from the values of the slice to the degenerate points
on the object of that model. This is shown here in the classes of a host, for models level in the
last coordinate.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Canon
  Canon.Bordism HigherCat HigherCat.Bridge HomotopicalAlgebra

open SSet.modelCategoryQuillen

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Sites (squeezeTime squeezeTime_ends)

open CobordismGeneral.Values (lastThree)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {b b' e e' : SimplexCategory}

variable {D : MovingGrid P (levelLens j ⦋0⦌ b e)}
  {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} [IsLevelModel B tag]
  {v m M : ℝ} {Q : ℕ} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- A slide has no critical points. -/
theorem IsSlidable.hasPlanarCriticalPoints (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) [hl : IsLevelModel B tag] :
    HasPlanarCriticalPoints (hs.isPlanarModel (B.comp ContinuousMap.fst)) (slideTag tag) Q :=
  fun g ↦ isPlanarMember_of_level _ (fun p ↦ hl.framing p.1)
    (IsLevelLabel.of_smul (tag := tag.comp ((ContinuousMap.id _).prodMap ContinuousMap.fst))
      (fun u p ↦ hl.label u p.1) (fun p ↦ 1 - (squeezeTime 1 p.2 : ℝ)) fun _ _ ↦ rfl) g
    ((hs.isPlanarModel _).hasCriticalPointsIn (slideTag tag).continuous.continuousOn g
      fun _ p _ _ _ hz hl _ _ _ _ _ ↦ absurd hl (hs.notMem_lastSpan p hz))

/-- **The values of a slide.** -/
def slideValue (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) [IsLevelModel B tag] :
    TopCat.toSSet.obj (TopCat.of (P × I)) ⟶
      (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).obj (op e) :=
  planarValue y (hs.isPlanarModel (B.comp ContinuousMap.fst)) (IsSlidable.hasPlanarCriticalPoints hs
      B tag)

/-- **The path from the value of a slice to an object.** -/
def slidePath (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (B : C(P, FramingSpace (c + 2) (j + 3)))
    (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) [IsLevelModel B tag] (p : P) :
    (Δ[1] : SSet.{0}) ⟶
      (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).obj (op e) :=
  parameterPath (slideLine p) ≫ slideValue y hs B tag

/-- A slide starts at the slice. -/
theorem intervalVertex_zero_slidePath (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {h : IsPlanarModel D q B} (hQ : HasPlanarCriticalPoints h tag Q) (p : P) :
    intervalVertex 0 ≫ slidePath y hs B tag p = parameterPoint p ≫ planarValue y h hQ := by
  rw [slidePath, slideValue, ← Category.assoc, (intervalVertex_parameterPath _).1,
    ← toSSetMap_planarValue y hQ (IsSlidable.hasPlanarCriticalPoints hs B tag)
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
      (IsSlidable.hasPlanarCriticalPoints hs B tag) (ContinuousMap.const PUnit (p, 1))
      (fun r x _ ↦ (slideGrid_one D _ r x p).1) (fun r x _ ↦ (slideGrid_one D _ r x p).2)
      (fun z _ ↦ slideFunction_one q v z p) (fun _ ↦ hB)
      (fun u _ ↦ by simp [slideTag, (squeezeTime_ends 1).2]),
    ← Category.assoc, parameterPoint_map]
  rfl

variable {D' : MovingGrid P' (levelLens j ⦋0⦌ b' e')} {q' : Coord 2 × P' → ℝ}

omit [IsLevelModel B tag] in
/-- Slides agreeing along a map of parameters and faces have the same values. -/
theorem slideValue_face (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {m' M' : ℝ} (hs' : IsSlidable D' (targetGrid P' D₀ b' e') q' c v m' M')
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} [IsLevelModel B' tag']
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
  refine toSSetMap_planarValue y (IsSlidable.hasPlanarCriticalPoints hs' B' tag') hQ _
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
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} [IsLevelModel B' tag'] (φ : C(P',
        P)) (g : b' ⟶ b)
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    slidePath y hs B tag (φ p) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).map g.op).app (op e) =
      slidePath y hs' B' tag' p := by
  have hQ : HasPlanarCriticalPoints ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
      (levelFace j (𝟙 _) g (𝟙 e))) (slideTag tag) Q :=
    HasPlanarCriticalPoints.reindex (IsSlidable.hasPlanarCriticalPoints hs B tag) (𝟙 ⦋0⦌) g (𝟙 e)
  rw [slidePath, Category.assoc, slideValue, planarValue_snd y _ g hQ, slidePath,
    ← slideValue_face y hs hs' φ g (𝟙 e) hlo hhi hq hB htag hQ, ← Category.assoc,
    parameterPath_map]
  rfl

/-- **Paths to objects commute with the last direction.** -/
theorem slidePath_last {D' : MovingGrid P' (levelLens j ⦋0⦌ b e')} {q' : Coord 2 × P' → ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    {m' M' : ℝ} (hs' : IsSlidable D' (targetGrid P' D₀ b e') q' c v m' M')
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} [IsLevelModel B' tag'] (φ : C(P',
        P)) (k : e' ⟶ e)
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    slidePath y hs B tag (φ p) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋0⦌)).obj (op b)).map k.op =
      slidePath y hs' B' tag' p := by
  have hQ : HasPlanarCriticalPoints ((hs.isPlanarModel (B.comp ContinuousMap.fst)).reindex
      (levelFace j (𝟙 _) (𝟙 b) k)) (slideTag tag) Q :=
    HasPlanarCriticalPoints.reindex (IsSlidable.hasPlanarCriticalPoints hs B tag) (𝟙 ⦋0⦌) (𝟙 b) k
  rw [slidePath, Category.assoc, slideValue, planarValue_last y _ k hQ, slidePath,
    ← slideValue_face y hs hs' φ (𝟙 b) k hlo hhi hq hB htag hQ, ← Category.assoc,
    parameterPath_map]
  rfl

end CobordismProgram.Host
