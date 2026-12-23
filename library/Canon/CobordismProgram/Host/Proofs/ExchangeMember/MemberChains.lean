import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberChains
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.MemberPaths

/-!
# Points of members along maps of sequences, in a host

A map of sequences of objects reads the intervals of the first direction of a planar member along
its choice of vertices. The point of the fibre of the member goes to the point of the face, with the
paths at the chosen vertices. This is shown here in the classes of a host, for models level in the
last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge

open CobordismLow CobordismGeneral.Generation

open CobordismGeneral.Values (lastThree)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {b e : SimplexCategory} {Q : ℕ}
  {Z : Local.Diagram (j + 3)} (y : (criticalSub Q).toDiagram ⟶ Z)

/-- Slides agreeing along a map of parameters give the same paths. -/
theorem slidePath_congr {D : MovingGrid P (levelLens j ⦋0⦌ b e)}
    {D' : MovingGrid P' (levelLens j ⦋0⦌ b e)}
    {D₀ : MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)} {q : Coord 2 × P → ℝ}
    {q' : Coord 2 × P' → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} [IsLevelModel B tag]
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} [IsLevelModel B' tag'] {v m M m' M'
        : ℝ}
    (hs : IsSlidable D (targetGrid P D₀ b e) q c v m M)
    (hs' : IsSlidable D' (targetGrid P' D₀ b e) q' c v m' M') (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r x (φ p) = D'.lo r x p) (hhi : ∀ r x p, D.hi r x (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    slidePath y hs B tag (φ p) = slidePath y hs' B' tag' p := by
  rw [slidePath, slidePath, slideValue, slideValue,
    ← toSSetMap_planarValue y (IsSlidable.hasPlanarCriticalPoints hs' B' tag')
      (IsSlidable.hasPlanarCriticalPoints hs B tag) (φ.prodMap (ContinuousMap.id I))
      (fun r x p ↦ ?_) (fun r x p ↦ ?_) (fun z p ↦ ?_) (fun p ↦ hB p.1) (fun u p ↦ ?_),
    ← Category.assoc, parameterPath_map]
  · rfl
  · simp [slideGrid, MovingGrid.comap, MovingGrid.mix, hlo]
  · simp [slideGrid, MovingGrid.comap, MovingGrid.mix, hhi]
  · simp [slideFunction, hq]
  · simp [slideTag, htag]

variable {χ χ' : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z)))} (f : χ ⟶ χ')
  {D : MovingGrid P (levelLens j ⦋χ.len⦌ b e)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} [IsLevelModel B tag] {h : IsPlanarModel
      D q B}
  (hQ : HasPlanarCriticalPoints h tag Q)
  {D' : MovingGrid P' (levelLens j ⦋χ'.len⦌ b e)} {q' : Coord 2 × P' → ℝ}
  {B' : C(P', FramingSpace (c + 2) (j + 3))}
  {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} [IsLevelModel B' tag'] {h' :
      IsPlanarModel D' q' B'}
  (hQ' : HasPlanarCriticalPoints h' tag' Q) (φ : C(P', P))
  (hlo : ∀ r x p, D.lo r (levelFace j (ChainShape.Hom.index f) (𝟙 b) (𝟙 e) r x) (φ p) =
    D'.lo r x p)
  (hhi : ∀ r x p, D.hi r (levelFace j (ChainShape.Hom.index f) (𝟙 b) (𝟙 e) r x) (φ p) =
    D'.hi r x p)
  (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
  (htag : ∀ u p, tag (u, φ p) = tag' (u, p))

include hlo hhi hq hB htag

omit [IsLevelModel B tag] [IsLevelModel B' tag'] in
/-- The value of a face in the first direction. -/
theorem parameterPoint_planarValue_fst (p : P') :
    (parameterPoint (φ p) ≫ planarValue y h hQ) ≫
        (((diagramTriple (lastThree j ⋙ Z)).map (ChainShape.Hom.index f).op).app (op b)).app
          (op e) =
      parameterPoint p ≫ planarValue y h' hQ' := by
  have hQf : HasPlanarCriticalPoints
      (h.reindex (levelFace j (ChainShape.Hom.index f) (𝟙 b) (𝟙 e))) tag Q :=
    HasPlanarCriticalPoints.reindex hQ (ChainShape.Hom.index f) (𝟙 b) (𝟙 e)
  rw [Category.assoc, planarValue_fst y hQ _ hQf, ← toSSetMap_planarValue y hQ' hQf φ hlo hhi hq
    hB htag, ← Category.assoc, parameterPoint_map]

/-- **Paths at the vertices commute with maps of sequences.** -/
theorem memberPaths_map {D₀ : Fin (χ.len + 1) → MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)}
    {v₀ : Fin (χ.len + 1) → ℝ} {B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))}
    {h₀ : ∀ v, IsPlanarModel (D₀ v) (fun _ ↦ v₀ v) B₀}
    (hQ₀ : ∀ v, HasPlanarCriticalPoints (h₀ v) 0 Q)
    (hχ : ∀ v, χ.mark v = modelObject y (h₀ v) (hQ₀ v)) {m M : Fin (χ.len + 1) → ℝ}
    {m' M' : Fin (χ'.len + 1) → ℝ}
    (hs : ∀ v, IsSlidable (sliceGrid D v) (targetGrid P (D₀ v) b e) q c (v₀ v) (m v) (M v))
    (hs' : ∀ u, IsSlidable (sliceGrid D' u)
      (targetGrid P' (D₀ ((ChainShape.Hom.index f).toOrderHom u)) b e) q' c
        (v₀ ((ChainShape.Hom.index f).toOrderHom u)) (m' u) (M' u))
    (p : P') (hp : B (φ p) = B₀ PUnit.unit) :
    (memberPaths y χ hQ hQ₀ hχ hs (φ p) hp).map f
        (parameterPoint_planarValue_fst y f hQ hQ' φ hlo hhi hq hB htag p) =
      memberPaths y χ' hQ' (fun u ↦ hQ₀ ((ChainShape.Hom.index f).toOrderHom u))
        (fun u ↦ (ChainShape.Hom.mark_eq f u).symm.trans (hχ _)) hs' p
        ((hB p).symm.trans hp) := by
  refine VertexPaths.ext (funext fun u ↦ slidePath_congr y (hs _) (hs' u) φ (fun r x p ↦ ?_)
    (fun r x p ↦ ?_) hq hB htag p)
  · change D.lo r _ (φ p) = D'.lo r _ p
    rw [← hlo]
    simp only [levelFace_comp, Category.id_comp, SimplexCategory.const_comp]
  · change D.hi r _ (φ p) = D'.hi r _ p
    rw [← hhi]
    simp only [levelFace_comp, Category.id_comp, SimplexCategory.const_comp]

end CobordismProgram.Host
