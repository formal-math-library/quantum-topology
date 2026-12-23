import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.VertexSlices
import Canon.Lemmas.TwistedAlexander.ContractibleCover

/-!
# Points of fibres from planar members

A planar model whose slice at each vertex of the first direction slides to an object gives, at each
parameter, a point of its level with paths at its vertices to a sequence of objects, so a point of
the fibre over the sequence.  Its faces are the points of the models with the intervals read along
them, and parameters joined by a path in a contractible space give points in one component.

## Main definitions

* `CobordismGeneral.Exchange.sliceGrid`: the intervals of a slice.
* `CobordismGeneral.Exchange.memberPaths`: the paths at the vertices.

## Main results

* `CobordismGeneral.Exchange.memberPaths_level`, `memberPaths_last`: faces.
* `CobordismGeneral.Exchange.π₀_memberPoint_eq`: points joined by parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismGeneral.Values (lastThree)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c n : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {b b' e e' : SimplexCategory}

/-- The intervals of the slice at a vertex of the first direction. -/
abbrev sliceGrid (D : MovingGrid P (levelLens j ⦋n⦌ b e)) (v : Fin (n + 1)) :
    MovingGrid P (levelLens j ⦋0⦌ b e) :=
  D.reindex (levelFace j (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) (𝟙 b) (𝟙 e))

variable {Q : CriticalData (j + 2 + 1) → Prop} {Z : Local.Diagram (j + 3)}
  (y : (criticalSub Q).toDiagram ⟶ Z) (χ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))
  {D : MovingGrid P (levelLens j ⦋χ.len⦌ b e)} {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  {tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))} {h : IsPlanarModel D q B}
  (hQ : HasPlanarCriticalPoints h tag Q)
  {D₀ : Fin (χ.len + 1) → MovingGrid PUnit.{1} (levelLens j ⦋0⦌ ⦋0⦌ ⦋0⦌)}
  {v₀ : Fin (χ.len + 1) → ℝ} {B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))}
  {h₀ : ∀ v, IsPlanarModel (D₀ v) (fun _ ↦ v₀ v) B₀}
  (hQ₀ : ∀ v, HasPlanarCriticalPoints (h₀ v) 0 Q)
  (hχ : ∀ v, χ.mark v = modelObject y (h₀ v) (hQ₀ v)) {m M : Fin (χ.len + 1) → ℝ}
  (hs : ∀ v, IsSlidable (sliceGrid D v) (targetGrid P (D₀ v) b e) q c (v₀ v) (m v) (M v))

/-- **The paths at the vertices of the value of a member.** -/
def memberPaths (p : P) (hB : B p = B₀ PUnit.unit) :
    VertexPaths χ (parameterPoint p ≫ planarValue y h hQ) where
  path v := slidePath y (hs v) B tag p
  start v := by
    refine (intervalVertex_zero_slidePath y (hs v) (HasPlanarCriticalPoints.reindex hQ
      (SimplexCategory.const ⦋0⦌ ⦋χ.len⦌ v) (𝟙 b) (𝟙 e)) p).trans ?_
    rw [← planarValue_fst y hQ (SimplexCategory.const ⦋0⦌ ⦋χ.len⦌ v), Category.assoc]
  finish v :=
    (intervalVertex_one_slidePath y (hs v) (hQ₀ v) p hB).trans
      (congrArg (objectValue · (op b) (op e)) (hχ v).symm)

/-- The value at a parameter does not depend on how it is named. -/
theorem parameterPoint_planarValue {D' : MovingGrid P' (levelLens j ⦋χ.len⦌ b e)}
    {q' : Coord 2 × P' → ℝ} {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
    (hQ' : HasPlanarCriticalPoints h' tag' Q) (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r x (φ p) = D'.lo r x p) (hhi : ∀ r x p, D.hi r x (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    parameterPoint (φ p) ≫ planarValue y h hQ = parameterPoint p ≫ planarValue y h' hQ' := by
  rw [← toSSetMap_planarValue y hQ' hQ φ hlo hhi hq hB htag, ← Category.assoc, parameterPoint_map]

/-- The value of a face in the middle direction. -/
theorem parameterPoint_planarValue_snd (g : b' ⟶ b)
    {D' : MovingGrid P' (levelLens j ⦋χ.len⦌ b' e)} {q' : Coord 2 × P' → ℝ}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
    (hQ' : HasPlanarCriticalPoints h' tag' Q) (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    (parameterPoint (φ p) ≫ planarValue y h hQ) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋χ.len⦌)).map g.op).app (op e) =
      parameterPoint p ≫ planarValue y h' hQ' := by
  have hQg : HasPlanarCriticalPoints (h.reindex (levelFace j (𝟙 _) g (𝟙 e))) tag Q :=
    HasPlanarCriticalPoints.reindex hQ (𝟙 _) g (𝟙 e)
  rw [Category.assoc, planarValue_snd y hQ g hQg]
  exact parameterPoint_planarValue y χ hQg hQ' φ hlo hhi hq hB htag p

/-- **Paths at the vertices commute with faces of the middle direction.** -/
theorem memberPaths_level (g : b' ⟶ b)
    {D' : MovingGrid P' (levelLens j ⦋χ.len⦌ b' e)} {q' : Coord 2 × P' → ℝ}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
    (hQ' : HasPlanarCriticalPoints h' tag' Q) {m' M' : Fin (χ.len + 1) → ℝ}
    (hs' : ∀ v, IsSlidable (sliceGrid D' v) (targetGrid P' (D₀ v) b' e) q' c (v₀ v) (m' v) (M' v))
    (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) g (𝟙 e) r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') (hp : B (φ p) = B₀ PUnit.unit) :
    (memberPaths y χ hQ hQ₀ hχ hs (φ p) hp).level g.op
        (parameterPoint_planarValue_snd y χ hQ g hQ' φ hlo hhi hq hB htag p) =
      memberPaths y χ hQ' hQ₀ hχ hs' p ((hB p).symm.trans hp) := by
  refine VertexPaths.ext (funext fun v ↦ slidePath_snd y (hs v) (hs' v) φ g (fun r x p ↦ ?_)
    (fun r x p ↦ ?_) hq hB htag p)
  · change D.lo r _ (φ p) = D'.lo r _ p
    rw [← hlo]
    simp only [levelFace_comp, Category.id_comp, Category.comp_id]
  · change D.hi r _ (φ p) = D'.hi r _ p
    rw [← hhi]
    simp only [levelFace_comp, Category.id_comp, Category.comp_id]

/-- The value of a face in the last direction. -/
theorem parameterPoint_planarValue_last (k : e' ⟶ e)
    {D' : MovingGrid P' (levelLens j ⦋χ.len⦌ b e')} {q' : Coord 2 × P' → ℝ}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
    (hQ' : HasPlanarCriticalPoints h' tag' Q) (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') :
    (parameterPoint (φ p) ≫ planarValue y h hQ) ≫
        (((diagramTriple (lastThree j ⋙ Z)).obj (op ⦋χ.len⦌)).obj (op b)).map k.op =
      parameterPoint p ≫ planarValue y h' hQ' := by
  have hQk : HasPlanarCriticalPoints (h.reindex (levelFace j (𝟙 _) (𝟙 b) k)) tag Q :=
    HasPlanarCriticalPoints.reindex hQ (𝟙 _) (𝟙 b) k
  rw [Category.assoc, planarValue_last y hQ k hQk]
  exact parameterPoint_planarValue y χ hQk hQ' φ hlo hhi hq hB htag p

/-- **Paths at the vertices commute with faces of the last direction.** -/
theorem memberPaths_last (k : e' ⟶ e)
    {D' : MovingGrid P' (levelLens j ⦋χ.len⦌ b e')} {q' : Coord 2 × P' → ℝ}
    {B' : C(P', FramingSpace (c + 2) (j + 3))}
    {tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))} {h' : IsPlanarModel D' q' B'}
    (hQ' : HasPlanarCriticalPoints h' tag' Q) {m' M' : Fin (χ.len + 1) → ℝ}
    (hs' : ∀ v, IsSlidable (sliceGrid D' v) (targetGrid P' (D₀ v) b e') q' c (v₀ v) (m' v) (M' v))
    (φ : C(P', P))
    (hlo : ∀ r x p, D.lo r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.lo r x p)
    (hhi : ∀ r x p, D.hi r (levelFace j (𝟙 _) (𝟙 b) k r x) (φ p) = D'.hi r x p)
    (hq : ∀ z p, q (z, φ p) = q' (z, p)) (hB : ∀ p, B (φ p) = B' p)
    (htag : ∀ u p, tag (u, φ p) = tag' (u, p)) (p : P') (hp : B (φ p) = B₀ PUnit.unit) :
    (memberPaths y χ hQ hQ₀ hχ hs (φ p) hp).last k.op
        (parameterPoint_planarValue_last y χ hQ k hQ' φ hlo hhi hq hB htag p) =
      memberPaths y χ hQ' hQ₀ hχ hs' p ((hB p).symm.trans hp) := by
  refine VertexPaths.ext (funext fun v ↦ slidePath_last y (hs v) (hs' v) φ k (fun r x p ↦ ?_)
    (fun r x p ↦ ?_) hq hB htag p)
  · change D.lo r _ (φ p) = D'.lo r _ p
    rw [← hlo]
    simp only [levelFace_comp, Category.id_comp, Category.comp_id]
  · change D.hi r _ (φ p) = D'.hi r _ p
    rw [← hhi]
    simp only [levelFace_comp, Category.id_comp, Category.comp_id]

/-- **Parameters joined in a contractible space give points in one component.** -/
theorem π₀_memberPoint_eq [ContractibleSpace P] (hB : ∀ p, B p = B₀ PUnit.unit) (p p' : P)
    (γ : C(I, P)) (h₀' : γ 0 = p) (h₁' : γ 1 = p') :
    SSet.π₀.mk (SSet.yonedaEquiv (memberPaths y χ hQ hQ₀ hχ hs p (hB p)).point) =
      SSet.π₀.mk (SSet.yonedaEquiv (memberPaths y χ hQ hQ₀ hχ hs p' (hB p')).point) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (P × I) := ContractibleSpace.prod P I
  subst h₀' h₁'
  refine (memberPaths y χ hQ hQ₀ hχ hs _ (hB _)).π₀_point_eq
    (memberPaths y χ hQ hQ₀ hχ hs _ (hB _)) (parameterPath γ ≫ planarValue y h hQ)
    ?_ ?_ (fun _ ↦ TopCat.toSSet.obj (TopCat.of (P × I))) (fun _ ↦ rlp_toUnit_toSSet _)
    (fun v ↦ slideValue y (hs v) B tag)
    (fun _ ↦ parameterPath (γ.prodMk (ContinuousMap.const I 0)))
    (fun _ ↦ parameterPath (slideLine (γ 0))) (fun _ ↦ parameterPath (slideLine (γ 1)))
    (fun _ ↦ parameterPath (γ.prodMk (ContinuousMap.const I 1)))
    (fun v ↦ ?_) (fun v ↦ rfl) (fun v ↦ rfl) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
    (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← Category.assoc, (intervalVertex_parameterPath γ).1]
  · rw [← Category.assoc, (intervalVertex_parameterPath γ).2]
  · -- the path of the slices
    have hQv : HasPlanarCriticalPoints
        (h.reindex (levelFace j (SimplexCategory.const ⦋0⦌ ⦋χ.len⦌ v) (𝟙 b) (𝟙 e))) tag Q :=
      HasPlanarCriticalPoints.reindex hQ _ _ _
    rw [Category.assoc, planarValue_fst y hQ _ hQv, slideValue,
      ← toSSetMap_planarValue y hQv ((hs v).hasPlanarCriticalPoints B tag)
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))
        (fun r x p ↦ (slideGrid_zero _ _ r x p).1) (fun r x p ↦ (slideGrid_zero _ _ r x p).2)
        (fun z p ↦ slideFunction_zero q (v₀ v) z p) (fun _ ↦ rfl)
        (fun u p ↦ by simp [slideTag, (CobordismLow.Sites.squeezeTime_ends 1).1]),
      ← Category.assoc, parameterPath_map]
    rfl
  · rw [(intervalVertex_parameterPath _).1, (intervalVertex_parameterPath _).1]
    rfl
  · rw [(intervalVertex_parameterPath _).2, (intervalVertex_parameterPath _).1]
    rfl
  · -- the path at the object is constant
    let φ : C(P, P × I) := (ContinuousMap.id P).prodMk (ContinuousMap.const P 1)
    let t : C(P, PUnit.{1}) := ContinuousMap.const P PUnit.unit
    have hb : HasPlanarCriticalPoints (((h₀ v).reindex
        (levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _))).reindex
          (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0))) 0 Q :=
      HasPlanarCriticalPoints.reindex (HasPlanarCriticalPoints.reindex (hQ₀ v)
      (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _)) (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0)
    have hbt : HasPlanarCriticalPoints (isPlanarModel_comap (((h₀ v).reindex
        (levelFace j (𝟙 _) (SimplexCategory.const b ⦋0⦌ 0) (𝟙 _))).reindex
          (levelFace j (𝟙 _) (𝟙 _) (SimplexCategory.const e ⦋0⦌ 0))) t)
        ((0 : C(Coord (j + 3) × PUnit.{1}, Fin (j + 3) → Coord (j + 3))).comp
          ((ContinuousMap.id _).prodMap t)) Q :=
      HasPlanarCriticalPoints.comap hb t
    rw [hχ v, objectValue_modelObject y (hQ₀ v) b e hb, slideValue,
      show γ.prodMk (ContinuousMap.const I 1) = φ.comp γ from rfl, ← parameterPath_map,
      Category.assoc, toSSetMap_planarValue y hbt ((hs v).hasPlanarCriticalPoints B tag) φ
        (fun r x p ↦ (slideGrid_one _ _ r x p).1) (fun r x p ↦ (slideGrid_one _ _ r x p).2)
        (fun z p ↦ slideFunction_one q (v₀ v) z p) (fun p ↦ hB p)
        (fun u p ↦ by simp [φ, slideTag, (CobordismLow.Sites.squeezeTime_ends 1).2]),
      ← toSSetMap_planarValue y hbt hb t (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl), ← Category.assoc, parameterPath_map, ← Category.assoc]
    refine congrArg (· ≫ _) (SSet.yonedaEquiv.injective ?_)
    exact @Subsingleton.elim _
      ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋1⦌)).subsingleton _ _
  · rw [(intervalVertex_parameterPath _).1, (intervalVertex_parameterPath _).2]
    rfl
  · rw [(intervalVertex_parameterPath _).2, (intervalVertex_parameterPath _).2]
    rfl

end CobordismGeneral.Exchange
