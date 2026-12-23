import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Values.Proofs.StepPath.SaddleModel

/-!
# Corners given by saddles of the plane of times

In `j + 3` directions a function on the plane of the two times before the last, with intervals on
the corner of a cancelling pair times the cube, gives members on all faces of the corner: the cut
of the corner is taken only over the upper level, where the function has no critical value along
it.  When its critical points are saddles which the label frames, these are saddle models of the
corner, so that moving such data gives paths of corners in the bordisms of index at most `c + 1`.

## Main definitions

* `CobordismGeneral.Values.saddleGrid`: intervals on the index of a pair over the cube.
* `CobordismGeneral.Values.IsSaddleCorner`: the conditions.
* `CobordismGeneral.Values.cornerLabel`: the label.
* `CobordismGeneral.Values.IsSaddleCorner.map`: the map of the corner with parameters.

## Main results

* `CobordismGeneral.Values.IsSaddleCorner.map_congr`: equal data at two parameters give one
  corner.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (pairIndex pairCorner vertexMap insertParam)

noncomputable section

namespace CobordismGeneral.Values

variable {j c m : ℕ} {P : Type} [TopologicalSpace P]

/-- The first vertex is zero, the later ones one. -/
def sideVertex {m : ℕ} (x : Fin (m + 1)) : Fin 2 := if (x : ℕ) = 0 then 0 else 1

/-- The sides increase. -/
theorem monotone_sideVertex : Monotone (sideVertex (m := m)) := fun x y h ↦ by
  unfold sideVertex
  split_ifs with hx hy <;> simp
  exact absurd ‹(y : ℕ) = 0› (by have := Fin.le_def.1 h; omega)

/-- Inside the cube a box keeps the side of a vertex. -/
theorem sideVertex_cubeBox {p : Fin 2 → SimplexCategory}
    (v : ∀ r, Fin 2 ↪o Fin ((p r).len + 1)) :
    ∀ (i : ℕ) (r : Fin (i + 2)), (r : ℕ) < i → ∀ x, sideVertex (cubeBox i v r x) = x := by
  intro i
  induction i with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ i ih =>
    intro r h x
    induction r using Fin.cases with
    | zero => fin_cases x <;> rfl
    | succ r => exact ih r (by simpa using h) x

/-- Intervals of the pair in the last two directions, of `A` in the one before and of `X` in the
earlier ones. -/
def saddleGrid (D : MovingGrid P fun r ↦ (pairIndex r).len) (X A : MovingGrid P fun _ : Fin 1 ↦ 1)
    (j : ℕ) : MovingGrid P fun r : Fin (j + 3) ↦ (cubePairIndex (j + 1) r).len where
  lo r x := if (r : ℕ) < j then X.lo 0 (sideVertex x) else
    if (r : ℕ) = j then A.lo 0 (sideVertex x) else (prefixGrid D (j + 1)).lo r x
  hi r x := if (r : ℕ) < j then X.hi 0 (sideVertex x) else
    if (r : ℕ) = j then A.hi 0 (sideVertex x) else (prefixGrid D (j + 1)).hi r x
  lo_lt_hi r x s := by
    split_ifs
    exacts [X.lo_lt_hi _ _ s, A.lo_lt_hi _ _ s, (prefixGrid D (j + 1)).lo_lt_hi r x s]
  monotone_lo r s x y h := by
    simp only
    split_ifs
    exacts [X.monotone_lo 0 s (monotone_sideVertex h), A.monotone_lo 0 s (monotone_sideVertex h),
      (prefixGrid D (j + 1)).monotone_lo r s h]
  monotone_hi r s x y h := by
    simp only
    split_ifs
    exacts [X.monotone_hi 0 s (monotone_sideVertex h), A.monotone_hi 0 s (monotone_sideVertex h),
      (prefixGrid D (j + 1)).monotone_hi r s h]

variable (D : MovingGrid P fun r ↦ (pairIndex r).len) (X A : MovingGrid P fun _ : Fin 1 ↦ 1)

/-- The rectangle of the corner in the plane of times. -/
def cornerPlane (p : P) : Set (Coord 2) :=
  {z | z 0 ∈ Ioo (A.lo 0 0 p) (A.hi 0 1 p) ∧
    z 1 ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p)}

/-- The conditions on intervals, function and planar covector under which saddles give corners of
index at most one more than the number of vectors before the plane. -/
structure IsSaddleCorner (q : Coord 2 × P → ℝ) (w : C(P, Coord 2)) : Prop where
  /-- The function is smooth along fibres. -/
  smooth : IsSmoothAlongFibres q univ
  /-- Zero lies in no interval of the earlier directions. -/
  outside : ∀ x p, (0 : ℝ) ∉ Icc (X.lo 0 x p) (X.hi 0 x p)
  /-- These intervals are far out. -/
  far : ∀ x p, ∀ t ∈ Icc (X.lo 0 x p) (X.hi 0 x p), ∀ z ∈ cornerPlane D A p,
    q (z, p) - t ^ 2 ≤ D.lo 1 (0 : Fin 3) p
  /-- Over the intervals of the first direction of the plane the values are below the window. -/
  side : ∀ x p, ∀ z ∈ cornerPlane D A p, z 0 ∈ Icc (A.lo 0 x p) (A.hi 0 x p) →
    q (z, p) ≤ D.lo 1 (0 : Fin 3) p
  /-- Over the outer intervals of the second the critical values along the first are above it. -/
  above : ∀ v : Fin 4, v = 1 ∨ v = 3 → ∀ p, ∀ z ∈ cornerPlane D A p,
    z 1 ∈ Icc (D.lo 0 v p) (D.hi 0 v p) → fibreDeriv q (z, p) (Pi.single 0 1) = 0 →
      D.hi 1 (1 : Fin 3) p ≤ q (z, p)
  /-- Over the cut they are below the upper level. -/
  below : ∀ p, ∀ z ∈ cornerPlane D A p, z 1 ∈ Icc (D.lo 0 (2 : Fin 4) p) (D.hi 0 (2 : Fin 4) p) →
    fibreDeriv q (z, p) (Pi.single 0 1) = 0 → q (z, p) ≤ D.lo 1 (1 : Fin 3) p
  /-- The critical values avoid the two levels. -/
  critical : ∀ y : Fin 3, y ≠ 2 → ∀ p, ∀ z ∈ cornerPlane D A p, fibreDeriv q (z, p) = 0 →
    q (z, p) ∉ Icc (D.lo 1 y p) (D.hi 1 y p)
  /-- The planar covector does not vanish. -/
  ne_zero : ∀ p, w p ≠ 0
  /-- The critical points are saddles, positive on a vector killed by the covector. -/
  saddle : ∀ p, ∀ z ∈ cornerPlane D A p, fibreDeriv q (z, p) = 0 →
    fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 0 1) (Pi.single 0 1) *
        fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 1 1) (Pi.single 1 1) <
      fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (Pi.single 0 1) (Pi.single 1 1) ^ 2 ∧
    ∃ v, 0 < fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z v v ∧ w p ⬝ᵥ v = 0

variable {D X A} {q : Coord 2 × P → ℝ} {w : C(P, Coord 2)}

/-- The vertices of a face of the corner with the label in the last two directions, and the
intervals at them. -/
theorem exists_corner_vertices (X A : MovingGrid P fun _ : Fin 1 ↦ 1) {d : Local.Index (j + 3)}
    (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeCorner (j + 1)) (hl : (0 : Fin 1) ∈ (Local.face z).2) :
    ∃ (u : Fin ((d.2.unop (planeDir j 1).castSucc).len + 1) → Fin 4)
      (v : Fin ((d.2.unop (Fin.last (j + 2))).len + 1) → Fin 3),
      (∀ i s, (faceGrid (saddleGrid D X A j) z).lo (planeDir j 1).castSucc i s = D.lo 0 (u i) s ∧
        (faceGrid (saddleGrid D X A j) z).hi (planeDir j 1).castSucc i s = D.hi 0 (u i) s) ∧
      (∀ l s, (faceGrid (saddleGrid D X A j) z).lo (Fin.last (j + 2)) l s = D.lo 1 (v l) s ∧
        (faceGrid (saddleGrid D X A j) z).hi (Fin.last (j + 2)) l s = D.hi 1 (v l) s) ∧
      (∀ i, u i ≠ 0) ∧ (∀ l, v l ≠ 2) ∧ ∀ i l, u i = 2 → v l = 1 := by
  obtain ⟨φ₀, h₀, g₀⟩ :=
    exists_lastVertices (l := 1) D (j + 1) (planeDir j 1).castSucc 0 (by simp)
  obtain ⟨φ₁, h₁, g₁⟩ :=
    exists_lastVertices (l := 1) D (j + 1) (Fin.last (j + 2)) 1 (by simp)
  have hG : lastFace (j + 1) (Local.face z) ∈ pairCorner := hz
  have hl' : (0 : Fin 1) ∈ (lastFace (j + 1) (Local.face z)).2 := by rwa [lastFace_snd]
  have m₀ : ∀ i, φ₀ (vertexMap z _ i) ∈ (lastFace (j + 1) (Local.face z)).1 0 := fun i ↦
    g₀ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have m₁ : ∀ i, φ₁ (vertexMap z _ i) ∈ (lastFace (j + 1) (Local.face z)).1 1 := fun i ↦
    g₁ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨fun i ↦ φ₀ (vertexMap z _ i), fun i ↦ φ₁ (vertexMap z _ i), fun i s ↦ ?_,
    fun i s ↦ ?_, fun i e ↦ ?_, fun i e ↦ ?_, fun i l e ↦ ?_⟩
  · simp only [MovingGrid.reindex, saddleGrid]
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).1, congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).2⟩
  · simp only [MovingGrid.reindex, saddleGrid]
    rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).1, congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).2⟩
  · exact (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (e ▸ hG.1.1 (m₀ i))
  · exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (e ▸ hG.1.2 (m₁ i))
  · rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1) _
      (hG.1.2 (m₁ l)) with h | h
    · exact absurd ⟨hl', Finset.singleton_subset_iff.2 (e ▸ m₀ i),
        Finset.singleton_subset_iff.2 (h ▸ m₁ l)⟩ hG.2
    · exact h

namespace IsSaddleCorner

variable (h : IsSaddleCorner D X A q w) {B : C(P, FramingSpace (c + 2) (j + 3))}
include h

section Face

variable {d : Local.Index (j + 3)} (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
  (hz : Local.face z ∈ cubeCorner (j + 1)) (hl : (0 : Fin 1) ∈ (Local.face z).2)

omit h in
include hz hl in
/-- Over a face with the label the times lie in the rectangle of the corner, and the last one
below the upper level. -/
theorem mem_cornerPlane {p : P} {t : Coord 2}
    (ht : t ∈ planeSpan (faceGrid (saddleGrid D X A j) z) p) :
    t ∈ cornerPlane D A p ∧
      lastSpan (faceGrid (saddleGrid D X A j) z) p ⊆
        Ioo (D.lo 1 (0 : Fin 3) p) (D.hi 1 (1 : Fin 3) p) := by
  obtain ⟨u, v, hu, hv, hu0, hv2, -⟩ := exists_corner_vertices (D := D) X A z hz hl
  have h₁ : t 1 ∈ Ioo _ _ := ht 1
  rw [(hu _ p).1, (hu _ p).2] at h₁
  have h₀ : t 0 ∈ Ioo _ _ := ht 0
  simp only [MovingGrid.reindex, saddleGrid, planeDir, Fin.castSucc_mk, Fin.val_zero,
    Nat.add_zero, lt_irrefl, ↓reduceIte] at h₀
  refine ⟨⟨⟨(A.monotone_lo 0 p (Fin.zero_le _)).trans_lt h₀.1,
    h₀.2.trans_le (A.monotone_hi 0 p (Fin.le_last _))⟩,
    ⟨(D.monotone_lo 0 p ?_).trans_lt h₁.1, h₁.2.trans_le (D.monotone_hi 0 p (Fin.le_last _))⟩⟩,
    fun x hx ↦ ?_⟩
  · exact (by decide : ∀ y : Fin 4, y ≠ 0 → (1 : Fin 4) ≤ y) _ (hu0 0)
  · rw [lastSpan, (hv _ p).1, (hv _ p).2] at hx
    exact ⟨(D.monotone_lo 1 p (Fin.zero_le _)).trans_lt hx.1, hx.2.trans_le
      (D.monotone_hi 1 p ((by decide : ∀ y : Fin 3, y ≠ 2 → y ≤ 1) _ (hv2 _)))⟩

include hz hl in
/-- **A face of the corner with the label is a planar model.** -/
theorem isPlanarModel (hc : c ≤ j + 1) :
    IsPlanarModel (faceGrid (saddleGrid D X A j) z) q B := by
  obtain ⟨u, v, hu, hv, hu0, hv2, huv⟩ := exists_corner_vertices (D := D) X A z hz hl
  refine ⟨h.smooth, hc, fun i hi y p ↦ ?_, fun i hi _ y p t ht x hx ↦ ?_, fun y p t ht hy hq ↦ ?_,
    fun y p t ht hy hd hq ↦ ?_, fun y p t ht hd hq ↦ ?_⟩
  · simpa [MovingGrid.reindex, saddleGrid, show (i : ℕ) < j by omega] using h.outside _ p
  · have hlo := (hv 0 p).1
    refine (h.far _ p x (by simpa [MovingGrid.reindex, saddleGrid, hi] using hx) t
      (IsSaddleCorner.mem_cornerPlane z hz hl ht).1).trans ?_
    rw [hlo]
    exact D.monotone_lo 1 p (Fin.zero_le _)
  · obtain ⟨hmem, hsub⟩ := IsSaddleCorner.mem_cornerPlane z hz hl ht
    exact (hsub hq).1.not_ge (h.side _ p t hmem
      (by simpa [MovingGrid.reindex, saddleGrid, planeDir] using hy))
  · obtain ⟨hmem, hsub⟩ := IsSaddleCorner.mem_cornerPlane z hz hl ht
    rw [(hu y p).1, (hu y p).2] at hy
    by_cases hcut : u y = 2
    · rw [hcut] at hy
      refine hq.1.not_ge ?_
      rw [(hv 0 p).1, huv y 0 hcut]
      exact h.below p t hmem hy hd
    · exact (hsub hq).2.not_ge (h.above _ ((by decide : ∀ a : Fin 4, a ≠ 0 → a ≠ 2 →
        a = 1 ∨ a = 3) _ (hu0 y) hcut) p t hmem hy hd)
  · rw [(hv y p).1, (hv y p).2] at hq
    exact h.critical _ (hv2 y) p t (IsSaddleCorner.mem_cornerPlane z hz hl ht).1 hd hq

end Face

/-- **Saddle corners are saddle models of the corner.** -/
theorem isSaddleModel (hc : c ≤ j + 1) :
    IsSaddleModel (cubeCorner (j + 1)) (saddleGrid D X A j) q w B where
  smooth := h.smooth
  le := hc
  planar z hz ho := h.isPlanarModel z hz ((isSome_colour_iff z).1 ho) hc
  ne_zero := h.ne_zero
  saddle z hz ho p t ht := h.saddle p t
    (IsSaddleCorner.mem_cornerPlane z hz ((isSome_colour_iff z).1 ho) ht).1

/-- A face of the corner gives a placed model. -/
theorem isProfileModel {d : Local.Index (j + 3)}
    (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d) (hz : Local.face z ∈ cubeCorner (j + 1))
    (hc : c ≤ j + 1) :
    IsProfileModel (faceGrid (saddleGrid D X A j) z) (timedRows B) (planeProfile q)
      (modelForm B c) (standardFrame (j + 2) P) (colour z) :=
  (h.isSaddleModel hc).isProfileModel z hz

end IsSaddleCorner

variable (B : C(P, FramingSpace (c + 2) (j + 3))) (w) (hc : c ≤ j + 1) (μ : C(P, ℝ))

/-- The label: that of a saddle, with the last vector faded in by a weight. -/
def cornerLabel : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)) :=
  ⟨fun x ↦ Function.update (Generation.saddleLabel B w x) ⟨c + 1, by omega⟩
      (μ x.2 • (B x.2).1 (Fin.last (c + 1))),
    (Generation.saddleLabel B w).continuous.update _ ((μ.continuous.comp continuous_snd).smul
      ((continuous_framingVector B _).comp continuous_snd))⟩

variable {B w}

/-- The first values of the label are those of the label of a saddle. -/
theorem cornerLabel_apply (x : Coord (j + 3) × P) (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3) :
    cornerLabel w B hc μ x ⟨l, hl⟩ = Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l := by
  simp only [cornerLabel, ContinuousMap.coe_mk]
  rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
  exact saddleLabel_apply B w _ l hl

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The map of a saddle corner with parameters.** -/
def IsSaddleCorner.map (h : IsSaddleCorner D X A q w)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0) :
    (Local.part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 2)).toDiagram :=
  (h.isSaddleModel hc).map (cornerLabel w B hc μ) (cornerLabel_apply hc μ) hB Rd

omit [T2Space P] in
/-- Equal intervals at two parameters give equal intervals over the cube. -/
theorem saddleGrid_congr {P' : Type} [TopologicalSpace P']
    {D' : MovingGrid P' fun r ↦ (pairIndex r).len} {X' A' : MovingGrid P' fun _ : Fin 1 ↦ 1}
    {p : P} {p' : P'} (hD : ∀ r x, D.lo r x p = D'.lo r x p' ∧ D.hi r x p = D'.hi r x p')
    (hX : ∀ r x, X.lo r x p = X'.lo r x p' ∧ X.hi r x p = X'.hi r x p')
    (hA : ∀ r x, A.lo r x p = A'.lo r x p' ∧ A.hi r x p = A'.hi r x p') (r : Fin (j + 3))
    (x : Fin ((cubePairIndex (j + 1) r).len + 1)) :
    (saddleGrid D X A j).lo r x p = (saddleGrid D' X' A' j).lo r x p' ∧
      (saddleGrid D X A j).hi r x p = (saddleGrid D' X' A' j).hi r x p' := by
  simp only [saddleGrid]
  split_ifs with h₁ h₂
  exacts [hX 0 _, hA 0 _, prefixGrid_congr hD (j + 1) r x]

/-- **Equal data at two parameters give one corner.** -/
theorem IsSaddleCorner.map_congr (h : IsSaddleCorner D X A q w)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0) {P' : Type}
    [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' fun r ↦ (pairIndex r).len}
    {X' A' : MovingGrid P' fun _ : Fin 1 ↦ 1} {q' : Coord 2 × P' → ℝ} {w' : C(P', Coord 2)}
    {B' : C(P', FramingSpace (c + 2) (j + 3))} (μ' : C(P', ℝ))
    (h' : IsSaddleCorner D' X' A' q' w')
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0) {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {s : S _⦋0⦌} {s' : S' _⦋0⦌} {p : P} {p' : P'}
    (hs : ∀ x, Rd.read s x = p) (hs' : ∀ x, Rd'.read s' x = p')
    (hD : ∀ r x, D.lo r x p = D'.lo r x p' ∧ D.hi r x p = D'.hi r x p')
    (hX : ∀ r x, X.lo r x p = X'.lo r x p' ∧ X.hi r x p = X'.hi r x p')
    (hA : ∀ r x, A.lo r x p = A'.lo r x p' ∧ A.hi r x p = A'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hw : w p = w' p') (hμ : μ p = μ' p')
    (hBp : B p = B' p') :
    insertParam _ s ≫ h.map hc μ Rd hB = insertParam _ s' ≫ h'.map hc μ' Rd' hB' :=
  (h.isSaddleModel hc).map_congr _ (cornerLabel_apply hc μ) hB Rd (h'.isSaddleModel hc) _
    (cornerLabel_apply hc μ') hB' Rd' hs hs' (saddleGrid_congr hD hX hA) hq hBp
    fun u ↦ by simp [cornerLabel, Generation.saddleLabel, hBp, hw, hμ]

end CobordismGeneral.Values
