/-
The based loops of a sum, compared with those of its summands.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.FrontPaths

/-!
# The based loops of a summand

An embedding of `F_n` in `F_N` as a summand moves the base point along the front edge, so it
carries the loops of the handle `i` to conjugates of those of the handle it becomes.  The same
holds for the longitudes and meridians of a tangle put beside another one.  So the conditions on
the based loops in the definition of a presentation pass to juxtaposed tangles.

## Main results

* `FiniteTypeFoundations.homotopic_conjugate`.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- A point of the strip. -/
def frontPt (x : Icc (-1 : ℝ) 1) (y : Icc (-1 : ℝ) (-(1 / 12))) : frontSquare :=
  ⟨((x : ℝ), (y : ℝ)), x.2, y.2⟩

/-- The middle of the front edge. -/
def frontBase : frontSquare :=
  frontPt ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩

/-- The straight segment between two points of the strip. -/
def frontSeg (u v : frontSquare) : Path u v where
  toFun t := ⟨(1 - (t : ℝ)) • (u : ℝ × ℝ) + (t : ℝ) • (v : ℝ × ℝ),
    convex_frontSquare u.2 v.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem frontSeg_frontBase (v : frontSquare) (t : I) :
    (frontSeg frontBase v t : ℝ × ℝ) = ((t : ℝ) * v.1.1, -1 + (t : ℝ) * (v.1.2 + 1)) := by
  show (1 - (t : ℝ)) • (frontBase : ℝ × ℝ) + (t : ℝ) • (v : ℝ × ℝ) = _
  refine Prod.ext ?_ ?_ <;> simp [frontBase, frontPt]
  ring

/-- **The loops of the two base points are conjugate**: the outer parts of the one run straight
to the images under `ℓ` of the ends of those of the other. -/
theorem homotopic_conjugate {X : Type} [TopologicalSpace X] (Φ : C(frontSquare, X))
    (ℓ : C(frontSquare, frontSquare)) {x x' p q p' q' : X} (ka kb : frontSquare) (a' : Path x' p')
    (m' : Path p' q') (b' : Path x' q') (a : Path x p) (m : Path p q) (b : Path x q)
    (c : Path x' x) (hm : ∀ t, m' t = m t)
    (hc : ∀ t, c t = Φ (frontSeg frontBase (ℓ frontBase) t))
    (ha' : ∀ t, a' t = Φ (frontSeg frontBase (ℓ ka) t))
    (ha : ∀ t, a t = Φ (ℓ (frontSeg frontBase ka t)))
    (hb' : ∀ t, b' t = Φ (frontSeg frontBase (ℓ kb) t))
    (hb : ∀ t, b t = Φ (ℓ (frontSeg frontBase kb t))) :
    ((a'.trans m').trans b'.symm).Homotopic
      ((c.trans ((a.trans m).trans b.symm)).trans c.symm) := by
  obtain rfl : p' = p := by rw [← m'.source, hm, m.source]
  obtain rfl : q' = q := by rw [← m'.target, hm, m.target]
  obtain rfl : m' = m := Path.ext (funext hm)
  refine homotopic_conj m' ?_ ?_
  · refine homotopic_of_frontSquare Φ _ _ (frontSeg frontBase (ℓ ka)).toContinuousMap
      ((frontSeg frontBase (ℓ frontBase)).trans
        ((frontSeg frontBase ka).map ℓ.continuous)).toContinuousMap
      (fun t => (ha' t).symm) (fun t => ?_) (by simp) (by simp)
    simp only [Path.coe_toContinuousMap, Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact (hc _).symm
    · exact (ha _).symm
  · refine homotopic_of_frontSquare Φ _ _ (frontSeg frontBase (ℓ kb)).toContinuousMap
      ((frontSeg frontBase (ℓ frontBase)).trans
        ((frontSeg frontBase kb).map ℓ.continuous)).toContinuousMap
      (fun t => (hb' t).symm) (fun t => ?_) (by simp) (by simp)
    simp only [Path.coe_toContinuousMap, Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact (hc _).symm
    · exact (hb _).symm

/-- A conjugation relation passes along a map. -/
theorem homotopic_transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Ψ : C(Y, X))
    {y y' : Y} {x x' : X} (hx : Ψ y = x) (hx' : Ψ y' = x') {α : Path y' y'} {A : Path y y}
    {c : Path y' y} {C : Path x' x} {M : Path x x} {M' : Path x' x'}
    (hC : ∀ t, Ψ (c t) = C t) (hα : α.Homotopic ((c.trans A).trans c.symm))
    (hA : ((A.map Ψ.continuous).cast hx.symm hx.symm).Homotopic M)
    (hM : M'.Homotopic ((C.trans M).trans C.symm)) :
    ((α.map Ψ.continuous).cast hx'.symm hx'.symm).Homotopic M' := by
  subst hx hx'
  obtain rfl : c.map Ψ.continuous = C := Path.ext (funext hC)
  simp only [Path.cast_rfl_rfl] at hA ⊢
  refine (hα.map Ψ).trans (((?_ : Path.Homotopic _ _).trans hM.symm))
  rw [Path.map_trans, Path.map_trans, Path.map_symm]
  exact (Path.Homotopic.hcomp (.refl _) hA).hcomp (.refl _)

/-- A map of a surface to another one as a summand, with the handles numbered by `idx` and the
first coordinate changed by `ℓ`. -/
structure IsSummandMap {n N : ℕ} (L : C(standardSurface n, standardSurface N)) (ℓ : C(ℝ, ℝ))
    (idx : Fin n → Fin N) : Prop where
  /-- The interval is kept. -/
  mapsTo : MapsTo ℓ (Icc (-1) 1) (Icc (-1) 1)
  /-- The other coordinates are kept. -/
  coe_apply : ∀ q, (L q : Space) = !₂[ℓ ((q : Space) 0), (q : Space) 1, (q : Space) 2]
  /-- Handles are translated. -/
  handle : ∀ i X y z, |X| ≤ 11 / 24 → ℓ (handlePoint i X y z 0) = handlePoint (idx i) X y z 0

namespace IsSummandMap

variable {n N : ℕ} {L : C(standardSurface n, standardSurface N)} {ℓ : C(ℝ, ℝ)}
  {idx : Fin n → Fin N}

/-- The map of the strip. -/
def strip (h : IsSummandMap L ℓ idx) : C(frontSquare, frontSquare) :=
  ⟨fun k => ⟨(ℓ k.1.1, k.1.2), h.mapsTo k.2.1, k.2.2⟩, Continuous.subtype_mk (by fun_prop) _⟩

theorem pairPoint_eq (h : IsSummandMap L ℓ idx) (i : Fin n) (r : Bool) :
    ℓ (pairPoint n i r) = pairPoint N (idx i) r := by
  have e := h.handle i (if r then 1 / 4 else -(1 / 4)) 0 0 (by cases r <;> norm_num [abs_le])
  simpa [handlePoint, pairPoint] using e

theorem handleTubePoint_eq (h : IsSummandMap L ℓ idx) (i : Fin n) (t θ : ℝ) (q : standardSurface n)
    (hq : (q : Space) = handleTubePoint i t θ) : (L q : Space) = handleTubePoint (idx i) t θ := by
  rw [h.coe_apply, hq]
  have hX : |(1 / 4 + Real.sin θ / 12) * Real.cos (Real.pi * t)| ≤ 11 / 24 := by
    have hs := abs_le.1 (Real.abs_sin_le_one θ)
    rw [abs_mul]
    calc _ ≤ (11 / 24 : ℝ) * 1 := mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = _ := mul_one _
  simp only [handleTubePoint]
  ext k
  fin_cases k
  · exact h.handle i _ _ _ hX
  · rfl
  · rfl

/-- The front of the feet in the surface. -/
def surfaceFront (N : ℕ) : C(frontSquare, standardSurface N) :=
  ⟨fun k => ⟨!₂[k.1.1, k.1.2, 0], frontPoint_mem (abs_le.2 k.2.1) k.2.2.1 k.2.2.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

theorem surfaceFront_frontBase (N : ℕ) : surfaceFront N frontBase = surfaceBasepoint N :=
  rfl

theorem map_surfaceFront (h : IsSummandMap L ℓ idx) (k : frontSquare) :
    L (surfaceFront n k) = surfaceFront N (h.strip k) := by
  refine Subtype.ext ((h.coe_apply _).trans ?_)
  simp [surfaceFront, strip]

/-- The segment of the front edge from the base point to the image of that of the summand. -/
def edge (h : IsSummandMap L ℓ idx) : Path (surfaceBasepoint N) (L (surfaceBasepoint n)) :=
  ((frontSeg frontBase (h.strip frontBase)).map (surfaceFront N).continuous).cast
    (surfaceFront_frontBase N).symm
    ((congrArg L (surfaceFront_frontBase n).symm).trans (h.map_surfaceFront frontBase))

theorem edge_apply (h : IsSummandMap L ℓ idx) (t : I) :
    h.edge t = surfaceFront N (frontSeg frontBase (h.strip frontBase) t) :=
  rfl

/-- The front of the feet of a handle, in the strip. -/
def foot {n : ℕ} (i : Fin n) (r : Bool) : frontSquare :=
  frontPt ⟨pairPoint n i r, abs_le.1 (abs_pairPoint_le i r)⟩ ⟨-(1 / 12), by norm_num⟩

theorem strip_foot (h : IsSummandMap L ℓ idx) (i : Fin n) (r : Bool) :
    h.strip (foot i r) = foot (idx i) r :=
  Subtype.ext (Prod.ext (h.pairPoint_eq i r) rfl)

theorem footApproach_apply (i : Fin n) (r : Bool) (t : I) :
    footApproach i r t = surfaceFront n (frontSeg frontBase (foot i r) t) := by
  refine Subtype.ext ?_
  show (!₂[(t : ℝ) * pairPoint n i r, -1 + (t : ℝ) * (11 / 12), 0] : Space) =
    !₂[(frontSeg frontBase (foot i r) t : ℝ × ℝ).1, (frontSeg frontBase (foot i r) t : ℝ × ℝ).2, 0]
  rw [frontSeg_frontBase]
  norm_num [foot, frontPt]

/-- **The loops `α` of the summand are conjugate to those of the sum.** -/
theorem alphaLoop_homotopic (h : IsSummandMap L ℓ idx) (i : Fin n) :
    (alphaLoop (idx i)).Homotopic
      ((h.edge.trans ((alphaLoop i).map L.continuous)).trans h.edge.symm) := by
  rw [show (alphaLoop i).map L.continuous = (((footApproach i false).map L.continuous).trans
      ((footCircle i).map L.continuous)).trans ((footApproach i false).map L.continuous).symm by
    rw [alphaLoop, Path.map_trans, Path.map_trans, Path.map_symm]]
  refine homotopic_conjugate (surfaceFront N) h.strip (foot i false) (foot i false) _ _ _ _ _ _
    h.edge (fun t => Subtype.ext ?_) h.edge_apply (fun t => ?_) (fun t => ?_) (fun t => ?_)
    fun t => ?_
  · exact (h.handleTubePoint_eq i 1 _ _ rfl).symm
  all_goals first
    | (rw [strip_foot]; exact footApproach_apply _ _ t)
    | exact (congrArg L (footApproach_apply _ _ t)).trans (h.map_surfaceFront _)

/-- **The loops `β` of the summand are conjugate to those of the sum.** -/
theorem betaLoop_homotopic (h : IsSummandMap L ℓ idx) (i : Fin n) :
    (betaLoop (idx i)).Homotopic
      ((h.edge.trans ((betaLoop i).map L.continuous)).trans h.edge.symm) := by
  rw [show (betaLoop i).map L.continuous = (((footApproach i true).map L.continuous).trans
      ((handleParallel i).map L.continuous)).trans ((footApproach i false).map L.continuous).symm by
    rw [betaLoop, Path.map_trans, Path.map_trans, Path.map_symm]]
  refine homotopic_conjugate (surfaceFront N) h.strip (foot i true) (foot i false) _ _ _ _ _ _
    h.edge (fun t => Subtype.ext ?_) h.edge_apply (fun t => ?_) (fun t => ?_) (fun t => ?_)
    fun t => ?_
  · exact (h.handleTubePoint_eq i t 0 _ rfl).symm
  all_goals first
    | (rw [strip_foot]; exact footApproach_apply _ _ t)
    | exact (congrArg L (footApproach_apply _ _ t)).trans (h.map_surfaceFront _)

end IsSummandMap

end FiniteTypeFoundations

end
