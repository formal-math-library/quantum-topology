import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TwoEndedCylinder
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Capping a surface with bands running out of its ends

A surface with finitely many disjoint bands whose upper parts are closed, and compact outside
their upper halves, is the complement of the centres of discs in a closed oriented surface: the
height in each band is turned into the distance from the centre of a disc.

## Main results

* `CobordismLow.exists_endCapping`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

/-- The height in a band of the points at distance `r` from the centre of its cap. -/
def capHeight (r : ℝ) : ℝ := -Real.log ((√(1 + r ^ 2))⁻¹ * r) / (2 * Real.pi)

/-- A band read on the punctured plane is periodic in the angle. -/
theorem apply_planeBandCoord {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {c : ℝ × ℝ → F} (hc : IsAnnularBand (𝓡 2) c)
    {t ρ : ℝ} (hρ : 0 < ρ) :
    c (planeBandCoord ((ρ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))) =
      c (t, -Real.log ρ / (2 * Real.pi)) := by
  have h : planeBandPoint (t, -Real.log ρ / (2 * Real.pi)) =
      (ρ : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    have h1 : (2 * Real.pi * Complex.I : ℂ) *
        ((t : ℂ) + ((-Real.log ρ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (Real.log ρ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring_nf
      simp
    rw [planeBandPoint, h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  rw [← h]
  exact hc.comp_planeBandCoord_planeBandPoint _

section Coordinate

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {c : ℝ × ℝ → F}

/-- A band read on the punctured plane is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_bandCoord (hc : IsAnnularBand (𝓡 2) c) {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => c (planeBandCoord z)) z :=
  isLocalDiffeomorphAt_of_injOn isOpen_ne
    (fun _ hw => (hc.comp_planeBandCoord hw).1.contMDiffWithinAt)
    hc.injOn_comp_planeBandCoord (fun _ hw => (hc.comp_planeBandCoord hw).2) hz

/-- A band with closed upper parts, read on the punctured plane, is a coordinate of an end. -/
theorem isEndCoordinate_bandCoord (hc : IsAnnularBand (𝓡 2) c)
    (hclosed : ∀ a, IsClosed (c '' {x | a ≤ x.2})) :
    IsEndCoordinate fun z : {z : ℂ // z ≠ 0} => c (planeBandCoord z) := by
  constructor
  · have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞
        (fun z : (⟨{z : ℂ | z ≠ 0}, isOpen_ne⟩ : TopologicalSpace.Opens ℂ) =>
          c (planeBandCoord z)) := fun z =>
      (TopologicalSpace.Opens.isLocalDiffeomorph_val _ z).comp
        (g := fun z => c (planeBandCoord z)) (hg := isLocalDiffeomorphAt_bandCoord hc z.2)
    exact .of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (fun z w h => Subtype.ext (hc.injOn_comp_planeBandCoord z.2 w.2 h))
      hl.isLocalHomeomorph.isOpenMap
  · intro R
    rcases le_or_gt R 0 with hR | hR
    · rw [eq_empty_of_forall_notMem fun z (hz : z ∈ {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ ≤ R}) =>
        z.2 (norm_le_zero_iff.1 (le_trans hz hR)), image_empty]
      exact isClosed_empty
    · convert hclosed (-Real.log R / (2 * Real.pi)) using 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨planeBandCoord z, ?_, rfl⟩
        change -Real.log R / (2 * Real.pi) ≤ (planeBandCoord (z : ℂ)).2
        rw [planeBandCoord_snd]
        have := Real.log_le_log (norm_pos_iff.2 z.2) hz
        gcongr
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨planeBandPoint y, planeBandPoint_ne_zero y⟩, ?_,
          hc.comp_planeBandCoord_planeBandPoint y⟩
        change ‖planeBandPoint y‖ ≤ R
        rw [norm_planeBandPoint, ← Real.exp_log hR, Real.exp_le_exp]
        have h : -Real.log R / (2 * Real.pi) ≤ y.2 := hy
        rw [div_le_iff₀ (by positivity)] at h
        linarith

/-- A band read on the punctured plane has the range of the band. -/
theorem range_bandCoord (hc : IsAnnularBand (𝓡 2) c) :
    range (fun z : {z : ℂ // z ≠ 0} => c (planeBandCoord z)) = range c :=
  Subset.antisymm (range_subset_iff.2 fun _ => mem_range_self _)
    (range_subset_iff.2 fun y => ⟨⟨planeBandPoint y, planeBandPoint_ne_zero y⟩,
      hc.comp_planeBandCoord_planeBandPoint y⟩)

/-- The part of an end over a set of the plane, read on the band. -/
theorem endSet_bandCoord (hc : IsAnnularBand (𝓡 2) c) (s : Set ℂ) :
    endSet (fun z : {z : ℂ // z ≠ 0} => c (planeBandCoord z)) id s =
      c '' {x | planeBandPoint x ∈ s} := by
  ext x
  simp only [endSet, image_id]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨planeBandCoord z, ?_, rfl⟩
    change planeBandPoint _ ∈ s
    rw [planeBandPoint_bandCoord z.2]
    exact hz
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨planeBandPoint y, planeBandPoint_ne_zero y⟩, hy,
      hc.comp_planeBandCoord_planeBandPoint y⟩

/-- The points of positive height are those in the open unit disc. -/
theorem planeBandPoint_mem_ball_iff (x : ℝ × ℝ) :
    planeBandPoint x ∈ ball (0 : ℂ) 1 ↔ 0 < x.2 := by
  rw [mem_ball_zero_iff, norm_planeBandPoint, Real.exp_lt_one_iff]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- The unit circle and the closed unit disc, read by the height. -/
theorem planeBandPoint_mem_sphere_iff (x : ℝ × ℝ) :
    (planeBandPoint x ∈ sphere (0 : ℂ) 1 ↔ x.2 = 0) ∧
      (planeBandPoint x ∈ closedBall (0 : ℂ) 1 ↔ 0 ≤ x.2) := by
  rw [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, norm_planeBandPoint, Real.exp_eq_one_iff,
    Real.exp_le_one_iff]
  constructor <;> constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- A band read on the punctured plane is a band at that end. -/
theorem isEndBand_bandCoord (hc : IsAnnularBand (𝓡 2) c) :
    IsEndBand (fun z : {z : ℂ // z ≠ 0} => c (planeBandCoord z)) c id := by
  constructor <;>
    first
      | exact hc
      | exact (range_bandCoord hc).ge
      | exact continuousOn_id
      | exact injOn_id _
      | (simp only [image_id]; exact isOpen_ball)
      | rfl
      | (rw [endSet_bandCoord hc]
         exact image_mono fun x hx => (planeBandPoint_mem_ball_iff x).2 hx)
      | (rw [endSet_bandCoord hc]
         exact congrArg _ (Set.ext fun x => (planeBandPoint_mem_sphere_iff x).1.symm))
      | (rw [endSet_bandCoord hc]
         refine disjoint_left.2 ?_
         rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
         have h2 := (hc.injective_mod _ _ hxy).1
         have h3 := (planeBandPoint_mem_sphere_iff y).2.1 hy
         have h4 : x.2 < 0 := hx
         linarith)

end Coordinate

/-- The radial contraction of the plane is an injective local diffeomorphism into the open unit
disc. -/
theorem isLocalDiffeomorph_radialShrink :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
        (fun v : EuclideanSpace ℝ (Fin 2) => (√(1 + ‖v‖ ^ 2))⁻¹ • v) ∧
      Injective (fun v : EuclideanSpace ℝ (Fin 2) => (√(1 + ‖v‖ ^ 2))⁻¹ • v) ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), ‖(√(1 + ‖v‖ ^ 2))⁻¹ • v‖ < 1 := by
  refine ⟨fun v => ?_, fun v w hvw =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ v) (mem_univ w) hvw,
    fun v => mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v))⟩
  exact ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
           open_source := OpenPartialHomeomorph.univUnitBall.open_source
           open_target := OpenPartialHomeomorph.univUnitBall.open_target
           contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
           contMDiffOn_invFun :=
             (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contMDiffOn }, mem_univ v,
    fun _ _ => rfl⟩

/-- The contraction of a point in polar coordinates, read in the plane of complex numbers. -/
theorem planeIso_symm_radialShrink_turnPolar (t r : ℝ) :
    planeIso.symm ((√(1 + ‖turnPolar (t, r)‖ ^ 2))⁻¹ • turnPolar (t, r)) =
      (((√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  simp only [norm_turnPolar, sq_abs, map_smul, Complex.real_smul]
  rw [show planeIso.symm (turnPolar (t, r)) = (r : ℂ) *
    Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) from planeIso.symm_apply_apply _]
  push_cast
  ring

/-- A surface with bands running out of all its ends, their upper parts closed, and compact
outside their upper halves, is capped by discs whose polar coordinates are those of the bands. -/
theorem exists_endCapping {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) {ι : Type} [Finite ι]
    {c : ι → ℝ × ℝ → F} (hc : ∀ l, IsAnnularBand (𝓡 2) (c l))
    (hd : Pairwise (Disjoint on fun l => range (c l)))
    (hclosed : ∀ l a, IsClosed (c l '' {x | a ≤ x.2}))
    (hcore : IsCompact (⋃ l, c l '' {x | 0 < x.2})ᶜ) :
    ∃ C : EndCapping F ι, IsOrientationPreserving o C.surface.orientation C.incl ∧
      ∀ l r t, 0 < r → C.disc l (turnPolar (t, r)) = C.incl (c l (t, capHeight r)) := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : CompactSpace F := ⟨by simpa using hcore⟩
    exact ⟨{ surface := { carrier := F, orientation := o }
             incl := id
             disc := isEmptyElim
             isLocalDiffeomorph_incl := (Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph
             injective_incl := injective_id
             isLocalDiffeomorph_disc := isEmptyElim
             injective_disc := isEmptyElim
             disjoint_disc := fun l => isEmptyElim l
             range_incl := by simp [range_eq_empty] },
      fun x => preservesOrientationAt_id x, isEmptyElim⟩
  -- the coordinates at the ends
  let D : EndSystem F ι :=
    { coord := fun l z => c l (planeBandCoord z)
      band := c
      param := fun _ => id
      isEndCoordinate := fun l => isEndCoordinate_bandCoord (hc l) (hclosed l)
      isEndBand := fun l => isEndBand_bandCoord (hc l)
      disjoint := fun i j hij => by simp only [onFun, range_bandCoord (hc _)]; exact hd hij
      isCompact_core := by
        convert hcore using 3
        funext l
        rw [endSet_bandCoord (hc l)]
        exact congrArg _ (Set.ext fun x => planeBandPoint_mem_ball_iff x) }
  have hall : ∀ x, x ∈ D.inner := fun x => by
    by_cases h : ∃ l, x ∈ range (c l)
    · obtain ⟨l, hl⟩ := h
      exact D.range_band_subset_inner l hl
    · refine Or.inl fun hx => ?_
      obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      rw [show endSet (D.coord l) (D.param l) (closedBall 0 1) = _ from
        endSet_bandCoord (hc l) _] at hl
      exact h ⟨l, image_subset_range _ _ hl⟩
  have := D.compactSpace_capped
  have := D.t2Space_capped
  let W : ClosedOrientedManifold 2 :=
    { carrier := D.Capped
      orientation := D.orientation o }
  let into : F → D.inner := fun x => ⟨x, hall x⟩
  have hinto : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ into := fun x =>
    (D.inner.isLocalDiffeomorph_val (into x)).of_comp
      (IsInducing.subtypeVal.continuousAt_iff.2 continuousAt_id)
      ((Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph x)
  -- the discs, shrunk into the unit ball
  let shrink : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    (√(1 + ‖v‖ ^ 2))⁻¹ • v
  have hshr := isLocalDiffeomorph_radialShrink
  let disc : ι → EuclideanSpace ℝ (Fin 2) → W.carrier := fun l v =>
    D.discMap l (planeIso.symm (shrink v))
  have hlt : ∀ v, ‖planeIso.symm (shrink v)‖ < 1 := fun v =>
    (planeIso.symm.norm_map _).trans_lt (hshr.2.2 v)
  let C : EndCapping F ι :=
    { surface := W
      incl := fun x => D.outer (into x)
      disc := disc
      isLocalDiffeomorph_incl := fun x =>
        (hinto x).comp (g := D.outer) (hg := OpenGluing.isLocalDiffeomorph_left _)
      injective_incl := fun x y h => congrArg Subtype.val
        (OpenGluing.left_injective (Φ := EndSystem.gluingMap D) h)
      isLocalDiffeomorph_disc := fun l v =>
        ((hshr.1 v).comp (g := planeIso.symm.toContinuousLinearEquiv.toDiffeomorph)
          (hg := planeIso.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)).comp
          (g := D.discMap l) (hg := D.isLocalDiffeomorphAt_discMap l (hlt v))
      injective_disc := fun l v w h => hshr.2.1 (planeIso.symm.injective
        (D.injOn_discMap l (mem_ball_zero_iff.2 (hlt v)) (mem_ball_zero_iff.2 (hlt w)) h))
      disjoint_disc := fun l l' hll => disjoint_left.2 (by
        rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
        change D.discMap l' _ = D.discMap l _ at hw
        rw [D.discMap_of_lt l' (hlt w), D.discMap_of_lt l (hlt v)] at hw
        have := congrArg EndSystem.index (OpenGluing.right_injective hw)
        rw [EndSystem.index_discPoint, EndSystem.index_discPoint] at this
        exact hll this.symm)
      range_incl := by
        have h0 : ∀ l, disc l 0 = D.centre l := fun l => by
          simp only [disc, shrink, smul_zero, map_zero]
          exact D.discMap_zero l
        simp only [h0]
        rw [← D.range_outer]
        exact (show Surjective into from fun a => ⟨a, Subtype.ext rfl⟩).range_comp D.outer }
  refine ⟨C, fun x => ?_, fun l r t hr => ?_⟩
  · have : IsManifold (𝓡 2) 1 D.Capped := IsManifold.of_le (n := ∞) (by simp)
    have h1 : PreservesOrientationAt o (o.restrict D.inner) into x := by
      refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : D.inner → F))
        (o.isOrientationPreserving_restrict D.inner (into x)) ?_
        ((D.inner.isLocalDiffeomorph_val (I := 𝓡 2) (n := ∞) _).mdifferentiableAt (by simp))
        ((hinto x).mdifferentiableAt (by simp))
      exact preservesOrientationAt_id x
    exact PreservesOrientationAt.comp (g := D.outer) (D.isOrientationPreserving_outer o (into x))
      h1 ((OpenGluing.isLocalDiffeomorph_left (into x)).mdifferentiableAt (by simp))
      ((hinto x).mdifferentiableAt (by simp))
  · set ρ := (√(1 + r ^ 2))⁻¹ * r with hρdef
    have hρ : 0 < ρ := by positivity
    have hz := planeIso_symm_radialShrink_turnPolar t r
    rw [← hρdef] at hz
    change D.discMap l (planeIso.symm (shrink (turnPolar (t, r)))) = D.outer (into (c l _))
    have h0 : planeIso.symm (shrink (turnPolar (t, r))) ≠ 0 := by
      rw [hz]; simp [hρ.ne', Complex.exp_ne_zero]
    rw [D.discMap_eq_outer l (hlt _) h0]
    refine congrArg D.outer (Subtype.ext ?_)
    change c l (planeBandCoord (planeIso.symm (shrink (turnPolar (t, r))))) = _
    rw [hz, apply_planeBandCoord (hc l) hρ]
    rfl

end CobordismLow

end
