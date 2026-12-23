/-
Coordinates of space on the image of a tube about a knot.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Tube

/-!
# A tube read in space

A tube about a knot is read as a map of space: the first coordinate runs along the knot and the
other two are those of the disc. This map is a local diffeomorphism with a period in the first
coordinate, so a diffeomorphism of an open set on which it is injective gives a chart.

## Main definitions and results

* `Bridge.tubeParam T`: the tube as a map of space;
* `Bridge.tubeParam_eq_iff`: the points with one image differ by a period;
* `Bridge.exists_chart_of_isLocalDiffeomorph`: the charts given by the map.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The first coordinate and the other two as a complex number. -/
def tubeCoords : E3 ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, ⟨y 1, y 2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c y => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      invFun := fun p => WithLp.toLp 2 ![p.1, p.2.re, p.2.im]
      left_inv := fun y => by ext l; fin_cases l <;> rfl
      right_inv := fun p => rfl }

/-- The first coordinate is the one along the knot. -/
@[simp]
theorem tubeCoords_fst (y : E3) : (tubeCoords y).1 = y 0 := rfl

/-- The others are those of the disc. -/
@[simp]
theorem tubeCoords_snd (y : E3) : (tubeCoords y).2 = ⟨y 1, y 2⟩ := rfl

/-- The squared distance from the core in the disc. -/
theorem norm_sq_tubeCoords (y : E3) : ‖(tubeCoords y).2‖ ^ 2 = radialSq y := by
  rw [tubeCoords_snd, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, radialSq]
  ring

/-- The translation along the knot by `k` periods. -/
def periodShift (k : ℤ) (y : E3) : E3 := y + (k * (2 * π)) • EuclideanSpace.single 0 1

/-- A translation by periods changes the first coordinate only. -/
theorem periodShift_apply (k : ℤ) (y : E3) :
    periodShift k y 0 = y 0 + k * (2 * π) ∧ periodShift k y 1 = y 1 ∧ periodShift k y 2 = y 2 := by
  simp [periodShift]

/-- A translation by periods keeps the distance from the axis. -/
@[simp]
theorem radialSq_periodShift (k : ℤ) (y : E3) : radialSq (periodShift k y) = radialSq y := by
  simp [radialSq, periodShift_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {L : Knot.Link (𝓡 3) M 1}
  (T : Knot.Tube L)

/-- The tube as a map of space. -/
def tubeParam (y : E3) : M := T 0 (tubeCoords y)

/-- The tube is smooth. -/
theorem contMDiff_tubeParam : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeParam T) :=
  (T.contMDiff_self 0).comp tubeCoords.contDiff.contMDiff

/-- The differential of the tube is bijective. -/
theorem bijective_differential_tubeParam (y : E3) :
    Bijective (differential (𝓡 3) (𝓡 3) (tubeParam T) y) := by
  have h : differential (𝓡 3) (𝓡 3) (tubeParam T) y =
      ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (tubeCoords y)) : (ℝ × ℂ) →L[ℝ] E3).comp
        (tubeCoords : E3 →L[ℝ] ℝ × ℂ) :=
    (((T.contMDiff_self 0).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      tubeCoords.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [h]
  exact (T.mfderiv_self_bijective 0 _).comp tubeCoords.bijective

/-- Two points have one image exactly when they differ by periods. -/
theorem tubeParam_eq_iff {y y' : E3} :
    tubeParam T y = tubeParam T y' ↔ ∃ k : ℤ, periodShift k y' = y := by
  rw [tubeParam, tubeParam, ← Prod.mk.eta (p := tubeCoords y),
    ← Prod.mk.eta (p := tubeCoords y'), T.apply_eq_iff]
  simp only [tubeCoords_fst, tubeCoords_snd, Complex.mk.injEq, true_and]
  refine ⟨fun ⟨⟨h1, h2⟩, k, hk⟩ => ⟨k, ?_⟩, ?_⟩
  · ext l
    fin_cases l
    · simp only [Fin.zero_eta, (periodShift_apply k y').1]
      linarith
    · simpa [periodShift_apply] using h1.symm
    · simpa [periodShift_apply] using h2.symm
  · rintro ⟨k, rfl⟩
    exact ⟨⟨(periodShift_apply k y').2.1, (periodShift_apply k y').2.2⟩, k,
      by rw [(periodShift_apply k y').1]; ring⟩

/-- The translations by periods keep the map. -/
theorem tubeParam_periodShift (k : ℤ) (y : E3) : tubeParam T (periodShift k y) = tubeParam T y :=
  (tubeParam_eq_iff T).2 ⟨k, rfl⟩

/-- The closed tube consists of the points over the closed unit disc. -/
theorem tubeParam_mem_closedTube_iff {y : E3} :
    tubeParam T y ∈ T.closedTube ↔ radialSq y ≤ 1 := by
  rw [← norm_sq_tubeCoords, pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  constructor
  · intro h
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h
    have e : w = (tubeCoords y).2 :=
      (T.injective (t := (tubeCoords y).1) (w' := (tubeCoords y).2) he).2.1
    rw [← e]
    exact mem_closedBall_zero_iff.1 hw
  · exact fun h => mem_iUnion.2 ⟨0, tubeCoords y, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩

/-- Every point of the closed tube is a value of the map over the closed unit disc. -/
theorem exists_of_mem_closedTube {x : M} (hx : x ∈ T.closedTube) :
    ∃ y, radialSq y ≤ 1 ∧ tubeParam T y = x := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e : tubeParam T (tubeCoords.symm p) = T 0 p := by simp [tubeParam]
  exact ⟨_, (tubeParam_mem_closedTube_iff T).1 (e ▸ hx), e⟩

/-- A set with first coordinates within less than one period is mapped injectively. -/
theorem injOn_tubeParam {W : Set E3} {a : ℝ} (hW : ∀ y ∈ W, |y 0 - a| < π) :
    InjOn (tubeParam T) W := by
  intro y hy y' hy' h
  obtain ⟨k, hk⟩ := (tubeParam_eq_iff T).1 h
  have e := congrArg (fun z : E3 => z 0) hk
  simp only [(periodShift_apply k y').1] at e
  have h₁ := abs_lt.1 (hW y hy)
  have h₂ := abs_lt.1 (hW y' hy')
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      nlinarith [pi_pos]
  subst hk0
  simpa [periodShift] using hk.symm

variable [IsManifold (𝓡 3) ∞ M]

/-- The tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeParam : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (tubeParam T) :=
  fun y => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun z => (contMDiff_tubeParam T) z) (bijective_differential_tubeParam T y)

omit T in
/-- An injective local diffeomorphism followed backwards by a diffeomorphism of its domain gives a
chart, in which the image of a vector is read through the derivative of the latter. -/
theorem exists_chart_of_isLocalDiffeomorph {Φ : E3 → M}
    (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) {W : Set E3} (hW : IsOpen W) (hinj : InjOn Φ W)
    {θ : E3 → E3} (hθ : ContDiffOn ℝ ∞ θ W) (hθi : InjOn θ W)
    (hθd : ∀ y ∈ W, Bijective (fderiv ℝ θ y)) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ψ.source = Φ '' W ∧ ∀ y ∈ W,
      ψ (Φ y) = θ y ∧ ∀ v, differential (𝓡 3) (𝓡 3) ψ (Φ y) (differential (𝓡 3) (𝓡 3) Φ y v) =
        fderiv ℝ θ y v := by
  have : Nonempty M := ⟨Φ 0⟩
  set f : M → E3 := θ ∘ invFunOn Φ W
  have hf : ∀ y ∈ W, f (Φ y) = θ y := fun y hy =>
    congrArg θ (hinj.leftInvOn_invFunOn hy)
  have hfs : ∀ y ∈ W, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (Φ y) := fun y hy => by
    have h := (contMDiffAt_invFunOn_of_injOn hW hinj hy (hΦ y)).1
    refine ContMDiffAt.comp (Φ y) ?_ h
    rw [hinj.leftInvOn_invFunOn hy]
    exact (hθ.contDiffAt (hW.mem_nhds hy)).contMDiffAt
  have hd : ∀ y ∈ W, ∀ v, differential (𝓡 3) (𝓡 3) f (Φ y)
      (differential (𝓡 3) (𝓡 3) Φ y v) = fderiv ℝ θ y v := fun y hy v => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) θ y = mfderiv (𝓡 3) (𝓡 3) (f ∘ Φ) y :=
      Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hW.mem_nhds hy) fun z hz => (hf z hz).symm)
    rw [mfderiv_eq_fderiv, mfderiv_comp y ((hfs y hy).mdifferentiableAt (by simp))
      (hΦ.contMDiff.mdifferentiableAt (by simp))] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hO : IsOpen (Φ '' W) := hΦ.isOpenMap W hW
  have hfi : InjOn f (Φ '' W) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hf a ha, hf b hb] at h
    rw [hθi ha hb h]
  have hfc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (Φ '' W) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hfs y hy).contMDiffWithinAt
  have hfb : ∀ x ∈ Φ '' W, Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := by
    rintro _ ⟨y, hy, rfl⟩
    have hs : Surjective (differential (𝓡 3) (𝓡 3) f (Φ y)) := fun w => by
      obtain ⟨v, rfl⟩ := (hθd y hy).2 w
      exact ⟨_, hd y hy v⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (differential (𝓡 3) (𝓡 3) f (Φ y)).toLinearMap)).2 hs, hs⟩
  set ψ : OpenPartialHomeomorph M E3 :=
    { toPartialEquiv := hfi.toPartialEquiv f (Φ '' W)
      open_source := hO
      open_target := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← (map_nhds_and_contMDiffAt_invFunOn hO hfc hfi hx (hfb x hx)).1]
        exact image_mem_map (hO.mem_nhds hx)
      continuousOn_toFun := hfc.continuousOn
      continuousOn_invFun := by
        rintro _ ⟨x, hx, rfl⟩
        exact (map_nhds_and_contMDiffAt_invFunOn hO hfc hfi hx
          (hfb x hx)).2.continuousAt.continuousWithinAt }
  refine ⟨ψ, ψ.mem_maximalAtlas_of_contMDiffOn hfc ?_, rfl, fun y hy => ⟨hf y hy, hd y hy⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (map_nhds_and_contMDiffAt_invFunOn hO hfc hfi hx (hfb x hx)).2.contMDiffWithinAt

end Bridge

end
