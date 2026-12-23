/-
Disks in the plane between the real axis and a curve with a continuous tangent direction.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# The real axis and a transversal curve

Let a subset `B` of the plane have at each point a tangent line of direction `exp (i φ)`, the
angle `φ` being continuous along `B`.  The Maslov index of every class of Whitney disks between
the real axis and `B` depends on the two corners alone, and the multiplicity is zero at every
point from which a vertical ray upwards misses both curves.

## Main results

* `FloerAnalysis.PlaneTransversal.isMaslovIndex_iff`: the index of every class.
* `FloerAnalysis.PlaneTransversal.multiplicity_eq_zero`: multiplicities below a free ray.
* `FloerAnalysis.PlaneTransversal.levelCount_zero_path`: the zero path counts no disk.
-/

open scoped Manifold ContDiff Real Topology

open Complex HeegaardFloer HeegaardFloer.PlaneModel Metric Set
open ModelDisk (circlePt)

noncomputable section

namespace FloerAnalysis.PlaneTransversal

/-- The real axis, as a family of one curve. -/
abbrev axisFamily : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.im = 0}

/-- The plane and its first symmetric product. -/
abbrev Φ : (Fin 1 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 :=
  CoefficientDiffeomorph.plane ω

/-- The set `B` has the tangent line of direction `exp (i φ p)` at each of its points `p`, and
`φ` is continuous on `B`. -/
structure HasAngle (B : Set ℂ) (φ : ℂ → ℝ) : Prop where
  /-- The angle is continuous along the curve. -/
  continuousOn : ContinuousOn φ B
  /-- The tangent vectors are the real multiples of the direction. -/
  isTangentVector_iff : ∀ p ∈ B, ∀ τ,
    IsTangentVector B p τ ↔ ∃ r : ℝ, τ = r * Complex.exp (φ p * I)

variable {B : Set ℂ} {φ : ℂ → ℝ}

/-- A direction of sine other than zero is independent of the axis. -/
theorem im_direction_ne_zero {x : ℂ} (h : Real.sin (φ x) ≠ 0) :
    (Complex.exp (φ x * I) / 1).im ≠ 0 := by
  rwa [div_one, Complex.exp_ofReal_mul_I_im]

/-- The Maslov index of a disk of the plane between the axis and `B`. -/
theorem hasMaslovIndex_iff (hB : HasAngle B φ) {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} B x y u) (hsx : Real.sin (φ x) ≠ 0)
    (hsy : Real.sin (φ y) ≠ 0) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => B) (fun _ => x) (fun _ => y)
      (planeDisk u) μ ↔
      π * μ = φ x - φ y + (lineAngle 1 (Complex.exp (φ y * I)) -
        lineAngle 1 (Complex.exp (φ x * I))) := by
  have hπ := Real.pi_pos
  have hα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), (u (circlePt t)).im = 0 := fun t ht =>
    hu.2.2.1 _ (ModelDisk.norm_circlePt t)
      (by rw [ModelDisk.re_circlePt]; exact cos_nonneg_of_mem ht)
  have hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), u (circlePt t) ∈ B := fun t ht =>
    hu.2.2.2 _ (ModelDisk.norm_circlePt t)
      (by rw [ModelDisk.re_circlePt]; exact cos_nonpos_of_mem ht)
  have hy : u (circlePt (π / 2)) = y := hu.2.1 _ ModelDisk.coe_circlePt_pi_div_two
  have hx : u (circlePt (3 * π / 2)) = x := hu.1 _ coe_circlePt_three_pi_div_two
  have hxB : x ∈ B := hx ▸ hβ _ ⟨by linarith, le_rfl⟩
  have hyB : y ∈ B := hy ▸ hβ _ ⟨le_rfl, by linarith⟩
  have hxA : x.im = 0 := by
    rw [← hu.1 (circlePt (-(π / 2))) ModelDisk.coe_circlePt_neg_pi_div_two]
    exact hα _ ⟨le_rfl, by linarith⟩
  have hyA : y.im = 0 := hy ▸ hα _ ⟨by linarith, le_rfl⟩
  have hg : ContinuousOn (fun t => 2 * φ (u (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) :=
    continuousOn_const.mul
      (hB.continuousOn.comp (u.continuous.comp ModelDisk.continuous_circlePt).continuousOn hβ)
  have hsq : ∀ t, Complex.exp (φ (u (circlePt t)) * I) ^ 2 =
      Complex.exp (((2 * φ (u (circlePt t)) : ℝ) : ℂ) * I) := fun t => by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hcx : ∀ {Θ}, IsCornerAngle (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => B) (fun _ => x) Θ ↔
      Θ = lineAngle 1 (Complex.exp (φ x * I)) :=
    isCornerAngle_iff_of hxA (fun τ => isTangentVector_real_iff_exists hxA)
      (hB.isTangentVector_iff x hxB) (im_direction_ne_zero hsx)
  have hcy : ∀ {Θ}, IsCornerAngle (fun p : Fin 1 → ℂ => p) axisFamily (fun _ => B) (fun _ => y) Θ ↔
      Θ = lineAngle 1 (Complex.exp (φ y * I)) :=
    isCornerAngle_iff_of hyA (fun τ => isTangentVector_real_iff_exists hyA)
      (hB.isTangentVector_iff y hyB) (im_direction_ne_zero hsy)
  have h1 : (1 : ℂ) ^ 2 = Complex.exp (((0 : ℝ) : ℂ) * I) := by simp
  constructor
  · intro h
    have key := two_pi_mul_eq_of_hasMaslovIndex h (vα := fun _ => 1)
      (vβ := fun t => Complex.exp (φ (u (circlePt t)) * I)) (gα := fun _ => 0)
      (gβ := fun t => 2 * φ (u (circlePt t))) continuousOn_const hg
      (fun t ht => ⟨fun τ => (isTangentVector_real_iff_exists (hα t ht)).1, h1⟩)
      (fun t ht => ⟨fun τ => (hB.isTangentVector_iff _ (hβ t ht) τ).1, hsq t⟩)
      (fun _ => hcx.1) (fun _ => hcy.1)
    rw [hx, hy] at key
    linarith
  · intro h
    refine hasMaslovIndex_of (vα := fun _ => 1)
      (vβ := fun t => Complex.exp (φ (u (circlePt t)) * I)) (gα := fun _ => 0)
      (gβ := fun t => 2 * φ (u (circlePt t))) continuousOn_const hg
      (fun t ht => ⟨hα t ht, (isTangentVector_real_iff_exists (hα t ht)).2 ⟨1, by simp⟩, h1⟩)
      (fun t ht => ⟨hβ t ht, (hB.isTangentVector_iff _ (hβ t ht) _).2 ⟨1, by simp⟩, hsq t⟩)
      (hcx.2 rfl) (hcy.2 rfl) ?_
    rw [hx, hy]
    linarith

/-- Every class of Whitney disks in the first symmetric product of the plane has the index of
its corners, and no other. -/
theorem isMaslovIndex_iff (hB : HasAngle B φ) {x y : ℂ} (hsx : Real.sin (φ x) ≠ 0)
    (hsy : Real.sin (φ y) ≠ 0)
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => B) (Φ fun _ => x) (Φ fun _ => y))
    (μ : ℤ) :
    IsMaslovIndex axisFamily (fun _ => B) ψ μ ↔
      π * μ = φ x - φ y + (lineAngle 1 (Complex.exp (φ y * I)) -
        lineAngle 1 (Complex.exp (φ x * I))) := by
  obtain ⟨ξ, rfl⟩ := (MaslovTransport.classEquiv Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) (fun _ => x)
    fun _ => y).surjective ψ
  refine (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) ξ μ).trans ?_
  constructor
  · rintro ⟨U, hU, -, hμ⟩
    rw [← planeDisk_eval U] at hU hμ
    exact (hasMaslovIndex_iff hB (isWhitneyDisk_planeDisk_iff.1 hU) hsx hsy).1 hμ
  · intro h
    induction ξ using Quot.ind with
    | _ uh =>
      obtain ⟨U, hU⟩ := uh
      refine ⟨U, hU, rfl, ?_⟩
      rw [← planeDisk_eval U] at hU ⊢
      exact (hasMaslovIndex_iff hB (isWhitneyDisk_planeDisk_iff.1 hU) hsx hsy).2 h

/-- At a point from which the vertical ray upwards misses the axis and `B` every multiplicity is
zero. -/
theorem multiplicity_eq_zero {x y p : ℂ} (hp : ∀ t : ℝ, 0 ≤ t → p.im + t ≠ 0)
    (hpB : ∀ t : ℝ, 0 ≤ t → p + t * I ∉ B)
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => B) (Φ fun _ => x) (Φ fun _ => y))
    (n : ℤ) (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => B) p ψ n) :
    n = 0 := by
  obtain ⟨ξ, rfl⟩ := (MaslovTransport.classEquiv Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) (fun _ => x)
    fun _ => y).surjective ψ
  obtain ⟨U, hU, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => B) p ξ n).1 h
  rw [← planeDisk_eval U] at hU
  have hu := isWhitneyDisk_planeDisk_iff.1 hU
  set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have hw := hasWinding_of_hasMultiplicity_eval hn
  let F : ℝ → ℂ → ℂ := fun s z => (1 - s : ℝ) * (diskExtension u z - p) + s * -I
  have hF : ModelDisk.HasWinding (F 1) n := by
    refine MultiplicityUnique.hasWinding_of_homotopy ?_ (fun s hs z hz h0 => ?_)
      (hw.congr fun z _ => by simp [F]; rfl)
    · have hc := ((continuousOn_diskExtension_sub u p).mono sphere_subset_closedBall).comp
        (f := Prod.snd) continuousOn_snd (fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) => hq.2)
      exact (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) hc).add
        (Continuous.continuousOn (by fun_prop))
    · rcases eq_or_ne s 1 with rfl | hs1
      · simp [F] at h0
      have hs' : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 hs1)
      have hw' : diskExtension u z = p + (s / (1 - s) : ℝ) * I := by
        have hne : ((1 - s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs'.ne'
        simp only [F] at h0
        rw [ofReal_div]
        field_simp
        linear_combination h0
      have ht : 0 ≤ s / (1 - s) := div_nonneg hs.1 hs'.le
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [diskExtension, dif_pos hz'] at hw'
      rcases le_total 0 z.re with hre | hre
      · have h1 := hu.2.2.1 ⟨z, hz'⟩ hz hre
        rw [hw'] at h1
        replace h1 : (p + (s / (1 - s) : ℝ) * I).im = 0 := h1
        rw [Complex.add_im, Complex.mul_im] at h1
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1
        exact hp _ ht (by linarith)
      · exact hpB _ ht (hw' ▸ hu.2.2.2 ⟨z, hz'⟩ hz hre)
  have h0 : ModelDisk.HasWinding (F 1) 0 :=
    (ModelDisk.hasWinding_const (neg_ne_zero.2 I_ne_zero)).congr fun z _ => by simp [F]
  exact hF.unique h0

/-- The zero path is no path of almost complex structures, so it counts no disk. -/
theorem levelCount_zero_path (a b : Fin 1 → Set ℂ) (z : ℂ) (x y : SymmetricProductSpace ℂ 1)
    (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b z
      (fun _ _ => (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) x y n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun ψ => ?_
  split_ifs
  · suffices h0 : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ _ => (0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (torus.model SymmetricProductSpace.mk a)
        (torus.model SymmetricProductSpace.mk b) x y ψ = ∅ from
      (congrArg (fun T => ((Set.ncard T : ℕ) : ZMod 2)) h0).trans (by simp)
    refine Set.eq_empty_of_forall_notMem ?_
    rintro O ⟨u, ⟨hJ, -⟩, -⟩
    have h := hJ.1 0 (by simp) x (fun _ : Fin 1 => (1 : ℂ))
    have h' := congrFun h 0
    exact one_ne_zero (α := ℂ) (neg_eq_zero.1 (h'.symm.trans rfl))
  · rfl

end FloerAnalysis.PlaneTransversal

end
