/-
The constant triangle at the crossing of three lines of the plane for the complex structure.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleIndex
import Canon.Lemmas.FloerApplications.Signs.Triangle.RigidSign
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The constant triangle in the plane is rigid

For the complex structure the linearised operator of the constant triangle is, in the turning
frame, the normal form of the potential `i ∂θ/∂s - ∂θ/∂t`.  Its index is zero.  The cube of a
solution, read in the standard frame, is holomorphic, real on the edges and zero at the corners,
hence zero by the maximum modulus; so the operator is bijective.

## Main results

* `FarFloer.ContactIndependence.TrianglePlane.isTriangleLinearization_flat`: the linearisation.
* `FarFloer.ContactIndependence.TrianglePlane.bijOn_flat`: it is bijective.
* `FarFloer.ContactIndependence.TrianglePlane.triangleModuli_flat`: no other triangle is in its
  class.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (scalarMul scalarMul_apply scalarMul_comp scalarL diagI
  frameInChart_eq_line convergesAtEnd_congr_tail)

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-! ### Functions real on the boundary -/

/-- A function holomorphic in a bounded open set, continuous up to the boundary and of small
imaginary part there, has small imaginary part inside. -/
theorem abs_im_le_of_frontier {g : ℂ → ℂ} {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hg : DiffContOnCl ℂ g U) {ε : ℝ} (hε : ∀ z ∈ frontier U, |(g z).im| ≤ ε) {z : ℂ}
    (hz : z ∈ U) : |(g z).im| ≤ ε := by
  have key : ∀ c : ℂ, c = I ∨ c = -I → ‖cexp (c * g z)‖ ≤ Real.exp ε := fun c hc =>
    norm_le_of_forall_mem_frontier_norm_le hU
      (Complex.differentiable_exp.comp_diffContOnCl (hg.const_smul c))
      (fun w hw => by
        simp only [Function.comp, Pi.smul_apply, smul_eq_mul, norm_exp, Real.exp_le_exp]
        rcases hc with rfl | rfl <;> simp <;> linarith [abs_le.1 (hε w hw)])
      (subset_closure hz)
  have h1 := key I (Or.inl rfl)
  have h2 := key (-I) (Or.inr rfl)
  simp [norm_exp] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A holomorphic function with real values on a connected open set is constant. -/
theorem eqOn_const_of_im_eq_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hg : DifferentiableOn ℂ g U) (him : ∀ z ∈ U, (g z).im = 0) :
    ∃ c : ℂ, ∀ z ∈ U, g z = c := by
  refine hU.exists_is_const_of_fderiv_eq_zero hc hg fun z hz => ?_
  have hd := (hg z hz).differentiableAt (hU.mem_nhds hz)
  have h0 : HasFDerivAt (fun w => (g w).im)
      (imCLM.comp ((fderiv ℂ g z).restrictScalars ℝ)) z :=
    imCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  have h1 : HasFDerivAt (fun w => (g w).im) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hz) fun w hw => him w hw)
  refine ContinuousLinearMap.ext fun w => ?_
  have e : ∀ v : ℂ, (fderiv ℂ g z v).im = 0 := fun v => DFunLike.congr_fun (h0.unique h1) v
  have e1 := e (I * w)
  rw [← smul_eq_mul, map_smul, smul_eq_mul, I_mul_im] at e1
  exact Complex.ext e1 (e w)

/-! ### The turning potential -/

/-- The complex structure of the plane, constant. -/
abbrev flatFamily : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun _ _ => Gauge.mulI 1

/-- The term of order zero of the linearised equation in the turning frame. -/
def turningPotential (p : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  scalarMul (I * (fderivWithin ℝ turningAngle HeegaardFloer.strip p (1, 0) : ℝ) -
    (fderivWithin ℝ turningAngle HeegaardFloer.strip p (0, 1) : ℝ))

theorem triangleStrip_mem_nhdsWithin {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
  inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)

theorem uniqueDiffOn_triangleStrip : UniqueDiffOn ℝ triangleStrip :=
  (TR.uniqueDiffOn_strip).inter isOpen_compl_singleton

theorem differentiableWithinAt_turningAngle {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    DifferentiableWithinAt ℝ turningAngle HeegaardFloer.strip p :=
  ((contDiffOn_turningAngle.differentiableOn (by simp)) p hp).mono_of_mem_nhdsWithin
    (triangleStrip_mem_nhdsWithin hp)

theorem contDiffOn_turningPotential : ContDiffOn ℝ ∞ turningPotential triangleStrip := by
  have h := contDiffOn_turningAngle.fderivWithin (m := ∞) uniqueDiffOn_triangleStrip le_rfl
  have he : ∀ p ∈ triangleStrip,
      fderivWithin ℝ turningAngle HeegaardFloer.strip p =
        fderivWithin ℝ turningAngle triangleStrip p := fun p hp =>
    (fderivWithin_inter (isOpen_compl_singleton.mem_nhds hp.2)).symm
  have hv : ∀ v : ℝ × ℝ, ContDiffOn ℝ ∞
      (fun p => (fderivWithin ℝ turningAngle HeegaardFloer.strip p v : ℂ)) triangleStrip :=
    fun v => (ofRealCLM.contDiff.comp_contDiffOn (h.clm_apply contDiffOn_const)).congr
      fun p hp => by rw [he p hp]; rfl
  exact scalarL.contDiff.comp_contDiffOn ((contDiffOn_const.mul (hv _)).sub (hv _))

/-- Where the angle is affine in `s` the potential is its speed. -/
theorem turningPotential_of_eventuallyEq {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) {c e : ℝ}
    (h : turningAngle =ᶠ[𝓝[HeegaardFloer.strip] p] fun q => c + e * q.1) :
    turningPotential p = diagI fun _ => e := by
  have hd : HasFDerivWithinAt (fun q : ℝ × ℝ => c + e * q.1)
      (e • ContinuousLinearMap.fst ℝ ℝ ℝ) HeegaardFloer.strip p :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt).const_mul e).const_add c
  rw [turningPotential, h.fderivWithin_eq (h.self_of_nhdsWithin hp),
    hd.fderivWithin (TR.uniqueDiffOn_strip p hp), diagI_const]
  simp [mul_comm]

theorem turningPotential_sides {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    (p.2 < -1 → turningPotential p = diagI fun _ => -(π / 3)) ∧
      (1 < p.2 → turningPotential p = diagI fun _ => -(2 * (π / 3))) := by
  refine ⟨fun h => turningPotential_of_eventuallyEq hp (c := π / 3) ?_,
    fun h => turningPotential_of_eventuallyEq hp (c := 2 * (π / 3)) ?_⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds h)] with q hq
    rw [turningAngle_end.1 (le_of_lt (show q.2 < -1 from hq))]
    ring
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds h)] with q hq
    rw [turningAngle_end.2 (le_of_lt (show 1 < q.2 from hq))]
    ring

theorem exists_turningPotential_corner : ∃ R : ℝ, 1 ≤ R ∧ ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R →
    Signs.cornerPotential turningPotential q = diagI fun _ => -(π / 3) := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨max 1 (R₀ + 1), le_max_left _ _, fun q hq hqR => ?_⟩
  have hq0 : q.2 < 0 := by linarith [le_max_left 1 (R₀ + 1)]
  have hm := (Signs.cornerPoint_mem hq hq0).1
  set a := fderivWithin ℝ turningAngle HeegaardFloer.strip (cornerPoint q) (1, 0)
  set b := fderivWithin ℝ turningAngle HeegaardFloer.strip (cornerPoint q) (0, 1)
  have hev : turningAngle ∘ cornerPoint =ᶠ[𝓝[HeegaardFloer.strip] q]
      fun y => 2 * (π / 3) + -(π / 3) * y.1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_Iio.preimage
      continuous_snd).mem_nhds (show q ∈ Prod.snd ⁻¹' Iio (min 0 (-R₀)) from
        lt_min hq0 (by linarith [le_max_right 1 (R₀ + 1)])))] with y hy hy'
    have hy0 : y.2 < 0 := lt_of_lt_of_le hy' (min_le_left _ _)
    have hn := hR₀ y (by linarith [lt_of_lt_of_le (show y.2 < _ from hy') (min_le_right 0 (-R₀))])
    show turningAngle (cornerPoint y) = _
    rw [turningAngle, cornerCut_eq_one ((norm_fst_le _).trans hn.le) ((norm_snd_le _).trans hn.le),
      cornerCoordinate_cornerPoint hy0 hy.1]
    ring
  have hd : HasFDerivWithinAt (fun y : ℝ × ℝ => 2 * (π / 3) + -(π / 3) * y.1)
      ((-(π / 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) HeegaardFloer.strip q :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt).const_mul _).const_add _
  have h : ∀ v : ℝ × ℝ, -(π / 3) * v.1 =
      ((cornerDerivative q).re * v.1 - (cornerDerivative q).im * v.2) * a +
        ((cornerDerivative q).re * v.2 + (cornerDerivative q).im * v.1) * b := fun v => by
    have := Signs.fderivWithin_comp_cornerPoint hq hq0 (differentiableWithinAt_turningAngle hm) v
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hq),
      hd.fderivWithin (TR.uniqueDiffOn_strip q hq)] at this
    simpa [smul_eq_mul] using this
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  simp at h1 h2
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Signs.cornerPotential, ContinuousLinearMap.comp_apply, Signs.scaleBy_mulI_apply,
    diagI_const, turningPotential, scalarMul_apply, scalarMul_apply, smul_smul]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp <;> linarith

theorem exists_turningPotential_static : ∃ R : ℝ,
    Signs.IsTrianglePotential (fun _ => -(π / 3)) (fun _ => -(π / 3)) (fun _ => -(2 * (π / 3)))
      turningPotential ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ -R → turningPotential (s, t) = diagI fun _ => -(π / 3)) ∧
      (R ≤ t → turningPotential (s, t) = diagI fun _ => -(2 * (π / 3)))) ∧
    2 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
      Signs.cornerPotential turningPotential (s, t) = diagI fun _ => -(π / 3) := by
  obtain ⟨R, hR1, hR⟩ := exists_turningPotential_corner
  have hconst : ∀ (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (σ : ℤˣ),
      ConvergesAtEnd (fun _ => L) (fun _ => L) σ := fun L σ n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩
  refine ⟨max 2 R, ⟨contDiffOn_turningPotential, ?_, ?_, ?_⟩, fun s hs t => ⟨fun ht => ?_,
    fun ht => ?_⟩, le_max_left _ _, fun s hs t ht => hR (s, t) ⟨hs, mem_univ _⟩
      (by show t ≤ -R; linarith [le_max_right 2 R])⟩
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := 1) fun q hq h => ?_
    exact (turningPotential_sides hq).1 (by simp at h; linarith)
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := R) fun q hq h => ?_
    exact hR q hq (by simp at h; linarith)
  · refine convergesAtEnd_congr_tail (hconst _ _) (R₀ := 1) fun q hq h => ?_
    exact (turningPotential_sides hq).2 (by simpa using h)
  · exact (turningPotential_sides ⟨hs, mem_univ _⟩).1 (by linarith [le_max_left 2 R])
  · exact (turningPotential_sides ⟨hs, mem_univ _⟩).2 (by linarith [le_max_left 2 R])

theorem frameStructure_flat (S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (p : ℝ × ℝ) :
    frameStructure (planeRep S) flatFamily p = Gauge.mulI 1 :=
  ContinuousLinearMap.ext fun v => by
    show (exp (turningAngle p * I))⁻¹ • I • exp (turningAngle p * I) • v = I • v
    rw [smul_comm _ I, smul_smul (_⁻¹), inv_mul_cancel₀ (exp_ne_zero _), one_smul]

theorem triangleOperator_flat (S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    triangleOperator (planeRep S) flatFamily = Signs.triangleModelOperator S := by
  funext ξ p
  simp only [triangleOperator, Signs.triangleModelOperator, frameStructure_flat]
  rfl

/-- The derivative of a section read in the standard frame. -/
theorem fderiv_exp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ξ : ℝ × ℝ → F} {p : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ p) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q => exp (turningAngle q * I) • ξ q) p ∧
    fderiv ℝ (fun q => exp (turningAngle q * I) • ξ q) p w =
      exp (turningAngle p * I) • (fderiv ℝ ξ p w +
        ((fderivWithin ℝ turningAngle HeegaardFloer.strip p w : ℝ) * I : ℂ) • ξ p) := by
  have hn : HeegaardFloer.strip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have hm : p ∈ triangleStrip := ⟨⟨Ioo_subset_Icc_self hp.1, hp.2⟩, fun h => by
    rw [mem_singleton_iff.1 h] at hp; exact lt_irrefl (0 : ℝ) hp.1.1⟩
  have ht := (differentiableWithinAt_turningAngle hm).differentiableAt hn
  have h := (((ofRealCLM.hasFDerivAt.comp p ht.hasFDerivAt).mul_const I).cexp).smul hξ.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [fderivWithin_of_mem_nhds hn, show (fun q => exp (turningAngle q * I) • ξ q) =
    (fun q => exp (turningAngle q * I)) • ξ from rfl]
  erw [h.fderiv]
  simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]

theorem differentiableAt_section {d : ℕ} {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    p ∈ triangleStrip ∧ HeegaardFloer.strip ∈ 𝓝 p ∧ DifferentiableAt ℝ ξ p := by
  have hn : HeegaardFloer.strip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have hne : p ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl (0 : ℝ) hp.1.1
  have hm : p ∈ triangleStrip := ⟨mem_of_mem_nhds hn, hne⟩
  exact ⟨hm, hn, ((hξ.1.2.1.differentiableOn (by simp)) p hm).differentiableAt
    (Filter.inter_mem hn (isOpen_compl_singleton.mem_nhds hne))⟩

/-- **The linearised equation at the constant triangle.** -/
theorem isTriangleLinearization_flat :
    IsTriangleLinearization (planeRep turningPotential) flatFamily := by
  intro ξ hξ p hp
  obtain ⟨hm, hn, hd⟩ := differentiableAt_section hξ hp
  rw [frameInChart_eq_line, show (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ)
    ((planeRep turningPotential).map p) ((planeRep turningPotential).map p')) =
      fun _ => (0 : Fin 1 → ℂ) from funext fun _ => by
        simp [planeRep, StripRep.map, chartAt_self_eq]]
  simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, map_zero, add_zero]
  rw [triangleOperator_flat]
  simp only [Signs.triangleModelOperator, if_pos hm, fderivWithin_of_mem_nhds hn]
  show exp (turningAngle p * I) • (triangleWeight p •
      (fderiv ℝ ξ p (1, 0) + I • fderiv ℝ ξ p (0, 1) + turningPotential p (ξ p))) =
    triangleWeight p • (fderiv ℝ (fun q => exp (turningAngle q * I) • ξ q) p (1, 0) +
      I • fderiv ℝ (fun q => exp (turningAngle q * I) • ξ q) p (0, 1))
  rw [(fderiv_exp_smul hd hp _).2, (fderiv_exp_smul hd hp _).2, smul_comm (exp _),
    turningPotential, scalarMul_apply]
  funext k
  simp [fderivWithin_of_mem_nhds hn]
  linear_combination (-(triangleWeight p : ℂ) * (fderiv ℝ turningAngle p (0, 1) : ℝ) *
    exp (turningAngle p * I) * ξ p k) * I_mul_I

theorem isOverTriangle_flat :
    IsOverTriangle (planeRep turningPotential) flatFamily planeClass := by
  obtain ⟨R, hS, hR, hR2, hc⟩ := exists_turningPotential_static
  exact isOverTriangle_planeRep hS (by linarith)
    (fun s hs t => ⟨(hR s hs t).1, (hR s hs t).2, hc s hs t⟩) fun q _ _ => frameStructure_flat _ _

/-! ### Bijectivity -/

/-- The cube of the coordinate of a section in the standard frame. -/
def sectionCube (ξ : ℝ × ℝ → Fin 1 → ℂ) (z : ℂ) : ℂ :=
  (exp (turningAngle (equivRealProd z) * I) * ξ (equivRealProd z) 0) ^ 3

theorem exp_three_edge (θ : ℝ) (h : θ = 0 ∨ θ = π / 3 ∨ θ = 2 * (π / 3)) :
    (exp (θ * I) ^ 3).im = 0 := by
  rw [← exp_nat_mul, show ((3 : ℕ) : ℂ) * (θ * I) = ((3 * θ : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im]
  rcases h with rfl | rfl | rfl
  · simp
  · rw [show 3 * (π / 3) = π by ring, Real.sin_pi]
  · rw [show 3 * (2 * (π / 3)) = 2 * π by ring, Real.sin_two_pi]

/-- **The linearised operator has no kernel.** -/
theorem eq_zero_of_operator_eq_zero {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ triangleSections 1)
    (h0 : Signs.triangleModelOperator turningPotential ξ = 0) : ξ = 0 := by
  have hξ0 : ξ 0 = 0 := hξ.1.1 0 fun h => h.2 rfl
  set g := sectionCube ξ with hg
  set U : Set ℂ := Ioo 0 1 ×ℂ univ with hUdef
  have hUopen : IsOpen U := isOpen_Ioo.reProdIm isOpen_univ
  have hpt : ∀ z ∈ U, equivRealProd z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz =>
    ⟨hz.1, trivial⟩
  have hdiff : DifferentiableOn ℂ g U := by
    intro z hz
    set p := equivRealProd z with hp
    obtain ⟨hm, hn, hd⟩ := differentiableAt_section hξ (hpt z hz)
    have hd0 : DifferentiableAt ℝ (fun q => ξ q 0) p := differentiableAt_pi.1 hd 0
    have h1 : ∀ w, fderiv ℝ (fun q => ξ q 0) p w = fderiv ℝ ξ p w 0 := fun w => by
      rw [(hasFDerivAt_pi'.1 hd.hasFDerivAt 0).fderiv]; rfl
    set D := fderiv ℝ (fun q => exp (turningAngle q * I) • ξ q 0) p
    have e1 := (fderiv_exp_smul hd0 (hpt z hz) (1, 0)).2
    have e2 := (fderiv_exp_smul hd0 (hpt z hz) (0, 1)).2
    rw [h1] at e1 e2
    have heq := congrFun h0 p
    unfold Signs.triangleModelOperator at heq
    rw [if_pos hm] at heq
    replace heq := congrFun heq 0
    rw [fderivWithin_of_mem_nhds hn] at heq
    simp only [turningPotential, Pi.zero_apply, Pi.smul_apply, Pi.add_apply, Gauge.mulI_apply,
      scalarMul_apply, smul_eq_mul] at heq
    rw [smul_eq_zero_iff_right (Signs.triangleWeight_pos hm.2).ne'] at heq
    have hcr : D (0, 1) = I * D (1, 0) := by
      simp only [D, smul_eq_mul] at e1 e2 ⊢
      rw [e1, e2]
      linear_combination (-I * exp (turningAngle p * I)) * heq +
        (exp (turningAngle p * I) * fderiv ℝ ξ p (0, 1) 0) * I_mul_I
    have hF := (fderiv_exp_smul hd0 (hpt z hz) (1, 0)).1.hasFDerivAt.comp z
      equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
    have hL : ((ContinuousLinearMap.id ℂ ℂ).smulRight (D (1, 0))).restrictScalars ℝ =
        D.comp equivRealProdCLM.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun w => ?_
      show w • D (1, 0) = D (w.re, w.im)
      rw [show ((w.re, w.im) : ℝ × ℝ) = w.re • (1, 0) + w.im • (0, 1) by simp, map_add, map_smul,
        map_smul, hcr, real_smul, real_smul, smul_eq_mul]
      linear_combination (-D (1, 0)) * (re_add_im w)
    exact ((hasFDerivAt_of_restrictScalars ℝ hF hL).differentiableAt.pow 3).differentiableWithinAt
  have hnorm : ∀ z, ‖g z‖ = ‖ξ (equivRealProd z) 0‖ ^ 3 := fun z => by
    simp [g, sectionCube]
  obtain ⟨δ, hδ, C, R₁, hC⟩ := hξ.1.2.2.2.2 0
  have hzero : ∀ ε > 0, ∃ η > 0, ∀ p ∈ triangleStrip, ‖p‖ < η → ‖ξ p‖ ≤ ε := by
    intro ε hε
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|).eventually
        (ge_mem_nhds (by simpa using hε) : Iic ε ∈ 𝓝 (|C| * 0))))
    obtain ⟨η, hη, hη2, hηp⟩ := Signs.exists_cornerCoordinate_lt (max (max R₁ R₂) 1)
    refine ⟨η, hη, fun p hp hn => ?_⟩
    have hq := hηp p hp hn
    have hs : p.1 < 1 / 2 := ((le_abs_self _).trans_lt ((norm_fst_le p).trans_lt hn)).trans hη2
    have hqm := Signs.cornerCoordinate_mem hp hs
    have := hC (cornerCoordinate p) hqm.1 (by
      simp; linarith [le_max_left (max R₁ R₂) 1, le_max_left R₁ R₂])
    rw [norm_iteratedFDerivWithin_zero, Function.comp,
      Signs.cornerPoint_cornerCoordinate hp hs, sub_zero] at this
    refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_)
    refine le_trans ?_ (hR₂ |(cornerCoordinate p).2| ?_)
    · simp
    · rw [abs_of_neg (by linarith [le_max_right (max R₁ R₂) 1])]
      linarith [le_max_left (max R₁ R₂) 1, le_max_right R₁ R₂]
  have hcontp : ContinuousOn (fun p => (exp (turningAngle p * I) * ξ p 0) ^ 3)
      HeegaardFloer.strip := by
    intro p hp
    by_cases h : p = 0
    · subst h
      refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
      obtain ⟨η, hη, hηp⟩ := hzero (min 1 ε / 2) (by positivity)
      refine ⟨η, hη, fun q hq hqd => ?_⟩
      rw [hξ0]
      simp only [Pi.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        dist_zero_right, norm_pow, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      rw [dist_zero_right] at hqd
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hξ0, hε]
      have h1 := (norm_le_pi_norm (ξ q) 0).trans (hηp q ⟨hq, hq0⟩ hqd)
      calc ‖ξ q 0‖ ^ 3 ≤ ‖ξ q 0‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _)
            (by linarith [min_le_left 1 ε]) (by norm_num)
        _ < ε := by rw [pow_one]; linarith [min_le_right 1 ε]
    · have hm : p ∈ triangleStrip := ⟨hp, h⟩
      have hw : ContinuousWithinAt (fun p => (exp (turningAngle p * I) * ξ p 0) ^ 3)
          triangleStrip p :=
        ((((contDiffOn_turningAngle.continuousOn p hm).ofReal.mul_const I).cexp.mul
          ((continuous_apply 0).continuousAt.comp_continuousWithinAt
            (hξ.1.2.1.continuousOn p hm)))).pow 3
      exact hw.mono_of_mem_nhdsWithin (triangleStrip_mem_nhdsWithin hm)
  have hcont : ContinuousOn g (Icc 0 1 ×ℂ univ) :=
    hcontp.comp equivRealProdCLM.continuous.continuousOn fun z hz => ⟨hz.1, trivial⟩
  have hedge : ∀ t : ℝ, (g ⟨0, t⟩).im = 0 ∧ (g ⟨1, t⟩).im = 0 := by
    intro t
    have key : ∀ s : ℝ, (ξ (s, t) 0).im = 0 → (ξ (s, t) 0 ≠ 0 →
        turningAngle (s, t) = 0 ∨ turningAngle (s, t) = π / 3 ∨
          turningAngle (s, t) = 2 * (π / 3)) → (g ⟨s, t⟩).im = 0 := by
      intro s hr hθ
      show ((exp (turningAngle (s, t) * I) * ξ (s, t) 0) ^ 3).im = 0
      rcases eq_or_ne (ξ (s, t) 0) 0 with e | e
      · simp [e]
      · rw [mul_pow, mul_im, exp_three_edge _ (hθ e), zero_mul, add_zero,
          show ξ (s, t) 0 = ((ξ (s, t) 0).re : ℂ) from Complex.ext rfl (by simp [hr]),
          ← ofReal_pow, ofReal_im, mul_zero]
    refine ⟨key 0 ((hξ.2 t).1 0) fun e => ?_, key 1 ((hξ.2 t).2 0) fun _ =>
      Or.inl (turningAngle_one t)⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inr (Or.inl (turningAngle_zero.1 h))
    · exact absurd (by rw [h]; exact congrFun hξ0 0) e
    · exact Or.inr (Or.inr (turningAngle_zero.2 h))
  have hfar : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → R ≤ |z.im| → ‖g z‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, -, hR⟩ := Signs.exists_forall_norm_sub_le hξ.1.2.2.1
      (lt_min hε one_pos : (0 : ℝ) < min ε 1)
    obtain ⟨R', -, hR'⟩ := Signs.exists_forall_norm_sub_le hξ.1.2.2.2.1
      (lt_min hε one_pos : (0 : ℝ) < min ε 1)
    refine ⟨max R R', fun z hz hzR => ?_⟩
    have h : ‖ξ (equivRealProd z)‖ ≤ min ε 1 := by
      rcases le_abs'.1 hzR with h | h
      · simpa using hR (equivRealProd z) ⟨hz, trivial⟩
          (by simp; linarith [le_max_left R R'])
      · simpa using hR' (equivRealProd z) ⟨hz, trivial⟩
          (by simp; linarith [le_max_right R R'])
    have h1 := (norm_le_pi_norm (ξ (equivRealProd z)) 0).trans h
    rw [hnorm]
    calc ‖ξ (equivRealProd z) 0‖ ^ 3 ≤ ‖ξ (equivRealProd z) 0‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (h1.trans (min_le_right _ _)) (by norm_num)
      _ ≤ ε := by rw [pow_one]; exact h1.trans (min_le_left _ _)
  have him : ∀ z ∈ U, (g z).im = 0 := by
    intro z hz
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    obtain ⟨R, hR⟩ := hfar ε hε
    set T := max R (|z.im| + 1) with hT
    have hT0 : 0 < T := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine abs_im_le_of_frontier (U := Ioo 0 1 ×ℂ Ioo (-T) T)
      ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _))
      ⟨hdiff.mono fun w hw => ⟨hw.1, trivial⟩, hcont.mono ?_⟩ (fun w hw => ?_)
      ⟨hz.1, abs_lt.1 (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))⟩
    · rw [closure_reProdIm, closure_Ioo zero_ne_one]
      exact fun w hw => ⟨hw.1, trivial⟩
    · rw [frontier_reProdIm, closure_Ioo zero_ne_one, closure_Ioo (by linarith),
        frontier_Ioo zero_lt_one, frontier_Ioo (by linarith)] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, -⟩
      · refine (abs_im_le_norm _).trans (hR w h1 ?_)
        rcases h2 with h | h <;> rw [show w.im = _ from h] <;>
          simp only [abs_neg, abs_of_pos hT0] <;> exact le_max_left _ _
      · have e : w = ⟨w.re, w.im⟩ := rfl
        rcases h1 with h | h <;> rw [e, show w.re = _ from h]
        · simp [(hedge w.im).1, hε.le]
        · simp [(hedge w.im).2, hε.le]
  obtain ⟨c, hc⟩ := eqOn_const_of_im_eq_zero hUopen
    (show Convex ℝ U from ((convex_Ioo 0 1).linear_preimage reLm).inter
      (convex_univ.linear_preimage imLm)).isPreconnected hdiff him
  have hc0 : c = 0 := norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨R, hR⟩ := hfar ε hε
    rw [zero_add, ← hc ⟨1 / 2, R⟩ ⟨⟨by norm_num, by norm_num⟩, trivial⟩]
    exact hR ⟨1 / 2, R⟩ ⟨by norm_num, by norm_num⟩ (le_abs_self R))
  have hξU : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ξ p = 0 := fun p hp => funext fun k => by
    have e := hc (equivRealProd.symm p) ⟨by simpa using hp.1, trivial⟩
    rw [hc0] at e
    simp only [g, sectionCube, Equiv.apply_symm_apply, pow_eq_zero_iff, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_eq_zero, exp_ne_zero, false_or] at e
    rw [Subsingleton.elim k 0, e, Pi.zero_apply]
  funext p
  by_cases hp : p ∈ triangleStrip
  · have : (𝓝[Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ {0}ᶜ] p).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have hcl : p ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
        exact ⟨hp.1.1, trivial⟩
      rw [inter_comm]
      exact isOpen_compl_singleton.inter_closure ⟨hp.2, hcl⟩
    exact tendsto_nhds_unique ((hξ.1.2.1.continuousOn p hp).mono fun q (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ
      (univ : Set ℝ) ∩ {0}ᶜ) =>
        ⟨⟨Ioo_subset_Icc_self hq.1.1, trivial⟩, hq.2⟩)
      ((tendsto_const_nhds (x := (0 : Fin 1 → ℂ))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun q hq => (hξU q hq.1).symm))
  · exact hξ.1.1 p hp

/-- **The linearised operator of the constant triangle is bijective.** -/
theorem bijOn_flat :
    BijOn (triangleOperator (planeRep turningPotential) flatFamily) (triangleSections 1)
      (triangleTargets 1) := by
  obtain ⟨-, hS, -⟩ := exists_turningPotential_static
  have hR := Signs.realises_triangleModelMap isGeneric_first isGeneric_first isGeneric_last hS
  have hF := Signs.isFredholm_triangleModelMap hS isGeneric_first isGeneric_first isGeneric_last
  set L := Signs.triangleModelMap 1 turningPotential
  set R := Signs.triangleSpaces 1
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨u, rfl⟩ := hR.regular w 0 (by rw [hw, map_zero])
    have h1 := R.tgt_injective ((hR.comm u).symm.trans (hw.trans R.tgt.map_zero.symm))
    rw [show u = 0 from Subtype.ext (eq_zero_of_operator_eq_zero u.2 (congrArg Subtype.val h1)),
      map_zero]
  have hidx : L.toLinearMap.index = 0 := by
    rw [Signs.index_triangleModelMap isGeneric_first isGeneric_first isGeneric_last hS]
    have e1 : ⌊-(π / 3) / π⌋ = -1 := by
      rw [show -(π / 3) / π = -(1 / 3) by field_simp]; norm_num [Int.floor_eq_iff]
    have e2 : ⌊-(2 * (π / 3)) / π⌋ = -1 := by
      rw [show -(2 * (π / 3)) / π = -(2 / 3) by field_simp]; norm_num [Int.floor_eq_iff]
    simp [e1, e2]
  have hsurj : Function.Surjective L := by
    have hfin : FiniteDimensional ℝ (_ ⧸ L.range) := hF.finite_coker
    have hk : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.2 hinj
    rw [LinearMap.index] at hidx
    have hk0 : Module.finrank ℝ L.toLinearMap.ker = 0 := by rw [hk]; exact finrank_bot ℝ _
    rw [hk0, Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at hidx
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
      (Module.finrank_zero_iff.1 hidx))
  rw [triangleOperator_flat]
  refine ⟨fun u hu => hR.mapsTo ⟨u, hu⟩, fun u hu u' hu' e => ?_, fun f hf => ?_⟩
  · have : L (R.emb ⟨u, hu⟩) = L (R.emb ⟨u', hu'⟩) := by
      rw [hR.comm, hR.comm]
      exact congrArg R.tgt (Subtype.ext e)
    exact congrArg Subtype.val (R.emb_injective (hinj this))
  · obtain ⟨w, hw⟩ := hsurj (R.tgt ⟨f, hf⟩)
    obtain ⟨u, rfl⟩ := hR.regular w ⟨f, hf⟩ hw
    exact ⟨u, u.2, congrArg Subtype.val (R.tgt_injective ((hR.comm u).symm.trans hw))⟩

/-! ### The moduli -/

/-- Only the constant triangle is holomorphic in its class. -/
theorem triangleModuli_flat :
    triangleModuli 𝓘(ℝ, Fin 1 → ℂ) flatFamily planeClass = {ContinuousMap.const _ 0} := by
  refine Subset.antisymm ?_ ?_
  · rintro u ⟨⟨hx, -, -, hα, hβ, hγ⟩, -, hsm, hJ⟩
    set f : ℂ → ℂ := fun z => diskExtension u z 0
    have hval : ∀ z : ℂ, (hz : z ∈ Metric.closedBall (0 : ℂ) 1) →
        diskExtension u z = u ⟨z, hz⟩ := fun z hz => dif_pos hz
    have hsm' : ContDiffOn ℝ ∞ (diskExtension u) (Metric.ball 0 1) :=
      contMDiffOn_iff_contDiffOn.1 hsm
    have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by
      intro z hz
      have hdz := ((hsm'.differentiableOn (by simp)) z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
      have hj : fderiv ℝ (diskExtension u) z I = I • fderiv ℝ (diskExtension u) z 1 := by
        have := hJ z hz
        rw [mfderiv_eq_fderiv] at this
        exact this
      have hF := hasFDerivAt_pi'.1 hdz.hasFDerivAt 0
      have hL : ((ContinuousLinearMap.id ℂ ℂ).smulRight
          (fderiv ℝ (diskExtension u) z 1 0)).restrictScalars ℝ =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp
            (fderiv ℝ (diskExtension u) z) := by
        refine ContinuousLinearMap.ext fun w => ?_
        show w • fderiv ℝ (diskExtension u) z 1 0 = fderiv ℝ (diskExtension u) z w 0
        conv_rhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [Complex.real_smul]]
        rw [map_add, map_smul, map_smul, hj]
        simp only [Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
        linear_combination (-fderiv ℝ (diskExtension u) z 1 0) * (re_add_im w)
      exact (hasFDerivAt_of_restrictScalars ℝ hF hL).differentiableAt.differentiableWithinAt
    have hc : ContinuousOn f (Metric.closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_apply 0).comp u.continuous).congr fun z =>
        (congrFun (hval z z.2) 0).symm
    have hg : DiffContOnCl ℂ (fun z => f z ^ 3) (Metric.ball 0 1) :=
      ⟨hd.pow 3, by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hc.pow 3⟩
    have key : ∀ θ : ℝ, θ = 0 ∨ θ = π / 3 ∨ θ = 2 * (π / 3) → ∀ w : Fin 1 → ℂ,
        w ∈ lineAt θ → (w 0 ^ 3).im = 0 := by
      intro θ hθ w hw
      set c := exp (-(θ * I)) * w 0 with hcdef
      have hcim : c.im = 0 := hw
      rw [show w 0 = exp (θ * I) * c by
        rw [hcdef, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul],
        mul_pow, mul_im, exp_three_edge θ hθ, zero_mul, add_zero,
        show c = (c.re : ℂ) from Complex.ext rfl (by simp [hcim]), ← ofReal_pow, ofReal_im,
        mul_zero]
    have him : ∀ z ∈ Metric.ball (0 : ℂ) 1, ((fun z => f z ^ 3) z).im = 0 := fun z hz => by
      refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))
      refine abs_im_le_of_frontier Metric.isBounded_ball hg (fun w hw => ?_) hz
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hwm : w ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hw.le]
      simp only [f, hval w hwm]
      rcases le_total 0 w.re with h | h
      · rw [key 0 (Or.inl rfl) _ (hα ⟨w, hwm⟩ hw h), abs_zero]
      · rcases le_total w.im 0 with h' | h'
        · rw [key _ (Or.inr (Or.inl rfl)) _ (hβ ⟨w, hwm⟩ hw h h'), abs_zero]
        · rw [key _ (Or.inr (Or.inr rfl)) _ (hγ ⟨w, hwm⟩ hw h h'), abs_zero]
    obtain ⟨c, hc'⟩ := eqOn_const_of_im_eq_zero Metric.isOpen_ball
      (convex_ball _ _).isPreconnected hg.differentiableOn him
    have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z ^ 3 = c := by
      have := EqOn.of_subset_closure (fun z hz => hc' z hz) (hc.pow 3) continuousOn_const
        Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
      exact this
    have hI : (-I : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hc0 : c = 0 := by
      rw [← hball (-I) hI]
      simp [f, hval _ hI, hx ⟨-I, hI⟩ rfl]
    refine ContinuousMap.ext fun z => funext fun k => ?_
    have := hball z z.2
    rw [hc0, pow_eq_zero_iff (by norm_num)] at this
    rw [Subsingleton.elim k 0, ← congrFun (hval z z.2) 0]
    exact this
  · rintro u rfl
    refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => (lineForm 0).map_zero,
      fun _ _ _ _ => (lineForm _).map_zero, fun _ _ _ _ => (lineForm _).map_zero⟩, rfl, ?_, ?_⟩
    · exact (contMDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun z _ => by simp [diskExtension]
    · intro z hz
      have e : diskExtension (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) (0 : Fin 1 → ℂ)) =
          fun _ => 0 := by funext z; simp [diskExtension]
      rw [e, mfderiv_const]
      exact (map_zero (Gauge.mulI 1)).symm

end FarFloer.ContactIndependence.TrianglePlane

end
