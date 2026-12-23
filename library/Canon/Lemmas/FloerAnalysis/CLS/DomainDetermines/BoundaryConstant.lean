/-
A class with constant domain has a representative with constant boundary.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Collar
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# The boundary of a class with constant domain

A class of Whitney disks from a generator to itself whose domain is constant passes no point of
the curves in total, so its boundary angles return to their first values.  The straight homotopy of
the angles deforms the boundary to the generator through Whitney disks.

## Main results

* `FloerAnalysis.DomainDetermines.crossCount_add_int_mul`: passages of whole turns.
* `FloerAnalysis.DomainDetermines.exists_homotopicWith_boundary_const`: the deformation.
-/

open Set Metric HeegaardFloer
open scoped Real unitInterval

noncomputable section

namespace FloerAnalysis.DomainDetermines

/-- A whole number of turns passes every angle that many times. -/
theorem crossCount_add_int_mul (θ s : ℝ) (m : ℤ) : crossCount θ s (s + m * (2 * π)) = m := by
  have e : (s + m * (2 * π) - θ) / (2 * π) = (s - θ) / (2 * π) + m := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [crossCount, e, Int.floor_add_intCast, add_sub_cancel_left]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [Nonempty S] in
/-- Every curve has an angle off the crossing family. -/
theorem exists_angle_notMem (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) (k : Fin d) :
    ∃ θ : ℝ, ∀ j, a k (Circle.exp θ) ∉ range (b j) := by
  have hF := (finite_iUnion fun j : Fin d => finite_crossings ha hb hab k j).image Prod.fst
  have hinf : (Circle.exp '' Ioo (0 : ℝ) 1).Infinite := by
    refine (Ioo_infinite zero_lt_one).image fun s hs t ht h => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : |(m : ℝ) * (2 * π)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2],
      by linarith [hs.2, ht.1]⟩
    have h2 : m = 0 := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.two_le_pi]
    simpa [h2] using hm
  obtain ⟨z, ⟨θ, -, rfl⟩, hz⟩ := hinf.exists_notMem_finite hF
  refine ⟨θ, fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), mem_iUnion.2 ⟨j, ht.symm⟩, rfl⟩⟩

variable {x : SymmetricProductSpace S d}

/-- A disk from `x` to `x` that winds the same number of times about all points off the curves is
homotopic through Whitney disks to one with constant boundary. -/
theorem exists_homotopicWith_boundary_const (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x u)
    {n : ℤ}
    (h0 : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u n) :
    ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x v ∧
      u.HomotopicWith v (IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = x := by
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  have hπ' := ModelDisk.pi_div_two_le_three_pi_div_two
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hI : diskExtension u Complex.I = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hmI : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  have hxT : x ∈ torus (range ∘ a) ∧ x ∈ torus (range ∘ b) := by
    rw [← hu.1 ⟨-Complex.I, by simp⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨va, hva⟩ := exists_isBoundaryLift (u := u) (t₀ := -(π / 2)) (t₁ := π / 2) ha
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2) hb
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  -- the angles return
  have hret : ∀ {c e : Fin d → Circle → S} {p₀ q₀ : Fin d → ℝ}, CurveFamily.IsCurveFamily c →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (p₀ k))) = x →
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (q₀ k))) = x →
      (∀ k, ∃ θ, ∀ j, c k (Circle.exp θ) ∉ range (e j)) →
      (∀ k θ, (∀ j, c k (Circle.exp θ) ∉ range (e j)) →
        HasJump (fun _ : S => n) (c k) θ (crossCount θ (p₀ k) (q₀ k))) →
      ∀ k, q₀ k = p₀ k := by
    intro c e p₀ q₀ hc hp₀ hq₀ hθ hjump k
    have hinj : (fun k => Circle.exp (q₀ k)) = fun k => Circle.exp (p₀ k) :=
      (isClosedEmbedding_mk_curves hc).injective (hq₀.trans hp₀.symm)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrFun hinj k)
    obtain ⟨θ, hθ⟩ := hθ k
    have h := (hjump k θ hθ).unique (hasJump_const n)
    rw [hm, crossCount_add_int_mul] at h
    simpa [h] using hm
  have hba : CurveFamily.Crosses b a := fun i j s t h h0 => hab j i t s h.symm (by
    simp [Complex.mul_im] at h0 ⊢
    linarith)
  have hra : ∀ k, va k (π / 2) = va k (-(π / 2)) := hret (e := b) ha
    (by rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI])
    (by rw [hva.2 _ (right_mem_Icc.2 hπ), ModelDisk.exp_pi_div_two_mul_I', hI])
    (exists_angle_notMem ha hb hab) fun k θ h => hasJump_lower ha hb hu hva h0 k θ h
  have hrb : ∀ k, vb k (3 * π / 2) = vb k (π / 2) := hret (e := a) hb
    (by rw [hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI])
    (by rw [hvb.2 _ (right_mem_Icc.2 hπ'), ModelDisk.exp_three_pi_div_two_mul_I, hmI])
    (exists_angle_notMem hb ha hba) fun k θ h => hasJump_upper ha hb hu hvb h0 k θ h
  -- the straight homotopy of the angles
  let HA : I × sphere (0 : ℂ) 1 → SymmetricProductSpace S d := fun p =>
    SymmetricProductSpace.mk fun k => a k (Circle.exp
      ((1 - (p.1 : ℝ)) * va k (p.2 : ℂ).arg + (p.1 : ℝ) * va k (-(π / 2))))
  let HB : I × sphere (0 : ℂ) 1 → SymmetricProductSpace S d := fun p =>
    SymmetricProductSpace.mk fun k => b k (Circle.exp
      ((1 - (p.1 : ℝ)) * vb k (π + (-(p.2 : ℂ)).arg) + (p.1 : ℝ) * vb k (π / 2)))
  have hargA : ∀ p : I × sphere (0 : ℂ) 1, 0 ≤ (p.2 : ℂ).re →
      (p.2 : ℂ).arg ∈ Icc (-(π / 2)) (π / 2) := fun p hp =>
    abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hp)
  have hargB : ∀ p : I × sphere (0 : ℂ) 1, (p.2 : ℂ).re ≤ 0 →
      π + (-(p.2 : ℂ)).arg ∈ Icc (π / 2) (3 * π / 2) := fun p hp => by
    have h := abs_le.1 ((Complex.abs_arg_le_pi_div_two_iff (z := -(p.2 : ℂ))).2 (by simpa using hp))
    constructor <;> linarith
  have hslit : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → z ∈ Complex.slitPlane := fun z hz hre => by
    rcases hre.eq_or_lt with h | h
    · refine Complex.mem_slitPlane_iff.2 (Or.inr fun him => ?_)
      rw [show z = 0 from Complex.ext h.symm him, norm_zero] at hz
      exact zero_ne_one hz
    · exact Complex.mem_slitPlane_iff.2 (Or.inl h)
  have hHA : ContinuousOn HA {p | 0 ≤ (p.2 : ℂ).re} := by
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    refine ((ha.continuous k).comp Circle.exp.continuous).comp_continuousOn ?_
    refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
    refine (hva.1 k).comp (fun p hp => ContinuousAt.continuousWithinAt ?_) hargA
    exact (Complex.continuousAt_arg (hslit _ (mem_sphere_zero_iff_norm.1 p.2.2) hp)).comp
      (f := fun q : I × sphere (0 : ℂ) 1 => (q.2 : ℂ)) (by fun_prop)
  have hHB : ContinuousOn HB {p | (p.2 : ℂ).re ≤ 0} := by
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    refine ((hb.continuous k).comp Circle.exp.continuous).comp_continuousOn ?_
    refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
    refine (hvb.1 k).comp (fun p hp => ContinuousAt.continuousWithinAt ?_) hargB
    exact continuousAt_const.add ((Complex.continuousAt_arg (hslit (-(p.2 : ℂ))
      (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.1 p.2.2) (by simpa using hp))).comp
      (f := fun q : I × sphere (0 : ℂ) 1 => -(q.2 : ℂ)) (by fun_prop))
  have hconstA : ∀ r : ℝ, SymmetricProductSpace.mk (fun k => a k (Circle.exp
      ((1 - r) * va k (-(π / 2)) + r * va k (-(π / 2))))) = x := fun r => by
    simp only [sub_mul, one_mul, sub_add_cancel]
    rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI]
  have hconstB : ∀ r : ℝ, SymmetricProductSpace.mk (fun k => b k (Circle.exp
      ((1 - r) * vb k (π / 2) + r * vb k (π / 2)))) = x := fun r => by
    simp only [sub_mul, one_mul, sub_add_cancel]
    rw [hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI]
  have hpole : ∀ (r : I) (z : sphere (0 : ℂ) 1), (z : ℂ).re = 0 → HA (r, z) = x ∧ HB (r, z) = x := by
    intro r z hre
    have him : |(z : ℂ).im| = 1 := by
      have h := mem_sphere_zero_iff_norm.1 z.2
      rwa [Complex.norm_def, Complex.normSq_apply, hre, mul_zero, zero_add,
        Real.sqrt_mul_self_eq_abs] at h
    rcases (abs_eq zero_le_one).1 him with h | h
    · have hz : (z : ℂ) = Complex.I := Complex.ext (by simp [hre]) (by simp [h])
      constructor
      · simp only [HA, hz, Complex.arg_I, hra, hconstA]
      · simp only [HB, hz, Complex.arg_neg_I, show π + -(π / 2) = π / 2 by ring, hconstB]
    · have hz : (z : ℂ) = -Complex.I := Complex.ext (by simp [hre]) (by simp [h])
      constructor
      · simp only [HA, hz, Complex.arg_neg_I, hconstA]
      · simp only [HB, hz, neg_neg, Complex.arg_I, show π + π / 2 = 3 * π / 2 by ring, hrb,
          hconstB]
  classical
  let H : C(I × sphere (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun p => if 0 ≤ (p.2 : ℂ).re then HA p else HB p,
      continuous_if_le continuous_const (by fun_prop) hHA
        (hHB.mono fun p hp => hp) fun p hp => by
          have := hpole p.1 p.2 hp.symm
          rw [this.1, this.2]⟩
  have hH0 : ∀ z, H (0, z) = u ⟨z.1, sphere_subset_closedBall z.2⟩ := fun z => by
    have hz1 := mem_sphere_zero_iff_norm.1 z.2
    have heq : ∀ t : ℝ, Complex.exp (t * Complex.I) = z →
        diskExtension u (Complex.exp (t * Complex.I)) = u ⟨z.1, sphere_subset_closedBall z.2⟩ :=
      fun t ht => by
        rw [ht, diskExtension, dif_pos (sphere_subset_closedBall z.2)]
    simp only [H, ContinuousMap.coe_mk]
    split_ifs with h
    · simp only [HA, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hva.2 _ (hargA (0, z) h), heq]
      have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rwa [hz1, Complex.ofReal_one, one_mul] at this
    · simp only [HB, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hvb.2 _ (hargB (0, z) (le_of_lt (not_le.1 h))), heq]
      have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
      rw [norm_neg, hz1, Complex.ofReal_one, one_mul] at this
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, this]
      ring
  obtain ⟨U, hU0, hU1⟩ := exists_homotopy_extension u H hH0
  have hW : ∀ r : I, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x
      ⟨fun z => U (r, z), by fun_prop⟩ := fun r => by
    have key : ∀ (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
        ((z : ℂ).re = 0 → U (r, z) = x) ∧
        (0 ≤ (z : ℂ).re → U (r, z) ∈ torus (range ∘ a)) ∧
        ((z : ℂ).re ≤ 0 → U (r, z) ∈ torus (range ∘ b)) := fun z hz => by
      rw [hU1 r z hz]
      have h0 : (z : ℂ).re = 0 → H (r, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩) = x := fun h => by
        simp only [H, ContinuousMap.coe_mk, if_pos h.ge]
        exact (hpole _ _ h).1
      refine ⟨h0, fun h => ?_, fun h => ?_⟩
      · simp only [H, ContinuousMap.coe_mk, if_pos h]
        exact ⟨_, fun k => mem_range_self _, rfl⟩
      · rcases h.eq_or_lt with h' | h'
        · rw [h0 h']
          exact hxT.2
        · simp only [H, ContinuousMap.coe_mk, if_neg h'.not_ge]
          exact ⟨_, fun k => mem_range_self _, rfl⟩
    exact ⟨fun z hz => (key z (by simp [hz])).1 (by simp [hz]),
      fun z hz => (key z (by simp [hz])).1 (by simp [hz]),
      fun z hn hre => (key z hn).2.1 hre, fun z hn hre => (key z hn).2.2 hre⟩
  refine ⟨⟨fun z => U (1, z), by fun_prop⟩, hW 1,
    ⟨{ toContinuousMap := U
       map_zero_left := hU0
       map_one_left := fun z => rfl
       prop' := hW }⟩, fun z hz => ?_⟩
  change U (1, z) = x
  rw [hU1 1 z hz]
  simp only [H, ContinuousMap.coe_mk, HA, HB, Icc.coe_one, sub_self, zero_mul, zero_add,
    one_mul]
  split_ifs
  · rw [hva.2 _ (left_mem_Icc.2 hπ), ModelDisk.exp_neg_pi_div_two_mul_I, hmI]
  · rw [hvb.2 _ (left_mem_Icc.2 hπ'), ModelDisk.exp_pi_div_two_mul_I', hI]

end FloerAnalysis.DomainDetermines
