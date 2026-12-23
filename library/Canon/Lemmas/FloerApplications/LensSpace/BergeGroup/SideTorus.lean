/-
The torus seen from one side of the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeGroup.SideLoops

/-!
# The torus and one side

The side is path connected and its points of height at most zero are joined inside it to the
torus.  The torus off the knot is path connected, and at a point of it over the angle `π/p` there
are loops of the torus whose classes give the core loop and the loop round the chord.

## Main definitions

* `FarFloer.LensBerge.Datum.torus`: the torus off the knot.
* `FarFloer.LensBerge.Datum.torusBase`: its point at `A = π/p`, `B = π/p`.

## Main results

* `FarFloer.LensBerge.Datum.generators_mem_of_torus`: a subgroup with the loops of the torus has
  the two generators.
* `FarFloer.LensBerge.Datum.joinedIn_torus`: the points of height at most zero join the torus.
-/

open Set Real unitInterval
open scoped Topology

noncomputable section

namespace FarFloer.LensBerge

namespace Datum

variable {L : Type} [TopologicalSpace L] {d : Datum} {f : S3 → L}
  (hf : IsQuotientProjection d.p d.q f)

variable (d f) in
/-- The torus off the knot. -/
def torus : Set (d.Exterior f) :=
  {y | ∃ A B : ℝ, (y : L) = f (sidePoint (A, Complex.exp (B * Complex.I)))}

omit [TopologicalSpace L] in
/-- A good pair stands for a point of the side. -/
theorem mem_sideOpen {c : ℝ × ℂ} (hc : c ∈ d.sideGood f) {y : d.Exterior f}
    (hy : (y : L) = f (sidePoint c)) : y ∈ d.sideOpen f :=
  ⟨c, hc, hy⟩

omit [TopologicalSpace L] in
/-- The torus lies in the side. -/
theorem torus_subset : d.torus f ⊆ d.sideOpen f := fun y ⟨A, B, hy⟩ => by
  refine mem_sideOpen (d.sideGood_of_norm_le_one (c := (A, Complex.exp (B * Complex.I))) ?_ ?_) hy
  · exact (Complex.norm_exp_ofReal_mul_I B).le
  · intro h
    exact y.2 (hy ▸ h)

omit [TopologicalSpace L] in
/-- The points of nonnegative height belong to the side. -/
theorem mem_sideOpen_of_hgt_nonneg {y : d.Exterior f} {x : S3} (hx : 0 ≤ hgt x)
    (hy : (y : L) = f x) : y ∈ d.sideOpen f := by
  have hz : zc x ≠ 0 := by
    intro h
    have h1 := normSq_zc_add x
    rw [hgt, h, map_zero] at hx
    rw [h, map_zero] at h1
    linarith
  refine mem_sideOpen (c := ((zc x).arg, wc x / (‖zc x‖ : ℂ))) (d.sideGood_of_norm_le_one ?_ ?_)
    (by rw [exists_sidePoint x hz]; exact hy)
  · rw [← hgt_sidePoint_nonneg_iff, exists_sidePoint x hz]
    exact hx
  · intro h
    refine y.2 ?_
    rw [hy, ← exists_sidePoint x hz]
    exact h

include hf

/-- A path of pairs off the knot is a path of the complement. -/
theorem exists_path_sideClass (γ : C(I, ℝ × ℂ)) (hγ : ∀ t, γ t ∉ d.sideKnot f) {x y : d.Exterior f}
    (hx : (x : L) = f (sidePoint (γ 0))) (hy : (y : L) = f (sidePoint (γ 1))) :
    ∃ P : Path x y, Path.Homotopic.Quotient.mk P = d.sideClass hf γ hγ hx hy ∧
      ∀ t, (P t : L) = f (sidePoint (γ t)) :=
  ⟨{  toFun := fun t => ⟨f (sidePoint (γ t)), hγ t⟩
      continuous_toFun :=
        ((hf.continuous.comp continuous_sidePoint).comp γ.continuous).subtype_mk _
      source' := Subtype.ext hx.symm
      target' := Subtype.ext hy.symm }, rfl, fun _ => rfl⟩

/-- Two points joined by pairs in a set. -/
theorem joinedIn_of_pairs {S : Set (d.Exterior f)} (γ : C(I, ℝ × ℂ))
    (hγ : ∀ t, γ t ∉ d.sideKnot f) (hS : ∀ t, (⟨f (sidePoint (γ t)), hγ t⟩ : d.Exterior f) ∈ S)
    {x y : d.Exterior f} (hx : (x : L) = f (sidePoint (γ 0)))
    (hy : (y : L) = f (sidePoint (γ 1))) : JoinedIn S x y := by
  obtain ⟨P, -, hP⟩ := d.exists_path_sideClass hf γ hγ hx hy
  refine ⟨P, fun t => ?_⟩
  rw [show P t = ⟨f (sidePoint (γ t)), hγ t⟩ from Subtype.ext (hP t)]
  exact hS t

/-- The side is path connected. -/
theorem isPathConnected_sideOpen [T2Space L] : IsPathConnected (d.sideOpen f) := by
  refine ⟨d.base hf, mem_sideOpen (d.sideGood_of_norm_le_one (by simp) (d.axis_notMem hf _)) rfl,
    fun {y} hy => ?_⟩
  obtain ⟨a, c, ha, hyc⟩ := d.exists_admissible hf hy
  have hacc := d.isAccess_of_good hf ha.2.1 ha.2.2
  refine d.joinedIn_of_pairs hf (accessMap (π / d.p) a c) (fun t => hacc _) (fun t => ?_)
    (by rw [accessMap_zero]; rfl) (by rw [accessMap_one]; exact hyc)
  refine mem_sideOpen ?_ rfl
  rcases accessPoint_cases (π / d.p) a c (3 * t - 1) with ⟨A, h⟩ | ⟨s, hs, h⟩ | ⟨A, hA, h⟩
  all_goals rw [show accessMap (π / d.p) a c t = _ from h]
  · exact d.sideGood_of_norm_le_one (by simp) (d.axis_notMem hf A)
  · by_cases h1 : 1 ≤ s * ‖c.2‖
    · exact d.sideGood_smul (ha.2.2 a left_mem_uIcc) hs h1
    · obtain ⟨j, hj⟩ := ha.2.1
      refine d.sideGood_of_norm_le_one ?_
        (d.smul_notMem_of_sideGood hf (ha.2.2 a left_mem_uIcc) (j := j) hj hs)
      simpa [abs_of_nonneg hs.1] using (not_le.1 h1).le
  · exact ha.2.2 A hA

/-- A point of height at most zero is joined to the torus inside the points of this side of such
height. -/
theorem joinedIn_torus {y : d.Exterior f} (hy : y ∈ d.sideOpen f) {x : S3} (hx : hgt x ≤ 0)
    (hxy : (y : L) = f x) :
    ∃ z ∈ d.torus f, JoinedIn
      {u | u ∈ d.sideOpen f ∧ ∃ x : S3, hgt x ≤ 0 ∧ (u : L) = f x} y z := by
  obtain ⟨c, hc, hyc⟩ := hy
  have hh : hgt (sidePoint c) = hgt x := by
    obtain ⟨m, hz, hw⟩ := (hf.eq_iff _ _).1 (hxy.symm.trans hyc)
    simp only [hgt, hz, hw, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul]
  have hn : 1 ≤ ‖c.2‖ := by
    rw [← hh, hgt_sidePoint, div_le_iff₀ (by positivity), zero_mul, sub_nonpos] at hx
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 hx
  let s : I → ℝ := fun t => 1 + t * (‖c.2‖⁻¹ - 1)
  have hi : ‖c.2‖⁻¹ * ‖c.2‖ = 1 := inv_mul_cancel₀ (by linarith)
  have hi1 : ‖c.2‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hs : ∀ t, s t ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ s t * ‖c.2‖ := fun t => by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [s] <;>
      nlinarith [t.2.1, t.2.2, inv_nonneg.2 (norm_nonneg c.2)]
  let γ : C(I, ℝ × ℂ) := ⟨fun t => (c.1, (s t : ℂ) * c.2), by simp only [s]; fun_prop⟩
  have hgood : ∀ t, γ t ∈ d.sideGood f := fun t => d.sideGood_smul hc (hs t).1 (hs t).2
  have he : c.2 / ‖c.2‖ = Complex.exp (c.2.arg * Complex.I) := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (show ‖c.2‖ ≠ 0 by linarith)), mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  refine ⟨⟨f (sidePoint (γ 1)), d.notMem_of_sideGood (hgood 1)⟩, ⟨c.1, c.2.arg, ?_⟩,
    d.joinedIn_of_pairs hf γ (fun t => d.notMem_of_sideGood (hgood t))
      (S := {u | u ∈ d.sideOpen f ∧ ∃ x : S3, hgt x ≤ 0 ∧ (u : L) = f x})
      (fun t => ⟨mem_sideOpen (hgood t) rfl, sidePoint (γ t), ?_, rfl⟩)
      (by simpa [γ, s] using hyc) rfl⟩
  · rw [← he]
    simp [γ, s, div_eq_inv_mul]
  · rw [hgt_sidePoint, div_le_iff₀ (by positivity), zero_mul, sub_nonpos]
    have h1 : 1 ≤ ‖(γ t).2‖ := by
      simpa [γ, abs_of_nonneg (hs t).1.1] using (hs t).2
    exact one_le_pow₀ h1

/-- The line at `B = π/p` of the torus is off the knot. -/
theorem line_notMem (A : ℝ) :
    (A, Complex.exp ((π / d.p : ℝ) * Complex.I)) ∉ d.sideKnot f := by
  intro h
  obtain ⟨M, -, θ, hθ, e⟩ := d.eq_lattice_of_mem_knotSet hf h (Complex.norm_exp_ofReal_mul_I _).le
  have hr : radius (sin θ / 2) = 1 := by
    have h' := (congrArg norm e).symm
    rwa [norm_mul, norm_deck, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (radius_nonneg _)] at h'
  rw [hr, Complex.ofReal_one, one_mul] at e
  rw [radius, radiusW, radiusZ,
    div_eq_one_iff_eq (Real.sqrt_pos.2 (by linarith [neg_one_le_sin θ])).ne',
    Real.sqrt_inj (by linarith [sin_le_one θ]) (by linarith [neg_one_le_sin θ])] at hr
  have ht : turn θ = 0 ∨ turn θ = 1 := by
    rcases hθ.1.eq_or_lt with h0 | h0
    · left; rw [← h0, turn_zero]
    rcases hθ.2.eq_or_lt with h1 | h1
    · right; rw [h1, turn_eq_one le_rfl (by linarith [pi_pos])]
    · exact absurd (show sin θ = 0 by linarith) (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  rw [deck, ← Complex.exp_add] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  have key : ∃ t : ℤ, (1 : ℝ) = 2 * ((d.q * M + d.a * t + n * d.p : ℤ) : ℝ) := by
    rcases ht with ht | ht
    · refine ⟨0, ?_⟩
      rw [ht, mul_zero, add_zero] at him
      push_cast
      field_simp at him
      nlinarith [pi_pos, him]
    · refine ⟨1, ?_⟩
      rw [ht, mul_one, riseB] at him
      push_cast
      field_simp at him
      nlinarith [pi_pos, him]
  obtain ⟨t, ht⟩ := key
  have : (1 : ℤ) = 2 * (d.q * M + d.a * t + n * d.p) := by exact_mod_cast ht
  omega

/-- Off the lattice the torus is off the knot. -/
theorem torus_notMem {A : ℝ} (B : ℝ) {j : ℤ}
    (hA : A ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p)) :
    (A, Complex.exp (B * Complex.I)) ∉ d.sideKnot f :=
  d.notMem_of_mem_Ioo hf (j := j) hA (Complex.norm_exp_ofReal_mul_I B).le

omit hf [TopologicalSpace L] in
/-- The angle `π/p` is off the lattice. -/
theorem pi_div_mem : π / d.p ∈ Ioo (2 * π * ((0 : ℤ) : ℝ) / d.p)
    (2 * π * (((0 : ℤ) : ℝ) + 1) / d.p) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  refine ⟨by simp [div_pos pi_pos hp], ?_⟩
  simpa using (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos] : π < 2 * π)

/-- The point `A = π/p`, `B = π/p` of the torus. -/
def torusBase : d.Exterior f :=
  ⟨f (sidePoint (π / d.p, Complex.exp ((π / d.p : ℝ) * Complex.I))), d.line_notMem hf _⟩

/-- A point of the torus over `A = π/p` has an access. -/
theorem isAccess_torus (B : ℝ) :
    d.IsAccess f (π / d.p) (π / d.p, Complex.exp (B * Complex.I)) := by
  refine d.isAccess_of hf _ _ (fun s hs => ?_) fun A hA => ?_
  · refine d.notMem_of_mem_Ioo hf (j := 0) d.pi_div_mem ?_
    simpa [abs_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I] using hs.2
  · obtain rfl : A = π / d.p := by simpa using hA
    exact d.torus_notMem hf B d.pi_div_mem

/-- The access to the base point of the torus. -/
def torusAccess : Path.Homotopic.Quotient (d.base hf) (d.torusBase hf) :=
  d.accessClass hf (d.isAccess_torus hf (π / d.p)) rfl

/-- The point over `A = π/p` on the torus is a short access. -/
theorem admissible_torusBase :
    d.Admissible f (π / d.p) (π / d.p, Complex.exp ((π / d.p : ℝ) * Complex.I)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  refine ⟨by simp [div_pos pi_pos hp], ⟨0, d.pi_div_mem⟩, fun A hA => ?_⟩
  obtain rfl : A = π / d.p := by simpa using hA
  exact d.sideGood_of_norm_le_one (Complex.norm_exp_ofReal_mul_I _).le (d.line_notMem hf _)

/-- A loop of the torus through `A = 0` at a free angle closes two accesses to the loop of the two
accesses from the sides followed by the core loop. -/
theorem exists_torusLoop {β : ℝ}
    (hβ : ((0 : ℝ), Complex.exp (β * Complex.I)) ∉ d.sideKnot f)
    (h₁ : d.IsAccess f (π / d.p) (0, Complex.exp (β * Complex.I)))
    (h₂ : d.IsAccess f (-(π / d.p)) (0, Complex.exp (β * Complex.I))) :
    ∃ P : Path (d.torusBase hf) (d.torusBase hf), (∀ t, P t ∈ d.torus f) ∧
      loopClass ((d.torusAccess hf).trans (Path.Homotopic.Quotient.mk P)) (d.torusAccess hf) =
        (FundamentalGroup.fromPath (d.coreLoop hf 1))⁻¹ *
          loopClass (d.accessClass hf h₁
              (y := ⟨f (sidePoint (0, Complex.exp (β * Complex.I))), hβ⟩) rfl)
            (d.accessClass hf h₂ rfl) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hpos : 0 < π / (d.p : ℝ) := by positivity
  have hπ : π / (d.p : ℝ) < 2 * π / d.p :=
    (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos])
  set ζ := Complex.exp (β * Complex.I)
  have hn : ‖ζ‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I β).le
  have hdeck : deck d.p d.q 1 * ζ = Complex.exp ((2 * π * d.q / d.p + β : ℝ) * Complex.I) := by
    rw [deck, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the three stretches
  let γ₁ : C(I, ℝ × ℂ) := ⟨fun t : I =>
    (π / d.p, Complex.exp ((π / d.p + t * (β - π / d.p) : ℝ) * Complex.I)), by fun_prop⟩
  let γ₂ : C(I, ℝ × ℂ) := ⟨fun t : I => (π / d.p + t * (-(π / d.p) - π / d.p), ζ), by fun_prop⟩
  let γ₃ : C(I, ℝ × ℂ) := ⟨fun t : I => (π / d.p, Complex.exp
    ((2 * π * d.q / d.p + β + t * (π / d.p - (2 * π * d.q / d.p + β)) : ℝ) * Complex.I)),
    by fun_prop⟩
  have hγ₁ : ∀ t, γ₁ t ∉ d.sideKnot f := fun t => d.torus_notMem hf _ d.pi_div_mem
  have hγ₃ : ∀ t, γ₃ t ∉ d.sideKnot f := fun t => d.torus_notMem hf _ d.pi_div_mem
  have habs : ∀ t : I, |π / d.p + t * (-(π / d.p) - π / d.p)| ≤ π / d.p := fun t => by
    rw [abs_le]; constructor <;> nlinarith [t.2.1, t.2.2]
  have hγ₂ : ∀ t, γ₂ t ∉ d.sideKnot f := fun t =>
    d.strip_notMem hf (lt_of_le_of_lt (habs t) hπ) hn fun _ => hβ
  let z₁ : d.Exterior f := ⟨f (sidePoint (γ₁ 1)), hγ₁ 1⟩
  let z₂ : d.Exterior f := ⟨f (sidePoint (γ₂ 1)), hγ₂ 1⟩
  have e12 : f (sidePoint (γ₁ 1)) = f (sidePoint (γ₂ 0)) := by simp [γ₁, γ₂, ζ]
  have e23 : f (sidePoint (γ₂ 1)) = f (sidePoint (γ₃ 0)) :=
    (hf.side_eq_iff d.p_pos).2 ⟨1, by simp [γ₂, γ₃]; ring, by simp [γ₂, γ₃, hdeck]⟩
  have hb₁ : ((d.torusBase hf : d.Exterior f) : L) = f (sidePoint (γ₁ 0)) := by
    simp [γ₁, torusBase]
  have hb₃ : ((d.torusBase hf : d.Exterior f) : L) = f (sidePoint (γ₃ 1)) := by
    simp [γ₃, torusBase]
  obtain ⟨P₁, hP₁, hT₁⟩ := d.exists_path_sideClass hf γ₁ hγ₁ hb₁ (y := z₁) rfl
  obtain ⟨P₂, hP₂, hT₂⟩ := d.exists_path_sideClass hf γ₂ hγ₂ (x := z₁) (y := z₂) e12 rfl
  obtain ⟨P₃, hP₃, hT₃⟩ := d.exists_path_sideClass hf γ₃ hγ₃ (x := z₂) e23 hb₃
  refine ⟨(P₁.trans P₂).trans P₃, fun t => ?_, ?_⟩
  · have hr : ((P₁.trans P₂).trans P₃) t ∈ range ((P₁.trans P₂).trans P₃) := mem_range_self t
    rw [Path.trans_range, Path.trans_range] at hr
    rcases hr with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
    · exact ⟨_, _, hT₁ s⟩
    · exact ⟨_, β, hT₂ s⟩
    · exact ⟨_, _, hT₃ s⟩
  have hA₂ : ∀ t, d.IsAccess f (π / d.p) (γ₂ t) := fun t =>
    d.isAccess_of hf _ _ (fun s hs => by
      refine d.notMem_of_mem_Ioo hf (j := 0) d.pi_div_mem ?_
      simpa [γ₂, ζ, abs_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I] using hs.2) fun A hA => by
      refine d.strip_notMem hf (lt_of_le_of_lt ?_ hπ) hn fun _ => hβ
      have := uIcc_subset_Icc (a₁ := π / (d.p : ℝ)) ⟨by linarith, le_rfl⟩
        (abs_le.1 (habs t)) hA
      exact abs_le.2 this
  -- the first stretch
  have s₁ := d.accessClass_trans_of_family hf (ContinuousMap.const I (π / d.p)) γ₁
    (fun t => d.isAccess_torus hf _) hγ₁ hb₁ (y' := z₁) rfl
  have s₂ := d.accessClass_trans_of_family hf (ContinuousMap.const I (π / d.p)) γ₂ hA₂ hγ₂
    (y := z₁) (y' := z₂) e12 rfl
  have s₃ := d.accessClass_trans_of_family hf (ContinuousMap.const I (π / d.p)) γ₃
    (fun t => d.isAccess_torus hf _) hγ₃ (y := z₂) e23 hb₃
  have t₀ : d.torusAccess hf = d.accessClass hf (d.isAccess_torus hf (π / d.p + (0 : I) *
      (β - π / d.p))) hb₁ :=
    d.accessClass_congr hf rfl (by simp [γ₁]) _ _ rfl hb₁
  have t₃ : d.accessClass hf (d.isAccess_torus hf _) hb₃ = d.torusAccess hf :=
    d.accessClass_congr hf rfl (by simp [γ₃]) _ _ hb₃ rfl
  have hmid : d.accessClass hf (d.isAccess_torus hf (π / d.p + (1 : I) * (β - π / d.p)))
      (y := z₁) rfl = d.accessClass hf (hA₂ 0) e12 :=
    d.accessClass_congr hf rfl (by simp [γ₂, ζ]) _ _ rfl e12
  have a₁ := (congrArg (fun q => Path.Homotopic.Quotient.trans q _) t₀).trans (s₁.trans hmid)
  have key : (d.torusAccess hf).trans (Path.Homotopic.Quotient.mk ((P₁.trans P₂).trans P₃)) =
      (d.accessClass hf (hA₂ 1) (y := z₂) rfl).trans (d.sideClass hf γ₃ hγ₃ e23 hb₃) := by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hP₁, hP₂, hP₃,
      ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc]
    refine congrArg (fun q => Path.Homotopic.Quotient.trans q _) ?_
    exact (congrArg (fun q => Path.Homotopic.Quotient.trans q _) a₁).trans s₂
  refine (congr (congrArg loopClass key) (s₃.trans t₃).symm).trans ?_
  refine (loopClass_trans_right _ _ _).trans ?_
  -- translate the end to the angle `-π/p`
  have hneg : π / (d.p : ℝ) = -(π / d.p) + 2 * π * ((1 : ℤ) : ℝ) / d.p := by push_cast; ring
  have hA' : d.IsAccess f (-(π / d.p)) (γ₂ 1) := by
    refine d.isAccess_of hf _ _ (fun s hs => d.strip_notMem hf (by
      rw [abs_neg, abs_of_pos hpos]; exact hπ) ?_ fun e => absurd e (by linarith)) fun A hA => ?_
    · simpa [γ₂, ζ, abs_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I] using hs.2
    · obtain rfl : A = -(π / d.p) := by simpa [γ₂] using hA
      simpa [γ₂] using hγ₂ 1
  have hd := d.accessClass_deck hf 1 (c := γ₂ 1) (c' := γ₃ 0) (by simp [γ₂, γ₃]; ring)
    (by simp [γ₂, γ₃, hdeck]) hA' (by rw [← hneg]; exact d.isAccess_torus hf _)
    (y := z₂) rfl e23
  refine (congrArg (loopClass _) ((d.accessClass_congr hf hneg rfl _
    (by rw [← hneg]; exact d.isAccess_torus hf _) e23 e23).trans hd.symm)).trans ?_
  rw [← inv_loopClass, loopClass_trans_left_one, mul_inv_rev, inv_loopClass]
  refine congrArg ((FundamentalGroup.fromPath (d.coreLoop hf 1))⁻¹ * ·) ?_
  -- move the end to `A = 0`
  let γ₀ : C(I, ℝ × ℂ) := ⟨fun t : I => (-(π / d.p) + t * (π / d.p), ζ), by fun_prop⟩
  have hab : ∀ t : I, |-(π / d.p) + t * (π / d.p)| ≤ π / d.p := fun t => by
    rw [abs_le]; constructor <;> nlinarith [t.2.1, t.2.2]
  have hγ₀ : ∀ t, γ₀ t ∉ d.sideKnot f := fun t =>
    d.strip_notMem hf (lt_of_le_of_lt (hab t) hπ) hn fun _ => hβ
  have hacc₀ : ∀ (x : ℝ), x ≠ 0 → |x| ≤ π / d.p → ∀ t, d.IsAccess f x (γ₀ t) := fun x hx hx' t =>
    d.isAccess_of hf _ _ (fun s hs => d.strip_notMem hf (lt_of_le_of_lt hx' hπ)
      (by simpa [γ₀, ζ, abs_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I] using hs.2)
      fun e => absurd e hx) fun A hA => by
        refine d.strip_notMem hf (lt_of_le_of_lt ?_ hπ) hn fun _ => hβ
        exact abs_le.2 (uIcc_subset_Icc (abs_le.1 hx') (abs_le.1 (hab t)) hA)
  have e := d.loopClass_access_family hf γ₀
    (hacc₀ (π / d.p) hpos.ne' (by rw [abs_of_pos hpos]))
    (hacc₀ (-(π / d.p)) (neg_ne_zero.2 hpos.ne') (by rw [abs_neg, abs_of_pos hpos])) hγ₀
    (y := z₂) (y' := ⟨f (sidePoint (0, ζ)), hβ⟩) (by simp [z₂, γ₂, γ₀]) (by simp [γ₀])
  have c0 : γ₂ 1 = γ₀ 0 := by simp [γ₂, γ₀]
  have c1 : γ₀ 1 = (0, ζ) := by simp [γ₀]
  exact (congr (congrArg loopClass (d.accessClass_congr hf rfl c0 _ _ rfl (by rw [← c0])))
    (d.accessClass_congr hf rfl c0 _ _ rfl (by rw [← c0]))).trans (e.trans
      (congr (congrArg loopClass (d.accessClass_congr hf rfl c1 _ _ _ rfl))
        (d.accessClass_congr hf rfl c1 _ _ _ rfl)))

/-- A point of the arc outside the chord, reached radially. -/
theorem outArc_notMem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((0 : ℝ), (s : ℂ) * Complex.exp (((d.riseB + 2 * π) / 2 : ℝ) * Complex.I)) ∉
      d.sideKnot f := by
  intro h
  rcases hs.1.eq_or_lt with h0 | h0
  · exact d.zero_notMem hf (by simpa [← h0] using h)
  obtain ⟨θ, hθ, e⟩ := d.mem_chord hf h (by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.1]
    exact hs.2)
  have hρ : 0 < radius (sin θ / 2) :=
    div_pos (Real.sqrt_pos.2 (by linarith [sin_le_one θ]))
      (Real.sqrt_pos.2 (by linarith [neg_one_le_sin θ]))
  have hn : s = radius (sin θ / 2) := by
    have := congrArg norm e
    rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hρ.le] at this
  rw [← hn] at e
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') e)
  have him := congrArg Complex.im hn'
  simp at him
  have hb := d.riseB_mem
  have ht : turn θ ∈ Icc (0 : ℝ) 1 := by
    rw [turn_eq_smoothTransition (by linarith [hθ.1, pi_pos]) (by linarith [hθ.2, pi_pos])]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 : (0 : ℝ) < n := by nlinarith [pi_pos, ht.2, hb.1, hb.2]
  have h2 : (n : ℝ) < 1 := by nlinarith [pi_pos, ht.1, hb.1, hb.2]
  norm_cast at h1 h2
  omega

/-- A subgroup with the loops of the torus has the two generators. -/
theorem generators_mem_of_torus {H : Subgroup (FundamentalGroup (d.Exterior f) (d.base hf))}
    (hT : ∀ P : Path (d.torusBase hf) (d.torusBase hf), (∀ t, P t ∈ d.torus f) →
      loopClass ((d.torusAccess hf).trans (Path.Homotopic.Quotient.mk P)) (d.torusAccess hf) ∈ H) :
    FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H ∧ d.meridianClass hf ∈ H := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hpos : 0 < π / (d.p : ℝ) := by positivity
  have hπ : π / (d.p : ℝ) < 2 * π / d.p :=
    (div_lt_div_iff_of_pos_right hp).2 (by linarith [pi_pos])
  have hout : ((0 : ℝ), Complex.exp (((d.riseB + 2 * π) / 2 : ℝ) * Complex.I)) ∉
      d.sideKnot f := by simpa using d.outArc_notMem hf (s := 1) ⟨zero_le_one, le_rfl⟩
  have hfree : ∀ x ∈ uIcc (π / d.p) (-(π / d.p)),
      d.IsAccess f x (0, Complex.exp (((d.riseB + 2 * π) / 2 : ℝ) * Complex.I)) := fun x hx => by
    have hx' : |x| ≤ π / d.p := by
      rw [uIcc_of_ge (by linarith)] at hx
      exact abs_le.2 hx
    refine d.isAccess_of hf _ _ (fun s hs => d.strip_notMem hf (lt_of_le_of_lt hx' hπ) ?_
      fun _ => d.outArc_notMem hf hs) fun A hA => d.strip_notMem hf (lt_of_le_of_lt ?_ hπ)
        (Complex.norm_exp_ofReal_mul_I _).le fun _ => hout
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    · exact abs_le.2 (uIcc_subset_Icc (abs_le.1 hx') ⟨by linarith, hpos.le⟩ hA)
  obtain ⟨P, hP, eP⟩ := d.exists_torusLoop hf hout (hfree _ left_mem_uIcc) (hfree _ right_mem_uIcc)
  rw [d.accessClass_eq_of_segment hf hfree hout rfl, loopClass_self, mul_one] at eP
  have hκ : FundamentalGroup.fromPath (d.coreLoop hf 1) ∈ H := by
    have := hT P hP
    rw [eP, H.inv_mem_iff] at this
    exact this
  refine ⟨hκ, ?_⟩
  have hmid := d.arc_notMem hf d.middle_mem
  obtain ⟨P', hP', eP'⟩ := d.exists_torusLoop hf hmid
    (d.isAccess_slice hf hpos.ne' (by rwa [abs_of_pos hpos]) (Complex.norm_exp_ofReal_mul_I _).le
      hmid)
    (d.isAccess_slice hf (neg_ne_zero.2 hpos.ne') (by rwa [abs_neg, abs_of_pos hpos])
      (Complex.norm_exp_ofReal_mul_I _).le hmid)
  have := hT P' hP'
  rw [eP'] at this
  exact (H.mul_mem_cancel_left (H.inv_mem hκ)).1 this

/-- The torus off the knot is path connected. -/
theorem isPathConnected_torus [T2Space L] : IsPathConnected (d.torus f) := by
  refine ⟨d.torusBase hf, ⟨_, _, rfl⟩, fun {y} hy => ?_⟩
  obtain ⟨A, B, hy⟩ := hy
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  have hc : (A, Complex.exp (B * Complex.I)) ∈ d.sideGood f :=
    d.sideGood_of_norm_le_one (Complex.norm_exp_ofReal_mul_I B).le fun h => y.2 (hy ▸ h)
  -- an angle near `A` off the lattice
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (d.isOpen_sideGood hf) _ hc
  set j : ℤ := ⌊A * d.p / (2 * π)⌋
  have h1 := Int.floor_le (A * d.p / (2 * π))
  have h2 := Int.lt_floor_add_one (A * d.p / (2 * π))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have hj1 : 2 * π * j / d.p ≤ A := by rw [div_le_iff₀ hp]; linarith
  have hj2 : A < 2 * π * (j + 1) / d.p := by rw [lt_div_iff₀ hp]; linarith
  set A' := A + min (ε / 2) ((2 * π * (j + 1) / d.p - A) / 2)
  have hm : 0 < min (ε / 2) ((2 * π * (j + 1) / d.p - A) / 2) :=
    lt_min (by linarith) (by linarith)
  have hA' : A' ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p) := by
    constructor <;> simp only [A'] <;>
      linarith [min_le_right (ε / 2) ((2 * π * (j + 1) / d.p - A) / 2)]
  let γ₁ : C(I, ℝ × ℂ) :=
    ⟨fun t : I => (A + t * (A' - A), Complex.exp (B * Complex.I)), by fun_prop⟩
  let γ₂ : C(I, ℝ × ℂ) := ⟨fun t : I =>
    (A', Complex.exp ((B + t * (π / d.p - B) : ℝ) * Complex.I)), by fun_prop⟩
  let γ₃ : C(I, ℝ × ℂ) := ⟨fun t : I =>
    (A' + t * (π / d.p - A'), Complex.exp ((π / d.p : ℝ) * Complex.I)), by fun_prop⟩
  have hγ₁ : ∀ t, γ₁ t ∉ d.sideKnot f := fun t => d.notMem_of_sideGood (hball (by
    simp only [Metric.mem_ball, γ₁, ContinuousMap.coe_mk, Prod.dist_eq, dist_self, Real.dist_eq,
      add_sub_cancel_left, max_lt_iff, hε, and_true, A']
    rw [abs_mul, abs_of_nonneg t.2.1, abs_of_pos hm]
    calc (t : ℝ) * _ ≤ 1 * (ε / 2) :=
          mul_le_mul t.2.2 (min_le_left _ _) hm.le zero_le_one
      _ < ε := by linarith))
  have hγ₂ : ∀ t, γ₂ t ∉ d.sideKnot f := fun t => d.torus_notMem hf _ hA'
  have hγ₃ : ∀ t, γ₃ t ∉ d.sideKnot f := fun t => d.line_notMem hf _
  refine ((d.joinedIn_of_pairs hf (S := d.torus f) γ₁ hγ₁ (fun t => ⟨_, _, rfl⟩)
      (by simpa [γ₁] using hy)
      (y := ⟨f (sidePoint (γ₁ 1)), hγ₁ 1⟩) rfl).trans
    ((d.joinedIn_of_pairs hf (S := d.torus f) γ₂ hγ₂ (fun t => ⟨_, _, rfl⟩) (by simp [γ₁, γ₂])
      (y := ⟨f (sidePoint (γ₂ 1)), hγ₂ 1⟩) rfl).trans
    (d.joinedIn_of_pairs hf (S := d.torus f) γ₃ hγ₃ (fun t => ⟨_, _, rfl⟩) (by simp [γ₂, γ₃])
      (by simp [γ₃, torusBase])))).symm

end Datum

end FarFloer.LensBerge
