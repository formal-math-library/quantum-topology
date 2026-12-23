/-
The pieces that a critical point of a Morse function on a surface adds, in the plane.
-/
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Euler characteristics of the pieces at a critical point

Let `q z` be one of `|z|²`, `-|z|²`, `re z ² - im z ²`.  In a disc of radius `r` let `β` be a bump
that is `1` near the centre and decreases with `|z|`.  The set where `-η < q` is star-shaped about
the centre, and the set where `-η < q - β` is an annulus, empty or two half discs: its Euler
characteristic is `0`, `0` or `2`.  So passing the critical point changes the Euler characteristic
of the superlevel set by `1`, `1` or `-1`.

## Main results

* `FloerAnalysis.MorseCount.bump_eq_one`, `FloerAnalysis.MorseCount.bump_antitone`: the bump.
* `FloerAnalysis.MorseCount.contractibleSpace_of_polar`: a subset of the slit plane closed under
  turning towards the positive axis, meeting the axis in an interval, is contractible.
* `FloerAnalysis.MorseCount.euler_box`, `FloerAnalysis.MorseCount.euler_boxInter`: the two Euler
  characteristics.
-/

open Set AlgebraicTopology Complex
open scoped Real Topology

noncomputable section

namespace FloerAnalysis

namespace MorseCount

/-- The Euler characteristic of a contractible space is `1`, with homology of finite type. -/
theorem euler_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsHomologyFinite X 1 ∧ eulerCharacteristic X = 1 := by
  refine ⟨isHomologyFinite_of_contractibleSpace, ?_⟩
  rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
    bettiNumber_of_contractibleSpace (by omega) X, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

/-- The quadratic models of a nondegenerate critical point: minimum, maximum and saddle, by the
signs of the two squares. -/
def IsModel (a b : ℝ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = -1)

/-- The quadratic function with coefficients `a`, `b`. -/
def quad (a b : ℝ) (z : ℂ) : ℝ := a * z.re ^ 2 + b * z.im ^ 2

/-- A profile that is `1` up to `1/4` and `0` from `3/4`. -/
def profile (u : ℝ) : ℝ := Real.smoothTransition ((3 / 4 - u) * 2)

/-- The bump of height `h` and radius `r`. -/
def bump (r h : ℝ) (z : ℂ) : ℝ := h * profile (normSq z / r ^ 2)

theorem profile_nonneg (u : ℝ) : 0 ≤ profile u := Real.smoothTransition.nonneg _

theorem profile_antitone : Antitone profile := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem profile_eq_one {u : ℝ} (h : u ≤ 1 / 4) : profile u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem profile_eq_zero {u : ℝ} (h : 3 / 4 ≤ u) : profile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bump_nonneg {r h : ℝ} (hh : 0 ≤ h) (z : ℂ) : 0 ≤ bump r h z :=
  mul_nonneg hh (profile_nonneg _)

theorem bump_antitone {r h : ℝ} (hh : 0 ≤ h) {z w : ℂ} (hzw : normSq z ≤ normSq w) :
    bump r h w ≤ bump r h z :=
  mul_le_mul_of_nonneg_left
    (profile_antitone (div_le_div_of_nonneg_right hzw (sq_nonneg r))) hh

theorem bump_eq_one {r h : ℝ} (hr : 0 < r) {z : ℂ} (hz : normSq z ≤ r ^ 2 / 4) :
    bump r h z = h := by
  rw [bump, profile_eq_one ((div_le_iff₀ (by positivity)).2 (by linarith)), mul_one]

theorem bump_eq_zero {r h : ℝ} (hr : 0 < r) {z : ℂ} (hz : 3 / 4 * r ^ 2 ≤ normSq z) :
    bump r h z = 0 := by
  rw [bump, profile_eq_zero ((le_div_iff₀ (by positivity)).2 hz), mul_zero]

/-- A subset of the slit plane which with every point contains its circle arc to the positive
axis, and with two points of the axis the segment between them, is contractible. -/
theorem contractibleSpace_of_polar {T : Set ℂ} (hT : T ⊆ slitPlane) {x₁ : ℝ} (hx₁ : (x₁ : ℂ) ∈ T)
    (harc : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1,
      (‖z‖ : ℂ) * exp ((t * arg z : ℝ) * I) ∈ T)
    (hseg : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (((1 - t) * ‖z‖ + t * x₁ : ℝ) : ℂ) ∈ T) :
    ContractibleSpace T := by
  have harg : Continuous fun z : T => arg (z : ℂ) :=
    continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := arg) (continuousAt_arg (hT z.2)) continuous_subtype_val.continuousAt
  refine contractible_iff_id_nullhomotopic T |>.2 ⟨⟨(x₁ : ℂ), hx₁⟩, ?_⟩
  let c : C(T, T) := ⟨fun z => ⟨(‖(z : ℂ)‖ : ℂ), by
    simpa using harc z z.2 0 ⟨le_rfl, zero_le_one⟩⟩, by fun_prop⟩
  refine ContinuousMap.Homotopic.trans (g := c) ⟨{
    toFun := fun p => ⟨(‖(p.2 : ℂ)‖ : ℂ) * exp (((1 - (p.1 : ℝ)) * arg (p.2 : ℂ) : ℝ) * I),
      harc _ p.2.2 _ ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩⟩
    continuous_toFun := by
      have h := harg.comp (continuous_snd : Continuous fun p : unitInterval × T => p.2)
      refine Continuous.subtype_mk ?_ _
      refine Continuous.mul (by fun_prop) (Complex.continuous_exp.comp ?_)
      refine Continuous.mul ?_ continuous_const
      exact continuous_ofReal.comp ((by fun_prop : Continuous fun p : unitInterval × T =>
        1 - (p.1 : ℝ)).mul h)
    map_zero_left := fun z => by ext; simp [Complex.norm_mul_exp_arg_mul_I]
    map_one_left := fun z => by ext; simp [c] }⟩ ⟨{
    toFun := fun p => ⟨(((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ)‖ + (p.1 : ℝ) * x₁ : ℝ) : ℂ),
      hseg _ p.2.2 _ p.1.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by ext; simp [c]
    map_one_left := fun z => by ext; simp }⟩

/-- The piece of the disc above the level `-η`. -/
def box (a b r η : ℝ) : Set ℂ := {z | normSq z < r ^ 2 ∧ -η < quad a b z}

/-- The part of the piece where the function lowered by the bump is above the level. -/
def boxInter (a b r η h : ℝ) : Set ℂ :=
  {z | normSq z < r ^ 2 ∧ -η < quad a b z - bump r h z}

theorem isOpen_box (a b r η : ℝ) : IsOpen (box a b r η) := by
  unfold box quad
  exact (isOpen_lt (g := fun _ => r ^ 2) continuous_normSq continuous_const).inter
    (isOpen_lt (f := fun _ : ℂ => -η) continuous_const (by fun_prop))

theorem continuous_bump (r h : ℝ) : Continuous (bump r h) := by
  unfold bump profile
  exact continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))

theorem isOpen_boxInter (a b r η h : ℝ) : IsOpen (boxInter a b r η h) := by
  have := continuous_bump r h
  unfold boxInter quad
  exact (isOpen_lt (g := fun _ => r ^ 2) continuous_normSq continuous_const).inter
    (isOpen_lt (f := fun _ : ℂ => -η) continuous_const (by fun_prop))

variable {a b r η h : ℝ}

theorem quad_real_smul (t : ℝ) (z : ℂ) : quad a b (t • z) = t ^ 2 * quad a b z := by
  simp [quad]
  ring

theorem euler_box (hr : 0 < r) (hη : 0 < η) :
    IsHomologyFinite (box a b r η) 1 ∧ eulerCharacteristic (box a b r η) = 1 := by
  have h0 : (0 : ℂ) ∈ box a b r η := ⟨by simpa using pow_pos hr 2, by simpa [quad] using hη⟩
  have hstar : StarConvex ℝ (0 : ℂ) (box a b r η) := starConvex_zero_iff.2 fun z hz t h1 h2 => by
    have ht : t ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    refine ⟨?_, ?_⟩
    · have hz1 := hz.1
      have : normSq (t • z) = t ^ 2 * normSq z := by simp [normSq_apply]; ring
      nlinarith [normSq_nonneg z]
    · rw [quad_real_smul]
      rcases le_total 0 (quad a b z) with hq | hq <;> nlinarith [hz.2, sq_nonneg t]
  have := hstar.contractibleSpace ⟨0, h0⟩
  exact euler_contractible _

/-- Along a circle of radius `ρ` from an angle towards `0`. -/
theorem normSq_norm_mul_exp (z : ℂ) (θ : ℝ) :
    normSq ((‖z‖ : ℂ) * exp ((θ : ℝ) * I)) = normSq z := by
  rw [map_mul, normSq_ofReal, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I,
    normSq_eq_norm_sq]
  ring

theorem norm_mul_exp_re_im (z : ℂ) (θ : ℝ) :
    ((‖z‖ : ℂ) * exp ((θ : ℝ) * I)).re = ‖z‖ * Real.cos θ ∧
      ((‖z‖ : ℂ) * exp ((θ : ℝ) * I)).im = ‖z‖ * Real.sin θ := by
  constructor <;> simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- A radially symmetric part of the slit plane, given by an interval of radii. -/
theorem euler_sector {J : Set ℝ} (hJ : J.OrdConnected) (hpos : J ⊆ Ioi 0) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    {A : Set ℝ} (hA0 : (0 : ℝ) ∈ A) (hA : StarConvex ℝ (0 : ℝ) A)
    (hAπ : A ⊆ Ioo (-π) π) :
    IsHomologyFinite {z : ℂ | ‖z‖ ∈ J ∧ arg z ∈ A} 1 ∧
      eulerCharacteristic {z : ℂ | ‖z‖ ∈ J ∧ arg z ∈ A} = 1 := by
  set T := {z : ℂ | ‖z‖ ∈ J ∧ arg z ∈ A}
  have hmem : ∀ {x : ℝ}, x ∈ J → (x : ℂ) ∈ T := fun {x} hx => by
    have : 0 < x := hpos hx
    exact ⟨by simpa [abs_of_pos this] using hx, by simpa [arg_ofReal_of_nonneg this.le] using hA0⟩
  have : ContractibleSpace T := by
    refine contractibleSpace_of_polar ?_ (hmem hx₁) ?_ ?_
    · exact fun z hz => mem_slitPlane_iff_arg.2
        ⟨(hAπ hz.2).2.ne, norm_pos_iff.1 (hpos hz.1)⟩
    · intro z hz t ht
      have hA' : t * arg z ∈ A := by simpa using starConvex_zero_iff.1 hA hz.2 ht.1 ht.2
      refine ⟨by rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_norm, mul_one]; exact hz.1,
        ?_⟩
      rw [arg_real_mul _ (hpos hz.1), arg_exp_mul_I, toIocMod_eq_self _ |>.2 ?_]
      · exact hA'
      · exact ⟨(hAπ hA').1, by linarith [(hAπ hA').2]⟩
    · intro z hz t ht
      exact hmem (hJ.convex hz.1 hx₁ (by linarith [ht.2]) ht.1 (by ring))
  exact euler_contractible _

/-- Euler characteristic and finite type of a rotated set. -/
theorem euler_rotate {c : ℂ} (hc : c ≠ 0) {A B : Set ℂ} {N : ℕ} {e : ℤ}
    (h : IsHomologyFinite A N ∧ eulerCharacteristic A = e) (hB : ∀ z, z ∈ B ↔ c * z ∈ A) :
    IsHomologyFinite B N ∧ eulerCharacteristic B = e := by
  let φ : B ≃ₜ A := (Homeomorph.mulLeft₀ c hc).subtype fun z => hB z
  exact ⟨h.1.of_homeomorph φ.symm, (eulerCharacteristic_eq_of_homeomorph φ).trans h.2⟩

/-- Two disjoint open sets. -/
theorem euler_union_disjoint {Y : Type} [TopologicalSpace Y] {A B : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) {N : ℕ} (fA : IsHomologyFinite A N)
    (fB : IsHomologyFinite B N) :
    IsHomologyFinite ↥(A ∪ B) (N + 1) ∧
      eulerCharacteristic ↥(A ∪ B) = eulerCharacteristic A + eulerCharacteristic B := by
  have : IsEmpty ↥(A ∩ B) := ⟨fun z => Set.disjoint_left.1 hAB z.2.1 z.2.2⟩
  obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen hA hB fA fB
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N))
  exact ⟨h1, by rw [h2, eulerCharacteristic_of_isEmpty (X := ↥(A ∩ B)), sub_zero]⟩

/-- The Euler characteristic of an open annulus given by an interval of radii is `0`. -/
theorem euler_annulus {J : Set ℝ} (hJo : IsOpen J) (hJ : J.OrdConnected) (hpos : J ⊆ Ioi 0)
    {x₁ : ℝ} (hx₁ : x₁ ∈ J) :
    IsHomologyFinite {z : ℂ | ‖z‖ ∈ J} 3 ∧ eulerCharacteristic {z : ℂ | ‖z‖ ∈ J} = 0 := by
  have hπ := Real.pi_pos
  set T := {z : ℂ | ‖z‖ ∈ J}
  have hne : ∀ z ∈ T, z ≠ 0 := fun z hz => norm_pos_iff.1 (hpos hz)
  have hslit : IsHomologyFinite {z : ℂ | z ∈ T ∧ z ∈ slitPlane} 1 ∧
      eulerCharacteristic {z : ℂ | z ∈ T ∧ z ∈ slitPlane} = 1 := by
    have h := euler_sector hJ hpos hx₁ (A := Ioo (-π) π) ⟨by linarith, hπ⟩
      ((convex_Ioo _ _).starConvex ⟨by linarith, hπ⟩) subset_rfl
    have e : {z : ℂ | z ∈ T ∧ z ∈ slitPlane} = {z : ℂ | ‖z‖ ∈ J ∧ arg z ∈ Ioo (-π) π} := by
      ext z
      simp only [mem_ofPred_eq, mem_slitPlane_iff_arg]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2.2.ne, hne z h1⟩⟩
    rwa [e]
  have hright : IsHomologyFinite {z : ℂ | z ∈ T ∧ 0 < z.re} 1 ∧
      eulerCharacteristic {z : ℂ | z ∈ T ∧ 0 < z.re} = 1 := by
    have h := euler_sector hJ hpos hx₁ (A := Ioo (-(π / 2)) (π / 2)) ⟨by linarith, by linarith⟩
      ((convex_Ioo _ _).starConvex ⟨by linarith, by linarith⟩)
      (Ioo_subset_Ioo (by linarith) (by linarith))
    have e : {z : ℂ | z ∈ T ∧ 0 < z.re} = {z : ℂ | ‖z‖ ∈ J ∧ arg z ∈ Ioo (-(π / 2)) (π / 2)} := by
      ext z
      simp only [mem_ofPred_eq, mem_Ioo, ← abs_lt, abs_arg_lt_pi_div_two_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_right (hne z h1)⟩⟩
    rwa [e]
  set U₁ := {z : ℂ | z ∈ T ∧ z ∈ slitPlane}
  set U₂ := {z : ℂ | z ∈ T ∧ -z ∈ slitPlane}
  set V₁ := {z : ℂ | z ∈ T ∧ 0 < z.im}
  set V₂ := {z : ℂ | z ∈ T ∧ z.im < 0}
  have hneg : ∀ z : ℂ, -z ∈ T ↔ z ∈ T := fun z => by simp [T]
  have hI : ∀ z : ℂ, I * z ∈ T ↔ z ∈ T := fun z => by simp [T]
  have h₂ := euler_rotate (c := -1) (by norm_num) hslit (B := U₂) fun z => by simp [U₁, U₂, hneg]
  have k₁ := euler_rotate (c := -I) (by simp) hright (B := V₁) fun z => by
    simp [V₁, hneg, hI, neg_mul]
  have k₂ := euler_rotate (c := I) (by simp) hright (B := V₂) fun z => by simp [V₂, hI]
  have hT : IsOpen T := hJo.preimage continuous_norm
  obtain ⟨f, e⟩ := euler_union_disjoint (A := V₁) (B := V₂)
    (hT.inter (isOpen_lt continuous_const continuous_im))
    (hT.inter (isOpen_lt continuous_im continuous_const))
    (Set.disjoint_left.2 fun z h1 h2 => lt_asymm h1.2 h2.2) k₁.1 k₂.1
  have e1 : U₁ ∩ U₂ = V₁ ∪ V₂ := by
    ext z
    simp only [U₁, U₂, V₁, V₂, mem_inter_iff, mem_union, mem_ofPred_eq, mem_slitPlane_iff, neg_re,
      neg_im, neg_ne_zero, Left.neg_pos_iff]
    constructor
    · rintro ⟨⟨hz, h1⟩, -, h2⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact Or.inr ⟨hz, h⟩
      · exfalso
        rcases h1 with h1 | h1
        · exact h2.elim (fun h2 => lt_asymm h1 h2) fun h2 => h2 h
        · exact h1 h
      · exact Or.inl ⟨hz, h⟩
    · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
      · exact ⟨⟨hz, Or.inr h.ne'⟩, hz, Or.inr h.ne'⟩
      · exact ⟨⟨hz, Or.inr h.ne⟩, hz, Or.inr h.ne⟩
  have e2 : U₁ ∪ U₂ = T := by
    ext z
    simp only [U₁, U₂, mem_union, mem_ofPred_eq, mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero,
      Left.neg_pos_iff]
    refine ⟨fun h => h.elim And.left And.left, fun hz => ?_⟩
    by_cases h : z.im = 0
    · rcases lt_trichotomy z.re 0 with h' | h' | h'
      · exact Or.inr ⟨hz, Or.inl h'⟩
      · exact absurd (Complex.ext h' h) (hne z hz)
      · exact Or.inl ⟨hz, Or.inl h'⟩
    · exact Or.inl ⟨hz, Or.inr h⟩
  rw [← e1] at f e
  obtain ⟨g, eg⟩ := IsHomologyFinite.union_of_isOpen (A := U₁) (B := U₂)
    (hT.inter isOpen_slitPlane) (hT.inter (isOpen_slitPlane.preimage continuous_neg))
    (hslit.1.mono one_le_two) (h₂.1.mono one_le_two) f
  rw [e2] at g eg
  refine ⟨g, ?_⟩
  rw [eg, hslit.2, h₂.2, e, k₁.2, k₂.2]
  norm_num

/-- Moving a point along its circle towards the positive axis raises `re² - im²`. -/
theorem quad_saddle_le {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    quad 1 (-1) z ≤ quad 1 (-1) ((‖z‖ : ℂ) * exp ((t * arg z : ℝ) * I)) ∧
      0 < ((‖z‖ : ℂ) * exp ((t * arg z : ℝ) * I)).re := by
  obtain ⟨hre, him⟩ := norm_mul_exp_re_im z (t * arg z)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hπ := Real.pi_pos
  have harg : |arg z| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have hle : |t * arg z| ≤ |arg z| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hcos : Real.cos (arg z) ≤ Real.cos (t * arg z) := by
    rw [← Real.cos_abs (arg z), ← Real.cos_abs (t * arg z)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hle
  have hre0 : z.re ≤ ((‖z‖ : ℂ) * exp ((t * arg z : ℝ) * I)).re := by
    rw [hre, ← Complex.norm_mul_cos_arg z]
    simpa using mul_le_mul_of_nonneg_left hcos (norm_nonneg z)
  have h2 := normSq_norm_mul_exp z (t * arg z)
  simp only [normSq_apply] at h2
  refine ⟨?_, hz.trans_le hre0⟩
  simp only [quad]
  nlinarith

/-- The pieces of the disc above the level, after lowering by the bump: none, an annulus, or two
half discs. -/
theorem euler_boxInter (hab : IsModel a b) (hr : 0 < r) (hη : 0 < η) (hηh : η < h)
    (hηr : η ≤ r ^ 2 / 4) :
    IsHomologyFinite (boxInter a b r η h) 3 ∧
      (eulerCharacteristic (boxInter a b r η h) : ℝ) = 1 - a * b := by
  have hh : 0 ≤ h := (hη.trans hηh).le
  -- the conditions along the positive axis
  set J := {x : ℝ | 0 < x ∧ x ^ 2 < r ^ 2 ∧ -η < x ^ 2 - h * profile (x ^ 2 / r ^ 2)}
  have hbump : ∀ z : ℂ, bump r h z = h * profile (‖z‖ ^ 2 / r ^ 2) := fun z => by
    rw [bump, normSq_eq_norm_sq]
  have hJo : IsOpen J := by
    refine (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt (g := fun _ => r ^ 2)
      (continuous_id.pow 2) continuous_const).inter (isOpen_lt (f := fun _ : ℝ => -η)
      continuous_const ?_))
    exact (continuous_id.pow 2).sub (continuous_const.mul
      (Real.smoothTransition.continuous.comp (by fun_prop)))
  have hJ : J.OrdConnected := ordConnected_of_Ioo fun x hx y hy _ w hw => by
    have hwpos : 0 < w := hx.1.trans hw.1
    have h1 : x ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hx.1.le hw.1.le 2
    have h2 : w ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hwpos.le hw.2.le 2
    refine ⟨hwpos, h2.trans_lt hy.2.1, ?_⟩
    have := mul_le_mul_of_nonneg_left
      (profile_antitone (div_le_div_of_nonneg_right h1 (sq_nonneg r))) hh
    have := hx.2.2
    linarith
  have hx₁ : 9 / 10 * r ∈ J := by
    refine ⟨by linarith, by nlinarith, ?_⟩
    rw [profile_eq_zero ((le_div_iff₀ (by positivity)).2 (by nlinarith))]
    nlinarith
  have hnone : ∀ z : ℂ, normSq z < r ^ 2 → ¬ -η < -normSq z - bump r h z := fun z _ hlt => by
    by_cases hz : normSq z ≤ r ^ 2 / 4
    · rw [bump_eq_one hr hz] at hlt
      linarith [normSq_nonneg z]
    · linarith [bump_nonneg (r := r) hh z]
  have hzero : (0 : ℂ) ∉ boxInter a b r η h := fun h0 => by
    have := h0.2
    rw [bump_eq_one hr (by simpa using by positivity)] at this
    simp [quad] at this
    linarith
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : boxInter 1 1 r η h = {z : ℂ | ‖z‖ ∈ J} := by
      ext z
      have hq : quad 1 1 z = ‖z‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply, quad]; ring
      constructor
      · intro hz
        refine ⟨norm_pos_iff.2 fun h0 => hzero (h0 ▸ hz), normSq_eq_norm_sq z ▸ hz.1, ?_⟩
        rw [← hbump, ← hq]
        exact hz.2
      · intro hz
        exact ⟨normSq_eq_norm_sq z ▸ hz.2.1, by rw [hbump, hq]; exact hz.2.2⟩
    rw [e]
    have := euler_annulus hJo hJ (fun x hx => hx.1) hx₁
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  · have : IsEmpty (boxInter (-1) (-1) r η h) := ⟨fun ⟨z, hz1, hz2⟩ => hnone z hz1 (by
      have : quad (-1) (-1) z = -normSq z := by rw [normSq_apply, quad]; ring
      rwa [this] at hz2)⟩
    exact ⟨isHomologyFinite_of_isEmpty.mono (Nat.zero_le _),
      by rw [eulerCharacteristic_of_isEmpty]; norm_num⟩
  · set P := {z : ℂ | z ∈ boxInter 1 (-1) r η h ∧ 0 < z.re}
    have haxis : ∀ x : ℝ, 0 < x → ((x : ℂ) ∈ P ↔ x ∈ J) := fun x hx => by
      simp [P, boxInter, J, hx, quad, hbump, abs_of_pos hx, pow_two]
    have hup : ∀ z ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, (‖z‖ : ℂ) * exp ((t * arg z : ℝ) * I) ∈ P :=
      fun z hz t ht => by
        obtain ⟨h1, h2⟩ := quad_saddle_le hz.2 ht
        refine ⟨⟨by rw [normSq_norm_mul_exp]; exact hz.1.1, ?_⟩, h2⟩
        have := bump_antitone (r := r) hh (normSq_norm_mul_exp z (t * arg z)).ge
        linarith [hz.1.2]
    have hP : IsHomologyFinite P 1 ∧ eulerCharacteristic P = 1 := by
      have : ContractibleSpace P := by
        refine contractibleSpace_of_polar (x₁ := 9 / 10 * r) (fun z hz => Or.inl hz.2)
          ((haxis _ hx₁.1).2 hx₁) hup fun z hz t ht => ?_
        have hn : ‖z‖ ∈ J := by
          have hn0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 fun h0 => by simpa [h0] using hz.2
          exact (haxis _ hn0).1 (by simpa using hup z hz 0 ⟨le_rfl, zero_le_one⟩)
        have hm := hJ.convex hn hx₁ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
        exact (haxis _ hm.1).2 hm
      exact euler_contractible _
    set Q := {z : ℂ | z ∈ boxInter 1 (-1) r η h ∧ z.re < 0}
    have hQ := euler_rotate (c := -1) (by norm_num) hP (B := Q) fun z => by
      simp [P, Q, boxInter, quad, bump]
    have e : boxInter 1 (-1) r η h = P ∪ Q := by
      ext z
      refine ⟨fun hz => ?_, fun hz => hz.elim And.left And.left⟩
      rcases lt_trichotomy z.re 0 with h' | h' | h'
      · exact Or.inr ⟨hz, h'⟩
      · exact absurd hz.2 (by
          have : quad 1 (-1) z = -normSq z := by rw [normSq_apply, quad, h']; ring
          rw [this]
          exact hnone z hz.1)
      · exact Or.inl ⟨hz, h'⟩
    obtain ⟨f, eQ⟩ := euler_union_disjoint (A := P) (B := Q)
      (IsOpen.inter (isOpen_boxInter _ _ _ _ _) (isOpen_lt continuous_const continuous_re))
      (IsOpen.inter (isOpen_boxInter _ _ _ _ _) (isOpen_lt continuous_re continuous_const))
      (Set.disjoint_left.2 fun z h1 h2 => lt_asymm h1.2 h2.2) hP.1 hQ.1
    rw [e]
    exact ⟨f.mono (by norm_num), by rw [eQ, hP.2, hQ.2]; norm_num⟩

theorem contDiff_bump (r h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump r h) := by
  unfold bump profile
  refine contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ?_)
  simp only [normSq_apply, ← Complex.reCLM_apply, ← Complex.imCLM_apply]
  fun_prop

/-- A low bump creates no new critical point. -/
theorem exists_fderiv_ne_zero : ∃ κ : ℝ, 0 < κ ∧ ∀ a b r h : ℝ, IsModel a b → 0 < r → 0 ≤ h →
    h ≤ κ * r ^ 2 → ∀ z : ℂ, z ≠ 0 → fderiv ℝ (fun w => quad a b w - bump r h w) z ≠ 0 := by
  have hp : ContDiff ℝ 1 profile := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hp.continuous_deriv le_rfl).continuousOn
  have hK : ∀ u : ℝ, 0 ≤ u → |deriv profile u| ≤ |C| := fun u hu => by
    by_cases h1 : u ≤ 1
    · exact (hC u ⟨hu, h1⟩).trans (le_abs_self C)
    · have : profile =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds (show (3 : ℝ) / 4 < u by linarith)) fun v hv =>
          profile_eq_zero (mem_Ioi.1 hv).le
      rw [this.deriv_eq]
      simp
  refine ⟨1 / (2 * (|C| + 1)), by positivity, fun a b r h hab hr hh hhκ z hz h0 => ?_⟩
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  set w : ℂ := ⟨a * z.re, b * z.im⟩
  have hN : HasFDerivAt (fun v : ℂ => normSq v)
      ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
    have h1 := (reCLM.hasFDerivAt (x := z)).fun_mul reCLM.hasFDerivAt
    have h2 := (imCLM.hasFDerivAt (x := z)).fun_mul imCLM.hasFDerivAt
    refine ((h1.fun_add h2).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by simp [normSq_apply])
    ext v
    simp
    ring
  have hq : HasFDerivAt (quad a b) ((a * (2 * z.re)) • reCLM + (b * (2 * z.im)) • imCLM) z := by
    have h1 := ((reCLM.hasFDerivAt (x := z)).fun_mul reCLM.hasFDerivAt).const_mul a
    have h2 := ((imCLM.hasFDerivAt (x := z)).fun_mul imCLM.hasFDerivAt).const_mul b
    refine ((h1.fun_add h2).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => by simp [quad, pow_two])
    ext v
    simp
    ring
  have hu : HasFDerivAt (fun v : ℂ => normSq v / r ^ 2)
      ((r ^ 2)⁻¹ • ((2 * z.re) • reCLM + (2 * z.im) • imCLM)) z := by
    simpa [div_eq_inv_mul] using hN.const_mul (r ^ 2)⁻¹
  have hb : HasFDerivAt (bump r h)
      (h • (deriv profile (normSq z / r ^ 2) •
        ((r ^ 2)⁻¹ • ((2 * z.re) • reCLM + (2 * z.im) • imCLM)))) z :=
    (((hp.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt z hu).const_mul h
  rw [(hq.fun_sub hb).fderiv] at h0
  have h1 := DFunLike.congr_fun h0 w
  set D := deriv profile (normSq z / r ^ 2)
  simp only [sub_apply, add_apply, smul_apply, reCLM_apply, imCLM_apply, smul_eq_mul, zero_apply,
    w] at h1
  have ha : a * a = 1 ∧ b * b = 1 ∧ |a| ≤ 1 ∧ |b| ≤ 1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hpos : 0 < z.re * z.re + z.im * z.im := by
    rw [← normSq_apply]
    exact normSq_pos.2 hz
  have hq' : |a * (z.re * z.re) + b * (z.im * z.im)| ≤ z.re * z.re + z.im * z.im := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_mul_self]
    · exact mul_le_of_le_one_left (mul_self_nonneg _) ha.2.2.1
    · exact mul_le_of_le_one_left (mul_self_nonneg _) ha.2.2.2
  have hD : h * (r ^ 2)⁻¹ * |D| ≤ 1 / 2 := by
    have h2 : h * (r ^ 2)⁻¹ ≤ 1 / (2 * (|C| + 1)) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hr2]
      exact hhκ
    refine (mul_le_mul h2 (hK _ (div_nonneg (normSq_nonneg z) hr2.le)) (abs_nonneg _)
      (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg C]
  have hX : |h * (r ^ 2)⁻¹ * D * (a * (z.re * z.re) + b * (z.im * z.im))| ≤
      1 / 2 * (z.re * z.re + z.im * z.im) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hh (inv_nonneg.2 hr2.le))]
    exact mul_le_mul hD hq' (abs_nonneg _) (by norm_num)
  have h3 : 2 * (z.re * z.re + z.im * z.im) =
      2 * (h * (r ^ 2)⁻¹ * D * (a * (z.re * z.re) + b * (z.im * z.im))) := by
    linear_combination h1 - 2 * z.re * z.re * ha.1 - 2 * z.im * z.im * ha.2.1
  linarith [(abs_le.1 hX).2]

end MorseCount

end FloerAnalysis
