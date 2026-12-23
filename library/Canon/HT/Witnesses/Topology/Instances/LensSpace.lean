import Canon.Topology.Instances.LensSpace
import Canon.Topology.Instances.LensSpace.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.CWComplex.Classical.Finite

open Metric Set Topology GeneralizedLensSpace
open scoped ComplexOrder

local notation "𝔼" n:max => EuclideanSpace ℂ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) (1 : ℝ)

noncomputable section

namespace HT.Witnesses.Topology.Instances.LensSpace

/-- The weights `ℓ = (1)`. -/
abbrev ℓ₁ : Fin 1 → ℤ := fun _ => 1

theorem odd_ℓ₁ : ∀ j, Odd (ℓ₁ j) := fun _ => odd_one

/-- The point `e^{iθ}` of `S¹ ⊂ ℂ`. -/
def circ (θ : ℝ) : 𝕊 1 := ⟨WithLp.toLp 2 fun _ => Complex.exp (θ * Complex.I), by
  simp [EuclideanSpace.norm_eq, Complex.norm_exp_ofReal_mul_I]⟩

theorem circ_apply (θ : ℝ) (j : Fin 1) : (circ θ : 𝔼 1) j = Complex.exp (θ * Complex.I) := rfl

theorem continuous_circ : Continuous circ :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 1 => ℂ).comp (continuous_pi fun _ =>
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))) _

theorem norm_coord (z : 𝕊 1) : ‖(z : 𝔼 1) 0‖ = 1 := by
  have h := mem_sphere_zero_iff_norm.1 z.2
  rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h

theorem sphere_ext {z w : 𝕊 1} (h : (z : 𝔼 1) 0 = (w : 𝔼 1) 0) : z = w :=
  Subtype.ext (PiLp.ext fun j => by rw [Subsingleton.elim j 0]; exact h)

theorem neg_coord (z : 𝕊 1) : ((-z : 𝕊 1) : 𝔼 1) 0 = -(z : 𝔼 1) 0 := by
  rw [coe_neg_sphere, PiLp.neg_apply]

theorem norm_fin_one (t : Fin 1 → ℝ) : ‖t‖ = |t 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]) (by simpa using norm_le_pi_norm t 0)

/-- The quotient map `S¹ → L_2(1)`. -/
abbrev π₁ : 𝕊 1 → GeneralizedLensSpace 2 ℓ₁ := GeneralizedLensSpace.mk 2 ℓ₁

/-- The invariant `-z²` of `[z] ∈ L_2(1)`. -/
def sqInv (z : 𝕊 1) : ℂ := -((z : 𝔼 1) 0) ^ 2

theorem continuous_sqInv : Continuous sqInv :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0).comp continuous_subtype_val).pow 2 |>.neg

theorem norm_sqInv (z : 𝕊 1) : ‖sqInv z‖ = 1 := by
  rw [sqInv, norm_neg, norm_pow, norm_coord, one_pow]

theorem π₁_eq_iff (z w : 𝕊 1) : π₁ z = π₁ w ↔ (w : 𝔼 1) 0 = (z : 𝔼 1) 0 ∨
    (w : 𝔼 1) 0 = -(z : 𝔼 1) 0 := by
  rw [π₁, LensSpaceSanity.mk_eq_mk_iff_two ℓ₁ odd_ℓ₁]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_coord z)
  · rintro (h | h)
    · exact Or.inl (sphere_ext h)
    · exact Or.inr (sphere_ext (h.trans (neg_coord z).symm))

theorem sqInv_eq_of_π₁_eq {z w : 𝕊 1} (h : π₁ z = π₁ w) : sqInv w = sqInv z := by
  rcases (π₁_eq_iff z w).1 h with h | h <;> simp only [sqInv, h, neg_sq]

/-- `[z] = [1]` iff `-z²` is not in the slit plane. -/
theorem π₁_eq_base_iff (z : 𝕊 1) : π₁ z = π₁ (circ 0) ↔ sqInv z ∉ Complex.slitPlane := by
  have h1 : ((circ 0 : 𝕊 1) : 𝔼 1) 0 = 1 := by simp [circ_apply]
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not, sqInv, neg_nonpos, π₁_eq_iff, h1]
  have key : ((z : 𝔼 1) 0) ^ 2 = 1 ^ 2 ↔ (z : 𝔼 1) 0 = 1 ∨ (z : 𝔼 1) 0 = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg
  constructor
  · intro h
    have : ((z : 𝔼 1) 0) ^ 2 = 1 ^ 2 := key.2 (h.imp (fun h => h.symm) fun h => by
      rw [h, neg_neg])
    rw [this, one_pow]
    exact zero_le_one
  · intro h
    have hn : ‖((z : 𝔼 1) 0) ^ 2‖ = 1 := by rw [norm_pow, norm_coord, one_pow]
    have h2 := Complex.eq_coe_norm_of_nonneg h
    rw [hn, Complex.ofReal_one] at h2
    exact (key.1 (h2.trans (one_pow 2).symm)).imp (fun h => h.symm) fun h => by rw [h, neg_neg]

theorem exists_π₁ (y : GeneralizedLensSpace 2 ℓ₁) : ∃ z, π₁ z = y := Quotient.exists_rep y

theorem coord_sq (z : 𝕊 1) : ((z : 𝔼 1) 0) ^ 2 = -sqInv z := by rw [sqInv, neg_neg]

theorem sqInv_circ (θ : ℝ) : sqInv (circ θ) = Complex.exp (↑(2 * θ - Real.pi) * Complex.I) := by
  have h : (↑(2 * θ - Real.pi) * Complex.I : ℂ) = θ * Complex.I + θ * Complex.I -
      Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I, sqInv, circ_apply]
  ring

theorem circ_ne_base {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) : π₁ (circ θ) ≠ π₁ (circ 0) := by
  intro h
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rcases (π₁_eq_iff _ _).1 h with h | h <;>
  · have := congrArg Complex.im h
    simp only [circ_apply, Complex.exp_ofReal_mul_I_im, Complex.neg_im, Real.sin_zero] at this
    linarith

theorem mem_ball_iff (t : Fin 1 → ℝ) : t ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |t 0| < 1 := by
  rw [mem_ball_zero_iff, norm_fin_one]

theorem mem_closedBall_iff (t : Fin 1 → ℝ) : t ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |t 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_fin_one]

theorem mem_sphere_iff (t : Fin 1 → ℝ) : t ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |t 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one]

/-- The coordinate `arg(-z²)/π ∈ (-1, 1]` of `z ∈ S¹`. -/
def coord (z : 𝕊 1) : Fin 1 → ℝ := fun _ => Complex.arg (sqInv z) / Real.pi

/-- The inverse of the characteristic map of the `1`-cell, `[z] ↦ arg(-z²)/π`. -/
def invL : GeneralizedLensSpace 2 ℓ₁ → (Fin 1 → ℝ) :=
  Quotient.lift (s := MulAction.orbitRel (Subgroup.zpowers (rotation 2 ℓ₁)) (𝕊 1)) coord
    fun a b hab => by
      have h : π₁ a = π₁ b := Quotient.sound hab
      show coord a = coord b
      unfold coord
      rw [sqInv_eq_of_π₁_eq h]

theorem invL_π₁ (z : 𝕊 1) : invL (π₁ z) = coord z := rfl

/-- The angle `π(t+1)/2` of `t ∈ [-1, 1]`. -/
def angle (t : Fin 1 → ℝ) : ℝ := Real.pi * (t 0 + 1) / 2

theorem continuous_angle : Continuous angle := by
  unfold angle
  fun_prop

/-- The characteristic map of the `0`-cell: the vertex `[1]`. -/
def map0 : PartialEquiv (Fin 0 → ℝ) (GeneralizedLensSpace 2 ℓ₁) where
  toFun _ := π₁ (circ 0)
  invFun _ := 0
  source := ball 0 1
  target := {π₁ (circ 0)}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := hy.symm

/-- The characteristic map `t ↦ [e^{iπ(t+1)/2}]` of the `1`-cell, inverse `[z] ↦ arg(-z²)/π` on
`L_2(1) \ {[1]}`. -/
def map1 : PartialEquiv (Fin 1 → ℝ) (GeneralizedLensSpace 2 ℓ₁) where
  toFun t := π₁ (circ (angle t))
  invFun := invL
  source := ball 0 1
  target := {y | y ≠ π₁ (circ 0)}
  map_source' t ht := by
    rw [mem_ball_iff, abs_lt] at ht
    refine circ_ne_base ?_ ?_ <;> · unfold angle; nlinarith [Real.pi_pos]
  map_target' y hy := by
    obtain ⟨z, rfl⟩ := exists_π₁ y
    have hz : sqInv z ∈ Complex.slitPlane := not_not.1 (mt (π₁_eq_base_iff z).2 hy)
    rw [invL_π₁, mem_ball_iff, coord, abs_div, abs_of_pos Real.pi_pos,
      div_lt_one Real.pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hz).1⟩
  left_inv' t ht := by
    rw [mem_ball_iff, abs_lt] at ht
    funext j
    rw [Subsingleton.elim j 0, invL_π₁, coord, sqInv_circ,
      show 2 * angle t - Real.pi = Real.pi * t 0 by unfold angle; ring,
      Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
    · field_simp
    · constructor <;> nlinarith [Real.pi_pos]
  right_inv' y hy := by
    obtain ⟨z, rfl⟩ := exists_π₁ y
    rw [invL_π₁, π₁_eq_iff]
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [coord_sq, coord_sq, sqInv_circ,
      show 2 * angle (coord z) - Real.pi = Complex.arg (sqInv z) by
        unfold angle coord; field_simp; ring]
    have hv := Complex.norm_mul_exp_arg_mul_I (sqInv z)
    rw [norm_sqInv, Complex.ofReal_one, one_mul] at hv
    rw [hv]

theorem continuous_map1 : Continuous map1 :=
  (GeneralizedLensSpace.mk 2 ℓ₁).continuous.comp (continuous_circ.comp continuous_angle)

theorem isOpen_iff (s : Set (GeneralizedLensSpace 2 ℓ₁)) : IsOpen s ↔ IsOpen (π₁ ⁻¹' s) :=
  Iff.rfl

theorem preimage_target : π₁ ⁻¹' map1.target = sqInv ⁻¹' Complex.slitPlane := by
  ext z
  change π₁ z ≠ π₁ (circ 0) ↔ _
  rw [ne_eq, π₁_eq_base_iff, not_not]
  rfl

theorem continuousOn_invL : ContinuousOn invL map1.target := by
  have hV : IsOpen (sqInv ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage continuous_sqInv
  have hT : IsOpen map1.target := (isOpen_iff _).2 (by rw [preimage_target]; exact hV)
  have ha : ContinuousOn (fun z => Complex.arg (sqInv z)) (sqInv ⁻¹' Complex.slitPlane) :=
    continuousOn_of_forall_continuousAt fun z hz =>
      (Complex.continuousAt_arg hz).comp (f := sqInv) continuous_sqInv.continuousAt
  have hc : ContinuousOn coord (sqInv ⁻¹' Complex.slitPlane) :=
    continuousOn_pi.2 fun _ => ha.div_const _
  rw [continuousOn_open_iff hT]
  intro t ht
  rw [isOpen_iff, preimage_inter, preimage_target]
  exact hc.isOpen_inter_preimage hV ht

theorem circ_mem_hatcherCell_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    circ θ ∈ hatcherCell 2 1 1 := by
  refine ⟨fun j hj => absurd hj (by have := j.isLt; omega), fun j _ =>
    ⟨1, zero_le_one, θ, ⟨h0, ?_⟩, by simp [circ_apply]⟩⟩
  norm_num
  exact h1

theorem image_map0 : map0 '' closedBall 0 1 = {π₁ (circ 0)} :=
  Set.Nonempty.image_const ⟨0, mem_closedBall_self zero_le_one⟩ _

theorem hatcherCell_zero : hatcherCell 2 1 0 = {circ 0} := by
  ext z
  constructor
  · intro h
    obtain ⟨r, hr, θ, hθ, hz⟩ := h.2 0 rfl
    have hθ0 : θ = 0 := by
      simp only [Nat.zero_mod, Nat.cast_zero, mul_zero, Set.mem_Icc] at hθ
      linarith [hθ.1, hθ.2]
    rw [hθ0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hz
    have hn := norm_coord z
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hn
    refine sphere_ext ?_
    rw [hz, hn, circ_apply]
    simp
  · rintro rfl
    refine ⟨fun j hj => absurd hj (by have := j.isLt; omega), fun j _ =>
      ⟨1, zero_le_one, 0, ⟨le_rfl, by simp⟩, by simp [circ_apply]⟩⟩

theorem image_map1 : map1 '' closedBall 0 1 = π₁ '' hatcherCell 2 1 1 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_closedBall_iff, abs_le] at ht
    refine ⟨circ (angle t), circ_mem_hatcherCell_one ?_ ?_, rfl⟩ <;>
    · unfold angle; nlinarith [Real.pi_pos]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, θ, hθ, hzθ⟩ := hz.2 0 rfl
    norm_num at hθ
    have hn := norm_coord z
    rw [hzθ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr] at hn
    have hpi := Real.pi_pos
    refine ⟨fun _ => 2 * θ / Real.pi - 1, ?_, ?_⟩
    · rw [mem_closedBall_iff, abs_le]
      constructor
      · have : 0 ≤ 2 * θ / Real.pi := div_nonneg (by linarith [hθ.1]) hpi.le
        linarith
      · have : 2 * θ / Real.pi ≤ 2 := by rw [div_le_iff₀ hpi]; linarith [hθ.2]
        linarith
    · change π₁ (circ (angle _)) = π₁ z
      congr 1
      refine sphere_ext ?_
      rw [circ_apply, hzθ, hn, Complex.ofReal_one, one_mul]
      congr 3
      unfold angle
      field_simp
      ring

/-- The cells of `L_2(1)`: one in each dimension `0, 1`. -/
def cell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic maps: `map0` in dimension `0`, `map1` in dimension `1`. -/
def map : (n : ℕ) → cell n → PartialEquiv (Fin n → ℝ) (GeneralizedLensSpace 2 ℓ₁)
  | 0, _ => map0
  | 1, _ => map1
  | _ + 2, i => Empty.elim i

theorem pairwiseDisjoint :
    (univ : Set (Σ n, cell n)).PairwiseDisjoint (fun ni ↦ map ni.1 ni.2 '' ball 0 1) := by
  have h01 : Disjoint (map0 '' ball 0 1) (map1 '' ball 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, -, rfl⟩ ⟨t, ht, h⟩
    exact map1.map_source ht h
  rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | n', i'⟩ - hne
  all_goals first
    | exact absurd rfl hne
    | exact h01
    | exact h01.symm
    | exact Empty.elim i
    | exact Empty.elim i'

theorem mapsTo (n : ℕ) (i : cell n) :
    MapsTo (map n i) (sphere 0 1) (⋃ (m < n) (j : cell m), map m j '' closedBall 0 1) := by
  match n, i with
  | 0, _ =>
    intro x hx
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
    exact absurd hx zero_ne_one
  | 1, _ =>
    intro t ht
    rw [mem_sphere_iff, abs_eq zero_le_one] at ht
    simp only [mem_iUnion]
    refine ⟨0, zero_lt_one, (), 0, mem_closedBall_self zero_le_one, ?_⟩
    change π₁ (circ 0) = π₁ (circ (angle t))
    rcases ht with ht | ht
    · rw [π₁_eq_iff, circ_apply, circ_apply,
        show angle t = Real.pi by unfold angle; rw [ht]; ring, Complex.exp_pi_mul_I]
      right
      simp
    · rw [show angle t = 0 by unfold angle; rw [ht]; ring]
  | _ + 2, i => exact Empty.elim i

theorem union : ⋃ (n : ℕ) (j : cell n), map n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_univ_subset
    ((LensSpaceSanity.mk_image_hatcherCell_top ℓ₁ odd_ℓ₁).symm.subset.trans ?_)
  rw [← image_map1]
  exact subset_iUnion₂ (s := fun n (j : cell n) => map n j '' closedBall 0 1) 1 ()

/-- The finite CW complex `L_2(1) = e⁰ ∪ e¹`. -/
@[instance_reducible]
def cwComplexL : CWComplex (univ : Set (GeneralizedLensSpace 2 ℓ₁)) :=
  CWComplex.mkFinite univ cell map
    (Filter.eventually_atTop.2 ⟨2, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact inferInstanceAs (IsEmpty Empty)⟩)
    (fun n => match n with
      | 0 => inferInstanceAs (Finite Unit)
      | 1 => inferInstanceAs (Finite Unit)
      | _ + 2 => inferInstanceAs (Finite Empty))
    (fun n i => match n, i with
      | 0, _ => rfl
      | 1, _ => rfl
      | _ + 2, i => Empty.elim i)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_map1.continuousOn
      | _ + 2, i => Empty.elim i)
    (fun n i => match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuousOn_invL
      | _ + 2, i => Empty.elim i)
    pairwiseDisjoint mapsTo union

/-- Hatcher's CW structure on the lens space `L_2(1) = S¹/±1 = RP¹` (`n = 1`, `m = 2`, `ℓ = (1)`):
the `0`-cell is the image of the vertex `1` (`B⁰`), the `1`-cell the image of the arc
`B¹ = {e^{iθ} | 0 ≤ θ ≤ π}`. So there is exactly one cell in each of dimensions `0` and `1`,
and no cells in dimension `≥ 2`.
Original citation: Hatcher, Algebraic Topology, Example 2.43.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §6.2 (n = 1, p = 2); Møller, From singular
chains to Alexander Duality, 1.81.
Catalogue: ht-con-cw-structure-on-a-lens-space. -/
def cwStructure : CWStructure 2 ℓ₁ where
  cwComplex := cwComplexL
  cellEquiv d hd := match d, hd with
    | 0, _ => Equiv.refl Unit
    | 1, _ => Equiv.refl Unit
    | _ + 2, h => absurd h (by omega)
  isEmpty_cell d hd := match d, hd with
    | 0, h => absurd h (by omega)
    | 1, h => absurd h (by omega)
    | _ + 2, _ => inferInstanceAs (IsEmpty Empty)
  closedCell_eq d hd := match d, hd with
    | 0, _ => image_map0.trans (by rw [hatcherCell_zero, image_singleton])
    | 1, _ => image_map1
    | _ + 2, h => absurd h (by omega)

end HT.Witnesses.Topology.Instances.LensSpace
