import Canon.Braid.Homological.HalfTwist
import Canon.Braid.Homological.PairConfig
import Canon.Lemmas.Topology.ClosedBallPairs
import Canon.Lemmas.Topology.DiscTwist
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for the configuration space of unordered pairs

The points of `PairConfig P` are exactly the unordered pairs, in Mathlib's sense `Sym2`, of two
distinct unmarked points of the closed unit disc; its topology is the quotient topology of the
space of ordered pairs, it is Hausdorff and path connected.  The base configuration consists of
two points of the boundary circle in the lower half plane, one on each side of the imaginary
axis, and every homeomorphism of the group fixes it.  The source takes any two distinct points
of the boundary circle: every such configuration is fixed by the group and is joined to the
base configuration by a path of such configurations.  The induced maps form an action of the
group, computed on an explicit twist of the disc without marked points and on the half twist of
the disc with two marked points; two arcs of points that never meet give an arc of pairs.
-/

namespace Braid

namespace PairConfigSanity

open Metric

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The unordered pair does not depend on the order of its two points. -/
theorem mk_comm (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    PairConfig.mk P x y hx hy hxy = PairConfig.mk P y x hy hx hxy.symm :=
  Quotient.sound (Or.inr rfl)

/-- Two unordered pairs are equal exactly when they consist of the same two points. -/
theorem mk_eq_mk_iff (x y x' y' : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) (hx' : (x' : ℂ) ∉ punctures P)
    (hy' : (y' : ℂ) ∉ punctures P) (hxy' : x' ≠ y') :
    PairConfig.mk P x y hx hy hxy = PairConfig.mk P x' y' hx' hy' hxy' ↔
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mk_comm P _ _ _ _ _

/-- Every configuration is the unordered pair of two distinct unmarked points. -/
theorem exists_eq_mk (c : PairConfig P) :
    ∃ (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P) (hy : (y : ℂ) ∉ punctures P)
      (hxy : x ≠ y), c = PairConfig.mk P x y hx hy hxy := by
  induction c using Quotient.inductionOn with
  | _ w => exact ⟨w.1.1, w.1.2, w.2.1, w.2.2.1, w.2.2.2, rfl⟩

/-- The two points of a configuration, as an unordered pair of points of the disc in Mathlib's
sense. -/
def toSym2 : PairConfig P → Sym2 (closedBall (0 : ℂ) 1) :=
  Quotient.lift (fun w : orderedConfig P => s(w.1.1, w.1.2)) (by
    rintro a b (h | h)
    · simp only [h]
    · simp only [h, Prod.fst_swap, Prod.snd_swap]
      exact Sym2.eq_swap)

theorem toSym2_mk (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    toSym2 P (PairConfig.mk P x y hx hy hxy) = s(x, y) :=
  rfl

/-- A configuration is determined by its two points. -/
theorem toSym2_injective : Function.Injective (toSym2 P) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ w =>
    induction b using Quotient.inductionOn with
    | _ w' =>
      have h' : s(w.1.1, w.1.2) = s(w'.1.1, w'.1.2) := h
      rw [Sym2.eq_iff] at h'
      refine Quotient.sound ?_
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)

/-- **The configurations are the unordered pairs of two distinct unmarked points of the disc**:
an unordered pair of points of the disc comes from a configuration exactly when its two points
differ and neither is marked. -/
theorem range_toSym2 :
    Set.range (toSym2 P) =
      {z | ¬ z.IsDiag ∧ ∀ x : closedBall (0 : ℂ) 1, x ∈ z → (x : ℂ) ∉ punctures P} := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    induction c using Quotient.inductionOn with
    | _ w =>
      refine ⟨?_, ?_⟩
      · show ¬ Sym2.IsDiag s(w.1.1, w.1.2)
        rw [Sym2.mk_isDiag_iff]
        exact w.2.2.2
      · intro x hx
        have hx' : x ∈ s(w.1.1, w.1.2) := hx
        rw [Sym2.mem_iff] at hx'
        rcases hx' with rfl | rfl
        · exact w.2.1
        · exact w.2.2.1
  · rintro ⟨h1, h2⟩
    induction z using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at h1
      exact ⟨PairConfig.mk P x y (h2 x (Sym2.mem_mk_left x y)) (h2 y (Sym2.mem_mk_right x y)) h1,
        rfl⟩

/-- A point taken twice is not a configuration. -/
theorem diag_not_mem_range (x : closedBall (0 : ℂ) 1) : s(x, x) ∉ Set.range (toSym2 P) := by
  rw [range_toSym2]
  exact fun h => h.1 (Sym2.mk_isDiag_iff.2 rfl)

/-- A pair with a marked point is not a configuration. -/
theorem marked_not_mem_range (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∈ punctures P) :
    s(x, y) ∉ Set.range (toSym2 P) := by
  rw [range_toSym2]
  exact fun h => h.2 x (Sym2.mem_mk_left x y) hx

/-- The topology of the configuration space is the quotient topology of the space of ordered
pairs. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap
    (fun w : orderedConfig P => (Quotient.mk (swapSetoid P) w : PairConfig P)) :=
  isQuotientMap_quotient_mk'

/-- The sum and the product of the two points of a configuration. -/
noncomputable def sumProd : PairConfig P → ℂ × ℂ :=
  Quotient.lift (fun w : orderedConfig P => ((w.1.1 : ℂ) + w.1.2, (w.1.1 : ℂ) * w.1.2)) (by
    rintro a b (h | h)
    · simp only [h]
    · simp only [h, Prod.fst_swap, Prod.snd_swap, add_comm, mul_comm])

theorem continuous_sumProd : Continuous (sumProd P) :=
  Continuous.quotient_lift (by fun_prop) _

/-- A configuration is determined by the sum and the product of its two points. -/
theorem sumProd_injective : Function.Injective (sumProd P) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ w =>
    induction b using Quotient.inductionOn with
    | _ w' =>
      have h' : ((w.1.1 : ℂ) + w.1.2, (w.1.1 : ℂ) * w.1.2) =
          ((w'.1.1 : ℂ) + w'.1.2, (w'.1.1 : ℂ) * w'.1.2) := h
      have h1 : (w.1.1 : ℂ) + w.1.2 = (w'.1.1 : ℂ) + w'.1.2 := congrArg Prod.fst h'
      have h2 : (w.1.1 : ℂ) * w.1.2 = (w'.1.1 : ℂ) * w'.1.2 := congrArg Prod.snd h'
      have h3 : ((w.1.1 : ℂ) - w'.1.1) * ((w.1.1 : ℂ) - w'.1.2) = 0 := by
        linear_combination (w.1.1 : ℂ) * h1 - h2
      refine Quotient.sound ?_
      rcases mul_eq_zero.1 h3 with h4 | h4
      · have h5 : (w.1.1 : ℂ) = w'.1.1 := sub_eq_zero.1 h4
        have h6 : (w.1.2 : ℂ) = w'.1.2 := by linear_combination h1 - h5
        exact Or.inl (Prod.ext (Subtype.ext h5) (Subtype.ext h6))
      · have h5 : (w.1.1 : ℂ) = w'.1.2 := sub_eq_zero.1 h4
        have h6 : (w.1.2 : ℂ) = w'.1.1 := by linear_combination h1 - h5
        exact Or.inr (Prod.ext (Subtype.ext h5) (Subtype.ext h6))

/-- The configuration space is a Hausdorff space. -/
theorem t2Space : T2Space (PairConfig P) :=
  T2Space.of_injective_continuous (sumProd_injective P) (continuous_sumProd P)

/-- The configuration space is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace (PairConfig P) := by
  refine ⟨⟨PairConfig.base P⟩, fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ w =>
    induction b using Quotient.inductionOn with
    | _ w' =>
      have hs : (punctures P).Countable := (P.finite_toSet.image _).countable
      obtain ⟨γ⟩ := (joinedIn_iff_joined w.2 w'.2).1
        (Complex.joinedIn_closedBall_pairs hs w.2 w'.2)
      exact ⟨γ.map continuous_quotient_mk'⟩

/-- The two points of the base configuration lie on the boundary circle, in the lower half
plane. -/
theorem base_boundary_lower (x : closedBall (0 : ℂ) 1) (hx : x ∈ toSym2 P (PairConfig.base P)) :
    ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im < 0 := by
  have hx' : x ∈ s((⟨baseWest, by simp [norm_baseWest]⟩ : closedBall (0 : ℂ) 1),
      (⟨baseEast, by simp [norm_baseEast]⟩ : closedBall (0 : ℂ) 1)) := hx
  rw [Sym2.mem_iff] at hx'
  rcases hx' with rfl | rfl
  · exact ⟨norm_baseWest, by norm_num [baseWest]⟩
  · exact ⟨norm_baseEast, by norm_num [baseEast]⟩

/-- One point of the base configuration lies to the left of the imaginary axis and the other to
the right. -/
theorem base_left_right : ∃ x y : closedBall (0 : ℂ) 1,
    toSym2 P (PairConfig.base P) = s(x, y) ∧ (x : ℂ).re < 0 ∧ 0 < (y : ℂ).re :=
  ⟨⟨baseWest, by simp [norm_baseWest]⟩, ⟨baseEast, by simp [norm_baseEast]⟩, rfl,
    by norm_num [baseWest], by norm_num [baseEast]⟩

/-- The induced map sends the pair `{x, y}` to `{h x, h y}`. -/
theorem map_mk (h : discHomeoGroup P) (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    PairConfig.map P h (PairConfig.mk P x y hx hy hxy) =
      PairConfig.mk P (h.1 x) (h.1 y) ((h.2.2 x).not.2 hx) ((h.2.2 y).not.2 hy)
        (fun e => hxy (h.1.injective e)) :=
  rfl

/-- On the two points of a configuration, the induced map is Mathlib's map of unordered pairs. -/
theorem toSym2_map (h : discHomeoGroup P) (c : PairConfig P) :
    toSym2 P (PairConfig.map P h c) = Sym2.map h.1 (toSym2 P c) := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- The identity induces the identity. -/
theorem map_one (c : PairConfig P) : PairConfig.map P 1 c = c := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- The induced maps compose as the homeomorphisms do. -/
theorem map_mul (h g : discHomeoGroup P) (c : PairConfig P) :
    PairConfig.map P (h * g) c = PairConfig.map P h (PairConfig.map P g c) := by
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- The inverse homeomorphism induces the inverse map. -/
theorem map_inv (h : discHomeoGroup P) : PairConfig.map P h⁻¹ = (PairConfig.map P h).symm :=
  rfl

/-- Every homeomorphism of the group fixes the base configuration, whose points lie on the
boundary circle. -/
theorem map_base (h : discHomeoGroup P) :
    PairConfig.map P h (PairConfig.base P) = PairConfig.base P := by
  apply toSym2_injective
  rw [toSym2_map]
  show Sym2.map h.1 s((⟨baseWest, by simp [norm_baseWest]⟩ : closedBall (0 : ℂ) 1),
      (⟨baseEast, by simp [norm_baseEast]⟩ : closedBall (0 : ℂ) 1)) = s(_, _)
  rw [Sym2.map_mk, h.2.1 _ norm_baseWest, h.2.1 _ norm_baseEast]

/-- Every homeomorphism of the group fixes every configuration whose two points lie on the
boundary circle. -/
theorem map_eq_self_of_boundary (h : discHomeoGroup P) (c : PairConfig P)
    (hc : ∀ z ∈ toSym2 P c, ‖(z : ℂ)‖ = 1) : PairConfig.map P h c = c := by
  apply toSym2_injective
  rw [toSym2_map]
  have h1 : Sym2.map h.1 (toSym2 P c) = Sym2.map id (toSym2 P c) :=
    Sym2.map_congr fun z hz => h.2.1 z (hc z hz)
  rw [h1, Sym2.map_id]
  rfl

/-- The centre of the disc. -/
noncomputable def centre : closedBall (0 : ℂ) 1 :=
  ⟨0, by simp⟩

/-- The point `1 / 4` of the disc. -/
noncomputable def quarter : closedBall (0 : ℂ) 1 :=
  ⟨1 / 4, by
    rw [mem_closedBall_zero_iff]
    norm_num⟩

/-- The point `i / 4` of the disc. -/
noncomputable def quarterI : closedBall (0 : ℂ) 1 :=
  ⟨Complex.I / 4, by
    rw [mem_closedBall_zero_iff]
    norm_num⟩

/-- A twist of the disc without marked points: the rotation by a quarter turn, counterclockwise,
on the disc of radius `1 / 2`, fading out towards the boundary circle. -/
noncomputable def quarterTwist : discHomeoGroup (∅ : Finset (Metric.ball (0 : ℂ) 1)) :=
  ⟨DiscTwist.homeo 0 1 one_pos (by simp) (Real.pi / 2),
    fun z hz => Subtype.ext (DiscTwist.rotate_of_norm_eq_one one_pos (by simp) _ hz),
    fun z => by simp [punctures]⟩

theorem quarterTwist_centre : quarterTwist.1 centre = centre := by
  apply Subtype.ext
  show DiscTwist.rotate 0 1 (Real.pi / 2) 0 = 0
  simp [DiscTwist.rotate]

theorem quarterTwist_quarter : quarterTwist.1 quarter = quarterI := by
  apply Subtype.ext
  show DiscTwist.rotate 0 1 (Real.pi / 2) (1 / 4) = Complex.I / 4
  rw [DiscTwist.rotate_of_le_half one_pos _ (by norm_num)]
  have h : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]
  ring

theorem centre_ne_quarter : centre ≠ quarter := by
  intro h
  have h' : (0 : ℂ) = 1 / 4 := congrArg Subtype.val h
  norm_num at h'

theorem centre_ne_quarterI : centre ≠ quarterI := by
  intro h
  have h' : (0 : ℂ) = Complex.I / 4 := congrArg Subtype.val h
  have h2 := congrArg Complex.im h'
  norm_num at h2

/-- **The induced map of a twist.**  The quarter twist moves the configuration `{0, 1 / 4}` to
the configuration `{0, i / 4}`, which is a different one. -/
theorem map_quarterTwist :
    PairConfig.map ∅ quarterTwist
        (PairConfig.mk ∅ centre quarter (by simp [punctures]) (by simp [punctures])
          centre_ne_quarter) =
      PairConfig.mk ∅ centre quarterI (by simp [punctures]) (by simp [punctures])
        centre_ne_quarterI ∧
    PairConfig.mk ∅ centre quarterI (by simp [punctures]) (by simp [punctures])
        centre_ne_quarterI ≠
      PairConfig.mk ∅ centre quarter (by simp [punctures]) (by simp [punctures])
        centre_ne_quarter := by
  constructor
  · rw [map_mk]
    apply toSym2_injective
    rw [toSym2_mk, toSym2_mk, quarterTwist_centre, quarterTwist_quarter]
  · rw [Ne, mk_eq_mk_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · have h' : Complex.I / 4 = 1 / 4 := congrArg Subtype.val h
      have h2 := congrArg Complex.im h'
      norm_num at h2
    · exact centre_ne_quarter h

/-- **Arcs of pairs.**  Two arcs of unmarked points of the disc that never meet give a
continuous arc of the configuration space: the arc `{α, β}` of the source. -/
theorem continuous_mk_arc (α β : C(unitInterval, closedBall (0 : ℂ) 1))
    (hα : ∀ s, (α s : ℂ) ∉ punctures P) (hβ : ∀ s, (β s : ℂ) ∉ punctures P)
    (hαβ : ∀ s, α s ≠ β s) :
    Continuous fun s => PairConfig.mk P (α s) (β s) (hα s) (hβ s) (hαβ s) := by
  have h : Continuous fun s : unitInterval =>
      (⟨(α s, β s), hα s, hβ s, hαβ s⟩ : orderedConfig P) :=
    Continuous.subtype_mk (α.continuous.prodMk β.continuous) _
  exact continuous_quotient_mk'.comp h

/-- Two distinct points of the unit circle are `exp (a i)` and `exp (b i)` for real numbers `a`
and `b` with `0 < b - a < 2 π`. -/
theorem exists_angles {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ a b : ℝ, u = Complex.exp (a * Complex.I) ∧ v = Complex.exp (b * Complex.I) ∧
      0 < b - a ∧ b - a < 2 * Real.pi := by
  have hu' : u = Complex.exp (u.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at h
    simpa using h.symm
  have hv' : v = Complex.exp (v.arg * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I v
    rw [hv] at h
    simpa using h.symm
  have hne : u.arg ≠ v.arg := fun h => huv (by rw [hu', hv', h])
  have hu1 := Complex.neg_pi_lt_arg u
  have hu2 := Complex.arg_le_pi u
  have hv1 := Complex.neg_pi_lt_arg v
  have hv2 := Complex.arg_le_pi v
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u.arg, v.arg, hu', hv', by linarith, by linarith⟩
  · refine ⟨u.arg, v.arg + 2 * Real.pi, hu', ?_, by linarith, by linarith⟩
    have h2 : ((v.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        v.arg * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hv'

/-- Two angles that differ by less than a full turn give two distinct points of the circle. -/
theorem exp_ne_exp {s t : ℝ} (h0 : 0 < t - s) (h1 : t - s < 2 * Real.pi) :
    Complex.exp (s * Complex.I) ≠ Complex.exp (t * Complex.I) := by
  intro h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 : s = t + n * (2 * Real.pi) := by
    have h3 := congrArg Complex.im hn
    simpa using h3
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) * (2 * Real.pi) < 0 := by linarith
  have h5 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith
  have h6 : (n : ℝ) < 0 := by
    by_contra hcon
    have : 0 ≤ (n : ℝ) * (2 * Real.pi) := mul_nonneg (not_lt.1 hcon) (by positivity)
    linarith
  have h7 : (-1 : ℝ) < n := by
    by_contra hcon
    have : (n : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity)
    linarith
  have h8 : n < 0 := by exact_mod_cast h6
  have h9 : -1 < n := by exact_mod_cast h7
  omega

/-- The point `exp (θ i)` of the boundary circle. -/
noncomputable def circlePoint (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (θ * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

theorem continuous_circlePoint : Continuous circlePoint :=
  Continuous.subtype_mk (by fun_prop) _

theorem norm_circlePoint (θ : ℝ) : ‖(circlePoint θ : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- **The choice of the base configuration.**  The source takes any two distinct points of the
boundary circle.  Every configuration of two distinct boundary points is joined to the base
configuration by a path of configurations of boundary points, and every homeomorphism of the
group fixes every configuration on this path. -/
theorem exists_path_base (x y : closedBall (0 : ℂ) 1) (hx : ‖(x : ℂ)‖ = 1) (hy : ‖(y : ℂ)‖ = 1)
    (hxy : x ≠ y) :
    ∃ γ : Path (PairConfig.mk P x y (not_mem_punctures_of_norm_eq_one P hx)
        (not_mem_punctures_of_norm_eq_one P hy) hxy) (PairConfig.base P),
      (∀ t, ∀ z ∈ toSym2 P (γ t), ‖(z : ℂ)‖ = 1) ∧
        ∀ (h : discHomeoGroup P) (t : unitInterval), PairConfig.map P h (γ t) = γ t := by
  obtain ⟨a, b, ha, hb, hab0, hab1⟩ :=
    exists_angles hx hy (fun h => hxy (Subtype.ext h))
  obtain ⟨a', b', ha', hb', hab0', hab1'⟩ :=
    exists_angles norm_baseWest norm_baseEast baseWest_ne_baseEast
  let α : C(unitInterval, closedBall (0 : ℂ) 1) :=
    ⟨fun t => circlePoint (a + t * (a' - a)), continuous_circlePoint.comp (by fun_prop)⟩
  let β : C(unitInterval, closedBall (0 : ℂ) 1) :=
    ⟨fun t => circlePoint (b + t * (b' - b)), continuous_circlePoint.comp (by fun_prop)⟩
  have hα : ∀ s, (α s : ℂ) ∉ punctures P := fun s =>
    not_mem_punctures_of_norm_eq_one P (norm_circlePoint _)
  have hβ : ∀ s, (β s : ℂ) ∉ punctures P := fun s =>
    not_mem_punctures_of_norm_eq_one P (norm_circlePoint _)
  have hαβ : ∀ s, α s ≠ β s := by
    intro s h
    have h1 : Complex.exp (((a + s * (a' - a) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((b + s * (b' - b) : ℝ) : ℂ) * Complex.I) := congrArg Subtype.val h
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    refine exp_ne_exp ?_ ?_ h1
    · have : (b + s * (b' - b)) - (a + s * (a' - a)) = (1 - s) * (b - a) + s * (b' - a') := by
        ring
      rw [this]
      rcases eq_or_lt_of_le hs0 with h0 | h0
      · rw [← h0]
        linarith
      · have : 0 ≤ (1 - (s : ℝ)) * (b - a) := mul_nonneg (by linarith) hab0.le
        have : 0 < (s : ℝ) * (b' - a') := mul_pos h0 hab0'
        linarith
    · have : (b + s * (b' - b)) - (a + s * (a' - a)) = (1 - s) * (b - a) + s * (b' - a') := by
        ring
      rw [this]
      rcases eq_or_lt_of_le hs0 with h0 | h0
      · rw [← h0]
        linarith
      · have h2 : (1 - (s : ℝ)) * (b - a) ≤ (1 - s) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hab1.le (by linarith)
        have h3 : (s : ℝ) * (b' - a') < s * (2 * Real.pi) := mul_lt_mul_of_pos_left hab1' h0
        linarith
  have hsrc : PairConfig.mk P (α 0) (β 0) (hα 0) (hβ 0) (hαβ 0) =
      PairConfig.mk P x y (not_mem_punctures_of_norm_eq_one P hx)
        (not_mem_punctures_of_norm_eq_one P hy) hxy := by
    rw [mk_eq_mk_iff]
    refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show Complex.exp (((a + ((0 : unitInterval) : ℝ) * (a' - a) : ℝ) : ℂ) * Complex.I) = x
      rw [ha]
      simp
    · show Complex.exp (((b + ((0 : unitInterval) : ℝ) * (b' - b) : ℝ) : ℂ) * Complex.I) = y
      rw [hb]
      simp
  have htgt : PairConfig.mk P (α 1) (β 1) (hα 1) (hβ 1) (hαβ 1) = PairConfig.base P := by
    unfold PairConfig.base
    rw [mk_eq_mk_iff]
    refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · show Complex.exp (((a + ((1 : unitInterval) : ℝ) * (a' - a) : ℝ) : ℂ) * Complex.I) =
        baseWest
      rw [ha']
      simp
    · show Complex.exp (((b + ((1 : unitInterval) : ℝ) * (b' - b) : ℝ) : ℂ) * Complex.I) =
        baseEast
      rw [hb']
      simp
  let γ : Path (PairConfig.mk P x y (not_mem_punctures_of_norm_eq_one P hx)
      (not_mem_punctures_of_norm_eq_one P hy) hxy) (PairConfig.base P) :=
    { toFun := fun s => PairConfig.mk P (α s) (β s) (hα s) (hβ s) (hαβ s)
      continuous_toFun := continuous_mk_arc P α β hα hβ hαβ
      source' := hsrc
      target' := htgt }
  have hγ : ∀ t, ∀ z ∈ toSym2 P (γ t), ‖(z : ℂ)‖ = 1 := by
    intro t z hz
    have hz' : z ∈ s(α t, β t) := hz
    rw [Sym2.mem_iff] at hz'
    rcases hz' with rfl | rfl
    · exact norm_circlePoint _
    · exact norm_circlePoint _
  exact ⟨γ, hγ, fun h t => map_eq_self_of_boundary P h (γ t) (hγ t)⟩

/-- The point `1 / 6` of the disc. -/
noncomputable def sixth : closedBall (0 : ℂ) 1 :=
  ⟨((1 / 6 : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real]
    norm_num⟩

/-- The point `-1 / 6` of the disc. -/
noncomputable def negSixth : closedBall (0 : ℂ) 1 :=
  ⟨((-1 / 6 : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real]
    norm_num⟩

/-- The two standard marked points are `-1 / 3` and `1 / 3`; a real number of absolute value
less than `1 / 3` is none of them. -/
theorem notMem_punctures_two {x : ℝ} (hx : |x| < 1 / 3) :
    ((x : ℝ) : ℂ) ∉ punctures (standardPunctures 2) := by
  rw [mem_punctures_standardPunctures]
  rintro ⟨j, hj⟩
  have hj' : standardCoord 2 j = x := Complex.ofReal_injective hj
  rw [← hj'] at hx
  fin_cases j
  · norm_num [standardCoord, abs_lt] at hx
  · norm_num [standardCoord, abs_lt] at hx

/-- On the disc of radius `1 / 3` about the origin the half twist of the disc with two marked
points is the point reflection in the origin. -/
theorem halfTwist_two_apply (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ ≤ 1 / 3) :
    (((halfTwist 2 ⟨0, by norm_num⟩ : discHomeoGroup (standardPunctures 2)) :
      closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z : ℂ) = -z := by
  show DiscTwist.rotate ((standardMid 2 (0 : ℕ) : ℝ) : ℂ) (2 / (((2 : ℕ) : ℝ) + 1)) Real.pi
    (z : ℂ) = _
  have hmid : ((standardMid 2 (0 : ℕ) : ℝ) : ℂ) = 0 := by
    norm_num [standardMid]
  rw [hmid, DiscTwist.rotate_pi_of_le_half (by norm_num) (by rw [sub_zero]; norm_num; linarith)]
  ring

theorem centre_notMem :
    ((centre : closedBall (0 : ℂ) 1) : ℂ) ∉ punctures (standardPunctures 2) := by
  have h := notMem_punctures_two (x := 0) (by norm_num)
  simpa [centre] using h

theorem sixth_notMem : ((sixth : closedBall (0 : ℂ) 1) : ℂ) ∉ punctures (standardPunctures 2) :=
  notMem_punctures_two (by rw [abs_of_pos] <;> norm_num)

theorem negSixth_notMem :
    ((negSixth : closedBall (0 : ℂ) 1) : ℂ) ∉ punctures (standardPunctures 2) :=
  notMem_punctures_two (by rw [abs_of_neg] <;> norm_num)

theorem sixth_ne_negSixth : sixth ≠ negSixth := by
  intro h
  have h' : ((1 / 6 : ℝ) : ℂ) = ((-1 / 6 : ℝ) : ℂ) := congrArg Subtype.val h
  have h2 := Complex.ofReal_injective h'
  norm_num at h2

theorem centre_ne_sixth : centre ≠ sixth := by
  intro h
  have h' : (0 : ℂ) = ((1 / 6 : ℝ) : ℂ) := congrArg Subtype.val h
  rw [← Complex.ofReal_zero] at h'
  have h2 := Complex.ofReal_injective h'
  norm_num at h2

theorem centre_ne_negSixth : centre ≠ negSixth := by
  intro h
  have h' : (0 : ℂ) = ((-1 / 6 : ℝ) : ℂ) := congrArg Subtype.val h
  rw [← Complex.ofReal_zero] at h'
  have h2 := Complex.ofReal_injective h'
  norm_num at h2

theorem halfTwist_two_centre :
    (halfTwist 2 ⟨0, by norm_num⟩ : discHomeoGroup (standardPunctures 2)).1 centre = centre := by
  apply Subtype.ext
  rw [halfTwist_two_apply centre (by simp [centre])]
  simp [centre]

theorem halfTwist_two_sixth :
    (halfTwist 2 ⟨0, by norm_num⟩ : discHomeoGroup (standardPunctures 2)).1 sixth = negSixth := by
  apply Subtype.ext
  rw [halfTwist_two_apply sixth (by
    show ‖((1 / 6 : ℝ) : ℂ)‖ ≤ 1 / 3
    rw [Complex.norm_real]
    norm_num)]
  show -((1 / 6 : ℝ) : ℂ) = ((-1 / 6 : ℝ) : ℂ)
  push_cast
  ring

theorem halfTwist_two_negSixth :
    (halfTwist 2 ⟨0, by norm_num⟩ : discHomeoGroup (standardPunctures 2)).1 negSixth = sixth := by
  apply Subtype.ext
  rw [halfTwist_two_apply negSixth (by
    show ‖((-1 / 6 : ℝ) : ℂ)‖ ≤ 1 / 3
    rw [Complex.norm_real]
    norm_num)]
  show -((-1 / 6 : ℝ) : ℂ) = ((1 / 6 : ℝ) : ℂ)
  push_cast
  ring

/-- **The induced map of a half twist.**  In the disc with the two standard marked points
`-1 / 3` and `1 / 3`, the half twist that exchanges them moves the configuration `{0, 1 / 6}`
to the configuration `{0, -1 / 6}`, which is a different one. -/
theorem map_halfTwist_two :
    PairConfig.map (standardPunctures 2) (halfTwist 2 ⟨0, by norm_num⟩)
        (PairConfig.mk _ centre sixth centre_notMem sixth_notMem centre_ne_sixth) =
      PairConfig.mk _ centre negSixth centre_notMem negSixth_notMem centre_ne_negSixth ∧
    PairConfig.mk (standardPunctures 2) centre negSixth centre_notMem negSixth_notMem
        centre_ne_negSixth ≠
      PairConfig.mk _ centre sixth centre_notMem sixth_notMem centre_ne_sixth := by
  constructor
  · rw [map_mk]
    apply toSym2_injective
    rw [toSym2_mk, toSym2_mk, halfTwist_two_centre, halfTwist_two_sixth]
  · rw [Ne, mk_eq_mk_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact sixth_ne_negSixth h.symm
    · exact centre_ne_sixth h

/-- **A configuration fixed by a map that fixes neither of its points.**  The half twist of the
disc with two marked points exchanges the points `1 / 6` and `-1 / 6`, so the induced map fixes
the configuration `{1 / 6, -1 / 6}`: the two points of a configuration are not ordered. -/
theorem map_halfTwist_two_swap :
    PairConfig.map (standardPunctures 2) (halfTwist 2 ⟨0, by norm_num⟩)
        (PairConfig.mk _ sixth negSixth sixth_notMem negSixth_notMem sixth_ne_negSixth) =
      PairConfig.mk _ sixth negSixth sixth_notMem negSixth_notMem sixth_ne_negSixth := by
  rw [map_mk]
  apply toSym2_injective
  rw [toSym2_mk, toSym2_mk, halfTwist_two_sixth, halfTwist_two_negSixth]
  exact Sym2.eq_swap

/-- The sum of the two points of the base configuration is `-(8 / 5) i` and their product is
`-1`. -/
theorem sumProd_base :
    sumProd P (PairConfig.base P) = (-(8 / 5 : ℂ) * Complex.I, -1) := by
  show ((baseWest : ℂ) + baseEast, (baseWest : ℂ) * baseEast) = _
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> norm_num [baseWest, baseEast]

/-- The two points of the base configuration are at distance `6 / 5` from each other. -/
theorem dist_base (x y : closedBall (0 : ℂ) 1)
    (h : toSym2 P (PairConfig.base P) = s(x, y)) : dist x y = 6 / 5 := by
  have h' : s((⟨baseWest, by simp [norm_baseWest]⟩ : closedBall (0 : ℂ) 1),
      (⟨baseEast, by simp [norm_baseEast]⟩ : closedBall (0 : ℂ) 1)) = s(x, y) := h
  have hd : ‖baseWest - baseEast‖ = 6 / 5 := by
    have e : baseWest - baseEast = ((-6 / 5 : ℝ) : ℂ) := by
      apply Complex.ext <;> norm_num [baseWest, baseEast]
    rw [e, Complex.norm_real]
    norm_num
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Subtype.dist_eq, dist_eq_norm]
    exact hd
  · rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
    exact hd

/-- A configuration with a point in the interior of the disc is not the base configuration. -/
theorem mk_ne_base (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) (h : ‖(x : ℂ)‖ < 1) :
    PairConfig.mk P x y hx hy hxy ≠ PairConfig.base P := by
  intro e
  have hx' : x ∈ toSym2 P (PairConfig.base P) := by
    rw [← e, toSym2_mk]
    exact Sym2.mem_mk_left x y
  exact h.ne (base_boundary_lower P x hx').1

/-- A homeomorphism of the group carries no other configuration to the base configuration. -/
theorem map_eq_base_iff (h : discHomeoGroup P) (c : PairConfig P) :
    PairConfig.map P h c = PairConfig.base P ↔ c = PairConfig.base P := by
  constructor
  · intro e
    exact (PairConfig.map P h).injective (e.trans (map_base P h).symm)
  · rintro rfl
    exact map_base P h

end PairConfigSanity

end Braid
