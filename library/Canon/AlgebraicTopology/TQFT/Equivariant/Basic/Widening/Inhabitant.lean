import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.Models.PlaneCircles
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Topology PlaneCircles

noncomputable section

namespace CircleDoubleCover

/-- The group `ℤ/2`, written multiplicatively, with the discrete topology. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The point `(3 + x, y)` of the circle `B_1` of radius `1` about `(3, 0)`. -/
def mk (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Circles 1 :=
  ⟨WithLp.toLp 2 ![3 + x, y], mem_circlesSet_iff.2 ⟨1, le_rfl, le_rfl, by simpa using h⟩⟩

/-- The coordinate `x` of a point `(3 + x, y)` of `B_1`. -/
def cX (q : Circles 1) : ℝ := q.1 0 - 3

/-- The coordinate `y` of a point `(3 + x, y)` of `B_1`. -/
def cY (q : Circles 1) : ℝ := q.1 1

/-- A point of `B_1` is at distance `1` from the centre `(3, 0)`. -/
theorem cX_sq_add (q : Circles 1) : cX q ^ 2 + cY q ^ 2 = 1 := by
  obtain ⟨k, h1, h2, h⟩ := mem_circlesSet_iff.1 q.2
  obtain rfl : k = 1 := le_antisymm h2 h1
  simpa [cX, cY] using h

/-- The coordinate `x` of `mk x y h` is `x`. -/
@[simp] theorem cX_mk (x y : ℝ) (h) : cX (mk x y h) = x := by simp [cX, mk]

/-- The coordinate `y` of `mk x y h` is `y`. -/
@[simp] theorem cY_mk (x y : ℝ) (h) : cY (mk x y h) = y := by simp [cY, mk]

/-- Two points of `B_1` with the same coordinates are equal. -/
theorem ext' {p q : Circles 1} (hx : cX p = cX q) (hy : cY p = cY q) : p = q := by
  apply Subtype.ext
  ext i; fin_cases i
  · simp only [cX] at hx; simpa using hx
  · simpa [cY] using hy

/-- The coordinate `x` is continuous. -/
theorem continuous_cX : Continuous cX := by unfold cX; fun_prop

/-- The coordinate `y` is continuous. -/
theorem continuous_cY : Continuous cY := by unfold cY; fun_prop

/-- A map into `B_1` given by continuous coordinates is continuous. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, f x ^ 2 + g x ^ 2 = 1) :
    Continuous fun x => mk (f x) (g x) (h x) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.add hf
  · exact hg

/-- The antipodal map of `B_1` about its centre. -/
def anti (q : Circles 1) : Circles 1 :=
  mk (-cX q) (-cY q) (by simpa using cX_sq_add q)

/-- The squaring map `z ↦ z²` of `B_1` about its centre, the double cover. -/
def sq (q : Circles 1) : Circles 1 :=
  mk (cX q ^ 2 - cY q ^ 2) (2 * cX q * cY q) (by
    have := cX_sq_add q; linear_combination (cX q ^ 2 + cY q ^ 2 + 1) * this)

/-- The antipodal map is an involution. -/
theorem anti_anti (q : Circles 1) : anti (anti q) = q := ext' (by simp [anti]) (by simp [anti])

/-- Squaring does not see the antipodal map. -/
theorem sq_anti (q : Circles 1) : sq (anti q) = sq q := ext' (by simp [sq, anti])
  (by simp [sq, anti])

/-- The antipodal map has no fixed point. -/
theorem anti_ne (q : Circles 1) : anti q ≠ q := by
  intro h
  have hx := congrArg cX h; have hy := congrArg cY h
  simp only [anti, cX_mk, cY_mk] at hx hy
  have := cX_sq_add q
  nlinarith

/-- The antipodal map is continuous. -/
theorem continuous_anti : Continuous anti :=
  continuous_mk continuous_cX.neg continuous_cY.neg _

/-- The squaring map is continuous. -/
theorem continuous_sq : Continuous sq :=
  continuous_mk ((continuous_cX.pow 2).sub (continuous_cY.pow 2))
    ((continuous_const.mul continuous_cX).mul continuous_cY) _

/-- The action of `ℤ/2` on `B_1`: the generator acts by the antipodal map. -/
def act_w (g : Z2) (q : Circles 1) : Circles 1 := if g = 1 then q else anti q

/-- The action of `ℤ/2` on `B_1` respects products. -/
theorem act_mul (g h : Z2) (q : Circles 1) : act_w (g * h) q = act_w g (act_w h q) := by
  have key : ∀ a : Z2, a ≠ 1 → ∀ b : Z2, (a * b = 1 ↔ b ≠ 1) := by decide
  by_cases hg : g = 1
  · subst hg; simp [act_w]
  · by_cases hh : h = 1
    · subst hh; simp [act_w, hg]
    · simp [act_w, hg, hh, (key g hg h).2 hh, anti_anti]

/-- The left action of `ℤ/2` on `B_1`. -/
local instance instMulAction : MulAction Z2 (Circles 1) where
  smul := act_w
  one_smul q := by change act_w 1 q = q; exact if_pos rfl
  mul_smul := act_mul

/-- The right action of `ℤ/2` on `B_1` (the group is commutative). -/
local instance instMulActionOp : MulAction Z2ᵐᵒᵖ (Circles 1) where
  smul g := act_w g.unop
  one_smul q := by change act_w 1 q = q; exact if_pos rfl
  mul_smul g h q := by
    change act_w (h.unop * g.unop) q = _
    rw [mul_comm]; exact act_mul _ _ _

/-- Each element of `ℤ/2` acts continuously. -/
theorem continuous_act (g : Z2) : Continuous (act_w g) := by
  unfold act_w; split_ifs
  · exact continuous_id
  · exact continuous_anti

/-- `ℤ/2` acts continuously. -/
local instance : ContinuousConstSMul Z2 (Circles 1) := ⟨continuous_act⟩

/-- `ℤ/2` acts continuously on the right. -/
local instance : ContinuousSMul Z2ᵐᵒᵖ (Circles 1) :=
  ⟨continuous_prod_of_discrete_left.2 fun g => continuous_act g.unop⟩

/-- Squaring is invariant under the action. -/
theorem sq_act (g : Z2) (q : Circles 1) : sq (act_w g q) = sq q := by
  unfold act_w; split_ifs
  · rfl
  · exact sq_anti q

/-- Two points have the same square iff they are equal or antipodal. -/
theorem sq_eq_iff {p q : Circles 1} : sq p = sq q ↔ p = q ∨ p = anti q := by
  refine ⟨fun h => ?_, ?_⟩
  · have hx := congrArg cX h; have hy := congrArg cY h
    simp only [sq, cX_mk, cY_mk] at hx hy
    have hp := cX_sq_add p; have hq := cX_sq_add q
    have key : ((cX p - cX q) ^ 2 + (cY p - cY q) ^ 2) *
        ((cX p + cX q) ^ 2 + (cY p + cY q) ^ 2) = 0 := by
      have ha : cX p ^ 2 = cX q ^ 2 := by nlinarith
      have hb : cY p ^ 2 = cY q ^ 2 := by nlinarith
      nlinarith
    rcases mul_eq_zero.1 key with h1 | h1
    · left; exact ext' (by nlinarith) (by nlinarith)
    · right; exact ext' (by simp [anti]; nlinarith) (by simp [anti]; nlinarith)
  · rintro (rfl | rfl)
    · rfl
    · exact sq_anti q

/-- The squaring map is onto. -/
theorem sq_surjective : Function.Surjective sq := by
  intro p
  set z : ℂ := ⟨cX p, cY p⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    have := cX_sq_add p
    simp only [z]; nlinarith
  have hz0 : z ≠ 0 := by rintro h; simp [h] at hz
  refine ⟨mk (Real.cos (z.arg / 2)) (Real.sin (z.arg / 2)) (Real.cos_sq_add_sin_sq _),
    ext' ?_ ?_⟩
  · have := Complex.cos_arg hz0
    rw [hz, div_one] at this
    have h2 := Real.cos_two_mul (z.arg / 2)
    have h3 := Real.sin_sq_add_cos_sq (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at h2
    simp only [sq, cX_mk, cY_mk]
    change _ = z.re
    linarith
  · have := Complex.sin_arg z
    rw [hz, div_one] at this
    have h2 := Real.sin_two_mul (z.arg / 2)
    rw [show 2 * (z.arg / 2) = z.arg by ring] at h2
    simp only [sq, cX_mk, cY_mk]
    change _ = z.im
    linarith

/-- The squaring map is a quotient map (a closed continuous surjection from a compact space). -/
theorem isQuotientMap_sq : IsQuotientMap sq :=
  continuous_sq.isClosedMap.isQuotientMap continuous_sq sq_surjective

/-- The fibres of the squaring map are the orbits of `ℤ/2`. -/
theorem sq_eq_iff_orbit {p q : Circles 1} : sq p = sq q ↔ p ∈ MulAction.orbit Z2 q := by
  rw [sq_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨Multiplicative.ofAdd 1, by change act_w _ q = anti q; exact if_neg (by decide)⟩
  · rintro ⟨g, rfl⟩
    change act_w g q = q ∨ act_w g q = anti q
    unfold act_w; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The open half circle of `B_1` centred at `e`. -/
def half (e : Circles 1) : Set (Circles 1) := {q | 0 < cX q * cX e + cY q * cY e}

/-- The generator moves a half circle off itself. -/
theorem half_disjoint (e : Circles 1) (g : Z2) (hg : ((g • ·) '' half e ∩ half e).Nonempty) :
    g = 1 := by
  by_contra hne
  obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := hg
  change 0 < cX (act_w g q) * cX e + cY (act_w g q) * cY e at hq'
  simp only [act_w, if_neg hne, anti, cX_mk, cY_mk] at hq'
  change 0 < cX q * cX e + cY q * cY e at hq
  linarith

/-- The double cover `z ↦ z²` of the circle `B_1` as a principal `ℤ/2`-bundle, the generator
acting by the antipodal map: the bundle `P_{-1}` of holonomy the generator `-1` of `ℤ/2`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.1, unnumbered, p. 45.
Catalogue: qt-def-the-category-s-g-of-d-1-manifolds-with-g-bundle. -/
def doubleCover : PrincipalBundle.{0} Z2 (Circles 1) where
  E := Circles 1
  proj := sq
  proj_smul g p := sq_act g.unop p
  exists_trivialization b := by
    obtain ⟨e, rfl⟩ := sq_surjective b
    let t := isQuotientMap_sq.trivializationOfSMulDisjoint sq_eq_iff_orbit (half e)
      (isOpen_lt continuous_const ((continuous_cX.mul continuous_const).add
        (continuous_cY.mul continuous_const))) (half_disjoint e)
    refine ⟨t, ⟨e, by simp only [half, Set.mem_ofPred_eq]; nlinarith [cX_sq_add e], rfl⟩, ?_⟩
    intro p hp g
    have hsmul : (MulOpposite.op g • p : Circles 1) = act_w g p := rfl
    have hs : MulOpposite.op g • p ∈ t.source := by
      rw [t.source_eq] at hp ⊢
      rw [Set.mem_preimage, hsmul, sq_act]; exact hp
    have h1 : (t (MulOpposite.op g • p)).1 = (t p).1 := by
      rw [t.coe_fst hs, t.coe_fst hp]; exact sq_act g p
    by_cases hg : g = 1
    · subst hg; rw [mul_one, hsmul]; simp [act_w]
    · have hne : t (MulOpposite.op g • p) ≠ t p := fun h => anti_ne p (by
        have := t.injOn hs hp h; rwa [hsmul, act_w, if_neg hg] at this)
      have h2 : (t (MulOpposite.op g • p)).2 ≠ (t p).2 := fun h2 => hne (Prod.ext h1 h2)
      have key : ∀ a b c : Z2, a ≠ b → c ≠ 1 → a = b * c := by decide
      exact key _ _ _ h2 hg

/-- The circle `S¹ = B_1`, oriented counterclockwise, carrying the connected double cover
`z ↦ z²` as its principal `ℤ/2`-bundle: the object `(S¹, P_{-1})` of `S_{ℤ/2}`, the circle with
the bundle of holonomy `-1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.1, unnumbered, p. 45.
Catalogue: qt-def-the-category-s-g-of-d-1-manifolds-with-g-bundle. -/
def circleDoubleCover : ClosedOrientedManifold.WithGBundle.{0} Z2 1 :=
  ⟨sigmaCircles 1, doubleCover⟩

/-- Every point of `B_1` is `(3 + cos t, sin t)` for some angle `t`. -/
theorem angle_surjective :
    Function.Surjective fun t : ℝ => mk (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t) := by
  intro p
  set z : ℂ := ⟨cX p, cY p⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    have := cX_sq_add p
    simp only [z]; nlinarith
  have hz0 : z ≠ 0 := by rintro h; simp [h] at hz
  refine ⟨z.arg, ext' ?_ ?_⟩
  · have := Complex.cos_arg hz0
    rw [hz, div_one] at this
    simpa using this
  · have := Complex.sin_arg z
    rw [hz, div_one] at this
    simpa using this

/-- The circle `B_1` is connected. -/
local instance : ConnectedSpace (Circles 1) :=
  angle_surjective.connectedSpace (continuous_mk Real.continuous_cos Real.continuous_sin _)

/-- The total space of `circleDoubleCover` is not homeomorphic to that of the product bundle
`S¹ × ℤ/2` over the same circle: the first is connected, the second is not. -/
theorem isEmpty_homeomorph_trivial :
    IsEmpty (circleDoubleCover.bundle.E ≃ₜ
      (ClosedOrientedManifold.WithGBundle.trivial Z2 circleDoubleCover.toManifold).bundle.E) := by
  refine ⟨fun φ => ?_⟩
  let f : C(Circles 1, Circles 1 × Z2) := ⟨φ, φ.continuous⟩
  have hf (x : Circles 1 × Z2) : f (φ.symm x) = x := φ.apply_symm_apply x
  let q₀ : Circles 1 := mk 1 0 (by norm_num)
  have hc : (f (φ.symm ((q₀, 1) : Circles 1 × Z2))).2 =
      (f (φ.symm ((q₀, Multiplicative.ofAdd 1) : Circles 1 × Z2))).2 :=
    PreconnectedSpace.constant inferInstance (continuous_snd.comp f.continuous)
  rw [hf, hf] at hc
  exact absurd hc (by decide)

/-- `circleDoubleCover` is not isomorphic to the product bundle `WithGBundle.trivial` on its
circle: no homeomorphism of total spaces covers the identity of the circle and commutes with
the action of `ℤ/2` (indeed no homeomorphism of total spaces exists at all). -/
theorem not_isomorphic_trivial :
    ¬ ∃ φ : circleDoubleCover.bundle.E ≃ₜ
        (ClosedOrientedManifold.WithGBundle.trivial Z2 circleDoubleCover.toManifold).bundle.E,
      (∀ p, (ClosedOrientedManifold.WithGBundle.trivial Z2
          circleDoubleCover.toManifold).bundle.proj (φ p) = circleDoubleCover.bundle.proj p) ∧
        ∀ (g : Z2ᵐᵒᵖ) p, φ (g • p) = g • φ p :=
  fun ⟨φ, _⟩ => isEmpty_homeomorph_trivial.false φ

end CircleDoubleCover
