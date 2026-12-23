/-
A connected infinite cyclic cover with a hyperbolic pair.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover
import Canon.FurtherNotions.IntersectionNumber.Witnesses.EquivariantForm
import Canon.FurtherNotions.IntersectionNumber.Witnesses.LiftedPiece
import Canon.FurtherNotions.IntersectionNumber.Witnesses.SphereProduct

/-!
# A connected infinite cyclic cover with a hyperbolic pair

Off an unknotted sphere the product `S² × S²` has a map to the circle, the angle about the sphere.
It gives an infinite cyclic cover of the complement, to which both factor spheres lift.

## Main results

* `FurtherNotions.Wall.exists_hyperbolicPair`: the lifts of the factor spheres.
* `FurtherNotions.Wall.exists_wallPair`, `FurtherNotions.Wall.exists_equivariantPair`: their intersection
  numbers, and those of the translates.
-/

open AlgebraicTopology CategoryTheory Metric Set TopManifold Topology
open SingularHomology (integralH2 integralH2Map)
open SingularHomology.SphereProduct
open MixedLemmas.HalfSolvable (LineCover)
open TopManifold.SphereProduct (pole)

noncomputable section

namespace FurtherNotions.Wall

/-- A covering space with the integers as its group is connected if the base is connected and a
path joins some point to its first translate. -/
theorem pathConnectedSpace_of_joined {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) [PathConnectedSpace X] {e : E}
    (h : Joined e ((1 : ℤ) +ᵥ e)) : PathConnectedSpace E := by
  have := hp.toContinuousConstVAdd
  have step : ∀ n : ℤ, Joined (n +ᵥ e) ((n + 1) +ᵥ e) := fun n => by
    rw [add_vadd]
    exact ⟨h.somePath.map (continuous_const_vadd n)⟩
  have key : ∀ n : ℤ, Joined e (n +ᵥ e) := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zero_vadd]
    | succ n ih => exact ih.trans (step _)
    | pred n ih => exact ih.trans (by simpa using (step (-n - 1)).symm)
  refine ⟨⟨e⟩, fun a b => ?_⟩
  suffices h : ∀ a, Joined a e from (h a).trans (h b).symm
  intro a
  let γ := PathConnectedSpace.somePath (p a) (p e)
  let Γ := hp.isCoveringMap.liftPath γ a γ.source
  have h0 : Γ 0 = a := hp.isCoveringMap.liftPath_zero _ _ _
  have h1 : p (Γ 1) = p e := (congrFun (hp.isCoveringMap.liftPath_lifts γ a γ.source) 1).trans
    γ.target
  obtain ⟨n, hn⟩ := hp.apply_eq_iff_mem_orbit.1 h1
  exact Joined.trans ⟨⟨Γ, h0, rfl⟩⟩ (show Joined (Γ 1) e from hn ▸ (key n).symm)

namespace CyclicCover

/-- The point of the sphere with the given coordinates. -/
def point (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : Factor :=
  ⟨!₂[a, b, c], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h]⟩

/-- Points with continuous coordinates. -/
theorem continuous_point {T : Type} [TopologicalSpace T] {a b c : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (h : ∀ t, a t ^ 2 + b t ^ 2 + c t ^ 2 = 1) :
    Continuous fun t => point (a t) (b t) (c t) (h t) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> assumption

/-- The sum of the squares of the coordinates of a point. -/
theorem sum_sq (u : Factor) : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 u.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa using h

/-- The function whose zeros form the sphere that is taken out. -/
def turn : C(Factor × Factor, ℂ) :=
  ⟨fun q => ((q.1.1 0 + q.2.1 0 + 1 : ℝ) : ℂ) + (q.1.1 1 : ℝ) * Complex.I, by fun_prop⟩

/-- The real part of the function. -/
theorem turn_re (q : Factor × Factor) : (turn q).re = q.1.1 0 + q.2.1 0 + 1 := by simp [turn]

/-- The imaginary part of the function. -/
theorem turn_im (q : Factor × Factor) : (turn q).im = q.1.1 1 := by simp [turn]

/-- The complement of the sphere. -/
def base : TopologicalSpace.Opens (Factor × Factor) :=
  ⟨{q | turn q ≠ 0}, isOpen_compl_singleton.preimage turn.continuous⟩

/-- The angle about the sphere. -/
def angle : C(base, Circle) :=
  ⟨fun q => ⟨turn q.1 / ‖turn q.1‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 q.2)])⟩,
    Continuous.subtype_mk ((by fun_prop : Continuous fun q : base => turn q.1).div
      (by fun_prop) fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)) _⟩

/-- The angle in polar coordinates. -/
theorem angle_eq {q : base} {r s : ℝ} (hr : 0 < r)
    (h : turn q.1 = r * Complex.exp (s * Complex.I)) : angle q = Circle.exp s := by
  refine Circle.ext ?_
  show turn q.1 / ‖turn q.1‖ = _
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),
    Circle.coe_exp]

/-- The real part is positive if one of the points is the pole. -/
theorem re_pole_pos (u : Factor) : 0 < (turn (u, pole)).re ∧ 0 < (turn (pole, u)).re := by
  have h : pole.1 0 = 1 := by simp [pole]
  rw [turn_re, turn_re, h]
  constructor <;> nlinarith [sum_sq u, sq_nonneg (u.1 1), sq_nonneg (u.1 2)]

/-- The complement of the sphere is connected. -/
theorem pathConnectedSpace_base : PathConnectedSpace base := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have hre : ∀ u, (u, pole) ∈ base := fun u h => (re_pole_pos u).1.ne' (by rw [h, Complex.zero_re])
  have him : ∀ {q : Factor × Factor}, q.1.1 1 ≠ 0 → q ∈ base := fun {q} hq h =>
    hq (by rw [← turn_im, h, Complex.zero_im])
  have key : ∀ u v, u.1 1 ≠ 0 → JoinedIn base (u, v) (pole, pole) := fun u v hu =>
    .trans ⟨(Path.refl u).prod (PathConnectedSpace.somePath v _), fun t => him hu⟩
      ⟨(PathConnectedSpace.somePath u _).prod (Path.refl _), fun t => hre _⟩
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨(pole, pole), hre _, fun q hq => .symm ?_⟩
  by_cases h : q.1.1 1 = 0
  · have h1 : ∀ t : unitInterval, (Real.cos t * q.1.1 0) ^ 2 + Real.sin t ^ 2 +
        (Real.cos t * q.1.1 2) ^ 2 = 1 := fun t => by
      have := sum_sq q.1
      rw [h] at this
      linear_combination Real.cos t ^ 2 * this + Real.sin_sq_add_cos_sq (t : ℝ)
    have h2 : point _ _ _ (h1 0) = q.1 := Subtype.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [point, h])
    refine JoinedIn.trans ⟨⟨⟨fun t : unitInterval => (point _ _ _ (h1 t), q.2),
      (continuous_point (by fun_prop) (by fun_prop) (by fun_prop) h1).prodMk continuous_const⟩,
        Prod.ext h2 rfl, rfl⟩, fun t => ?_⟩ (key _ _ ?_)
    · rcases eq_or_ne t 0 with rfl | h0
      · show (point _ _ _ (h1 0), q.2) ∈ base
        rw [h2]
        exact hq
      · exact him (Real.sin_pos_of_pos_of_lt_pi (unitInterval.pos_iff_ne_zero.2 h0)
          (t.2.2.trans_lt (by linarith [Real.pi_gt_three]))).ne'
    · exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
  · exact key q.1 q.2 h

attribute [local instance] LineCover.addAction

/-- **The cover is connected**: a circle about the sphere lifts to a path from one sheet to the next
one. -/
theorem pathConnectedSpace_cover : PathConnectedSpace (LineCover angle) := by
  have := pathConnectedSpace_base
  have h1 : ∀ s : ℝ, ((Real.cos s - 1) / 2) ^ 2 + (Real.sin s / 2) ^ 2 +
      √((1 + Real.cos s) / 2) ^ 2 = 1 := fun s => by
    rw [Real.sq_sqrt (by linarith [Real.neg_one_le_cos s])]
    linear_combination Real.sin_sq_add_cos_sq s / 4
  let w : ℝ → Factor × Factor := fun s =>
    (point _ _ _ (h1 s), point (-(1 / 2)) (√3 / 2) 0 (by norm_num [div_pow]))
  have hw : ∀ s, turn (w s) = (1 / 2 : ℝ) * Complex.exp (s * Complex.I) := fun s => by
    refine Complex.ext ?_ ?_
    · rw [turn_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      simp [w, point]
      ring
    · rw [turn_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp [w, point]
      ring
  let c : ℝ → LineCover angle := fun s => ⟨(⟨w s, fun h => by
    rw [hw, mul_eq_zero] at h
    norm_num [Complex.exp_ne_zero] at h⟩, s), angle_eq (by norm_num) (hw s)⟩
  have hc : Continuous c := by
    have := continuous_point (by fun_prop) (by fun_prop) (by fun_prop) h1
    fun_prop
  refine pathConnectedSpace_of_joined (LineCover.isAddQuotientCoveringMap angle) (e := c 0) ?_
  rw [show (1 : ℤ) +ᵥ c 0 = c (2 * Real.pi) from ?_]
  · exact ⟨(PathConnectedSpace.somePath (0 : ℝ) (2 * Real.pi)).map hc⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · show w 0 = w (2 * Real.pi)
      simp [w]
    · show (0 : ℝ) + (1 : ℤ) * (2 * Real.pi) = 2 * Real.pi
      simp

/-- The part of the product where the real part is positive.  It contains both factor spheres
through the pole, and it lifts to the cover. -/
abbrev Piece : Type := {q : Factor × Factor // 0 < (turn q).re}

/-- The lift of the piece. -/
def lift : C(Piece, LineCover angle) :=
  ⟨fun q => ⟨(⟨q.1, fun h => q.2.ne' (by rw [h, Complex.zero_re])⟩, (turn q.1).arg),
    angle_eq (norm_pos_iff.2 fun h => q.2.ne' (by rw [h, Complex.zero_re]))
      (Complex.norm_mul_exp_arg_mul_I _).symm⟩, by
    have : Continuous fun q : Piece => (turn q.1).arg := continuous_iff_continuousAt.2 fun q =>
      (Complex.continuousAt_arg (.inl q.2)).comp (f := fun q : Piece => turn q.1) (by fun_prop)
    fun_prop⟩

/-- The covering map. -/
def proj : C(LineCover angle, base) := ⟨fun z => z.1.1, by fun_prop⟩

/-- The piece is open. -/
theorem isOpenEmbedding_piece : IsOpenEmbedding (Subtype.val : Piece → Factor × Factor) :=
  (isOpen_lt continuous_const
    (Complex.continuous_re.comp turn.continuous)).isOpenEmbedding_subtypeVal

/-- The piece is open in the base of the cover. -/
theorem isOpenEmbedding_proj_lift : IsOpenEmbedding (proj ∘ lift) :=
  .of_comp _ base.isOpen.isOpenEmbedding_subtypeVal isOpenEmbedding_piece

/-- The lift of the piece is open. -/
theorem isOpenEmbedding_lift : IsOpenEmbedding lift :=
  (IsLocalHomeomorph.of_comp (f := lift) (g := proj) isOpenEmbedding_proj_lift.isLocalHomeomorph
    (LineCover.isAddQuotientCoveringMap angle).isCoveringMap.isLocalHomeomorph
      lift.continuous).isOpenEmbedding_of_injective
        fun _ _ h => isOpenEmbedding_proj_lift.injective (congrArg proj h)

/-- The covering, with the first deck transformation, is an infinite cyclic one. -/
theorem isInfiniteCyclicCovering [ContinuousConstVAdd ℤ (LineCover angle)] :
    IsInfiniteCyclicCovering proj (Homeomorph.vadd (1 : ℤ)) := by
  have hp : IsAddQuotientCoveringMap proj ℤ := LineCover.isAddQuotientCoveringMap angle
  refine ⟨hp.isCoveringMap, hp.surjective, pathConnectedSpace_cover, hp.apply_eq_iff_exists_zpow,
    fun n e h => ?_⟩
  have := hp.isCancelVAdd
  rw [Homeomorph.zpow_vadd_one_apply] at h
  exact IsCancelVAdd.right_cancel n 0 e (by rw [h, zero_vadd])

/-- **The lift of the piece**, with the classes of the factor spheres. -/
theorem exists_lift : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E U : Type)
    (_ : TopologicalSpace E) (_ : TopologicalSpace U) (p : C(E, W)) (t : E ≃ₜ E) (s : C(U, E))
    (oW : Orientation (2 + 2) W) (o : Orientation (2 + 2) E) (oU : Orientation (2 + 2) U)
    (x y : integralH2 U), IsTopologicalManifold (2 + 2) E ∧ IsTopologicalManifold (2 + 2) U ∧
      IsInfiniteCyclicCovering p t ∧ IsOpenEmbedding s ∧ Function.Injective (p ∘ s) ∧
      (∀ e, ∃ V ∈ 𝓝 e, o.PreservesOn oW p V) ∧ oU.PreservesOn o s univ ∧
      MixedLemmas.IsIntersectionNumber oU x x 0 ∧ MixedLemmas.IsIntersectionNumber oU y y 0 ∧
      MixedLemmas.IsIntersectionNumber oU x y 1 := by
  have hl := (LineCover.isAddQuotientCoveringMap angle).isCoveringMap.isLocalHomeomorph
  have := (LineCover.isAddQuotientCoveringMap angle).toContinuousConstVAdd
  have hN : IsTopologicalManifold (2 + 2) (Factor × Factor) :=
    TopManifold.SphereProduct.isTopologicalManifold
  have hB : IsTopologicalManifold (2 + 2) base :=
    hN.of_isOpenEmbedding base.isOpen.isOpenEmbedding_subtypeVal
  have hU : IsTopologicalManifold (2 + 2) Piece := hN.of_isOpenEmbedding isOpenEmbedding_piece
  have hE : IsTopologicalManifold (2 + 2) (LineCover angle) :=
    isTopologicalManifold_of_isLocalHomeomorph hB hl
  obtain ⟨o, σ, -, h1⟩ := SphereProduct.exists_isIntersectionNumber_factors pole
  obtain ⟨Q, -, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber hN two_pos o
  obtain ⟨oW, hoW⟩ := exists_orientation_preservesOn base.isOpen.isOpenEmbedding_subtypeVal o
  obtain ⟨oU, hoU⟩ := exists_orientation_preservesOn isOpenEmbedding_proj_lift oW
  obtain ⟨oE, hoE⟩ := exists_orientation_cover hE hB hl oW
  let i : C(Piece, Factor × Factor) := ⟨Subtype.val, continuous_subtype_val⟩
  let a : C(Factor, Piece) := ⟨fun u => ⟨(u, pole), (re_pole_pos u).1⟩, by fun_prop⟩
  let b : C(Factor, Piece) := ⟨fun u => ⟨(pole, u), (re_pole_pos u).2⟩, by fun_prop⟩
  have key : ∀ (f g : C(Factor, Piece)) (m : ℤ), MixedLemmas.IsIntersectionNumber o
      (integralH2Map (i.comp f) σ) (integralH2Map (i.comp g) σ) m →
      MixedLemmas.IsIntersectionNumber oU (integralH2Map f σ) (integralH2Map g σ) m :=
    fun f g m h => by
      obtain ⟨m', h'⟩ := MixedLemmas.exists_isIntersectionNumber hU two_pos oU (integralH2Map f σ)
        (integralH2Map g σ)
      have hoi : oU.PreservesOn o (Subtype.val ∘ proj ∘ lift) univ :=
        PreservesOn.comp hoU hoW isOpen_univ (mapsTo_univ _ _)
      have h2 := h'.map_isOpenEmbedding (f := i) isOpenEmbedding_piece hoi
      rw [map_comp_apply, map_comp_apply] at h
      exact h2.eq hN two_pos h ▸ h'
  exact ⟨base, LineCover angle, Piece, _, _, proj, Homeomorph.vadd (1 : ℤ), lift, oW, oE, oU,
    integralH2Map a σ, integralH2Map b σ, hE, hU, isInfiniteCyclicCovering, isOpenEmbedding_lift,
    isOpenEmbedding_proj_lift.injective, hoE, preservesOn_of_comp hE hB hl hoE isOpenEmbedding_lift
      fun _ => ⟨univ, Filter.univ_mem, hoU⟩,
    key a a 0 ((hQ _ _ _).2 (SphereProduct.form_factor hQ pole σ σ).1.symm),
    key b b 0 ((hQ _ _ _).2 (SphereProduct.form_factor hQ pole σ σ).2.symm), key a b 1 h1⟩

end CyclicCover

open CyclicCover in
/-- **A connected infinite cyclic cover with a hyperbolic pair**, the lifts of the factor
spheres. -/
theorem exists_hyperbolicPair : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E : Type)
    (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E) (o : Orientation (2 + 2) E)
    (x y : integralH2 E), IsTopologicalManifold (2 + 2) E ∧ IsInfiniteCyclicCovering p t ∧
      ∀ (e₀ : E) (N : Subgroup (FundamentalGroup.Concat W (p e₀))) [N.Normal],
        (FundamentalGroup.Concat.map p rfl).range = N →
          IsIntersectionNumber o p N x x 0 ∧ IsIntersectionNumber o p N y y 0 ∧
          IsIntersectionNumber o p N x y 1 := by
  obtain ⟨W, E, U, _, _, p, t, s, oW, o, oU, x, y, hE, hU, hp, hs, hps, ho, hoU, hxx, hyy, hxy⟩ :=
    exists_lift
  refine ⟨W, E, _, p, t, o, push s x, push s y, hE, hp, fun e₀ N _ hN => ?_⟩
  have := hE.t2Space
  have := hp.2.2.1
  have key : ∀ {x y : integralH2 U} {m}, MixedLemmas.IsIntersectionNumber oU x y m →
      IsIntersectionNumber o p N (push s x) (push s y) (.single 1 m) := fun h =>
    isIntersectionNumber_piece (isNormalCovering hp) hp.2.1 ⟨oW, ho⟩ hN hU two_pos hs hps hoU h
  have h0 : (.single 1 0 : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)) = 0 := by simp
  exact ⟨h0 ▸ key hxx, h0 ▸ key hyy, key hxy⟩

/-- The powers of the generator of an infinite cyclic group. -/
theorem map_zpow_ofAdd_one {G : Type*} [Group G] (φ : Multiplicative ℤ ≃* G) (n : ℤ) :
    φ (.ofAdd 1) ^ n = φ (.ofAdd n) := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The generator of an infinite cyclic group has infinite order. -/
theorem eq_zero_of_zpow_eq_one {G : Type*} [Group G] (φ : Multiplicative ℤ ≃* G) {n : ℤ}
    (h : φ (.ofAdd 1) ^ n = 1) : n = 0 := by
  rwa [map_zpow_ofAdd_one, map_eq_one_iff φ φ.injective, ofAdd_eq_one] at h

/-- **A hyperbolic pair and its translates.**  The covering transformation `τ` of the cover is an
element `σ` of infinite order in the group `π₁(W)/N`. -/
theorem exists_wallPair : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E : Type)
    (_ : TopologicalSpace E) (p : C(E, W)) (o : Orientation (2 + 2) E) (x y : integralH2 E) (e₀ : E)
    (N : Subgroup (FundamentalGroup.Concat W (p e₀))) (_ : N.Normal) (τ : deckTransformations p)
    (σ : FundamentalGroup.Concat W (p e₀) ⧸ N), IsTopologicalManifold (2 + 2) E ∧
      (∀ (n : ℤ) (γ : Path e₀ ((τ ^ n).1 e₀)), σ ^ n = loop (congrFun (τ ^ n).2 e₀) γ) ∧
      (∀ n : ℤ, σ ^ n = 1 → n = 0) ∧
      IsIntersectionNumber o p N x x 0 ∧ IsIntersectionNumber o p N y y 0 ∧
      IsIntersectionNumber o p N x y 1 ∧
      IsIntersectionNumber o p N (push (τ.1 : C(E, E)) x) y (.single σ 1) ∧
      IsIntersectionNumber o p N x (push (τ.1 : C(E, E)) y) (.single σ⁻¹ 1) := by
  obtain ⟨W, E, _, p, t, o, x, y, hE, hp, h⟩ := exists_hyperbolicPair
  have hX := TopManifold.SphereProduct.isTopologicalManifold.of_isOpen W.isOpen
  have := hp.2.2.1
  have e₀ : E := Classical.arbitrary E
  have := normal_range (isNormalCovering hp) (e₀ := e₀)
  have hφ := exists_intMulEquiv (k := 2) hp (e₀ := e₀) rfl
  obtain ⟨φ, hφ, -⟩ := hφ
  have hσ := hφ 1 ⟨t, hp.comp_eq⟩ (zpow_one t).symm
  have h1 := h e₀ _ rfl
  have h2 := h1.2.2.translate hE hX two_pos ⟨t, hp.comp_eq⟩ (PathConnectedSpace.somePath e₀ (t e₀))
  rw [← hσ, one_mul, mul_one] at h2
  exact ⟨W, E, _, p, o, x, y, e₀, _, this, ⟨t, hp.comp_eq⟩, φ (.ofAdd 1), hE,
    fun n γ => (map_zpow_ofAdd_one φ n).trans (hφ n _ (Subgroup.coe_zpow _ _ _) γ),
    fun n => eq_zero_of_zpow_eq_one φ, h1.1, h1.2.1, h1.2.2, h2⟩

/-- **The equivariant intersection numbers** of the hyperbolic pair and its translates. -/
theorem exists_equivariantPair : ∃ (W : TopologicalSpace.Opens (Factor × Factor)) (E : Type)
    (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E) (o : Orientation (2 + 2) E)
    (x y : integralH2 E), IsTopologicalManifold (2 + 2) E ∧
      MixedLemmas.IsEquivariantIntersectionNumber o p t x x 0 ∧
      MixedLemmas.IsEquivariantIntersectionNumber o p t y y 0 ∧
      MixedLemmas.IsEquivariantIntersectionNumber o p t x y 1 ∧
      MixedLemmas.IsEquivariantIntersectionNumber o p t (push (t : C(E, E)) x) y (.T 1) ∧
      MixedLemmas.IsEquivariantIntersectionNumber o p t x (push (t : C(E, E)) y) (.T (-1)) := by
  obtain ⟨W, E, _, p, t, o, x, y, hE, hp, h⟩ := exists_hyperbolicPair
  have hX := TopManifold.SphereProduct.isTopologicalManifold.of_isOpen W.isOpen
  have := hp.2.2.1
  have e₀ : E := Classical.arbitrary E
  have := normal_range (isNormalCovering hp) (e₀ := e₀)
  have hφ := exists_intMulEquiv (k := 2) hp (e₀ := e₀) rfl
  obtain ⟨φ, -, hφ⟩ := hφ
  have h1 := h e₀ _ rfl
  have hxy := (hφ (coeff_one φ)).2 h1.2.2
  have hl := hxy.translate_left hE hX two_pos 1
  have hr := hxy.translate_right 1
  rw [zpow_one, mul_one] at hl hr
  exact ⟨W, E, _, p, t, o, x, y, hE, (hφ fun n => rfl).2 h1.1, (hφ fun n => rfl).2 h1.2.1, hxy,
    hl, hr⟩

end FurtherNotions.Wall
