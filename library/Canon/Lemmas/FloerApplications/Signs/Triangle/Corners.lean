/-
When the third corner of a triangle determines the other two up to joining.
-/
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# The corners of triangles

Let every curve of the third family of a triple be, for all maps to the circle, a combination of
the curves of the second, as for a translate or a slide, and let the generators of the last two
families be joined.  Two triangles with joined third corners then have joined first corners: the
turns along their edges in the third torus are those along some in the second.

## Main results

* `FarFloer.Signs.exists_turns_of_loop`: the turns along a loop of a torus.
* `FarFloer.Signs.nonempty_whitneyClass_of_turns`: a disc from turns.
* `FarFloer.Signs.joined_corners`: joined third corners give joined first and middle ones.
* `FarFloer.Signs.joined_corners_converse`: joined first corners give joined last and middle ones.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation Manifold3
open scoped Real unitInterval

noncomputable section

namespace FarFloer.Signs

section Disc

/-- The images of two paths of the closed disc with the same ends are homotopic. -/
theorem homotopic_map {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    {z z' : closedBall (0 : ℂ) 1} (p q : Path z z') :
    (p.map u.continuous).Homotopic (q.map u.continuous) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic p q).map u

/-- The point of the unit circle at the angle `t`, in the disc. -/
def arcPoint (t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (t * Complex.I), mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le⟩

/-- The arc of the circle between two angles. -/
def discArc (t t' : ℝ) : Path (arcPoint t) (arcPoint t') where
  toFun r := arcPoint ((1 - (r : ℝ)) * t + r * t')
  continuous_toFun := by
    unfold arcPoint
    fun_prop
  source' := by simp
  target' := by simp

/-- The coordinates of a point of an arc. -/
theorem coe_discArc (t t' : ℝ) (r : I) :
    ((discArc t t' r : closedBall (0 : ℂ) 1) : ℂ).re = Real.cos ((1 - (r : ℝ)) * t + r * t') ∧
      ((discArc t t' r : closedBall (0 : ℂ) 1) : ℂ).im = Real.sin ((1 - (r : ℝ)) * t + r * t') ∧
      ‖((discArc t t' r : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
  ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _, Complex.norm_exp_ofReal_mul_I _⟩

/-- An angle on an arc lies between the two ends. -/
theorem between {t t' : ℝ} (r : I) :
    (1 - (r : ℝ)) * t + r * t' ∈ Icc (min t t') (max t t') := by
  obtain ⟨h0, h1⟩ := r.2
  constructor
  · nlinarith [min_le_left t t', min_le_right t t']
  · nlinarith [le_max_left t t', le_max_right t t']

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v : X}

/-- The boundary arcs of a Whitney disc. -/
theorem exists_paths_of_disc {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Ta Tb x y u) :
    ∃ (p q : Path x y), (∀ r, p r ∈ Ta) ∧ (∀ r, q r ∈ Tb) ∧ p.Homotopic q := by
  have hI : (arcPoint (π / 2) : ℂ) = Complex.I := by simp [arcPoint]
  have hJ : (arcPoint (-(π / 2)) : ℂ) = -Complex.I := by simp [arcPoint, Complex.exp_neg]
  have hK : arcPoint (-(3 * π / 2)) = arcPoint (π / 2) := Subtype.ext (by
    show Complex.exp _ = Complex.exp _
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩)
  refine ⟨((discArc (-(π / 2)) (π / 2)).map u.continuous).cast (hu.1 _ hJ).symm (hu.2.1 _ hI).symm,
    (((discArc (-(π / 2)) (-(3 * π / 2))).cast rfl hK.symm).map u.continuous).cast (hu.1 _ hJ).symm
      (hu.2.1 _ hI).symm, fun r => ?_, fun r => ?_, ?_⟩
  · obtain ⟨hre, -, hn⟩ := coe_discArc (-(π / 2)) (π / 2) r
    refine hu.2.2.1 _ hn (hre.symm ▸ Real.cos_nonneg_of_mem_Icc ?_)
    have := between (t := -(π / 2)) (t' := π / 2) r
    rwa [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at this
  · obtain ⟨hre, -, hn⟩ := coe_discArc (-(π / 2)) (-(3 * π / 2)) r
    refine hu.2.2.2 _ hn (hre.symm ▸ ?_)
    have := between (t := -(π / 2)) (t' := -(3 * π / 2)) r
    rw [min_eq_right (by linarith [Real.pi_pos]), max_eq_left (by linarith [Real.pi_pos])] at this
    rw [← Real.cos_add_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [this.1]) (by linarith [this.2])
  · exact (homotopic_map u _ _).pathCast _ _

/-- The boundary arcs of a Whitney triangle. -/
theorem exists_paths_of_triangle {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) :
    ∃ (p : Path x v) (q : Path x y) (q' : Path y v),
      (∀ r, p r ∈ Ta) ∧ (∀ r, q r ∈ Tb) ∧ (∀ r, q' r ∈ Tc) ∧
      p.Homotopic (q.trans q') := by
  have hI : (arcPoint (π / 2) : ℂ) = Complex.I := by simp [arcPoint]
  have hJ : (arcPoint (-(π / 2)) : ℂ) = -Complex.I := by simp [arcPoint, Complex.exp_neg]
  have hN : (arcPoint (-π) : ℂ) = -1 := by simp [arcPoint, Complex.exp_neg]
  have hK : arcPoint (-(3 * π / 2)) = arcPoint (π / 2) := Subtype.ext (by
    show Complex.exp _ = Complex.exp _
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩)
  refine ⟨((discArc (-(π / 2)) (π / 2)).map u.continuous).cast (hu.1 _ hJ).symm
      (hu.2.2.1 _ hI).symm,
    ((discArc (-(π / 2)) (-π)).map u.continuous).cast (hu.1 _ hJ).symm (hu.2.1 _ hN).symm,
    (((discArc (-π) (-(3 * π / 2))).cast rfl hK.symm).map u.continuous).cast (hu.2.1 _ hN).symm
      (hu.2.2.1 _ hI).symm, fun r => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · obtain ⟨hre, -, hn⟩ := coe_discArc (-(π / 2)) (π / 2) r
    refine hu.2.2.2.1 _ hn (hre.symm ▸ Real.cos_nonneg_of_mem_Icc ?_)
    have := between (t := -(π / 2)) (t' := π / 2) r
    rwa [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at this
  · obtain ⟨hre, him, hn⟩ := coe_discArc (-(π / 2)) (-π) r
    have := between (t := -(π / 2)) (t' := -π) r
    rw [min_eq_right (by linarith [Real.pi_pos]), max_eq_left (by linarith [Real.pi_pos])] at this
    refine hu.2.2.2.2.1 _ hn (hre.symm ▸ ?_) (him.symm ▸ ?_)
    · rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [this.2])
        (by linarith [this.1, Real.pi_pos])
    · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [this.2, Real.pi_pos]) this.1
  · obtain ⟨hre, him, hn⟩ := coe_discArc (-π) (-(3 * π / 2)) r
    have := between (t := -π) (t' := -(3 * π / 2)) r
    rw [min_eq_right (by linarith [Real.pi_pos]), max_eq_left (by linarith [Real.pi_pos])] at this
    refine hu.2.2.2.2.2 _ hn (hre.symm ▸ ?_) (him.symm ▸ ?_)
    · rw [← Real.cos_add_two_pi]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [this.1])
        (by linarith [this.2, Real.pi_pos])
    · rw [← Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [this.1, Real.pi_pos])
        (by linarith [this.2])
  · rw [← Path.cast_trans, ← Path.map_trans]
    exact (homotopic_map u _ _).pathCast _ _

end Disc

/-- Paths in one set compose in it. -/
theorem mem_trans {X : Type*} [TopologicalSpace X] {T : Set X} {p q r : X} {P : Path p q}
    {Q : Path q r} (hP : ∀ i, P i ∈ T) (hQ : ∀ i, Q i ∈ T) (i : I) : P.trans Q i ∈ T := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

/-- A path in a set is one backwards. -/
theorem mem_symm {X : Type*} [TopologicalSpace X] {T : Set X} {p q : X} {P : Path p q}
    (hP : ∀ i, P i ∈ T) (i : I) : P.symm i ∈ T :=
  hP _

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] in
/-- The turns along the path that moves each angle on the curves of a family. -/
theorem displacement_torus {x y : SymmetricProductSpace S d} (hc : IsCurveFamily c)
    (u : C(S, Circle)) (p : Path x y) (L : Fin d → C(I, ℝ))
    (hp : ∀ r, p r = SymmetricProductSpace.mk fun k => c k (Circle.exp (L k r))) {n : Fin d → ℤ}
    (hn : ∀ k, L k 1 = L k 0 + n k * (2 * π)) :
    Circle.displacement (ClassExistence.productMap u) p =
      ∑ k, n k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) := by
  choose H hH using fun k => Circle.exists_lift (u.comp ⟨c k, hc.continuous k⟩)
  rw [Circle.displacement_eq _ p ⟨fun r => ∑ k, H k (L k r), by fun_prop⟩ fun r => by
    rw [hp r, ClassExistence.productMap_mk]
    change Circle.exp (∑ k, H k (L k r)) = _
    exact (map_sum Circle.expHom (fun k => H k (L k r)) Finset.univ).trans
      (congrArg _ (funext fun k => hH k _))]
  push_cast
  simp only [ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hn k, Circle.lift_add_int_mul (H k).continuous (hH k)]
  field_simp
  ring

/-- **The turns along a loop of a torus** are a combination of the degrees on the curves. -/
theorem exists_turns_of_loop (hc : IsCurveFamily c) {y : SymmetricProductSpace S d}
    (p : Path y y) (hp : ∀ r, p r ∈ torus (range ∘ c)) :
    ∃ n : Fin d → ℤ, ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) p =
      ∑ k, n k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) := by
  choose τ hτ using fun r => exists_param_of_mem_torus (hp r)
  have hemb := isClosedEmbedding_torusParam hc
  have hτc : Continuous τ := by
    rw [hemb.isEmbedding.continuous_iff]
    exact p.continuous.congr fun r => (hτ r).symm
  have h01 : τ 0 = τ 1 := hemb.injective ((hτ 0).trans (by rw [p.source, ← p.target, ← hτ 1]))
  let P : ∀ k, Path (τ 0 k) (τ 0 k) := fun k =>
    ⟨⟨fun r => τ r k, (continuous_apply k).comp hτc⟩, rfl, congrFun h01.symm k⟩
  choose L hL using fun k => Circle.exists_angle (ContinuousMap.id Circle) (P k)
  have hwhole : ∀ k, ∃ n : ℤ, L k 1 = L k 0 + n * (2 * π) := fun k =>
    Circle.exp_eq_exp.1 ((hL k 1).trans ((P k).target.trans ((hL k 0).trans (P k).source).symm))
  choose n hn using hwhole
  refine ⟨n, fun u => displacement_torus hc u p L (fun r => (hτ r).symm.trans ?_) hn⟩
  exact congrArg _ (funext fun k => congrArg (c k) (hL k r).symm)

/-- **A disc from turns.**  Let each curve of `c` be a combination of the curves of `b` for all
maps to the circle.  A path in the first torus with the turns of a path in the torus of `b` through
a point and of a loop in the torus of `c` gives a disc between its ends. -/
theorem nonempty_whitneyClass_of_turns {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hspan : ∀ i, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨c i, hc.continuous i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    {x x' y z : SymmetricProductSpace S d} (hy : y ∈ torus (range ∘ b))
    (p : Path x x') (hp : ∀ r, p r ∈ torus (range ∘ a))
    (q₁ : Path x y) (hq₁ : ∀ r, q₁ r ∈ torus (range ∘ b))
    (q₂ : Path y x') (hq₂ : ∀ r, q₂ r ∈ torus (range ∘ b))
    (L : Path z z) (hL : ∀ r, L r ∈ torus (range ∘ c))
    (h : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) p =
      Circle.displacement (ClassExistence.productMap u) q₁ +
        Circle.displacement (ClassExistence.productMap u) q₂ +
          Circle.displacement (ClassExistence.productMap u) L) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') := by
  obtain ⟨n, hn⟩ := exists_turns_of_loop hc L hL
  choose m hm using hspan
  obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus hy
  choose θ hθ using fun k => Circle.exp_surjective (τ k)
  set N : Fin d → ℤ := fun k => ∑ i, n i * m i k
  set M : Fin d → C(I, ℝ) := fun k => ⟨fun r => θ k + (r : ℝ) * (N k * (2 * π)), by fun_prop⟩
  have hM : ∀ r : I, r = 0 ∨ r = 1 →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (M k r))) = y := fun r hr => by
    rw [← hτ]
    refine congrArg _ (funext fun k => congrArg (b k) ?_)
    rw [← hθ k]
    rcases hr with rfl | rfl
    · simp [M]
    · exact Circle.exp_eq_exp.2 ⟨N k, by simp [M]⟩
  let ℓ : Path y y :=
    ⟨⟨fun r => SymmetricProductSpace.mk fun k => b k (Circle.exp (M k r)),
      SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
        (hb.continuous k).comp (Circle.exp.continuous.comp (M k).continuous))⟩,
      hM 0 (Or.inl rfl), hM 1 (Or.inr rfl)⟩
  have hℓ : ∀ r, ℓ r ∈ torus (range ∘ b) := fun r => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩
  obtain ⟨w, hw, -⟩ := Surgery.exists_isWhitneyDisk_of_turns hS hd p ((q₁.trans ℓ).trans q₂)
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b)) hp
    (mem_trans (mem_trans hq₁ hℓ) hq₂) fun u => by
    have hℓu := displacement_torus hb u ℓ M (fun r => rfl) (n := N) fun k => by simp [M]
    have hswap : (∑ k, (N k : ℝ) * Circle.degree (u.comp ⟨b k, hb.continuous k⟩)) =
        ∑ i, (n i : ℝ) * Circle.degree (u.comp ⟨c i, hc.continuous i⟩) := by
      simp only [hm _ u, N, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    simp only [Circle.displacement_trans]
    rw [h u, hℓu, hn u]
    push_cast
    rw [hswap]
    ring
  exact ⟨Quot.mk _ ⟨w, hw⟩⟩

/-- **Joined corners.**  If the curves of the third family are combinations of those of the second
for all maps to the circle and the generators of these two families are joined, triangles whose
third corners are joined have joined first and middle corners. -/
theorem joined_corners {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
    (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hspan : ∀ i, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨c i, hc.continuous i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
    ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
    ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x' : SymmetricProductSpace S d) y' v')
    (hv : Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (v : SymmetricProductSpace S d) v')) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x') ∧
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace S d) y') := by
  refine ⟨?_, hjoined y y'⟩
  obtain ⟨φ⟩ := hv
  obtain ⟨φ'⟩ := hjoined y y'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep φ'
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, C, hA, hC, hAC⟩ := exists_paths_of_disc hu
  obtain ⟨B, E, hB, hE, hBE⟩ := exists_paths_of_disc hu'
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h₁⟩ := exists_paths_of_triangle ht
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h₂⟩ := exists_paths_of_triangle ht'
  refine nonempty_whitneyClass_of_turns hS hd hb hc hspan y.2.1 ((A₁.trans A).trans A₂.symm)
    (mem_trans (mem_trans hA₁ hA) (mem_symm hA₂)) B₁ hB₁ (B.trans B₂.symm)
    (mem_trans hB (mem_symm hB₂)) (((C₁.trans C).trans C₂.symm).trans E.symm)
    (mem_trans (mem_trans (mem_trans hC₁ hC) (mem_symm hC₂)) (mem_symm hE)) fun w => ?_
  simp only [Circle.displacement_trans, Circle.displacement_symm,
    Circle.displacement_homotopic _ h₁, Circle.displacement_homotopic _ h₂,
    Circle.displacement_homotopic _ hAC, Circle.displacement_homotopic _ hBE]
  ring

/-- **Joined corners, read backwards.**  If the curves of the middle family are combinations of
those of the third and the generators of these two families are joined, triangles whose first
corners are joined have joined last and middle corners. -/
theorem joined_corners_converse {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hspan : ∀ k, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
        ∑ i, m i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
    ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
    ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x' : SymmetricProductSpace S d) y' v')
    (hx : Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x')) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (v : SymmetricProductSpace S d) v') ∧
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace S d) y') := by
  refine ⟨?_, hjoined y y'⟩
  obtain ⟨φ⟩ := hx
  obtain ⟨φ'⟩ := hjoined y y'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep φ'
  obtain ⟨⟨t, ht⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨t', ht'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_paths_of_disc hu
  obtain ⟨F, E, hF, hE, hFE⟩ := exists_paths_of_disc hu'
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h₁⟩ := exists_paths_of_triangle ht
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h₂⟩ := exists_paths_of_triangle ht'
  refine nonempty_whitneyClass_of_turns hS hd hc hb hspan y.2.2 ((A₁.symm.trans A).trans A₂)
    (mem_trans (mem_trans (mem_symm hA₁) hA) hA₂) C₁.symm (mem_symm hC₁) (E.trans C₂)
    (mem_trans hE hC₂) (((B₁.symm.trans B).trans B₂).trans F.symm)
    (mem_trans (mem_trans (mem_trans (mem_symm hB₁) hB) hB₂) (mem_symm hF)) fun w => ?_
  simp only [Circle.displacement_trans, Circle.displacement_symm,
    Circle.displacement_homotopic _ h₁, Circle.displacement_homotopic _ h₂,
    Circle.displacement_homotopic _ hAB, Circle.displacement_homotopic _ hFE]
  ring

end FarFloer.Signs
