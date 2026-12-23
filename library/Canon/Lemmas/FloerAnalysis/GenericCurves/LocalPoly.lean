/-
The monic polynomial of the points of an unordered tuple in a coordinate disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointsInDisc

/-!
# The local polynomial of a tuple

Near a tuple without points on the boundary of a coordinate disc the monic polynomial of the points
in the disc is holomorphic in the tuple and the variable.  Its value at a root is a coordinate of
the tuple near this one, and at a multiple root so are the value and the derivative.  To see this,
the points at the root are moved to the roots of a polynomial near `(X - z) ^ m`.

## Main results

* `FloerAnalysis.GenericCurves.localPoly_eq_zero_iff`: the zeros of the local polynomial.
* `FloerAnalysis.GenericCurves.contMDiffAt_localPoly`,
  `FloerAnalysis.GenericCurves.contMDiffAt_deriv_localPoly`: it is holomorphic, and so is its
  derivative at a point.
* `FloerAnalysis.GenericCurves.surjective_mfderiv_localPoly`,
  `FloerAnalysis.GenericCurves.surjective_mfderiv_localPoly_deriv`: the coordinates at a root.
-/

open Filter Metric Polynomial Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

/-- The zeros of the local polynomial in the disc are the points of the tuple. -/
theorem localPoly_eq_zero_iff (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    {z : ℂ} (hz : z ∈ ball c r) : localPoly φ c r s z = 0 ↔ φ.symm z ∈ points s := by
  have hz' := hc (ball_subset_closedBall hz)
  rw [localPoly, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨p, hp, h⟩
    split_ifs at h with h'
    · rwa [sub_eq_zero.1 h, φ.left_inv h'.1]
    · exact absurd h one_ne_zero
  · exact fun h => ⟨_, h, by
      rw [φ.right_inv hz', if_pos ⟨φ.map_target hz', by rwa [← dist_eq_norm]⟩, sub_self]⟩

omit [TopologicalSpace S] in
theorem prod_map_ite_mul_pow {P : S → Prop} [DecidablePred P] (a : S → ℂ) (b : ℂ)
    (t : Multiset S) : (t.map fun p => if P p then a p else 1).prod * b ^ t.countP (fun p => ¬P p) =
      (t.map fun p => if P p then a p else b).prod := by
  induction t using Multiset.induction with
  | empty => simp
  | cons p t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← ih]
    by_cases h : P p
    · rw [if_pos h, if_pos h, Multiset.countP_cons_of_neg (p := fun p => ¬P p) _ (not_not.2 h),
        mul_assoc]
    · rw [if_neg h, if_neg h, Multiset.countP_cons_of_pos (p := fun p => ¬P p) _ h, pow_succ]
      ring

open Classical in
/-- The local polynomial in the symmetric functions of the coordinates of the points in the disc,
if the others are given the coordinate `w`. -/
theorem exists_localPoly_eq [T2Space S] (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S d} (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) (w : ℂ) :
    ∃ k : ℕ, ∀ᶠ t in 𝓝 s, ∀ z ≠ w, localPoly φ c r t z = (monicPolynomial (coefficients
      (fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else w) t)).eval z * ((z - w) ^ k)⁻¹ := by
  refine ⟨(points s).countP fun p => ¬(p ∈ φ.source ∧ ‖φ p - c‖ < r), ?_⟩
  filter_upwards [eventually_countP_eq hc hs] with t ht z hz
  have h : (points t).countP (fun p => ¬(p ∈ φ.source ∧ ‖φ p - c‖ < r)) =
      (points s).countP fun p => ¬(p ∈ φ.source ∧ ‖φ p - c‖ < r) := by
    have h₁ := card_points t
    have h₂ := card_points s
    rw [Multiset.card_eq_countP_add_countP fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r] at h₁ h₂
    have := ht.2
    omega
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (sub_ne_zero.2 hz)), ← h, localPoly,
    prod_map_ite_mul_pow, monicPolynomial_coefficients, eval_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => ?_)
  rw [Function.comp_apply, eval_sub, eval_X, eval_C]
  split_ifs <;> rfl

open Classical in
/-- The points of a tuple at one point of the disc and the factor of the local polynomial that the
others give. -/
theorem exists_points_eq_replicate_add {s : SymmetricProductSpace S d} {z : ℂ}
    (hzs : φ.symm z ∈ points s) :
    ∃ (m : ℕ) (T : Multiset S), m ≠ 0 ∧ points s = Multiset.replicate m (φ.symm z) + T ∧
      (T.map fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then X - C (φ p) else 1).prod.eval z ≠ 0 := by
  refine ⟨(points s).count (φ.symm z), (points s).filter (· ≠ φ.symm z),
    (Multiset.count_pos.2 hzs).ne', ?_, fun h => ?_⟩
  · rw [← Multiset.filter_eq', Multiset.filter_add_not]
  · rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨P, hP, h⟩ := h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hP
    split_ifs at h with h'
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
      exact (Multiset.mem_filter.1 hp).2 (by rw [h, φ.left_inv h'.1])
    · simp at h

/-- A derivative is onto if every vector is the velocity of the image of a curve. -/
theorem surjective_mfderiv_of_forall_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : M → F} {m : M}
    (hf : MDifferentiableAt I 𝓘(ℂ, F) f m)
    (h : ∀ v : F, ∃ γ : ℂ → M, γ 0 = m ∧ MDifferentiableAt 𝓘(ℂ) I γ 0 ∧
      ∀ᶠ τ in 𝓝 0, f (γ τ) = f m + τ • v) :
    Function.Surjective (mfderiv I 𝓘(ℂ, F) f m) := by
  intro (v : F)
  obtain ⟨γ, rfl, hγ, hv⟩ := h v
  refine ⟨mfderiv 𝓘(ℂ) I γ 0 (1 : ℂ), ?_⟩
  have h₁ : HasDerivAt (fun τ : ℂ => f (γ 0) + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (f (γ 0))
  have h₂ := (h₁.congr_of_eventuallyEq hv).hasFDerivAt.hasMFDerivAt.mfderiv
  have h₃ := congrArg (fun L : ℂ →L[ℂ] F => L 1) (mfderiv_comp (0 : ℂ) hf hγ)
  have h₄ := congrArg (fun L : ℂ →L[ℂ] F => L 1) h₂
  exact h₃.symm.trans (h₄.trans (by simp))

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Fixed points can be added to a holomorphic family of tuples. -/
theorem exists_points_eq_add {m : ℕ} {V : ℂ → SymmetricProductSpace S m} {x : ℂ}
    (hV : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) ω V x) (T : Multiset S)
    (hd : m + Multiset.card T = d) : ∃ W : ℂ → SymmetricProductSpace S d,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω W x ∧ ∀ y, points (W y) = points (V y) + T := by
  induction T using Multiset.induction generalizing d with
  | empty =>
    obtain rfl : m = d := by simpa using hd
    exact ⟨V, hV, fun y => (add_zero _).symm⟩
  | cons p T ih =>
    obtain ⟨W, hW, h⟩ := ih rfl
    rw [Multiset.card_cons, ← add_assoc] at hd
    subst hd
    refine ⟨fun y => appendPoint (W y, p), (contMDiffAt_appendPoint _).comp x
      (hW.prodMk contMDiffAt_const), fun y => ?_⟩
    rw [points_appendPoint, h, Multiset.add_cons]

open Classical in
/-- The points of a tuple that are at one point of the disc can be moved so that the factor they
give to the local polynomial moves in any direction. -/
theorem exists_curve (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S d} {z₀ : ℂ} (hz₀ : z₀ ∈ ball c r) (hzs : φ.symm z₀ ∈ points s) :
    ∃ (m : ℕ) (L : ℂ[X]), m ≠ 0 ∧ L.eval z₀ ≠ 0 ∧ ∀ Q : ℂ[X], Q.degree < m →
      ∃ γ : ℂ → SymmetricProductSpace S d, γ 0 = s ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) γ 0 ∧ ∀ᶠ τ in 𝓝 0, ∀ z,
          localPoly φ c r (γ τ) z = (((X - C z₀) ^ m + C τ * Q) * L).eval z := by
  obtain ⟨m, T, hm₀, hs, hL⟩ := exists_points_eq_replicate_add (c := c) (r := r) hzs
  refine ⟨m, _, hm₀, hL, fun Q hQ => ?_⟩
  have hm : ((X - C z₀) ^ m).degree = (m : WithBot ℕ) := by
    rw [degree_pow, degree_X_sub_C, nsmul_one]
  have hlt (τ : ℂ) : (C τ * Q).degree < ((X - C z₀) ^ m).degree :=
    hm ▸ C_mul' τ Q ▸ (degree_smul_le τ Q).trans_lt hQ
  set P : ℂ → ℂ[X] := fun τ => (X - C z₀) ^ m + C τ * Q
  have hP (τ) : (P τ).Monic := ((monic_X_sub_C z₀).pow m).add_of_left (hlt τ)
  have hPm (τ) : (P τ).natDegree = m := by
    exact natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt (hlt τ), hm])
  set e : ℂ → Fin m → ℂ := fun τ i => (P τ).coeff i
  have he (τ) : monicPolynomial (e τ) = P τ := monicPolynomial_coeff (hP τ) (hPm τ)
  have he₀ : (monicPolynomial (e 0)).roots = Multiset.replicate m z₀ := by
    rw [he]
    simp [P, roots_X_sub_C, Multiset.nsmul_singleton]
  have hed : ContDiff ℂ ω e := contDiff_pi.2 fun i => by
    simp only [e, P, coeff_add, coeff_C_mul]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  have hz := hc (ball_subset_closedBall hz₀)
  have h₀ : e 0 ∈ {e : Fin m → ℂ | ∀ z ∈ (monicPolynomial e).roots, z ∈ ball c r} := fun z h => by
    rw [he₀] at h
    exact Multiset.eq_of_mem_replicate h ▸ hz₀
  have hV : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) ω (fun τ => (chart φ).symm (e τ)) 0 :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas_symmetricProduct hφ))).contMDiffAt ((chart φ).open_target.mem_nhds
        fun z h => hc (ball_subset_closedBall (h₀ z h)))).comp (0 : ℂ) hed.contMDiff.contMDiffAt
  obtain ⟨γ, hγ, h⟩ := exists_points_eq_add hV T (d := d) (by
    rw [← card_points s, hs, Multiset.card_add, Multiset.card_replicate])
  have h' (τ : ℂ) : points (γ τ) = (P τ).roots.map φ.symm + T := by
    rw [h, ← he]
    rfl
  refine ⟨γ, SymmetricProductSpace.ext ?_, hγ.mdifferentiableAt (by simp), ?_⟩
  · rw [h', hs, ← he, he₀, Multiset.map_replicate]
  · filter_upwards [hed.continuous.continuousAt.eventually_mem
      ((isOpen_setOf_roots_subset isOpen_ball).mem_nhds h₀)] with τ hτ z
    have h₁ : ((P τ).roots.map fun ρ => if φ.symm ρ ∈ φ.source ∧ ‖φ (φ.symm ρ) - c‖ < r then
        z - φ (φ.symm ρ) else 1) = (P τ).roots.map fun ρ => (X - C ρ).eval z :=
      Multiset.map_congr rfl fun ρ hρ => by
        have h₂ := hτ ρ (by rwa [he])
        have h₃ := hc (ball_subset_closedBall h₂)
        rw [φ.right_inv h₃, if_pos ⟨φ.map_target h₃, by rwa [← dist_eq_norm]⟩, eval_sub, eval_X,
          eval_C]
    rw [localPoly, h', Multiset.map_add, Multiset.prod_add, Multiset.map_map, eval_mul,
      eval_multiset_prod, Multiset.map_map]
    refine congrArg₂ (· * ·) ((congrArg Multiset.prod h₁).trans ?_)
      (congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => ?_))
    · change _ = (P τ).eval z
      conv_rhs => rw [← he, ← prod_roots_monicPolynomial, he, eval_multiset_prod, Multiset.map_map]
      rfl
    · rw [Function.comp_apply]
      split_ifs <;> simp

theorem contDiffAt_eval_mul_inv {w z : ℂ} (hz : z ≠ w) (k : ℕ) (e : Fin d → ℂ) :
    ContDiffAt ℂ ω (fun a : (Fin d → ℂ) × ℂ => (monicPolynomial a.1).eval a.2 *
      ((a.2 - w) ^ k)⁻¹) (e, z) := by
  simp only [eval_monicPolynomial']
  refine ContDiffAt.mul ?_ (((contDiffAt_snd.sub contDiffAt_const).pow k).inv
    (pow_ne_zero _ (sub_ne_zero.2 hz)))
  exact (contDiffAt_snd.pow d).add (ContDiffAt.sum fun i _ =>
    ((contDiff_apply ℂ ℂ i).contDiffAt.comp (e, z) contDiffAt_fst).mul (contDiffAt_snd.pow _))

/-- The local polynomial is holomorphic in the tuple and the variable. -/
theorem contMDiffAt_localPoly (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) (z : ℂ) :
    ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun a : SymmetricProductSpace S d × ℂ => localPoly φ c r a.1 a.2) (s, z) := by
  obtain ⟨k, hk⟩ := exists_localPoly_eq hc hs (z + 1)
  have hz : z ≠ z + 1 := by simp
  refine ((contDiffAt_eval_mul_inv hz k _).contMDiffAt.comp (s, z)
    (((contMDiffAt_coefficients_ite hφ hc hs (z + 1)).comp (s, z)
      contMDiffAt_fst).prodMk_space contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hk, continuousAt_snd.eventually_ne hz] with a ha ha'
  exact ha a.2 ha'

/-- The derivative of the local polynomial at a point is holomorphic in the tuple. -/
theorem contMDiffAt_deriv_localPoly (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) (z : ℂ) :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun t => deriv (localPoly φ c r t) z) s := by
  obtain ⟨k, hk⟩ := exists_localPoly_eq hc hs (z + 1)
  have hz : z ≠ z + 1 := by simp
  set F : (Fin d → ℂ) × ℂ → ℂ := fun a => (monicPolynomial a.1).eval a.2 * ((a.2 - (z + 1)) ^ k)⁻¹
  have hF (e) : ContDiffAt ℂ ω F (e, z) := contDiffAt_eval_mul_inv hz k e
  have hd (e) : deriv (fun w => F (e, w)) z = fderiv ℂ F (e, z) (0, 1) :=
    (((hF e).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z e).prodMk (hasDerivAt_id z))).deriv
  have h (e) : ContDiffAt ℂ ω (fun e => fderiv ℂ F (e, z) (0, 1)) e :=
    (((hF e).fderiv_right (m := ω) (by simp)).comp e
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine ((h _).contMDiffAt.comp s
    (contMDiffAt_coefficients_ite hφ hc hs (z + 1))).congr_of_eventuallyEq ?_
  filter_upwards [hk] with t ht
  rw [Function.comp_apply, ← hd]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using ht w hw

/-- The value of the local polynomial at a root is a coordinate of the tuple. -/
theorem surjective_mfderiv_localPoly (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) {z : ℂ} (hz : z ∈ ball c r)
    (hzs : φ.symm z ∈ points s) :
    Function.Surjective
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (fun t => localPoly φ c r t z) s) := by
  obtain ⟨m, L, hm, hL, h⟩ := exists_curve hφ hc hz hzs
  refine surjective_mfderiv_of_forall_curve (((contMDiffAt_localPoly hφ hc hs z).comp s
    (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)) fun v => ?_
  obtain ⟨γ, h₀, hγ, h⟩ := h (C (v / L.eval z))
    (degree_C_le.trans_lt (by exact_mod_cast Nat.pos_of_ne_zero hm))
  refine ⟨γ, h₀, hγ, h.mono fun τ hτ => ?_⟩
  change localPoly φ c r (γ τ) z = localPoly φ c r s z + τ • v
  rw [(localPoly_eq_zero_iff hc hz).2 hzs, hτ]
  simp [hm]
  field_simp

/-- At a multiple root the value of the local polynomial and its derivative are two coordinates of
the tuple. -/
theorem surjective_mfderiv_localPoly_deriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {s : SymmetricProductSpace S d}
    (hs : ∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) {z : ℂ} (hz : z ∈ ball c r)
    (hzs : φ.symm z ∈ points s) (hd : deriv (localPoly φ c r s) z = 0) :
    Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ × ℂ)
      (fun t => (localPoly φ c r t z, deriv (localPoly φ c r t) z)) s) := by
  obtain ⟨m, L, hm, hL, h⟩ := exists_curve hφ hc hz hzs
  have hm₁ : m ≠ 1 := by
    rintro rfl
    obtain ⟨γ, rfl, -, h⟩ := h 0 (by simp)
    rw [funext h.self_of_nhds, Polynomial.deriv] at hd
    exact hL (by simpa using hd)
  refine surjective_mfderiv_of_forall_curve (((((contMDiffAt_localPoly hφ hc hs z).comp s
    (contMDiffAt_id.prodMk contMDiffAt_const)).prodMk_space
      (contMDiffAt_deriv_localPoly hφ hc hs z))).mdifferentiableAt (by simp)) fun v => ?_
  have hQ : (C (v.1 / L.eval z) + C ((v.2 - v.1 / L.eval z * (derivative L).eval z) / L.eval z) *
      (X - C z)).degree < (m : WithBot ℕ) := by
    refine (degree_add_le_of_degree_le (n := 1) (degree_C_le.trans (by simp)) ?_).trans_lt
      (by exact_mod_cast (by omega : 1 < m))
    exact C_mul' _ (X - C z) ▸ (degree_smul_le _ _).trans (degree_X_sub_C z).le
  obtain ⟨γ, h₀, hγ, h⟩ := h _ hQ
  refine ⟨γ, h₀, hγ, h.mono fun τ hτ => ?_⟩
  change (localPoly φ c r (γ τ) z, deriv (localPoly φ c r (γ τ)) z) =
    (localPoly φ c r s z, deriv (localPoly φ c r s) z) + τ • v
  rw [(localPoly_eq_zero_iff hc hz).2 hzs, hd, funext hτ, Polynomial.deriv, Prod.mk_zero_zero,
    zero_add]
  refine Prod.ext ?_ ?_
  · simp [hm]
    field_simp
  · have h₁ : (0 : ℂ) ^ (m - 1) = 0 := zero_pow (by omega)
    simp [hm, derivative_X_sub_C_pow, h₁]
    field_simp
    ring

end FloerAnalysis.GenericCurves
