/-
Tests for concordance of ordered links.
-/
import Canon.Knot.LinkConcordance
import Canon.Knot.LinkHomotopy.Sanity
import Canon.Knot.Concordance.Sanity
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Tests for concordance of ordered links

With one component the relation is concordance of knots, and every component of a link moves by
a concordance of knots.  The converse fails: in the thickened torus `Circle × ℝ × [0, 1]` the two
parallel circles of an annulus cannot exchange their places by disjoint annuli, though each can
be moved to the other.
-/

namespace Knot.LinkConcordanceSanity

open scoped Manifold ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Property. For one component this is concordance of knots. -/
theorem concordant_one_iff (K K' : Link I M 1) : K.Concordant K' ↔ Knot.Concordant K K' := by
  constructor
  · rintro ⟨F, hc, hp, h0, h1, hm, hi, hd⟩
    exact ⟨F 0, hc 0, hp 0, h0 0, h1 0, hm 0,
      fun s t u v h => (hi 0 0 s t u v h).2, hd 0⟩
  · rintro ⟨F, hc, hp, h0, h1, hm, hi, hd⟩
    refine ⟨fun _ => F, fun _ => hc, fun _ => hp, fun i => ?_, fun i => ?_, fun _ => hm,
      fun i j s t u v h => ⟨Subsingleton.elim i j, hi s t u v h⟩, fun _ => hd⟩
    · rw [Subsingleton.elim i 0]; exact h0
    · rw [Subsingleton.elim i 0]; exact h1

/-- Property. Concordant links have concordant components, number by number. -/
theorem concordant_component {L L' : Link I M n} (h : L.Concordant L') (i : Fin n) :
    Knot.Concordant (L.component i) (L'.component i) := by
  obtain ⟨F, hc, hp, h0, h1, hm, hi, hd⟩ := h
  exact ⟨F i, hc i, hp i, h0 i, h1 i, hm i, fun s t u v h => (hi i i s t u v h).2, hd i⟩

/-- Example. Every link is concordant to itself, by the product annuli. -/
theorem concordant_refl (L : Link I M n) : L.Concordant L := by
  refine ⟨fun i p => (L i p.1, p.2), fun i => (isConcordance_cylinder (L.component i)).1,
    fun i t u => by simp [L.periodic i t], fun i => ⟨1, one_pos, fun _ _ _ => rfl⟩,
    fun i => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ u h0 h1 => ⟨h0, h1⟩,
    fun i j s t u v h => ?_, fun i => (isConcordance_cylinder (L.component i)).2.2.2.2.2.2⟩
  obtain ⟨e, rfl⟩ := Prod.mk.inj h
  exact ⟨(L.injective e).1, rfl, (L.injective e).2⟩

/-- Property. Renumbering both links in the same way keeps concordance. -/
theorem concordant_reindex {L L' : Link I M n} (h : L.Concordant L') (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).Concordant (L'.reindex σ) := by
  obtain ⟨F, hc, hp, h0, h1, hm, hi, hd⟩ := h
  exact ⟨fun i => F (σ i), fun i => hc _, fun i => hp _, fun i => h0 _, fun i => h1 _,
    fun i => hm _, fun i j s t u v e => ⟨σ.injective (hi _ _ _ _ _ _ e).1, (hi _ _ _ _ _ _ e).2⟩,
    fun i => hd _⟩

/-- Example. The curl and the round circle, different parametrized knots, are concordant. -/
theorem concordant_curl_unknot : curl.Concordant unknot :=
  (concordant_one_iff _ _).2 Knot.concordant_curl_unknot.2.2.2

/-- Non-example. The trefoil of the three-sphere is not concordant to the unknot. -/
theorem not_concordant_trefoil :
    ¬ rightTrefoil.toSphere.Concordant unknot.toSphere := fun h =>
  not_concordant_rightTrefoil_unknot ((concordant_one_iff _ _).1 h)

/-- A map of a cube to `ℝ³` whose coordinates change sign between opposite faces has a zero. -/
theorem exists_zero_of_faces {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) (hr1 : 3 * r ^ 2 ≤ 1)
    (hlo : ∀ x, (∀ j, |x j| ≤ r) → ∀ i, x i = -r → f x i ≤ 0)
    (hhi : ∀ x, (∀ j, |x j| ≤ r) → ∀ i, x i = r → 0 ≤ f x i) :
    ∃ x, (∀ j, |x j| ≤ r) ∧ f x = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    (WithLp.toLp 2 fun i => max (-r) (min r (x i)))
  have hp : Continuous p := by fun_prop
  have hbox : ∀ x j, |p x j| ≤ r := fun x j => by
    simp only [p, abs_le]
    exact ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  obtain ⟨x, -, hx⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun x => p (p x - f (p x))) (by fun_prop) fun x _ => by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
      have hsq : ∀ j, ‖p (p x - f (p x)) j‖ ^ 2 ≤ r ^ 2 := fun j =>
        sq_le_sq' (by linarith [norm_nonneg (p (p x - f (p x)) j)]) (hbox _ j)
      linarith [hsq 0, hsq 1, hsq 2]
  have hb : ∀ j, |x j| ≤ r := fun j => hx ▸ hbox _ j
  have hpx : p x = x := by
    ext j
    simp only [p]
    rw [min_eq_right (abs_le.1 (hb j)).2, max_eq_right (abs_le.1 (hb j)).1]
  simp only [hpx] at hx
  refine ⟨x, hb, ?_⟩
  ext i
  show f x i = 0
  have e : max (-r) (min r (x i - f x i)) = x i := congrArg (fun y => y i) hx
  rcases le_total (x i - f x i) (-r) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h] at e
    have := hlo x hb i e.symm
    linarith
  · rcases le_total r (x i - f x i) with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith)] at e
      have := hhi x hb i e.symm
      linarith
    · rw [min_eq_right h', max_eq_right h] at e
      linarith

/-- The two circles at the levels `0` and `1` of the annulus `Circle × ℝ`. -/
noncomputable def parallelCircles : Link ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) 2 where
  toFun i t := (Circle.exp t, (i : ℕ))
  contMDiff' _ := contMDiff_circleExp.prodMk contMDiff_const
  periodic' _ t := by simp
  mfderiv_ne_zero' i t := by
    rw [(((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).prodMk
      mdifferentiableAt_const).hasMFDerivAt.mfderiv, mfderiv_prodMk
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) mdifferentiableAt_const]
    intro h
    refine Manifold.mfderiv_circleExp_ne_zero t (ContinuousLinearMap.ext fun v => ?_)
    exact congrArg Prod.fst (DFunLike.congr_fun h v)
  injective' i j s t h := by
    obtain ⟨e, e'⟩ := Prod.mk.inj h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    exact ⟨Fin.ext (by exact_mod_cast e'), k, by linarith⟩

/-- A lift of a closed curve's homotopy from the circle run through once increases by `2π` over
every period. -/
theorem exists_lift (G : C(unitInterval × ℝ, Circle)) (h0 : ∀ t, G (0, t) = Circle.exp t)
    (hp : ∀ u t, G (u, t + 2 * π) = G (u, t)) :
    ∃ φ : C(unitInterval × ℝ, ℝ), (∀ p, Circle.exp (φ p) = G p) ∧
      ∀ u t (k : ℕ), φ (u, t + k * (2 * π)) = φ (u, t) + k * (2 * π) := by
  have H0 : ∀ t, G (0, t) = Circle.exp (ContinuousMap.id ℝ t) := h0
  refine ⟨Circle.isCoveringMap_exp.liftHomotopy G (.id ℝ) H0,
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G (.id ℝ) H0), fun u t k => ?_⟩
  set φ := Circle.isCoveringMap_exp.liftHomotopy G (.id ℝ) H0
  have hφ : ∀ p, Circle.exp (φ p) = G p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G (.id ℝ) H0)
  have hφ0 : ∀ t, φ (0, t) = t := Circle.isCoveringMap_exp.liftHomotopy_zero G (.id ℝ) H0
  have hper' : ∀ u, G (u, t + k * (2 * π)) = G (u, t) := fun u =>
    (Function.Periodic.nat_mul (f := fun t => G (u, t)) (hp u) k) t
  have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun u => φ (u, t + k * (2 * π)) - φ (u, t)) (g₂ := fun _ => k * (2 * π)) (by fun_prop)
    continuous_const (funext fun u => by
      rw [Function.comp_apply, Function.comp_apply, Circle.exp_sub, hφ, hφ, hper',
        div_self', Circle.periodic_exp.nat_mul k |>.eq, Circle.exp_zero]) 0 (by simp [hφ0])) u
  linarith

/-- Non-example. The two parallel circles cannot exchange their numbers by disjoint annuli. -/
theorem not_concordant_exchange :
    ¬ parallelCircles.Concordant (parallelCircles.reindex (Equiv.swap 0 1)) := by
  rintro ⟨F, hc, hp, h0, h1, hm, hi, -⟩
  have hG : ∀ i : Fin 2, ∃ φ : C(unitInterval × ℝ, ℝ),
      (∀ p, Circle.exp (φ p) = (F i (p.2, (p.1 : ℝ))).1.1) ∧
        ∀ u t (k : ℕ), φ (u, t + k * (2 * π)) = φ (u, t) + k * (2 * π) := fun i => by
    obtain ⟨ε, hε, h⟩ := h0 i
    refine exists_lift ⟨fun p => (F i (p.2, (p.1 : ℝ))).1.1, ?_⟩ (fun t => ?_) fun u t => ?_
    · exact continuous_fst.comp (continuous_fst.comp ((hc i).continuous.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))))
    · show (F i (t, 0)).1.1 = _
      rw [h t 0 hε]
      rfl
    · show (F i (t + 2 * π, (u : ℝ))).1.1 = _
      rw [hp i]
      rfl
  obtain ⟨φ, hφ, hφk⟩ := hG 0
  obtain ⟨ψ, hψ, -⟩ := hG 1
  have hend : ∀ i t, F i (t, 0) = (parallelCircles i t, 0) ∧
      F i (t, 1) = (parallelCircles.reindex (Equiv.swap 0 1) i t, 1) := fun i t => by
    obtain ⟨ε, hε, h⟩ := h0 i
    obtain ⟨ε', hε', h'⟩ := h1 i
    exact ⟨h t 0 hε, h' t 1 (by linarith)⟩
  -- a length along the first annulus over which the difference of the angles changes its sign
  obtain ⟨B, hB⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun p : unitInterval × unitInterval => φ (p.1, 0) - ψ (p.2, 0))
    (by fun_prop : Continuous _).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_ge (B / (2 * π))
  have hk' : B ≤ k * (2 * π) := (div_le_iff₀ (by positivity)).1 hk
  -- coordinates of the cube: the length, and two times that are `0` or `1` on opposite edges
  let g : ℝ → ℝ := fun w => 2 * min w (1 - w)
  let U : EuclideanSpace ℝ (Fin 3) → unitInterval := fun x =>
    Set.projIcc 0 1 zero_le_one (x 1 + 1 / 2 + x 2 * g (x 1 + 1 / 2))
  let V : EuclideanSpace ℝ (Fin 3) → unitInterval := fun x =>
    Set.projIcc 0 1 zero_le_one (x 1 + 1 / 2 - x 2 * g (x 1 + 1 / 2))
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 0 * (4 * k * π)
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => WithLp.toLp 2
    ![φ (U x, S x) - ψ (V x, 0), (F 0 (S x, (U x : ℝ))).1.2 - (F 1 (0, (V x : ℝ))).1.2,
      (F 0 (S x, (U x : ℝ))).2 - (F 1 (0, (V x : ℝ))).2]
  have hU : Continuous U := by fun_prop
  have hV : Continuous V := by fun_prop
  have hf : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hS : Continuous S := by fun_prop
    have hw : Continuous fun x => F 0 (S x, (U x : ℝ)) :=
      (hc 0).continuous.comp (hS.prodMk (continuous_subtype_val.comp hU))
    have hw' : Continuous fun x => F 1 (0, (V x : ℝ)) :=
      (hc 1).continuous.comp (continuous_const.prodMk (continuous_subtype_val.comp hV))
    fin_cases i <;> simp
    · fun_prop
    · exact hw.fst.snd.sub hw'.fst.snd
    · exact hw.snd.sub hw'.snd
  -- the heights at the two ends bound the others
  have hht : ∀ i t (u : unitInterval), 0 ≤ (F i (t, (u : ℝ))).2 ∧ (F i (t, (u : ℝ))).2 ≤ 1 :=
      fun i t u => by
    rcases eq_or_lt_of_le u.2.1 with h | h
    · rw [← h, (hend i t).1]; simp
    rcases eq_or_lt_of_le u.2.2 with h' | h'
    · rw [h', (hend i t).2]; simp
    exact ⟨(hm i t _ h h').1.le, (hm i t _ h h').2.le⟩
  have hφper : ∀ u, φ (u, (k : ℝ) * (2 * π)) = φ (u, 0) + k * (2 * π) ∧
      φ (u, -((k : ℝ) * (2 * π))) = φ (u, 0) - k * (2 * π) := fun u => by
    have a := hφk u 0 k
    have b := hφk u (-((k : ℝ) * (2 * π))) k
    rw [zero_add] at a
    rw [neg_add_cancel] at b
    exact ⟨a, by linarith⟩
  have sides : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ j, |x j| ≤ 1 / 2) → ∀ i,
      (x i = -(1 / 2) → f x i ≤ 0) ∧ (x i = 1 / 2 → 0 ≤ f x i) := fun x hx i => by
    have hBx : ∀ u v, |φ (u, 0) - ψ (v, 0)| ≤ B := fun u v => hB (u, v) ⟨trivial, trivial⟩
    have b1 := abs_le.1 (hx 1)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · constructor <;> intro hxi <;>
        simp only [f, Matrix.cons_val_zero]
      · have e : S x = -((k : ℝ) * (2 * π)) := by simp only [S]; rw [hxi]; ring
        rw [e, (hφper _).2]
        linarith [(abs_le.1 (hBx (U x) (V x))).2]
      · have e : S x = (k : ℝ) * (2 * π) := by simp only [S]; rw [hxi]; ring
        rw [e, (hφper _).1]
        linarith [(abs_le.1 (hBx (U x) (V x))).1]
    · constructor <;> intro hxi <;>
        simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      · have eU : (U x : ℝ) = 0 := by simp [U, g, hxi]
        have eV : (V x : ℝ) = 0 := by simp [V, g, hxi]
        rw [eU, eV, (hend 0 _).1, (hend 1 _).1]
        simp [parallelCircles]
      · have eU : (U x : ℝ) = 1 := by simp [U, g, hxi]; norm_num
        have eV : (V x : ℝ) = 1 := by simp [V, g, hxi]; norm_num
        rw [eU, eV, (hend 0 _).2, (hend 1 _).2]
        simp [Link.reindex, Link.sublink, parallelCircles]
    · constructor <;> intro hxi <;> simp only [f] <;>
        rcases le_total (x 1) 0 with h | h
      · have eU : (U x : ℝ) = 0 := by
          simp only [U, g, hxi]
          rw [min_eq_left (by linarith), Set.projIcc_of_le_left zero_le_one (by linarith)]
        simp [eU, (hend 0 _).1, (hht 1 0 (V x)).1]
      · have eV : (V x : ℝ) = 1 := by
          simp only [V, g, hxi]
          rw [min_eq_right (by linarith), Set.projIcc_of_right_le zero_le_one (by linarith)]
        simp [eV, (hend 1 _).2, (hht 0 (S x) (U x)).2]
      · have eV : (V x : ℝ) = 0 := by
          simp only [V, g, hxi]
          rw [min_eq_left (by linarith), Set.projIcc_of_le_left zero_le_one (by linarith)]
        simp [eV, (hend 1 _).1, (hht 0 (S x) (U x)).1]
      · have eU : (U x : ℝ) = 1 := by
          simp only [U, g, hxi]
          rw [min_eq_right (by linarith), Set.projIcc_of_right_le zero_le_one (by linarith)]
        simp [eU, (hend 0 _).2, (hht 1 0 (V x)).2]
  obtain ⟨x, -, hx⟩ := exists_zero_of_faces hf (r := 1 / 2) (by norm_num) (by norm_num)
    (fun x hx i => (sides x hx i).1) fun x hx i => (sides x hx i).2
  have e : ∀ i, f x i = 0 := fun i => by rw [hx]; rfl
  have eq : F 0 (S x, (U x : ℝ)) = F 1 (0, (V x : ℝ)) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rw [← hφ (U x, S x), ← hψ (V x, 0), sub_eq_zero.1 (show φ (U x, S x) - ψ (V x, 0) = 0 from e 0)]
    · exact sub_eq_zero.1 (e 1)
    · exact sub_eq_zero.1 (e 2)
  exact absurd (hi 0 1 _ _ _ _ eq).1 (by decide)

/-- Non-example. The components keep their directions. -/
theorem not_concordant_reverse : ¬ parallelCircles.Concordant parallelCircles.reverse := by
  rintro ⟨F, hc, hp, h0, h1, -⟩
  have hcont : Continuous fun p : ℝ × ℝ => (F 0 (p.2, p.1)).1.1 :=
    (((hc 0).continuous.comp continuous_swap).fst).fst
  have := LinkHomotopySanity.increase_eq_of_homotopy hcont (fun u t => by simp [hp 0])
    (.id ℝ) ⟨fun t => -t, continuous_neg⟩ (fun t => ?_) fun t => ?_
  · simp at this
    linarith [Real.pi_pos]
  · obtain ⟨ε, hε, h⟩ := h0 0
    rw [h t 0 hε]
    rfl
  · obtain ⟨ε, hε, h⟩ := h1 0
    rw [h t 1 (by linarith), Link.reverse_apply]
    rfl

end Knot.LinkConcordanceSanity
