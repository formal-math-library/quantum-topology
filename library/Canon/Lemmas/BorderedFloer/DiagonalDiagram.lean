/-
The diagram of the solid torus whose meridian has slope one.
-/
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# The diagram of the solid torus with a diagonal meridian

On the torus of two angles, with the two coordinate circles as arcs through the puncture, the
circle `v = -u` is the only `β`-circle.  It cuts the complement of the arcs into two triangles and
a band; the band holds the basepoint, and a periodic domain gives the triangles opposite
multiplicities.

## Main results

* `BorderedFloer.AnalyticDiagramTest.diagonalTorus`: the diagram.
* `BorderedFloer.AnalyticDiagramTest.diagonalTorus_periodic`: its periodic domains.
* `BorderedFloer.AnalyticDiagramTest.exists_triangle_function`: a function constant on regions
  which is no periodic domain.
-/

namespace BorderedFloer.AnalyticDiagramTest

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer

/-- The circle `u ↦ (u, -u)`. -/
noncomputable def diagonal (u : Circle) : AngleTorus := AngleTorus.mk u (u * Circle.exp π)

/-- The diagonal circle as a set. -/
theorem range_diagonal : range diagonal = {q : AngleTorus | q.2 = q.1 * Circle.exp π} :=
  Set.ext fun q => ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The velocity of the diagonal circle is `1 + i`. -/
theorem velocity_diagonal (s : Circle) : velocity diagonal s = 1 + Complex.I := by
  have h := deriv_chartAt_of_eq_proj (c := diagonal) (s := s)
    (φ := fun θ : ℝ => ((((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
      (((((s : ℂ).arg + π) + 1 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [proj_ofReal_add, one_mul, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_arg,
        diagonal, mul_right_comm])
    (hasDerivAt_affine _ _ 1 1 0)
  simpa [velocity] using h

/-- The diagonal circle is smoothly embedded. -/
theorem isSmoothEmbedding_diagonal :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ diagonal := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (diagonal ∘ Circle.exp) :=
    contMDiff_of_eq_proj (c := diagonal)
      (φ := fun θ : ℝ => ((((0 : ℝ) + 1 * θ : ℝ) : ℂ) + (((π + 1 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
      (fun θ => by
        rw [proj_ofReal_add, one_mul, zero_add, Circle.exp_add, diagonal, mul_comm])
      (contDiff_affine _ _ 1 1)
  have hne : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [← Manifold.circleDescent_comp_exp diagonal]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hsm
    (Circle.periodic_exp.comp diagonal) (fun t => mfderiv_ne_zero_of_deriv hsm t ?_) fun s t h => ?_
  · have e : deriv (fun θ => chartAt ℂ ((diagonal ∘ Circle.exp) t)
          ((diagonal ∘ Circle.exp) (t + θ))) 0 =
        deriv (fun θ => chartAt ℂ ((diagonal ∘ Circle.exp) t) ((diagonal ∘ Circle.exp) θ)) t := by
      rw [deriv_comp_const_add (f := fun θ => chartAt ℂ ((diagonal ∘ Circle.exp) t)
        ((diagonal ∘ Circle.exp) θ)), add_zero]
    rw [← e]
    have e' := velocity_diagonal (Circle.exp t)
    simp only [velocity, ← Circle.exp_add] at e'
    exact e'.symm ▸ hne
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
    exact ⟨m, by linarith⟩

/-- Near the puncture there is no point of the diagonal circle. -/
theorem diagonal_disjoint :
    Disjoint (range diagonal) (endChart (AngleTorus.mk 1 1)).source := by
  refine Set.disjoint_left.2 fun q hq hs => ?_
  rw [range_diagonal] at hq
  obtain ⟨x, y, hx, hy, e1, e2⟩ := near_puncture hs
  change q.2 = q.1 * Circle.exp π at hq
  change q.1 = 1 * Circle.exp x at e1
  change q.2 = 1 * Circle.exp y at e2
  rw [e1, e2, one_mul, one_mul, ← Circle.exp_add] at hq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hq
  have := Real.pi_gt_three
  rw [abs_lt] at hx hy
  have h0 : (m : ℝ) < 1 := by nlinarith
  have h1 : (-1 : ℝ) < m := by nlinarith
  have : m < 1 := by exact_mod_cast h0
  have : -1 < m := by exact_mod_cast h1
  obtain rfl : m = 0 := by omega
  simp at hm
  linarith

/-- Off the diagonal circle and the puncture the torus is connected. -/
theorem isConnected_compl_diagonal :
    IsConnected ({AngleTorus.mk 1 1} ∪ range diagonal)ᶜ := by
  let σ : AngleTorus → AngleTorus := fun q => AngleTorus.mk q.1 (q.2 * q.1)
  have hσ : Continuous σ := continuous_mk AngleTorus.continuous_fst
    (AngleTorus.continuous_snd.mul AngleTorus.continuous_fst)
  have hh := isConnected_compl_horizontal π (AngleTorus.mk 1 1) Real.pi_pos
    (by linarith [Real.pi_pos]) (Circle.exp π) (by
      change (1 : Circle) = Circle.exp π * Circle.exp π
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi])
  convert hh.image σ hσ.continuousOn using 1
  rw [range_diagonal]
  ext q
  constructor
  · intro hq
    refine ⟨AngleTorus.mk q.1 (q.2 / q.1), ?_, Prod.ext rfl (div_mul_cancel q.2 q.1)⟩
    rintro (h | h)
    · have h1 : q.1 = 1 := congrArg Prod.fst h
      have h2 : q.2 / q.1 = 1 := congrArg Prod.snd h
      exact hq (Or.inl (Prod.ext h1 ((div_eq_one.1 h2).trans h1)))
    · exact hq (Or.inr ((div_eq_iff_eq_mul'.1 h)))
  · rintro ⟨r, hr, rfl⟩ (h | h)
    · have h1 : r.1 = 1 := congrArg Prod.fst h
      have h2 : r.2 * r.1 = 1 := congrArg Prod.snd h
      exact hr (Or.inl (Prod.ext h1 (by rwa [h1, mul_one] at h2)))
    · change r.2 * r.1 = r.1 * Circle.exp π at h
      rw [mul_comm r.1] at h
      exact hr (Or.inr (mul_right_cancel h))

/-- The diagram of genus one with the coordinate circles as arcs and the diagonal circle as `β`:
that of the solid torus whose meridian has slope one. -/
noncomputable def diagonalTorus : AnalyticBorderedDiagram torusCircle where
  Surface := AngleTorus
  alphaCount := 0
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk 1 1
  endChart := endChart (AngleTorus.mk 1 1)
  endChart_spec := endChart_spec _
  angle := directions
  angle_spec := solidTorus.angle_spec
  beta _ := diagonal
  alpha i := i.elim0
  arc := coordinateCircle
  circle_spec := ⟨fun _ => ⟨isSmoothEmbedding_diagonal, diagonal_disjoint⟩,
    fun i => i.elim0, fun i j h => absurd (Fin.ext (by omega)) h, fun i => i.elim0⟩
  arc_spec := solidTorus.arc_spec
  arc_rays := coordinate_rays
  transverse := ⟨fun i => i.elim0, fun i _ s t _ => by
    rw [velocity_diagonal]
    fin_cases i
    · change ((starRingEnd ℂ) (velocity (horizontal 1) s) * (1 + Complex.I)).im ≠ 0
      simp [(velocity_circles 1 s).1]
    · change ((starRingEnd ℂ) (velocity (vertical 1) s) * (1 + Complex.I)).im ≠ 0
      simp [(velocity_circles 1 s).2]⟩
  connected := ⟨coordinate_complement _, by
    rw [iUnion_const]
    exact isConnected_compl_diagonal⟩

/-- The projection of the plane to the torus is open. -/
theorem isOpenMap_proj : IsOpenMap proj :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The triangle of the square above the diagonal circle. -/
def upperTriangle : Set ℂ := {z | 0 < z.re ∧ z.im < 2 * π ∧ z.re + π < z.im}

/-- The band of the square along the diagonal. -/
def middleBand : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 2 * π ∧ 0 < z.im ∧ z.im < 2 * π ∧ z.im < z.re + π ∧ z.re < z.im + π}

/-- The triangle of the square below the diagonal circle. -/
def lowerTriangle : Set ℂ := {z | z.re < 2 * π ∧ 0 < z.im ∧ z.im + π < z.re}

/-- A multiple of a full turn strictly between `-3π` and `π` is `0` or one turn back. -/
theorem turns {d : ℝ} {m : ℤ} (h : d = m * (2 * π)) (h1 : -(3 * π) < d) (h2 : d < π) :
    d = 0 ∨ d = -(2 * π) := by
  have h3 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h4 : (-2 : ℝ) < m := by nlinarith [Real.pi_pos]
  have : m < 1 := by exact_mod_cast h3
  have : -2 < m := by exact_mod_cast h4
  rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl <;> simp [h]

/-- A point of the open square is on the diagonal circle only on the two segments. -/
theorem proj_mem_diagonal {z : ℂ} (hr : z.re ∈ Ioo 0 (2 * π)) (hi : z.im ∈ Ioo 0 (2 * π))
    (h : proj z ∈ range diagonal) : z.im = z.re + π ∨ z.re = z.im + π := by
  rw [range_diagonal] at h
  change Circle.exp z.im = Circle.exp z.re * Circle.exp π at h
  rw [← Circle.exp_add] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rcases turns (show z.im - z.re - π = m * (2 * π) by linarith) (by linarith [hr.2, hi.1])
    (by linarith [hr.1, hi.2]) with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The open square misses the coordinate circles. -/
theorem proj_notMem_axes {z : ℂ} (hr : z.re ∈ Ioo 0 (2 * π)) (hi : z.im ∈ Ioo 0 (2 * π)) :
    proj z ∉ diagonalTorus.alphaSet := by
  have key : ∀ x ∈ Ioo 0 (2 * π), Circle.exp x ≠ 1 := fun x hx h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h0 : (0 : ℝ) < m := by nlinarith [hx.1, Real.pi_pos]
    have h1 : (m : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
    have : 0 < m := by exact_mod_cast h0
    have : m < 1 := by exact_mod_cast h1
    omega
  rintro ((h | h) | h)
  · exact key _ hr (congrArg Prod.fst h)
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  · obtain ⟨i, hi'⟩ := mem_iUnion.1 h
    fin_cases i
    · exact key _ hi ((Set.ext_iff.1 (range_horizontal 1) _).1 hi')
    · exact key _ hr ((Set.ext_iff.1 (range_vertical 1) _).1 hi')

/-- The three pieces of the square are convex and lie off the curves. -/
theorem pieces_spec {T : Set ℂ}
    (hT : T = upperTriangle ∨ T = middleBand ∨ T = lowerTriangle) :
    Convex ℝ T ∧ proj '' T ⊆ univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) := by
  refine ⟨?_, ?_⟩
  · rw [convex_iff_forall_pos]
    intro z hz w hw a b ha hb hab
    rcases hT with rfl | rfl | rfl <;>
      simp only [upperTriangle, middleBand, lowerTriangle, mem_ofPred_eq, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hz hw ⊢ <;>
      repeat' apply And.intro
    all_goals nlinarith
  · rintro _ ⟨z, hz, rfl⟩
    have := Real.pi_pos
    have hsq : z.re ∈ Ioo 0 (2 * π) ∧ z.im ∈ Ioo 0 (2 * π) ∧
        z.im ≠ z.re + π ∧ z.re ≠ z.im + π := by
      rcases hT with rfl | rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := hz
        exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩, h3.ne', fun h => by linarith⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5.ne, h6.ne⟩
      · obtain ⟨h1, h2, h3⟩ := hz
        exact ⟨⟨by linarith, h1⟩, ⟨h2, by linarith⟩, fun h => by linarith, h3.ne'⟩
    refine ⟨mem_univ _, ?_⟩
    rintro (h | h)
    · exact proj_notMem_axes hsq.1 hsq.2.1 h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (proj_mem_diagonal hsq.1 hsq.2.1 hj).elim hsq.2.2.1 hsq.2.2.2

/-- Every point off the curves is in the image of one of the pieces. -/
theorem exists_piece {q : AngleTorus}
    (hq : q ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) :
    ∃ z, proj z = q ∧ (z ∈ upperTriangle ∨ z ∈ middleBand ∨ z ∈ lowerTriangle) := by
  have rep : ∀ u : Circle, u ≠ 1 → ∃ x ∈ Ioo (0 : ℝ) (2 * π), u = Circle.exp x := fun u hu => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    have e : Circle.exp x = Circle.exp (toIcoMod Real.two_pi_pos 0 x) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq]
    have hm : toIcoMod Real.two_pi_pos 0 x ∈ Ico (0 : ℝ) (2 * π) := by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    exact ⟨_, ⟨hm.1.lt_of_ne' fun h => hu (by rw [e, h, Circle.exp_zero]), hm.2⟩, e⟩
  obtain ⟨x, hx, hx'⟩ := rep q.1 fun h =>
    hq (Or.inl (Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), q.2, Prod.ext h.symm rfl⟩)))
  obtain ⟨y, hy, hy'⟩ := rep q.2 fun h =>
    hq (Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), q.1, Prod.ext rfl h.symm⟩)))
  refine ⟨⟨x, y⟩, Prod.ext hx'.symm hy'.symm, ?_⟩
  have hoff : ∀ d : ℝ, Circle.exp d = Circle.exp (x + π) → y ≠ d := fun d hd h => by
    refine hq (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q.1, Prod.ext rfl ?_⟩))
    change q.1 * Circle.exp π = q.2
    rw [hx', ← Circle.exp_add, ← hd, hy', h]
  have h1 := hoff (x + π) rfl
  have h2 := hoff (x - π) (by
    rw [show x + π = x - π + 2 * π by ring, Circle.periodic_exp (x - π)])
  rcases lt_or_gt_of_ne h1 with h | h
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · exact Or.inr (Or.inr ⟨hx.2, hy.1, by change y + π < x; linarith⟩)
    · exact Or.inr (Or.inl ⟨hx.1, hx.2, hy.1, hy.2, h, by change x < y + π; linarith⟩)
  · exact Or.inl ⟨hx.1, hy.2, h⟩

/-- A crossing chart at the crossing of the vertical arc with the diagonal circle. -/
theorem exists_crossingChart : ∃ c,
    Manifold3.IsCrossingChart univ diagonalTorus.alphaSet diagonalTorus.betaSet
      (AngleTorus.mk 1 (Circle.exp π)) c ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Subtype.val (c.symm z) = proj ⟨z.im / 2, π + (z.re + z.im) / 2⟩ := by
  let L : ℂ ≃ₜ ℂ :=
    { toFun := fun w => ⟨2 * (w.im - w.re), 2 * w.re⟩
      invFun := fun z => ⟨z.im / 2, (z.re + z.im) / 2⟩
      left_inv := fun w => by
        apply Complex.ext <;> simp
        ring
      right_inv := fun z => by apply Complex.ext <;> simp <;> ring
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop)) }
  let p : AngleTorus := AngleTorus.mk 1 (Circle.exp π)
  let Ψ : OpenPartialHomeomorph AngleTorus ℂ :=
    ((AngleTorus.chart p).transHomeomorph L).trans
      (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball)
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |z.im / 2| < 1 / 2 ∧ |(z.re + z.im) / 2| < 1 := fun z hz => by
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hn)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hn)
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hsymm : ∀ z : ℂ, Ψ.symm z = proj ⟨z.im / 2, π + (z.re + z.im) / 2⟩ := fun z => by
    change (AngleTorus.chart p).symm (L.symm z) = _
    rw [chart_symm_apply]
    change AngleTorus.mk (1 * Circle.exp (z.im / 2)) (Circle.exp π * Circle.exp ((z.re + z.im) / 2))
      = _
    rw [one_mul, ← Circle.exp_add]
    rfl
  refine ⟨(Homeomorph.Set.univ _).toOpenPartialHomeomorph.trans Ψ, ⟨?_, ?_, fun z hz => ?_⟩,
    fun z _ => hsymm z⟩
  · ext z
    refine Iff.trans (and_iff_left (mem_univ _)) ?_
    have ht : ∀ w, w ∈ Ψ.target ↔
        w ∈ Metric.ball (0 : ℂ) 1 ∧ L.symm w ∈ (AngleTorus.chart p).target := fun w => Iff.rfl
    refine ⟨fun h => ((ht z).1 h).1, fun hz => (ht z).2 ⟨hz, ?_⟩⟩
    obtain ⟨h1, h2⟩ := hsmall z hz
    have := Real.pi_gt_three
    rw [abs_lt] at h1 h2
    exact ⟨⟨by change -π < z.im / 2; linarith, by change z.im / 2 < π; linarith⟩,
      ⟨by change -π < (z.re + z.im) / 2; linarith, by change (z.re + z.im) / 2 < π; linarith⟩⟩
  · change Ψ.symm 0 = p
    rw [hsymm]
    simp [proj, p]
  · change (Ψ.symm z ∈ _ ↔ _) ∧ (Ψ.symm z ∈ _ ↔ _)
    rw [hsymm]
    obtain ⟨h1, h2⟩ := hsmall z hz
    have := Real.pi_gt_three
    rw [abs_lt] at h1 h2
    set a := z.im / 2 with ha
    set b := (z.re + z.im) / 2 with hb
    have key : ∀ d : ℝ, -3 < d → d < 3 → Circle.exp d = 1 → d = 0 := fun d hd1 hd2 h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      rcases turns hm (by linarith) (by linarith) with h' | h'
      · exact h'
      · linarith
    have hne : Circle.exp (π + b) ≠ 1 := fun h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      rcases turns (d := π + b - 2 * π) (m := m - 1) (by push_cast; linarith) (by linarith)
        (by linarith) with h' | h' <;> linarith
    constructor
    · constructor
      · rintro ((h | h) | h)
        · exact absurd (congrArg Prod.snd h) hne
        · obtain ⟨i, -⟩ := mem_iUnion.1 h
          exact i.elim0
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          fin_cases i
          · exact absurd ((Set.ext_iff.1 (range_horizontal 1) _).1 hi) hne
          · have := key a (by linarith) (by linarith) ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
            linarith
      · intro h
        refine Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), Circle.exp (π + b), Prod.ext ?_ rfl⟩)
        change (1 : Circle) = Circle.exp a
        rw [ha, h, zero_div, Circle.exp_zero]
    · constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        have hj' : Circle.exp (π + b) = Circle.exp a * Circle.exp π :=
          (Set.ext_iff.1 range_diagonal _).1 hj
        rw [Circle.exp_add, mul_comm (Circle.exp a)] at hj'
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel hj')
        have := key (b - a) (by linarith) (by linarith) (by
          rw [Circle.exp_sub, mul_left_cancel hj', div_self'])
        linarith
      · intro h
        refine mem_iUnion.2 ⟨(0 : Fin 1), Circle.exp a, Prod.ext rfl ?_⟩
        change Circle.exp a * Circle.exp π = Circle.exp (π + b)
        rw [← Circle.exp_add]
        congr 1
        linarith

/-- A periodic domain of the diagonal diagram has opposite values on the two triangles and
vanishes on the band. -/
theorem diagonalTorus_periodic {n : AngleTorus → ℤ} (hn : diagonalTorus.IsPeriodicDomain n) :
    ∃ a : ℤ, (∀ z ∈ upperTriangle, n (proj z) = a) ∧ (∀ z ∈ middleBand, n (proj z) = 0) ∧
      ∀ z ∈ lowerTriangle, n (proj z) = -a := by
  have hπ := Real.pi_gt_three
  have hconst : ∀ T, (T = upperTriangle ∨ T = middleBand ∨ T = lowerTriangle) →
      ∀ z ∈ T, ∀ w ∈ T, n (proj z) = n (proj w) := by
    intro T hT z hz w hw
    obtain ⟨hc, hsub⟩ := pieces_spec hT
    exact hn.1 _ (hsub ⟨w, hw, rfl⟩) _ ((hc.isPreconnected.image proj
      continuous_proj.continuousOn).subset_connectedComponentIn ⟨w, hw, rfl⟩ hsub ⟨z, hz, rfl⟩)
  let z1 : ℂ := ⟨1 / 8, π + 1 / 4⟩
  let z2 : ℂ := ⟨1 / 8, π⟩
  let z3 : ℂ := ⟨2 * π - 1 / 8, π - 1 / 4⟩
  let z4 : ℂ := ⟨2 * π - 1 / 8, π⟩
  have hz1 : z1 ∈ upperTriangle :=
    ⟨by norm_num [z1], by simp only [z1]; linarith, by simp only [z1]; linarith⟩
  have hz2 : z2 ∈ middleBand := ⟨by norm_num [z2], by simp only [z2]; linarith,
    by simp only [z2]; linarith, by simp only [z2]; linarith, by simp only [z2]; linarith,
    by simp only [z2]; linarith⟩
  have hz3 : z3 ∈ lowerTriangle :=
    ⟨by simp only [z3]; linarith, by simp only [z3]; linarith, by simp only [z3]; linarith⟩
  have hz4 : z4 ∈ middleBand := ⟨by simp only [z4]; linarith, by simp only [z4]; linarith,
    by simp only [z4]; linarith, by simp only [z4]; linarith, by simp only [z4]; linarith,
    by simp only [z4]; linarith⟩
  have hbase : ∀ z ∈ middleBand, n (proj z) = 0 := by
    intro z hz
    let w : ℂ := rotation.symm (((1 / 4 : ℝ)) : ℂ)
    have hw : w = ⟨√2 / 8, √2 / 8⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        ring
    have hs : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have hs' : 0 < √2 := Real.sqrt_pos.2 two_pos
    have hwm : w ∈ middleBand := by
      rw [hw]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
    rw [hconst _ (Or.inr (Or.inl rfl)) z hz w hwm]
    refine hn.2.1 _ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    change AngleTorus.mk ((1 : Circle) * Circle.exp w.re) ((1 : Circle) * Circle.exp w.im) = _
    rw [one_mul, one_mul]
    rfl
  obtain ⟨c, hc, hval⟩ := exists_crossingChart
  have hp : AngleTorus.mk 1 (Circle.exp π) ∈ diagonalTorus.alphaSet ∩ diagonalTorus.betaSet :=
    ⟨Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), Circle.exp π, rfl⟩),
      mem_iUnion.2 ⟨(0 : Fin 1), 1, Prod.ext rfl (one_mul _)⟩⟩
  let w : ZMod 4 → ℂ := ![⟨1 / 4, 1 / 4⟩, ⟨-(1 / 4), 1 / 4⟩, ⟨-(1 / 4), -(1 / 4)⟩, ⟨1 / 4, -(1 / 4)⟩]
  have hwn : ∀ j, ‖w j‖ < 1 := fun j => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    fin_cases j <;> norm_num [w]
  let q : ZMod 4 → AngleTorus := fun j => proj ⟨(w j).im / 2, π + ((w j).re + (w j).im) / 2⟩
  have hsum := hn.2.2 _ hp c hc q fun j =>
    ⟨w j, ⟨hwn j, by fin_cases j <;> simp [w, ZMod.val, pow_succ],
      by fin_cases j <;> simp [w, ZMod.val, pow_succ]⟩,
      hval _ (mem_ball_zero_iff.2 (hwn j))⟩
  have hshift : ∀ x y : ℝ, proj ⟨x, y⟩ = proj ⟨x + 2 * π, y⟩ := fun x y => by
    simp [proj, Circle.periodic_exp x]
  have e0 : q 0 = proj z1 := by
    change proj _ = proj _
    congr 1; apply Complex.ext <;> simp [w, z1]
    ring
  have e1 : q 1 = proj z2 := by
    change proj _ = proj _
    congr 1; apply Complex.ext <;> simp [w, z2]
    ring
  have e2 : q 2 = proj z3 := by
    change proj _ = proj _
    rw [hshift]
    congr 1; apply Complex.ext <;> simp [w, z3] <;> ring
  have e3 : q 3 = proj z4 := by
    change proj _ = proj _
    rw [hshift]
    congr 1; apply Complex.ext <;> simp [w, z4]
    ring
  have hs : n (q 0) - n (q 1) + n (q 2) - n (q 3) = 0 := by
    rw [← hsum]
    change _ = (∑ j : Fin 4, _)
    simp [Fin.sum_univ_four, ZMod.val, pow_succ, ← sub_eq_add_neg]
    rfl
  rw [e0, e1, e2, e3, hbase z2 hz2, hbase z4 hz4] at hs
  refine ⟨n (proj z1), fun z hz => hconst _ (Or.inl rfl) z hz z1 hz1, hbase, fun z hz => ?_⟩
  rw [hconst _ (Or.inr (Or.inr rfl)) z hz z3 hz3]
  linarith

/-- The triangle and the rest of the square are open. -/
theorem isOpen_pieces : IsOpen upperTriangle ∧ IsOpen (middleBand ∪ lowerTriangle) := by
  have hr := Complex.continuous_re
  have hi := Complex.continuous_im
  simp only [upperTriangle, middleBand, lowerTriangle, Set.ofPred_and]
  refine ⟨?_, IsOpen.union ?_ ?_⟩ <;>
    (repeat' apply IsOpen.inter) <;> exact isOpen_lt (by fun_prop) (by fun_prop)

/-- The triangle does not meet the rest of the square on the torus. -/
theorem disjoint_pieces :
    Disjoint (proj '' upperTriangle) (proj '' (middleBand ∪ lowerTriangle)) := by
  have hπ := Real.pi_gt_three
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have hzb : z.re ∈ Ioo 0 (2 * π) ∧ z.im ∈ Ioo 0 (2 * π) :=
    ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩, ⟨by linarith [hz.1, hz.2.2], hz.2.1⟩⟩
  have hwb : w.re ∈ Ioo 0 (2 * π) ∧ w.im ∈ Ioo 0 (2 * π) ∧ w.im < w.re + π := by
    rcases hw with ⟨h1, h2, h3, h4, h5, -⟩ | ⟨h1, h2, h3⟩
    · exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    · exact ⟨⟨by linarith, h1⟩, ⟨h2, by linarith⟩, by linarith⟩
  have key : ∀ x ∈ Ioo 0 (2 * π), ∀ y ∈ Ioo 0 (2 * π), Circle.exp x = Circle.exp y → x = y := by
    intro x hx y hy h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h0 : (m : ℝ) < 1 := by nlinarith [hx.2, hy.1, Real.pi_pos]
    have h1 : (-1 : ℝ) < m := by nlinarith [hx.1, hy.2, Real.pi_pos]
    have : m < 1 := by exact_mod_cast h0
    have : -1 < m := by exact_mod_cast h1
    obtain rfl : m = 0 := by omega
    simpa using hm
  have e1 := key _ hwb.1 _ hzb.1 (congrArg Prod.fst e)
  have e2 := key _ hwb.2.1 _ hzb.2 (congrArg Prod.snd e)
  linarith [hz.2.2, hwb.2.2]

/-- The region of a point of the triangle is in the triangle, and that of a point of the rest of
the square is in the rest. -/
theorem connectedComponentIn_subset_pieces (x : diagonalTorus.Surface) :
    let S := univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)
    (x ∈ proj '' upperTriangle → connectedComponentIn S x ⊆ proj '' upperTriangle) ∧
      (x ∈ proj '' (middleBand ∪ lowerTriangle) →
        connectedComponentIn S x ⊆ proj '' (middleBand ∪ lowerTriangle)) := by
  intro S
  have hcov : S ⊆ proj '' upperTriangle ∪ proj '' (middleBand ∪ lowerTriangle) := fun q hq => by
    obtain ⟨z, rfl, h | h | h⟩ := exists_piece hq.2
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨z, Or.inl h, rfl⟩
    · exact Or.inr ⟨z, Or.inr h, rfl⟩
  by_cases hx : x ∈ S
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact ⟨fun _ => empty_subset _, fun _ => empty_subset _⟩
  rcases isPreconnected_connectedComponentIn.subset_or_subset (isOpenMap_proj _ isOpen_pieces.1)
    (isOpenMap_proj _ isOpen_pieces.2) disjoint_pieces
    ((connectedComponentIn_subset S x).trans hcov) with h | h
  · exact ⟨fun _ => h, fun hx' =>
      absurd hx' (Set.disjoint_left.1 disjoint_pieces (h (mem_connectedComponentIn hx)))⟩
  · exact ⟨fun hx' =>
      absurd (h (mem_connectedComponentIn hx)) (Set.disjoint_left.1 disjoint_pieces hx'), fun _ => h⟩

/-- The direction of the basepoint is in the band. -/
theorem baseRay_subset_band : diagonalTorus.baseRay ⊆ proj '' (middleBand ∪ lowerTriangle) := by
  rintro _ ⟨t, ht, rfl⟩
  have hπ := Real.pi_gt_three
  refine ⟨rotation.symm (t : ℂ), Or.inl ?_, ?_⟩
  · have hw : rotation.symm (t : ℂ) = ⟨t * (√2 / 2), t * (√2 / 2)⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        ring
    have hs : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have h1 : 0 < t * (√2 / 2) := mul_pos ht.1 (div_pos (Real.sqrt_pos.2 two_pos) two_pos)
    have h2 : t * (√2 / 2) < 1 := by nlinarith [ht.1, ht.2]
    rw [hw]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  · change proj _ = AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _)
    rw [one_mul, one_mul]
    rfl

open Classical in
/-- The function that is one on the upper triangle alone is constant on the regions and vanishes
at the basepoint, but it is no periodic domain. -/
theorem exists_triangle_function : ∃ n : AngleTorus → ℤ,
    (∀ x ∈ univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet),
      ∀ y ∈ connectedComponentIn (univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)) x,
        n y = n x) ∧
    (∀ y ∈ diagonalTorus.baseRay, n y = 0) ∧ ¬ diagonalTorus.IsPeriodicDomain n := by
  have hπ := Real.pi_gt_three
  let A : Set AngleTorus := proj '' upperTriangle
  let n : AngleTorus → ℤ := fun q => if q ∈ A then 1 else 0
  have hdisj := disjoint_pieces
  refine ⟨n, fun x hx y hy => ?_, ?_, fun hn => ?_⟩
  · obtain ⟨h1, h2⟩ := connectedComponentIn_subset_pieces x
    by_cases hA : x ∈ A
    · exact (if_pos (show y ∈ A from h1 hA hy)).trans (if_pos hA).symm
    · have hxB : x ∈ proj '' (middleBand ∪ lowerTriangle) := by
        obtain ⟨z, rfl, h | h | h⟩ := exists_piece hx.2
        · exact absurd ⟨z, h, rfl⟩ hA
        · exact ⟨z, Or.inl h, rfl⟩
        · exact ⟨z, Or.inr h, rfl⟩
      exact (if_neg (Set.disjoint_right.1 hdisj (h2 hxB hy))).trans (if_neg hA).symm
  · exact fun y hy => if_neg (Set.disjoint_right.1 hdisj (baseRay_subset_band hy))
  · obtain ⟨a, ha, -, ha'⟩ := diagonalTorus_periodic hn
    have h1 : n (proj ⟨1 / 8, π + 1 / 4⟩) = 1 := if_pos ⟨_, ⟨by norm_num, by simp only; linarith,
      by simp only; linarith⟩, rfl⟩
    have h3 : (⟨2 * π - 1 / 8, π - 1 / 4⟩ : ℂ) ∈ lowerTriangle :=
      ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    have h0 : n (proj ⟨2 * π - 1 / 8, π - 1 / 4⟩) = 0 :=
      if_neg (Set.disjoint_right.1 hdisj ⟨_, Or.inr h3, rfl⟩)
    have := ha _ (show (⟨1 / 8, π + 1 / 4⟩ : ℂ) ∈ upperTriangle from
      ⟨by norm_num, by simp only; linarith, by simp only; linarith⟩)
    have := ha' _ h3
    omega

/-- The diagonal diagram is admissible: a periodic domain has both signs. -/
theorem diagonalTorus_admissible : diagonalTorus.IsAdmissible := by
  intro n hn hpos q hq
  obtain ⟨a, ha, hb, hc⟩ := diagonalTorus_periodic hn
  have hπ := Real.pi_gt_three
  have h1 : (⟨1 / 8, π + 1 / 4⟩ : ℂ) ∈ upperTriangle :=
    ⟨by norm_num, by simp only; linarith, by simp only; linarith⟩
  have h3 : (⟨2 * π - 1 / 8, π - 1 / 4⟩ : ℂ) ∈ lowerTriangle :=
    ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  have e1 := hpos _ ((pieces_spec (Or.inl rfl)).2 ⟨_, h1, rfl⟩).2
  have e3 := hpos _ ((pieces_spec (Or.inr (Or.inr rfl))).2 ⟨_, h3, rfl⟩).2
  rw [ha _ h1] at e1
  rw [hc _ h3] at e3
  obtain rfl : a = 0 := by omega
  obtain ⟨z, rfl, h | h | h⟩ := exists_piece hq
  · exact ha z h
  · exact hb z h
  · simpa using hc z h

end BorderedFloer.AnalyticDiagramTest
