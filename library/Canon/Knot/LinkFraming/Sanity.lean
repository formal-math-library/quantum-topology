/-
Tests for framings of a link as classes of parallels.
-/
import Canon.Knot.LinkFraming
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TorusLoopLift
import Canon.Lemmas.Knot.SphereTubeParallel
import Canon.Lemmas.Knot.GreatCircleTubes

/-!
# Tests for framings of a link

For a tube `T` around a link, the curves `t ↦ T i (t, z e^{ipt})` with `‖z‖ = 1` on the `i`-th
boundary torus are parallels of the `i`-th component, the meridian, the component itself and the
reversed parallel are not, and every parallel is homotopic on the torus to exactly one of the
curves `t ↦ T i (t, e^{ipt})`.  Hence the framings of a link with `n` components correspond to
the families of `n` integers.  The last tests are about the great circle of the 3-sphere.
-/

namespace Knot.Tube

open scoped Manifold ContDiff Real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Examples of parallels: a knot `t ↦ T i (t, z e^{ipt})` with `‖z‖ = 1`, which runs once along
the `i`-th component on the boundary torus while it turns `p` times around it, is a parallel of
the component.  The isotopy shrinks the radius to zero. -/
theorem isParallel_of_apply_eq (T : Tube L) (i : Fin n) (p : ℤ) {z : ℂ} (hz : ‖z‖ = 1)
    {c : Link (𝓡 3) M 1}
    (hc : ∀ t, c 0 t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) :
    Framing.IsParallel T i c :=
  ⟨T.carrier_subset_boundaryTorus_of_apply_eq i p hz hc, T.exists_isotopy_of_apply_eq i p hz hc⟩

/-- The parallel `t ↦ T i (t, 1)` of a tube is a parallel of the component. -/
theorem isParallel_parallel (T : Tube L) (i : Fin n) : Framing.IsParallel T i (T.parallel i) :=
  T.isParallel_of_apply_eq i 0 (z := 1) (by simp) fun t => by
    show T i (t, 1) = _
    simp

/-- A parallel runs once along the component: if the parallel is `t ↦ T i (θ t, w t)` for a
continuous real function `θ`, then `θ` advances by `2π` over one period. -/
theorem Framing.IsParallel.angle_increment {T : Tube L} {i : Fin n} {c : Link (𝓡 3) M 1}
    (hc : Framing.IsParallel T i c) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, ∃ w, c 0 t = T i (θ t, w)) : θ (2 * π) - θ 0 = 2 * π := by
  obtain ⟨-, F, hF, hF0, hF1, hmem⟩ := hc
  set cl : ℝ → ℝ := fun s => max 0 (min 1 s) with hcl
  have hcl01 : ∀ s, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl0 : cl 0 = 0 := by simp [hcl]
  have hcl1 : cl 1 = 1 := by simp [hcl]
  have key := T.angle_increment_eq i (H := fun p => F (cl p.1) 0 p.2)
    (hF.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd))
    (fun s t => (F (cl s)).periodic 0 t)
    (fun p => by
      obtain ⟨q, -, hq⟩ := hmem (cl p.1) (hcl01 _)
        (Set.mem_iUnion.2 ⟨0, Set.mem_range_self p.2⟩)
      exact ⟨q, hq⟩)
    hθ continuous_id
    (fun t => by
      obtain ⟨w, hw⟩ := h t
      exact ⟨w, by simp only [hcl0, hF0, hw]⟩)
    (fun t => ⟨0, by simp only [hcl1, hF1, Link.component_apply, id, T.core]⟩)
  simpa using key

/-- The meridian of a tube is not a parallel: it does not run along the component. -/
theorem not_isParallel_meridian (T : Tube L) (i : Fin n) :
    ¬ Framing.IsParallel T i (T.meridian i) := by
  intro h
  have h1 : (0 : ℝ) - 0 = 2 * π :=
    h.angle_increment (θ := fun _ => 0) continuous_const fun t => ⟨_, rfl⟩
  have := Real.pi_pos
  linarith

/-- The reversed parallel of a tube is not a parallel: it runs along the component in the
opposite direction. -/
theorem not_isParallel_reverse_parallel (T : Tube L) (i : Fin n) :
    ¬ Framing.IsParallel T i (T.parallel i).reverse := by
  intro h
  have h1 := h.angle_increment (θ := fun t => -t) continuous_neg fun t => ⟨1, rfl⟩
  have := Real.pi_pos
  linarith

/-- The component itself is not one of its parallels: it does not lie on the boundary torus. -/
theorem not_isParallel_component (T : Tube L) (i : Fin n) :
    ¬ Framing.IsParallel T i (L.component i) := by
  rintro ⟨h, -⟩
  exact T.notMem_range_of_mem_boundaryTorus i
    (h (Set.mem_iUnion.2 ⟨0, Set.mem_range_self 0⟩)) ⟨0, rfl⟩

/-- A closed curve on the boundary torus is homotopic to itself within the torus. -/
theorem homotopicOnTorus_refl (T : Tube L) (i : Fin n) {c : Link (𝓡 3) M 1}
    (hc : c.carrier ⊆ T.boundaryTorus i) : Framing.HomotopicOnTorus T i c c :=
  ⟨fun p => c 0 p.2, (c.contMDiff 0).continuous.comp continuous_snd, fun _ t => c.periodic 0 t,
    fun _ t => hc (Set.mem_iUnion.2 ⟨0, Set.mem_range_self t⟩), fun _ => rfl, fun _ => rfl⟩

/-- Homotopy within the boundary torus is symmetric. -/
theorem Framing.HomotopicOnTorus.symm {T : Tube L} {i : Fin n} {c c' : Link (𝓡 3) M 1}
    (h : Framing.HomotopicOnTorus T i c c') : Framing.HomotopicOnTorus T i c' c := by
  obtain ⟨H, hH, hper, hmem, h0, h1⟩ := h
  exact ⟨fun p => H (1 - p.1, p.2),
    hH.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd),
    fun s t => hper (1 - s) t, fun s t => hmem (1 - s) t, fun t => by simpa using h1 t,
    fun t => by simpa using h0 t⟩

/-- Homotopy within the boundary torus is transitive. -/
theorem Framing.HomotopicOnTorus.trans {T : Tube L} {i : Fin n} {c c' c'' : Link (𝓡 3) M 1}
    (h : Framing.HomotopicOnTorus T i c c') (h' : Framing.HomotopicOnTorus T i c' c'') :
    Framing.HomotopicOnTorus T i c c'' := by
  obtain ⟨H, hH, hper, hmem, h0, h1⟩ := h
  obtain ⟨H', hH', hper', hmem', h0', h1'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2),
    ?_, fun s t => ?_, fun s t => ?_, fun t => ?_, fun t => ?_⟩
  · refine Continuous.if_le
      (hH.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (hH'.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_snd)) continuous_fst continuous_const fun p hp => ?_
    have e : (2 : ℝ) * p.1 = 1 := by rw [hp]; norm_num
    rw [e, h1, sub_self, h0']
  · by_cases h : s ≤ 1 / 2
    · simp only [h, if_true]
      exact hper _ t
    · simp only [h, if_false]
      exact hper' _ t
  · by_cases h : s ≤ 1 / 2
    · simp only [h, if_true]
      exact hmem _ t
    · simp only [h, if_false]
      exact hmem' _ t
  · have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h, if_true, mul_zero]
    exact h0 t
  · have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h, if_false, mul_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    exact h1' t

/-- Two parallels have the same class exactly when they are homotopic within the boundary torus:
the relation is an equivalence relation on the parallels, so the quotient identifies no more. -/
theorem Framing.ParallelClass.mk_eq_mk_iff {T : Tube L} {i : Fin n} {c c' : Link (𝓡 3) M 1}
    (hc : Framing.IsParallel T i c) (hc' : Framing.IsParallel T i c') :
    Framing.ParallelClass.mk c hc = Framing.ParallelClass.mk c' hc' ↔
      Framing.HomotopicOnTorus T i c c' := by
  refine Quot.eq.trans (Equivalence.eqvGen_iff (r := fun c c' :
    {c : Link (𝓡 3) M 1 // Framing.IsParallel T i c} => Framing.HomotopicOnTorus T i c.1 c'.1)
    ⟨fun c => ?_, fun h => ?_, fun h h' => ?_⟩)
  · exact T.homotopicOnTorus_refl i c.2.1
  · exact h.symm
  · exact h.trans h'

/-- Every class of parallels is the class of a parallel. -/
theorem Framing.ParallelClass.exists_eq_mk {T : Tube L} {i : Fin n}
    (x : Framing.ParallelClass T i) :
    ∃ (c : Link (𝓡 3) M 1) (hc : Framing.IsParallel T i c), x = Framing.ParallelClass.mk c hc := by
  obtain ⟨c, hc⟩ := Quot.exists_rep x
  exact ⟨c.1, c.2, hc.symm⟩

/-- The curves `t ↦ T i (t, z e^{ipt})` and `t ↦ T i (t, z' e^{iqt})` that are homotopic within
the boundary torus turn the same number of times around the component. -/
theorem eq_of_homotopicOnTorus (T : Tube L) (i : Fin n) {p q : ℤ} {z z' : ℂ} (hz : ‖z‖ = 1)
    (hz' : ‖z'‖ = 1) {c c' : Link (𝓡 3) M 1}
    (hc : ∀ t, c 0 t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)))
    (hc' : ∀ t, c' 0 t = T i (t, z' * Complex.exp (((q : ℝ) * t : ℝ) * Complex.I)))
    (h : Framing.HomotopicOnTorus T i c c') : p = q := by
  obtain ⟨H, hH, hper, hmem, h0, h1⟩ := h
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hz0' : z' ≠ 0 := by
    rintro rfl
    simp at hz'
  have key := T.disc_increment_eq i hH hper
    (fun x => T.boundaryTorus_subset_range i (hmem x.1 x.2))
    (fun x => T.notMem_range_of_mem_boundaryTorus i (hmem x.1 x.2))
    (ℓ₀ := fun t => Complex.log z + (((p : ℝ) * t : ℝ) : ℂ) * Complex.I)
    (ℓ₁ := fun t => Complex.log z' + (((q : ℝ) * t : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by fun_prop)
    (fun t => ⟨t, by rw [h0, hc, Complex.exp_add, Complex.exp_log hz0]⟩)
    (fun t => ⟨t, by rw [h1, hc', Complex.exp_add, Complex.exp_log hz0']⟩)
  have h2 : (((p : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
      (((q : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast at key ⊢
    linear_combination key
  have h3 : (p : ℝ) * (2 * π) = (q : ℝ) * (2 * π) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h3

/-- Every parallel is homotopic within the boundary torus to one of the standard curves
`t ↦ T i (t, e^{ipt})`. -/
theorem Framing.IsParallel.exists_homotopicOnTorus {T : Tube L} {i : Fin n} {c : Link (𝓡 3) M 1}
    (hc : Framing.IsParallel T i c) :
    ∃ p : ℤ, ∀ c' : Link (𝓡 3) M 1,
      (∀ t, c' 0 t = T i (t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) →
        Framing.HomotopicOnTorus T i c c' := by
  obtain ⟨θ, φ, a, b, hθ, hφ, hcθ, ha, hb⟩ := T.exists_lift_of_mem_boundaryTorus i (c := c 0)
    (c.contMDiff 0).continuous (c.periodic 0)
    (fun t => hc.1 (Set.mem_iUnion.2 ⟨0, Set.mem_range_self t⟩))
  have hinc := hc.angle_increment hθ (fun t => ⟨_, hcθ t⟩)
  have ha1 : a = 1 := by
    have h0 := ha 0
    rw [zero_add] at h0
    have h2 : (a : ℝ) * (2 * π) = 1 * (2 * π) := by linarith
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h2
  subst ha1
  obtain ⟨H, hH, hper, hmem, h0, h1⟩ := T.exists_homotopy_of_lift i hθ hφ ha hb
  exact ⟨b, fun c' hc' => ⟨H, hH, hper, hmem, fun t => by rw [h0, hcθ], fun t => by
    rw [h1, hc']
    simp⟩⟩

/-- The classes of parallels are numbered by the integers: every parallel is homotopic within
the boundary torus to the standard curves `t ↦ T i (t, e^{ipt})` for exactly one integer `p`,
the number of times that the parallel turns around the component. -/
theorem Framing.IsParallel.existsUnique_homotopicOnTorus {T : Tube L} {i : Fin n}
    {c : Link (𝓡 3) M 1}
    (hc : Framing.IsParallel T i c) :
    ∃! p : ℤ, ∀ c' : Link (𝓡 3) M 1,
      (∀ t, c' 0 t = T i (t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) →
        Framing.HomotopicOnTorus T i c c' := by
  obtain ⟨p, hp⟩ := hc.exists_homotopicOnTorus
  refine ⟨p, hp, fun q hq => ?_⟩
  have e1 : ∀ (r : ℤ) (t : ℝ), T.longKnot i r 1 0 t =
      T i (t, Complex.exp (((r : ℝ) * t : ℝ) * Complex.I)) := fun r t => by
    rw [longKnot_apply, one_mul]
  have h3 : Framing.HomotopicOnTorus T i (T.longKnot i q 1) (T.longKnot i p 1) :=
    (hq _ (e1 q)).symm.trans (hp _ (e1 p))
  exact T.eq_of_homotopicOnTorus i (z := 1) (z' := 1) (by simp) (by simp)
    (fun t => longKnot_apply ..) (fun t => longKnot_apply ..) h3

/-- The standard curves `t ↦ T i (t, z e^{ipt})` and `t ↦ T i (t, z' e^{iqt})` with
`‖z‖ = ‖z'‖ = 1` on the boundary torus are homotopic within the torus exactly when `p = q`:
the class of a parallel does not change when the parallel is rotated around the component, and
it changes when a full twist is added. -/
theorem homotopicOnTorus_iff (T : Tube L) (i : Fin n) {p q : ℤ} {z z' : ℂ} (hz : ‖z‖ = 1)
    (hz' : ‖z'‖ = 1) {c c' : Link (𝓡 3) M 1}
    (hc : ∀ t, c 0 t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)))
    (hc' : ∀ t, c' 0 t = T i (t, z' * Complex.exp (((q : ℝ) * t : ℝ) * Complex.I))) :
    Framing.HomotopicOnTorus T i c c' ↔ p = q := by
  refine ⟨T.eq_of_homotopicOnTorus i hz hz' hc hc', ?_⟩
  rintro rfl
  have e1 : ∀ (r : ℤ) (t : ℝ), T.longKnot i r 1 0 t =
      T i (t, Complex.exp (((r : ℝ) * t : ℝ) * Complex.I)) := fun r t => by
    rw [longKnot_apply, one_mul]
  have hcP := T.isParallel_of_apply_eq i p hz hc
  have hcP' := T.isParallel_of_apply_eq i p hz' hc'
  obtain ⟨p₁, hp₁⟩ := hcP.exists_homotopicOnTorus
  obtain ⟨p₂, hp₂⟩ := hcP'.exists_homotopicOnTorus
  have h1 := hp₁ _ (e1 p₁)
  have h2 := hp₂ _ (e1 p₂)
  have e3 : p = p₁ := T.eq_of_homotopicOnTorus i (z' := 1) hz (by simp) hc
    (fun t => longKnot_apply ..) h1
  have e4 : p = p₂ := T.eq_of_homotopicOnTorus i (z' := 1) hz' (by simp) hc'
    (fun t => longKnot_apply ..) h2
  rw [← e3] at h1
  rw [← e4] at h2
  exact h1.trans h2.symm

/-- The framings of a link with `n` components correspond to the families of `n` integers: there
is a bijection under which the class selected for the `i`-th component is the class of the
standard curves `t ↦ T i (t, e^{ipt})` with `p` the `i`-th integer. -/
theorem exists_equiv_int (T : Tube L) :
    ∃ e : T.Framing ≃ (Fin n → ℤ), ∀ (φ : T.Framing) (i : Fin n) (c : Link (𝓡 3) M 1)
      (hc : Framing.IsParallel T i c),
      (∀ t, c 0 t = T i (t, Complex.exp ((((e φ i : ℤ) : ℝ) * t : ℝ) * Complex.I))) →
        φ i = Framing.ParallelClass.mk c hc := by
  have hpar : ∀ (i : Fin n) (r : ℤ), Framing.IsParallel T i (T.longKnot i r 1) := fun i r =>
    T.isParallel_of_apply_eq i r (z := 1) (by simp) fun t => longKnot_apply ..
  have e1 : ∀ (i : Fin n) (r : ℤ) (t : ℝ), T.longKnot i r 1 0 t =
      T i (t, Complex.exp (((r : ℝ) * t : ℝ) * Complex.I)) := fun i r t => by
    rw [longKnot_apply, one_mul]
  let g : (Fin n → ℤ) → T.Framing := fun k i => Framing.ParallelClass.mk _ (hpar i (k i))
  have hinj : Function.Injective g := by
    intro k k' h
    funext i
    have h1 : Framing.HomotopicOnTorus T i (T.longKnot i (k i) 1) (T.longKnot i (k' i) 1) :=
      (Framing.ParallelClass.mk_eq_mk_iff (hpar i (k i)) (hpar i (k' i))).1 (congrFun h i)
    exact T.eq_of_homotopicOnTorus i (z := 1) (z' := 1) (by simp) (by simp)
      (fun t => longKnot_apply ..) (fun t => longKnot_apply ..) h1
  have hsurj : Function.Surjective g := by
    intro φ
    have h : ∀ i, ∃ p : ℤ, φ i = Framing.ParallelClass.mk _ (hpar i p) := by
      intro i
      obtain ⟨c, hc, hφ⟩ := Framing.ParallelClass.exists_eq_mk (φ i)
      obtain ⟨p, hp⟩ := hc.exists_homotopicOnTorus
      exact ⟨p, hφ.trans ((Framing.ParallelClass.mk_eq_mk_iff hc (hpar i p)).2 (hp _ (e1 i p)))⟩
    choose k hk using h
    exact ⟨k, funext fun i => (hk i).symm⟩
  refine ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).symm, fun φ i c hc hct => ?_⟩
  have h1 : g ((Equiv.ofBijective g ⟨hinj, hsurj⟩).symm φ) = φ :=
    (Equiv.ofBijective g ⟨hinj, hsurj⟩).apply_symm_apply φ
  have h2 : c = T.longKnot i ((Equiv.ofBijective g ⟨hinj, hsurj⟩).symm φ i) 1 := by
    ext j t
    rw [Subsingleton.elim j 0, hct, e1]
  subst h2
  exact (congrFun h1 i).symm

end Knot.Tube

namespace Knot.SphereTube

open scoped Manifold

/-- In the 3-sphere, the parallels of the twisted tubes of the great circle are parallels of the
great circle with respect to the standard tube: the parallel of the `k` times twisted tube turns
`k` times around the circle. -/
theorem isParallel_tube_parallel (k : ℤ) :
    Tube.Framing.IsParallel (tube 0) 0 ((tube k).parallel 0) :=
  (tube 0).isParallel_of_apply_eq 0 k (z := 1) (by simp) (parallel_tube_apply k)

/-- The meridian of the standard tube of the great circle is not a parallel of the great
circle. -/
theorem not_isParallel_tube_meridian : ¬ Tube.Framing.IsParallel (tube 0) 0 ((tube 0).meridian 0) :=
  (tube 0).not_isParallel_meridian 0

/-- The great circle is not a parallel of itself. -/
theorem not_isParallel_greatCircle : ¬ Tube.Framing.IsParallel (tube 0) 0 greatCircle := by
  have h : greatCircle.component 0 = greatCircle := by
    ext j t
    rw [Subsingleton.elim j 0]
    rfl
  have h' := (tube 0).not_isParallel_component 0
  rwa [h] at h'

/-- The parallels of the `k` and of the `l` times twisted tube of the great circle are homotopic
within the boundary torus of the standard tube only if `k = l`. -/
theorem homotopicOnTorus_tube_parallel_iff (k l : ℤ) :
    Tube.Framing.HomotopicOnTorus (tube 0) 0 ((tube k).parallel 0) ((tube l).parallel 0) ↔ k = l :=
  (tube 0).homotopicOnTorus_iff 0 (z := 1) (z' := 1) (by simp) (by simp) (parallel_tube_apply k)
    (parallel_tube_apply l)

/-- The classes of the parallels of the twisted tubes of the great circle are pairwise distinct:
two of them are the same class only for the same number of twists. -/
theorem mk_tube_parallel_eq_iff (k l : ℤ)
    (hk : Tube.Framing.IsParallel (tube 0) 0 ((tube k).parallel 0))
    (hl : Tube.Framing.IsParallel (tube 0) 0 ((tube l).parallel 0)) :
    Tube.Framing.ParallelClass.mk ((tube k).parallel 0) hk =
      Tube.Framing.ParallelClass.mk ((tube l).parallel 0) hl ↔ k = l :=
  (Tube.Framing.ParallelClass.mk_eq_mk_iff hk hl).trans (homotopicOnTorus_tube_parallel_iff k l)

/-- The framings of the great circle of the 3-sphere, relative to the standard tube, are the
classes of the parallels of the twisted tubes, each for exactly one number of twists. -/
theorem existsUnique_framing_eq (φ : (tube 0).Framing) :
    ∃! k : ℤ, ∃ h : Tube.Framing.IsParallel (tube 0) 0 ((tube k).parallel 0),
      φ 0 = Tube.Framing.ParallelClass.mk ((tube k).parallel 0) h := by
  obtain ⟨c, hc, hφ⟩ := Tube.Framing.ParallelClass.exists_eq_mk (φ 0)
  obtain ⟨p, hp⟩ := hc.exists_homotopicOnTorus
  have e : ∀ (k : ℤ) (t : ℝ), (tube k).parallel 0 0 t =
      tube 0 0 (t, Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)) := fun k t => by
    rw [parallel_tube_apply, one_mul]
  have h0 : φ 0 =
      Tube.Framing.ParallelClass.mk ((tube p).parallel 0) (isParallel_tube_parallel p) :=
    hφ.trans
      ((Tube.Framing.ParallelClass.mk_eq_mk_iff hc (isParallel_tube_parallel p)).2 (hp _ (e p)))
  refine ⟨p, ⟨_, h0⟩, fun q hq => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  exact (mk_tube_parallel_eq_iff q p hq1 (isParallel_tube_parallel p)).1 (hq2.symm.trans h0)

/-- The link with the zero-framed tubes: a twisted tube of the great circle is zero-framed
exactly when its parallel is in the class of the parallel of the standard tube. -/
theorem homotopicOnTorus_parallel_iff_isZeroFramed (k : ℤ) :
    Tube.Framing.HomotopicOnTorus (tube 0) 0 ((tube k).parallel 0) ((tube 0).parallel 0) ↔
      (tube k).IsZeroFramed := by
  rw [homotopicOnTorus_tube_parallel_iff, tube_isZeroFramed_iff]

end Knot.SphereTube
