/-
Tests of Čech cohomology with coefficients in continuous functions.
-/
import Canon.AlgebraicTopology.CechCohomology
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Fine
import Canon.Lemmas.Surface.Circle

/-!
# Tests of Čech cohomology

Degree zero is the group of continuous functions.  The other degrees vanish on discrete spaces, and
with complex coefficients on all paracompact Hausdorff spaces, but the circle has integral classes
of degree one.
-/

namespace CechCohomology

open Set Filter TopologicalSpace Topology

section General

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A] [TopologicalSpace A]
  [IsTopologicalAddGroup A]

theorem const_mem_cocycles (f : C(X, A)) : (fun _ => (f : X → A)) ∈ cocycles X A 0 :=
  ⟨.of_forall fun _ => f.continuous.continuousAt, .of_forall fun _ => by
    simp [coboundary_apply, Fin.sum_univ_two]⟩

/-- The classes of degree zero are the continuous functions. -/
theorem existsUnique_continuousMap (w : CechCohomology X A 0) :
    ∃! f : C(X, A), ∃ h : (fun _ => (f : X → A)) ∈ cocycles X A 0,
      w = QuotientAddGroup.mk ⟨_, h⟩ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨U, hU⟩ := eventually_overlaps.1 c.2.1
  obtain ⟨U', hU'⟩ := eventually_overlaps.1 c.2.2
  have key (x y : X) (hy : y ∈ U' x) : c.1 (fun _ => y) y = c.1 (fun _ => x) y := by
    have h := hU' ![x, y] y (Fin.forall_fin_two.2 ⟨hy, (U' y).mem⟩)
    rw [coboundary_apply_apply, coboundary_apply, Fin.sum_univ_two] at h
    have h₀ : Fin.removeNth (0 : Fin 2) ![x, y] = fun _ => y := by
      funext i
      simp [Fin.removeNth]
    have h₁ : Fin.removeNth (1 : Fin 2) ![x, y] = fun _ => x := by
      funext i
      simp [Fin.removeNth, Subsingleton.elim i 0]
    simpa [h₀, h₁, ← sub_eq_add_neg, sub_eq_zero] using h
  have hf : Continuous fun x => c.1 (fun _ => x) x := continuous_iff_continuousAt.2 fun x =>
    (hU (fun _ => x) x fun _ => (U x).mem).congr (by
      filter_upwards [(U' x).isOpen.mem_nhds (U' x).mem] with y hy using (key x y hy).symm)
  refine ⟨⟨_, hf⟩, ⟨const_mem_cocycles _, QuotientAddGroup.eq_iff_sub_mem.2 ⟨0, fun _ => rfl,
    .of_forall fun _ => continuousAt_const, eventually_overlaps.2 ⟨U', fun s x hx => ?_⟩⟩⟩, ?_⟩
  · rw [map_zero]
    refine sub_eq_zero.2 ?_
    have e : s = fun _ => s 0 := funext fun i => congrArg s (Fin.fin_one_eq_zero i)
    exact (congrArg (c.1 · x) e).trans (key (s 0) x (hx 0)).symm
  · rintro g ⟨hg, e⟩
    obtain ⟨b, hb, -, h⟩ := QuotientAddGroup.eq_iff_sub_mem.1 e
    obtain ⟨V, hV⟩ := eventually_overlaps.1 h
    ext x
    have := hV (fun _ => x) x fun _ => (V x).mem
    rw [hb rfl, map_zero] at this
    exact (sub_eq_zero.1 this).symm

/-- A discrete space has no cohomology of positive degree. -/
theorem subsingleton_of_discreteTopology [DiscreteTopology X] (n : ℕ) :
    Subsingleton (CechCohomology X A (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun w => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨U, hU⟩ := eventually_overlaps.1 c.2.2
  refine (QuotientAddGroup.eq_zero_iff c).2 ⟨fun s x => c.1 (Fin.cons x s) x,
    fun h => absurd h n.succ_ne_zero,
    .of_forall fun _ => continuous_of_discreteTopology.continuousAt,
    eventually_overlaps.2 ⟨fun x => U x ⊓ ⟨⟨{x}, isOpen_discrete _⟩, rfl⟩, fun s x hx => ?_⟩⟩
  have h := hU (Fin.cons x s) x (Fin.cases (U x).mem fun i => (hx i).1)
  rw [coboundary_cons, Pi.sub_apply, sub_eq_zero, coboundary_apply_apply] at h
  rw [coboundary_apply_apply]
  exact h

end General

/-- Complex functions have no cohomology of positive degree on a paracompact Hausdorff space. -/
theorem subsingleton_complex (X : Type*) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (n : ℕ) :
    Subsingleton (CechCohomology X ℂ (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun w => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨U, hU⟩ := eventually_overlaps.1 c.2.1
  obtain ⟨U', hU'⟩ := eventually_overlaps.1 c.2.2
  obtain ⟨e, he, he'⟩ := exists_coboundary_eq (fun x => U x ⊓ U' x)
    (fun s x hx => hU s x fun i => (hx i).1) fun s x hx => hU' s x fun i => (hx i).2
  exact (QuotientAddGroup.eq_zero_iff c).2 ⟨e, fun h => absurd h n.succ_ne_zero,
    eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, he⟩,
    eventually_overlaps.2 ⟨fun x => U x ⊓ U' x, he'⟩⟩

/-- The exponential sequence connects a function to zero exactly if it has a continuous logarithm.
-/
theorem isExpConnected_zero_iff {X : Type*} [TopologicalSpace X] (f : C(X, Additive ℂˣ)) :
    IsExpConnected (QuotientAddGroup.mk ⟨_, const_mem_cocycles f⟩) 0 ↔
      ∃ g : C(X, ℂ), ∀ x, Complex.exp (g x) = (f x).toMul := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => ?_⟩
  · obtain ⟨a, c, m, ha, hac, hm, e, e₀⟩ := h
    obtain ⟨b, -, hb, hbm⟩ := (QuotientAddGroup.eq_zero_iff m).1 e₀.symm
    obtain ⟨b', hb', -, hbc⟩ := QuotientAddGroup.eq_iff_sub_mem.1 e
    have hd : (a - fun s x => (b s x : ℂ)) ∈ cocycles X ℂ 0 := by
      refine ⟨?_, ?_⟩
      · filter_upwards [ha, hb] with p h h'
        exact h.sub ((continuous_of_discreteTopology (f := ((↑) : ℤ → ℂ))).continuousAt.comp h')
      · filter_upwards [hm, hbm] with p h h'
        rw [map_sub]
        refine sub_eq_zero.2 (h.trans ?_)
        rw [h', coboundary_apply_apply, coboundary_apply_apply]
        exact map_coboundary (Int.castAddHom ℂ) (fun t => b t p.2) p.1
    obtain ⟨g, ⟨hg, e'⟩, -⟩ := existsUnique_continuousMap (QuotientAddGroup.mk ⟨_, hd⟩)
    obtain ⟨d, hd', -, hdc⟩ := QuotientAddGroup.eq_iff_sub_mem.1 e'
    obtain ⟨U, hU⟩ := eventually_overlaps.1 ((hac.and hbc).and hdc)
    refine ⟨⟨fun x => 2 * Real.pi * Complex.I * g x, by fun_prop⟩, fun x => ?_⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hU (fun _ => x) x fun _ => (U x).mem
    rw [hd' rfl, map_zero] at h₃
    rw [hb' rfl, map_zero] at h₂
    rw [show f x = c.1 (fun _ => x) x from sub_eq_zero.1 h₂, ← expHom_eq_iff.2 h₁]
    refine expHom_eq_iff.1 (Eq.trans (congrArg expHom (sub_eq_zero.1 h₃).symm) ?_)
    refine (map_sub expHom _ _).trans ?_
    rw [expHom_eq_zero_iff.2 ⟨_, rfl⟩, sub_zero]
  · let a (_ : Fin 1 → X) (x : X) : ℂ := g x / (2 * Real.pi * Complex.I)
    have ha (p : (Fin 1 → X) × X) : ContinuousAt (a p.1) p.2 :=
      (g.continuous.div_const _).continuousAt
    refine ⟨a, ⟨_, const_mem_cocycles f⟩, (0 : cocycles X ℤ 1), .of_forall ha,
      .of_forall fun p => ?_, .of_forall fun p => ?_, rfl, (QuotientAddGroup.mk_zero _).symm⟩
    · rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
      exact hg p.2
    · simp [coboundary_apply, Fin.sum_univ_two, a]

/-- The inclusion of the circle has no continuous logarithm. -/
theorem not_exists_log_circle : ¬ ∃ g : C(Circle, ℂ), ∀ z, Complex.exp (g z) = z := by
  rintro ⟨g, hg⟩
  refine Circle.not_exists_continuous_section_exp
    ⟨fun z => (g z).im, by fun_prop, fun z => Circle.ext ?_⟩
  have h : (g z).re = 0 := by
    rw [← Real.exp_eq_one_iff, ← Complex.norm_exp, hg, Circle.norm_coe]
  rw [Circle.coe_exp, ← hg z]
  congr 1
  exact Complex.ext (by simp [h]) (by simp)

/-- The circle has an integral class of degree one. -/
theorem nontrivial_circle : Nontrivial (CechCohomology Circle ℤ 1) := by
  let f : C(Circle, Additive ℂˣ) := ⟨fun z => .ofMul (Circle.toUnits z),
    continuous_ofMul.comp (Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val)⟩
  obtain ⟨v, hv⟩ := exists_isExpConnected (QuotientAddGroup.mk ⟨_, const_mem_cocycles f⟩)
  exact ⟨v, 0, fun h => not_exists_log_circle ((isExpConnected_zero_iff f).1 (h ▸ hv))⟩

/-- On a paracompact Hausdorff space the exponential sequence connects every class to exactly one.
-/
theorem existsUnique_isExpConnected {X : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {n : ℕ} (w : CechCohomology X (Additive ℂˣ) n) : ∃! v, IsExpConnected w v :=
  (exists_isExpConnected w).imp fun _ h => ⟨h, fun _ h' => h'.unique h⟩

end CechCohomology
