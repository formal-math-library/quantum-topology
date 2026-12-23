/-
Tests for the orientation data and the trajectories of the instanton homology of admissible bundles.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.GaugeAnalysis.TorusParity
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass
import Canon.Lemmas.InstantonFloer.Admissible.ConstantTrajectories
import Canon.Lemmas.InstantonFloer.Admissible.Irreducible
import Canon.Lemmas.InstantonFloer.Admissible.ReversedOrientation
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.FurtherNotions.InstantonFloer.PathOrientations
import Canon.Lemmas.FurtherNotions.InstantonFloer.PerturbedTorus
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Geometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DeterminantLines
import Canon.Lemmas.Supplements.InstantonFloer.FreeTranslations
import Canon.Lemmas.Supplements.InstantonFloer.MovedConnection
import Canon.Lemmas.Supplements.InstantonFloer.OddIndex
import Canon.Lemmas.Supplements.InstantonFloer.ReversedStart

noncomputable section

namespace InstantonFloer.Admissible.OrientationSanity

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FurtherProofs.InstantonKnot
open GaugeAnalysis.TwistedTorus (dualCircle)
open FloerAnalysis.Orientation (stabilise stabilise_level)
open SingularInstanton (Border)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-! ### Orientation data -/

/-- **All data have orientation data**: a frame gives the unit field. -/
theorem nonempty_orientationData (e : Closed.OrientedFrame o) (a : FloerData o w) :
    Nonempty (OrientationData a) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨ξ⟩ := nonempty_unitField e a.metric
  have h (c : a.toWebData.CriticalPoint) : Nonempty (DetOrientation c.1.bundle
      (endOperator ξ a.perturbation c.1.spin c.1.form)) :=
    (Nat.card_pos_iff.1 ((Official.card_detOrientation_endOperator a.isOriented
      (fun i => (a.isPositive i).1) ξ a.perturbation c.1.spin c.1.isConnection).trans_gt two_pos)).1
  choose r hr using Quot.exists_rep (r := fun c c' : a.toWebData.CriticalPoint => ∃ τ,
    c.1.IsIso c'.1 τ)
  exact ⟨⟨ξ, fun x => ⟨r x, hr x⟩, fun x => (h (r x)).some⟩⟩

/-- **Each generator has two orientations**: with a given unit field and given representatives, `n`
generators have `2 ^ n` orientations. -/
theorem card_orientationData (ξ : UnitField a.metric) (r : ∀ x : a.CriticalClass,
    {c : a.toWebData.CriticalPoint // (Quot.mk _ c : a.CriticalClass) = x}) :
    Nat.card {d : OrientationData a // d.field = ξ ∧ d.representative = r} =
      2 ^ Nat.card a.CriticalClass := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  have := finite_criticalClass_of_isTransverseCurve a hw
  have := Fintype.ofFinite a.CriticalClass
  let e : {d : OrientationData a // d.field = ξ ∧ d.representative = r} ≃
      ∀ x, DetOrientation (r x).1.1.bundle
        (endOperator ξ a.perturbation (r x).1.1.spin (r x).1.1.form) :=
    { toFun := fun | ⟨⟨_, _, f⟩, rfl, rfl⟩ => f
      invFun := fun f => ⟨⟨ξ, r, f⟩, rfl, rfl⟩
      left_inv := by rintro ⟨⟨_, _, _⟩, rfl, rfl⟩; rfl
      right_inv := fun _ => rfl }
  refine (Nat.card_congr e).trans (Nat.card_pi.trans ((Finset.prod_congr rfl fun x _ =>
    Official.card_detOrientation_endOperator a.isOriented (fun i => (a.isPositive i).1) ξ
      a.perturbation (r x).1.1.spin (r x).1.1.isConnection).trans ?_))
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

section General

variable (d : OrientationData a) {x y : a.CriticalClass} {B : ℝ → FrameOneForm a.atlas} {k : ℤ}

/-- **The representatives**: each critical connection is isomorphic to exactly one of them. -/
theorem existsUnique_isIso_rep (c : a.toWebData.CriticalPoint) :
    ∃! x, ∃ τ, c.1.IsIso (d.rep x) τ := by
  refine ⟨Quot.mk _ c, (criticalClass_eq_iff _ _ _).1 (d.representative _).2.symm, ?_⟩
  rintro x ⟨τ, hτ⟩
  exact (d.representative x).2.symm.trans (Quot.sound ⟨τ, hτ⟩ : (Quot.mk _ c : a.CriticalClass) =
    Quot.mk _ (d.representative x).1).symm

/-- **Generators are irreducible**: a gauge transformation of determinant one which fixes the
connection of a generator fixes all frames. -/
theorem eq_one_of_isIso_rep (x : a.CriticalClass) {τ : FrameZeroForm a.atlas}
    (hτ : (d.rep x).IsIso (d.rep x) τ) {i : a.atlas.Index} {p : Coord 3}
    (hp : p ∈ a.atlas.domain i) : τ i p = 1 := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  exact eq_one_of_isIso_self a hw (d.representative x).1.2 hτ hp

/-! ### Trajectories -/

/-- **The ends** of trajectories from `x` to `y` are the critical connections of the class `y` on
the bundle of `x`. -/
theorem exists_isEnd_iff {x y : a.CriticalClass} {β : FrameOneForm a.atlas}
    (hβ : (d.rep x).bundle.IsConnection β) : (∃ τ, d.IsEnd x y τ β) ↔
      ∃ h : β ∈ criticalForms a.metric a.perturbation (d.rep x).spin,
        (Quot.mk _ ⟨{ d.rep x with form := β, isConnection := hβ }, h⟩ : a.CriticalClass) = y := by
  have := a.t2Space
  have := a.compactSpace
  constructor
  · rintro ⟨τ, hτ⟩
    have h : (d.rep y).IsIso { d.rep x with form := β, isConnection := hβ } τ := hτ.2
    have h' := mem_criticalSet_of_isIso _ _ h (d.representative y).1.2
    exact ⟨h', (Quot.sound ⟨τ, h⟩ : (Quot.mk _ (d.representative y).1 : a.CriticalClass) =
      Quot.mk _ ⟨{ d.rep x with form := β, isConnection := hβ }, h'⟩).symm.trans
        (d.representative y).2⟩
  · rintro ⟨h, e⟩
    obtain ⟨τ, hτ⟩ := (criticalClass_eq_iff _ _ _).1 ((d.representative y).2.trans e.symm)
    exact ⟨τ, hβ, hτ⟩

/-- Each generator is isomorphic to a connection on the bundle of each other one. -/
theorem exists_isEnd (x y : a.CriticalClass) : ∃ τ β, d.IsEnd x y τ β := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  obtain ⟨τ, hτ, hL⟩ := Official.exists_isBundleIso_of_isTransverseCurve hw (d.rep y).isMarking
    (d.rep x).isMarking
  exact ⟨τ, carriedForm τ (d.rep y).form, isConnection_carriedForm hτ (d.rep y).isConnection, hτ,
    carries_carriedForm hτ, hL⟩

/-- **The trajectories of index zero** are the constant paths at the representatives. -/
theorem mem_trajectories_zero :
    B ∈ d.trajectories x y 0 ↔ x = y ∧ B = fun _ => (d.rep x).form :=
  OrientationData.mem_trajectories_zero_iff

/-- **No trajectories have negative index**: as the data are good, the linearised equation would
be onto. -/
theorem trajectories_eq_empty_of_neg (x y : a.CriticalClass) (hk : k < 0) :
    d.trajectories x y k = ∅ := by
  have := a.t2Space
  refine eq_empty_of_forall_notMem fun B ⟨τ, β, hτ, hB, h⟩ => ?_
  have h1 := (Supplements.isGoodOver a.isGood (d.rep x) (d.representative x).1.2).2 β
    (mem_criticalSet_of_isIso (c' := { d.rep x with form := β, isConnection := hτ.1 })
      a.metric a.perturbation hτ.2 (d.representative y).1.2) B hB k (by omega) h
  obtain ⟨n, m, v, z, rfl, -, -, -, hz, h2⟩ := h
  have hm : 0 < m := by omega
  obtain ⟨c₀, -, h3⟩ := h2 0 (decayingSections (d.rep x).bundle).zero_mem
  have h4 (c : Fin m → ℝ) : c = c₀ := by
    obtain ⟨u, hu, h5⟩ := h1 (-∑ j, c j • z j)
      ((decayingSections (d.rep x).bundle).neg_mem
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)))
    refine h3 c ⟨u, hu, fun t i p hp => ?_⟩
    have h6 := h5 t i p hp
    exact ⟨by simp [h6.1], by simp [h6.2]⟩
  exact zero_ne_one (congrFun ((h4 0).trans (h4 1).symm) ⟨0, hm⟩)

/-- **Moved in time** a trajectory remains one. -/
theorem comp_add_mem_trajectories (h : B ∈ d.trajectories x y k) (s : ℝ) :
    (fun t => B (t + s)) ∈ d.trajectories x y k := by
  obtain ⟨τ, β, hτ, hB, hk⟩ := h
  exact ⟨τ, β, hτ, isFlowLine_comp_add (d.rep x).isConnection hτ.1 hB s,
    hasIndex_comp_add _ _ _ hk s⟩

/-- **The moduli space**: a trajectory of index `k` between connections of the classes `x` and `y`
is gauge equivalent to exactly one element of `trajectories x y k`. -/
theorem existsUnique_trajectory {c : MarkedConnection a.atlas univ w}
    (hx : ∃ σ, c.IsIso (d.rep x) σ) {β : FrameOneForm a.atlas} (hβ : c.bundle.IsConnection β)
    (hy : ∃ τ, (d.rep y).IsIso { c with form := β, isConnection := hβ } τ)
    (hB : IsFlowLine a.metric a.perturbation c.spin c.form β B)
    (hk : HasIndex a.metric a.perturbation c.spin B k) :
    ∃! B', B' ∈ d.trajectories x y k ∧ ∃ σ, c.IsIso (d.rep x) σ ∧ ∀ t, Carries σ (B t) (B' t) := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  exact existsUnique_mem_trajectories hw d hx hβ hy hB hk

/-- **Trajectories of index one**: up to translations in time they are the unparametrised
trajectories of the marked manifold. -/
theorem exists_unparametrised (x y : a.CriticalClass) :
    ∃ f : d.trajectories x y 1 → a.toWebData.UnparametrisedTrajectory x y, Function.Surjective f ∧
      ∀ B B', f B = f B' ↔ ∃ s, ∀ t, B'.1 t = B.1 (t + s) := by
  have := a.t2Space
  have := a.compactSpace
  have key (B : d.trajectories x y 1) : ∃ (hx : (d.rep x).form ∈ criticalForms a.toWebData.metric
      a.toWebData.perturbation (d.rep x).spin) (β : FrameOneForm a.atlas)
      (hy : β ∈ criticalForms a.toWebData.metric a.toWebData.perturbation (d.rep x).spin),
      IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B ∧
        HasIndex a.metric a.perturbation (d.rep x).spin B 1 ∧
          (Quot.mk _ ⟨d.rep x, hx⟩ : a.CriticalClass) = x ∧
            (Quot.mk _ ⟨⟨(d.rep x).bundle, β, hy.1, (d.rep x).spin, (d.rep x).isMarking⟩, hy⟩ :
              a.CriticalClass) = y := by
    obtain ⟨τ, β, hβ, h, hk⟩ := B.2
    obtain ⟨hy, e⟩ := (exists_isEnd_iff d hβ.1).1 ⟨τ, hβ⟩
    exact ⟨(d.representative x).1.2, β, hy, h, hk, (d.representative x).2, e⟩
  refine ⟨fun B => Quot.mk _ ⟨(d.rep x, B.1), key B⟩, fun T => ?_, fun B B' => ?_⟩
  · obtain ⟨⟨⟨c, B⟩, hc, β, hβ, h, hk, ex, ey⟩, rfl⟩ := Quot.exists_rep T
    obtain ⟨B', ⟨hB', σ, hσ, h'⟩, -⟩ := existsUnique_trajectory d (c := c)
      ((criticalClass_eq_iff _ ⟨c, hc⟩ _).1 (ex.trans (d.representative x).2.symm)) hβ.1
      ((criticalClass_eq_iff _ _ ⟨_, hβ⟩).1 ((d.representative y).2.trans ey.symm)) h hk
    exact ⟨⟨B', hB'⟩, ((unparametrisedTrajectory_eq_iff _ _ _).2
      ⟨σ, 0, fun t => (add_zero t).symm ▸ ⟨hσ.1, h' t, hσ.2.2⟩⟩).symm⟩
  · refine (unparametrisedTrajectory_eq_iff _ _ _).trans ⟨fun ⟨τ, s, h⟩ => ⟨s, ?_⟩,
      fun ⟨s, h⟩ => ⟨fun _ _ => 1, s, fun t => ?_⟩⟩
    · obtain ⟨σ, β, hβ, hB, hk⟩ := comp_add_mem_trajectories d B.2 s
      obtain ⟨σ', β', hβ', hB', -⟩ := B'.2
      have h1 := (Official.isFlowLine_carriedForm _ (h 0).1 (h 0).2.2 (d.rep x).isConnection hβ.1
        hB).1
      have h2 (t) : carriedForm τ (B.1 (t + s)) = B'.1 t :=
        (eq_carriedForm_of_carries (h 0).1.2.1 (hB'.1 t).2.1 (h t).2.1).symm
      simp only [h2] at h1
      have h3 := (ends_unique_of_isFlowLine
        (isConnection_carriedForm (h 0).1 (d.rep x).isConnection)
        (isConnection_carriedForm (h 0).1 hβ.1) (d.rep x).isConnection hβ'.1 h1 hB').1
      have h4 : Carries τ (d.rep x).form (d.rep x).form :=
        (congrArg (Carries τ (d.rep x).form) h3).mp (carries_carriedForm (h 0).1)
      exact congrFun ((existsUnique_trajectory d ⟨_, isIso_refl _⟩ hβ.1
        ⟨σ, hβ.2⟩ hB hk).unique ⟨B'.2, τ, ⟨(h 0).1, h4, (h 0).2.2⟩, fun t => (h t).2.1⟩
          ⟨comp_add_mem_trajectories d B.2 s, _, isIso_refl _,
            fun t => carries_refl _⟩)
    · refine ⟨isBundleIso_refl _, ?_, isCompatible_refl _⟩
      change Carries _ (B.1 (t + s)) (B'.1 t)
      rw [h t]
      exact carries_refl _

/-- **The choice of representatives is harmless**: other representatives give trajectories which are
gauge equivalent. -/
theorem exists_equiv_trajectories (d' : OrientationData a) (x y : a.CriticalClass) (k : ℤ) :
    ∃ e : d.trajectories x y k ≃ d'.trajectories x y k, ∀ B, ∃ σ,
      (d.rep x).IsIso (d'.rep x) σ ∧ ∀ t, Carries σ (B.1 t) ((e B).1 t) := by
  have key (d d' : OrientationData a) (B : d.trajectories x y k) : ∃! B',
      B' ∈ d'.trajectories x y k ∧
        ∃ σ, (d.rep x).IsIso (d'.rep x) σ ∧ ∀ t, Carries σ (B.1 t) (B' t) := by
    have h (d d' : OrientationData a) (z) : ∃ σ, (d.rep z).IsIso (d'.rep z) σ :=
      (criticalClass_eq_iff _ _ _).1 ((d.representative z).2.trans (d'.representative z).2.symm)
    obtain ⟨τ, β, hβ, hB, hk⟩ := B.2
    obtain ⟨σ, hσ⟩ := h d' d y
    exact existsUnique_trajectory d' (h d d' x) hβ.1 ⟨_, isIso_trans hσ hβ.2⟩ hB hk
  choose f hf using fun B => (key d d' B).exists
  choose g hg using fun B => (key d' d B).exists
  have hs {d d' : OrientationData a} {B : ℝ → FrameOneForm a.atlas} {B' : ℝ → FrameOneForm a.atlas}
      (hB : B ∈ d.trajectories x y k) (hB' : B' ∈ d'.trajectories x y k)
      (h : ∃ σ, (d.rep x).IsIso (d'.rep x) σ ∧ ∀ t, Carries σ (B t) (B' t)) :
      ∃ σ, (d'.rep x).IsIso (d.rep x) σ ∧ ∀ t, Carries σ (B' t) (B t) := by
    obtain ⟨σ, hσ, h⟩ := h
    exact ⟨_, isIso_symm hσ, fun t => carries_symm hσ.1.1 hσ.1.2.1 (h t)⟩
  exact ⟨{
    toFun := fun B => ⟨f B, (hf B).1⟩
    invFun := fun B => ⟨g B, (hg B).1⟩
    left_inv := fun B => Subtype.ext ((key d' d ⟨f B, (hf B).1⟩).unique (hg _)
      ⟨B.2, hs B.2 (hf B).1 (hf B).2⟩)
    right_inv := fun B => Subtype.ext ((key d d' ⟨g B, (hg B).1⟩).unique (hf _)
      ⟨B.2, hs B.2 (hg B).1 (hg B).2⟩) }, fun B => (hf B).2⟩

/-- **Trajectories follow a gradient**: none but constant ones can be run backwards. -/
theorem eq_const_of_comp_neg_mem {x : a.CriticalClass} {k l : ℤ} {B : ℝ → FrameOneForm a.atlas}
    (h : B ∈ d.trajectories x x k) (h' : (fun t => B (-t)) ∈ d.trajectories x x l) :
    B = fun _ => (d.rep x).form := by
  obtain ⟨τ, β, hβ, hB, -⟩ := h
  obtain ⟨_, _, _, hB', _⟩ := h'
  have h1 (t : ℝ) : B t = B 0 := by
    funext i p μ
    by_cases hp : p ∈ a.atlas.domain i
    · refine is_const_of_deriv_eq_zero (fun s => (hasDerivAt_path (hB.2.1 i μ) hp).differentiableAt)
        (fun s => ?_) t 0
      have e1 := hB.2.2.1 s i μ p hp
      have e2 := hB'.2.2.1 (-s) i μ p hp
      simp only [deriv_comp_neg (fun s => B s i p μ), neg_neg] at e2
      have e3 := (eq_neg_of_add_eq_zero_left e1).trans (eq_neg_of_add_eq_zero_left e2).symm
      have e4 : (2 : ℝ) • deriv (fun s => B s i p μ) s = 0 :=
        (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 e3)
      exact (smul_eq_zero.1 e4).resolve_left two_ne_zero
    · rw [(hB.1 t).2.1 i p hp, (hB.1 0).2.1 i p hp]
  rw [show B = fun _ => B 0 from funext h1] at hB ⊢
  exact funext fun _ => ((isFlowLine_const_iff (d.rep x).isConnection hβ.1).1 hB).2.1.symm

/-- **The grading by `ℤ/8`**: two generators determine the index of the trajectories between them
modulo eight. -/
theorem exists_degree : ∃ δ : a.CriticalClass → ZMod 8, ∀ x y k,
    (d.trajectories x y k).Nonempty → δ y = δ x - k := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨R, hw, -⟩ := a.isAdmissible
  exact d.exists_degree_eq_sub hw

/-! ### Signs -/

/-- Forms that integrate against test functions vanish on the zero section. -/
private theorem apply_zero_of_mem_testForms {q : FramePairPath a.atlas → ℝ}
    (hq : q ∈ testForms a.atlas) : q 0 = 0 := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i, η, -, -, -, rfl⟩ := h
    simp [valueAt, innerEnd]
  | zero => rfl
  | add q r _ _ hq hr => simp [hq, hr]
  | smul c q _ hq => simp [hq]

/-- **Constant paths have no sign as trajectories of index one**: the translations in time do not
move them. -/
theorem not_isTrajectorySign_const (α : FrameOneForm a.atlas) (σ : ℤ) :
    ¬ d.IsTrajectorySign x y (fun _ => α) σ := by
  rintro ⟨-, p, ⟨-, b, hb, -, hn, hd⟩, -⟩
  have h0 : OrientationData.velocity (fun _ : ℝ => α) = 0 := funext fun t => Prod.ext rfl
    (funext fun i => funext fun r => funext fun μ => deriv_const t (α i r μ))
  rw [Matrix.det_fin_one, Matrix.of_apply, h0] at hd
  exact hd.ne' (apply_zero_of_mem_testForms (hb.1.1.2 _))

/-- Rotations which are trivial on the charts do not change a border. -/
private theorem transport_conjugate_eq {P : BifoldBundle a.atlas} {τ : FrameZeroForm a.atlas}
    (hτ : ∀ i, ∀ r ∈ a.atlas.domain i, τ i r = 1)
    {b : Border (FramePairPath a.atlas) (FramePairPath a.atlas)}
    (hb : IsTestBorder P b) :
    b.transport (conjugate τ) (conjugate fun i r => star (τ i r)) = b := by
  have h {q} (hq : q ∈ testForms a.atlas) (u : FramePairPath a.atlas) :
      q (conjugate (fun i r => star (τ i r)) u) = q u := by
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨k, η, -, -, hη, rfl⟩ := h
      refine MeasureTheory.integral_congr_ae (.of_forall fun r => ?_)
      by_cases hr : r.2 ∈ a.atlas.domain k
      · simp [valueAt, conjugate, hτ k _ hr]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hr (hη h).2, innerEnd]
    | zero => rfl
    | add q r _ _ hq hr => exact congrArg₂ (· + ·) hq hr
    | smul c q _ hq => exact congrArg (c • ·) hq
  have h' (j) : conjugate τ (b.ψ j) = b.ψ j := by
    obtain ⟨h1, -⟩ := hb.1 j
    refine funext fun t => Prod.ext (funext fun i => funext fun r => ?_)
      (funext fun i => funext fun r => funext fun μ => ?_) <;> by_cases hr : r ∈ a.atlas.domain i
    · simp [conjugate, hτ i r hr]
    · simp [conjugate, (h1 t).1.2.1 i r hr]
    · simp [conjugate, hτ i r hr]
    · simp [conjugate, (h1 t).2.2.1 i r hr]
  exact congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border _ _)) (funext h')
    (funext fun u => funext fun i => h (hb.2 i) u)

/-- **The isomorphism `Λ(x, y) = Λ(x) Λ(y)`** at the constant path: this path leads from `x` to `x`
alone, its two orientations have the signs `1` and `-1`, and the sign is `1` for the orientation
that the empty basis of the kernel gives. -/
theorem exists_equiv_gluesWithSign_const (x : a.CriticalClass) :
    ∃ s : d.PathOrientation x (fun _ => (d.rep x).form) ≃ ℤˣ,
      (∀ p y σ, d.GluesWithSign x y p σ ↔ x = y ∧ σ = s p) ∧
        ∀ p, p.IsGivenByKernel (Fin.elim0 : Fin 0 → FramePairPath a.atlas) ↔ s p = 1 := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hα := (d.rep x).isConnection
  have hA i := (a.isPositive i).1
  have hcrit := (d.representative x).1.2
  have h0 := Official.isFraming_noBorder_const (ξ := d.field) (π := a.perturbation)
    (L := (d.rep x).spin) (ho := a.isOriented) (hA := hA) hα
  have hc := Official.isComplexFraming_noBorder_const (ξ := d.field) (π := a.perturbation)
    (L := (d.rep x).spin) (ho := a.isOriented) (hA := hA) hα
  obtain ⟨K, hK, -⟩ := Official.exists_isSlidingFamily_const a.isOriented hA d.field a.perturbation
    (d.rep x).spin hα
  have e := Official.switchedOperator_top_zero d.field a.perturbation (d.rep x).spin
    fun _ => (d.rep x).form
  have h1 := e ▸ hK.eventually_isLinearOn ⊤ 0
  have h2 := Official.switchedOperator_zero_zero d.field a.perturbation (d.rep x).spin ▸
    hK.eventually_isLinearOn 0 0
  have key (p : d.PathOrientation x fun _ => (d.rep x).form) : ∃ (b : Border _ _) (s : ℤˣ),
      p.IsGivenBy b ∧ Even b.m ∧ HasRelSign (d.rep x).bundle (pathOperator d.field a.perturbation
        (d.rep x).spin (fun _ => (d.rep x).form) fun _ => 0) b (Official.noBorder a.atlas) s := by
    obtain ⟨b, hb⟩ := p.exists_isGivenBy
    obtain ⟨s, hs, h3⟩ := hK.exists_hasRelSign ⊤ 0 (e ▸ hb.1) (e ▸ h0)
    have h4 := hb.1.stabilise h1 b.m
    have h5 := hb.1.hasRelSign_stabilise h1 b.m
    refine ⟨_, hs.unit, (DetOrientation.isGivenBy_iff h1 hb).2 ⟨h4, h5.symm h1⟩,
      ⟨b.m, (stabilise_level b b.m).1⟩, ?_⟩
    simpa using h5.mul h1 h4 hb.1 h0 (e ▸ h3)
  choose b s hb hm hs using key
  have hi : Function.Injective s := fun p p' h => by
    have h3 := (hs p).mul h1 (hb p).1 h0 (hb p').1 ((hs p').symm h1)
    rw [h, Int.isUnit_mul_self (s p').isUnit] at h3
    exact ((DetOrientation.isGivenBy_iff h1 (hb p)).2 ⟨(hb p').1, h3⟩).eq (hb p')
  refine ⟨.ofBijective s (hi.bijective_of_nat_card_le ?_), fun p y σ => ⟨?_, ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · have h3 := hK.card_detOrientation ⊤ 0
    rw [e] at h3
    simp [h3]
  · rintro ⟨-, τ, β, hτ, hB, b', f, g, c, hb', hm', hf, hg, hc', ht⟩
    obtain ⟨-, -, rfl⟩ := (isFlowLine_const_iff hα hτ.1).1 hB
    obtain rfl : x = y := (d.representative x).2.symm.trans ((Quot.sound ⟨τ, hτ.2⟩ : (Quot.mk _
      (d.representative y).1 : a.CriticalClass) = Quot.mk _ (d.representative x).1).symm.trans
        (d.representative y).2)
    have h4 := transport_conjugate_eq (fun i r hr => eq_one_of_isIso_rep d x hτ.2 hr) hg.1.1
    have h5 := ((DetOrientation.isGivenBy_iff h1 hb').1 (hb p)).2.mul h1 hb'.1 (hb p).1 h0 (hs p)
    refine ⟨rfl, ((Official.isTransportSign_const_iff (ho := a.isOriented) (hA := hA) hcrit hb'.1
      hm' hc' hf.1 (h4.symm ▸ hg.1) h5 (h4.symm ▸
        ((DetOrientation.isGivenBy_iff h2 hf).1 hg).2)).1 ht).trans (by simp)⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨f, hf⟩ := (d.orientation x).exists_isGivenBy
    have h3 := Official.transport_conjugate_one f
    exact ⟨(s p).isUnit, _, _, ⟨hα, isIso_refl (d.rep x)⟩, (isFlowLine_const_iff hα hα).2
      ⟨hcrit, rfl, rfl⟩, b p, f, f, _, hb p, hm p, hf, hf, hc, (Official.isTransportSign_const_iff
        (ho := a.isOriented) (hA := hA) hcrit (hb p).1 (hm p) hc hf.1 (h3.symm ▸ hf.1) (hs p)
          (h3.symm ▸ hf.1.hasRelSign_self h2)).2 (mul_one _).symm⟩
  · rintro ⟨-, c, hc, hm', hn, -⟩
    obtain rfl : c = Official.noBorder a.atlas := by
      obtain ⟨m, n, ψ, Q, N⟩ := c
      obtain rfl : m = 0 := hm'
      obtain rfl : n = 0 := hn
      rw [Official.noBorder, Subsingleton.elim ψ Fin.elim0, Subsingleton.elim N 0,
        show Q = fun _ => Fin.elim0 from funext fun _ => Subsingleton.elim _ _]
    obtain ⟨ε, h3, h4⟩ := ((hs p).and ((DetOrientation.isGivenBy_iff h1 (hb p)).1 hc).2).exists
    exact Units.ext (h3.symm.trans h4)
  · intro h
    have h3 := hs p
    rw [show s p = 1 from h] at h3
    refine ⟨fun j => j.elim0, _, (DetOrientation.isGivenBy_iff h1 (hb p)).2 ⟨h0, h3⟩, rfl, rfl, ?_⟩
    rw [Matrix.det_isEmpty]
    exact one_pos

/-- **The constant path** at a generator has the sign one alone and leads to no other generator. -/
theorem isFrameSign_const_iff {v : Fin 0 → FramePairPath a.atlas} {σ : ℤ} :
    d.IsFrameSign x y (fun _ => (d.rep x).form) v σ ↔ x = y ∧ σ = 1 := by
  obtain ⟨s, h, h'⟩ := exists_equiv_gluesWithSign_const d x
  rw [Subsingleton.elim v Fin.elim0]
  refine ⟨fun ⟨p, hp, hσ⟩ => ?_, fun ⟨hx, hσ⟩ => ⟨s.symm 1, ?_, ?_⟩⟩
  · simpa [(h' p).1 hp] using (h p y σ).1 hσ
  · simp [h']
  · simp [h, hx, hσ]

/-- **Each trajectory of index one has exactly one sign**, which does not change in time. -/
theorem existsUnique_isTrajectorySign (e : Closed.OrientedFrame o) (h : B ∈ d.trajectories x y 1) :
    ∃ σ, IsUnit σ ∧ ∀ s τ, d.IsTrajectorySign x y (fun t => B (t + s)) τ ↔ τ = σ := by
  obtain ⟨σ, hσ, -⟩ := d.existsUnique_sign x y e (mem_image_of_mem _ h)
  obtain ⟨-, p, -, hp⟩ := hσ _ ⟨0, rfl⟩
  exact ⟨σ, hp.1, fun s τ => ⟨fun hτ => Official.eq_of_isFrameSign hτ.2 (hσ _ ⟨s, rfl⟩).2,
    fun hτ => hτ ▸ hσ _ ⟨s, rfl⟩⟩⟩

/-- **The isomorphism `Λ(x, y) = Λ(x) Λ(y)`** at a trajectory of index one: its two orientations
have the signs `1` and `-1`. -/
theorem exists_equiv_gluesWithSign (e : Closed.OrientedFrame o) (h : B ∈ d.trajectories x y 1) :
    ∃ s : d.PathOrientation x B ≃ ℤˣ, ∀ p σ, d.GluesWithSign x y p σ ↔ σ = s p := by
  obtain ⟨σ, hσ, -⟩ := d.existsUnique_sign x y e (mem_image_of_mem _ h)
  obtain ⟨-, p, -, hp⟩ := hσ B ⟨0, funext fun t => congrArg B (add_zero t)⟩
  exact exists_sign_pathOrientation hp

/-- **The other orientation of one generator** reverses the signs of the trajectories that end there
and come from other generators. -/
theorem exists_reversed (y : a.CriticalClass) :
    ∃ d' : OrientationData a, d'.field = d.field ∧ d'.representative = d.representative ∧
      ∀ x ≠ y, ∀ B σ, d'.IsTrajectorySign x y B σ ↔ d.IsTrajectorySign x y B (-σ) :=
  let ⟨d', hf, hr, h⟩ := d.exists_reversed y
  ⟨d', hf, hr, fun x hx => (h x hx).2⟩

/-- **Another basis** of the tangent space at a trajectory has the old sign times that of the
determinant of the change of bases. -/
theorem isFrameSign_iff_of_basis {k : ℕ} {v v' : Fin k → FramePairPath a.atlas}
    {L : Matrix (Fin k) (Fin k) ℝ} (hL : L.det ≠ 0) (hv : ∀ j, v' j = ∑ i, L i j • v i) {σ σ' : ℤ}
    (h : d.IsFrameSign x y B v σ) : d.IsFrameSign x y B v' σ' ↔ σ' = SignType.sign L.det * σ :=
  InstantonFloer.Admissible.isFrameSign_iff_of_basis hL hv h

end General

/-! ### The three-torus -/

section Torus

open TorusModel (data isGood criticalPoint bijective_criticalPoint card_criticalClass)

/-- The two flat connections are representatives of the two generators of the three-torus. -/
theorem exists_rep_torus : ∃ d : OrientationData (data isGood),
    ∀ b, d.rep (Quot.mk _ (criticalPoint isGood b)) = (criticalPoint isGood b).1 := by
  have h (c : (data isGood).toWebData.CriticalPoint) : Nonempty (DetOrientation c.1.bundle
      (endOperator TorusParity.axisField [] c.1.spin c.1.form)) :=
    (Nat.card_pos_iff.1 ((Official.card_detOrientation_endOperator (data isGood).isOriented
      (fun i => ((data isGood).isPositive i).1) TorusParity.axisField [] c.1.spin
        c.1.isConnection).trans_gt two_pos)).1
  let e := Equiv.ofBijective _ (bijective_criticalPoint isGood)
  exact ⟨⟨TorusParity.axisField, fun x => ⟨criticalPoint isGood (e.symm x), e.apply_symm_apply x⟩,
    fun x => (h _).some⟩, fun b => congrArg (fun b => (criticalPoint isGood b).1)
      (e.symm_apply_apply b)⟩

/-- **Two orientations**: on the three-torus the operator of each generator has infinitely many
framings, but the two generators have only four orientations together. -/
theorem card_orientationData_torus :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      (∀ x, {b | IsFraming (d.rep x).bundle
        (endOperator d.field a.perturbation (d.rep x).spin (d.rep x).form) b}.Infinite) ∧
      Nat.card {d' : OrientationData a //
        d'.field = d.field ∧ d'.representative = d.representative} = 4 := by
  obtain ⟨d, -⟩ := exists_rep_torus
  refine ⟨_, d, fun x => ?_, (card_orientationData d.field d.representative).trans ?_⟩
  · obtain ⟨b, hb⟩ := (d.orientation x).exists_isGivenBy
    obtain ⟨K, hK, -⟩ := Official.exists_isSlidingFamily_const (data isGood).isOriented
      (fun i => ((data isGood).isPositive i).1) d.field [] (d.rep x).spin (d.rep x).isConnection
    refine infinite_of_injective_forall_mem (f := stabilise b) (fun k l h => ?_)
      (hb.1.stabilise (Official.switchedOperator_zero_zero d.field [] (d.rep x).spin ▸
        hK.eventually_isLinearOn 0 0))
    exact Nat.add_left_cancel ((stabilise_level b k).2.symm.trans
      ((congrArg Border.n h).trans (stabilise_level b l).2))
  · rw [card_criticalClass]
    rfl

/-- The representatives of the two generators of the three-torus are not isomorphic. -/
theorem exists_rep_injective : ∃ a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle,
    Nontrivial a.CriticalClass ∧ Nonempty (OrientationData a) ∧ ∀ (d : OrientationData a) x y τ,
      (d.rep x).IsIso (d.rep y) τ → x = y := by
  obtain ⟨d, -⟩ := exists_rep_torus
  exact ⟨_, (bijective_criticalPoint isGood).injective.nontrivial, ⟨d⟩, fun d x y τ h =>
    (existsUnique_isIso_rep d (d.representative x).1).unique ⟨_, isIso_refl _⟩ ⟨τ, h⟩⟩

/-- **The lift counts**: the two generators of the three-torus have the same connection.  The
constant path is the only trajectory of index zero from one of them to itself, has no other index,
and does not lead to the other one. -/
theorem trajectories_torus : ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle)
    (d : OrientationData a) (x y : a.CriticalClass),
    (d.rep y).bundle = (d.rep x).bundle ∧ (d.rep y).form = (d.rep x).form ∧
      (∃ τ β, d.IsEnd x y τ β) ∧ d.trajectories x x 0 = {fun _ => (d.rep x).form} ∧
        d.trajectories x y 0 = ∅ ∧
          ∀ k, (fun _ => (d.rep x).form) ∈ d.trajectories x x k → k = 0 := by
  obtain ⟨d, hd⟩ := exists_rep_torus
  refine ⟨_, d, Quot.mk _ (criticalPoint isGood true), Quot.mk _ (criticalPoint isGood false), ?_,
    ?_, exists_isEnd d _ _, ?_, ?_, fun k ⟨_, _, _, _, hk⟩ => ?_⟩
  · rw [hd, hd]
    rfl
  · rw [hd, hd]
    rfl
  · exact ext fun B => (mem_trajectories_zero d).trans (and_iff_right rfl)
  · exact eq_empty_of_forall_notMem fun B hB => absurd ((mem_trajectories_zero d).1 hB).1
      ((bijective_criticalPoint isGood).injective.ne (by simp))
  · rw [hd] at hk
    exact (WebIndexValue.hasIndex_zero_iff _).1 hk

/-- **Signs of constant paths**: on the three-torus the two orientations along the constant path at
one generator have the signs `1` and `-1`.  The path has the sign one alone, it does not lead to the
other generator, and as a trajectory of index one it has no sign. -/
theorem exists_isFrameSign_const :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), x ≠ y ∧
        (∃ s : d.PathOrientation x (fun _ => (d.rep x).form) ≃ ℤˣ,
          ∀ p σ, d.GluesWithSign x x p σ ↔ σ = s p) ∧
        (∀ σ, d.IsFrameSign x x (fun _ => (d.rep x).form)
          (Fin.elim0 : Fin 0 → FramePairPath a.atlas) σ ↔ σ = 1) ∧
        (∀ σ, ¬ d.IsFrameSign x y (fun _ => (d.rep x).form)
          (Fin.elim0 : Fin 0 → FramePairPath a.atlas) σ) ∧
        ∀ σ, ¬ d.IsTrajectorySign x x (fun _ => (d.rep x).form) σ := by
  obtain ⟨d, -⟩ := exists_rep_torus
  have h : (Quot.mk _ (criticalPoint isGood true) : (data isGood).CriticalClass) ≠
      Quot.mk _ (criticalPoint isGood false) :=
    (bijective_criticalPoint isGood).injective.ne (by simp)
  obtain ⟨s, hs, -⟩ := exists_equiv_gluesWithSign_const d (Quot.mk _ (criticalPoint isGood true))
  exact ⟨_, d, _, _, h, ⟨s, fun p σ => (hs p _ σ).trans (and_iff_right rfl)⟩,
    fun σ => (isFrameSign_const_iff d).trans (and_iff_right rfl),
    fun σ hσ => h ((isFrameSign_const_iff d).1 hσ).1, not_isTrajectorySign_const d _⟩

/-- **Trajectories of index one**: for some data on the three-torus there is one, and it has exactly
one sign.  With the other orientation of its end it has the opposite sign. -/
theorem exists_isTrajectorySign :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), ∃ B ∈ d.trajectories x y 1, ∃ σ : ℤ, IsUnit σ ∧
        (∀ τ, d.IsTrajectorySign x y B τ ↔ τ = σ) ∧
        ∃ r : ∀ z, DetOrientation (d.representative z).1.1.bundle
          (endOperator d.field a.perturbation (d.representative z).1.1.spin
            (d.representative z).1.1.form), r x = d.orientation x ∧
          ∀ τ, (⟨d.field, d.representative, r⟩ : OrientationData a).IsTrajectorySign x y B τ ↔
            τ = -σ := by
  classical
  obtain ⟨a, d, x, y, h, -⟩ := FurtherNotions.InstantonFloer.exists_count_ne_zero
  obtain ⟨B, hB⟩ : (d.trajectories x y 1).Nonempty := nonempty_iff_ne_empty.2 fun h' => h (by
    simp [OrientationData.count, OrientationData.signedCount, Closed.signedSum, h'])
  obtain ⟨σ, hσ, h'⟩ := existsUnique_isTrajectorySign d Closed.torusModel hB
  replace h' τ : d.IsTrajectorySign x y B τ ↔ τ = σ := by simpa only [add_zero] using h' 0 τ
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨δ, hδ⟩ := exists_degree d
    exact absurd (sub_eq_self.1 (hδ x x 1 ⟨B, hB⟩).symm) (by decide)
  obtain ⟨r, hr, -⟩ := (Nat.card_eq_two_iff' (d.orientation y)).1
    (Official.card_detOrientation_endOperator a.isOriented (fun i => (a.isPositive i).1) d.field
      a.perturbation (d.rep y).spin (d.rep y).isConnection)
  have hy : Function.update d.orientation y r y ≠ d.orientation y :=
    (Function.update_self ..).trans_ne hr
  have hx : Function.update d.orientation y r x = d.orientation x := Function.update_of_ne hxy ..
  refine ⟨a, d, x, y, B, hB, σ, hσ, h', _, hx, fun τ => ⟨fun hτ => ?_, ?_⟩⟩
  · exact neg_eq_iff_eq_neg.1 ((h' _).1 ⟨hB, OrientationData.IsFrameSign.reverse
      (d := ⟨d.field, d.representative, Function.update d.orientation y r⟩) (s := d.orientation)
        hx.symm hy.symm hτ.2⟩)
  · rintro rfl
    exact ⟨hB, ((h' σ).2 rfl).2.reverse hx hy⟩

/-- **The velocity** of a straight path of connections is its direction. -/
theorem velocity_torus : ∃ a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle,
    ∀ (α b : FrameOneForm a.atlas) (t : ℝ),
      OrientationData.velocity (fun s => α + s • b) t = (0, b) := by
  refine ⟨data isGood, fun α b t => Prod.ext rfl (funext fun i => funext fun p => funext fun μ =>
    ?_)⟩
  exact (((hasDerivAt_id t).smul_const (b i p μ)).const_add (α i p μ)).deriv.trans (one_smul ℝ _)

end Torus

end InstantonFloer.Admissible.OrientationSanity
