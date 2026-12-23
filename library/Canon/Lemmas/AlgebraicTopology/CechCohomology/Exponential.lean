/-
The connecting map of the exponential sequence in Čech cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Prism
import Canon.Lemmas.AlgebraicTopology.CechCohomology.Refinement
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The exponential sequence

On a paracompact Hausdorff space the exponential sequence connects every class with coefficients in
`ℂˣ` to exactly one integral class of the next degree.

## Main results

* `CechCohomology.exists_log`: logarithms on a refinement.
* `CechCohomology.existsUnique_isExpConnected`.
-/

open Set Filter TopologicalSpace Topology Complex

namespace CechCohomology

section Algebra

variable {X M N : Type*} [AddCommGroup M] [AddCommGroup N] {n : ℕ}

theorem coboundary_coboundary (c : (Fin n → X) → M) : coboundary (coboundary c) = 0 := by
  induction n with
  | zero =>
    funext s
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = s := ⟨s 0, Fin.tail s, Fin.cons_self_tail s⟩
    rw [coboundary_cons, coboundary_zero, show (fun t => coboundary c (Fin.cons b t)) =
      fun _ => c ![] from funext fun t => coboundary_zero c _, coboundary_zero, sub_self]
    rfl
  | succ n ih =>
    funext s
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = s := ⟨s 0, Fin.tail s, Fin.cons_self_tail s⟩
    rw [coboundary_cons, show (fun t => coboundary c (Fin.cons b t)) =
      c - coboundary (fun t => c (Fin.cons b t)) from
        funext fun t => coboundary_cons c b t, map_sub,
      ih, sub_zero, sub_self]
    rfl

theorem coboundary_congr {c c' : (Fin n → X) → M} {s : Fin (n + 1) → X}
    (h : ∀ i : Fin (n + 1), c (i.removeNth s) = c' (i.removeNth s)) :
    coboundary c s = coboundary c' s := by
  simp only [coboundary_apply, h]

theorem map_coboundary (f : M →+ N) (c : (Fin n → X) → M) (s : Fin (n + 1) → X) :
    f (coboundary c s) = coboundary (fun t => f (c t)) s := by
  simp [coboundary_apply]

theorem coboundary_apply_apply {Y : Type*} (c : (Fin n → X) → Y → M) (s : Fin (n + 1) → X) (y : Y) :
    coboundary c s y = coboundary (fun t => c t y) s :=
  map_coboundary (Pi.evalAddMonoidHom (fun _ : Y => M) y) c s

end Algebra

/-- The exponential map `z ↦ exp (2πi z)` onto the nonzero complex numbers. -/
noncomputable def expHom : ℂ →+ Additive ℂˣ where
  toFun z := .ofMul (Units.mk0 (exp (2 * Real.pi * I * z)) (exp_ne_zero _))
  map_zero' := by
    rw [← ofMul_one]
    congr 1
    ext
    simp
  map_add' a b := by
    rw [← ofMul_mul]
    congr 1
    ext
    simp [mul_add, exp_add]

theorem expHom_eq_iff {z : ℂ} {u : Additive ℂˣ} :
    expHom z = u ↔ exp (2 * Real.pi * I * z) = u.toMul :=
  ⟨fun h => h ▸ rfl, fun h => Additive.toMul.injective (Units.ext h)⟩

theorem continuous_expHom : Continuous expHom :=
  continuous_ofMul.comp (Units.continuous_iff.2 ⟨by fun_prop, by
    simp only [Units.val_inv_eq_inv_val]
    exact Continuous.inv₀ (by fun_prop) fun _ => exp_ne_zero _⟩)

theorem expHom_eq_zero_iff {z : ℂ} : expHom z = 0 ↔ ∃ k : ℤ, (k : ℂ) = z := by
  rw [expHom_eq_iff]
  refine exp_eq_one_iff.trans (exists_congr fun k => ?_)
  rw [mul_comm (k : ℂ), mul_right_inj' two_pi_I_ne_zero, eq_comm]

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem exists_log_near {f : X → Additive ℂˣ} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N)
    {x : X} (hx : x ∈ N) :
    ∃ N' ∈ 𝓝 x, ∃ a : X → ℂ, ContinuousOn a N' ∧ ∀ y ∈ N', expHom (a y) = f y := by
  let g (y : X) : ℂ := ((f y).toMul : ℂ) * ((f x).toMul⁻¹ : ℂˣ)
  have hg : ContinuousOn g N :=
    (Units.continuous_val.comp_continuousOn (continuous_toMul.comp_continuousOn hf)).mul
      continuousOn_const
  refine ⟨N ∩ g ⁻¹' slitPlane, (hg.isOpen_inter_preimage hN isOpen_slitPlane).mem_nhds
    ⟨hx, by simp [g, one_mem_slitPlane]⟩,
    fun y => (log (g y) + log (f x).toMul) / (2 * Real.pi * I), ?_, fun y hy => ?_⟩
  · exact (((hg.mono inter_subset_left).clog fun y hy => hy.2).add continuousOn_const).div_const _
  · rw [expHom_eq_iff, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_add, exp_log,
      exp_log (Units.ne_zero _)]
    · simp [g]
    · exact slitPlane_ne_zero hy.2

/-- **Logarithms on a refinement**: functions on the overlaps of a cover with values in `ℂˣ` have
continuous logarithms on the overlaps of a refinement. -/
theorem exists_log [T2Space X] [ParacompactSpace X] (U : (x : X) → OpenNhdsOf x)
    {c : (Fin (n + 1) → X) → X → Additive ℂˣ}
    (hc : ∀ s x, (∀ i, x ∈ U (s i)) → ContinuousAt (c s) x) :
    ∃ (t : X → X) (V : (x : X) → OpenNhdsOf x) (a : (Fin (n + 1) → X) → X → ℂ),
      (∀ x, (V x : Set X) ⊆ U (t x)) ∧
        ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (a s) x ∧ expHom (a s x) = c (t ∘ s) x := by
  obtain ⟨t, V, hV, h⟩ := exists_refinement U
    (fun s N => ∃ a : X → ℂ, ContinuousOn a N ∧ ∀ y ∈ N, expHom (a y) = c s y)
    (fun s N N' hN ⟨a, ha, ha'⟩ => ⟨a, ha.mono hN, fun y hy => ha' y (hN hy)⟩) fun s x hx => by
      have ho : IsOpen (⋂ i, (U (s i) : Set X)) := isOpen_iInter_of_finite fun i => (U (s i)).isOpen
      exact exists_log_near ho (fun y hy => (hc s y (mem_iInter.1 hy)).continuousWithinAt)
        (mem_iInter.2 hx)
  choose! a ha ha' using fun (s : Fin (n + 1) → X) (hs : ∃ x, ∀ i, x ∈ V (s i)) =>
    h s _ hs.choose_spec 0
  exact ⟨t, V, a, hV, fun s x hx => ⟨(ha s ⟨x, hx⟩).continuousAt ((V _).isOpen.mem_nhds (hx 0)),
    ha' s ⟨x, hx⟩ x (hx 0)⟩⟩

theorem eventually_mem {k : ℕ} {V : (x : X) → OpenNhdsOf x} {s : Fin k → X} {x : X}
    (hx : ∀ i, x ∈ V (s i)) : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ V (s i) :=
  eventually_all.2 fun i => (V (s i)).isOpen.mem_nhds (hx i)

/-- Continuous functions on the overlaps of a cover with integral values, as functions to `ℤ`. -/
theorem exists_int {k : ℕ} {V : (x : X) → OpenNhdsOf x} {b : (Fin k → X) → X → ℂ}
    (hb : ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (b s) x ∧ expHom (b s x) = 0) :
    ∃ m : (Fin k → X) → X → ℤ,
      ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (m s) x ∧ b s x = m s x := by
  have h (s x) (hx : ∀ i, x ∈ V (s i)) : b s x = (⌊(b s x).re⌋ : ℤ) := by
    obtain ⟨k, hk⟩ := expHom_eq_zero_iff.1 (hb s x hx).2
    rw [← hk]
    simp
  refine ⟨fun s x => ⌊(b s x).re⌋, fun s x hx => ⟨?_, h s x hx⟩⟩
  refine Int.isClosedEmbedding_coe_real.isInducing.continuousAt_iff.2
    ((continuous_re.continuousAt.comp (hb s x hx).1).congr ?_)
  filter_upwards [eventually_mem hx] with y hy
  simpa using congrArg re (h s y hy)

/-- The coboundary of the logarithms of a cocycle is an integral cocycle. -/
theorem exists_isExpConnected_mk {V : (x : X) → OpenNhdsOf x} {a : (Fin (n + 1) → X) → X → ℂ}
    {c : cocycles X (Additive ℂˣ) n}
    (ha : ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (a s) x ∧ expHom (a s x) = c.1 s x) :
    ∃ v : CechCohomology X ℤ (n + 1), IsExpConnected (c : CechCohomology X (Additive ℂˣ) n) v := by
  obtain ⟨W, hW⟩ := eventually_overlaps.1 c.2.2
  have hb (s : Fin (n + 2) → X) (x) (hx : ∀ i, x ∈ (V (s i) ⊓ W (s i) : OpenNhdsOf (s i))) :
      ContinuousAt (coboundary a s) x ∧ expHom (coboundary a s x) = 0 := by
    refine ⟨continuousAt_coboundary (fun s x hx => (ha s x hx).1) s x fun i => (hx i).1, ?_⟩
    rw [coboundary_apply_apply, map_coboundary, ← hW s x fun i => (hx i).2, coboundary_apply_apply]
    exact coboundary_congr fun i => (ha _ x fun j => (hx (i.succAbove j)).1).2
  obtain ⟨m, hm⟩ := exists_int (V := fun x => V x ⊓ W x) hb
  have hm' : m ∈ cocycles X ℤ (n + 1) := by
    refine ⟨eventually_overlaps.2 ⟨fun x => V x ⊓ W x, fun s x hx => (hm s x hx).1⟩,
      eventually_overlaps.2 ⟨fun x => V x ⊓ W x, fun s x hx => Int.cast_injective (α := ℂ) ?_⟩⟩
    have h : Int.castAddHom ℂ (coboundary (fun t => m t x) s) =
        coboundary (fun t => coboundary a t x) s := by
      rw [map_coboundary]
      exact coboundary_congr fun i => (hm _ x fun j => hx (i.succAbove j)).2.symm
    rw [coboundary_apply_apply]
    refine h.trans ?_
    rw [← coboundary_apply_apply, coboundary_coboundary, Int.cast_zero]
    rfl
  exact ⟨(⟨m, hm'⟩ : cocycles X ℤ (n + 1)), a, c, ⟨m, hm'⟩,
    eventually_overlaps.2 ⟨V, fun s x hx => (ha s x hx).1⟩,
    eventually_overlaps.2 ⟨V, fun s x hx => expHom_eq_iff.1 (ha s x hx).2⟩,
    eventually_overlaps.2 ⟨fun x => V x ⊓ W x, fun s x hx => (hm s x hx).2⟩, rfl, rfl⟩

theorem exists_isExpConnected [T2Space X] [ParacompactSpace X]
    (w : CechCohomology X (Additive ℂˣ) n) : ∃ v, IsExpConnected w v := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective w
  obtain ⟨U, hU⟩ := eventually_overlaps.1 c.2.1
  obtain ⟨U', hU'⟩ := eventually_overlaps.1 c.2.2
  obtain ⟨t, V, a, hV, ha⟩ := exists_log (fun x => U x ⊓ U' x) fun s x hx =>
    hU s x fun i => (hx i).1
  obtain ⟨_, h', e⟩ := exists_mk_comp_eq (fun x => (U x ⊓ U' x).isOpen)
    (fun s x hx => hU s x fun i => (hx i).1) (fun s x hx => hU' s x fun i => (hx i).2)
    (fun x => (U x ⊓ U' x).mem) fun x => hV x (V x).mem
  obtain ⟨v, hv⟩ := exists_isExpConnected_mk (c := ⟨_, h'⟩) ha
  exact ⟨v, e ▸ hv⟩

theorem IsExpConnected.add {w w' : CechCohomology X (Additive ℂˣ) n}
    {v v' : CechCohomology X ℤ (n + 1)} (h : IsExpConnected w v) (h' : IsExpConnected w' v') :
    IsExpConnected (w + w') (v + v') := by
  obtain ⟨a, c, m, ha, hac, hm, rfl, rfl⟩ := h
  obtain ⟨a', c', m', ha', hac', hm', rfl, rfl⟩ := h'
  refine ⟨a + a', c + c', m + m', ?_, ?_, ?_, rfl, rfl⟩
  · filter_upwards [ha, ha'] with p h h' using h.add h'
  · filter_upwards [hac, hac'] with p h h'
    exact expHom_eq_iff.1 ((map_add expHom _ _).trans
      (congrArg₂ _ (expHom_eq_iff.2 h) (expHom_eq_iff.2 h')))
  · filter_upwards [hm, hm'] with p h h'
    rw [map_add]
    exact (congrArg₂ _ h h').trans (Int.cast_add _ _).symm

theorem IsExpConnected.unique [T2Space X] [ParacompactSpace X]
    {w : CechCohomology X (Additive ℂˣ) n}
    {v v' : CechCohomology X ℤ (n + 1)} (h : IsExpConnected w v) (h' : IsExpConnected w v') :
    v = v' := by
  obtain ⟨a, c, m, ha, hac, hm, rfl, rfl⟩ := h
  obtain ⟨a', c', m', ha', hac', hm', e, rfl⟩ := h'
  obtain ⟨b, hb0, hb, hbc⟩ := QuotientAddGroup.eq_iff_sub_mem.1 e
  obtain ⟨U₀, hU₀⟩ := eventually_overlaps.1 hb
  obtain ⟨U₁, hU₁⟩ := eventually_overlaps.1 (((ha.and hac).and (ha'.and hac')).and hbc)
  obtain ⟨U₂, hU₂⟩ := eventually_overlaps.1 ((hm.and hm').and (m.2.1.and m'.2.1))
  obtain ⟨U₃, hU₃⟩ := eventually_overlaps.1 (m.2.2.and m'.2.2)
  let U (x : X) : OpenNhdsOf x := U₀ x ⊓ (U₁ x ⊓ (U₂ x ⊓ U₃ x))
  obtain ⟨t, V, β, hV, hβ⟩ : ∃ (t : X → X) (V : (x : X) → OpenNhdsOf x) (β : (Fin n → X) → X → ℂ),
      (∀ x, (V x : Set X) ⊆ U (t x)) ∧
        ∀ s x, (∀ i, x ∈ V (s i)) → ContinuousAt (β s) x ∧ expHom (β s x) = b (t ∘ s) x := by
    cases n with
    | zero =>
      exact ⟨id, U, 0, fun x => subset_rfl, fun s x _ => ⟨continuousAt_const, by simp [hb0 rfl]⟩⟩
    | succ n => exact exists_log U fun s x hx => hU₀ s x fun i => (hx i).1
  have h₁ (s : Fin (n + 1) → X) (x) (hx : ∀ i, x ∈ V (s i)) :=
    hU₁ (t ∘ s) x fun i => (hV _ (hx i)).2.1
  have h₂ (s : Fin (n + 2) → X) (x) (hx : ∀ i, x ∈ V (s i)) :=
    hU₂ (t ∘ s) x fun i => (hV _ (hx i)).2.2.1
  let k (s : Fin (n + 1) → X) : X → ℂ := a (t ∘ s) - a' (t ∘ s) - coboundary β s
  have hk (s : Fin (n + 1) → X) (x) (hx : ∀ i, x ∈ V (s i)) :
      ContinuousAt (k s) x ∧ expHom (k s x) = 0 := by
    obtain ⟨⟨⟨ha, hac⟩, ha', hac'⟩, hbc⟩ := h₁ s x hx
    refine ⟨(ha.sub ha').sub (continuousAt_coboundary (fun s x hx => (hβ s x hx).1) s x hx), ?_⟩
    have e : expHom (coboundary β s x) = coboundary b (t ∘ s) x := by
      rw [coboundary_apply_apply, map_coboundary, coboundary_apply_apply]
      exact coboundary_congr (c' := fun u => b (t ∘ u) x) fun i =>
        (hβ _ x fun j => hx (i.succAbove j)).2
    change expHom (a (t ∘ s) x - a' (t ∘ s) x - coboundary β s x) = 0
    rw [map_sub, map_sub, e, ← hbc, expHom_eq_iff.2 hac, expHom_eq_iff.2 hac']
    exact sub_self _
  obtain ⟨j, hj⟩ := exists_int hk
  obtain ⟨_, g, e₁⟩ := exists_mk_comp_eq (fun x => (U x).isOpen) (c := m.1)
    (fun s x hx => (hU₂ s x fun i => (hx i).2.2.1).2.1)
    (fun s x hx => (hU₃ s x fun i => (hx i).2.2.2).1) (fun x => (U x).mem) fun x => hV x (V x).mem
  obtain ⟨_, g', e₂⟩ := exists_mk_comp_eq (fun x => (U x).isOpen) (c := m'.1)
    (fun s x hx => (hU₂ s x fun i => (hx i).2.2.1).2.2)
    (fun s x hx => (hU₃ s x fun i => (hx i).2.2.2).2) (fun x => (U x).mem) fun x => hV x (V x).mem
  refine e₁.symm.trans (Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2 ?_) e₂)
  refine ⟨j, fun h => absurd h n.succ_ne_zero,
    eventually_overlaps.2 ⟨V, fun s x hx => (hj s x hx).1⟩,
    eventually_overlaps.2 ⟨V, fun s x hx => Int.cast_injective (α := ℂ) ?_⟩⟩
  have h : Int.castAddHom ℂ (coboundary (fun t => j t x) s) = coboundary (fun t => k t x) s := by
    rw [map_coboundary]
    exact coboundary_congr fun i => (hj _ x fun l => hx (i.succAbove l)).2.symm
  rw [coboundary_apply_apply]
  refine Eq.trans ?_ h.symm
  rw [← coboundary_apply_apply,
    show k = (fun s => a (t ∘ s)) - (fun s => a' (t ∘ s)) - coboundary β from
    rfl, map_sub, map_sub, coboundary_coboundary, sub_zero]
  exact (Int.cast_sub _ _).trans (congrArg₂ _ (h₂ s x hx).1.1.symm (h₂ s x hx).1.2.symm)

end CechCohomology
