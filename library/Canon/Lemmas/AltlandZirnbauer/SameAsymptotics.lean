import Canon.Lemmas.FreeFermion.MomentumRelations
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Hamiltonians with the same asymptotics

Two gapped Hamiltonians of one system on momentum space have the same asymptotics if their quotient
tends to `1` at infinity. The second one can be glued to the first outside a large ball and drawn in
from infinity, which leaves a momentum pair; its phase is the difference of the two Hamiltonians.

## Main definitions

* `AltlandZirnbauer.AsymptoticPair`: two Hamiltonians with the same asymptotics.
* `AltlandZirnbauer.AsymptoticPair.phase`: the difference of their phases.

## Main results

* `AltlandZirnbauer.AsymptoticPair.Homotopic.phase_eq`,
  `AltlandZirnbauer.AsymptoticPair.IsDirectSum.phase_eq`: homotopies and direct sums.
* `AltlandZirnbauer.AsymptoticPair.exists_homotopic`: every pair is homotopic to a momentum pair.
-/

namespace AltlandZirnbauer

open Filter Topology unitInterval FreeFermion

variable {L : CartanLabel} {d : ℕ}

/-- The weight that grows from `0` to `1` as `x` does. -/
def ramp (x : ℝ) : ℝ := max 0 (min x 1)

lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

lemma ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_right h, max_eq_right zero_le_one]

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*} [AddCommGroup A]
  [Module ℂ A]

/-- The family `H` in the ball of radius `ρ`, carried over to `H'` on the next shell and from there,
on the shell after that, to `H'` at the multiple `1 - s` of the momentum. -/
noncomputable def glue (s ρ : ℝ) (H H' : E → A) (k : E) : A :=
  ((1 - ramp (‖k‖ - ρ) : ℝ) : ℂ) • H k +
    ((ramp (‖k‖ - ρ) : ℝ) : ℂ) • H' ((1 - s * ramp (‖k‖ - ρ - 1)) • k)

lemma glue_of_le {s ρ : ℝ} {H H' : E → A} {k : E} (h : ‖k‖ ≤ ρ) : glue s ρ H H' k = H k := by
  simp [glue, ramp_of_nonpos (show ‖k‖ - ρ ≤ 0 by linarith)]

lemma glue_of_one_le {s ρ : ℝ} {H H' : E → A} {k : E} (h : ρ + 1 ≤ ‖k‖) :
    glue s ρ H H' k = H' ((1 - s * ramp (‖k‖ - ρ - 1)) • k) := by
  simp [glue, ramp_of_one_le (show 1 ≤ ‖k‖ - ρ by linarith)]

lemma glue_of_two_le {s ρ : ℝ} {H H' : E → A} {k : E} (h : ρ + 2 ≤ ‖k‖) :
    glue s ρ H H' k = H' ((1 - s) • k) := by
  rw [glue_of_one_le (by linarith), ramp_of_one_le (by linarith), mul_one]

lemma glue_of_le_one {s ρ : ℝ} {H H' : E → A} {k : E} (h : ‖k‖ ≤ ρ + 1) : glue s ρ H H' k =
    ((1 - ramp (‖k‖ - ρ) : ℝ) : ℂ) • H k + ((ramp (‖k‖ - ρ) : ℝ) : ℂ) • H' k := by
  rw [glue, ramp_of_nonpos (show ‖k‖ - ρ - 1 ≤ 0 by linarith), mul_zero, sub_zero, one_smul]

end Glue

/-- An admissible operator is invertible. -/
lemma ClassSpace.IsAdmissible.isUnit {V : ClassSpace L} {K : Type} [Neg K]
    {H : K → V.carrier →L[ℂ] V.carrier} (h : V.IsAdmissible H) (k : K) : IsUnit (H k) := by
  have := V.finiteDimensional
  have := FiniteDimensional.complete ℂ V.carrier
  exact ContinuousLinearMap.isUnit_iff_bijective.2 (h.1 k).2

/-- An admissible family along an odd map of momenta is admissible. -/
lemma ClassSpace.IsAdmissible.comp {V : ClassSpace L} {K K' : Type} [Neg K] [Neg K']
    {H : K' → V.carrier →L[ℂ] V.carrier} (h : V.IsAdmissible H) {f : K → K'}
    (hf : ∀ k, f (-k) = -f k) : V.IsAdmissible fun k => H (f k) :=
  ⟨fun k => h.1 (f k), fun ε hε k v => (h.2.1 ε hε (f k) v).trans (by beta_reduce; rw [hf]),
    fun ε hε k v => (h.2.2.1 ε hε (f k) v).trans (by beta_reduce; rw [hf]),
    fun hε k v => h.2.2.2 hε (f k) v⟩

/-- Between two close invertible operators lie invertible ones. -/
lemma isUnit_mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {H H' : V →L[ℂ] V} (h : IsUnit H) (hn : ‖Ring.inverse H * H' - 1‖ < 1) {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : IsUnit (((1 - a : ℝ) : ℂ) • H + ((a : ℝ) : ℂ) • H') := by
  have e : ((1 - a : ℝ) : ℂ) • H + ((a : ℝ) : ℂ) • H' =
      H * (1 - (a : ℂ) • (1 - Ring.inverse H * H')) := by
    rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ h,
      one_mul, smul_sub]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [e]
  refine h.mul (isUnit_one_sub_of_norm_lt_one ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hn

/-- An antiunitary operator commutes with real scalars. -/
lemma map_ofReal_smul {V : Type*} [SeminormedAddCommGroup V] [Module ℂ V] (f : V ≃ₗᵢ⋆[ℂ] V) (a : ℝ)
    (v : V) : f ((a : ℂ) • v) = (a : ℂ) • f v := by
  rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal]

/-- A real combination of an admissible family with another one along an odd map of momenta is
admissible where it is invertible. -/
lemma isAdmissible_add {V : ClassSpace L} {K : Type} [Neg K] {H H' : K → V.carrier →L[ℂ] V.carrier}
    (h : V.IsAdmissible H) (h' : V.IsAdmissible H') {a b : K → ℝ} (ha : ∀ k, a (-k) = a k)
    (hb : ∀ k, b (-k) = b k) {f : K → K} (hf : ∀ k, f (-k) = -f k)
    (hu : ∀ k, Function.Bijective ((a k : ℂ) • H k + (b k : ℂ) • H' (f k))) :
    V.IsAdmissible fun k => (a k : ℂ) • H k + (b k : ℂ) • H' (f k) := by
  refine ⟨fun k => ⟨fun x y => ?_, hu k⟩, fun ε hε k v => ?_, fun ε hε k v => ?_, fun hε k v => ?_⟩
  · show inner ℂ ((a k : ℂ) • H k x + (b k : ℂ) • H' (f k) x) y =
      inner ℂ x ((a k : ℂ) • H k y + (b k : ℂ) • H' (f k) y)
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal]
    exact congrArg₂ (fun u v : ℂ => a k * u + b k * v) ((h.1 k).1 x y) ((h'.1 (f k)).1 x y)
  · show V.timeReversalOp ε hε ((a k : ℂ) • H k v + (b k : ℂ) • H' (f k) v) =
      (a (-k) : ℂ) • H (-k) (V.timeReversalOp ε hε v) +
        (b (-k) : ℂ) • H' (f (-k)) (V.timeReversalOp ε hε v)
    rw [map_add, map_ofReal_smul, map_ofReal_smul, h.2.1, h'.2.1, ha, hb, hf]
  · show V.particleHoleOp ε hε ((a k : ℂ) • H k v + (b k : ℂ) • H' (f k) v) =
      -((a (-k) : ℂ) • H (-k) (V.particleHoleOp ε hε v) +
        (b (-k) : ℂ) • H' (f (-k)) (V.particleHoleOp ε hε v))
    rw [map_add, map_ofReal_smul, map_ofReal_smul, h.2.2.1, h'.2.2.1, ha, hb, hf, smul_neg,
      smul_neg, neg_add]
  · show V.chiralOp hε ((a k : ℂ) • H k v + (b k : ℂ) • H' (f k) v) =
      -((a k : ℂ) • H k (V.chiralOp hε v) + (b k : ℂ) • H' (f k) (V.chiralOp hε v))
    rw [map_add, map_smul, map_smul, h.2.2.2, h'.2.2.2, smul_neg, smul_neg, neg_add]

/-- A glued family is admissible. -/
lemma isAdmissible_glue {V : ClassSpace L} {H H' : MomSpace d → V.carrier →L[ℂ] V.carrier}
    (h : V.IsAdmissible H) (h' : V.IsAdmissible H') {ρ : ℝ}
    (hρ : ∀ k, ρ ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1) (s : ℝ) :
    V.IsAdmissible (glue s ρ H H') := by
  have := V.finiteDimensional
  have := FiniteDimensional.complete ℂ V.carrier
  refine isAdmissible_add h h' (fun k => by rw [norm_neg]) (fun k => by rw [norm_neg])
    (fun k => by rw [norm_neg, smul_neg]) fun k => ?_
  rw [← ContinuousLinearMap.isUnit_iff_bijective]
  show IsUnit (glue s ρ H H' k)
  rcases le_total ‖k‖ ρ with hk | hk
  · rw [glue_of_le hk]
    exact h.isUnit k
  rcases le_total ‖k‖ (ρ + 1) with hk' | hk'
  · rw [glue_of_le_one hk']
    exact isUnit_mix (h.isUnit k) (hρ k hk) (ramp_nonneg _) (ramp_le_one _)
  · rw [glue_of_one_le hk']
    exact h'.isUnit _

/-- The value at the origin, as a constant family, is admissible. -/
lemma isAdmissible_zero {V : ClassSpace L} {H : MomSpace d → V.carrier →L[ℂ] V.carrier}
    (h : V.IsAdmissible H) : V.IsAdmissible fun _ : MomSpace d => H 0 :=
  ⟨fun _ => h.1 0, fun ε hε _ v => by simpa using h.2.1 ε hε 0 v,
    fun ε hε _ v => by simpa using h.2.2.1 ε hε 0 v, fun hε _ v => h.2.2.2 hε 0 v⟩

/-- Gluing depends continuously on the families and on the parameters. -/
lemma continuous_glue {X E A : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (s ρ : C(X, ℝ)) (H H' : C(X × E, A)) :
    Continuous fun p : X × E =>
      glue (s p.1) (ρ p.1) (fun k => H (p.1, k)) (fun k => H' (p.1, k)) p.2 := by
  have h := continuous_ramp
  show Continuous fun p : X × E => ((1 - ramp (‖p.2‖ - ρ p.1) : ℝ) : ℂ) • H p +
    ((ramp (‖p.2‖ - ρ p.1) : ℝ) : ℂ) • H' (p.1, (1 - s p.1 * ramp (‖p.2‖ - ρ p.1 - 1)) • p.2)
  fun_prop

/-- The momentum pair glued from two families that are close outside the ball of radius `ρ`. -/
noncomputable def gluedPair (V : ClassSpace L) {H H' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (h : V.IsAdmissible H) (h' : V.IsAdmissible H') {ρ : ℝ}
    (hρ : ∀ k, ρ ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1) : MomentumPair L d where
  space := V
  hamiltonian := ⟨glue 1 ρ H H', by
    have h := continuous_ramp
    unfold glue
    fun_prop⟩
  atInfinity := H' 0
  isAdmissible := isAdmissible_glue h h' hρ 1
  isAdmissible_atInfinity := isAdmissible_zero h'
  eventually_eq := ⟨ρ + 2, fun _ hk => (glue_of_two_le hk.le).trans (by simp)⟩

/-- A path of families that are close outside balls gives one phase. -/
lemma mk_gluedPair_path {V : ClassSpace L} (H H' : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier))
    (h : ∀ t, V.IsAdmissible fun k => H (t, k)) (h' : ∀ t, V.IsAdmissible fun k => H' (t, k))
    (ρ : C(I, ℝ)) (hρ : ∀ t k, ρ t ≤ ‖k‖ → ‖Ring.inverse (H (t, k)) * H' (t, k) - 1‖ < 1) :
    MomentumPhases.mk (gluedPair V (H := H.comp ((ContinuousMap.const _ 0).prodMk (.id _)))
      (H' := H'.comp ((ContinuousMap.const _ 0).prodMk (.id _))) (h 0) (h' 0) (hρ 0)) =
    MomentumPhases.mk (gluedPair V (H := H.comp ((ContinuousMap.const _ 1).prodMk (.id _)))
      (H' := H'.comp ((ContinuousMap.const _ 1).prodMk (.id _))) (h 1) (h' 1) (hρ 1)) := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ t, ρ t ≤ r := by
    obtain ⟨r, hr⟩ := (isCompact_range ρ.continuous).bddAbove
    exact ⟨r, fun t => hr ⟨t, rfl⟩⟩
  refine mk_homotopic ⟨V, ⟨fun p => glue 1 (ρ p.1) (fun k => H (p.1, k)) (fun k => H' (p.1, k)) p.2,
    continuous_glue (.const _ 1) ρ H H'⟩, ⟨fun t => H' (t, 0), by fun_prop⟩, fun t => ?_,
    fun t => ?_, r + 2, fun t k hk => ?_, rfl, rfl⟩
  · have := isAdmissible_glue (h t) (h' t) (hρ t) 1
    exact this
  · have := isAdmissible_zero (h' t)
    exact this
  · have := glue_of_two_le (H := fun k => H (t, k)) (H' := fun k => H' (t, k)) (s := 1) (ρ := ρ t)
      (k := k) (by linarith [hr t])
    exact this.trans (by simp)

/-- The radius of gluing does not matter. -/
lemma mk_gluedPair_radius {V : ClassSpace L} {H H' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (h : V.IsAdmissible H) (h' : V.IsAdmissible H') {ρ r : ℝ}
    (hρ : ∀ k, ρ ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1)
    (hr : ∀ k, r ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1) :
    MomentumPhases.mk (gluedPair V h h' hρ) = MomentumPhases.mk (gluedPair V h h' hr) := by
  wlog hle : ρ ≤ r generalizing ρ r
  · exact (this hr hρ (le_of_not_ge hle)).symm
  have key : ∀ {a b : ℝ} (ha : ∀ k, a ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1)
      (hb : ∀ k, b ≤ ‖k‖ → ‖Ring.inverse (H k) * H' k - 1‖ < 1), a = b →
      MomentumPhases.mk (gluedPair V h h' ha) = MomentumPhases.mk (gluedPair V h h' hb) := by
    rintro a _ ha hb rfl
    rfl
  have e := mk_gluedPair_path (H.comp .snd) (H'.comp .snd) (fun _ => h) (fun _ => h')
    ⟨fun t => ρ + t * (r - ρ), by fun_prop⟩ fun t k hk =>
      hρ k (le_trans (le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hle))) hk)
  exact (key hρ _ (by simp)).trans (e.trans (key _ hr (by simp)))

/-- A family that tends to `1` at infinity is close to it where a continuous function is large. -/
lemma exists_radius {Y A : Type*} [TopologicalSpace Y] [NormedRing A] {F : Y → A}
    (h : Tendsto F (cocompact Y) (𝓝 1)) {g : Y → ℝ} (hg : Continuous g) :
    ∃ ρ, ∀ y, ρ ≤ g y → ‖F y - 1‖ < 1 := by
  obtain ⟨K, hK, hs⟩ := mem_cocompact.1 (h (Metric.ball_mem_nhds 1 one_pos))
  obtain ⟨r, hr⟩ := (hK.image hg).bddAbove
  refine ⟨r + 1, fun y hy => mem_ball_iff_norm.1 (hs fun hyK => ?_)⟩
  linarith [hr ⟨y, hyK, rfl⟩]

/-- A limit at infinity, uniform in a parameter, is one for each parameter. -/
lemma tendsto_slice {X Z : Type*} [TopologicalSpace X] {f : I × X → Z} {l : Filter Z}
    (h : Tendsto f (cocompact (I × X)) l) (t : I) :
    Tendsto (fun k => f (t, k)) (cocompact X) l := by
  have e : Tendsto (fun k : X => (t, k)) (cocompact X) (comap Prod.snd (cocompact X)) :=
    tendsto_comap_iff.2 tendsto_id
  exact h.comp (e.mono_right (comap_cocompact_le continuous_snd))

/-- Two gapped Hamiltonians of one system on momentum space with the same asymptotics: the second
one is `H(k) (1 + o(1))` at infinity if `H` is the first. -/
structure AsymptoticPair (L : CartanLabel) (d : ℕ) where
  /-- The system. -/
  space : ClassSpace L
  /-- The first Hamiltonian. -/
  fst : C(MomSpace d, space.carrier →L[ℂ] space.carrier)
  /-- The second Hamiltonian. -/
  snd : C(MomSpace d, space.carrier →L[ℂ] space.carrier)
  /-- The first Hamiltonian is admissible. -/
  isAdmissible_fst : space.IsAdmissible fst
  /-- The second Hamiltonian is admissible. -/
  isAdmissible_snd : space.IsAdmissible snd
  /-- Their quotient tends to `1`. -/
  tendsto : Tendsto (fun k => Ring.inverse (fst k) * snd k) (cocompact _) (𝓝 1)

/-- The Hamiltonian of a momentum pair and its limit, as a constant family. -/
noncomputable def MomentumPair.toAsymptoticPair (P : MomentumPair L d) : AsymptoticPair L d where
  space := P.space
  fst := P.hamiltonian
  snd := .const _ P.atInfinity
  isAdmissible_fst := P.isAdmissible
  isAdmissible_snd := P.isAdmissible_atInfinity
  tendsto := by
    obtain ⟨R, hR⟩ := P.eventually_eq
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := MomSpace d)).eventually_gt_atTop R]
      with k hk
    rw [hR k hk]
    exact Ring.inverse_mul_cancel _ (P.isAdmissible_atInfinity.isUnit 0)

namespace AsymptoticPair

/-- Two pairs are homotopic if a path of pairs on one system joins them whose quotients tend to `1`
uniformly along the path. -/
def Homotopic (P Q : AsymptoticPair L d) : Prop :=
  ∃ (V : ClassSpace L) (H H' : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier))
    (h : ∀ t, V.IsAdmissible fun k => H (t, k)) (h' : ∀ t, V.IsAdmissible fun k => H' (t, k))
    (hlim : Tendsto (fun x => Ring.inverse (H x) * H' x) (cocompact (I × MomSpace d)) (𝓝 1)),
    P = ⟨V, H.comp ((ContinuousMap.const _ 0).prodMk (.id _)),
      H'.comp ((ContinuousMap.const _ 0).prodMk (.id _)), h 0, h' 0, tendsto_slice hlim 0⟩ ∧
    Q = ⟨V, H.comp ((ContinuousMap.const _ 1).prodMk (.id _)),
      H'.comp ((ContinuousMap.const _ 1).prodMk (.id _)), h 1, h' 1, tendsto_slice hlim 1⟩

/-- The difference of the phases of two Hamiltonians with the same asymptotics. -/
noncomputable def phase (P : AsymptoticPair L d) : MomentumPhases L d :=
  .mk (gluedPair P.space P.isAdmissible_fst P.isAdmissible_snd
    (exists_radius P.tendsto continuous_norm).choose_spec)

lemma phase_eq (P : AsymptoticPair L d) {ρ : ℝ}
    (hρ : ∀ k, ρ ≤ ‖k‖ → ‖Ring.inverse (P.fst k) * P.snd k - 1‖ < 1) :
    P.phase = .mk (gluedPair P.space P.isAdmissible_fst P.isAdmissible_snd hρ) :=
  mk_gluedPair_radius _ _ _ _

lemma Homotopic.phase_eq {P Q : AsymptoticPair L d} (h : P.Homotopic Q) : P.phase = Q.phase := by
  obtain ⟨V, H, H', h, h', hlim, rfl, rfl⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_radius hlim (continuous_norm.comp continuous_snd)
  rw [AsymptoticPair.phase_eq _ fun k => hρ (0, k), AsymptoticPair.phase_eq _ fun k => hρ (1, k)]
  exact mk_gluedPair_path H H' h h' (.const _ ρ) fun t k => hρ (t, k)

lemma phase_toAsymptoticPair (P : MomentumPair L d) : P.toAsymptoticPair.phase = .mk P := by
  obtain ⟨R, hR⟩ := P.eventually_eq
  have h1 : ∀ k, R + 1 ≤ ‖k‖ →
      ‖Ring.inverse (P.toAsymptoticPair.fst k) * P.toAsymptoticPair.snd k - 1‖ < 1 := fun k hk => by
    show ‖Ring.inverse (P.hamiltonian k) * P.atInfinity - 1‖ < 1
    rw [hR k (by linarith), Ring.inverse_mul_cancel _ (P.isAdmissible_atInfinity.isUnit 0),
      sub_self, norm_zero]
    exact one_pos
  rw [phase_eq _ h1]
  refine congrArg MomentumPhases.mk ?_
  have h2 : ∀ k, glue 1 (R + 1) P.hamiltonian (fun _ => P.atInfinity) k = P.hamiltonian k := by
    intro k
    rcases le_total ‖k‖ (R + 1) with hk | hk
    · exact glue_of_le hk
    · rw [glue, hR k (by linarith), ← add_smul]
      simp
  have h3 : (gluedPair P.space P.isAdmissible P.isAdmissible_atInfinity h1).hamiltonian =
      P.hamiltonian := ContinuousMap.ext h2
  obtain ⟨V, H, a, _, _, _⟩ := P
  unfold gluedPair at h3 ⊢
  congr 1

/-- A path between given pairs is a homotopy. -/
lemma homotopic_of_path {V : ClassSpace L} {A A' B B' : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    {hA : V.IsAdmissible A} {hA' : V.IsAdmissible A'} {hAA'} {hB : V.IsAdmissible B}
    {hB' : V.IsAdmissible B'} {hBB'} (H H' : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier))
    (h : ∀ t, V.IsAdmissible fun k => H (t, k)) (h' : ∀ t, V.IsAdmissible fun k => H' (t, k))
    (hlim : Tendsto (fun x => Ring.inverse (H x) * H' x) (cocompact (I × MomSpace d)) (𝓝 1))
    (e : ∀ k, A k = H (0, k)) (e' : ∀ k, A' k = H' (0, k)) (f : ∀ k, B k = H (1, k))
    (f' : ∀ k, B' k = H' (1, k)) :
    Homotopic ⟨V, A, A', hA, hA', hAA'⟩ ⟨V, B, B', hB, hB', hBB'⟩ := by
  obtain rfl : A = H.comp ((ContinuousMap.const _ 0).prodMk (.id _)) := ContinuousMap.ext e
  obtain rfl : A' = H'.comp ((ContinuousMap.const _ 0).prodMk (.id _)) := ContinuousMap.ext e'
  obtain rfl : B = H.comp ((ContinuousMap.const _ 1).prodMk (.id _)) := ContinuousMap.ext f
  obtain rfl : B' = H'.comp ((ContinuousMap.const _ 1).prodMk (.id _)) := ContinuousMap.ext f'
  exact ⟨V, H, H', h, h', hlim, rfl, rfl⟩

/-- The relation of having the same asymptotics is symmetric. -/
lemma tendsto_inverse_mul_symm {Y A : Type*} [NormedRing A] [HasSummableGeomSeries A] {l : Filter Y}
    {F G : Y → A} (hF : ∀ y, IsUnit (F y)) (hG : ∀ y, IsUnit (G y))
    (h : Tendsto (fun y => Ring.inverse (F y) * G y) l (𝓝 1)) :
    Tendsto (fun y => Ring.inverse (G y) * F y) l (𝓝 1) := by
  have e : Tendsto Ring.inverse (𝓝 (1 : A)) (𝓝 1) := by
    simpa using (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto
  refine (e.comp h).congr fun y => ?_
  obtain ⟨u, hu⟩ := hF y
  obtain ⟨v, hv⟩ := hG y
  simp only [Function.comp, ← hu, ← hv, Ring.inverse_unit, ← Units.val_mul, mul_inv_rev, inv_inv]

/-- The relation of having the same asymptotics is transitive. -/
lemma tendsto_inverse_mul_trans {Y A : Type*} [NormedRing A] {l : Filter Y} {F G K : Y → A}
    (hG : ∀ y, IsUnit (G y)) (h : Tendsto (fun y => Ring.inverse (F y) * G y) l (𝓝 1))
    (h' : Tendsto (fun y => Ring.inverse (G y) * K y) l (𝓝 1)) :
    Tendsto (fun y => Ring.inverse (F y) * K y) l (𝓝 1) := by
  refine (mul_one (1 : A) ▸ h.mul h').congr fun y => ?_
  rw [mul_assoc, ← mul_assoc (G y), Ring.mul_inverse_cancel _ (hG y), one_mul]

/-- A family between two families with the same asymptotics has these asymptotics. -/
lemma tendsto_inverse_mul_mix {Y A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {l : Filter Y}
    {F G : Y → A} (hF : ∀ y, IsUnit (F y)) {w : Y → ℝ} (h0 : ∀ y, 0 ≤ w y) (h1 : ∀ y, w y ≤ 1)
    (h : Tendsto (fun y => Ring.inverse (F y) * G y) l (𝓝 1)) :
    Tendsto (fun y => Ring.inverse (F y) * (((1 - w y : ℝ) : ℂ) • F y + ((w y : ℝ) : ℂ) • G y)) l
      (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h
  have e : Ring.inverse (F y) * (((1 - w y : ℝ) : ℂ) • F y + ((w y : ℝ) : ℂ) • G y) - 1 =
      ((w y : ℝ) : ℂ) • (Ring.inverse (F y) * G y - 1) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, Ring.inverse_mul_cancel _ (hF y), smul_sub]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 y)

/-- Every pair is homotopic in two steps to a momentum pair. -/
lemma exists_homotopic (P : AsymptoticPair L d) : ∃ (Q : AsymptoticPair L d) (R : MomentumPair L d),
    P.Homotopic Q ∧ Q.Homotopic R.toAsymptoticPair := by
  obtain ⟨V, H, H', h, h', hlim⟩ := P
  have := V.finiteDimensional
  have := FiniteDimensional.complete ℂ V.carrier
  obtain ⟨ρ, hρ⟩ := exists_radius hlim continuous_norm
  have hr := continuous_ramp
  have hsnd : Tendsto Prod.snd (cocompact (I × MomSpace d)) (cocompact (MomSpace d)) :=
    (isProperMap_iff_tendsto_cocompact.1 isProperMap_snd_of_compactSpace).2
  let F : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier) :=
    ⟨fun x => ((1 - x.1 * ramp (‖x.2‖ - ρ) : ℝ) : ℂ) • H x.2 +
      ((x.1 * ramp (‖x.2‖ - ρ) : ℝ) : ℂ) • H' x.2, by fun_prop⟩
  have hw0 : ∀ x : I × MomSpace d, 0 ≤ (x.1 : ℝ) * ramp (‖x.2‖ - ρ) := fun x =>
    mul_nonneg x.1.2.1 (ramp_nonneg _)
  have hw1 : ∀ x : I × MomSpace d, (x.1 : ℝ) * ramp (‖x.2‖ - ρ) ≤ 1 := fun x =>
    mul_le_one₀ x.1.2.2 (ramp_nonneg _) (ramp_le_one _)
  have hFu : ∀ x, IsUnit (F x) := fun x => by
    rcases le_total ‖x.2‖ ρ with hk | hk
    · have e : F x = H x.2 := by
        simp [F, ramp_of_nonpos (show ‖x.2‖ - ρ ≤ 0 by linarith)]
      rw [e]
      exact h.isUnit _
    · exact isUnit_mix (h.isUnit x.2) (hρ _ hk) (hw0 x) (hw1 x)
  have hF : ∀ t, V.IsAdmissible fun k => F (t, k) := fun t => by
    have e := isAdmissible_add h h' (a := fun k => 1 - t * ramp (‖k‖ - ρ))
      (b := fun k => t * ramp (‖k‖ - ρ)) (f := id) (fun k => by rw [norm_neg])
      (fun k => by rw [norm_neg]) (fun _ => rfl) fun k =>
        ContinuousLinearMap.isUnit_iff_bijective.1 (hFu (t, k))
    exact e
  have hX : Tendsto (fun x : I × MomSpace d => Ring.inverse (H x.2) * H' x.2)
      (cocompact (I × MomSpace d)) (𝓝 1) := hlim.comp hsnd
  have hHF : Tendsto (fun x : I × MomSpace d => Ring.inverse (H x.2) * F x)
      (cocompact (I × MomSpace d)) (𝓝 1) :=
    tendsto_inverse_mul_mix (F := fun x : I × MomSpace d => H x.2) (G := fun x => H' x.2)
      (w := fun x => x.1 * ramp (‖x.2‖ - ρ)) (fun x => h.isUnit x.2) hw0 hw1 hX
  have hF' : Tendsto (fun x : I × MomSpace d => Ring.inverse (F x) * H' x.2)
      (cocompact (I × MomSpace d)) (𝓝 1) :=
    tendsto_inverse_mul_trans (fun x => h.isUnit x.2)
      (tendsto_inverse_mul_symm (fun x => h.isUnit x.2) hFu hHF) hX
  let G : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier) :=
    ⟨fun x => glue x.1 ρ H H' x.2, continuous_glue ⟨fun t : I => t, by fun_prop⟩ (.const _ ρ)
      (H.comp .snd) (H'.comp .snd)⟩
  let G' : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier) :=
    ⟨fun x => H' ((1 - x.1 : ℝ) • x.2), by fun_prop⟩
  have hG : ∀ t, V.IsAdmissible fun k => G (t, k) := fun t => by
    have e := isAdmissible_glue h h' hρ t
    exact e
  have hG' : ∀ t, V.IsAdmissible fun k => G' (t, k) := fun t => by
    have e := h'.comp (f := fun k : MomSpace d => (1 - t : ℝ) • k) fun k => smul_neg _ _
    exact e
  have hGlim : Tendsto (fun x : I × MomSpace d => Ring.inverse (G x) * G' x)
      (cocompact (I × MomSpace d)) (𝓝 1) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hsnd.eventually
      ((tendsto_norm_cocompact_atTop (E := MomSpace d)).eventually_ge_atTop (ρ + 2))] with x hx
    have e : G x = G' x := glue_of_two_le hx
    rw [e]
    exact Ring.inverse_mul_cancel _ (h'.isUnit _)
  refine ⟨⟨V, F.comp ((ContinuousMap.const _ 1).prodMk (.id _)), H', hF 1, h', tendsto_slice hF' 1⟩,
    gluedPair V h h' hρ, homotopic_of_path F (H'.comp .snd) hF (fun _ => h') hF' ?_ (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl, homotopic_of_path G G' hG hG' hGlim ?_ ?_ (fun _ => rfl) ?_⟩
  · intro k
    show H k = ((1 - ((0 : I) : ℝ) * ramp (‖k‖ - ρ) : ℝ) : ℂ) • H k +
      ((((0 : I) : ℝ) * ramp (‖k‖ - ρ) : ℝ) : ℂ) • H' k
    simp
  · intro k
    show ((1 - ((1 : I) : ℝ) * ramp (‖k‖ - ρ) : ℝ) : ℂ) • H k +
      ((((1 : I) : ℝ) * ramp (‖k‖ - ρ) : ℝ) : ℂ) • H' k = glue ((0 : I) : ℝ) ρ H H' k
    simp [glue]
  · intro k
    show H' k = H' ((1 - ((0 : I) : ℝ)) • k)
    simp
  · intro k
    show H' 0 = H' ((1 - ((1 : I) : ℝ)) • k)
    simp

/-- `P` is a direct sum of `Q` and `R`: an isometry carries the symmetries and both Hamiltonians of
`P` to the sums of those of `Q` and `R`. -/
def IsDirectSum (P Q R : AsymptoticPair L d) : Prop :=
  ∃ e : P.space.carrier ≃ₗᵢ[ℂ] WithLp 2 (Q.space.carrier × R.space.carrier),
    (∀ ε h v, e (P.space.timeReversalOp ε h v) = WithLp.toLp 2
      (Q.space.timeReversalOp ε h (e v).fst, R.space.timeReversalOp ε h (e v).snd)) ∧
    (∀ ε h v, e (P.space.particleHoleOp ε h v) = WithLp.toLp 2
      (Q.space.particleHoleOp ε h (e v).fst, R.space.particleHoleOp ε h (e v).snd)) ∧
    (∀ h v, e (P.space.chiralOp h v) = WithLp.toLp 2
      (Q.space.chiralOp h (e v).fst, R.space.chiralOp h (e v).snd)) ∧
    (∀ k v, e (P.fst k v) = WithLp.toLp 2 (Q.fst k (e v).fst, R.fst k (e v).snd)) ∧
    ∀ k v, e (P.snd k v) = WithLp.toLp 2 (Q.snd k (e v).fst, R.snd k (e v).snd)

/-- The phase of a direct sum. -/
lemma IsDirectSum.phase_eq {P Q R : AsymptoticPair L d} (h : P.IsDirectSum Q R) :
    P.phase = Q.phase + R.phase := by
  obtain ⟨e, hT, hC, hS, h1, h2⟩ := h
  obtain ⟨p, hp⟩ := exists_radius P.tendsto continuous_norm
  obtain ⟨q, hq⟩ := exists_radius Q.tendsto continuous_norm
  obtain ⟨r, hr⟩ := exists_radius R.tendsto continuous_norm
  let ρ := max p (max q r)
  rw [P.phase_eq (ρ := ρ) fun k hk => hp k ((le_max_left _ _).trans hk),
    Q.phase_eq (ρ := ρ) fun k hk => hq k (((le_max_left _ _).trans (le_max_right _ _)).trans hk),
    R.phase_eq (ρ := ρ) fun k hk => hr k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)]
  refine mk_directSum ⟨e, hT, hC, hS, fun k (v : P.space.carrier) => ?_, fun v => h2 0 v⟩
  show e (((1 - ramp (‖k‖ - ρ) : ℝ) : ℂ) • P.fst k v +
    ((ramp (‖k‖ - ρ) : ℝ) : ℂ) • P.snd ((1 - 1 * ramp (‖k‖ - ρ - 1)) • k) v) = _
  rw [map_add, map_smul, map_smul, h1, h2]
  rfl

/-- A pair of equal Hamiltonians has no phase. -/
lemma phase_self {V : ClassSpace L} {H : C(MomSpace d, V.carrier →L[ℂ] V.carrier)}
    (h : V.IsAdmissible H) (hlim) : phase ⟨V, H, H, h, h, hlim⟩ = 0 := by
  let G : C(I × MomSpace d, V.carrier →L[ℂ] V.carrier) :=
    ⟨fun x => H ((1 - x.1 : ℝ) • x.2), by fun_prop⟩
  have hG : ∀ t, V.IsAdmissible fun k => G (t, k) := fun t => by
    have e := h.comp (f := fun k : MomSpace d => (1 - t : ℝ) • k) fun k => smul_neg _ _
    exact e
  let R : MomentumPair L d :=
    ⟨V, .const _ (H 0), H 0, isAdmissible_zero h, isAdmissible_zero h, 0, fun _ _ => rfl⟩
  have e : Homotopic ⟨V, H, H, h, h, hlim⟩ R.toAsymptoticPair := by
    refine homotopic_of_path G G hG hG ?_ ?_ ?_ ?_ ?_
    · exact tendsto_nhds_of_eventually_eq (.of_forall fun x =>
        Ring.inverse_mul_cancel _ (h.isUnit _))
    · exact fun k => by simp [G]
    · exact fun k => by simp [G]
    · exact fun k => show H 0 = H ((1 - ((1 : I) : ℝ)) • k) by simp
    · exact fun k => show H 0 = H ((1 - ((1 : I) : ℝ)) • k) by simp
  rw [e.phase_eq, phase_toAsymptoticPair]
  exact mk_trivial fun _ => rfl

end AsymptoticPair

end AltlandZirnbauer
