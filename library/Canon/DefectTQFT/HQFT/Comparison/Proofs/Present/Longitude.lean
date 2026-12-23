/-
The lanes of the link components bound off the graph.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnTube
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.FreePlaces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PathClasses

/-!
# The longitudes of a drawn surgery link

The vertical push-off of a component of a drawn surgery link with the blackboard framing is the
parallel of a round tube, so it bounds a meridian disc of a new solid torus, off the graph.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.deg_lane_loop`: the push-off has the degree one.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (tubeScale univBall_squash exists_surgeryMap_of_framing)
open Complex (I)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

variable (Q : GraphBraid P)

/-- Where the strands stand, a strand of the link is outside the band. -/
theorem componentSlot_outside (c : Fin Q.components) {θ : ℝ} (h : 0 ≤ Real.cos θ) :
    (drawnPoint Q.word (Q.componentSlot c) θ).re + 1 ≤ Q.first ∨
      ((Q.first + P.ports : ℕ) : ℝ) ≤ (drawnPoint Q.word (Q.componentSlot c) θ).re := by
  obtain ⟨j, hj⟩ := exists_abs_sub_le_of_cos_le (θ := θ) (a := Real.pi / 2)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using h)
  rw [drawnPoint_of_abs_sub_le Q.word _ j hj, Complex.natCast_re]
  set i := (strandPerm Q.word ^ j) (Q.componentSlot c) with hi
  by_contra hcon
  push Not at hcon
  have h₁ : Q.first < (i : ℕ) + 1 := by exact_mod_cast hcon.1
  have h₂ : (i : ℕ) < Q.first + P.ports := by exact_mod_cast hcon.2
  obtain ⟨a, ha⟩ := Q.exists_slot_eq (by omega : Q.first ≤ (i : ℕ)) h₂
  exact Q.componentSlot_off c a ⟨j, ha.symm⟩

/-- Near a strand of the link, not on it, the points are free. -/
theorem near_component_mem_drawnFree (c : Fin Q.components) {o : ℂ} (ho : o ≠ 0)
    (ho' : ‖o‖ ≤ 1 / 4) (θ : ℝ) :
    (drawnPoint Q.word (Q.componentSlot c) θ + o, θ) ∈
      drawnFree Q.word Q.first (Q.first + P.ports) := by
  refine add_mem_drawnFree ho (by linarith) ?_
  rcases lt_or_ge (Real.cos θ) (√2 / 2) with hc | hc
  · exact Or.inl hc
  · rcases Q.componentSlot_outside c (θ := θ) (le_trans (by positivity) hc) with h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- The strands of a component come back after as many turns as it has slots. -/
theorem drawnPoint_period (c : Fin Q.components) (θ : ℝ) :
    drawnPoint Q.word (Q.componentSlot c)
        (θ + (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℝ) *
          (2 * Real.pi)) = drawnPoint Q.word (Q.componentSlot c) θ := by
  rw [← Int.cast_natCast, Exact.drawnPoint_add_int_mul, zpow_natCast, Equiv.Perm.coe_pow,
    Function.iterate_minimalPeriod]

/-- **The push-off of a component bounds off the graph.** -/
theorem deg_lane_loop (hQ : Q.IsExact) (ρ : PathDegree ↥P.graph.supportᶜ G)
    (c : Fin Q.components) {u v : drawnFree Q.word Q.first (Q.first + P.ports)} (q : Path u v)
    (hq : ∀ t : unitInterval, (q t : ℂ × ℝ) =
      (drawnPoint Q.word (Q.componentSlot c)
          ((Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℝ) *
            (2 * Real.pi * t)) + ((-(1 / 20) : ℝ) : ℂ) * I,
        (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℝ) *
          (2 * Real.pi * t))) :
    (ρ.comap (Q.freePlace hQ)).deg q = 1 := by
  obtain ⟨T, ε, hε, hεle, hTo, hTlk, hT⟩ := exists_drawnTube Q.componentSlot_unique Q.link_eq
    (show (0 : ℝ) < 1 / 20 by norm_num)
  set N : Fin Q.components → ℕ :=
    fun i => Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot i) with hN
  set dp : Fin Q.components → ℝ → ℂ := fun i t =>
    drawnPoint Q.word (Q.componentSlot i) (N i * t) with hdp
  set T₁ : Knot.Tube Q.link := T.squash (fun _ => 1) fun _ => zero_le_one
  have hdisc : ∀ i (t : ℝ) (z : ℂ), pageDisc (Q.link i) (N i) (t, z) =
      spacePoint Q.slots (dp i t + ((-z.im : ℝ) + (-z.re : ℝ) * I : ℂ)) (N i * t) := fun i t z => by
    rw [pageDisc, Q.link_eq, drawnLoop, spacePoint, spacePoint, ← cyl_add]
    congr 1
    simp [pagePos, dp, N]
    constructor <;> ring
  have hT₁ : ∀ i (y : ℝ × ℂ), T₁ i y =
      pageDisc (Q.link i) (N i) (y.1, (tubeScale ε y.2 : ℂ) * y.2) := fun i y => by
    rw [show T₁ i y = T i (y.1, Knot.radialShrink 1 y.2) from rfl, hT, univBall_squash hε]
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing Q.isSurgeryMap T.toSphere hTo
    (fun i => (hQ.1 i).trans (hTlk i).symm) T₁.toSphere fun i y => rfl
  obtain ⟨-, -, h, r, s, hemb, -, -, hhs, -, -, hdet, hglue, -, hcore⟩ := hσ₀
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∃ p θ,
    (p, θ) ∈ drawnFree Q.word Q.first (Q.first + P.ports) ∧ y = spacePoint Q.slots p θ} with hΩ
  have hΩc : ∀ y ∈ Ω, Knot.stereoInv y ∈ Q.link.toSphere.complement := by
    rintro y ⟨p, θ, hp, rfl⟩
    exact Q.stereoInv_free_mem hp
  have hΩg : ∀ y ∈ Ω, Q.surgery (Knot.stereoInv y) ∈ P.graph.supportᶜ := by
    rintro y ⟨p, θ, hp, rfl⟩
    exact Q.surgery_free_notMem hQ hp
  have hnear : ∀ i t (o : ℂ), o ≠ 0 → ‖o‖ ≤ 1 / 4 →
      spacePoint Q.slots (dp i t + o) (N i * t) ∈ Ω := fun i t o ho ho' =>
    ⟨_, _, Q.near_component_mem_drawnFree i ho ho' _, rfl⟩
  have hball : ∀ i (y : ℝ × ℂ), ∃ o : ℂ, ‖o‖ < ε ∧ (o = 0 → y.2 = 0) ∧
      T i y = spacePoint Q.slots (dp i y.1 + o) (N i * y.1) := fun i y => by
    set v := OpenPartialHomeomorph.univBall (0 : ℂ) ε y.2 with hv
    have hvε : ‖v‖ < ε := by
      have := (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
        (show y.2 ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ε).source by simp)
      rwa [OpenPartialHomeomorph.univBall_target _ hε, Metric.mem_ball, dist_zero_right] at this
    refine ⟨(-v.im : ℝ) + (-v.re : ℝ) * I, ?_, fun e => ?_, by rw [hT]; exact hdisc i y.1 v⟩
    · refine lt_of_eq_of_lt ?_ hvε
      rw [Complex.norm_add_mul_I, Complex.norm_eq_sqrt_sq_add_sq, neg_sq, neg_sq, add_comm]
    · have h0 : v = 0 := by
        apply Complex.ext
        · simpa using congrArg Complex.im e
        · simpa using congrArg Complex.re e
      rw [hv, Kirby.univBall_zero_apply hε] at h0
      have hne : ((ε * (√(1 + ‖y.2‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by positivity)
      exact (mul_eq_zero.1 h0).resolve_left hne
  -- the changed surgery map keeps the graph off the free points
  have hoff : ∀ y ∈ Ω, σ₀ (Knot.stereoInv y) ∈ P.graph.supportᶜ := fun y hy hs => by
    obtain ⟨p, θ, hm, e, -⟩ := Q.exists_of_mem_support hQ hs
    set y' := spacePoint Q.slots p θ with hy'
    have hg : Q.surgery (Knot.stereoInv y') ∈ P.graph.support := e ▸ hs
    have hout : ∀ i z, T.toSphere i z ≠ Knot.stereoInv y' := fun i z ez => by
      obtain ⟨o, ho, ho0, eo⟩ := hball i z
      rcases eq_or_ne o 0 with ho' | ho'
      · rw [Knot.Link.mem_complement] at hm
        refine hm i z.1 ((T.toSphere.core i z.1).symm.trans ?_)
        rw [show ((z.1, 0) : ℝ × ℂ) = z from Prod.ext rfl (ho0 ho').symm]
        exact ez
      · have e₁ : T i z = y' := Knot.stereoInv_injective ez
        rw [← e₁, eo] at hg
        exact hΩg _ (hnear i z.1 o ho' (by linarith)) hg
    have key := hemb.injective (a₁ := ⟨_, hΩc y hy⟩) (a₂ := ⟨_, hm⟩)
      (e.trans (hagree _ hout).symm)
    rw [Knot.stereoInv_injective (congrArg Subtype.val key)] at hy
    exact hΩg _ hy hg
  have hneg : ∀ η : ℝ, 0 < η → η ≤ 1 / 20 → ((-η : ℝ) : ℂ) * I ≠ 0 ∧
      ‖((-η : ℝ) : ℂ) * I‖ ≤ 1 / 4 := fun η h0 h1 => by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) Complex.I_ne_zero, ?_⟩
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_neg, Real.norm_of_nonneg h0.le]
    linarith
  -- the disc of the new solid torus
  have hr : r c = -1 := by
    have := hdet c
    simp only [Pi.zero_apply, Pi.one_apply] at this
    linarith
  have hdisc_eq : ∀ (u₀ θ : ℝ) (hy : T₁ c (θ, (Real.exp u₀ : ℂ)) ∈ Ω),
      σ₀ (Knot.stereoInv (T₁ c (θ, (Real.exp u₀ : ℂ)))) =
        h c (0, Complex.exp ((u₀ : ℂ) + (θ : ℂ) * I)) := fun u₀ θ hy => by
    refine hglue c ⟨_, hΩc _ hy⟩ 0 u₀ θ ?_
    show Knot.stereoInv _ = Knot.stereoInv (T₁ c _)
    simp [Complex.ofReal_exp]
  have hT₁mem : ∀ θ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 20 ∧ η = tubeScale ε (R : ℂ) * R ∧
      T₁ c (θ, (R : ℂ)) = spacePoint Q.slots (dp c θ + ((-η : ℝ) : ℂ) * I) (N c * θ) ∧
      T₁ c (θ, (R : ℂ)) ∈ Ω := fun θ R hR => by
    have hη0 : 0 < tubeScale ε (R : ℂ) * R := by
      unfold tubeScale
      positivity
    have hη1 : tubeScale ε (R : ℂ) * R ≤ ε := by
      rw [tubeScale, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_assoc]
      refine mul_le_of_le_one_right hε.le ?_
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact (Real.le_sqrt hR.le (by positivity)).2 (by nlinarith)
    have e : T₁ c (θ, (R : ℂ)) =
        spacePoint Q.slots (dp c θ + ((-(tubeScale ε (R : ℂ) * R) : ℝ) : ℂ) * I) (N c * θ) := by
      rw [hT₁, hdisc]
      simp
    exact ⟨_, hη0, hη1.trans hεle, rfl, e,
      e ▸ hnear c θ _ (hneg _ hη0 (hη1.trans hεle)).1 (hneg _ hη0 (hη1.trans hεle)).2⟩
  have hdiscmem : ∀ z : ℂ, h c (0, z) ∈ P.graph.supportᶜ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · intro hs
      obtain ⟨p, θ, hm, e, -⟩ := Q.exists_of_mem_support hQ hs
      refine hcore c 0 ⟨⟨_, hm⟩, ?_⟩
      refine (hagree _ fun i y ey => ?_).trans e.symm
      obtain ⟨o, ho, ho0, eo⟩ := hball i y
      rcases eq_or_ne o 0 with ho' | ho'
      · rw [Knot.Link.mem_complement] at hm
        refine hm i y.1 ((T.toSphere.core i y.1).symm.trans ?_)
        rw [show ((y.1, 0) : ℝ × ℂ) = y from Prod.ext rfl (ho0 ho').symm]
        exact ey
      · have e₁ : T i y = spacePoint Q.slots p θ := Knot.stereoInv_injective ey
        rw [e, ← e₁, eo] at hs
        exact hΩg _ (hnear i y.1 o ho' (by linarith)) hs
    · obtain ⟨η, -, -, -, -, hy⟩ := hT₁mem (Complex.arg z) ‖z‖ (norm_pos_iff.2 hz)
      have hexp : Complex.exp ((Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * I) = z := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz)]
        exact Complex.norm_mul_exp_arg_mul_I z
      have e := hdisc_eq (Real.log ‖z‖) (Complex.arg z) (by
        rwa [Real.exp_log (norm_pos_iff.2 hz)])
      rw [hexp, Real.exp_log (norm_pos_iff.2 hz)] at e
      exact e ▸ hoff _ hy
  let disc : C(ℂ, ↥P.graph.supportᶜ) :=
    ⟨fun z => ⟨h c (0, z), hdiscmem z⟩, ((hhs c).continuous.comp (by fun_prop)).subtype_mk _⟩
  -- the annulus of vertical push-offs
  obtain ⟨e', he'0, he'1, he'eq, -, -⟩ := hT₁mem 0 1 one_pos
  let V : Set (ℝ × ℝ) := univ ×ˢ Icc e' (1 / 20)
  have : ContractibleSpace V :=
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod (convex_Icc e' (1 / 20))).contractibleSpace
      ⟨(0, e'), mem_univ _, le_rfl, he'1⟩
  have hV : ∀ y : V, spacePoint Q.slots (dp c (y : ℝ × ℝ).1 + ((-(y : ℝ × ℝ).2 : ℝ) : ℂ) * I)
      (N c * (y : ℝ × ℝ).1) ∈ Ω := fun y => by
    have hy := hneg _ (lt_of_lt_of_le he'0 y.2.2.1) y.2.2.2
    exact hnear c _ _ hy.1 hy.2
  have hdpc : Continuous (dp c) :=
    (continuous_drawnPoint Q.word (Q.componentSlot c)).comp (by fun_prop)
  let A : C(V, ↥P.graph.supportᶜ) :=
    ⟨fun y => ⟨σ₀ (Knot.stereoInv _), hoff _ (hV y)⟩, by
      refine Continuous.subtype_mk ?_ _
      refine hemb.continuous.comp (f := fun y : V =>
        (⟨_, hΩc _ (hV y)⟩ : Q.link.toSphere.complement)) (Continuous.subtype_mk ?_ _)
      refine Knot.isOpenEmbedding_stereoInv.continuous.comp ?_
      exact (contDiff_cyl ((contDiff_pagePos Q.slots).comp contDiff_fst)
        contDiff_snd).continuous.comp (f := fun y : V =>
          ((dp c (y : ℝ × ℝ).1 + ((-(y : ℝ × ℝ).2 : ℝ) : ℂ) * I, (N c : ℝ) * (y : ℝ × ℝ).1) :
            ℂ × ℝ)) (by fun_prop)⟩
  have he20 : (1 / 20 : ℝ) ∈ Icc e' (1 / 20) := ⟨he'1, le_rfl⟩
  have hes : e' ∈ Icc e' (1 / 20) := ⟨le_rfl, he'1⟩
  let pt : ℝ → ∀ η, η ∈ Icc e' (1 / 20) → V := fun t η hη => ⟨(t, η), mem_univ _, hη⟩
  let hor : ∀ η (hη : η ∈ Icc e' (1 / 20)), Path (pt 0 η hη) (pt (2 * Real.pi) η hη) :=
    fun η hη => ⟨⟨fun t => pt (2 * Real.pi * t) η hη, by fun_prop⟩, by simp, by simp⟩
  let ver : ∀ t : ℝ, Path (pt t e' hes) (pt t (1 / 20) he20) := fun t =>
    ⟨⟨fun s => pt t (e' + (s : ℝ) * (1 / 20 - e'))
      ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, by fun_prop⟩, by simp [pt], by simp [pt]⟩
  let P₀ := potential ρ A (pt 0 e' hes)
  have hturn : ∀ η : ℝ, spacePoint Q.slots (dp c (2 * Real.pi) + ((-η : ℝ) : ℂ) * I)
      (N c * (2 * Real.pi)) =
        spacePoint Q.slots (dp c 0 + ((-η : ℝ) : ℂ) * I) (N c * 0) := fun η => by
    have e := Q.drawnPoint_period c 0
    rw [zero_add] at e
    simp only [dp, mul_zero, hN, e]
    have := spacePoint_add_int_mul (n := Q.slots)
      (drawnPoint Q.word (Q.componentSlot c) 0 + ((-η : ℝ) : ℂ) * I) 0
      (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c) : ℤ)
    simpa using this
  have hsides : (P₀ (pt 0 e' hes))⁻¹ * P₀ (pt 0 (1 / 20) he20) =
      (P₀ (pt (2 * Real.pi) e' hes))⁻¹ * P₀ (pt (2 * Real.pi) (1 / 20) he20) := by
    rw [← deg_comap_eq_potential ρ A (pt 0 e' hes) (ver 0),
      ← deg_comap_eq_potential ρ A (pt 0 e' hes) (ver (2 * Real.pi)), PathDegree.comap_deg,
      PathDegree.comap_deg]
    exact ρ.deg_eq_of_apply_eq _ _ fun s => Subtype.ext
      (congrArg (fun y => σ₀ (Knot.stereoInv y)) (hturn _).symm)
  have hinner : (P₀ (pt 0 e' hes))⁻¹ * P₀ (pt (2 * Real.pi) e' hes) = 1 := by
    rw [← deg_comap_eq_potential ρ A (pt 0 e' hes) (hor e' hes)]
    refine deg_eq_one_of_loop ρ disc _ (a := (1 : ℂ))
      ⟨⟨fun t => Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * I), by fun_prop⟩, by simp, by
        simp [Complex.exp_two_pi_mul_I]⟩ fun t => Subtype.ext ?_
    obtain ⟨η, -, -, hη, hsp, hmem⟩ := hT₁mem (2 * Real.pi * t) 1 one_pos
    have heq : η = e' := hη.trans he'eq.symm
    rw [heq] at hsp
    have e := hdisc_eq 0 (2 * Real.pi * t) (by simpa using hmem)
    rw [Real.exp_zero, hsp, Complex.ofReal_zero, zero_add] at e
    exact e
  rw [PathDegree.comap_deg, deg_eq_potential ρ A (pt 0 e' hes) _ (hor (1 / 20) he20) fun t =>
    Subtype.ext ?_]
  · show (P₀ (pt 0 (1 / 20) he20))⁻¹ * P₀ (pt (2 * Real.pi) (1 / 20) he20) = 1
    have hb : P₀ (pt (2 * Real.pi) e' hes) = P₀ (pt 0 e' hes) := (inv_mul_eq_one.1 hinner).symm
    rw [hb] at hsides
    rw [← mul_left_cancel hsides, inv_mul_cancel]
  · show Q.surgery (Knot.stereoInv (spacePoint Q.slots (q t : ℂ × ℝ).1 (q t : ℂ × ℝ).2)) =
      σ₀ (Knot.stereoInv _)
    rw [hq]
    refine (hagree _ fun i z ez => ?_).symm
    obtain ⟨o, ho, ho0, eo⟩ := hball i z
    set θ : ℝ := (N c : ℝ) * (2 * Real.pi * t) with hθ
    have e₂ : spacePoint Q.slots (dp i z.1 + o) (N i * z.1) =
        spacePoint Q.slots (dp c (2 * Real.pi * t) + ((-(1 / 20) : ℝ) : ℂ) * I) θ :=
      eo.symm.trans (Knot.stereoInv_injective ez)
    have hre := Exact.drawnPoint_re_mem Q.word (Q.componentSlot i) (N i * z.1)
    have hre' := Exact.drawnPoint_re_mem Q.word (Q.componentSlot c) θ
    obtain ⟨hp, j, hj⟩ := eq_of_spacePoint_eq
      (show (dp i z.1 + o).re ≤ Q.slots by
        have := abs_le.1 ((Complex.abs_re_le_norm o).trans ho.le)
        simp only [Complex.add_re, dp]
        linarith)
      (show (dp c (2 * Real.pi * t) + ((-(1 / 20) : ℝ) : ℂ) * I).re < Q.slots by
        simp [dp, ← hθ]
        linarith) e₂
    have hdpi : dp i z.1 = drawnPoint Q.word ((strandPerm Q.word ^ j) (Q.componentSlot i)) θ := by
      simp only [dp, hj, Exact.drawnPoint_add_int_mul]
    have hnorm : ‖((-(1 / 20) : ℝ) : ℂ) * I‖ = 1 / 20 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I]
      norm_num
    rcases eq_or_ne ((strandPerm Q.word ^ j) (Q.componentSlot i)) (Q.componentSlot c) with
      hk | hk
    · rw [hdpi, hk] at hp
      rw [add_left_cancel hp, hnorm] at ho
      linarith
    · have h1 := Exact.one_le_norm_drawnPoint_sub Q.word hk θ
      rw [← hdpi] at h1
      have h2 : dp i z.1 - drawnPoint Q.word (Q.componentSlot c) θ =
          ((-(1 / 20) : ℝ) : ℂ) * I - o := by
        have e3 : dp c (2 * Real.pi * t) = drawnPoint Q.word (Q.componentSlot c) θ := rfl
        rw [e3] at hp
        linear_combination hp
      rw [h2] at h1
      have := norm_sub_le (((-(1 / 20) : ℝ) : ℂ) * I) o
      rw [hnorm] at this
      linarith

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
