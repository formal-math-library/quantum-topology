/-
Smooth convergence along small values of a parameter.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Coordinates

/-!
# Small parameters

A smooth family of maps converges smoothly along parameters tending to zero.  For a sequence of
families that vanish at parameter zero and are smooth in both variables near it, small enough
parameters give a sequence that tends to zero smoothly.

## Main results

* `BVTheory.tendstoSmoothly_of_family`: one family.
* `BVTheory.exists_tendstoSmoothly_diagonal`: a sequence of families.
-/

open scoped Manifold ContDiff Topology
open Set Filter SmoothFamily

noncomputable section

namespace BVTheory

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The derivatives of the slices are continuous near a point near which the function is
smooth. -/
theorem continuousAt_iteratedFDeriv_slice_of_contDiffOn {S : ℝ × P → ℝ} {O : Set (ℝ × P)}
    (hO : IsOpen O) (hS : ContDiffOn ℝ ∞ S O) {p : ℝ × P} (hp : p ∈ O) (i : ℕ) :
    ContinuousAt (fun q : ℝ × P => iteratedFDeriv ℝ i (fun y => S (q.1, y)) q.2) p := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hp)
  let b : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hS' : ContDiff ℝ ∞ fun q => b q * S q := by
    refine contDiff_iff_contDiffAt.mpr fun q => ?_
    by_cases hq : q ∈ O
    · exact b.contDiff.contDiffAt.mul (hS.contDiffAt (hO.mem_nhds hq))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : q ∉ tsupport b := fun h => hq (hball (b.tsupport_eq ▸ h))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with q' hq'
      simp [hq']
  refine (SmoothFamily.continuous_iteratedFDeriv_slice hS' i).continuousAt.congr ?_
  obtain ⟨W, hW1, hW, hpW⟩ := mem_nhds_iff.mp b.eventuallyEq_one
  filter_upwards [hW.mem_nhds hpW] with q hq
  refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ i).self_of_nhds
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hW.mem_nhds (show (q.1, id q.2) ∈ W from hq))] with y hy
  rw [show b (q.1, y) = 1 from hW1 hy, one_mul]

end

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X] [IsManifold IX ∞ X]
  {ι : Type*} [Fintype ι]

/-- **A smooth family converges smoothly** along parameters tending to zero. -/
theorem tendstoSmoothly_of_family {F : ℝ → X → ι → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod IX) 𝓘(ℝ, ι → ℝ) ∞ fun q : ℝ × X => F q.1 q.2)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (c : ι) :
    TendstoSmoothly IX (fun j x => F (t j) x c) fun x => F 0 x c := by
  have hsm : ∀ τ, ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun x => F τ x c := fun τ =>
    contMDiff_pi_space.mp (hF.comp (contMDiff_const.prodMk contMDiff_id)) c
  refine tendstoSmoothly_of_tendstoJets (fun j => hsm _) (hsm 0) fun d ρ hρ =>
    SmoothFamily.tendstoJets_iff.mpr fun i z₀ ε hε => ?_
  have hS : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => F q.1 (ρ q.2) c :=
    contMDiff_iff_contDiff.mp (contMDiff_pi_space.mp (hF.comp
      (contDiff_fst.contMDiff.prodMk (hρ.comp contDiff_snd.contMDiff))) c)
  have hD : Continuous fun q : ℝ × (Fin d → ℝ) =>
      ‖iteratedFDeriv ℝ i (fun y => F q.1 (ρ y) c) q.2 -
        iteratedFDeriv ℝ i (fun y => F 0 (ρ y) c) q.2‖ :=
    ((SmoothFamily.continuous_iteratedFDeriv_slice hS i).sub
      ((SmoothFamily.continuous_iteratedFDeriv_slice hS i).comp
        (continuous_const.prodMk continuous_snd))).norm
  refine ⟨Metric.closedBall z₀ 1, Metric.closedBall_mem_nhds _ one_pos, ht.eventually
    (p := fun τ => ∀ z ∈ Metric.closedBall z₀ 1,
      ‖iteratedFDeriv ℝ i (fun y => F τ (ρ y) c) z -
        iteratedFDeriv ℝ i (fun y => F 0 (ρ y) c) z‖ < ε) ?_⟩
  refine (isCompact_closedBall z₀ 1).eventually_forall_of_forall_eventually fun z _ => ?_
  exact (hD.tendsto (0, z)).eventually (Iio_mem_nhds (by simpa using hε))

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [SecondCountableTopology X]

/-- **A diagonal sequence.**  Families that vanish at parameter zero and are smooth near it are
smoothly small at small enough parameters. -/
theorem exists_tendstoSmoothly_diagonal
    (hcoord : ∀ x₀ : X, ∃ (e : X → A) (g : A → X) (χ : X → ℝ), ContMDiff IX 𝓘(ℝ, A) ∞ e ∧
      ContMDiff 𝓘(ℝ, A) IX ∞ g ∧ ContMDiff IX 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧
      ∀ x, χ x ≠ 0 → g (e x) = x)
    {q : ℕ → ℝ → X → ι → ℝ}
    (hq : ∀ j τ, τ ≠ 0 → ContMDiff IX 𝓘(ℝ, ι → ℝ) ∞ (q j τ)) (hq0 : ∀ j x, q j 0 x = 0)
    (hloc : ∀ j x, ∃ O : Set (ℝ × X), IsOpen O ∧ ((0 : ℝ), x) ∈ O ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod IX) 𝓘(ℝ, ι → ℝ) ∞ (fun r : ℝ × X => q j r.1 r.2) O) :
    ∃ t : ℕ → ℝ, (∀ j, t j ≠ 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ c, TendstoSmoothly IX (fun j x => q j (t j) x c) fun _ => 0 := by
  choose e g χ he hg hχ hχ1 hinv using hcoord
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds fun x =>
    interior_mem_nhds.mpr (show {y | χ x y = (1 : ℝ)} ∈ 𝓝 x from hχ1 x)
  obtain ⟨enum, henum⟩ := (countable_iff_exists_injective s).mp hs.to_subtype
  -- at each stage the derivatives are small for small parameters
  have hkey : ∀ (j : ℕ) (c : ι) (p : X) (l : ℕ) (R : ℝ), ∀ η > 0, ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ a ∈ Metric.closedBall (0 : A) R,
        ‖iteratedFDeriv ℝ l (fun y => q j τ (g p y) c) a‖ < η := by
    intro j c p l R η hη
    refine (isCompact_closedBall (0 : A) R).eventually_forall_of_forall_eventually fun a _ => ?_
    obtain ⟨O, hO, haO, hOs⟩ := hloc j (g p a)
    have hmap : Continuous fun r : ℝ × A => (r.1, g p r.2) :=
      continuous_fst.prodMk ((hg p).continuous.comp continuous_snd)
    have hS : ContDiffOn ℝ ∞ (fun r : ℝ × A => q j r.1 (g p r.2) c)
        ((fun r : ℝ × A => (r.1, g p r.2)) ⁻¹' O) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_pi_space.mp hOs c).comp
        (contDiff_fst.contMDiff.prodMk ((hg p).comp contDiff_snd.contMDiff)).contMDiffOn
          (subset_refl _))
    have hcont := continuousAt_iteratedFDeriv_slice_of_contDiffOn (hO.preimage hmap) hS
      (p := (0, a)) haO l
    refine hcont.norm.tendsto.eventually (Iio_mem_nhds ?_)
    show ‖iteratedFDeriv ℝ l (fun y => q j (0, a).1 (g p y) c) (0, a).2‖ < η
    rw [show (fun y => q j ((0 : ℝ), a).1 (g p y) c) = fun _ => (0 : ℝ) from
        funext fun y => by simp [hq0],
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hη
  -- the parameters
  have hex : ∀ j : ℕ, ∃ τ : ℝ, τ ≠ 0 ∧ |τ| ≤ 1 / (j + 1) ∧
      ∀ p : s, enum p ≤ j → ∀ c, ∀ l ∈ Finset.range (j + 1), ∀ a ∈ Metric.closedBall (0 : A) j,
        ‖iteratedFDeriv ℝ l (fun y => q j τ (g p y) c) a‖ < 1 / (j + 1) := by
    intro j
    have hfin : {p : s | enum p ≤ j}.Finite :=
      ((finite_Iic j).preimage henum.injOn).subset fun p hp => hp
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ p ∈ {p : s | enum p ≤ j}, ∀ c, ∀ l ∈ Finset.range (j + 1),
        ∀ a ∈ Metric.closedBall (0 : A) j,
          ‖iteratedFDeriv ℝ l (fun y => q j τ (g p y) c) a‖ < 1 / (j + 1) :=
      hfin.eventually_all.mpr fun p _ => eventually_all.mpr fun c =>
        (Finset.eventually_all _).mpr fun l _ => hkey j c p l j _ (by positivity)
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| ≤ 1 / ((j : ℝ) + 1) :=
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
        (eventually_le_nhds (by positivity))
    obtain ⟨τ, hτ, hτ', hτ0⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists.imp fun τ h =>
        And.intro h.1.1 (And.intro h.1.2 h.2)
    exact ⟨τ, hτ0, hτ', fun p hp => hτ p hp⟩
  choose t ht0 ht1 ht using hex
  refine ⟨t, ht0, squeeze_zero_norm ht1 tendsto_one_div_add_atTop_nhds_zero_nat, fun c =>
    tendstoSmoothly_of_tendstoJets (fun j => contMDiff_pi_space.mp (hq j _ (ht0 j)) c)
      contMDiff_const fun d ρ hρ => SmoothFamily.tendstoJets_iff.mpr fun i z₀ ε hε => ?_⟩
  obtain ⟨p, hp, hp'⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ (ρ z₀))
  have hpW : ρ z₀ ∈ interior {y | χ p y = (1 : ℝ)} := hp'
  have hG : ContDiff ℝ ∞ fun z => e p (ρ z) := contMDiff_iff_contDiff.mp ((he p).comp hρ)
  have hf : ∀ j, ContDiff ℝ ∞ fun a => q j (t j) (g p a) c := fun j =>
    contMDiff_iff_contDiff.mp (contMDiff_pi_space.mp ((hq j _ (ht0 j)).comp (hg p)) c)
  have hsmall : ∀ l : ℕ, ∀ δ > 0, ∃ U ∈ 𝓝 z₀, ∀ᶠ j in atTop, ∀ z ∈ U,
      ‖iteratedFDeriv ℝ l (fun a => q j (t j) (g p a) c) (e p (ρ z)) -
        iteratedFDeriv ℝ l (fun _ => (0 : ℝ)) (e p (ρ z))‖ < δ := by
    intro l δ hδ
    obtain ⟨R, hR⟩ := exists_nat_ge (‖e p (ρ z₀)‖ + 1)
    refine ⟨_, hG.continuous.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _), ?_⟩
    filter_upwards [eventually_ge_atTop (enum ⟨p, hp⟩), eventually_ge_atTop l,
      eventually_ge_atTop R,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_lt_nhds hδ)]
      with j hjp hjl hjR hjδ z hz
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply, sub_zero]
    refine (ht j ⟨p, hp⟩ hjp c l (Finset.mem_range.mpr (Nat.lt_succ_of_le hjl)) _ ?_).trans hjδ
    rw [mem_closedBall_zero_iff]
    have hjR' : (R : ℝ) ≤ j := by exact_mod_cast hjR
    exact (le_of_lt hz).trans (hR.trans hjR')
  obtain ⟨U, hU, hev⟩ := SmoothFamily.eventually_norm_iteratedFDeriv_comp_sub_lt hf contDiff_const
    hG hsmall i hε
  obtain ⟨W, hW1, hW, hzW⟩ := mem_nhds_iff.mp
    (hρ.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hpW))
  refine ⟨U ∩ W, Filter.inter_mem hU (hW.mem_nhds hzW), hev.mono fun j hj z hz => ?_⟩
  have heq : iteratedFDeriv ℝ i (fun y => q j (t j) (ρ y) c) z =
      iteratedFDeriv ℝ i (fun y => q j (t j) (g p (e p (ρ y))) c) z :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ (by
      filter_upwards [hW.mem_nhds hz.2] with y hy
      rw [hinv p (ρ y) (by
        rw [show χ p (ρ y) = (1 : ℝ) from interior_subset (s := {w | χ p w = (1 : ℝ)}) (hW1 hy)]
        exact one_ne_zero)]) i).self_of_nhds
  rw [heq]
  exact hj z hz.1

end BVTheory
