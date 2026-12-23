import Canon.CobordismProgram.Noncompact.Proofs.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Moved

/-!
# Moves in boxes which keep surfaces rising

A small function added to the last time in a box of orbits along which the last time is convex
keeps the surface rising at every time of the move: in the box along the orbits, and elsewhere as
nothing moves there.

## Main results

* `CobordismProgram.Noncompact.exists_scaledMove`: the members of a move made gradually.
* `CobordismProgram.Noncompact.exists_risingBoxMove`: time and labels changed in a convex box.
-/

open CategoryTheory Set Filter Metric Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionOne (pullField pullFamily fibre_total_pullFamily)
open CobordismLow.DimensionTwo (dirDeriv isSmoothAlongFibres_dirDeriv)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam Move IsChartBound exists_smallMove)
open CobordismLow.Opens (value)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}

/-- **A move made gradually.** A small change of the coordinates supported over parameters away
from the boundary is made by a deformation which fixes the boundary and whose members are the
images of those of the family under the scaled changes. -/
theorem exists_scaledMove (hN : IsChartBound x.family N)
    {T : Set (Coords N × TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (q.1.2, q.2) ∈ x.family.intervals.box) :
    ∃ ε > 0, ∀ g : Coords N × TopologicalSimplex b.len → Coords N,
      IsSmoothAlongFibres g univ → (∀ q ∉ T, g q = 0) →
      (∀ q, ‖g q‖ ≤ ε ∧ ‖fibreDeriv g q‖ ≤ ε) →
      ∀ P₁ : Set (TopologicalSimplex b.len), (∀ s ∈ P₁, ∀ j, s j ≠ 0) →
        (∀ q, g q ≠ 0 → q.2 ∈ P₁) →
        ∃ (F : Move 2 N (TopologicalSimplex b.len)) (hF : F.Fits x.1)
          (G : Tower.Deformation x (Move.moveField x hF)), F.change = g ∧
          G.FixesOver {s | ∃ j, s j = 0} ∧
          ∀ s r, fibre (G.member s r).family.total (stdSimplex.vertex 0) =
            (fun e ↦ e + inclLinear 2 N ((r : ℝ) • g (projLinear 2 N e, s))) ''
              fibre x.family.total s := by
  obtain ⟨ε, hε, hsmall⟩ := exists_smallMove x.family hN hT hTbox
  refine ⟨ε, hε, fun g hg hgT hgε P₁ hbd hgP ↦ ?_⟩
  let ramp : ℝ → ℝ := fun θ ↦ min 1 (max 0 θ)
  have hramp : ∀ θ, |ramp θ| ≤ 1 := fun θ ↦
    abs_le.2 ⟨neg_one_lt_zero.le.trans (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
  let gu : Coords N × (TopologicalSimplex b.len × ℝ) → Coords N := fun q ↦
    ramp q.2.2 • g (q.1, q.2.1)
  have hgu : IsSmoothAlongFibres gu univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff_param (g := fun v : Coords N × ℝ ↦ v.2) contDiff_snd
      (show Continuous fun w : TopologicalSimplex b.len × ℝ ↦ ramp w.2 by fun_prop) univ)
    ((hg.pullback (g := fun w : TopologicalSimplex b.len × ℝ ↦ w.1) continuous_fst).mono (by simp))
  obtain ⟨Fu, hFu, hfit⟩ := hsmall (⟨Prod.fst, continuous_fst⟩ : C(TopologicalSimplex b.len × ℝ, _))
    gu hgu (fun q hq ↦ by simp [gu, hgT (q.1, q.2.1) hq])
    (fun q ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).1)
    fun q ↦ by
      rw [show fibreDeriv gu q = ramp q.2.2 • fibreDeriv g (q.1, q.2.1) from
        fderiv_fun_const_smul ((hg.hasFDerivAt (q := (q.1, q.2.1)) trivial).differentiableAt)
          (ramp q.2.2), norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).2
  obtain ⟨G, hG, -⟩ := Tower.exists_moveDeformation x Fu
    (fun e s ↦ by simp [hFu, gu, ramp]) hfit (ContinuousMap.const _ 1)
  let w := fun (a : SimplexCategory) u (r : C(TopologicalSimplex a.len, I)) ↦
    Tower.scaledValues (A := ℝ) (ContinuousMap.const (TopologicalSimplex b.len) 1) u r
  have hchange : ∀ a u r, (Fu.pull (w a u r)).change = fun q ↦
      (r q.2 : ℝ) • g (q.1, u q.2) := fun a u r ↦ funext fun q ↦ by
    show Fu.change (q.1, (u q.2, (r q.2 : ℝ) • (1 : ℝ))) = _
    rw [hFu]
    simp [gu, ramp, max_eq_right (r q.2).2.1, min_eq_right (r q.2).2.2]
  have hfix : G.FixesOver {s | ∃ j, s j = 0} := fun s hs Q hQ s' hs' r ↦ by
    obtain rfl : s' = s := hs'
    have e : G.member s' r = atParam x s' := by
      refine (hG _ _ _).trans (Generic.moveField_eq_self _ _ fun q ↦ ?_)
      refine (congrFun (hchange _ (ContinuousMap.const _ s') (ContinuousMap.const _ r)) q).trans ?_
      have h0 : g (q.1, s') = 0 := by_contra fun h ↦ hs.elim (hbd s' (hgP _ h))
      simp [h0]
    exact e ▸ hQ
  have hmem : ∀ s r, fibre (G.member s r).family.total (stdSimplex.vertex 0) =
      (fun e ↦ e + inclLinear 2 N ((r : ℝ) • g (projLinear 2 N e, s))) ''
        fibre x.family.total s := fun s r ↦ by
    let u : C(TopologicalSimplex (SimplexCategory.mk 0).len, TopologicalSimplex b.len) :=
      ContinuousMap.const _ s
    have hap : ∀ p, (Fu.pull (w _ u (ContinuousMap.const _ r))).apply p =
        (p.1 + inclLinear 2 N ((r : ℝ) • g (projLinear 2 N p.1, s)), p.2) := fun p ↦ by
      simp [Move.apply, hchange, u]
    have htot : (G.member s r).family.total =
        (Fu.pull (w _ u (ContinuousMap.const _ r))).apply '' (pullFamily u x.family).total := by
      rw [show G.member s r = _ from hG _ _ _]
      exact (hfit _ _).total_moveFamily
    ext e
    show (e, stdSimplex.vertex 0) ∈ (G.member s r).family.total ↔ _
    rw [htot]
    constructor
    · rintro ⟨p, hp, he⟩
      rw [hap] at he
      refine ⟨p.1, ?_, congrArg Prod.fst he⟩
      have hp' : p.1 ∈ fibre (pullFamily u x.family).total p.2 := hp
      rwa [fibre_total_pullFamily] at hp'
    · rintro ⟨e', he', rfl⟩
      refine ⟨(e', stdSimplex.vertex 0), ?_, hap _⟩
      show e' ∈ fibre (pullFamily u x.family).total _
      rwa [fibre_total_pullFamily]
  obtain ⟨hF', heq⟩ := exists_moveField_eq
    (show pullField (ContinuousMap.id _) x = x from
      StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)
    (hfit b (w b (ContinuousMap.id _) (ContinuousMap.const _ 1)))
  revert G
  rw [heq]
  intro G _ hfix hmem
  refine ⟨_, hF', G, ?_, hfix, hmem⟩
  rw [hchange]
  funext q
  simp

variable {W : Set (Coords N × TopologicalSimplex b.len)}
  {f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N}

/-- **A convex box moved keeps rising.** The image of a rising member under a change which is a
function of the coordinates in a box along which the last time stays convex, and nothing outside
a square of it, is rising. -/
theorem isRisingAt_boxMoved (hf : IsFrameExtension x W f) (hN : IsChartBound x.family N)
    (hx : IsRising x.family) (B : OrbitBox x W f) {R : ℝ} (hR : R < B.radius)
    {P₁ : Set (TopologicalSimplex b.len)} (hP₁B : P₁ ⊆ B.params)
    {g : Coords N × TopologicalSimplex b.len → Coords N}
    {h : (ℝ × ℝ) × TopologicalSimplex b.len → ℝ} (hh : IsSmoothAlongFibres h univ)
    (hon : ∀ q ∈ ball 0 B.radius ×ˢ B.params, g (B.chart q, q.2) = (0, Pi.single 1 (h q)))
    (hoff : ∀ p ∉ B.square R P₁, inclPoint N p ∈ x.family.total →
      ∀ᶠ e in 𝓝 p.1, g (e, p.2) = 0)
    {θ : ℝ} (hpos : ∀ q ∈ closedBall 0 R ×ˢ P₁,
      0 < orbitSecond f (B.chart q, q.2) + θ * dirDeriv (dirDeriv h (1, 0)) (1, 0) q)
    {s : TopologicalSimplex b.len} {e : Ambient 2} (he : e ∈ fibre x.family.total s) :
    IsRisingAt
      ((fun e ↦ e + inclLinear 2 N (θ • g (projLinear 2 N e, s))) '' fibre x.family.total s)
      (e + inclLinear 2 N (θ • g (projLinear 2 N e, s))) := by
  obtain ⟨⟨z, s'⟩, hz⟩ := exists_inclPoint (hN.zero (e, s) he)
  obtain ⟨hze, rfl⟩ : inclLinear 2 N z = e ∧ s' = s := by
    rw [inclPoint_eq] at hz
    exact Prod.ext_iff.1 hz
  have hpe : projLinear 2 N e = z := by rw [← hze, projLinear_inclLinear]
  have hmem : inclPoint N (z, s') ∈ x.family.total := by rw [hz]; exact he
  by_cases hzS : (z, s') ∈ B.square R P₁
  · -- along the orbit through the point
    obtain ⟨⟨⟨a₁, a₂⟩, p⟩, hq, hqe⟩ := hzS
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hqe
    let line : ℝ → (ℝ × ℝ) × TopologicalSimplex b.len := fun r ↦ ((a₁ + r, a₂), p)
    have hline : Continuous line := by fun_prop
    have hU : IsOpen (ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) := isOpen_ball.prod B.isOpen_params
    have hq₀ : line 0 ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
      ⟨closedBall_subset_ball hR (by simpa [line] using hq.1), hP₁B hq.2⟩
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
      hline.continuousAt.eventually (hU.mem_nhds hq₀)
    let γ : ℝ → Coords N := fun r ↦ B.chart (line r) + (0, Pi.single 1 (θ * h (line r)))
    have hgr : ∀ r, line r ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params →
        inclLinear 2 N (γ r) = inclLinear 2 N (B.chart (line r)) +
          inclLinear 2 N (θ • g (projLinear 2 N (inclLinear 2 N (B.chart (line r))), p)) :=
      fun r hr ↦ by
      rw [← map_add, projLinear_inclLinear,
        show g (B.chart (line r), p) = _ from hon (line r) hr]
      simp only [γ, Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul]
    have hlin : ContDiff ℝ ∞ fun r : ℝ ↦ ((a₁ + r, a₂) : ℝ × ℝ) := by fun_prop
    have hγ : ContDiffAt ℝ ∞ γ 0 :=
      (ContDiffAt.comp (g := fun e ↦ B.chart (e, p)) 0 (B.isSmoothAlongFibres_chart.1 (line 0) hq₀)
        hlin.contDiffAt).add
        (((ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin 2 → ℝ)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1)).contDiff.contDiffAt.comp 0
            ((contDiffAt_const (c := θ)).mul
              (ContDiffAt.comp (g := fun e ↦ h (e, p)) 0 (hh.1 (line 0) trivial) hlin.contDiffAt)))
    have hd₁ : ∀ r, line r ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params →
        HasDerivAt (fun r ↦ (γ r).2 1)
          ((f (B.chart (line r), p) 1).2 1 + θ * dirDeriv h (1, 0) (line r)) r := fun r hr ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ ((a₁ + r, a₂) : ℝ × ℝ)) (1, 0) r :=
        ((hasDerivAt_id r).const_add a₁).prodMk (hasDerivAt_const r a₂)
      have h₁ := (lastTimeLinear N).hasFDerivAt.comp_hasDerivAt r
        ((B.hasDerivAt_line hr.1 hr.2).comp_const_add a₁ r)
      have h₂ := ((hh.hasFDerivAt (q := line r) trivial).comp_hasDerivAt r hl).const_mul θ
      refine (h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      simp [γ, line, lastTimeLinear]
    have hd₂ : HasDerivAt (fun r ↦ (f (B.chart (line r), p) 1).2 1 + θ * dirDeriv h (1, 0) (line r))
        (orbitSecond f (B.chart (line 0), p) +
          θ * dirDeriv (dirDeriv h (1, 0)) (1, 0) (line 0)) 0 := by
      have hl : HasDerivAt (fun r : ℝ ↦ ((a₁ + r, a₂) : ℝ × ℝ)) (1, 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add a₁).prodMk (hasDerivAt_const 0 a₂)
      have hF : DifferentiableAt ℝ (fun z ↦ (f (z, p) 1).2 1) (B.chart (line 0)) :=
        (contDiffAt_pi.1 (contDiffAt_pi.1 (hf.2.1.1 _ (B.domain_subset (B.mem_domain _ hq₀)))
          1).snd 1).differentiableAt (by simp)
      have h₁ := hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((B.hasDerivAt_line hq₀.1 hq₀.2).comp_const_add a₁ 0)
      have h₂ := (((isSmoothAlongFibres_dirDeriv isOpen_univ hh (1, 0)).hasFDerivAt
        (q := line 0) trivial).comp_hasDerivAt 0 hl).const_mul θ
      exact h₁.add h₂
    refine ⟨fun r ↦ inclLinear 2 N (γ r), ?_, hev.mono fun r hr ↦
        ⟨_, show inclLinear 2 N (B.chart (line r)) ∈ fibre x.family.total p by
          have := B.mem_total (line r) hr
          rwa [inclPoint_eq] at this, (hgr r hr).symm⟩,
      fun j ↦ ?_, ?_, ?_⟩
    · show inclLinear 2 N (γ 0) = _
      rw [hgr 0 hq₀, ← hze]
      simp [line]
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
        ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin 2 → ℝ)).comp
          (inclLinear 2 N))).contDiff.contDiffAt.comp 0 hγ
    · exact hγ.snd
    · have h₂ := hd₂.congr_of_eventuallyEq (hev.mono fun r hr ↦ (hd₁ r hr).deriv)
      rw [show (fun r ↦ (inclLinear 2 N (γ r)).2 1) = fun r ↦ (γ r).2 1 from rfl,
        iteratedDeriv_succ, iteratedDeriv_one, h₂.deriv]
      simpa [line] using hpos _ hq
  · -- nothing moves near the point
    have h0 := hoff _ hzS hmem
    have he0 : e + inclLinear 2 N (θ • g (projLinear 2 N e, s')) = e := by
      rw [hpe, h0.self_of_nhds]
      simp
    rw [he0]
    refine (hx (e, s') he).mono ?_
    have hproj : ContinuousAt (projLinear 2 N) e := (projLinear 2 N).continuous.continuousAt
    filter_upwards [hproj.eventually (show ∀ᶠ y in 𝓝 (projLinear 2 N e), g (y, s') = 0 by
      rw [hpe]; exact h0)] with y hy hyT
    exact ⟨y, hyT, by simp [hy]⟩

/-- **Time and labels changed in a convex box.** A small function of the coordinates of a box of
orbits along which the last time is convex is added to the last time, and any change of the labels
is made, by a deformation which fixes the boundary and keeps the surfaces rising. -/
theorem exists_risingBoxMove (hN : IsChartBound x.family N) (hf : IsFrameExtension x W f)
    (hx : IsRising x.family)
    {U : Set (Coords N × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U) (B : OrbitBox x W f) {R : ℝ} (hR : R < B.radius)
    {P₁ : Set (TopologicalSimplex b.len)} (hP₁ : IsCompact P₁) (hP₁B : P₁ ⊆ B.params)
    (hbd : ∀ s ∈ P₁, ∀ j, s j ≠ 0)
    (hpos : ∀ q ∈ closedBall 0 R ×ˢ P₁, 0 < orbitSecond f (B.chart q, q.2)) :
    ∃ ε > 0, ∀ h : (ℝ × ℝ) × TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres h univ →
      (∀ q ∉ closedBall 0 R ×ˢ P₁, h q = 0) →
      (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε ∧ |dirDeriv (dirDeriv h (1, 0)) (1, 0) q| ≤ ε) →
      ∀ c : (ℝ × ℝ) × TopologicalSimplex b.len → ℝ × ℝ,
        ContinuousOn c (ball 0 B.radius ×ˢ B.params) →
        (∀ q ∉ closedBall 0 R ×ˢ P₁, c q = 0) →
        ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
          (F : Move 2 N (TopologicalSimplex b.len))
          (W' : Set (Coords N × TopologicalSimplex b.len))
          (f' : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N),
          G.FixesOver {s | ∃ j, s j = 0} ∧ G.KeepsOver (fun z ↦ IsRising z.family) univ ∧
          IsMovedExtension F x W f y W' f' ∧
          criticalSet y N ⊆ (fun q ↦ (F.chartMap q, q.2)) '' U ∧
          (∀ q ∈ ball 0 B.radius ×ˢ B.params,
            F.change (B.chart q, q.2) = (0, Pi.single 1 (h q))) ∧
          (∀ q ∈ ball 0 B.radius ×ˢ B.params, ∀ hx hy,
            (value y ⟨inclPoint N (F.chartMap (B.chart q, q.2), q.2), hy⟩).2 =
              (value x ⟨inclPoint N (B.chart q, q.2), hx⟩).2 + c q) ∧
          ∀ p ∉ B.square R P₁, inclPoint N p ∈ x.family.total →
            (∀ᶠ e in 𝓝 p.1, F.change (e, p.2) = 0) ∧ ∀ hx hy,
              (value y ⟨inclPoint N (F.chartMap p, p.2), hy⟩).2 =
                (value x ⟨inclPoint N p, hx⟩).2 := by
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball hR) hP₁B
  -- how convex the last time is on the square
  obtain ⟨μ, hμ, hμle⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) R).prod hP₁).exists_forall_le'
    (a := (0 : ℝ)) (f := fun q ↦ orbitSecond f (B.chart q, q.2))
    ((hf.continuousOn_orbitSecond.2.comp (B.isSmoothAlongFibres_chart.continuousOn.prodMk
      continuousOn_snd) fun q hq ↦ B.domain_subset (B.mem_domain q hq)).mono hsub) hpos
  have hC := B.isCompact_square hR hP₁ hP₁B
  have htimes : IsOpen {p : Coords N × TopologicalSimplex b.len | ∀ i,
      (x.family.intervals i).lo 0 p.2 < p.1.2 i ∧
        p.1.2 i < (x.family.intervals i).hi (Fin.last _) p.2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((x.family.intervals i).continuous_lo 0).comp continuous_snd) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (((x.family.intervals i).continuous_hi _).comp continuous_snd))
  obtain ⟨κ, hκ, hκc, hκU, hκ1⟩ := exists_cutoff_of_isCompact hC (B.isOpen_domain.inter htimes)
    (show B.square R P₁ ⊆ _ by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨B.mem_domain q (hsub hq), fun i ↦ by
        simpa [inclPoint_eq, inclLinear, timeParam] using
          x.family.isBordismFamily_total.mem_box _ (B.mem_total q (hsub hq)) i⟩)
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_scaledMove hN hκc fun q hq i ↦ (hκU hq).2 i
  obtain ⟨η, hη, hcritη⟩ := exists_criticalSet_moved hN hU hcrit
    (hκc.image (by fun_prop) :
      IsCompact ((fun q : Coords N × TopologicalSimplex b.len ↦ (q.1.2, q.2)) '' tsupport κ)) (by
    rintro _ ⟨q, hq, rfl⟩
    exact fun i ↦ (hκU hq).2 i)
  obtain ⟨C, hC0, hchg⟩ := B.exists_boxChange hκ hκc (fun q hq ↦ (hκU hq).1) hκ1
  refine ⟨min (min ε₀ (η / 2) / C) (μ / 2), lt_min (by positivity) (half_pos hμ),
    fun h hh hh0 hhε c hc hc0 ↦ ?_⟩
  have hCε : C * (min ε₀ (η / 2) / C) = min ε₀ (η / 2) := by field_simp
  obtain ⟨g, hg, hgT, hgle, hon, hoff, hgP⟩ := hchg (min ε₀ (η / 2) / C) (by positivity) h hh hh0
    fun q ↦ ⟨(hhε q).1.trans (min_le_left _ _), (hhε q).2.1.trans (min_le_left _ _)⟩
  have hmin : C * (min ε₀ (η / 2) / C) ≤ ε₀ := hCε.trans_le (min_le_left _ _)
  obtain ⟨F, hF', G₀, hchange, hfix₀, hmem⟩ := hsmall g hg hgT
    (fun q ↦ ⟨(hgle q).1.trans hmin, (hgle q).2.trans hmin⟩) P₁ hbd hgP
  have hrise : G₀.KeepsOver (fun z ↦ IsRising z.family) univ := fun s _ r p hp ↦ by
    obtain ⟨e, t⟩ := p
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t _
    have hp' : e ∈ fibre (G₀.member s r).family.total (stdSimplex.vertex 0) := hp
    show IsRisingAt (fibre _ _) e
    rw [hmem] at hp' ⊢
    obtain ⟨e', he', rfl⟩ := hp'
    refine isRisingAt_boxMoved hf hN hx B hR hP₁B hh hon hoff (fun q hq ↦ ?_) he'
    have h₁ := abs_le.1 ((hhε q).2.2.trans (min_le_right _ _))
    have h₂ : μ ≤ orbitSecond f (B.chart q, q.2) := hμle q hq
    have hr₀ : (0 : ℝ) ≤ r := r.2.1
    have hr₁ : (r : ℝ) ≤ 1 := r.2.2
    nlinarith [mul_le_mul_of_nonneg_right hr₁ (half_pos hμ).le,
      mul_le_mul_of_nonneg_left h₁.1 hr₀]
  obtain ⟨W', f', hMv, hlab⟩ := exists_isMovedExtension hf hF'
  -- the labels
  obtain ⟨c₀, hc₀P, hc₀box, hc₀off⟩ := B.exists_boxLabelChange hN hR hP₁ hP₁B hc hc0
  let cz : C((Move.moveField x hF').family.total, ℝ × ℝ) :=
    ⟨fun p ↦ c₀ (hF'.oldPoint p),
      c₀.continuous.comp ((F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  let V := fun p ↦ ((value (Move.moveField x hF') p).1, (value (Move.moveField x hF') p).2)
  let w : C((Move.moveField x hF').family.total × I, labelType.Value) :=
    ⟨fun z ↦ (((V z.1).1, (V z.1).2 + (z.2 : ℝ) • cz z.1) : (Fin 2 → Ambient 2) × (ℝ × ℝ)), by
      have hV : Continuous fun p ↦
          ((value (Move.moveField x hF') p) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
        ((Move.moveField x hF').str : TangentField labelType _).continuous_value
      exact (hV.fst.comp continuous_fst).prodMk ((hV.snd.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul (cz.continuous.comp continuous_fst)))⟩
  obtain ⟨y, G₁, hy, hval, hG₁⟩ := Tower.exists_valueDeformation w
    (fun p _ ↦ ((Move.moveField x hF').str : TangentField labelType _).isAdmissible p)
    fun p ↦ Prod.ext rfl (by
      change (V p).2 + (0 : ℝ) • cz p = _
      rw [zero_smul, add_zero])
  have hrise₁ : G₁.KeepsOver (fun z ↦ IsRising z.family) univ := fun s _ r ↦ by
    show IsRising (G₁.member s r).family
    rw [(hG₁ _ _).1]
    have := hrise s trivial 1
    rw [Tower.Deformation.member_one] at this
    exact this
  have hfix₁ : G₁.FixesOver {s | ∃ j, s j = 0} := fun s hs Q hQ s' hs' r ↦ by
    obtain rfl : s' = s := hs'
    obtain ⟨hfam, hv⟩ := hG₁ (ContinuousMap.const (TopologicalSimplex 0) s')
      (ContinuousMap.const _ r)
    have e : G₁.member s' r = atParam (Move.moveField x hF') s' := by
      refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦
        (hv p hp).trans (Prod.ext rfl ?_)
      change (V _).2 + (r : ℝ) • c₀ _ = _
      rw [hc₀P _ (fun h' ↦ hs.elim (hbd s' h')), smul_zero, add_zero]
      rfl
    exact e ▸ hQ
  obtain ⟨G, hG⟩ := Tower.exists_concatenation G₀ G₁
  have hvy : ∀ q, ∀ (hx : inclPoint N q ∈ x.family.total)
      (hy' : inclPoint N (F.chartMap q, q.2) ∈ y.family.total),
      (value y ⟨_, hy'⟩).2 = (value x ⟨_, hx⟩).2 + c₀ ⟨_, hx⟩ := fun q hx hy' ↦ by
    have hz : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF').family.total :=
      hy ▸ hy'
    have e : value y ⟨_, hy'⟩ = w (⟨_, hz⟩, 1) := hval _ hy'
    rw [e]
    change (V ⟨_, hz⟩).2 + (1 : ℝ) • c₀ (hF'.oldPoint ⟨_, hz⟩) = _
    rw [one_smul, show hF'.oldPoint ⟨_, hz⟩ = (⟨inclPoint N q, hx⟩ : x.family.total) from
      Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm)]
    exact congrArg (· + _) (hlab q hx hz)
  refine ⟨y, G, F, W', f', fun s hs Q hQ ↦ hG Q {s} (hfix₀ s hs Q hQ)
      (hfix₁ s hs Q (hfix₀.atParam_eq hs ▸ hQ)), hG _ _ hrise hrise₁,
    hMv.of_frame_eq hy fun p hp ↦ (congrArg Prod.fst (hval p hp) :), fun q' hq' ↦ ?_, fun q hq ↦ ?_,
    fun q hq hx hy' ↦ ?_, fun p hp hpx ↦ ⟨?_, fun hx hy' ↦ ?_⟩⟩
  · obtain ⟨q, hq, e⟩ := hcritη F hF' (fun q hq ↦ by
      rw [hchange]
      exact hgT q fun h' ↦ hq ⟨q, h', rfl⟩)
      (fun q _ ↦ by
        rw [hchange]
        exact ((hgle q).2.trans_eq hCε).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη)))
      q' (show q' ∈ criticalSet (Move.moveField x hF') N by
        obtain ⟨h₁, h₂⟩ := hq'
        refine ⟨hy ▸ h₁, fun i ↦ ?_⟩
        have := h₂ i
        rwa [congrArg Prod.fst (hval _ h₁)] at this)
    exact ⟨q, hq, e⟩
  · rw [hchange]
    exact hon q hq
  · rw [hvy _ hx hy', hc₀box q hq]
  · rw [hchange]
    exact hoff p hp hpx
  · rw [hvy _ hx hy', hc₀off p hp, add_zero]

end CobordismProgram.Noncompact
