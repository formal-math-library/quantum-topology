import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.LabelDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MovedCritical
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitJet
import Canon.CobordismLow.Structured.Proofs.Generic.SmallMove
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# Changing the last time and the labels in a box of orbits

A small function of the coordinates of a box, supported over parameters away from the boundary, is
added to the last time by a move, and any change of the labels supported there is made along with
it.  This is a deformation fixing the boundary; the critical points stay in a given neighbourhood,
and outside the support the members, near each point, and the labels do not change.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_boxMove`.
* `CobordismLow.DimensionTwo.Framed.isSmoothAlongFibres_swap_bound`: a small function of the plane
  coordinates is one of the coordinates of the box.
* `CobordismLow.DimensionTwo.Framed.IsMovedExtension.isOrbitValidAt_of_eventuallyEq`: jets at
  unchanged points.
-/

open CategoryTheory Opposite Set Metric Filter Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound exists_smallMove)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y z : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  {F : Move 2 N (Canon.TopologicalSimplex b.len)}

/-- A smooth cut-off with compact support in an open set, one on a compact part of it. -/
theorem exists_cutoff_of_isCompact {C U : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ κ : Coords N × Canon.TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres κ univ ∧
      IsCompact (tsupport κ) ∧ tsupport κ ⊆ U ∧ ∀ q ∈ C, κ q = 1 := by
  classical
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC hU hCU
  choose β V hβ hβ01 hβU hV hqV hβV using fun q : C ↦ exists_bump isOpen_interior (hCL q.2)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover V hV fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqV _⟩
  have key : ∀ s : Finset C, ∃ κ : Coords N × Canon.TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres κ univ ∧ (∀ q ∉ L, κ q = 0) ∧ ∀ i ∈ s, ∀ q ∈ V i, κ q = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨fun _ ↦ 0, HigherBord.isSmoothAlongFibres_const 0, fun _ _ ↦ rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨κ, hκ, hκ0, hκ1⟩ := ih
      refine ⟨fun q ↦ κ q + β i q * (1 - κ q), hκ.add (HigherBord.isSmoothAlongFibres_smul
        isOpen_univ (hβ i) (IsSmoothAlongFibres.comp_contDiff (g := fun u : ℝ ↦ 1 - u)
          (contDiff_const.sub contDiff_id) hκ isOpen_univ)), fun q hq ↦ ?_, fun j hj q hq ↦ ?_⟩
      · have h0 : β i q = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hq (interior_subset (hβU i h))
        simp [hκ0 q hq, h0]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hβV j hq]
        · simp [hκ1 j hj q hq]
  obtain ⟨κ, hκ, hκ0, hκ1⟩ := key t
  have hsupp : tsupport κ ⊆ L :=
    closure_minimal (fun q hq ↦ by_contra fun h ↦ hq (hκ0 q h)) hL.isClosed
  refine ⟨κ, hκ, hL.of_isClosed_subset (isClosed_tsupport κ) hsupp, hsupp.trans hLU,
    fun q hq ↦ ?_⟩
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (ht hq)
  exact hκ1 i hi q hqi

/-- A family with the same members and frames has the same moved extension. -/
theorem IsMovedExtension.of_frame_eq (hM : IsMovedExtension F x W f y W' f')
    (hz : z.family = y.family)
    (hv : ∀ p (hp : p ∈ z.family.total), (value z ⟨p, hp⟩).1 = (value y ⟨p, hz ▸ hp⟩).1) :
    IsMovedExtension F x W f z W' f' where
  chartBound := hz.symm ▸ hM.chartBound
  extension := ⟨hM.extension.1, hM.extension.2.1, fun q hq h i ↦ by
    rw [hv]
    exact hM.extension.2.2 q hq _ i⟩
  mem_total q := by rw [hz]; exact hM.mem_total q
  mem_open := hM.mem_open
  field_eq := hM.field_eq
  frame_eq := hM.frame_eq
  lieIter_eq := hM.lieIter_eq

/-- Where a move does nothing near a point and the label there is kept, validity along orbits is
kept. -/
theorem IsMovedExtension.isOrbitValidAt_of_eventuallyEq (hM : IsMovedExtension F x W f y W' f')
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ W)
    (hx : inclPoint N q ∈ x.family.total) (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0)
    (hlab : ∀ h : inclPoint N (F.chartMap q, q.2) ∈ y.family.total,
      (value y ⟨_, h⟩).2.2 = (value x ⟨_, hx⟩).2.2) (hv : IsOrbitValidAt x f q) :
    IsOrbitValidAt y f' (F.chartMap q, q.2) := by
  refine (hM.isOrbitValidAt_iff hq).2 fun h ↦ ?_
  have he : ∀ j, lieIter (fun p ↦ f p 1) (fun p ↦ (F.chartMap p).2 1) j q =
      lieIter (fun p ↦ f p 1) lastTimeCoord j q := fun j ↦
    (lieIter_eventuallyEq (V := fun p ↦ f p 1) (f := fun p ↦ (F.chartMap p).2 1)
      (g := lastTimeCoord) (h0.mono fun e he ↦ by simp [Move.chartMap, he, lastTimeCoord])
        j).eq_of_nhds
  obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f q
  rw [he, he, he, e₁, e₂, e₃, hlab h]
  exact hv hx

/-- Equal families have equal moved families. -/
theorem exists_moveField_eq {x' : StructuredFamily (fieldStructure labelType) m k b} (e : x' = x)
    (hF : F.Fits x'.1) :
    ∃ h : F.Fits x.1, Move.moveField x' hF = Move.moveField x h := by
  subst e
  exact ⟨hF, rfl⟩

/-- Exchanging the coordinates of a function on squares keeps its smoothness and its bounds. -/
theorem isSmoothAlongFibres_swap_bound {P : Type} [TopologicalSpace P]
    {H : (ℝ × ℝ) × P → ℝ} (hH : IsSmoothAlongFibres H univ) {ε : ℝ}
    (hb : ∀ q, |H q| ≤ ε ∧ ‖fibreDeriv H q‖ ≤ ε) :
    IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ H (q.1.swap, q.2)) univ ∧
      ∀ q : (ℝ × ℝ) × P, |H (q.1.swap, q.2)| ≤ ε ∧
        ‖fibreDeriv (fun q : (ℝ × ℝ) × P ↦ H (q.1.swap, q.2)) q‖ ≤ ε := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine ⟨(hH.comp_right isOpen_univ L).mono fun _ _ ↦ trivial, fun q ↦
    ⟨(hb _).1, ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hb q).2) fun v ↦ ?_⟩⟩
  have hd : HasFDerivAt (fun e : ℝ × ℝ ↦ H (e.swap, q.2))
      ((fibreDeriv H (q.1.swap, q.2)).comp L) q.1 :=
    HasFDerivAt.comp (g := fun e ↦ H (e, q.2)) q.1
      (hH.hasFDerivAt (q := (q.1.swap, q.2)) trivial) L.hasFDerivAt
  rw [show fibreDeriv (fun q : (ℝ × ℝ) × P ↦ H (q.1.swap, q.2)) q = _ from hd.fderiv]
  refine ((fibreDeriv H (q.1.swap, q.2)).le_of_opNorm_le (hb _).2 (L v)).trans_eq ?_
  simp [L, Prod.norm_def, max_comm]

/-- The point of coordinates under a point of a family. -/
def familyCoords (N : ℕ) {l : ℕ} (p : Point 2 l) : Coords N × Canon.TopologicalSimplex l :=
  (projLinear 2 N p.1, p.2)

/-- **The change in a box.** A cut-off of compact support in the domain of a box, one on a square
of it, extends a small function of the coordinates supported in the square to a change of the last
time with bounds proportional to those of the function. -/
theorem OrbitBox.exists_boxChange (B : OrbitBox x W f) {R : ℝ}
    {P₁ : Set (Canon.TopologicalSimplex b.len)}
    {κ : Coords N × Canon.TopologicalSimplex b.len → ℝ} (hκ : IsSmoothAlongFibres κ univ)
    (hκc : IsCompact (tsupport κ)) (hκU : tsupport κ ⊆ B.domain)
    (hκ1 : ∀ p ∈ B.square R P₁, κ p = 1) :
    ∃ C > 0, ∀ ε : ℝ, 0 ≤ ε → ∀ h : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres h univ → (∀ q ∉ closedBall 0 R ×ˢ P₁, h q = 0) →
      (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) →
      ∃ g : Coords N × Canon.TopologicalSimplex b.len → Coords N, IsSmoothAlongFibres g univ ∧
        (∀ q ∉ tsupport κ, g q = 0) ∧ (∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε) ∧
        (∀ q ∈ ball 0 B.radius ×ˢ B.params, g (B.chart q, q.2) = (0, Pi.single 1 (h q))) ∧
        (∀ p ∉ B.square R P₁, inclPoint N p ∈ x.family.total →
          ∀ᶠ e in 𝓝 p.1, g (e, p.2) = 0) ∧
        ∀ q, g q ≠ 0 → q.2 ∈ P₁ := by
  let L : ℝ →L[ℝ] Coords N := (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hdc : ContinuousOn (fun q ↦ |κ q| * (1 + ‖fibreDeriv B.coord q‖) + ‖fibreDeriv κ q‖)
      (tsupport κ) :=
    ((((continuousOn_univ.1 hκ.continuousOn).abs.continuousOn).mul (continuousOn_const.add
      ((B.isSmoothAlongFibres_coord.fibreDeriv B.isOpen_domain).continuousOn.norm.mono
        fun q hq ↦ hκU hq)))).add
      ((continuousOn_univ.1 (hκ.fibreDeriv isOpen_univ).continuousOn).norm.continuousOn)
  obtain ⟨M, hM⟩ := hκc.exists_bound_of_continuousOn hdc
  set C : ℝ := ‖L‖ * max M 0 + 1
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun ε hεpos h hh hh0 hhε ↦ ?_⟩
  let hb : Coords N × Canon.TopologicalSimplex b.len → ℝ := fun q ↦ κ q * h (B.coord q, q.2)
  let g : Coords N × Canon.TopologicalSimplex b.len → Coords N := fun q ↦ L (hb q)
  have hcomp : IsSmoothAlongFibres (fun q ↦ h (B.coord q, q.2)) B.domain :=
    hh.comp B.isSmoothAlongFibres_coord B.isOpen_domain isOpen_univ fun _ _ ↦ trivial
  have hbs : IsSmoothAlongFibres hb univ := IsSmoothAlongFibres.of_local fun q _ ↦ by
    by_cases hq : q ∈ tsupport κ
    · exact ⟨B.domain, B.isOpen_domain, hκU hq, HigherBord.isSmoothAlongFibres_smul
        B.isOpen_domain (hκ.mono (subset_univ _)) hcomp⟩
    · exact ⟨(tsupport κ)ᶜ, (isClosed_tsupport κ).isOpen_compl, hq,
        (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr (isClosed_tsupport κ).isOpen_compl
          fun p hp ↦ by simp [hb, image_eq_zero_of_notMem_tsupport hp]⟩
  have hg : IsSmoothAlongFibres g univ := hbs.comp_left L
  have hgT : ∀ q ∉ tsupport κ, g q = 0 := fun q hq ↦ by
    simp [g, hb, image_eq_zero_of_notMem_tsupport hq]
  have hgle : ∀ q, ‖g q‖ ≤ C * ε ∧ ‖fibreDeriv g q‖ ≤ C * ε := fun q ↦ by
    by_cases hq : q ∈ tsupport κ
    · have hMq := (le_abs_self _).trans ((hM q hq).trans (le_max_left M 0))
      have hd := (hκ.hasFDerivAt (q := q) trivial).mul
        ((hh.hasFDerivAt (q := (B.coord q, q.2)) trivial).comp q.1
          (B.isSmoothAlongFibres_coord.hasFDerivAt (hκU hq)))
      have hdb : fibreDeriv hb q = κ q • (fibreDeriv h (B.coord q, q.2)).comp
          (fibreDeriv B.coord q) + h (B.coord q, q.2) • fibreDeriv κ q := hd.fderiv
      have hb₀ : |hb q| ≤ max M 0 * ε := by
        simp only [hb, abs_mul]
        refine (mul_le_mul_of_nonneg_left (hhε _).1 (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right ?_ hεpos)
        nlinarith [abs_nonneg (κ q), norm_nonneg (fibreDeriv B.coord q),
          norm_nonneg (fibreDeriv κ q)]
      have hb₁ : ‖fibreDeriv hb q‖ ≤ max M 0 * ε := by
        rw [hdb]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h₁ := ((fibreDeriv h (B.coord q, q.2)).opNorm_comp_le (fibreDeriv B.coord q)).trans
          (mul_le_mul_of_nonneg_right (hhε _).2 (norm_nonneg _))
        calc _ ≤ |κ q| * (ε * ‖fibreDeriv B.coord q‖) + ε * ‖fibreDeriv κ q‖ := by
              gcongr
              exact (hhε _).1
          _ ≤ (|κ q| * (1 + ‖fibreDeriv B.coord q‖) + ‖fibreDeriv κ q‖) * ε := by
              nlinarith [mul_nonneg (abs_nonneg (κ q)) hεpos]
          _ ≤ _ := mul_le_mul_of_nonneg_right hMq hεpos
      have hstep : ∀ t : ℝ, t ≤ max M 0 * ε → ‖L‖ * t ≤ C * ε := fun t ht ↦ by
        refine (mul_le_mul_of_nonneg_left ht (norm_nonneg L)).trans ?_
        simp only [C]
        nlinarith
      refine ⟨(L.le_opNorm _).trans (hstep _ (by rwa [Real.norm_eq_abs])), ?_⟩
      have hdg : fibreDeriv g q = L.comp (fibreDeriv hb q) :=
        (L.hasFDerivAt.comp q.1 (hbs.hasFDerivAt trivial)).fderiv
      rw [hdg]
      exact (L.opNorm_comp_le _).trans (hstep _ hb₁)
    · have hev : (fun e ↦ g (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
        (((isClosed_tsupport κ).preimage (Continuous.prodMk_left q.2)).isOpen_compl.eventually_mem
          hq).mono fun e he ↦ hgT (e, q.2) he
      have hdg : fibreDeriv g q = 0 := hev.fderiv_eq.trans (fderiv_const_apply 0)
      rw [hgT q hq, hdg, norm_zero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  have hon : ∀ q ∈ ball 0 B.radius ×ˢ B.params, g (B.chart q, q.2) = (0, Pi.single 1 (h q)) :=
    fun q hq ↦ by
    have hcq : B.coord (B.chart q, q.2) = q.1 := B.coord_chart q hq
    by_cases hh' : h q = 0
    · simp [g, hb, hcq, hh', Prod.mk_zero_zero]
    · simp [g, hb, L, hcq, hκ1 _ ⟨q, by_contra fun hn ↦ hh' (hh0 q hn), rfl⟩]
  have hoff : ∀ p ∉ B.square R P₁, inclPoint N p ∈ x.family.total →
      ∀ᶠ e in 𝓝 p.1, g (e, p.2) = 0 := fun p hp hpx ↦ by
    by_cases hpd : p ∈ B.domain
    · obtain ⟨hp₁, hp₂, hp₃⟩ := B.chart_coord p hpd hpx
      by_cases hpP : p.2 ∈ P₁
      · have hcoord : B.coord p ∉ closedBall (0 : ℝ × ℝ) R := fun hc' ↦
          hp ⟨(B.coord p, p.2), ⟨hc', hpP⟩, Prod.ext hp₃ rfl⟩
        filter_upwards [((B.isSmoothAlongFibres_coord.1 p hpd).continuousAt).eventually
          (isClosed_closedBall.isOpen_compl.eventually_mem hcoord)] with e he
        simp [g, hb, hh0 (B.coord (e, p.2), p.2) fun h' ↦ he h'.1]
      · exact Eventually.of_forall fun e ↦ by
          simp [g, hb, hh0 (B.coord (e, p.2), p.2) fun h' ↦ hpP h'.2]
    · exact ((((isClosed_tsupport κ).preimage
      (Continuous.prodMk_left p.2)).isOpen_compl).eventually_mem
        fun h' ↦ hpd (hκU h')).mono fun e he ↦ hgT (e, p.2) he
  have hgP : ∀ q, g q ≠ 0 → q.2 ∈ P₁ := fun q hq ↦ by_contra fun hn ↦ hq (by
    simp [g, hb, hh0 (B.coord q, q.2) fun h' ↦ hn h'.2])
  exact ⟨g, hg, hgT, hgle, hon, hoff, hgP⟩

/-- **A small change made over interior parameters.** Changes small enough of the ambient
coordinates with support in a compact part of the box are made by moves, by deformations which
keep the members over the boundary, when only parameters away from it have any change. -/
theorem exists_rampedMove (hN : IsChartBound x.family N)
    {T : Set (Coords N × Canon.TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (q.1.2, q.2) ∈ x.family.intervals.box) :
    ∃ ε > 0, ∀ g : Coords N × Canon.TopologicalSimplex b.len → Coords N,
      IsSmoothAlongFibres g univ → (∀ q ∉ T, g q = 0) →
      (∀ q, ‖g q‖ ≤ ε ∧ ‖fibreDeriv g q‖ ≤ ε) →
      ∀ P₁ : Set (Canon.TopologicalSimplex b.len), IsCompact P₁ → (∀ s ∈ P₁, ∀ j, s j ≠ 0) →
        (∀ q, g q ≠ 0 → q.2 ∈ P₁) →
        ∃ (F : Move 2 N (Canon.TopologicalSimplex b.len)) (hF : F.Fits x.1)
          (G₀ : Tower.Deformation x (Move.moveField x hF)), F.change = g ∧
          ∀ Q S, S ⊆ {s | ∃ j, s j = 0} → (∀ s ∈ S, Q (Generic.atParam x s)) →
            G₀.KeepsOver Q S := by
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_smallMove x.family hN hT hTbox
  refine ⟨ε₀, hε₀, fun g hg hgT hgε P₁ hP₁ hbd hgP ↦ ?_⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))) hP₁.isClosed
    (Set.disjoint_left.2 fun s hs hs' ↦ hs.elim (hbd s hs'))
  let ramp : ℝ → ℝ := fun θ ↦ min 1 (max 0 θ)
  have hramp : ∀ θ, |ramp θ| ≤ 1 := fun θ ↦
    abs_le.2 ⟨neg_one_lt_zero.le.trans (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
  let gu : Coords N × (Canon.TopologicalSimplex b.len × ℝ) → Coords N := fun q ↦
    ramp q.2.2 • g (q.1, q.2.1)
  have hgu : IsSmoothAlongFibres gu univ := HigherBord.isSmoothAlongFibres_smul isOpen_univ
    (IsSmoothAlongFibres.of_contDiff_param (g := fun v : Coords N × ℝ ↦ v.2) contDiff_snd
      (show Continuous fun w : Canon.TopologicalSimplex b.len × ℝ ↦ ramp w.2 by fun_prop) univ)
    ((hg.pullback (g := fun w : Canon.TopologicalSimplex b.len × ℝ ↦ w.1) continuous_fst).mono
      (by simp))
  obtain ⟨Fu, hFu, hfit⟩ := hsmall
    (⟨Prod.fst, continuous_fst⟩ : C(Canon.TopologicalSimplex b.len × ℝ, _)) gu hgu
    (fun q hq ↦ by simp [gu, hgT (q.1, q.2.1) hq])
    (fun q ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).1)
    fun q ↦ by
      have hd : fibreDeriv gu q = ramp q.2.2 • fibreDeriv g (q.1, q.2.1) :=
        fderiv_fun_const_smul
          ((hg.hasFDerivAt (q := (q.1, q.2.1)) trivial).differentiableAt) (ramp q.2.2)
      rw [hd, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hramp _)).trans (hgε _).2
  obtain ⟨G₀, -, hG₀⟩ := Tower.exists_moveDeformation x Fu
    (fun e s ↦ by simp [hFu, gu, ramp]) hfit χ
  let w := Tower.scaledValues χ (ContinuousMap.id _)
    (ContinuousMap.const (Canon.TopologicalSimplex b.len) (1 : unitInterval))
  have hchange : (Fu.pull w).change = g := funext fun q ↦ by
    show Fu.change (q.1, (q.2, ((1 : unitInterval) : ℝ) • χ q.2)) = g q
    rw [hFu]
    by_cases hq : g q = 0
    · simp [gu, hq]
    · simp [gu, ramp, hχ1 (hgP q hq)]
  obtain ⟨hF', heq⟩ := exists_moveField_eq
    (show pullField (ContinuousMap.id _) x = x from
      StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) (hfit b w)
  revert G₀
  rw [heq]
  intro G₀ hG₀
  exact ⟨Fu.pull w, hF', G₀, hchange, fun Q S hS hQ ↦ hG₀ Q S (fun s hs ↦ hχ0 (hS hs)) hQ⟩

/-- **The change of the labels in a box.** A function of the coordinates supported in a square is
a continuous function on the members, zero off the square. -/
theorem OrbitBox.exists_boxLabelChange (hN : IsChartBound x.family N) (B : OrbitBox x W f) {R : ℝ}
    (hR : R < B.radius) {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : IsCompact P₁)
    (hP₁B : P₁ ⊆ B.params) {c : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ × ℝ}
    (hc : ContinuousOn c (ball 0 B.radius ×ˢ B.params))
    (hc0 : ∀ q ∉ closedBall 0 R ×ˢ P₁, c q = 0) :
    ∃ c₀ : C(x.family.total, ℝ × ℝ), (∀ p, p.1.2 ∉ P₁ → c₀ p = 0) ∧
      (∀ q ∈ ball 0 B.radius ×ˢ B.params, ∀ hx,
        c₀ ⟨inclPoint N (B.chart q, q.2), hx⟩ = c q) ∧
      ∀ p ∉ B.square R P₁, ∀ hx, c₀ ⟨inclPoint N p, hx⟩ = 0 := by
  classical
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball hR) hP₁B
  have hC := B.isCompact_square hR hP₁ hP₁B
  have hco : ∀ p : x.family.total, inclPoint N (familyCoords N p.1) = p.1 := fun p ↦
    inclPoint_projLinear (hN.zero _ p.2)
  let c₀ : x.family.total → ℝ × ℝ := fun p ↦
    if familyCoords N p.1 ∈ B.domain then c (B.coord (familyCoords N p.1), p.1.2) else 0
  have hcoc : Continuous fun p : x.family.total ↦ familyCoords N p.1 :=
    ((projLinear 2 N).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hc₀ : Continuous c₀ := continuous_iff_continuousAt.2 fun p ↦ by
    by_cases hp : familyCoords N p.1 ∈ B.square R P₁
    · have hpd : familyCoords N p.1 ∈ B.domain := by
        obtain ⟨q, hq, e⟩ := hp
        exact e ▸ B.mem_domain q (hsub hq)
      obtain ⟨h₁, h₂, -⟩ := B.chart_coord _ hpd ((hco p).symm ▸ p.2)
      have hc₁ : ContinuousAt
          (fun p : x.family.total ↦ (B.coord (familyCoords N p.1), p.1.2)) p :=
        (((B.isSmoothAlongFibres_coord.continuousOn.continuousAt (B.isOpen_domain.mem_nhds hpd)
          ).comp' (x := p) (f := fun p : x.family.total ↦ familyCoords N p.1)
            hcoc.continuousAt) :).prodMk
            (continuous_snd.comp continuous_subtype_val).continuousAt
      refine (((hc.continuousAt ((isOpen_ball.prod B.isOpen_params).mem_nhds
        (show ((B.coord (familyCoords N p.1), p.1.2) : (ℝ × ℝ) × _) ∈ _ from ⟨h₁, h₂⟩))).comp'
          (x := p) (f := fun p : x.family.total ↦ (B.coord (familyCoords N p.1), p.1.2))
          hc₁) :).congr (((B.isOpen_domain.preimage hcoc).eventually_mem hpd).mono
            fun p' hp' ↦ (if_pos hp').symm)
    · refine (continuousAt_const (y := (0 : ℝ × ℝ))).congr
        (((hC.isClosed.preimage hcoc).isOpen_compl.eventually_mem hp).mono fun p' hp' ↦ ?_)
      simp only [c₀]
      split_ifs with hd
      · exact (hc0 _ fun h' ↦ hp' ⟨_, h', Prod.ext
          (B.chart_coord _ hd ((hco p').symm ▸ p'.2)).2.2 rfl⟩).symm
      · rfl
  have hci : ∀ q, ∀ (hx : inclPoint N q ∈ x.family.total),
      familyCoords N (⟨_, hx⟩ : x.family.total).1 = q := fun q _ ↦ by
    simp [familyCoords, inclPoint_eq, projLinear_inclLinear]
  refine ⟨⟨c₀, hc₀⟩, fun p hp ↦ ?_, fun q hq hx ↦ ?_, fun p hp hx ↦ ?_⟩
  · show c₀ p = 0
    simp only [c₀]
    split_ifs
    · exact hc0 _ fun h' ↦ hp h'.2
    · rfl
  · show c₀ ⟨_, hx⟩ = c q
    simp only [c₀]
    rw [hci (B.chart q, q.2) hx, if_pos (B.mem_domain q hq), B.coord_chart q hq]
    rfl
  · show c₀ ⟨_, hx⟩ = 0
    simp only [c₀, hci p hx]
    split_ifs with hd
    · simp only [inclPoint_eq]
      exact hc0 _ fun h' ↦ hp ⟨_, h', Prod.ext (B.chart_coord _ hd hx).2.2 rfl⟩
    · rfl

/-- **Time and labels changed in a box.** -/
theorem OrbitBox.exists_boxMove (hN : IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {U : Set (Coords N × Canon.TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U) (B : OrbitBox x W f) {R : ℝ} (hR : R < B.radius)
    {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : IsCompact P₁) (hP₁B : P₁ ⊆ B.params)
    (hbd : ∀ s ∈ P₁, ∀ j, s j ≠ 0) :
    ∃ ε > 0, ∀ h : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ, IsSmoothAlongFibres h univ →
      (∀ q ∉ closedBall 0 R ×ˢ P₁, h q = 0) → (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) →
      ∀ c : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ × ℝ,
        ContinuousOn c (ball 0 B.radius ×ˢ B.params) →
        (∀ q ∉ closedBall 0 R ×ˢ P₁, c q = 0) →
        ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
          (F : Move 2 N (Canon.TopologicalSimplex b.len))
          (W' : Set (Coords N × Canon.TopologicalSimplex b.len))
          (f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N),
          G.FixesOver {s | ∃ j, s j = 0} ∧ IsMovedExtension F x W f y W' f' ∧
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
  -- a cut-off on the ambient space
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball hR) hP₁B
  have hC := B.isCompact_square hR hP₁ hP₁B
  have htimes : IsOpen {p : Coords N × Canon.TopologicalSimplex b.len | ∀ i,
      (x.family.intervals i).lo 0 p.2 < p.1.2 i ∧
        p.1.2 i < (x.family.intervals i).hi (Fin.last _) p.2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((x.family.intervals i).continuous_lo 0).comp continuous_snd) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (((x.family.intervals i).continuous_hi _).comp continuous_snd))
  have hCbox : ∀ p ∈ B.square R P₁, ∀ i, (x.family.intervals i).lo 0 p.2 < p.1.2 i ∧
      p.1.2 i < (x.family.intervals i).hi (Fin.last _) p.2 := by
    rintro _ ⟨q, hq, rfl⟩ i
    simpa [inclPoint_eq, inclLinear, timeParam] using
      x.family.isBordismFamily_total.mem_box _ (B.mem_total q (hsub hq)) i
  obtain ⟨κ, hκ, hκc, hκU, hκ1⟩ := exists_cutoff_of_isCompact hC (B.isOpen_domain.inter htimes)
    (show B.square R P₁ ⊆ _ from fun p hp ↦ ⟨by
      obtain ⟨q, hq, rfl⟩ := hp
      exact B.mem_domain q (hsub hq), hCbox p hp⟩)
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_rampedMove hN hκc fun q hq i ↦ (hκU hq).2 i
  have hK : IsCompact ((fun q : Coords N × Canon.TopologicalSimplex b.len ↦ (q.1.2, q.2)) ''
      tsupport κ) := hκc.image (by fun_prop)
  obtain ⟨η, hη, hcritη⟩ := exists_criticalSet_moved hN hU hcrit hK (by
    rintro _ ⟨q, hq, rfl⟩
    exact fun i ↦ (hκU hq).2 i)
  obtain ⟨C, hC0, hchg⟩ := B.exists_boxChange hκ hκc (fun q hq ↦ (hκU hq).1) hκ1
  refine ⟨min ε₀ (η / 2) / C, by positivity, fun h hh hh0 hhε c hc hc0 ↦ ?_⟩
  set ε := min ε₀ (η / 2) / C
  have hCε : C * ε = min ε₀ (η / 2) := by
    simp only [ε]
    field_simp
  obtain ⟨g, hg, hgT, hgle, hon, hoff, hgP⟩ := hchg ε (by positivity) h hh hh0 hhε
  have hmin : C * ε ≤ ε₀ := hCε.trans_le (min_le_left _ _)
  obtain ⟨F, hF', G₀, hchange, hG₀⟩ := hsmall g hg hgT
    (fun q ↦ ⟨(hgle q).1.trans hmin, (hgle q).2.trans hmin⟩) P₁ hP₁ hbd hgP
  obtain ⟨W', f', hMv, hlab⟩ := exists_isMovedExtension hf hF'
  -- the labels
  obtain ⟨c₀, hc₀P, hc₀box, hc₀off⟩ := B.exists_boxLabelChange hN hR hP₁ hP₁B hc hc0
  let bd : Set (Canon.TopologicalSimplex b.len) := {s | ∃ j, s j = 0}
  let cz : C((Move.moveField x hF').family.total, ℝ × ℝ) :=
    ⟨fun p ↦ c₀ (hF'.oldPoint p),
      c₀.continuous.comp ((F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hold : ∀ q, ∀ (hq : inclPoint N q ∈ x.family.total)
      (hq' : inclPoint N (F.chartMap q, q.2) ∈ (Move.moveField x hF').family.total),
      hF'.oldPoint ⟨_, hq'⟩ = ⟨inclPoint N q, hq⟩ := fun q hq hq' ↦
    Subtype.ext (F.homeo.symm_apply_eq.2 (F.apply_inclPoint q).symm)
  have hcz0 : ∀ p, p.1.2 ∈ bd → cz p = 0 := fun p hp ↦
    hc₀P _ fun h' ↦ hp.elim (hbd p.1.2 h')
  obtain ⟨y, G₁, hy, hval, hG₁⟩ := exists_labelDeformation (Move.moveField x hF') cz
  obtain ⟨G, hG⟩ := Tower.exists_concatenation_fixesOver G₀ G₁ (S := bd)
    (fun s hs Q hQ ↦ hG₀ Q {s} (singleton_subset_iff.2 hs)
      fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ)
    fun s hs Q hQ ↦ hG₁ Q {s} (fun p hp ↦ hcz0 p ((mem_singleton_iff.1 hp).symm ▸ hs))
      fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ
  have hvy : ∀ q, ∀ (hx : inclPoint N q ∈ x.family.total)
      (hy' : inclPoint N (F.chartMap q, q.2) ∈ y.family.total),
      (value y ⟨_, hy'⟩).2 = (value x ⟨_, hx⟩).2 + c₀ ⟨_, hx⟩ := fun q hx hy' ↦ by
    rw [hval _ hy']
    have hz : inclPoint N (F.chartMap q, q.2) ∈
        (Move.moveField x hF').family.total := by rw [← hy]; exact hy'
    show (value (Move.moveField x hF') ⟨_, hz⟩).2 + c₀ (hF'.oldPoint ⟨_, hz⟩) = _
    rw [hold q hx hz, hlab q hx hz]
  refine ⟨y, G, F, W', f', hG,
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

end CobordismLow.DimensionTwo.Framed
