/-
The sum of the graphs with a short loop as the remainder of the Laplacian.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.ShortLoops
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.FieldTheoryResults.BVBFV.ShortLoopSum

/-!
# Graphs with a short loop in the master equation

The Laplacian on a state closes short loops.  The graphs with such a loop are what it leaves besides
the edges that it cuts.  The master equation holds if they add up to zero and the faces cancel.

## Main definitions

* `FieldTheoryResults.BVBFV.ResidualSpace.HasLoop`: the first two residual fields lie at one vertex.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.shortLoopSum_eq`: the sum of the graphs with a short loop.
* `BVBFV.satisfiesModifiedQME_of_loopRemainder`: the master equation.
* `BVBFV.shortLoopSum_eq_zero`: when short loops cancel.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- The first two residual fields of a pairing lie at one bulk vertex. -/
def HasLoop {τ : Fin k → V.Monomial} {l : List (W.fields ι).Point}
    (p : FeynmanGraph.HalfEdge V τ (boundaryWord l) →
      FeynmanGraph.HalfEdge V τ (boundaryWord l) ⊕ Fin l.length) : Prop :=
  ∃ q q' : Σ v : Fin k, Fin (V.arity (τ v)),
    (∃ a, p (Sum.inl q) = Sum.inr a ∧ a.val = 0) ∧ (∃ a, p (Sum.inl q') = Sum.inr a ∧ a.val = 1) ∧
      q.1 = q'.1

/-- The two readings of a short loop. -/
theorem hasLoop_next_iff {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration) :
    HasLoop W δ.next ↔ ∃ h h' v, (δ.1 h).1.val = 0 ∧ (δ.1 h').1.val = 1 ∧
      h.1.vertex = Sum.inl v ∧ h'.1.vertex = Sum.inl v := by
  constructor
  · rintro ⟨q, q', ⟨a, ha, h0⟩, ⟨a', ha', h1⟩, e⟩
    obtain ⟨x, hx⟩ := Decoration.next_eq_inr.1 ha
    obtain ⟨x', hx'⟩ := Decoration.next_eq_inr.1 ha'
    exact ⟨⟨_, x⟩, ⟨_, x'⟩, q.1, by rw [hx, h0], by rw [hx', h1], rfl, congrArg Sum.inl e.symm⟩
  · rintro ⟨⟨h, x⟩, ⟨h', x'⟩, v, h0, h1, e, e'⟩
    rcases h with q | q
    swap
    · cases e
    rcases h' with q' | q'
    swap
    · cases e'
    exact ⟨q, q', ⟨_, Decoration.next_eq_inr.2 ⟨x, rfl⟩, h0⟩,
      ⟨_, Decoration.next_eq_inr.2 ⟨x', rfl⟩, h1⟩, (Sum.inl_injective e).trans
        (Sum.inl_injective e').symm⟩

open Classical in
/-- The sum over graphs with a short loop is a sum over pairings. -/
theorem sum_hasLoop (V : BFLikeTheory n P.M (1 : ι → ℤ)) (l : List (W.fields ι).Point) :
    (∑ Γ : FeynmanGraph V k (boundaryWord l), ∑ δ : Γ.Decoration,
      if ∃ h h' v, (δ.1 h).1.val = 0 ∧ (δ.1 h').1.val = 1 ∧ h.1.vertex = Sum.inl v ∧
          h'.1.vertex = Sum.inl v then W.graphWeight Γ δ else 0) =
      ∑ τ : Fin k → V.Monomial,
        ∑ p ∈ Finset.univ.filter (IsGraph V.toInteraction W.gaugeData τ l),
          if HasLoop W (V := V) (τ := τ) (l := l) p then
            _root_.BVBFV.graphWeight V.toInteraction W.gaugeData P.orientation P.boundaryOrientation
              τ l p else 0 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1.monomial, x.2.next⟩) (fun x _ => ?_)
    (fun x _ y _ h => eq_of_next_eq h) (fun x hx => ?_) fun x _ =>
      if_congr (W.hasLoop_next_iff x.2).symm (W.graphWeight_next x.2).symm rfl
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isGraph_next x.2⟩⟩
  · obtain ⟨Γ, δ, h⟩ := W.exists_next_eq (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    exact ⟨⟨Γ, δ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩

/-- A cut edge was a short loop if its ends lie at one vertex. -/
theorem hasLoop_cutGraph_iff {τ : Fin k → V.Monomial} {j : ι} {r : W.gaugeData.Res}
    {p : _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l →
      _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l ⊕ Fin l.length}
    {g g' : _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l} (hc : IsCuttable p g g' j) :
    HasLoop W (V := V) (τ := τ) (l := cutList (G := W.gaugeData) l j r) (cutGraph p g g' j r) ↔
      ¬IsGraph V.toInteraction W.gaugeData τ l p := by
  rw [hc.isGraph_or_loop, not_not]
  have hP := isGraph_cutGraph (r := r) hc
  have h1 := cutGraph_left (P := p) (g := g) (g' := g') (j := j) (r := r)
  have h0 := cutGraph_right (P := p) (g := g) (g' := g') (j := j) (r := r) hc.ne
  constructor
  · rintro ⟨q, q', ⟨a, ha, ha0⟩, ⟨a', ha', ha1⟩, e⟩
    obtain rfl : a = 0 := Fin.ext ha0
    obtain rfl : a' = Fin.succ 0 := Fin.ext ha1
    have e0 := (hP.2.2 0 rfl).unique ha h0
    have e1 := (hP.2.2 (Fin.succ 0) rfl).unique ha' h1
    refine ⟨q', q, ?_, ?_, e.symm⟩
    · exact (cutRelabel V.toInteraction j r).injective e1.symm
    · exact (cutRelabel V.toInteraction j r).injective e0.symm
  · rintro ⟨q, q', rfl, rfl, e⟩
    exact ⟨q', q, ⟨0, h0, rfl⟩, ⟨Fin.succ 0, h1, rfl⟩, e.symm⟩

/-- The signs of the Laplacian. -/
theorem koszulSign_eq_hbarMonomial (r : W.gaugeData.Res) :
    koszulSign (LaurentPolynomial ℂ) 1 (1 + n * (1 - W.deg r)) =
      hbarMonomial ((laplacianSign W.gaugeData r : ℤ) : ℂ) 0 := by
  unfold koszulSign laplacianSign
  rcases Int.units_eq_one_or (1 * (1 + (n : ℤ) * (1 - (W.deg r : ℤ)))).negOnePow with h | h
  all_goals
    rw [show (1 * (1 + (n : ℤ) * (1 - (W.gaugeData.deg r : ℤ)))).negOnePow = _ from h]
    simp [hbarMonomial]

variable [Fintype ι]

/-- **The sum of the graphs with a short loop** is the remainder that they leave in the master
equation. -/
theorem shortLoopSum_eq (V : BFLikeTheory n P.M (1 : ι → ℤ)) (k : ℕ)
    (l : List (W.fields ι).Point) :
    W.shortLoopSum V k l = ∑ r : W.gaugeData.Res,
      hbarMonomial ((laplacianSign W.gaugeData r : ℤ) : ℂ) 0 *
        loopRemainder V.toInteraction (G := W.gaugeData) l P.orientation P.boundaryOrientation
          k r := by
  classical
  unfold shortLoopSum coordinateLaplacian
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg₂ (· * ·) (W.koszulSign_eq_hbarMonomial r) ?_
  unfold loopRemainder
  refine Eq.trans (Finset.sum_congr rfl fun j _ => (W.sum_hasLoop V _).trans ?_) Finset.sum_comm
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (sum_isGraph_cutList (G := W.gaugeData) (V := V.toInteraction) (l := l) (j := j) (r := r)
    _).trans ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun t ht =>
    if_congr (W.hasLoop_cutGraph_iff (Finset.mem_filter.1 ht).2) rfl rfl

end FieldTheoryResults.BVBFV.ResidualSpace

namespace BVBFV

open Function FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The master equation from the graphs with a short loop and the faces.** -/
theorem satisfiesModifiedQME_of_loopRemainder {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
    (hG : IsStokesGaugeData P G)
    (hloop : ∀ (K : ℕ) (l : List (G.variables ι).Point),
      ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 *
        loopRemainder V l P.orientation P.boundaryOrientation K r = 0)
    (hclosed : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0)
    (hstokes : ∀ (K : ℕ) (l : List (G.variables ι).Point) (τ : Fin K → V.Monomial)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l Γ →
      slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n →
      configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
        ∑ T : Stratum K (boundaryCount G l), graphFaceValue Γ T)
    (hboundary : ∀ (K : ℕ) (l : List (G.variables ι).Point), boundaryFaceSum V K l =
      -PowerSeries.coeff K (perturbativeBoundaryOperator V G P.boundaryOrientation
        (feynmanState V G P.orientation P.boundaryOrientation) l))
    (hinterior : ∀ (K : ℕ) (l : List (G.variables ι).Point), interiorFaceSum V K l = 0) :
    SatisfiesModifiedQME V G P.boundaryOrientation
      (feynmanState V G P.orientation P.boundaryOrientation) := by
  refine funext fun l => PowerSeries.ext fun K => ?_
  have hsq : ∀ c : ℂ, hbarMonomial c 2 = hbarMonomial 1 2 * hbarMonomial c 0 := fun c => by
    rw [hbarMonomial_mul, one_mul, add_zero]
  rw [coeff_masterOperator_feynmanState hG K l (hclosed l) (hstokes K l), hboundary, hinterior,
    Finset.sum_congr rfl fun r _ => by rw [hsq, mul_assoc], ← Finset.mul_sum, hloop, mul_zero,
    smul_zero, add_zero, add_zero, neg_add_cancel]
  simp

/-- If short loops contribute zero at every point, the graphs with one add up to zero. -/
theorem sum_loopRemainder_eq_zero {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
    (hG : IsStokesGaugeData P G) (hloop : ShortLoopsContributeZero V G) (K : ℕ)
    (l : List (G.variables ι).Point) :
    ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 *
      loopRemainder V l P.orientation P.boundaryOrientation K r = 0 := by
  refine QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero (fun w x u => ?_) hG.deg_le
    (hG.feynmanStateConverges _) K 0
  simpa [shortLoopDifferential, Subsingleton.elim (fun i : Fin 0 => (i.elim0 :
    EuclideanSpace ℝ (Fin (n + 1)))) ![]] using hloop w x u

/-- **Short loops cancel** if at every point the contraction of the theory by which such a vertex
enters a graph vanishes or the differential of the form on the loop does. -/
theorem shortLoopSum_eq_zero {gf : GaugeFixing P} (c : ResidualBases gf)
    {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    (hloop : ∀ (w : List (ι ⊕ ι)) (x : P.M),
      V.loopCoefficient w x ![] • (ResidualSpace.ofBases c).shortLoopDifferential x = 0)
    (k : ℕ) (l : List ((ResidualSpace.ofBases c).fields ι).Point) :
    (ResidualSpace.ofBases c).shortLoopSum V k l = 0 := by
  exact ((ResidualSpace.ofBases c).shortLoopSum_eq V k l).trans (sum_loopRemainder_eq_zero
    (isStokesGaugeData_gaugeData c)
    ((ResidualSpace.shortLoopsContributeZero_iff V (.ofBases c)).2 hloop) k l)

end BVBFV
