import Canon.CobordismSingularities.Proofs.Excision.OperatorSmoothing
import Canon.CobordismSingularities.Proofs.Excision.Product.Retraction

/-!
# Smoothing equations along linear maps of the fibre space

A linear map intertwining two operators intertwines their spectral retractions.  So where two
maps are intertwined by a linear map after an affine one near a point, as the defects of strata
are by reflections, moves and projections, their projected equations are as well, and so are the
segments to their images under an operator in the parameter.

## Main results

* `CobordismSingularities.Product.IsSpectralRetraction.intertwine`
* `CobordismSingularities.StrataSmoothing.fibreJet_intertwine`
* `CobordismSingularities.StrataSmoothing.segment_intertwine`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Operators close to commuting idempotents, intertwined by a map which carries the kernel of one
idempotent into the range of the other or back, admit only the zero map. -/
theorem eq_zero_of_intertwine_of_norm_lt {D D' : ℝ} {X : E →L[ℝ] F} {a : E →L[ℝ] E}
    {a' : F →L[ℝ] F} (ha : ‖a‖ ≤ D) (ha' : ‖a'‖ ≤ D') (hD : D + D' < 1)
    (hX : X = X.comp a + a'.comp X) : X = 0 := by
  have h1 : ‖X‖ ≤ ‖X‖ * (D + D') := by
    calc ‖X‖ = ‖X.comp a + a'.comp X‖ := congrArg _ hX
      _ ≤ ‖X.comp a‖ + ‖a'.comp X‖ := norm_add_le _ _
      _ ≤ ‖X‖ * ‖a‖ + ‖a'‖ * ‖X‖ :=
        add_le_add (X.opNorm_comp_le a) (a'.opNorm_comp_le X)
      _ ≤ ‖X‖ * D + D' * ‖X‖ := by gcongr
      _ = ‖X‖ * (D + D') := by ring
  have h2 : ‖X‖ * (1 - (D + D')) ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (le_antisymm
    (nonpos_of_mul_nonpos_left h2 (by linarith)) (norm_nonneg X))

/-- **Spectral retractions are natural**: a linear map intertwining two operators intertwines
their retractions. -/
theorem Product.IsSpectralRetraction.intertwine {O : Set (E →L[ℝ] E)}
    {Q : (E →L[ℝ] E) → E →L[ℝ] E} (hQ : IsSpectralRetraction O Q) {O' : Set (F →L[ℝ] F)}
    {Q' : (F →L[ℝ] F) → F →L[ℝ] F} (hQ' : IsSpectralRetraction O' Q') {L : E →L[ℝ] F}
    {A : E →L[ℝ] E} {A' : F →L[ℝ] F} (hA : A ∈ O) (hA' : A' ∈ O')
    (h : L.comp A = A'.comp L) : L.comp (Q A) = (Q' A').comp L := by
  have hL : ∀ x, L (A x) = A' (L x) := DFunLike.congr_fun h
  have hP : ∀ x, Q A (Q A x) = Q A x := DFunLike.congr_fun (hQ.isIdempotentElem A hA).eq
  have hP' : ∀ x, Q' A' (Q' A' x) = Q' A' x :=
    DFunLike.congr_fun (hQ'.isIdempotentElem A' hA').eq
  have hc : ∀ x, A (Q A x) = Q A (A x) :=
    DFunLike.congr_fun (hQ.commute A hA A (Commute.refl A)).eq
  have hc' : ∀ x, A' (Q' A' x) = Q' A' (A' x) :=
    DFunLike.congr_fun (hQ'.commute A' hA' A' (Commute.refl A')).eq
  have hd : ‖A - Q A‖ ≤ 1 / 2 ∧ ‖A' - Q' A'‖ < 1 / 2 :=
    ⟨(norm_sub_rev A (Q A)).trans_le (hQ.norm_sub_lt A hA).le,
      (norm_sub_rev A' (Q' A')).trans_lt (hQ'.norm_sub_lt A' hA')⟩
  have hX : (Q' A').comp (L.comp (1 - Q A)) = 0 := by
    refine eq_zero_of_intertwine_of_norm_lt (a := A - Q A) (a' := -(A' - Q' A')) hd.1
      ((norm_neg _).trans_le le_rfl) (by linarith [hd.2]) (ContinuousLinearMap.ext fun x ↦ ?_)
    show Q' A' (L (x - Q A x)) = Q' A' (L ((A - Q A) x - Q A ((A - Q A) x))) +
      -((A' - Q' A') (Q' A' (L (x - Q A x))))
    simp only [sub_apply, map_sub, hP, hP', hc, hc', ← hL]
    abel
  have hY : (1 - Q' A').comp (L.comp (Q A)) = 0 := by
    refine eq_zero_of_intertwine_of_norm_lt (a := -(A - Q A)) (a' := A' - Q' A')
      ((norm_neg _).trans_le hd.1) le_rfl (by linarith [hd.2]) (ContinuousLinearMap.ext fun x ↦ ?_)
    show L (Q A x) - Q' A' (L (Q A x)) =
      (L (Q A (-((A - Q A) x))) - Q' A' (L (Q A (-((A - Q A) x))))) +
        (A' - Q' A') (L (Q A x) - Q' A' (L (Q A x)))
    simp only [sub_apply, map_sub, map_neg, hP, hP', ← hc, hc', ← hL]
    abel
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have e1 : Q' A' (L (x - Q A x)) = 0 := DFunLike.congr_fun hX x
  have e2 : L (Q A x) - Q' A' (L (Q A x)) = 0 := DFunLike.congr_fun hY x
  show L (Q A x) = Q' A' (L x)
  rw [map_sub, map_sub, sub_eq_zero] at e1
  rw [sub_eq_zero] at e2
  exact e2.trans e1.symm

namespace StrataSmoothing

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- Where two maps are intertwined by a linear map after an affine one near a point, so are their
values and derivatives there, and with them their projected equations. -/
theorem fibreJet_intertwine {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
    (hQ : Product.IsSpectralRetraction O Q) {O' : Set (F →L[ℝ] F)}
    {Q' : (F →L[ℝ] F) → F →L[ℝ] F} (hQ' : Product.IsSpectralRetraction O' Q')
    {f : E × P → E} {f' : F × P' → F} {U : Set (E × P)} {U' : Set (F × P')}
    (hf : IsSmoothAlongFibres f U) (hf' : IsSmoothAlongFibres f' U') {e : E} {p : P} {p' : P'}
    {L : E →L[ℝ] F} {b : F} (hz : (e, p) ∈ U) (hz' : (L e + b, p') ∈ U')
    (hev : ∀ᶠ x in 𝓝 e, f' (L x + b, p') = L (f (x, p)))
    (hO : fibreDeriv f (e, p) ∈ O) (hO' : fibreDeriv f' (L e + b, p') ∈ O') :
    eqMap Q' (fibreJet f' (L e + b, p')) = L (eqMap Q (fibreJet f (e, p))) := by
  have h1 : HasFDerivAt (fun x ↦ f' (L x + b, p'))
      ((fibreDeriv f' (L e + b, p')).comp L) e :=
    HasFDerivAt.comp (g := fun y ↦ f' (y, p')) e (hf'.hasFDerivAt hz') (L.hasFDerivAt.add_const b)
  have h2 : HasFDerivAt (fun x ↦ L (f (x, p))) (L.comp (fibreDeriv f (e, p))) e :=
    L.hasFDerivAt.comp e (hf.hasFDerivAt hz)
  have hA : L.comp (fibreDeriv f (e, p)) = (fibreDeriv f' (L e + b, p')).comp L :=
    h2.unique ((EventuallyEq.hasFDerivAt_iff hev).1 h1)
  show Q' (fibreDeriv f' (L e + b, p')) (f' (L e + b, p')) =
    L (Q (fibreDeriv f (e, p)) (f (e, p)))
  rw [hev.self_of_nhds]
  exact (DFunLike.congr_fun (hQ.intertwine hQ' hO hO' hA) _).symm

variable {T V : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Bx : Set (T × V)}

/-- Where two maps are intertwined near a point at the parameter and at its reparametrisations
that matter, by a map of fibres which keeps the times and one of values, so are the segments to
their images under the operator. -/
theorem segment_intertwine {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (A : Excision.ParamOperator Bx) {τ : E →L[ℝ] T}
    {τ' : F →L[ℝ] T} {s : V} {e : E} (hs : (τ e, s) ∈ Bx) {g : E × V → G} {g' : F × V → G'}
    (L : E →L[ℝ] F) {b : F} (hτ : ∀ x, τ' (L x + b) = τ x) (M : G →L[ℝ] G')
    (hself : ∀ᶠ x in 𝓝 e, g' (L x + b, s) = M (g (x, s)))
    (hev : ∀ᶠ x in 𝓝 e, ∀ a i, A.weight a (τ x, s) ≠ 0 →
      g' (L x + b, A.shift a i s) = M (g (x, A.shift a i s))) (t : I) :
    ∀ᶠ x in 𝓝 e, A.segment τ' g' (L x + b, (s, t)) = M (A.segment τ g (x, (s, t))) := by
  obtain ⟨ts, U, hU, hsU, -, -, hy⟩ := A.isSmoothPartition.exists_finset _ hs
  have hnhds : ∀ᶠ x in 𝓝 e, (τ x, s) ∈ U :=
    (τ.continuous.prodMk continuous_const).continuousAt.eventually_mem (hU.mem_nhds hsU)
  filter_upwards [hself, hev, hnhds] with x hx hxa hxU
  have h0 := (hy _ hxU).1
  have happ : A.apply τ' g' (L x + b, s) = M (A.apply τ g (x, s)) := by
    rw [A.apply_eq_sum τ' g' (q := (L x + b, s)) (fun a ha ↦ by
        show A.weight a (τ' (L x + b), s) = 0
        rw [hτ]
        exact h0 a ha),
      A.apply_eq_sum τ g (q := (x, s)) h0, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, map_sum, hτ]
    by_cases hw : A.weight a (τ x, s) = 0
    · simp [hw]
    · exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hxa a i hw])
  show g' (L x + b, s) + (t : ℝ) • (A.apply _ g' (L x + b, s) - g' (L x + b, s)) = _
  rw [happ, hx]
  simp [Excision.ParamOperator.segment, map_add, map_smul, map_sub]

end StrataSmoothing

end CobordismSingularities
