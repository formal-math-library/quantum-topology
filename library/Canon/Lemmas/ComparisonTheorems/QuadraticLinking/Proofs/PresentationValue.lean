/-
The quadratic linking function of a surgery presentation, in the handlebody of the presentation.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Algebra
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual.Meridian
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Proofs.Structures
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Meridian
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.CapValue
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.SurgeryTrace
import Canon.FurtherNotions.QuadraticLinking

/-!
# The value of a surgery presentation

Let surgery on a framed link with the linking matrix `B` present a 3-manifold `M` with a complex
spin structure of Chern vector `c` and with a class of `H¹(M; ℂ/ℤ)` whose values on the meridians
lift to `β`.  The manifold `M` is the boundary of the 2-handlebody of the link.  A complex lift of
the coboundary of the class takes on the discs across the tubes the values `β`, up to integers, and
the first Chern class of a complex spin structure that restricts to the given one takes on the
closed cores of the handles the values `c`, up to twice the image of `B`.  So the 2-handlebody gives
the value `-(1/2) (βᵀ B β - cᵀ β)` for the quadratic linking function.

## Main results

* `ComparisonTheorems.QuadraticLinking.coe_discriminantFunction_eq`: modulo the integers the number does
  not see these changes.
* `ComparisonTheorems.QuadraticLinking.exists_capValue_eq`: the values on the closed cores.
* `ComparisonTheorems.QuadraticLinking.isLinkingValue_of_isPresentation`: the value.
-/

open Metric AlgebraicTopology FloerAnalysis FurtherNotions FurtherNotions.QuadraticCorrection
  CGP.IsQuadraticLinkingValue
open scoped Manifold ContDiff Matrix

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {n : ℕ}

/-- **The discriminant function modulo the integers** sees neither integral changes of the
coordinates nor changes of the Chern vector by twice the image of the matrix. -/
theorem coe_discriminantFunction_eq {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm)
    {c c' e : Fin n → ℤ} (hc : ∀ i, Even (c i - B i i))
    (hc' : ∀ i, c' i = c i + 2 * (B *ᵥ e) i) {β β' : Fin n → ℂ}
    (hβ : ∀ i, ∃ l : ℤ, ∑ j, (B i j : ℂ) * (2 * β j) = 2 * l)
    (hβ' : ∀ i, ((β' i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = (β i : ℂ)) :
    ((discriminantFunction B c' β' : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      (discriminantFunction B c β : ℂ) := by
  have key : ∀ (s : Fin n → ℤ) (a : Fin n → ℂ), discriminantFunction B s a =
      Canon.surgeryQuadratic B (fun i => -s i) fun i => 2 * a i := fun s a => by
    simp [← discriminantFunction_neg_half]
  have hm : ∀ i, ∃ m : ℤ, 2 * β' i = 2 * β i + 2 * m := fun i => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (hβ' i).symm)
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linear_combination -2 * hm⟩
  choose m hm using hm
  have h := Canon.surgeryQuadratic_add_mulVec hB (fun i => 1 + c i + ∑ j, B i j) hβ e
  have h1 : ∀ i, Canon.chernVectorOfCharge B (fun i => 1 + c i + ∑ j, B i j) i = -c i := fun i => by
    simp only [Canon.chernVectorOfCharge]
    ring
  have h2 : ∀ i, Canon.chernVectorOfCharge B
      (fun i => 1 + c i + ∑ j, B i j + 2 * (B *ᵥ e) i) i = -c' i := fun i => by
    simp only [Canon.chernVectorOfCharge, hc']
    ring
  rw [funext h1, funext h2] at h
  rw [key, key, funext hm]
  refine (Canon.surgeryQuadratic_add_two_mul B hB _ (fun i => ?_) _ hβ m).trans h
  obtain ⟨r, hr⟩ := hc i
  exact ⟨-(r + (B *ᵥ e) i + B i i), by rw [hc']; linear_combination -hr⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : SmoothEulerStructure (𝓡 3) M}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {c : Fin n → ℤ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin n → ℂ × ℂ → W} {j : C(M, W)}
  {S : AlmostComplexPair oW} {a : relativeCocycles ℤ W ℤ (∅ : Set W) 2}

/-- **The values of the first Chern class on the closed cores** are the Chern vector of the
presentation, up to twice the image of the linking matrix: both are given by the charge of one
field. -/
theorem exists_capValue_eq
    (h : Manifold3.IsChargeStructure o T g
      (fun i => 1 - c i + ∑ l, framedLinkingMatrix T i l) τ)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x)
    (hS : RestrictsTo (-o) j S.spinC τ) (ha : S.IsChernClass (Submodule.Quotient.mk a)) :
    ∃ e : Fin n → ℤ, ∀ i, capValue φ a.1 i = c i + 2 * (framedLinkingMatrix T *ᵥ e) i := by
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  have : T2Space W := φ.t2Space
  have : CompactSpace W := φ.compactSpace
  obtain ⟨hjp, S', hS', v, hv, hn, rfl⟩ := hS
  let u : Canon.NonsingularVectorField 3 M := ⟨fun x => -v x, hv.neg.1, hv.neg.2.1⟩
  have e : (fun x => -u x) = v := funext fun x => neg_neg (v x)
  obtain ⟨R, σ, k, d, G, hk, hd⟩ := CGP.exists_hasCharge_of_isChargeStructure u (e ▸ hv)
    (by simp only [e]; exact h)
  obtain ⟨-, va, w, C, hC, hva, hcf, hkC⟩ := hk
  have hu : IsPositiveNormal o j S'.J fun y => u y := by
    have := hn.neg
    rwa [Manifold.Orientation.neg_neg] at this
  obtain ⟨d', hd', hcap⟩ := exists_odd_capValue_eq hW hjp hgj R G (R.tubeSign_eq_one h.1.2.1)
    ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' _).2 ha) hv.neg.1 hu hcf hC
    (hva.areHomotopicOn _)
  choose r hr using hd'
  refine ⟨fun l => d l + r (R.index l), fun i => ?_⟩
  have hsum : ∑ l, R.link.linkingMatrix (R.index i) l * d' l =
      ∑ l, framedLinkingMatrix T i l * (2 * r (R.index l) + 1) := by
    rw [← R.index.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by rw [R.linkingMatrix_eq, hr]
  have hi := hd i
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, mul_one] at hi hsum ⊢
  rw [hcap, hsum]
  simp only [mul_left_comm _ (2 : ℤ), ← Finset.mul_sum]
  rw [hkC] at hi
  linear_combination hi

variable {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1} {β : Fin n → ℂ}

/-- **The number of the handlebody** of a presentation is that of the presentation. -/
theorem coe_discriminantFunction_eq_of_isPresentation (h : IsPresentation o τ u T g β c)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x)
    {z : singularChain W (2 + 2)} (hz : Manifold.IsFundamentalCycle oW z)
    (hS : RestrictsTo (-o) j S.spinC τ) (ha : S.IsChernClass (Submodule.Quotient.mk a))
    {y : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2} (hy : IsConnectingLift j u y) :
    ((discriminantFunction (framedLinkingMatrix T) c β : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      ((-(1 / 2) * (intersection z y.1 y.1 - intersection z y.1 fun s => (a.1 s : ℂ)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨e, he⟩ := exists_capValue_eq h.1 hW hgj hS ha
  unfold intersection
  rw [← discriminantFunction_eq h.1.1.2.1 hW hz y (mem_relativeCocycles_iff.1 a.2).2]
  refine (coe_discriminantFunction_eq (L.linkingMatrix_isSymm _) h.2.1 he
    (exists_sum_two_mul_eq h.1.1 h.2.2) fun i => ?_).symm
  let μ : C(Circle, M) := ⟨fun z => g (T i (0, (z : ℂ))), h.1.1.continuousOn.comp_continuous
    ((T.contMDiff i).continuous.comp (by fun_prop)) fun z => T.mem_complement i 0 z.coe_ne_zero⟩
  exact (evalLoop_meridian hW h.1.1 hgj hy i (μ := μ) fun _ => rfl).symm.trans
    (h.2.2 i μ fun _ => rfl)

/-- **A surgery presentation gives a value** of the quadratic linking function, by means of its
handlebody. -/
theorem isLinkingValue_of_isPresentation [CompactSpace M] (h : IsPresentation o τ u T g β c)
    {x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))} (hu : IsPoincareDual o u x) :
    IsLinkingValue o τ x ((discriminantFunction (framedLinkingMatrix T) c β : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨W, _, _, _, _, _, oW, φ, b, η, j, hW, hjs, hj, hgj⟩ :=
    SpinSurface.exists_twoHandlebodyData_of_isSurgeryMap h.1.1
  lift j to C(M, W) using hjs.continuous
  obtain ⟨z, S, a, y, hz, hS, ha, hy⟩ := exists_structures hW hj hjs τ u
  refine ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, a, u, y, hz, hj, hS, ha, hu, hy,
    coe_discriminantFunction_eq_of_isPresentation h hW (fun x hx => hgj x fun hx' => ?_) hz hS ha
      hy⟩
  obtain ⟨i, p, hp, e⟩ := Set.mem_iUnion.1 hx'
  exact hx i p ((mem_ball_zero_iff.1 hp.2).trans (by norm_num)) e

end ComparisonTheorems.QuadraticLinking

end
