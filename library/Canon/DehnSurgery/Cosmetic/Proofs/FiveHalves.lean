/-
Opposite surgeries whose first two classes are carried to the first two classes.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.AdjacentClasses
import Canon.DehnSurgery.Cosmetic.Proofs.AdjacentSteps
import Canon.DehnSurgery.Cosmetic.Proofs.LabelledPair
import Canon.DehnSurgery.Cosmetic.Proofs.NeighbourMonodromy
import Canon.Lemmas.FurtherProofs.RationalSurgery.GukovManolescu.TorusPlumbing.SurgeryMoves

/-!
# The slopes whose first two classes are kept

In the labelling of the surgery formula the classes labelled zero and one have monodromy one up to
sign on the meridian.  So a homeomorphism of the surgeries `P / q` and `-P / q`, `P > 2`, cannot
keep the pair of these classes; this is how the slopes `5 / 2` and `-5 / 2` are excluded.

## Main results

* `FarFloer.Cosmetic.holdsForLabellings_hasAdjacentFirstClasses`: adjacency in the formula.
* `FarFloer.Cosmetic.false_of_keeps_first_two`: the pair cannot be kept.
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis Manifold3 Canon
open Set Function
open scoped Manifold ContDiff
open Metric (sphere)
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FarFloer.Cosmetic
  FurtherProofs.RationalSurgery.Manifold3

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- In some surgery map of slope `p / q` the first two classes of the naming `t` have, in every
frame, monodromy one up to sign on the meridian. -/
def HasAdjacentFirstClasses (T : Knot.Tube K) (P : ℕ) (p q : ℤ)
    (N : BordismB.ClosedOrientedManifold 3) {n : ℕ}
    (t : Fin n → SmoothEulerStructure (𝓡 3) N.carrier) : Prop :=
  ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier) (c : C(Circle, N.carrier)),
    IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) N.orientation g ∧
      (∀ w : Circle, c w = g (T.circleTube 0 (1, (w : ℂ)))) ∧
      ∀ i j : Fin n, (i : ℕ) = 0 → (j : ℕ) = 1 →
        ∀ (e : Fin 3 → (x : N.carrier) → TangentSpace (𝓡 3) x)
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
          ∃ k : ZMod P, (k = 1 ∨ k = -1) ∧ HasRootMonodromy he P (t i) (t j) (curvePath c) k

/-- The monodromy one up to sign does not depend on the order of the pair. -/
theorem exists_unit_monodromy_symm {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {P : ℕ}
    {s t : Manifold.VectorFieldClass (𝓡 3) X} {x : X} {γ : Path x x}
    (h : ∃ k : ZMod P, (k = 1 ∨ k = -1) ∧ HasRootMonodromy he P s t γ k) :
    ∃ k : ZMod P, (k = 1 ∨ k = -1) ∧ HasRootMonodromy he P t s γ k := by
  obtain ⟨k, hk, H⟩ := h
  exact ⟨-k, hk.symm.imp (fun e => by rw [e, neg_neg]) (fun e => by rw [e]), H.symm⟩

open Manifold3.TunnelFilling FloerAnalysis.Surgery FloerAnalysis.Diag KnotFloer.SurgeryFormula in
/-- **The labellings.**  In every labelling of the formula the first two classes are adjacent. -/
theorem holdsForLabellings_hasAdjacentFirstClasses (hT : T.IsZeroFramed) {P q : ℕ} {p : ℤ}
    (hP : 1 < P) (hpP : p.natAbs = P) (N : BordismB.ClosedOrientedManifold 3)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => (q : ℤ))
      N.orientation) :
    HoldsForLabellings T q p N.orientation (HasAdjacentFirstClasses T P p q N) := by
  subst hpP
  intro G Hb M R Hw hM hR hHw A₁ A H₁ H₂ ι hc₁ U₁ U₂ j hc hsur hz hadm r hr hlab c₀
  obtain ⟨g, hg, rfl⟩ := hsur
  have hp : p ≠ 0 := fun h => by simp [h] at hP
  have hQ := isRationalHomologySphere_of_isSurgeryMap hT hp hg
  have hcard : firstHomologyOrder N.carrier = p.natAbs := by
    rw [hN.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply,
      if_pos rfl, Knot.Link.linkingMatrix_apply_self, T.isZeroFramed_iff_corePair.1 hT 0,
      mul_zero, add_zero]
  obtain ⟨c, m, hc', hm, hcm⟩ := exists_meridianCurves hg G.frame
  refine ⟨g, c, hg, hc', fun a b ha hb e he => ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_neighbour_monodromy G hT hp hN hM hHw A₁ A hc₁ hc hr hlab (m := m)
    (fun s => hm s) he
  have h := (exists_adjacent_steps hQ N.orientation (Int.natAbs_ne_zero.2 hp) hcard hcm
    (exists_isLinkingValue_meridian hT hp hg c hc').1 hr.injective i₀ hi₀ (c₀ - 1)).1
  simpa [ha, hb] using h

/-- **The pair cannot be kept.**  If the surgeries `P / q` and `-P / q`, `P > 2`, have an
orientation-preserving homeomorphism, then it cannot be that in every complex of the knot the
classes with isomorphic cones keep the pair of the first two. -/
theorem false_of_keeps_first_two (hT : T.IsZeroFramed) {P q : ℕ} (hP : 2 < P)
    (hq : 1 ≤ q) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e)
    (hkeep : ∀ (G : Type) (C : KnotComplex G) (hC : HasFlipEquivalence C)
      (hcol : SurgeryFormula.HasSphereColumn C),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) →
      PlusCone.eulerMoment C 0 = 1 → PlusCone.eulerMoment C 1 = 0 →
      PlusCone.eulerMoment C 2 = 0 → PlusCone.vee C 0 = 0 →
      HatCone.vHat hcol 0 = HatCone.hHat hcol hC 0 →
      ∀ π : Fin P ≃ Fin P, (∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
          (coneHomologyDegree C hC (fun k => ((π i : ℤ) + -(P : ℤ) * k) / q) 1)) →
        ∀ x : Fin P, (π x : ℕ) < 2 ↔ (x : ℕ) < 2) :
    False := by
  obtain ⟨N, N', hN, hN', Φ, hΦ⟩ := exists_closed_models hM hM' he
  obtain ⟨G, C, hC, hcol, hmodel, h0, h1, h2, hV, hhat, t, t', π, -, -, ht, ht', hπ⟩ :=
    exists_labelledOppositeComplex hT (by omega : 1 ≤ P) hq hq N N' hN hN' Φ hΦ
      (holdsForLabellings_hasAdjacentFirstClasses hT (by omega) (Int.natAbs_natCast P) N hN)
      (holdsForLabellings_hasAdjacentFirstClasses hT (P := P) (by omega) (by simp) N' hN')
  have hkeep' := hkeep G C hC hcol hmodel h0 h1 h2 hV hhat π fun i => (hπ i).2
  obtain ⟨g, c, hg, hc, hadj⟩ := ht
  obtain ⟨g', c', hg', hc', hadj'⟩ := ht'
  -- the slope of the second surgery read as `P / -q`
  have hneg : IsSurgeryMap (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => -(q : ℤ)) N'.orientation g' := by
    have h := hg'.neg_coefficient 0
    have e1 : Function.update (fun _ : Fin 1 => -(P : ℤ)) 0 (- -(P : ℤ)) = fun _ => (P : ℤ) :=
      funext fun a => by rw [Subsingleton.elim a 0, update_self, neg_neg]
    have e2 : Function.update (fun _ : Fin 1 => (q : ℤ)) 0 (-(q : ℤ)) = fun _ => -(q : ℤ) :=
      funext fun a => by rw [Subsingleton.elim a 0, update_self]
    rwa [e1, e2] at h
  let i₀ : Fin P := ⟨0, by omega⟩
  let i₁ : Fin P := ⟨1, by omega⟩
  have hne : (π i₀ : ℕ) ≠ (π i₁ : ℕ) := fun h => by
    simpa [i₀, i₁] using π.injective (Fin.ext h)
  have hlt₀ : (π i₀ : ℕ) < 2 := (hkeep' i₀).2 (show (0 : ℕ) < 2 by omega)
  have hlt₁ : (π i₁ : ℕ) < 2 := (hkeep' i₁).2 (show (1 : ℕ) < 2 by omega)
  have hdvd : (P : ℤ) ∣ 2 :=
    dvd_two_of_adjacent_isCarriedBy hT (p := (P : ℤ)) (by omega) hg hneg c hc c' hc' Φ hΦ
      (hπ i₀).1 (hπ i₁).1 (fun e he => hadj _ _ rfl rfl e he) fun e he => by
        rcases (by omega : ((π i₀ : ℕ) = 0 ∧ (π i₁ : ℕ) = 1) ∨
            ((π i₁ : ℕ) = 0 ∧ (π i₀ : ℕ) = 1)) with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
        · exact hadj' _ _ (by simpa using h₀) (by simpa using h₁) e he
        · exact exists_unit_monodromy_symm (hadj' _ _ (by simpa using h₁) (by simpa using h₀) e he)
  have := Int.le_of_dvd two_pos hdvd
  omega

end FarFloer.Cosmetic

end
