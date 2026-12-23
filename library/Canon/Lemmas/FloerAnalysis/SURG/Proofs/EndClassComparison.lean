/-
The classes of a winding diagram in the middle diagram of a step.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassShift
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.JoinedWaves
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryAssembly

/-!
# The classes along the quadruple of a step

In the quadruple of a step let the product of the tops be one at the top, the translates be joined
to their generators through the top, and the two last pairs of upper families be joined to waves.
Then no class of the winding diagram, the label one less, has more rank than that of the middle
diagram, at some paths of any generic sets.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_classes_le_middle`: the inequality.
-/

noncomputable section

open Set Function Filter Finsupp Module HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology Real TensorProduct

namespace FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand

open Isotopy (wave)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S} {a b : ℕ}
  {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ} {Hw Hw' : Fin d → ℝ → ℝ}
  {P' : Fin d → ℝ × ℝ → ℝ} {f : Fin d → ℝ → ℝ} {v : ℝ × ℝ}

/-- **No class drops towards the middle.** -/
theorem exists_classes_le_middle (hL : F.IsLongitudeBand κ L) (I : BP.MoveInputs)
    (hM : F.IsBandLifts Hb M) (hHw : F.IsWindingLifts a (b + 1) M Hw)
    (hHw' : F.IsWindingLifts (a + 1) b M Hw') (hP' : F.IsWindingBandLifts L (a + 1) b Hw' P')
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Periodic (f j) (2 * π))
    (hsmall : ∀ j s, |f j s| < 1) (hv : |v.1| + |v.2| < 1) {φ : ℝ} (hφ : |φ| ≤ 1 / 4)
    (hv₀ : wave v φ = 0)
    (h : F.IsStepQuadruple L a b f v) (hadm : (F.stepQuadruple h).IsAdmissible)
    (hwaves : IsJoinedToWaves {F.wPoint} (F.winding a (b + 1)) (F.graphFamily L (a + 1) b f) ∧
      IsJoinedToWaves {F.wPoint} (F.graphFamily L (a + 1) b f)
        (F.graphFamily L a (b + 1) fun _ => wave v))
    (Δ : MultiAnalyticData (F.stepQuadruple h))
    (htri : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts (F.stepQuadruple h) ∅ J K)
    {u p φ₁ φ₂ ρ : Fin d → ℝ} {g k' : Fin d → ℝ → ℝ}
    (W : ∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
      (F.graphFamily L (a + 1) b f) (F.graphFamily L a (b + 1) fun _ => wave v) k (u k) φ (p k)
      (φ₁ k) (φ₂ k) (ρ k) (g k) (k' k))
    {θ : (F.stepQuadruple h).Generator 1 2} {θ' : (F.stepQuadruple h).Generator 2 3}
    {θ'' : (F.stepQuadruple h).Generator 1 3}
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp (u k)))
    (hθ'' : θ''.1 = SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp φ))
    {e : (F.stepQuadruple h).Generator 0 1 ≃ (F.stepQuadruple h).Generator 0 3}
    (hclass : ∀ x, Nonempty (TriangleClass (torus (range ∘ (F.stepQuadruple h).curve 0))
      (torus (range ∘ (F.stepQuadruple h).curve 1)) (torus (range ∘ (F.stepQuadruple h).curve 3))
      x.1 θ''.1 (e x).1))
    (acyclic : ∀ x, ¬ Relation.TransGen (TriangleStep e) x x)
    (hdiag : ∀ (x : (F.stepQuadruple h).Generator 0 1) (y : (F.stepQuadruple h).Generator 1 3)
      (χ : S → ℤ), y ≠ θ'' →
      HS.IsTriangleDomain ((F.stepQuadruple h).curve 0) ((F.stepQuadruple h).curve 1)
        ((F.stepQuadruple h).curve 3) x.1 y.1 (e x).1 χ →
      (∀ z ∈ range (F.stepQuadruple h).w, χ z = 0) →
      ¬ ∀ z ∈ (univ \ (circleSet ((F.stepQuadruple h).curve 0) ∪
        circleSet ((F.stepQuadruple h).curve 1))) \ circleSet ((F.stepQuadruple h).curve 3),
        0 ≤ χ z)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)))
    (htop : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
      (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
      ∀ R, HoldsForGenericTriangleFamily (range ∘ (F.stepQuadruple h).curve 1)
          (range ∘ (F.stepQuadruple h).curve 2) (range ∘ (F.stepQuadruple h).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R →
        ∃ K, R K ∧ triangleMap (range ∘ (F.stepQuadruple h).curve 1)
          (range ∘ (F.stepQuadruple h).curve 2) (range ∘ (F.stepQuadruple h).curve 3)
          (F.stepQuadruple h).w K (single θ 1 ⊗ₜ single θ' 1) θ'' = 1)
    (hone : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
      ∀ R, HoldsForGenericTriangleFamily (range ∘ (F.stepQuadruple h).curve 0)
          (range ∘ (F.stepQuadruple h).curve 1) (range ∘ (F.stepQuadruple h).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R →
        ∃ K, R K ∧ ∀ x, triangleMap (range ∘ (F.stepQuadruple h).curve 0)
          (range ∘ (F.stepQuadruple h).curve 1) (range ∘ (F.stepQuadruple h).curve 3)
          (F.stepQuadruple h).w K (single x 1 ⊗ₜ single θ'' 1) (e x) = 1)
    {P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (hP₂ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂) :
    ∃ J J₂, P₁ J ∧ P₂ J₂ ∧
      let lab := fun x : (F.windingDiagram a (b + 1)).Generator =>
        surgeryLabel (a + 1 + b + 1) (F.winding a (b + 1)) Hw x.1 - 1
      let labm := fun x : ((F.stepQuadruple h).pair 0 2 (by decide)).Generator =>
        surgeryLabel (a + 1 + b + 1) (F.graphFamily L (a + 1) b f) (fun j s => P' j (s, f j s)) x.1
      ∀ l : ZMod (a + 1 + b + 1), finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {l} ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent labm labm
          {l} (((F.stepQuadruple h).pair 0 2 (by decide)).hatDifferential J₂))) := by
  obtain ⟨P, hP⟩ := exists_windingBandLifts hL hHw
  have hws : ∀ (_ : Fin d), ContDiff ℝ ∞ (wave v) := fun _ => Isotopy.contDiff_wave v
  have hwp : ∀ (_ : Fin d), Periodic (wave v) (2 * π) := fun _ => Isotopy.periodic_wave v
  have hw1 : ∀ (_ : Fin d) (s : ℝ), |wave v s| < 1 := fun _ s =>
    (Isotopy.abs_wave_le v s).trans_lt hv
  have hn : (a + 1 + b + 1 : ℕ) = a + (b + 1) + 1 := by omega
  have hwave : range (F.stepQuadruple h).w = {F.wPoint} := range_const
  refine exists_finrank_classHomology_le Δ (θ := θ) (θ' := θ') (θ'' := θ'') (e := e)
    (lab₁ := fun x => surgeryLabel (a + 1 + b + 1) (F.winding a (b + 1)) Hw x.1 - 1)
    (lab₂ := fun x => surgeryLabel (a + 1 + b + 1) (F.graphFamily L (a + 1) b f)
      (fun j s => P' j (s, f j s)) x.1)
    (lab₃ := fun x => surgeryLabel (a + 1 + b + 1) (F.graphFamily L a (b + 1) fun _ => wave v)
      (fun j s => P j (s, wave v s)) x.1 - 1)
    (fun x y ψ _ => congrArg (· - 1) (surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
      (F.isCurveFamily_winding a (b + 1)) F.map_lower hHw.isLift hHw.add_two_pi
      (windingDegree_cast_eq_zero hn) ψ))
    (fun x y ψ _ => hP'.surgeryLabel_eq_of_graphDisc hL rfl hf hper hsmall ψ)
    (fun x y ψ _ => congrArg (· - 1) (hP.surgeryLabel_eq_of_graphDisc hL hn hws hwp hw1 ψ))
    (fun x y ψ _ => hP'.surgeryLabel_eq_sub_one_of_stepTriangle hL hM hHw hHw' (by omega) hf hper
      hsmall hφ W hθ ψ)
    (fun x => ?_) acyclic hdiag hO ?_ ?_ htop hone htri P₁ P₂ hP₁ hP₂
  · refine congrArg (· - 1) ?_
    obtain ⟨ψ⟩ := hclass x
    refine (surgeryLabel_eq_add_of_triangleClass (s := fun _ => φ) (m := fun _ => 0)
      F.isCurveFamily_lower (F.isCurveFamily_winding a (b + 1))
      (hL.isCurveFamily_graphFamily hws hwp hw1) F.map_lower hHw.isLift
      (hP.isLift_graphFamily hL (fun j => (hws j).continuous) hwp) hHw.add_two_pi
      (hP.add_two_pi_graph hwp) (windingDegree_cast_eq_zero hn) (windingDegree_cast_eq_zero hn)
      hθ''.symm ?_ (fun k => by simp [hv₀, hP.apply_zero]) ψ).trans (by simp)
    refine Eq.trans (congrArg SymmetricProductSpace.mk (funext fun k => ?_)) hθ''.symm
    rw [hL.graphFamily_exp hwp, hv₀, hL.winding_exp]
  · obtain ⟨G, hG, hd, hz⟩ := IsJoinedToWaves.holdsForGenericPath_eq_zero I
      (D := (F.stepQuadruple h).pair 1 2 (by decide)) (hwave.symm ▸ hwaves.1) rfl
      (hadm.pair (by decide)) (Δ.pairData 1 2 (by decide))
    exact ⟨G, hG, hd, fun J hJ => LinearMap.congr_fun (hz J hJ) _⟩
  · obtain ⟨G, hG, hd, hz⟩ := IsJoinedToWaves.holdsForGenericPath_eq_zero I
      (D := (F.stepQuadruple h).pair 2 3 (by decide)) (hwave.symm ▸ hwaves.2) rfl
      (hadm.pair (by decide)) (Δ.pairData 2 3 (by decide))
    exact ⟨G, hG, hd, fun J hJ => LinearMap.congr_fun (hz J hJ) _⟩

end FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand

end
