/-
A witnessed move of the upper circles keeps a relation of diagrams when every short step does.
-/
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.ISO.Reachable
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.ISO.Segment.Basic

/-!
# One segment of an isotopy

A witnessed move of one family against the lower circles is a chain of short steps that avoid the
basepoints, the further points and the witness.  Every node of the chain is a diagram on the same
surface for which the witness still works, so a transitive relation that holds for one short step
from a diagram with a witness holds between the two ends.

## Main results

* `FloerAnalysis.Isotopy.IsStepInvariant`: one short step keeps a relation.
* `FloerAnalysis.Isotopy.StepInvariance`: one short step keeps the hat complex.
* `FloerAnalysis.Isotopy.rel_of_witnessedMove`: the chain of short steps of a witnessed move.
* `FloerAnalysis.Isotopy.IsMoveRelation.of_witnessedMove`: then so does a witnessed move.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function HeegaardFloer Manifold3
open BP (MarkedDiagram)
open scoped Topology Manifold ContDiff Real

/-- A short step keeps the relation `R`: circles `c` with the witness `Q` against the lower
circles, and circles `c'` which in common bands off the basepoints, the further points and the
witness are the graphs of a quarter of the sine over them, meeting them off the lower circles. -/
def IsStepInvariant (R : MarkedDiagram → MarkedDiagram → Prop) : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses D.lower c)
    (hx' : CurveFamily.Crosses D.lower c') (G : Fin D.d → ℝ × ℝ → D.Surface),
    Q.Finite → IsCircleWitness (range D.w) Q D.lower c →
    IsBandFamily (range D.w ∪ ↑z ∪ Q) G → (∀ i, range (c i) = range fun t => G i (t, 0)) →
    (∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
    (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower) →
    (∀ p ∈ z, p ∉ circleSet D.lower) →
    R ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩
      ⟨withCircles (isDiagramFamily_lower D) hc' hx', z⟩

/-- A short step keeps the hat complex. -/
abbrev StepInvariance : Prop := IsStepInvariant SameHat

variable {D : PointedDiagram} {c c' : Fin D.d → Circle → D.Surface}

/-- **The chain of a witnessed move.**  A relation of families of circles against the lower ones
that is transitive through families with a witness holds between the ends of a witnessed move
when it holds for families with the same circles and for every short step. -/
theorem rel_of_witnessedMove {T : (Fin D.d → Circle → D.Surface) →
      (Fin D.d → Circle → D.Surface) → Prop} {z : Finset D.Surface}
    (same : ∀ c₀ c₁, IsDiagramFamily D c₀ → IsDiagramFamily D c₁ →
      CurveFamily.Crosses D.lower c₀ → CurveFamily.Crosses D.lower c₁ →
      (∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q D.lower c₀) →
      (∀ p ∈ z, p ∉ circleSet c₀) → range (range ∘ c₁) = range (range ∘ c₀) → T c₀ c₁)
    (trans : ∀ c₀ c₁ c₂, IsDiagramFamily D c₁ → CurveFamily.Crosses D.lower c₁ →
      T c₀ c₁ → T c₁ c₂ → T c₀ c₂)
    (step : ∀ (Q : Set D.Surface) (c₀ c₁ : Fin D.d → Circle → D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface), IsDiagramFamily D c₀ → IsDiagramFamily D c₁ →
      CurveFamily.Crosses D.lower c₀ → CurveFamily.Crosses D.lower c₁ →
      Q.Finite → IsCircleWitness (range D.w) Q D.lower c₀ →
      IsBandFamily (range D.w ∪ ↑z ∪ Q) G → (∀ i, range (c₀ i) = range fun t => G i (t, 0)) →
      (∀ i, range (c₁ i) = range fun t => G i (t, 1 / 4 * Real.sin t)) →
      (∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower) → T c₀ c₁)
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (h : IsWitnessedMove D (↑z : Set D.Surface) D.lower c c') : T c c' := by
  obtain ⟨Q, hQ, hwit, hiso⟩ := h
  set K : Set D.Surface := range D.w ∪ ↑z ∪ Q with hKdef
  have hK : IsClosed K := (((finite_range D.w).union z.finite_toSet).union hQ).isClosed
  have hwK : range D.w ⊆ K := subset_union_left.trans subset_union_left
  have hbQ : range D.w ∪ Q ⊆ K := union_subset hwK subset_union_right
  have hr : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hzc : ∀ p ∈ z, p ∉ circleSet c := fun p hp =>
    disjoint_left.1 (disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm hiso))
      (Or.inl (Or.inr hp))
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  -- the two ends are transverse
  set α : Fin D.d → ℝ → D.Surface := fun i => D.lower i ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp D.lower_isSmoothEmbedding
    D.lower_disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Fin D.d → Circle → D.Surface) i, range (b i ∘ Circle.exp) = range (b i) :=
    fun b i => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) (b i)
  have hend : ∀ (b : Fin D.d → Circle → D.Surface) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IsDiagramFamily D b → CurveFamily.Crosses D.lower b →
      (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb hbx heq
    refine (isTransverse_comp_exp D.lower_isSmoothEmbedding hb.isSmoothEmbedding hbx).of_range_eq
      (isCircleSystem_comp_exp (K := ∅) hb.isSmoothEmbedding hb.disjoint fun i => disjoint_empty _)
      (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp b j).symm⟩
  have ht0 := hend c 0 (by simp) hc hx h0
  have ht1 := hend c' 1 (by simp) hc' hx' h1
  have hsteps := exists_shortSteps hK (show (0 : ℝ) < 1 / 4 by norm_num) (fun i => hα.contMDiff i)
    hγ hsys hγp ht0 ht1
  -- the circles of a node
  set N : (Fin D.d → ℝ → D.Surface) → Fin D.d → Circle → D.Surface :=
    fun β i => Manifold.circleDescent (β i)
  have hNr : ∀ β, IsCircleSystem K β → ∀ i, range (N β i) = range (β i) := fun β hβ i =>
    Manifold.range_circleDescent (hβ.periodic i)
  have hNx : ∀ β, IsCircleSystem K β → IsTransverse α β → CurveFamily.Crosses D.lower (N β) := by
    intro β hβ ht i j s u hsu
    have := ht.velocity_circleDescent hα hβ i j s u
      (by simpa [α, N, Manifold.circleDescent_comp_exp] using hsu)
    simpa [α, N, Manifold.circleDescent_comp_exp] using this
  -- the first node has the circles `c`
  have hs0 := hsys 0 (by simp)
  have hN0 : range (range ∘ N fun i θ => γ i (0, θ)) = range (range ∘ c) := by
    rw [← h0]
    exact congrArg range (funext fun i => hNr _ hs0 i)
  have hset0 : circleSet (N fun i θ => γ i (0, θ)) = circleSet c := by
    have := congrArg Set.sUnion hN0
    simpa only [Set.sUnion_range, Function.comp_apply, circleSet] using this
  have hfam0 : IsDiagramFamily D (N fun i θ => γ i (0, θ)) := by
    refine ⟨fun i => hs0.isSmoothEmbedding_circleDescent i, fun i j hij => ?_, ?_, ?_⟩
    · simpa only [hNr _ hs0] using hs0.disjoint hij
    · rw [hset0]
      exact hc.w_notMem
    · rw [hset0]
      exact hc.component
  -- along the chain
  have key : ∀ β, Relation.ReflTransGen (IsShortStep K (1 / 4) α) (fun i θ => γ i (0, θ)) β →
      IsDiagramFamily D (N β) ∧ CurveFamily.Crosses D.lower (N β) ∧
        IsCircleWitness (range D.w) Q D.lower (N β) ∧ T c (N β) := by
    intro β hβ
    induction hβ with
    | refl =>
      refine ⟨hfam0, hNx _ hs0 ht0, ?_, ?_⟩
      · obtain ⟨hd, F, G, hF, hG, hW⟩ := hwit
        exact ⟨by rwa [hset0], F, G, hF, hG.trans hN0.symm, hW⟩
      · exact same c _ hc hfam0 hx (hNx _ hs0 ht0) ⟨Q, hQ, hwit⟩ hzc hN0
    | @tail β₁ β₂ _ hs ih =>
      obtain ⟨hb, hbx, hw, hrel⟩ := ih
      have hi := hs.isSmoothCircleIsotopy hr
      have hb' : IsDiagramFamily D (N β₂) := hb.move hK hwK hi
        (fun i => hs.system_right.isSmoothEmbedding_circleDescent i) fun i j hij => by
          simpa only [hNr _ hs.system_right] using hs.system_right.disjoint hij
      refine ⟨hb', hNx _ hs.system_right hs.transverse_right, hw.move hK hbQ hi,
        trans _ _ _ hb hbx hrel ?_⟩
      obtain ⟨G, hG, hG0, hG1, hGα⟩ := hs.exists_bands
      refine step Q _ _ G hb hb' hbx (hNx _ hs.system_right hs.transverse_right) hQ hw hG
        (fun i => (hNr _ hs.system_left i).trans (hG0 i))
        (fun i => (hNr _ hs.system_right i).trans (hG1 i)) fun i t ht hm => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      obtain ⟨σ, hσ⟩ := (hexp D.lower j).ge hj
      exact hGα i j σ t ht hσ
  -- the last node has the circles `c'`
  obtain ⟨hb1, hbx1, hw1, hrel⟩ := key _ hsteps
  refine trans _ _ _ hb1 hbx1 hrel ?_
  have hs1 := hsys 1 (by simp)
  have hN1 : range (range ∘ c') = range (range ∘ N fun i θ => γ i (1, θ)) := by
    rw [← h1]
    exact congrArg range (funext fun i => (hNr _ hs1 i).symm)
  refine same _ c' hb1 hc' hbx1 hx' ⟨Q, hQ, hw1⟩ (fun p hp hm => ?_) hN1
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  obtain ⟨θ, hθ⟩ := (hNr _ hs1 i).le hi
  refine hs1.notMem i θ ?_
  rw [show γ i (1, θ) = p from hθ]
  exact Or.inl (Or.inr hp)

/-- **A witnessed move keeps a relation** if every short step does. -/
theorem IsMoveRelation.of_witnessedMove {R : MarkedDiagram → MarkedDiagram → Prop}
    (hR : IsMoveRelation R) (hstep : IsStepInvariant R) {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower) (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    (h : IsWitnessedMove D (↑z : Set D.Surface) D.lower c c') :
    R ⟨withCircles (isDiagramFamily_lower D) hc hx, z⟩
      ⟨withCircles (isDiagramFamily_lower D) hc' hx', z⟩ := by
  refine rel_of_witnessedMove (T := fun c₀ c₁ => ∀ (h₀ : IsDiagramFamily D c₀)
      (x₀ : CurveFamily.Crosses D.lower c₀) (h₁ : IsDiagramFamily D c₁)
      (x₁ : CurveFamily.Crosses D.lower c₁),
      R ⟨withCircles (isDiagramFamily_lower D) h₀ x₀, z⟩
        ⟨withCircles (isDiagramFamily_lower D) h₁ x₁, z⟩)
    (fun c₀ c₁ _ _ _ _ hw hz₀ hr h₀ x₀ h₁ x₁ => ?_)
    (fun c₀ c₁ c₂ hm xm h₀₁ h₁₂ h₀ x₀ h₂ x₂ => hR.trans (h₀₁ h₀ x₀ hm xm) (h₁₂ hm xm h₂ x₂))
    (fun Q c₀ c₁ G _ _ _ _ hQ hw hG e₀ e₁ hoff h₀ x₀ h₁ x₁ =>
      hstep D z Q h₀ h₁ x₀ x₁ G hQ hw hG e₀ e₁ hoff hz)
    hc hc' hx hx' h hc hx hc' hx'
  obtain ⟨Q, -, hw⟩ := hw
  exact hR.of_range_eq (ha := isDiagramFamily_lower D) (hc := h₀) (hx := x₀) rfl hr
    (isAdmissible_withCircles _ h₀ x₀ hw)
    fun p hp i => ⟨fun hm => hz p hp (mem_iUnion.2 ⟨i, hm⟩),
      fun hm => hz₀ p hp (mem_iUnion.2 ⟨i, hm⟩)⟩

end Isotopy

end FloerAnalysis
