/-
Pairs of linear maps read in a common chart.
-/
import Canon.Lemmas.Bordism.P1.PairPullback

/-!
# Pairs of linear maps read in a common chart

Families of pairs on two manifolds are compared along two maps from a third one, which factor
through one common map, when both families are pulled back there to the same pair.

## Main definitions

* `Manifold.ReadsAs`: a family of pairs has a given value in a chart.

## Main results

* `Manifold.ReadsAs.pullsBack`: families with the same value have the same pull-back.
* `Manifold.IsDataAt.eq_of_frequently`: equality of smooth families is a closed condition.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
  {Z' : Type*} [TopologicalSpace Z'] [ChartedSpace H Z']
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {ER : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER]
  {HR : Type*} [TopologicalSpace HR] {K : ModelWithCorners ℝ ER HR}
  {R : Type*} [TopologicalSpace R] [ChartedSpace HR R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near `r` the map `c ∘ g` factors through `C`, and the second factor pulls the family `p` back to
the pair `θ` at `C r`. -/
def ReadsAs (K : ModelWithCorners ℝ ER HR) (I : ModelWithCorners ℝ E H)
    (p : Z → (E →L[ℝ] F) × (F →L[ℝ] E)) (c : X → Z) (g : R → X) (C : R → R) (r : R)
    (θ : (ER →L[ℝ] F) × (F →L[ℝ] ER)) : Prop :=
  ∃ f : R → Z, c ∘ g =ᶠ[𝓝 r] f ∘ C ∧ MDifferentiableAt K I f (C r) ∧
    Injective (show ER →L[ℝ] E from mfderiv K I f (C r)) ∧ PullsBack K I p f (C r) θ

variable {p : Z → (E →L[ℝ] F) × (F →L[ℝ] E)} {p' : Z' → (E →L[ℝ] F) × (F →L[ℝ] E)}
  {c : X → Z} {c' : X → Z'} {g : R → X} {C : R → R} {r : R} {θ : (ER →L[ℝ] F) × (F →L[ℝ] ER)}

/-- **Families with the same value in a chart have the same pull-back.** -/
theorem ReadsAs.pullsBack [CompleteSpace ER] (h : ReadsAs K I p c g C r θ)
    (h' : ReadsAs K I p' c' g C r θ)
    (hg : IsLocalDiffeomorphAt K I ∞ g r) (hC : MDifferentiableAt K K C r)
    (hc : MDifferentiableAt I I c (g r)) (hc' : MDifferentiableAt I I c' (g r))
    {q : (E →L[ℝ] F) × (F →L[ℝ] E)} (hq : PullsBack I I p c (g r) q) :
    PullsBack I I p' c' (g r) q := by
  obtain ⟨f, hf, hfd, hfi, hfθ⟩ := h
  obtain ⟨f', hf', hfd', -, hfθ'⟩ := h'
  have hgd : MDifferentiableAt K I g r := hg.mdifferentiableAt (by simp)
  have hgi := isInvertible_mfderiv hg
  set s : (ER →L[ℝ] F) × (F →L[ℝ] ER) :=
    (q.1.comp (show ER →L[ℝ] E from mfderiv K I g r),
      (show ER →L[ℝ] E from mfderiv K I g r).inverse.comp q.2)
  have hs : PullsBack K I (fun _ => q) g r s :=
    ⟨rfl, ContinuousLinearMap.ext fun w => hgi.self_apply_inverse _⟩
  have h1 : PullsBack K I p (f ∘ C) r s := (hs.comp hq hgd hc).congr hf
  have h2 : PullsBack K K (fun _ => θ) C r s := h1.of_comp hfθ hC hfd hfi
  have h3 : PullsBack K I p' (c' ∘ g) r s := (h2.comp hfθ' hC hfd').congr hf'.symm
  have hcg : (show ER →L[ℝ] E from mfderiv K I (c' ∘ g) r) =
      (show E →L[ℝ] E from mfderiv I I c' (g r)).comp (show ER →L[ℝ] E from mfderiv K I g r) :=
    mfderiv_comp r hc' hgd
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hgi.surjective v
    have h4 := DFunLike.congr_fun h3.1 v
    rw [hcg] at h4
    exact h4
  · refine Eq.trans ?_ h3.2
    rw [hcg, ContinuousLinearMap.comp_assoc, hs.2]

/-- **Equality of smooth families of pairs is a closed condition.** -/
theorem IsDataAt.eq_of_frequently [IsManifold I ∞ X]
    {q q' : X → (E →L[ℝ] F) × (F →L[ℝ] E)} {x : X} (h : IsDataAt I q x) (h' : IsDataAt I q' x)
    (he : ∃ᶠ y in 𝓝 x, q y = q' y) : q x = q' x := by
  have hx : ∀ v, tangentCoordChange I x x x v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source x)
  refine Prod.ext (ContinuousLinearMap.ext fun v => ?_) (ContinuousLinearMap.ext fun w => ?_)
  · have h1 := tendsto_nhds_unique_of_frequently_eq
      (ContMDiffAt.continuousAt (h.coframe : ContMDiffAt I _ ∞ _ x)).tendsto
      (ContMDiffAt.continuousAt (h'.coframe : ContMDiffAt I _ ∞ _ x)).tendsto
      (he.mono fun y hy => by simp only [hy])
    have h2 := DFunLike.congr_fun h1 v
    change (q x).1 (tangentCoordChange I x x x v) = (q' x).1 (tangentCoordChange I x x x v) at h2
    rwa [hx] at h2
  · have h1 := tendsto_nhds_unique_of_frequently_eq
      (ContMDiffAt.continuousAt (h.frame : ContMDiffAt I _ ∞ _ x)).tendsto
      (ContMDiffAt.continuousAt (h'.frame : ContMDiffAt I _ ∞ _ x)).tendsto
      (he.mono fun y hy => by simp only [hy])
    exact (hx _).symm.trans ((DFunLike.congr_fun h1 w).trans (hx _))

end Manifold

end
