/-
Dilates of an observable on sections over an open set.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Dilation.Euler
import Canon.Lemmas.FieldTheory.BV.Insertion.Affine

/-!
# Dilates of an observable on sections over an open set

The values of the dilates of an observable on a section over an open set are smooth functions of
the factor, for all factors that keep its support inside the open set.

## Main results

* `BVTheory.hasDerivAt_observableValue_dilateJet`: smoothness and the derivative.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ}

/-- The derivative of a functional along a smooth curve of arrays. -/
theorem IsDistribution.hasDerivAt_apply {F : Functional E k} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) {σ : ℝ → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) {t : ℝ}
    {σ' : Kernel E k} (h : ∀ y, HasDerivAt (fun t => σ t y) (σ' y) t) :
    HasDerivAt (fun t => F (σ t)) (F σ') t := by
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ∀ t, p (e t) = t := fun t => by simp [p, e]
  have hσ' : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 1) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      σ (p q.1) q.2 := hσ.comp ((p.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have h1 := ((hF.contDiff_apply hFc (σ := fun x => σ (p x)) hσ').differentiable (by simp)
    (e t)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t e.hasDerivAt
  simp only [Function.comp_def, hp] at h2
  refine h2.congr_deriv ?_
  have he : e 1 = EuclideanSpace.single 0 1 := by simp [e]
  rw [he, hF.fderiv_apply hFc (σ := fun x => σ (p x)) hσ']
  refine congrArg F (funext fun y => ?_)
  have h3 : HasFDerivAt (fun x => σ (p x) y) _ (e t) :=
    ((hp t).symm ▸ h y).hasFDerivAt.comp (e t) p.hasFDerivAt
  rw [h3.fderiv]
  simp [p]

variable {U V : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}

/-- The derivative of the dilates of an observable at the factor one. -/
theorem hasDerivAt_dilateJet (hO : IsClassicalObservable U d O) {m : ℕ} {s : Kernel E m}
    (hs : IsSmoothKernel s) : HasDerivAt (fun r => dilateJet w r O m s)
      (coderivation 0 (linearInsertion (eulerOp w)) O m s) 1 := by
  simp only [dilateJet_apply _ _ hs]
  rw [coderivation_eulerOp hO hs]
  refine (hO.isDistribution m).hasDerivAt_apply (hO.hasCompactSupportIn m).isCompact_distSupport
    (hs.contDiff_dilateKernel w) fun y => ?_
  simpa [dilateKernel_one] using hasDerivAt_dilateKernel (w := w) hs one_ne_zero y

/-- **The values of the dilates of an observable on a section** over an open set are smooth
functions of the factor, and the infinitesimal dilation gives the derivative. -/
theorem hasDerivAt_observableValue_dilateJet (hE : ∀ x, E.proj x = 1) (hV : IsOpen V)
    (hO : IsClassicalObservable U d O) (a : SectionOver E V) {t : ℝ} (ht0 : t ≠ 0)
    (ht : ∀ y ∈ U, t • y ∈ V) :
    ContDiffAt ℝ ∞ (fun t => observableValue V a (dilateJet w t O)) t ∧
      HasDerivAt (fun t => observableValue V a (dilateJet w t O)) (t⁻¹ * observableValue V a
        (dilateJet w t (coderivation 0 (linearInsertion (eulerOp w)) O))) t := by
  have hO' := (isFieldOperator_eulerOp hE w).isLocalVectorField.mem hO
  set O' := coderivation 0 (linearInsertion (eulerOp w)) O
  obtain ⟨C, hCU, hC, hs⟩ := hO.hasCompactSupportIn a.degree
  obtain ⟨C', hCU', hC', hs'⟩ := hO'.hasCompactSupportIn a.degree
  -- the factors near `t` keep the supports inside `V`
  obtain ⟨N, hNt, hNV, hN⟩ := local_compact_nhds
    ((hC.union hC').eventually_forall_of_forall_eventually (x₀ := t) (P := fun r y => r • y ∈ V)
      fun y hy => (continuous_smul.tendsto (t, y)).eventually
        (hV.mem_nhds (ht y (union_subset hCU hCU' hy))))
  obtain ⟨v, hv, hrep⟩ := exists_representative hV a (isCompact_univ_pi fun _ =>
    (hN.prod (hC.union hC')).image continuous_smul) (pi_mono fun _ _ => by
      rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      exact hNV hr y hy)
  have key : ∀ {p : ℤ} {A : Jet E}, IsClassicalObservable U p A →
      distSupport (A a.degree) ⊆ univ.pi (fun _ => C ∪ C') → ∀ r ∈ N,
        observableValue V a (dilateJet w r A) = A a.degree (dilateKernel w r v) :=
    fun {p A} hA hsupp r hr => by
      obtain ⟨h1, h2⟩ := (isLocalArrayMap_dilateKernel hE w r).comp_spec (hA.isDistribution _)
        (hA.hasCompactSupportIn _).isCompact_distSupport
      rw [hrep (dilateJet w r A) h1 (h2.trans ?_), dilateJet_apply r A hv]
      rintro _ ⟨y, hy, rfl⟩ j -
      exact ⟨(r, y j), ⟨hr, hsupp hy j trivial⟩, rfl⟩
  have hc := (hO.hasCompactSupportIn a.degree).isCompact_distSupport
  have he : (fun r => observableValue V a (dilateJet w r O)) =ᶠ[𝓝 t]
      fun r => O a.degree (dilateKernel w r v) :=
    Filter.mem_of_superset hNt fun r hr => key hO (hs.trans (pi_mono fun _ _ => subset_union_left))
      r hr
  refine ⟨((hO.isDistribution _).contDiff_apply hc (σ := fun r => dilateKernel w r v)
    (hv.contDiff_dilateKernel w)).contDiffAt.congr_of_eventuallyEq he, ?_⟩
  rw [key hO' (hs'.trans (pi_mono fun _ _ => subset_union_right)) t (mem_of_mem_nhds hNt),
    show O' a.degree _ = _ from coderivation_eulerOp hO (hv.dilateKernel w t),
    eulerKernel_dilateKernel hv ht0, ← (hO.isDistribution _).map_smul _ _
      ((isAdmissible_iff hc).2 ((hv.eulerKernel w).dilateKernel w t))]
  exact ((hO.isDistribution _).hasDerivAt_apply hc (hv.contDiff_dilateKernel w)
    fun y => hasDerivAt_dilateKernel hv ht0 y).congr_of_eventuallyEq he

end BVTheory
