/-
Infinitesimal dilations of observables as coderivations.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Basic
import Canon.Lemmas.FieldTheory.BV.Translation.Generator
import Canon.Lemmas.FurtherNotions.BV.PolyDifferentialForm

/-!
# Infinitesimal dilations

The derivative of the pull-backs of a field along dilations is its Lie derivative along the Euler
field `∑ y_i ∂_i`, an operator on the fields; its coderivation is the infinitesimal dilation of
observables.

## Main definitions

* `BVTheory.eulerOp`: the Lie derivative of fields.
* `BVTheory.eulerKernel`: the Lie derivative of arrays in all places at once.

## Main results

* `BVTheory.coderivation_eulerOp`: the coderivation.
* `BVTheory.hasDerivAt_dilateKernel`: the derivative of the pull-backs.
-/

open scoped Manifold ContDiff Topology
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential Set

noncomputable section

namespace BVTheory

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ}

/-- The Lie derivative of fields along the Euler field. -/
def eulerOp (w : Fin E.size → ℕ) : FieldOp E := fun u x a => fderiv ℝ u x x a + w a * u x a

/-- The Lie derivative of an array along the Euler field in one place. -/
def slotEuler (w : Fin E.size → ℕ) (j : Fin k) (s : Kernel E k) : Kernel E k :=
  fun y α => slotDeriv j (y j) s y α + w (α j) * s y α

/-- The Lie derivative of an array along the Euler field in all places at once. -/
def eulerKernel (w : Fin E.size → ℕ) (s : Kernel E k) : Kernel E k :=
  fun y α => fderiv ℝ s y y α + (∑ j, w (α j) : ℕ) * s y α

theorem sum_slotEuler (s : Kernel E k) : ∑ j, slotEuler w j s = eulerKernel w s := by
  funext y α
  simp only [Finset.sum_apply, slotEuler, slotDeriv, eulerKernel, Finset.sum_add_distrib,
    ← Finset.sum_mul, Nat.cast_sum]
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

theorem isSmoothKernel_slotEuler (j : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    IsSmoothKernel (slotEuler w j s) := by
  have h := isSmoothKernel_iff_contDiff.1 hs
  refine isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α => ?_)
  refine (contDiff_pi.1 ((h.fderiv_right (m := ∞) (by simp)).clm_apply ?_) α).add
    (contDiff_const.mul (contDiff_pi.1 h α))
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) j).contDiff.comp
    (contDiff_apply ℝ _ j)

theorem IsSmoothKernel.eulerKernel {s : Kernel E k} (hs : IsSmoothKernel s) (w : Fin E.size → ℕ) :
    IsSmoothKernel (eulerKernel w s) :=
  sum_slotEuler (w := w) s ▸ isSmoothKernel_sum _ fun j _ => isSmoothKernel_slotEuler j hs

theorem slotEuler_reindex (j : Fin k) (π : Equiv.Perm (Fin k)) {s : Kernel E k}
    (hs : IsSmoothKernel s) :
    slotEuler w j (reindex π s) = reindex π (slotEuler w (π.symm j) s) := by
  funext y α
  show slotDeriv j (y j) (reindex π s) y α + w (α j) * (koszulSign π α * s (y ∘ π) (α ∘ π)) =
    koszulSign π α * (slotDeriv (π.symm j) ((y ∘ π) (π.symm j)) s (y ∘ π) (α ∘ π) +
      w ((α ∘ π) (π.symm j)) * s (y ∘ π) (α ∘ π))
  rw [slotDeriv_reindex _ _ π (isSmoothKernel_iff_contDiff.1 hs)]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  show koszulSign π α * _ + _ = _
  ring

/-- The Lie derivative in the first place of an array. -/
theorem applyFirst_eulerOp {s : Kernel E (1 + l)} (hs : IsSmoothKernel s) :
    applyFirst (linearInsertion (eulerOp w : FieldOp E) 1) s = slotEuler w (Fin.castAdd l 0) s := by
  funext y γ
  have happ : ∀ {A : Type} (f : Fin (1 + l) → A),
      Fin.append (fun _ : Fin 1 => f (Fin.castAdd l 0)) (f ∘ Fin.natAdd 1) = f :=
    fun f => funext fun j => Fin.addCases (fun j => by
      rw [Fin.append_left, Subsingleton.elim j 0]) (fun j => by rw [Fin.append_right]; rfl) j
  set u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ := fun z c =>
    firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s (fun _ => z) fun _ => c
  set y₀ := y (Fin.castAdd l 0)
  set a := γ (Fin.castAdd l 0)
  have h1 : fderiv ℝ u y₀ y₀ a = slotDeriv (Fin.castAdd l 0) y₀ s y γ := by
    have h : LinearMap.proj a ∘ₗ (fderiv ℝ u y₀).toLinearMap =
        LinearMap.proj γ ∘ₗ (fderiv ℝ s y).toLinearMap ∘ₗ
          LinearMap.single ℝ (fun _ => EuclideanSpace ℝ (Fin n)) (Fin.castAdd l 0) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => by
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        exact congrFun (congrFun (applyFirst_partialDeriv i hs) y) γ
    exact LinearMap.congr_fun h y₀
  have h2 : u y₀ a = s y γ := congrArg₂ s (happ y) (happ γ)
  rw [applyFirst_eq]
  show fderiv ℝ u y₀ y₀ a + w a * u y₀ a = _
  rw [h1, h2]
  rfl

/-- The Lie derivative along the Euler field is an operator on the fields of a trivial bundle. -/
theorem isFieldOperator_eulerOp (hE : ∀ x, E.proj x = 1) (w : Fin E.size → ℕ) :
    IsFieldOperator 0 (eulerOp w : FieldOp E) := by
  have hproj : ∀ u, E.projectField u = u := fun u => funext fun x => by
    rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  refine ⟨⟨_, ((isDiffOpOfOrder_coefficient (c := fun x => ContinuousLinearMap.apply ℝ
    (Fin E.size → ℝ) x) (ContinuousLinearMap.contDiff _)).comp isDiffOpOfOrder_fderiv).add
      (isDiffOpOfOrder_coefficient (c := fun _ => ContinuousLinearMap.pi fun a =>
        (w a : ℝ) • ContinuousLinearMap.proj a) contDiff_const)⟩, fun u _ => by rw [hproj],
    fun u _ => hproj _, fun u hu a x h0 => ?_⟩
  have h : fderiv ℝ u x x a = fderiv ℝ (fun y => u y a) x x := by
    rw [fderiv_apply ((contMDiff_iff_contDiff.1 hu).differentiable (by simp) x)]
    rfl
  rw [eulerOp, h, show (fun y => u y a) = fun _ => 0 from funext fun y => h0 y a (add_zero _),
    h0 x a (add_zero _)]
  simp

variable {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}

/-- **Infinitesimal dilations of observables are coderivations** of the Lie derivative along the
Euler field. -/
theorem coderivation_eulerOp (hO : IsClassicalObservable U d O) {m : ℕ} {s : Kernel E m}
    (hs : IsSmoothKernel s) :
    coderivation 0 (linearInsertion (eulerOp w)) O m s = O m (eulerKernel w s) := by
  have hc := (hO.hasCompactSupportIn m).isCompact_distSupport
  rw [← sum_slotEuler, (hO.isDistribution _).map_sum hc _ fun j _ => isSmoothKernel_slotEuler j hs]
  rcases m with _ | m
  · rw [coderivation_linearInsertion_zero hO hs, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨l, hl⟩ : ∃ l, m + 1 = 1 + l := ⟨m, Nat.add_comm m 1⟩
  revert s hc
  rw [hl]
  intro s hs hc
  rw [coderivation_linearInsertion_apply hO hs,
    ← sum_shuffles_symm_apply fun j => O (1 + l) (slotEuler w j s)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show degreeTwist 0 s = s from funext fun x => funext fun α => by simp [degreeTwist],
    applyFirst_eulerOp (hs.reindex π), slotEuler_reindex _ π hs]
  exact (hO.isSymmetric _).apply_reindex (hO.isDistribution _) hc π (isSmoothKernel_slotEuler _ hs)

/-- **The pull-backs of an array along dilations** satisfy the equation of a flow. -/
theorem hasDerivAt_dilateKernel {s : Kernel E k} (hs : IsSmoothKernel s) {t : ℝ} (ht : t ≠ 0)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t => dilateKernel w t s y) (t⁻¹ • dilateKernel w t (eulerKernel w s) y) t := by
  refine hasDerivAt_pi.2 fun α => ?_
  have h1 : HasDerivAt (fun t : ℝ => s (t • y)) (fderiv ℝ s (t • y) y) t := by
    have h := (hasDerivAt_id t).smul_const y
    rw [one_smul] at h
    exact (((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)) _).hasFDerivAt
      |>.comp_hasDerivAt t h
  refine ((hasDerivAt_pow _ t).mul (hasDerivAt_pi.1 h1 α)).congr_deriv ?_
  simp only [Pi.smul_apply, smul_eq_mul, dilateKernel, eulerKernel, map_smul]
  rcases ∑ j, w (α j) with _ | N
  · simp [ht]
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- The Lie derivative commutes with the pull-backs. -/
theorem eulerKernel_dilateKernel {s : Kernel E k} (hs : IsSmoothKernel s) {t : ℝ} (ht : t ≠ 0) :
    eulerKernel w (dilateKernel w t s) = dilateKernel w t (eulerKernel w s) := by
  funext y
  have h1 := hasDerivAt_dilateKernel (w := w) (hs.dilateKernel w t) one_ne_zero y
  have h2 : HasDerivAt (fun r => dilateKernel w r s y) _ (t * 1) :=
    hasDerivAt_dilateKernel hs (by simpa using ht) y
  have h3 := h2.scomp 1 ((hasDerivAt_id (1 : ℝ)).const_mul t)
  simp only [dilateKernel_dilateKernel, dilateKernel_one, inv_one, one_smul] at h1
  refine h1.unique (h3.congr_deriv ?_)
  simp [smul_smul, ht]

end BVTheory
