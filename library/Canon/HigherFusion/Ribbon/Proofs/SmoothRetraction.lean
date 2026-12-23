import Canon.Bridge.Proofs.HigherBord.Smoothing.DefectMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth retractions onto smooth families

Near each point of a smooth family of submanifolds the space retracts onto the members by a map
smooth in point and parameter: keep the coordinates along the member at the point and solve the
equations of the family.

## Main results

* `HigherBord.IsSmoothFamilyOn.exists_retraction`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Near each point a smooth family has a smooth retraction along the fibres. -/
theorem IsSmoothFamilyOn.exists_retraction {n : ℕ} {S : Set (E × V)} {U : Set V}
    (hS : IsSmoothFamilyOn n S U) {p : E × V} (hp : p ∈ S) (hpU : p.2 ∈ U) :
    ∃ (W : Set (E × V)) (R : E × V → E), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ R W ∧
      (∀ q ∈ W, (R q, q.2) ∈ S) ∧ ∀ q ∈ W, q ∈ S → R q = q.1 := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ V
  obtain ⟨c, f, W₀, hW₀, hpW₀, -, hf, hsurj, hzero⟩ := hS p hp hpU
  set A := fibreDeriv f p with hA
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.ker A.toLinearMap).subtype (Submodule.ker_subtype _)
  let π : E →L[ℝ] LinearMap.ker A.toLinearMap := π₀.toContinuousLinearMap
  have hπ : ∀ y : LinearMap.ker A.toLinearMap, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  let Φ : E × V → ((Fin c → ℝ) × LinearMap.ker A.toLinearMap) × V :=
    fun q ↦ ((f q, π q.1), q.2)
  have hΦ : ContDiffOn ℝ ∞ Φ W₀ :=
    (hf.prodMk (π.contDiff.comp contDiff_fst).contDiffOn).prodMk contDiff_snd.contDiffOn
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hW₀.mem_nhds hpW₀)).differentiableAt (by simp)
  let D : E × V →L[ℝ] ((Fin c → ℝ) × LinearMap.ker A.toLinearMap) × V :=
    ((fderiv ℝ f p).prod (π.comp (ContinuousLinearMap.fst ℝ E V))).prod
      (ContinuousLinearMap.snd ℝ E V)
  have hD : HasFDerivAt Φ D p := (hdiff.hasFDerivAt.prodMk
    (π.comp (ContinuousLinearMap.fst ℝ E V)).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ E V).hasFDerivAt
  have hAe : ∀ x, fderiv ℝ f p (x, 0) = A x := fun x ↦ by
    have h : HasFDerivAt (fun e ↦ f (e, p.2))
        ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E V)) p.1 :=
      hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
    rw [hA, fibreDeriv, h.fderiv]
    rfl
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun ⟨x, v⟩ hxv ↦ ?_
    obtain ⟨h12, hv⟩ := Prod.ext_iff.1 hxv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h12
    replace hv : v = 0 := hv
    subst hv
    replace h1 : A x = 0 := by
      rw [← hAe]
      exact h1
    replace h2 : π x = 0 := h2
    rw [show π x = (⟨x, h1⟩ : LinearMap.ker A.toLinearMap) from hπ ⟨x, h1⟩] at h2
    exact Prod.ext (congrArg Subtype.val h2) rfl
  have hDsurj : Function.Surjective D := fun ⟨⟨y, k⟩, v⟩ ↦ by
    obtain ⟨x, hx⟩ := hsurj p hpW₀ (y - fderiv ℝ f p (0, v))
    refine ⟨(x + ((k - π x : LinearMap.ker A.toLinearMap) : E), v),
      Prod.ext (Prod.ext ?_ ?_) rfl⟩
    · have hk : A ((k - π x : LinearMap.ker A.toLinearMap) : E) = 0 :=
        LinearMap.mem_ker.1 (k - π x).2
      change fderiv ℝ f p (x + ((k - π x : LinearMap.ker A.toLinearMap) : E), v) = y
      rw [show ((x + ((k - π x : LinearMap.ker A.toLinearMap) : E), v) : E × V) =
        (x + ((k - π x : LinearMap.ker A.toLinearMap) : E), 0) + (0, v) by simp, map_add, hAe,
        map_add, hk, add_zero, hA, hx, sub_add_cancel]
    · change π (x + ((k - π x : LinearMap.ker A.toLinearMap) : E)) = k
      rw [map_add, hπ, add_sub_cancel]
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hDinj, hDsurj⟩).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : E × V →L[ℝ] _) p := hD
  have hΦp := hΦ.contDiffAt (hW₀.mem_nhds hpW₀)
  let G := hΦp.toOpenPartialHomeomorph Φ he (by simp)
  -- where the derivative stays invertible
  let W₁ : Set (E × V) := W₀ ∩ {q | fderiv ℝ Φ q ∈
    range (ContinuousLinearEquiv.toContinuousLinearMap :
      ((E × V) ≃L[ℝ] ((Fin c → ℝ) × LinearMap.ker A.toLinearMap) × V) → _)}
  have hW₁ : IsOpen W₁ :=
    (hΦ.continuousOn_fderiv_of_isOpen hW₀ (by simp)).isOpen_inter_preimage hW₀
      ContinuousLinearEquiv.isOpen
  have hpW₁ : p ∈ W₁ := ⟨hpW₀, e, he.fderiv.symm⟩
  have hpG : p ∈ G.source := hΦp.mem_toOpenPartialHomeomorph_source he (by simp)
  let Wt : Set (((Fin c → ℝ) × LinearMap.ker A.toLinearMap) × V) :=
    G.target ∩ G.symm ⁻¹' W₁
  have hWt : IsOpen Wt :=
    G.continuousOn_symm.isOpen_inter_preimage G.open_target hW₁
  let ι : E × V → ((Fin c → ℝ) × LinearMap.ker A.toLinearMap) × V :=
    fun q ↦ ((0, π q.1), q.2)
  have hι : ContDiff ℝ ∞ ι :=
    (contDiff_const.prodMk (π.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hΦι : ∀ q ∈ W₀, q ∈ S → Φ q = ι q := fun q hq hqS ↦ by
    simp only [Φ, ι, (hzero q hq).1 hqS]
  refine ⟨(W₁ ∩ G.source) ∩ ι ⁻¹' Wt, fun q ↦ (G.symm (ι q)).1,
    (hW₁.inter G.open_source).inter (hWt.preimage hι.continuous), ⟨⟨hpW₁, hpG⟩, ?_⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq hqS ↦ ?_⟩
  · rw [mem_preimage, ← hΦι p hpW₀ hp]
    refine ⟨G.map_source hpG, ?_⟩
    rw [mem_preimage, show G.symm (Φ p) = p from G.left_inv hpG]
    exact hpW₁
  · obtain ⟨ht, hW₁q⟩ := hq.2
    obtain ⟨e', he'⟩ := hW₁q.2
    have hd : HasFDerivAt Φ (e' : E × V →L[ℝ] _) (G.symm (ι q)) := he' ▸
      ((hΦ.contDiffAt (hW₀.mem_nhds hW₁q.1)).differentiableAt (by simp)).hasFDerivAt
    exact (contDiff_fst.contDiffAt.comp q ((G.contDiffAt_symm ht hd
      (hΦ.contDiffAt (hW₀.mem_nhds hW₁q.1))).comp q hι.contDiffAt)).contDiffWithinAt
  · obtain ⟨ht, hW₁q⟩ := hq.2
    have hval : Φ (G.symm (ι q)) = ι q := G.right_inv ht
    obtain ⟨h12, h3⟩ := Prod.ext_iff.1 hval
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 h12
    have hq' : ((G.symm (ι q)).1, q.2) = G.symm (ι q) := Prod.ext rfl (Eq.symm h3)
    rw [hq']
    exact (hzero _ hW₁q.1).2 h1
  · change (G.symm (ι q)).1 = q.1
    rw [← hΦι q hq.1.1.1 hqS, show G.symm (Φ q) = q from G.left_inv hq.1.2]

end HigherBord
