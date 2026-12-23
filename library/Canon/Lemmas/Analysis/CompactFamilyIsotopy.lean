/-
Isotopies of a vector space supported in a given compact set, as families of maps.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Analysis.CompactFamilyBijective

/-!
# Compactly supported isotopies of a vector space

An isotopy supported in the compact set `C` is a smooth family of bijections with positive
Jacobian, the identity at the parameter `0` and outside `C`.  Such families can be composed,
inverted and reparametrised, and their time slices are diffeomorphisms.

## Main definitions and results

* `CompactFamily.IsIsotopy C φ`: the family `φ` is an isotopy supported in `C`.
* `CompactFamily.IsIsotopy.comp`, `CompactFamily.IsIsotopy.inverse`.
* `CompactFamily.exists_isIsotopy`: a family given on the parameters `[0, 1]`, reparametrised.
-/

open Set Filter
open scoped Topology ContDiff

namespace CompactFamily

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family `φ` is an isotopy of `F` supported in the compact set `C`. -/
structure IsIsotopy (C : Set F) (φ : ℝ → F → F) : Prop where
  /-- The family is smooth in the parameter and the point together. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × F => φ q.1 q.2
  /-- The family starts at the identity. -/
  zero : ∀ p, φ 0 p = p
  /-- The support is compact. -/
  isCompact : IsCompact C
  /-- The points outside the support do not move. -/
  eq_self : ∀ s p, p ∉ C → φ s p = p
  /-- Every member is a bijection. -/
  bijective : ∀ s, Function.Bijective (φ s)
  /-- Every member has positive Jacobian. -/
  det_pos : ∀ s p, 0 < (fderiv ℝ (φ s) p).det

/-- A family on the parameters `[0, 1]` gives an isotopy with the same end. -/
theorem exists_isIsotopy {Φ : ℝ → F → F} {C : Set F}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × F => Φ q.1 q.2) (h0 : ∀ p, Φ 0 p = p) (hC : IsCompact C)
    (hfix : ∀ s p, p ∉ C → Φ s p = p)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ s) ∧ ∀ p, 0 < (fderiv ℝ (Φ s) p).det) :
    IsIsotopy C (fun s => Φ (Real.smoothTransition s)) ∧ ∀ p, Φ (Real.smoothTransition 1) p = Φ 1 p := by
  have hI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨⟨hΦ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun p => ?_, hC, fun s p => hfix _ p, fun s => (h _ (hI s)).1, fun s => (h _ (hI s)).2⟩,
    fun p => ?_⟩
  · show Φ (Real.smoothTransition 0) p = p
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, h0]
  · rw [Real.smoothTransition.one_of_one_le le_rfl]

variable {C C' : Set F} {φ ψ : ℝ → F → F}

/-- The members of an isotopy are smooth. -/
theorem IsIsotopy.contDiff_apply (h : IsIsotopy C φ) (s : ℝ) : ContDiff ℝ ∞ (φ s) :=
  h.contDiff.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : F => (s, p)))

/-- The support is carried into itself. -/
theorem IsIsotopy.apply_mem (h : IsIsotopy C φ) {s : ℝ} {p : F} (hp : p ∈ C) : φ s p ∈ C := by
  by_contra hn
  have := (h.bijective s).1 (h.eq_self s _ hn)
  exact hn (by rw [this]; exact hp)

/-- The identity. -/
theorem isIsotopy_id : IsIsotopy (∅ : Set F) fun _ p => p where
  contDiff := contDiff_snd
  zero _ := rfl
  isCompact := isCompact_empty
  eq_self _ _ _ := rfl
  bijective _ := Function.bijective_id
  det_pos _ p := by rw [fderiv_fun_id]; simp [ContinuousLinearMap.det]

/-- Two isotopies compose to an isotopy supported in the union of the supports. -/
theorem IsIsotopy.comp (h : IsIsotopy C φ) (h' : IsIsotopy C' ψ) :
    IsIsotopy (C ∪ C') fun s p => φ s (ψ s p) where
  contDiff := h.contDiff.comp (contDiff_fst.prodMk h'.contDiff)
  zero p := by rw [h'.zero, h.zero]
  isCompact := h.isCompact.union h'.isCompact
  eq_self s p hp := by
    rw [mem_union, not_or] at hp
    rw [h'.eq_self s p hp.2, h.eq_self s p hp.1]
  bijective s := (h.bijective s).comp (h'.bijective s)
  det_pos s p := by
    rw [show (fun p => φ s (ψ s p)) = φ s ∘ ψ s from rfl, fderiv_comp p
      ((h.contDiff_apply s).differentiable (by simp) _)
      ((h'.contDiff_apply s).differentiable (by simp) _), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (h.det_pos s _) (h'.det_pos s p)

/-- An isotopy read through a linear change of coordinates. -/
theorem IsIsotopy.conj (h : IsIsotopy C φ) (L : F ≃L[ℝ] F) :
    IsIsotopy (L '' C) fun s p => L (φ s (L.symm p)) where
  contDiff := L.contDiff.comp
    (h.contDiff.comp (contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)))
  zero p := by rw [h.zero, L.apply_symm_apply]
  isCompact := h.isCompact.image L.continuous
  eq_self s p hp := by
    rw [h.eq_self s _ fun hm => hp ⟨_, hm, L.apply_symm_apply p⟩, L.apply_symm_apply]
  bijective s := L.bijective.comp ((h.bijective s).comp L.symm.bijective)
  det_pos s p := by
    have hd : HasFDerivAt (fun p => L (φ s (L.symm p)))
        ((L : F →L[ℝ] F).comp ((fderiv ℝ (φ s) (L.symm p)).comp (L.symm : F →L[ℝ] F))) p :=
      L.hasFDerivAt.comp p (((h.contDiff_apply s).differentiable (by simp) _).hasFDerivAt.comp p
        L.symm.hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.det]
    have e := LinearMap.det_conj (fderiv ℝ (φ s) (L.symm p) : F →ₗ[ℝ] F) L.toLinearEquiv
    exact lt_of_lt_of_eq (h.det_pos s _) e.symm

/-- The inverses form an isotopy with the same support. -/
theorem IsIsotopy.inverse [FiniteDimensional ℝ F] (h : IsIsotopy C φ) :
    IsIsotopy C fun s => Function.invFun (φ s) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hl : ∀ s p, Function.invFun (φ s) (φ s p) = p := fun s =>
    Function.leftInverse_invFun (h.bijective s).1
  have hr : ∀ s p, φ s (Function.invFun (φ s) p) = p := fun s =>
    Function.rightInverse_invFun (h.bijective s).2
  have hsm : ContDiff ℝ ∞ fun q : ℝ × F => Function.invFun (φ q.1) q.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s, y⟩
    set p := Function.invFun (φ s) y with hp
    set H : ℝ × F → ℝ × F := fun q => (q.1, φ q.1 q.2) with hH
    have hHc : ContDiff ℝ ∞ H := contDiff_fst.prodMk h.contDiff
    obtain ⟨L, hL⟩ := exists_equiv_hasStrictFDerivAt h.contDiff (h.det_pos s p).ne'
    set e := hL.toOpenPartialHomeomorph H
    have hsrc : (s, p) ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
    have heH : ∀ q, e q = H q := fun q => rfl
    have hHsy : H (s, p) = (s, y) := Prod.ext rfl (hr s y)
    have htgt : (s, y) ∈ e.target := hHsy ▸ heH (s, p) ▸ e.map_source hsrc
    have hsymm : e.symm (s, y) = (s, p) := by rw [← hHsy, ← heH, e.left_inv hsrc]
    have hc : ContDiffAt ℝ ∞ e.symm (s, y) :=
      e.contDiffAt_symm htgt (f₀' := L) (hsymm ▸ hL.hasFDerivAt) (hsymm ▸ hHc.contDiffAt)
    refine (contDiffAt_snd.comp (s, y) hc).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds htgt] with q hq
    have h1 := (heH (e.symm q)).symm.trans (e.right_inv hq)
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h1
    simp only [hH] at ha hb
    rw [Function.comp_apply, ← hb, ha, hl]
  refine ⟨hsm, fun p => by simpa [h.zero] using hl 0 p, h.isCompact, fun s p hp => ?_,
    fun s => ⟨fun a b hab => by rw [← hr s a, hab, hr s b], fun p => ⟨φ s p, hl s p⟩⟩,
    fun s y => ?_⟩
  · have := hl s p
    rwa [h.eq_self s p hp] at this
  · have hi : Differentiable ℝ (Function.invFun (φ s)) :=
      (hsm.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : F => (s, p)))).differentiable
        (by simp)
    have hid : φ s ∘ Function.invFun (φ s) = id := funext (hr s)
    have h1 := fderiv_comp y ((h.contDiff_apply s).differentiable (by simp) _) (hi y)
    rw [hid, fderiv_id] at h1
    have h2 := congrArg (fun A : F →L[ℝ] F => LinearMap.det (A : F →ₗ[ℝ] F)) h1
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
    have hpos := h.det_pos s (Function.invFun (φ s) y)
    rw [ContinuousLinearMap.det] at hpos ⊢
    exact (mul_pos_iff_of_pos_left hpos).1 (h2 ▸ one_pos)

end CompactFamily
