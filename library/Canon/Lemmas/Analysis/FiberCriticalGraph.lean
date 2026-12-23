import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Critical points along the fibres of a product form a graph

Let `f` be a smooth real function on a product `E × F` of real normed spaces, `E` complete and
`F` of finite dimension.  If for every `b` the second derivative of `w ↦ f (b, w)` is
non-degenerate at the critical points of this function, then the set of all pairs `(b, w)` with
`w` a critical point of `w ↦ f (b, w)` is, near each of its points, the graph of a smooth map
from an open subset of `E` to `F`.  This is the implicit function theorem for the derivative of
`f` along `F`.

* `FiberCritical.fderiv_prodMk_left`: the derivative of `w ↦ f (b, w)`.
* `FiberCritical.fderiv_fderiv_prodMk_left`: its second derivative, as a derivative of the
  derivative of `f` along `F`.
* `FiberCritical.exists_equiv_hasFDerivAt`: where the second derivative is non-degenerate, the
  map sending `p` to `p.1` and the derivative of `f` along `F` at `p` has an invertible
  derivative.
* `FiberCritical.exists_contDiffOn_eq_iff`: the graph statement.
-/

open scoped ContDiff Topology
open Set

namespace FiberCritical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `w ↦ f (b, w)` is the derivative of `f` restricted to the second
factor. -/
theorem fderiv_prodMk_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G}
    (hf : Differentiable ℝ f) (b : E) (w : F) :
    fderiv ℝ (fun w' => f (b, w')) w = (fderiv ℝ f (b, w)).comp (ContinuousLinearMap.inr ℝ E F) :=
  ((hf (b, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right b w)).fderiv

/-- The derivative of a smooth function along the second factor is a smooth map. -/
theorem contDiff_fderiv_comp_inr {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : E × F => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F) :=
  (((ContinuousLinearMap.compL ℝ F (E × F) ℝ).flip (ContinuousLinearMap.inr ℝ E F)).contDiff).comp
    (contDiff_infty_iff_fderiv.1 hf).2

/-- The second derivative of `w ↦ f (b, w)` is the derivative along the second factor of the
derivative of `f` along the second factor. -/
theorem fderiv_fderiv_prodMk_left {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) (b : E) (w : F) :
    fderiv ℝ (fderiv ℝ fun w' => f (b, w')) w =
      (fderiv ℝ (fun p : E × F => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F))
        (b, w)).comp (ContinuousLinearMap.inr ℝ E F) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 : (fderiv ℝ fun w' => f (b, w')) =
      fun w' => (fderiv ℝ f (b, w')).comp (ContinuousLinearMap.inr ℝ E F) :=
    funext fun w' => fderiv_prodMk_left hd b w'
  rw [h1]
  exact fderiv_prodMk_left ((contDiff_fderiv_comp_inr hf).differentiable (by simp)) b w

/-- A real normed space of finite dimension and its dual have the same dimension. -/
theorem finrank_eq_finrank_dual [FiniteDimensional ℝ F] :
    Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
  exact (Subspace.dual_finrank_eq (K := ℝ) (V := F)).symm

variable [FiniteDimensional ℝ F]

/-- At a point where the second derivative of `w ↦ f (b, w)` is non-degenerate, the map sending
`p` to the pair of `p.1` and the derivative of `f` along the second factor at `p` has an
invertible derivative. -/
theorem exists_equiv_hasFDerivAt {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f) {b : E} {w : F}
    (hnd : ∀ u : F, u ≠ 0 → ∃ v : F, fderiv ℝ (fderiv ℝ fun w' => f (b, w')) w u v ≠ 0) :
    ∃ e' : (E × F) ≃L[ℝ] E × (F →L[ℝ] ℝ),
      HasFDerivAt
        (fun p : E × F => (p.1, (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F)))
        (e' : E × F →L[ℝ] E × (F →L[ℝ] ℝ)) (b, w) := by
  set g : E × F → F →L[ℝ] ℝ :=
    fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F) with hg
  set g' : E × F →L[ℝ] F →L[ℝ] ℝ := fderiv ℝ g (b, w) with hg'
  set A : E →L[ℝ] F →L[ℝ] ℝ := g'.comp (ContinuousLinearMap.inl ℝ E F) with hA
  set H : F →L[ℝ] F →L[ℝ] ℝ := g'.comp (ContinuousLinearMap.inr ℝ E F) with hH
  have hHinj : Function.Injective H := by
    refine (injective_iff_map_eq_zero H).2 fun u hu => ?_
    by_contra hu0
    obtain ⟨v, hv⟩ := hnd u hu0
    rw [fderiv_fderiv_prodMk_left hf b w, ← hg, ← hg', ← hH, hu] at hv
    exact hv rfl
  let Heq : F ≃L[ℝ] (F →L[ℝ] ℝ) :=
    (LinearMap.linearEquivOfInjective H.toLinearMap hHinj
      finrank_eq_finrank_dual).toContinuousLinearEquiv
  have hHeq : ∀ v, Heq v = H v := fun v => rfl
  have hsplit : ∀ u v, g' (u, v) = A u + H v := by
    intro u v
    rw [hA, hH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  let D : E × F →L[ℝ] E × (F →L[ℝ] ℝ) := (ContinuousLinearMap.fst ℝ E F).prod g'
  let Dinv : E × (F →L[ℝ] ℝ) →L[ℝ] E × F :=
    (ContinuousLinearMap.fst ℝ E (F →L[ℝ] ℝ)).prod
      ((Heq.symm : (F →L[ℝ] ℝ) →L[ℝ] F).comp
        (ContinuousLinearMap.snd ℝ E (F →L[ℝ] ℝ) -
          A.comp (ContinuousLinearMap.fst ℝ E (F →L[ℝ] ℝ))))
  have hl : ∀ x, Dinv (D x) = x := by
    rintro ⟨u, v⟩
    refine Prod.ext rfl ?_
    change Heq.symm (g' (u, v) - A u) = v
    rw [hsplit, add_sub_cancel_left, ← hHeq, ContinuousLinearEquiv.symm_apply_apply]
  have hr : ∀ y, D (Dinv y) = y := by
    rintro ⟨a, l⟩
    refine Prod.ext rfl ?_
    change g' (a, Heq.symm (l - A a)) = l
    rw [hsplit, ← hHeq, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  refine ⟨ContinuousLinearEquiv.equivOfInverse D Dinv hl hr, ?_⟩
  have hgd : HasFDerivAt g g' (b, w) :=
    ((contDiff_fderiv_comp_inr hf).differentiable (by simp) (b, w)).hasFDerivAt
  exact hasFDerivAt_fst.prodMk hgd

variable [CompleteSpace E]

/-- **The critical points along the second factor form a graph.**  Let `f` be a smooth function
on `E × F`, with `F` of finite dimension, such that for every `b` the second derivative of
`w ↦ f (b, w)` is non-degenerate at every point where its first derivative vanishes.  Then near
each such point `(b₀, w₀)` the set of these points is the graph of a smooth map from an open
subset of `E` to `F`. -/
theorem exists_contDiffOn_eq_iff {f : E × F → ℝ} (hf : ContDiff ℝ ∞ f)
    (hnd : ∀ b w, fderiv ℝ (fun w' => f (b, w')) w = 0 →
      ∀ u : F, u ≠ 0 → ∃ v : F, fderiv ℝ (fderiv ℝ fun w' => f (b, w')) w u v ≠ 0)
    {b₀ : E} {w₀ : F} (h₀ : fderiv ℝ (fun w' => f (b₀, w')) w₀ = 0) :
    ∃ (U : Set E) (V : Set F) (s : E → F), IsOpen U ∧ IsOpen V ∧ b₀ ∈ U ∧ w₀ ∈ V ∧
      ContDiffOn ℝ ∞ s U ∧ (∀ b ∈ U, s b ∈ V) ∧
        ∀ b ∈ U, ∀ w ∈ V, fderiv ℝ (fun w' => f (b, w')) w = 0 ↔ w = s b := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  set Ψ : E × F → E × (F →L[ℝ] ℝ) :=
    fun p => (p.1, (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F)) with hΨ
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (contDiff_fderiv_comp_inr hf)
  -- the derivative along the second factor vanishes exactly where `Ψ` takes a value `(b, 0)`
  have hcrit : ∀ b w, fderiv ℝ (fun w' => f (b, w')) w = 0 ↔ Ψ (b, w) = (b, 0) := by
    intro b w
    rw [fderiv_prodMk_left hd b w, hΨ, Prod.mk.injEq]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  obtain ⟨e', he'⟩ := exists_equiv_hasFDerivAt hf (hnd b₀ w₀ h₀)
  set e : OpenPartialHomeomorph (E × F) (E × (F →L[ℝ] ℝ)) :=
    hΨc.contDiffAt.toOpenPartialHomeomorph Ψ he' (by simp) with he
  have hp₀ : (b₀, w₀) ∈ e.source :=
    hΨc.contDiffAt.mem_toOpenPartialHomeomorph_source he' (by simp)
  obtain ⟨U₀, V, hU₀, hV, hb₀, hw₀, hUV⟩ := isOpen_prod_iff.1 e.open_source b₀ w₀ hp₀
  set ι : E → E × (F →L[ℝ] ℝ) := fun b => (b, 0) with hι
  have hιc : Continuous ι := continuous_id.prodMk continuous_const
  set U : Set E := U₀ ∩ ι ⁻¹' (e.target ∩ e.symm ⁻¹' (U₀ ×ˢ V)) with hU
  have hUo : IsOpen U :=
    hU₀.inter ((e.isOpen_inter_preimage_symm (hU₀.prod hV)).preimage hιc)
  have hΨ₀ : e (b₀, w₀) = ι b₀ := (hcrit b₀ w₀).1 h₀
  have hb₀U : b₀ ∈ U := by
    refine ⟨hb₀, ?_, ?_⟩
    · rw [← hΨ₀]
      exact e.map_source hp₀
    · change e.symm (ι b₀) ∈ U₀ ×ˢ V
      rw [← hΨ₀, e.left_inv hp₀]
      exact ⟨hb₀, hw₀⟩
  -- the point of the graph over `b`
  have hq : ∀ b ∈ U, e.symm (ι b) ∈ U₀ ×ˢ V ∧ e.symm (ι b) = (b, (e.symm (ι b)).2) ∧
      Ψ (b, (e.symm (ι b)).2) = (b, 0) := by
    intro b hb
    have h1 : e (e.symm (ι b)) = ι b := e.right_inv hb.2.1
    have h2 : (e.symm (ι b)).1 = b := congrArg Prod.fst h1
    have h3 : e.symm (ι b) = (b, (e.symm (ι b)).2) := Prod.ext h2 rfl
    refine ⟨hb.2.2, h3, ?_⟩
    rw [← h3]
    exact h1
  refine ⟨U, V, fun b => (e.symm (ι b)).2, hUo, hV, hb₀U, hw₀, ?_, fun b hb => (hq b hb).1.2,
    fun b hb w hw => ?_⟩
  · intro b hb
    obtain ⟨-, h3, h4⟩ := hq b hb
    obtain ⟨e'', he''⟩ := exists_equiv_hasFDerivAt hf
      (hnd b (e.symm (ι b)).2 ((hcrit b _).2 h4))
    have hsymm : ContDiffAt ℝ ∞ e.symm (ι b) := by
      refine e.contDiffAt_symm (f₀' := e'') hb.2.1 ?_ hΨc.contDiffAt
      rw [h3]
      exact he''
    have hι' : ContDiffAt ℝ ∞ ι b := contDiffAt_id.prodMk contDiffAt_const
    exact (contDiffAt_snd.comp b (hsymm.comp b hι')).contDiffWithinAt
  · obtain ⟨-, h3, h4⟩ := hq b hb
    rw [hcrit]
    constructor
    · intro h
      have hmem : (b, w) ∈ e.source := hUV ⟨hb.1, hw⟩
      have h5 : e.symm (ι b) = (b, w) := by
        have h6 : ι b = e (b, w) := h.symm
        rw [h6, e.left_inv hmem]
      exact (congrArg Prod.snd h5).symm
    · rintro rfl
      exact h4

end FiberCritical
