import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting equations

For a local equation `F` of a set `M` at a point `x` of a finite-dimensional space, the kernel of
the derivative of `F` at `x` has codimension the number of equations.  As the kernel does not
depend on the equation, neither does the number of equations, so that the dimension of a
submanifold is determined.  The file also shows that onto affine maps are local equations of
their zero sets.
-/

open scoped ContDiff Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local equation is differentiable at every point. -/
theorem IsLocalEquation.differentiableAt {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) (z : E) : DifferentiableAt ℝ F z :=
  h.1.differentiable (by simp) z

/-- Rank and nullity of the derivative of a local equation: the kernel has codimension equal to
the number of equations. -/
theorem IsLocalEquation.finrank_ker_add [FiniteDimensional ℝ E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (h : IsLocalEquation M x F) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) + c =
      Module.finrank ℝ E := by
  have hr := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)
  have hs : LinearMap.range (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 h.2.1
  rw [hs, finrank_top, Module.finrank_fin_fun] at hr
  omega

/-- A subspace of the right dimension all of whose vectors are killed by the derivative of a
local equation is the whole kernel of that derivative. -/
theorem IsLocalEquation.ker_eq_of_le [FiniteDimensional ℝ E] {M : Set E} {x : E} {c d : ℕ}
    {F : E → Fin c → ℝ} (h : IsLocalEquation M x F) (hc : c + d = Module.finrank ℝ E)
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = d)
    (hle : W ≤ LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) :
    LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) = W := by
  have hk := h.finrank_ker_add
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Two local equations of `M` at a point of `M` consist of the same number of equations. -/
theorem IsLocalEquation.card_eq [FiniteDimensional ℝ E] {M : Set E} {x : E} {c c' : ℕ}
    {F : E → Fin c → ℝ} {F' : E → Fin c' → ℝ} (h : IsLocalEquation M x F)
    (h' : IsLocalEquation M x F') (hx : x ∈ M) : c = c' := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := h.finrank_ker_add
  have h2 := h'.finrank_ker_add
  rw [h.ker_fderiv_eq h' hx] at h1
  omega

/-- An onto affine map is a local equation, at each point of an open set, of every set that
coincides on that open set with the zero set of the map. -/
theorem isLocalEquation_affine {c : ℕ} (L : E →L[ℝ] (Fin c → ℝ)) (b : Fin c → ℝ)
    (hL : Function.Surjective L) {M : Set E} {x : E} {U : Set E} (hU : IsOpen U) (hx : x ∈ U)
    (hM : M ∩ U = {e | L e = b} ∩ U) : IsLocalEquation M x (fun e => L e - b) := by
  refine ⟨L.contDiff.sub contDiff_const, ?_, U, hU, hx, ?_⟩
  · rw [fderiv_clm_sub_const]
    exact hL
  · rw [hM]
    ext e
    simp [sub_eq_zero]

/-- A linear map is submersive on a set cut out, near a point of it, by an onto affine map
`L - b` as soon as it maps the vectors killed by `L` into the subspace and every vector of the
subspace is the image of such a vector. -/
theorem isSubmersiveOnAt_affine {c d : ℕ} (L : E →L[ℝ] (Fin c → ℝ)) (b : Fin c → ℝ)
    (hL : Function.Surjective L) (hc : c + d = Module.finrank ℝ E) {M : Set E} {x : E}
    {U : Set E} (hU : IsOpen U) (hx : x ∈ U) (hM : M ∩ U = {e | L e = b} ∩ U)
    {G : Type*} [AddCommGroup G] [Module ℝ G] (p : E →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hxb : L x = b) (hmaps : ∀ e : E, L e = 0 → p e ∈ T)
    (hT : ∀ w ∈ T, ∃ e : E, L e = 0 ∧ p e = w) : IsSubmersiveOnAt d M p T x := by
  refine ⟨((Set.ext_iff.mp hM x).mpr ⟨hxb, hx⟩).1, c, fun e => L e - b, hc,
    isLocalEquation_affine L b hL hU hx hM,
    fun e he => hmaps e (by rwa [fderiv_clm_sub_const] at he), fun w hw => ?_⟩
  obtain ⟨e, he, hpe⟩ := hT w hw
  exact ⟨e, by rw [fderiv_clm_sub_const, he], hpe⟩

/-- If a set lies in a level set of a continuous linear functional, the functional vanishes on
the vectors killed by the derivative of a local equation of the set at one of its points: the
tangent vectors of the set are tangent to the level set. -/
theorem IsLocalEquation.clm_apply_eq_zero_of_subset_level [CompleteSpace E] {M : Set E} {x : E}
    {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M) (φ : E →L[ℝ] ℝ)
    (a : ℝ) (hM : ∀ y ∈ M, φ y = a) {e : E} (he : fderiv ℝ F x e = 0) : φ e = 0 := by
  obtain ⟨γ, hγ, -, hγM⟩ := hF.exists_curve hx he
  have h1 : HasDerivAt (fun s => φ (γ s)) (φ e) 0 := φ.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun s => φ (γ s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq ?_
    filter_upwards [hγM] with s hs using hM _ hs
  exact h1.unique h2

/-- A local equation of a set with at most one point consists of as many functions as the
dimension of the space. -/
theorem IsLocalEquation.card_eq_finrank_of_subsingleton [FiniteDimensional ℝ E] {M : Set E}
    (hM : M.Subsingleton) {x : E} (hx : x ∈ M) {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) : c = Module.finrank ℝ E := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hid : IsLocalEquation M x (fun e => (L : E →L[ℝ] _) e - L x) := by
    refine isLocalEquation_affine (L : E →L[ℝ] _) (L x) L.surjective isOpen_univ trivial ?_
    ext y
    simp only [Set.inter_univ, Set.mem_ofPred_eq, ContinuousLinearEquiv.coe_coe,
      EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun hy => hM hy hx, fun hy => hy ▸ hx⟩
  exact h.card_eq hid hx

/-- A set with at most one point carries submersions of dimension zero only. -/
theorem IsSubmersiveOnAt.eq_zero_of_subsingleton [FiniteDimensional ℝ E] {d : ℕ} {M : Set E}
    (hM : M.Subsingleton) {x : E} (hx : x ∈ M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} (h : IsSubmersiveOnAt d M p T x) : d = 0 := by
  obtain ⟨-, c, F, hc, hF, -⟩ := h
  have := hF.card_eq_finrank_of_subsingleton hM hx
  omega

end HigherBord
