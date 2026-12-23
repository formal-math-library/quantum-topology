import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Stability of local equations and of submersivity

Lemmas on `HigherBord.IsLocalEquation`, `HigherBord.IsSubmanifold` and
`HigherBord.IsSubmersiveOnAt`: restriction to an open set, preimage under a linear map that is
transverse to the set, and the addition of a coordinate that vanishes on the set.  They are what makes the simplicial structure maps of the spaces of embedded
bordisms well defined.
-/

open scoped ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A local equation of `M` at `x` is a local equation of `M ∩ W` at `x`, for `W` an open set
containing `x`. -/
theorem IsLocalEquation.inter_open {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) {W : Set E} (hW : IsOpen W) (hx : x ∈ W) :
    IsLocalEquation (M ∩ W) x F := by
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := h
  refine ⟨hF, hs, U ∩ W, hU.inter hW, ⟨hxU, hx⟩, ?_⟩
  ext z
  have := Set.ext_iff.mp hMU z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
  tauto

/-- If `F` is a local equation of `M` at `L x'`, `L` a continuous linear map, and the derivative of
`F` at `L x'` is still onto when restricted to the range of `L`, then `F ∘ L` is a local equation
of the preimage of `M` at `x'`. -/
theorem IsLocalEquation.comp_linear {M : Set E} {c : ℕ} {F : E → Fin c → ℝ} (L : E' →L[ℝ] E)
    {x' : E'} (h : IsLocalEquation M (L x') F)
    (hsurj : ∀ y : Fin c → ℝ, ∃ e' : E', fderiv ℝ F (L x') (L e') = y) :
    IsLocalEquation (L ⁻¹' M) x' (F ∘ L) := by
  obtain ⟨hF, -, U, hU, hxU, hMU⟩ := h
  have hd : fderiv ℝ (F ∘ L) x' = (fderiv ℝ F (L x')).comp L := by
    rw [fderiv_comp x' (hF.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  refine ⟨hF.comp L.contDiff, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩
  · intro y
    obtain ⟨e', he'⟩ := hsurj y
    exact ⟨e', by rw [hd]; exact he'⟩
  · ext z
    have := Set.ext_iff.mp hMU (L z)
    simpa using this

/-- The derivative of `F ∘ L` for a continuous linear map `L` and a smooth map `F`. -/
theorem fderiv_comp_linear {c : ℕ} {F : E → Fin c → ℝ} (hF : ContDiff ℝ ∞ F) (L : E' →L[ℝ] E)
    (x' : E') : fderiv ℝ (F ∘ L) x' = (fderiv ℝ F (L x')).comp L := by
  rw [fderiv_comp x' (hF.differentiable (by simp) _) L.differentiableAt, L.fderiv]

/-- A set on which some linear map is submersive at each of its points is a submanifold. -/
theorem IsSubmanifold.of_isSubmersiveOnAt {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : ∀ x ∈ M, IsSubmersiveOnAt d M p T x) : IsSubmanifold d M := by
  intro x hx
  obtain ⟨-, c, F, hc, hF, -⟩ := h x hx
  exact ⟨c, F, hc, hF⟩

/-- A point at which a linear map is submersive on a set belongs to the set. -/
theorem IsSubmersiveOnAt.mem {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E} (h : IsSubmersiveOnAt d M p T x) : x ∈ M :=
  h.1

/-- Submersivity at `x` passes to the intersection with an open set containing `x`. -/
theorem IsSubmersiveOnAt.inter_open {d : ℕ} {M : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}
    (h : IsSubmersiveOnAt d M p T x) {W : Set E} (hW : IsOpen W) (hx : x ∈ W) :
    IsSubmersiveOnAt d (M ∩ W) p T x := by
  obtain ⟨hxM, c, F, hc, hF, hT⟩ := h
  exact ⟨⟨hxM, hx⟩, c, F, hc, hF.inter_open hW hx, hT⟩

/-- Submersivity onto the image of the subspace under a further linear map. -/
theorem IsSubmersiveOnAt.mono {d : ℕ} {M : Set E} {G G' : Type*} [AddCommGroup G]
    [Module ℝ G] [AddCommGroup G'] [Module ℝ G'] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}
    (h : IsSubmersiveOnAt d M p T x) (q : G →ₗ[ℝ] G') {T' : Submodule ℝ G'}
    (hq : ∀ w' ∈ T', ∃ w ∈ T, q w = w') (hq' : ∀ w ∈ T, q w ∈ T') :
    IsSubmersiveOnAt d M (q.comp p) T' x := by
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  refine ⟨hxM, c, F, hc, hF, fun e he => hq' _ (hmaps e he), fun w' hw' => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hq w' hw'
  obtain ⟨e, he, rfl⟩ := hT w hw
  exact ⟨e, he, rfl⟩

/-- Preimage of a submersive situation under a continuous linear map `L`.  Suppose `p` is
submersive on `M` at `L x'` onto `T`.  If every subspace `K` that `p` maps onto `T` spans the
whole space together with the range of `L`, and its preimage under `L` is mapped by `p'` onto
`T'`, and `p'` takes values in `T'` where `p ∘ L` takes values in `T`, then `p'` is submersive on
the preimage of `M` at `x'` onto `T'`; the dimension changes by the difference of the dimensions
of the two spaces. -/
theorem IsSubmersiveOnAt.preimage_linear {d d' : ℕ} {M : Set E} (L : E' →L[ℝ] E) {x' : E'}
    {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : E' →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (hd : d' + Module.finrank ℝ E = d + Module.finrank ℝ E')
    (h : IsSubmersiveOnAt d M p T (L x'))
    (h1 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ y : E, ∃ e' : E', ∃ k ∈ K, y = L e' + k)
    (h2 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ w' ∈ T', ∃ e' : E', L e' ∈ K ∧ p' e' = w')
    (h3 : ∀ e' : E', p (L e') ∈ T → p' e' ∈ T') :
    IsSubmersiveOnAt d' (L ⁻¹' M) p' T' x' := by
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  have hK : ∀ w ∈ T, ∃ e ∈ LinearMap.ker (fderiv ℝ F (L x') : E →ₗ[ℝ] Fin c → ℝ), p e = w := by
    intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    exact ⟨e, by simpa using he, hpe⟩
  refine ⟨hxM, c, F ∘ L, by omega, hF.comp_linear L ?_, ?_, ?_⟩
  · intro y
    obtain ⟨e, rfl⟩ := hF.2.1 y
    obtain ⟨e', k, hk, rfl⟩ := h1 _ hK e
    refine ⟨e', ?_⟩
    have hk' : fderiv ℝ F (L x') k = 0 := by simpa using hk
    rw [map_add, hk', add_zero]
  · intro e' he'
    refine h3 e' (hmaps _ ?_)
    rwa [fderiv_comp_linear hF.1 L x'] at he'
  · intro w' hw'
    obtain ⟨e', he', hpe'⟩ := h2 _ hK w' hw'
    refine ⟨e', ?_, hpe'⟩
    rw [fderiv_comp_linear hF.1 L x']
    simpa using he'

/-- Submersivity at `x` depends only on the part of the set in an open neighbourhood of `x`. -/
theorem IsSubmersiveOnAt.congr_inter {d : ℕ} {M M' : Set E} {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E}
    (h : IsSubmersiveOnAt d M p T x) {W : Set E} (hW : IsOpen W) (hx : x ∈ W)
    (hMM' : M ∩ W = M' ∩ W) : IsSubmersiveOnAt d M' p T x := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hT⟩ := h
  refine ⟨((Set.ext_iff.mp hMM' x).mp ⟨hxM, hx⟩).1, c, F, hc,
    ⟨hF, hs, U ∩ W, hU.inter hW, ⟨hxU, hx⟩, ?_⟩, hT⟩
  ext z
  have h1 := Set.ext_iff.mp hMU z
  have h2 := Set.ext_iff.mp hMM' z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
  tauto

/-- Being a local equation at `x` depends only on the part of the set in an open neighbourhood of
`x`. -/
theorem IsLocalEquation.congr_inter {M M' : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) {W : Set E} (hW : IsOpen W) (hx : x ∈ W)
    (hMM' : M ∩ W = M' ∩ W) : IsLocalEquation M' x F := by
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := h
  refine ⟨hF, hs, U ∩ W, hU.inter hW, ⟨hxU, hx⟩, ?_⟩
  ext z
  have h1 := Set.ext_iff.mp hMU z
  have h2 := Set.ext_iff.mp hMM' z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
  tauto

/-- Adding a coordinate.  Let `L : E' → E` be a continuous linear map with a section `j`, and
`φ` a continuous linear functional on `E'` that vanishes on the image of `j` and takes the value
one at a vector `u` of the kernel of `L`, where the dimension of `E'` exceeds that of `E` by one.
If `p` is submersive on `M` at `L x'` and `φ x' = 0`, then `p ∘ L` is submersive, onto the same
subspace and with the same dimension, on the part of the preimage of `M` where `φ` vanishes. -/
theorem IsSubmersiveOnAt.preimage_inter_ker {d : ℕ} {M : Set E} (L : E' →L[ℝ] E)
    (φ : E' →L[ℝ] ℝ) (j : E → E') (hj : ∀ e, L (j e) = e) (hφj : ∀ e, φ (j e) = 0)
    {u : E'} (hu : L u = 0) (hφu : φ u = 1)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1) {x' : E'}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : IsSubmersiveOnAt d M p T (L x')) (hφx : φ x' = 0) :
    IsSubmersiveOnAt d (L ⁻¹' M ∩ {e | φ e = 0}) (p.comp (L : E' →ₗ[ℝ] E)) T x' := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e) (F (L e)) : Fin (c + 1) → ℝ))
      (φ.finCons ((fderiv ℝ F (L x')).comp L)) x' :=
    HasFDerivAt.finCons φ.hasFDerivAt
      (((hF.differentiable (by simp) _).hasFDerivAt).comp x' L.hasFDerivAt)
  refine ⟨⟨hxM, hφx⟩, c + 1, fun e => Fin.cons (φ e) (F (L e)), by omega,
    ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using φ.contDiff
    · simpa using (contDiff_pi.1 (hF.comp L.contDiff)) i
  · rw [hd.fderiv]
    intro y
    obtain ⟨e, he⟩ := hs (Fin.tail y)
    refine ⟨j e + y 0 • u, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hφj, hφu]
    · simp [hj, hu, he, Fin.tail]
  · ext z
    have := Set.ext_iff.mp hMU (L z)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at this ⊢
    have hcons : (Fin.cons (φ z) (F (L z)) : Fin (c + 1) → ℝ) = 0 ↔ φ z = 0 ∧ F (L z) = 0 := by
      constructor
      · intro h0
        exact ⟨by simpa using congrFun h0 0, funext fun i => by simpa using congrFun h0 i.succ⟩
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h1
        · simpa using congrFun h2 i
    rw [hcons]
    tauto
  · intro e he
    rw [hd.fderiv] at he
    refine hmaps _ (funext fun i => ?_)
    simpa using congrFun he i.succ
  · intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    refine ⟨j e, ?_, by simp [hj, hpe]⟩
    rw [hd.fderiv]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hφj]
    · simp [hj, he]

end HigherBord
