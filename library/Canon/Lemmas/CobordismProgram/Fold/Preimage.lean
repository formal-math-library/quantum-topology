import Canon.Lemmas.Bordism.Higher.TangentPreimage

/-!
# Submersivity of preimages under maps that may be singular

A map of the ambient space that commutes with a projection `p` and is transverse, within the
fibres of `p`, to a set on which `p` is submersive pulls this set back to one on which `p` is
submersive, with the preimage of the tangent space.  The map itself need not be a submersion:
this is the case of a fold along a hyperplane that crosses the set.

## Main results

* `CobordismProgram.isSubmersiveOnAt_preimage_of_sup_eq_top`: the preimage and its tangent space.
-/

open HigherBord
open scoped ContDiff

namespace CobordismProgram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [AddCommGroup G] [Module ℝ G] {d : ℕ} {M : Set E} {p : E →ₗ[ℝ] G}
  {T : Submodule ℝ G} {x : E}

/-- The preimage of a set under a map that is smooth near a point, commutes with `p` to first
order and is transverse to the vectors of the tangent space killed by `p`: `p` is submersive on it
and its tangent space is the preimage of the tangent space. -/
theorem isSubmersiveOnAt_preimage_of_sup_eq_top {Ψ : E → E} {O : Set E} (hO : IsOpen O)
    (hx : x ∈ O) (hΨ : ContDiffOn ℝ ∞ Ψ O) (hp : ∀ e, p (fderiv ℝ Ψ x e) = p e)
    (hsup : LinearMap.range (fderiv ℝ Ψ x : E →ₗ[ℝ] E) ⊔
      (tangentSpace M (Ψ x) ⊓ LinearMap.ker p) = ⊤)
    (h : IsSubmersiveOnAt d M p T (Ψ x)) :
    IsSubmersiveOnAt d (Ψ ⁻¹' M) p T x ∧
      tangentSpace (Ψ ⁻¹' M) x = (tangentSpace M (Ψ x)).comap (fderiv ℝ Ψ x : E →ₗ[ℝ] E) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  obtain ⟨g, hg, V, hV, hxV, -, hgV⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hO hx
    fun y hy => (hΨ y hy).contDiffAt (hO.mem_nhds hy)
  have hgx : g x = Ψ x := hgV x hxV
  have hd : fderiv ℝ g x = fderiv ℝ Ψ x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hxV) hgV)
  rw [← hd] at hsup hp ⊢
  rw [← hgx] at hF hmaps hT hsup hxM ⊢
  have hker : tangentSpace M (g x) = LinearMap.ker (fderiv ℝ F (g x) : E →ₗ[ℝ] Fin c → ℝ) :=
    tangentSpace_eq_ker hF hxM
  have hlift : ∀ u, ∃ e, fderiv ℝ F (g x) (fderiv ℝ g x e) = fderiv ℝ F (g x) u ∧ p e = p u := by
    intro u
    obtain ⟨a, ⟨e, rfl⟩, k, hk, hu⟩ := Submodule.mem_sup.1
      (show u ∈ _ from hsup.symm ▸ Submodule.mem_top)
    rw [Submodule.mem_inf, hker] at hk
    refine ⟨e, ?_, ?_⟩
    · have hk1 : fderiv ℝ F (g x) k = 0 := LinearMap.mem_ker.1 hk.1
      simp [← hu, hk1]
    · simp [← hu, LinearMap.mem_ker.1 hk.2, hp]
  have hsurj : ∀ y, ∃ e, fderiv ℝ F (g x) (fderiv ℝ g x e) = y := fun y => by
    obtain ⟨u, rfl⟩ := hF.2.1 y
    obtain ⟨e, he, -⟩ := hlift u
    exact ⟨e, he⟩
  have heq : g ⁻¹' M ∩ V = Ψ ⁻¹' M ∩ V := by
    ext y
    refine and_congr_left fun hy => ?_
    rw [Set.mem_preimage, Set.mem_preimage, hgV y hy]
  have hfd : fderiv ℝ (F ∘ g) x = (fderiv ℝ F (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp x (hF.1.differentiable (by simp) _) (hg.differentiable (by simp) _)
  have hsub : IsSubmersiveOnAt d (g ⁻¹' M) p T x := by
    refine ⟨hxM, c, F ∘ g, hc, hF.comp_contDiff hg hsurj, fun e he => ?_, fun w hw => ?_⟩
    · rw [hfd] at he
      exact hp e ▸ hmaps _ he
    · obtain ⟨u, hu, rfl⟩ := hT w hw
      obtain ⟨e, he, hpe⟩ := hlift u
      exact ⟨e, by rw [hfd, ContinuousLinearMap.comp_apply, he, hu], hpe⟩
  refine ⟨hsub.congr_inter hV hxV heq, ?_⟩
  have htr : LinearMap.range (fderiv ℝ g x : E →ₗ[ℝ] E) ⊔ tangentSpace M (g x) = ⊤ :=
    eq_top_iff.2 (hsup ▸ sup_le_sup_left inf_le_left _)
  rw [← tangentSpace_inter_of_isOpen hV hxV, ← heq, tangentSpace_inter_of_isOpen hV hxV,
    tangentSpace_preimage_of_transverse hg hxM hF htr]

end CobordismProgram
