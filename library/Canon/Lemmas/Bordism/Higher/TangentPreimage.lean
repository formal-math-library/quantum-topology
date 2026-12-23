import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# The tangent space of a preimage under a transverse smooth map

Let `g` be a smooth map between real Banach spaces and `N` a subset of the target with a local
equation `F` at `g x`.  If `g` is transverse to `N` at `x`, then `F ∘ g` is a local equation of
the preimage of `N` at `x`, and the tangent space of the preimage at `x` is the preimage of the
tangent space of `N` under the derivative of `g`: the kernel of the map that the derivative
induces to the quotient by the tangent space of `N`.  The case of a one-point set is the tangent
space of a level set at a regular point.
-/

open scoped ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- If `F` is a local equation of `N` at `g x'`, `g` a smooth map, and the derivative of `F` at
`g x'` is still onto when restricted to the range of the derivative of `g` at `x'`, then `F ∘ g`
is a local equation of the preimage of `N` at `x'`. -/
theorem IsLocalEquation.comp_contDiff {N : Set E} {c : ℕ} {F : E → Fin c → ℝ} {g : E' → E}
    (hg : ContDiff ℝ ∞ g) {x' : E'} (h : IsLocalEquation N (g x') F)
    (hsurj : ∀ y : Fin c → ℝ, ∃ e' : E', fderiv ℝ F (g x') (fderiv ℝ g x' e') = y) :
    IsLocalEquation (g ⁻¹' N) x' (F ∘ g) := by
  obtain ⟨hF, -, U, hU, hxU, hMU⟩ := h
  have hd : fderiv ℝ (F ∘ g) x' = (fderiv ℝ F (g x')).comp (fderiv ℝ g x') :=
    fderiv_comp x' (hF.differentiable (by simp) _) (hg.differentiable (by simp) _)
  refine ⟨hF.comp hg, ?_, g ⁻¹' U, hU.preimage hg.continuous, hxU, ?_⟩
  · intro y
    obtain ⟨e', he'⟩ := hsurj y
    exact ⟨e', by rw [hd]; exact he'⟩
  · ext z
    have := Set.ext_iff.mp hMU (g z)
    simpa using this

/-- The tangent space of the preimage of a set under a smooth map that is transverse to the set
(the range of the derivative of the map and the tangent space of the set span the target) is the
preimage of the tangent space under the derivative of the map. -/
theorem tangentSpace_preimage_of_transverse [CompleteSpace E] [CompleteSpace E'] {N : Set E}
    {g : E' → E} (hg : ContDiff ℝ ∞ g) {x' : E'} (hx : g x' ∈ N)
    {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation N (g x') F)
    (htr : LinearMap.range (fderiv ℝ g x' : E' →ₗ[ℝ] E) ⊔ tangentSpace N (g x') = ⊤) :
    tangentSpace (g ⁻¹' N) x' =
      (tangentSpace N (g x')).comap (fderiv ℝ g x' : E' →ₗ[ℝ] E) := by
  have hsurj : ∀ y : Fin c → ℝ, ∃ e' : E', fderiv ℝ F (g x') (fderiv ℝ g x' e') = y := by
    intro y
    obtain ⟨e, rfl⟩ := hF.2.1 y
    have he : e ∈ LinearMap.range (fderiv ℝ g x' : E' →ₗ[ℝ] E) ⊔ tangentSpace N (g x') := by
      rw [htr]
      trivial
    obtain ⟨a, ⟨e', rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 he
    refine ⟨e', ?_⟩
    rw [tangentSpace_eq_ker hF hx] at hk
    have hk' : fderiv ℝ F (g x') k = 0 := by simpa using hk
    rw [map_add, hk', add_zero]
    rfl
  have hd : fderiv ℝ (F ∘ g) x' = (fderiv ℝ F (g x')).comp (fderiv ℝ g x') :=
    fderiv_comp x' (hF.1.differentiable (by simp) _) (hg.differentiable (by simp) _)
  rw [tangentSpace_eq_ker (hF.comp_contDiff hg hsurj) hx, tangentSpace_eq_ker hF hx, hd]
  ext v
  simp

/-- The tangent space of the preimage of a set under a smooth map is the kernel of the map that
the derivative induces to the quotient of the target by the tangent space of the set, when this
induced map is onto, that is, when the map is transverse to the set. -/
theorem tangentSpace_preimage_eq_ker_mkQ_comp [CompleteSpace E] [CompleteSpace E'] {N : Set E}
    {g : E' → E} (hg : ContDiff ℝ ∞ g) {x' : E'} (hx : g x' ∈ N)
    {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation N (g x') F)
    (htr : Function.Surjective
      ((tangentSpace N (g x')).mkQ ∘ₗ (fderiv ℝ g x' : E' →ₗ[ℝ] E))) :
    tangentSpace (g ⁻¹' N) x' =
      LinearMap.ker ((tangentSpace N (g x')).mkQ ∘ₗ (fderiv ℝ g x' : E' →ₗ[ℝ] E)) := by
  have hsup : LinearMap.range (fderiv ℝ g x' : E' →ₗ[ℝ] E) ⊔ tangentSpace N (g x') = ⊤ := by
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', he'⟩ := htr ((tangentSpace N (g x')).mkQ e)
    have hsub : e - fderiv ℝ g x' e' ∈ tangentSpace N (g x') := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact he'.symm
    have he : e = fderiv ℝ g x' e' + (e - fderiv ℝ g x' e') := by abel
    rw [he]
    exact Submodule.add_mem_sup ⟨e', rfl⟩ hsub
  rw [tangentSpace_preimage_of_transverse hg hx hF hsup, LinearMap.ker_comp, Submodule.ker_mkQ]

/-- The tangent space of a level set of a smooth map with values in `ℝ^m` at a point where the
derivative of the map is onto is the kernel of the derivative. -/
theorem tangentSpace_preimage_singleton [CompleteSpace E'] {m : ℕ} {g : E' → Fin m → ℝ}
    (hg : ContDiff ℝ ∞ g) {x' : E'} (hsurj : Function.Surjective (fderiv ℝ g x')) :
    tangentSpace (g ⁻¹' {g x'}) x' = LinearMap.ker (fderiv ℝ g x' : E' →ₗ[ℝ] Fin m → ℝ) := by
  have hF : IsLocalEquation {g x'} (g x') (fun e : Fin m → ℝ =>
      ContinuousLinearMap.id ℝ (Fin m → ℝ) e - g x') := by
    refine isLocalEquation_affine (ContinuousLinearMap.id ℝ (Fin m → ℝ)) (g x')
      Function.surjective_id isOpen_univ trivial ?_
    ext y
    simp
  have hbot : tangentSpace {g x'} (g x') = ⊥ := by
    rw [tangentSpace_eq_ker hF (Set.mem_singleton _), fderiv_clm_sub_const]
    exact LinearMap.ker_id
  have htr : LinearMap.range (fderiv ℝ g x' : E' →ₗ[ℝ] Fin m → ℝ) ⊔ tangentSpace {g x'} (g x')
      = ⊤ := by
    rw [hbot, sup_bot_eq]
    exact LinearMap.range_eq_top.2 hsurj
  rw [tangentSpace_preimage_of_transverse (N := {g x'}) hg (Set.mem_singleton _) hF htr, hbot]
  rfl

end HigherBord
