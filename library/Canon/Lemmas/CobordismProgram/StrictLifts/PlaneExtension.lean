import Canon.Lemmas.CobordismProgram.StrictLifts.Deformation
import Mathlib.Topology.TietzeExtension

/-!
# Extension of families of isomorphisms of planes of `ℝ^∞`

Given a continuous family of planes `V` over a compact space and, over a closed set, isomorphisms
of these planes with those of another continuous family, the second family and the isomorphisms
extend to the whole space.  For the embeddings of the planes into `ℝ^∞` extend to linear maps by the
theorem of Tietze, and these become injective when the vector itself, moved to new coordinates, is
added with a factor that vanishes only on the closed set.

## Main results

* `CobordismProgram.StrictLifts.exists_extend_planes`
-/

open Set Topology TopCat CobordismProgram.Theta FurtherTheorems.TangentialFibration

noncomputable section

namespace CobordismProgram.StrictLifts

variable {d : ℕ}

/-- A vector of a plane is the combination of the columns of the projection to the plane with its
coordinates. -/
theorem sum_smul_projColumn (W : infiniteGrassmannian d) {w : ℕ →₀ ℝ} (hw : w ∈ W.1) {N : ℕ}
    (hN : ∀ n ≥ N, w n = 0) : ∑ m : Fin N, w m • projColumn W m = w := by
  have hsupp : w.support ⊆ Finset.range N := fun n hn ↦ Finset.mem_range.2 <| not_le.1 fun h ↦
    Finsupp.mem_support_iff.1 hn (hN n h)
  refine eq_of_dot_eq (Submodule.sum_mem _ fun m _ ↦ W.1.smul_mem _ (projColumn_spec _ _).1) hw
    fun u hu ↦ ?_
  have hu' : ∀ m, Finsupp.linearCombination ℝ u (projColumn W m) = u m :=
    fun m ↦ (projColumn_spec W m).2 u hu
  change Finsupp.linearCombination ℝ u _ = Finsupp.linearCombination ℝ u w
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsupp
    (fun m x ↦ x • u m) fun m _ ↦ zero_smul _ _, Finset.sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, hu']

attribute [local instance] finiteSequenceTopology

/-- **Extension of families of isomorphisms of planes.**  Over a compact space, the isomorphisms of
the planes of two families over the zero set of a function, given by the images of the columns of
the projections, extend to all of the space. -/
theorem exists_extend_planes {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [NormalSpace Z]
    (V : C(Z, infiniteGrassmannian d)) (s : C(Z, ℝ)) {P₀ : Z → infiniteGrassmannian d}
    {c : Z → ℕ → ℕ → ℝ} (hP₀ : ContinuousOn P₀ {z | s z = 0}) (hc : ContinuousOn c {z | s z = 0})
    (h : ∀ z, s z = 0 → ∃ f : (V z).1 ≃ₗ[ℝ] (P₀ z).1,
      ∀ m, ⇑(f ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = c z m) :
    ∃ (P : C(Z, infiniteGrassmannian d)) (l : ∀ z, (V z).1 ≃ₗ[ℝ] (P z).1),
      (∀ z, s z = 0 → P z = P₀ z ∧
        ∀ m, ⇑(l z ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = c z m) ∧
      ∀ m n, Continuous
        fun z ↦ (l z ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) n := by
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  have hcl : IsClosed {z | s z = 0} := isClosed_eq s.continuous continuous_const
  obtain ⟨N₁, hN₁⟩ := exists_le_finiteCoordinates (isCompact_range V.continuous)
  obtain ⟨N₂, hN₂⟩ := exists_le_finiteCoordinates (hcl.isCompact.image_of_continuousOn hP₀)
  let N := max N₁ N₂
  have hrange : ∀ {q} {w : ℕ →₀ ℝ}, w ∈ LinearMap.range (finiteCoordinates q) →
      ∀ n ≥ q, w n = 0 := by
    rintro q _ ⟨x, rfl⟩ n hn
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hn)]
  have hV : ∀ z, ∀ w ∈ (V z).1, ∀ n ≥ N, w n = 0 := fun z w hw n hn ↦
    hrange (hN₁ _ ⟨z, rfl⟩ hw) n ((le_max_left _ _).trans hn)
  choose f hf using h
  obtain ⟨C, hC⟩ := ContinuousMap.exists_restrict_eq hcl
    (⟨fun z m n ↦ c z m n, continuous_pi fun m ↦ continuous_pi fun n ↦
      (continuous_apply_apply (m : ℕ) (n : ℕ)).comp hc.domRestrict⟩ :
        C({z | s z = 0}, Fin N → Fin N → ℝ))
  let b (m : Fin N) (z : Z) : ℕ →₀ ℝ := finiteCoordinates N (WithLp.toLp 2 (C z m))
  have hb : ∀ m, Continuous (b m) := fun m ↦
    (LinearMap.continuous_of_finiteDimensional (finiteCoordinates N)).comp (by fun_prop)
  have hbf : ∀ z hz m, b m z = f z hz ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ :=
    fun z hz m ↦ Finsupp.ext fun n ↦ by
      rw [finiteCoordinates_apply]
      split_ifs with h
      · exact (congrFun (congrFun (DFunLike.congr_fun hC ⟨z, hz⟩) m) ⟨n, h⟩).trans
          (congrFun (hf z hz m) n).symm
      · exact (hrange (hN₂ _ ⟨z, hz, rfl⟩ (Subtype.prop _)) n
          ((le_max_right _ _).trans (not_lt.1 h))).symm
  let shift : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ := Finsupp.lmapDomain ℝ ℝ (· + N)
  have hshift : ∀ w n, shift w (n + N) = w n := fun w n ↦
    Finsupp.mapDomain_apply (add_left_injective N) w n
  let F (z : Z) : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ :=
    ∑ m : Fin N, (Finsupp.lapply (m : ℕ)).smulRight (b m z) + s z • shift
  have hF : ∀ z w, F z w = ∑ m : Fin N, w m • b m z + s z • shift w := fun z w ↦ by simp [F]
  have hF₀ : ∀ z hz, ∀ w : (V z).1, F z w = f z hz w := fun z hz w ↦ by
    have e : w = ∑ m : Fin N, (w : ℕ →₀ ℝ) m • (⟨projColumn (V z) m, (projColumn_spec _ m).1⟩ :
        (V z).1) := Subtype.ext (by simp [sum_smul_projColumn _ w.2 (hV z w w.2)])
    refine ((hF z w).trans ?_).trans (congrArg (fun w ↦ (f z hz w : ℕ →₀ ℝ)) e.symm)
    rw [hz, zero_smul, add_zero, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hbf z hz, map_smul, Submodule.coe_smul]
  have hinj : ∀ z, Function.Injective (F z ∘ₗ (V z).1.subtype) := fun z ↦ by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    by_cases hz : s z = 0
    · exact (f z hz).map_eq_zero_iff.1 (Subtype.ext ((hF₀ z hz w).symm.trans hw))
    · refine Subtype.ext (Finsupp.ext fun n ↦ ?_)
      have h := DFunLike.congr_fun ((hF z w).symm.trans hw) (n + N)
      simpa [b, finiteCoordinates_apply, hshift, hz] using h
  let l (z : Z) := LinearEquiv.ofInjective _ (hinj z)
  let P (z : Z) : infiniteGrassmannian d := ⟨LinearMap.range (F z ∘ₗ (V z).1.subtype), by
    rw [← (l z).rank_eq]
    exact (V z).2⟩
  have hcont : ∀ m, Continuous fun z ↦ F z (projColumn (V z) m) := fun m ↦ by
    simp only [hF]
    exact (continuous_finsetSum _ fun (i : Fin N) _ ↦ ((continuous_projColumn m i).comp
      V.continuous).smul (hb i)).add (s.continuous.smul ((IsModuleTopology.continuous_of_linearMap
        shift).comp ((continuous_projColumn_finsupp m).comp V.continuous)))
  refine ⟨⟨P, continuous_of_span hcont fun z ↦ ?_⟩, l, fun z hz ↦
    ⟨eq_of_coe_eq (l z) (f z hz) (hF₀ z hz), fun m ↦ ?_⟩, fun m n ↦
      (IsModuleTopology.continuous_of_linearMap (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)).comp
        (hcont m)⟩
  · change Submodule.span ℝ (range (F z ∘ projColumn (V z))) = _
    rw [range_comp, ← Submodule.map_span, span_projColumn]
    exact ((LinearMap.range_comp _ _).trans (congrArg _ (Submodule.range_subtype _))).symm
  · exact (congrArg DFunLike.coe (hF₀ z hz ⟨projColumn (V z) m, (projColumn_spec _ m).1⟩)).trans
      (hf z hz m)

end CobordismProgram.StrictLifts
