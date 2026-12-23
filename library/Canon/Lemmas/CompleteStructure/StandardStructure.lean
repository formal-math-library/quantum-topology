/-
The hyperbolic structure of hyperbolic 3-space whose only chart is the identity.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# The standard hyperbolic structure of hyperbolic 3-space

* `ComparisonTheorems.standardStructure`: the hyperbolic structure of `H³` whose only chart is the
  identity.
* `ComparisonTheorems.doubleHeight`: the homeomorphism `(z, t) ↦ (z, 2 t)` of `H³`, which is no isometry.
* `ComparisonTheorems.not_eventually_reflection_eq`: near no point the reflection `(z, t) ↦ (conj z, t)`
  is the identity.
-/

open Filter Hyperbolic Topology

noncomputable section

namespace ComparisonTheorems

/-- The hyperbolic structure of hyperbolic 3-space whose only chart is the identity. -/
def standardStructure : HyperbolicStructure UpperHalfSpace where
  t2Space := inferInstance
  secondCountableTopology := inferInstance
  atlas := {OpenPartialHomeomorph.refl UpperHalfSpace}
  exists_mem_atlas _ := ⟨_, rfl, trivial⟩
  compatible φ hφ ψ hψ _ _ := ⟨1, by rw [hφ, hψ]; exact Eventually.of_forall fun _ => rfl⟩

/-- The map `(z, t) ↦ (z, c t)` of the upper half-space is continuous. -/
theorem continuous_mul_height {c : ℝ} (hc : 0 < c) : Continuous fun p : UpperHalfSpace =>
    UpperHalfSpace.mk p.z (c * p.t) (mul_pos hc p.t_pos) := by
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  exact (continuous_fst.comp UpperHalfSpace.continuous_coords).prodMk
    (continuous_const.mul (continuous_snd.comp UpperHalfSpace.continuous_coords))

/-- The homeomorphism `(z, t) ↦ (z, 2 t)` of the upper half-space. -/
def doubleHeight : UpperHalfSpace ≃ₜ UpperHalfSpace where
  toFun p := UpperHalfSpace.mk p.z (2 * p.t) (mul_pos two_pos p.t_pos)
  invFun p := UpperHalfSpace.mk p.z (2⁻¹ * p.t) (mul_pos (inv_pos.2 two_pos) p.t_pos)
  left_inv p := UpperHalfSpace.ext rfl (by simp)
  right_inv p := UpperHalfSpace.ext rfl (by simp)
  continuous_toFun := continuous_mul_height two_pos
  continuous_invFun := continuous_mul_height (inv_pos.2 two_pos)

/-- Near no point is the reflection `(z, t) ↦ (conj z, t)` the identity. -/
theorem not_eventually_reflection_eq (q : UpperHalfSpace) :
    ¬ ∀ᶠ p in 𝓝 q, reflection p = p := by
  intro h
  let c : ℝ → UpperHalfSpace := fun s => UpperHalfSpace.mk (q.z + s * Complex.I) q.t q.t_pos
  have hc : Continuous c := by
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    change Continuous fun s : ℝ => (q.z + s * Complex.I, q.t)
    fun_prop
  have h0 : c 0 = q := UpperHalfSpace.ext (by simp [c]) rfl
  have h1 : ∀ᶠ s in 𝓝 0, reflection (c s) = c s :=
    (h0 ▸ hc.continuousAt : Tendsto c (𝓝 0) (𝓝 q)).eventually h
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, s = -q.z.im := by
    filter_upwards [h1] with s hs
    have h3 := congrArg (fun p : UpperHalfSpace => p.z.im) hs
    simp only [reflection_apply_z, Complex.conj_im, c, UpperHalfSpace.mk_z, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
      mul_zero, add_zero] at h3
    linarith
  obtain ⟨s, hs, hs'⟩ := (((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, s = -q.z.im ∧ s ∈ ({0}ᶜ : Set ℝ))).exists
  exact hs' (hs.trans h2.self_of_nhds.symm)

end ComparisonTheorems
