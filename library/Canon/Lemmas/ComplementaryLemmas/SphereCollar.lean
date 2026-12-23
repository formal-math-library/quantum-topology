/-
The collar of the end of Euclidean space.
-/
import Canon.Lemmas.Manifold.SphereCone

/-!
# The end of Euclidean space

The collar `(x, ε) ↦ ε⁻¹ x` of the end of `ℝ³`, with the sphere `S²` at `ε = 0`: by it the closed
ball fills the sphere.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.SphereCollar

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The dimension of the space, from which Mathlib takes the charts of the sphere. -/
local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The collar `(x, ε) ↦ ε⁻¹ x`. -/
def collar (p : sphere (0 : E3) 1 × ℝ) : E3 := p.2⁻¹ • (p.1 : E3)

theorem norm_collar {p : sphere (0 : E3) 1 × ℝ} (hp : 0 < p.2) : ‖collar p‖ = p.2⁻¹ := by
  rw [collar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (inv_pos.2 hp).le]

/-- The inverse of the collar, with a point `v` for the direction of the origin. -/
def retract (v : sphere (0 : E3) 1) (z : E3) : sphere (0 : E3) 1 × ℝ :=
  (Manifold.SphereCone.radial v z, ‖z‖⁻¹)

theorem retract_collar (v : sphere (0 : E3) 1) {p : sphere (0 : E3) 1 × ℝ} (hp : 0 < p.2) :
    retract v (collar p) = p :=
  Prod.ext (Manifold.SphereCone.radial_smul v (inv_pos.2 hp) p.1)
    (by rw [retract, norm_collar hp, inv_inv])

theorem collar_retract (v : sphere (0 : E3) 1) {z : E3} (hz : z ≠ 0) : collar (retract v z) = z := by
  rw [collar, retract, inv_inv, Manifold.SphereCone.norm_smul_radial v hz]

theorem contMDiffOn_collar :
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar (univ ×ˢ Ioo 0 1) := by
  have h : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : sphere (0 : E3) 1 × ℝ ↦ p.2⁻¹)
      (univ ×ˢ Ioo 0 1) :=
    (contDiffOn_inv ℝ).contMDiffOn.comp contMDiff_snd.contMDiffOn fun p hp ↦
      (hp.2.1 : (0 : ℝ) < p.2).ne'
  exact h.smul (contMDiff_coe_sphere.comp contMDiff_fst).contMDiffOn

theorem injOn_collar : InjOn collar (univ ×ˢ Ioo 0 1) := fun p hp q hq h ↦ by
  rw [← retract_collar p.1 hp.2.1, h, retract_collar p.1 hq.2.1]

theorem injective_mfderiv_collar (p : sphere (0 : E3) 1 × ℝ)
    (hp : p ∈ (univ : Set (sphere (0 : E3) 1)) ×ˢ Ioo (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) collar p) := by
  have h0 : collar p ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hp.2.1).trans_eq (norm_collar hp.2.1).symm)
  have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar p :=
    contMDiffOn_collar.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)
  have hr : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (retract p.1) (collar p) :=
    ((Manifold.SphereCone.contMDiffOn_radial p.1).contMDiffAt (isOpen_ne.mem_nhds h0)).prodMk
      ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).contMDiffAt
  have he : retract p.1 ∘ collar =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show p ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, hp.2.1⟩)] with x hx using retract_collar _ hx.2
  have hd := mfderiv_comp p (hr.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at hd
  refine Function.LeftInverse.injective
    (g := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (retract p.1) (collar p)) fun v ↦ ?_
  exact (congrArg (fun L ↦ L v) hd).symm

theorem image_collar {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    collar '' (univ ×ˢ s) = {z | z ≠ 0 ∧ ‖z‖⁻¹ ∈ s} := by
  ext z
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    have hn := norm_collar (hs hp)
    exact ⟨norm_pos_iff.1 ((inv_pos.2 (hs hp)).trans_eq hn.symm), by rwa [hn, inv_inv]⟩
  · rintro ⟨hz, hs'⟩
    exact ⟨retract ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩ z, ⟨trivial, hs'⟩, collar_retract _ hz⟩

theorem isClosed_image_collar : IsClosed (collar '' (univ ×ˢ Ioc 0 (1 / 2))) := by
  have h : collar '' (univ ×ˢ Ioc 0 (1 / 2)) = {z : E3 | 2 ≤ ‖z‖} := by
    rw [image_collar fun _ h ↦ h.1, one_div]
    ext z
    refine ⟨fun ⟨hz, h⟩ ↦ (inv_le_inv₀ (norm_pos_iff.2 hz) two_pos).1 h.2, fun h ↦ ?_⟩
    have hz : 0 < ‖z‖ := two_pos.trans_le h
    exact ⟨norm_pos_iff.1 hz, inv_pos.2 hz, inv_anti₀ two_pos h⟩
  exact h ▸ isClosed_le continuous_const continuous_norm

theorem isCompact_compl_image_collar : IsCompact (collar '' (univ ×ˢ Ioo 0 (1 / 2)))ᶜ := by
  have h : collar '' (univ ×ˢ Ioo 0 (1 / 2)) = (closedBall 0 2)ᶜ := by
    rw [image_collar fun _ h ↦ h.1, one_div]
    ext z
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    refine ⟨fun ⟨hz, h⟩ ↦ (inv_lt_inv₀ (norm_pos_iff.2 hz) two_pos).1 h.2, fun h ↦ ?_⟩
    have hz : 0 < ‖z‖ := two_pos.trans h
    exact ⟨norm_pos_iff.1 hz, inv_pos.2 hz, (inv_lt_inv₀ hz two_pos).2 h⟩
  rw [h, compl_compl]
  exact isCompact_closedBall 0 2

end ComplementaryLemmas.SphereCollar
