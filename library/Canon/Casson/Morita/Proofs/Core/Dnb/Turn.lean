/-
Whole turns about the disc of a capping, read in a frame.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.Casson.Morita.Proofs.Core.Dnb.Capping
import Canon.Casson.Morita.Proofs.Core.Dnb.DiscFamilies
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BasePointTrack
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Turns about the capping disc

A diffeomorphism of the capped surface that turns a small disc by `n` whole turns, moved so that
the small disc covers the capping disc, restricts to a diffeomorphism of the bordered surface
which acts in a frame at a point of the circle as the `n`-th power of the conjugation by the
surface word.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_turnClass`: the turns.
* `FiniteTypeFoundations.MoritaCore.relatorConj_zpow_eq_one`: they are all different.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

/-- **The powers of the conjugation by the word are different.** -/
theorem relatorConj_zpow_eq_one {g : ℕ} (hg : 1 ≤ g) {n : ℤ} (h : relatorConj g ^ n = 1) :
    n = 0 := by
  have hv : MulAut.conj (Surface.surfaceRelator g ^ n) = 1 := by
    rw [map_zpow]
    exact congrArg Subtype.val h
  have hcenter : Surface.surfaceRelator g ^ n ∈
      Subgroup.center (FreeGroup (Fin g ⊕ Fin g)) :=
    Subgroup.mem_center_iff.2 fun x => by
      have := MulEquiv.congr_fun hv x
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
  have : Nontrivial (Fin g ⊕ Fin g) :=
    ⟨.inl ⟨0, hg⟩, .inr ⟨0, hg⟩, Sum.inl_ne_inr⟩
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hcenter
  exact (IsMulTorsionFree.zpow_eq_one_iff_right (Surface.surfaceRelator_ne_one (by omega))).1
    hcenter

variable {Y : Type*} [TopologicalSpace Y]

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {κ : QuantumRep.Capping S X 1} {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡 2) X} {g : ℕ} {x₀ : S}

section Frame

variable (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀)
  (hιb : ∀ z : Circle, κ.map (c z) = planeDisc κ (z : ℂ))
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
  (hγ : ∀ t, (circleLoop c).cast hc.symm hc.symm t ∈ (𝓡∂ 2).boundary S)
  (hE : E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
    Surface.surfaceRelator g)

include hιb

omit [IsManifold (𝓡 2) ∞ X] in
/-- An isotopy of the capped surface that keeps the bordered surface and turns the circle by
`n` whole turns acts at its end as the power of the conjugation by the word. -/
theorem frameHom_of_turning {K : ℝ → X ≃ₜ X}
    (hK : Continuous fun q : ℝ × X => K q.1 q.2) (hK0 : K 0 = 1)
    (hrange : ∀ t, K t '' range κ.map = range κ.map) (n : ℤ)
    (hcirc : ∀ t : ℝ, K t (planeDisc κ 1) = planeDisc κ (Circle.exp (2 * π * n * t) : ℂ))
    (f : Surface.diffeoGroup o (∅ : Set S))
    (hf : ∀ x, κ.map ((f : S ≃ₜ S) x) = K 1 (κ.map x)) :
    frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE (QuotientGroup.mk f) =
      relatorConj g ^ n := by
  choose d hd using fun t => exists_homeomorph_restrict κ (K t) (hrange t)
  have hdc : Continuous fun q : I × S => d q.1 q.2 := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff,
      show κ.map ∘ (fun q : I × S => d q.1 q.2) = _ from funext fun q => hd q.1 q.2]
    exact hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (κ.contMDiff_map.continuous.comp continuous_snd))
  let H : (ContinuousMap.id S).Homotopy ((f : S ≃ₜ S) : C(S, S)) :=
    { toFun := fun q => d q.1 q.2
      continuous_toFun := hdc
      map_zero_left := fun x => κ.injective_map ((hd 0 x).trans (by rw [hK0]; rfl))
      map_one_left := fun x => κ.injective_map ((hd 1 x).trans (hf x).symm) }
  have htrack : ∀ t : I, H (t, x₀) = c (Circle.exp (2 * π * n * t)) := fun t => by
    refine κ.injective_map ((hd t x₀).trans ?_)
    rw [← hc, hιb, hιb, Circle.coe_one, hcirc]
  let p : Path x₀ x₀ :=
    { toFun := fun t => H (t, x₀)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simp
      target' := by simpa using f.2.1.2 x₀ hx₀ }
  refine Subtype.ext (MulEquiv.ext fun x => ?_)
  rw [frameHom_mk, mapOfEq_eq_conj_track H (f.2.1.2 x₀ hx₀) p (fun _ => rfl),
    fromPath_eq_zpow c hc n p htrack, SubgroupClass.coe_zpow, relatorConj, ← map_zpow,
    MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow, hE,
    MulEquiv.apply_symm_apply]

/-- **The turns.** A turn of a small disc by `n` whole turns, moved so that the small disc covers
the capping disc, fixes a larger disc and restricts to the power of the conjugation. -/
theorem exists_turnClass (hκ : o.Preserves o' κ.map) {Ψ : X ≃ₜ X}
    (hΨ : Ψ ∈ Surface.diffeoGroup o' (∅ : Set X)) {r a : ℝ} (hr : 1 < r)
    (hΨe : ∀ z ∈ ball (0 : ℂ) r,
      Ψ (planeDisc κ z) = planeDisc κ (a • z) ∧ a • z ∈ ball (0 : ℂ) (1 / 3)) (n : ℤ) :
    ∃ T ∈ Surface.diffeoGroup o' (∅ : Set X),
      (∀ z, T (planeDisc κ z) =
        planeDisc κ (Surface.radialTurn (fun u => 2 * π * n * turnCutoff u) z)) ∧
      (∀ y, y ∉ range (planeDisc κ) → T y = y) ∧
      (∀ z ∈ ball (0 : ℂ) r, (Ψ⁻¹ * T * Ψ) (planeDisc κ z) = planeDisc κ z) ∧
      ∃ f : Surface.diffeoGroup o (∅ : Set S),
        (∀ x, κ.map ((f : S ≃ₜ S) x) = (Ψ⁻¹ * T * Ψ) (κ.map x)) ∧
        frameHom o hx₀ E ((circleLoop c).cast hc.symm hc.symm) hγ hE (QuotientGroup.mk f) =
          relatorConj g ^ n := by
  obtain ⟨R, hR, hRs, hRe, hRo, hR0⟩ := exists_turns o' (injective_planeDisc κ)
    (contMDiff_planeDisc κ) (bijective_mfderiv_planeDisc κ) (φ := fun t : ℝ => 2 * π * n * t)
    (contDiff_const.mul contDiff_id)
  have hball : ∀ (u : Circle) (z : ℂ) (ρ : ℝ), z ∈ ball (0 : ℂ) ρ → (u : ℂ) * z ∈ ball (0 : ℂ) ρ :=
    fun u z ρ hz => by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_ball_zero_iff.1 hz
  -- the conjugated turns are rotations of the larger disc
  have hrot : ∀ t : ℝ, ∀ z ∈ ball (0 : ℂ) r, (Ψ⁻¹ * R t * Ψ) (planeDisc κ z) =
      planeDisc κ ((Circle.exp (2 * π * n * t) : ℂ) * z) := fun t z hz => by
    have hz' := hball (Circle.exp (2 * π * n * t)) z r hz
    show Ψ.symm (R t (Ψ (planeDisc κ z))) = _
    rw [(hΨe z hz).1, hRe, radialTurn_turnCutoff _ (by simpa using (hΨe z hz).2),
      Homeomorph.symm_apply_eq, (hΨe _ hz').1, Circle.coe_exp]
    simp only [Complex.real_smul]
    exact congrArg _ (by ring)
  have hrange : ∀ t, (Ψ⁻¹ * R t * Ψ) '' range κ.map = range κ.map := fun t => by
    rw [range_map_eq, image_compl_eq (Ψ⁻¹ * R t * Ψ).bijective, ← image_comp]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hball _ _ _ hz, (hrot t z (ball_subset_ball hr.le hz)).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨((Circle.exp (2 * π * n * t))⁻¹ : Circle) * z, hball _ _ _ hz, ?_⟩
      rw [comp_apply, hrot t _ (ball_subset_ball hr.le (hball _ _ _ hz)), ← mul_assoc,
        ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have hone : ∀ z ∈ ball (0 : ℂ) r, (Ψ⁻¹ * R 1 * Ψ) (planeDisc κ z) = planeDisc κ z :=
    fun z hz => by
      rw [hrot 1 z hz, show 2 * π * (n : ℝ) * 1 = n * (2 * π) by ring, Circle.exp_int_mul_two_pi,
        Circle.coe_one, one_mul]
  obtain ⟨f, hf⟩ := exists_restrict hκ (mul_mem (mul_mem (inv_mem hΨ) (hR 1)) hΨ) (hrange 1)
    fun b hb => by
      obtain ⟨z, hz, hzb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
      rw [← hzb, hone z (by simpa [mem_sphere_zero_iff_norm.1 hz] using hr)]
  refine ⟨R 1, hR 1, fun z => by rw [hRe]; simp only [mul_one], hRo 1, hone, f, hf,
    frameHom_of_turning hx₀ c hc hιb E hγ hE (K := fun t => Ψ⁻¹ * R t * Ψ) ?_ ?_ hrange n
      (fun t => ?_) f hf⟩
  · exact (Surface.contMDiff_symm_of_mem_diffeoGroup hΨ).continuous.comp
      (hRs.continuous.comp (continuous_fst.prodMk
        ((Surface.contMDiff_of_mem_diffeoGroup hΨ).continuous.comp continuous_snd)))
  · rw [hR0 0 (by simp), mul_one, inv_mul_cancel]
  · rw [hrot t 1 (by simpa using hr), mul_one]

end Frame

end FiniteTypeFoundations.MoritaCore
