/-
Settled networks get the lines of a given collar at the boundary insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.BoundaryTransport
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SeamFamily

/-!
# Seams at boundary insertions

A shear along the boundary, supported near the boundary insertions and fixed on the double, turns
the lines of the collar of a settled network near the insertions into those of a given collar.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.exists_seamed`: the sheared network.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {N : Network X}
  {W : X.Bulk → Net.Disc X.carrier} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {depth₀ : X.carrier → ℝ} {proj₀ : X.carrier → X.carrier}

/-- **Seams**: near every boundary insertion the lines become those of the given collar. -/
theorem Network.IsSettled.exists_seamed (hN : N.IsSettled D depth proj W)
    (h₀ : IsCollar depth₀ proj₀) :
    ∃ (N₁ : Network X) (depth₁ : X.carrier → ℝ) (proj₁ : X.carrier → X.carrier),
      N₁.IsSettled D depth₁ proj₁ W ∧ HaveEqualVectors Z.map Z.unit D N N₁ ∧
      Network.AgreeOn D.height N₁ N (⋃ b, (W b).openPart) ∧
      (∀ r, N.HasSingleExit W r → N₁.HasSingleExit W r) ∧
      ∀ b, proj₁ =ᶠ[𝓝 (X.bdryPt b)] proj₀ := by
  set K : Set X.carrier := ⋃ b, (W b).carrier
  have hK : IsClosed K := isClosed_iUnion_of_finite fun b => (W b).isClosed_carrier
  have hKi : K ⊆ (𝓡∂ 2).interior X.carrier := fun x hx => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, ← hN.isCollar.1.eq_zero_iff]
    linarith [hN.disc_deep b x hb]
  obtain ⟨Φ, B, hΦs, hΦ0, hBs, hB0, hslice, hvert, hbdry, hΦK, hheight, hlevel, hgerm⟩ :=
    IsCollar.exists_seamFamily X.orientation hN.isCollar h₀ D.isBoundaryDefining hK hKi
  have hBsymm : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, (B 1).symm x = x := fun x hx =>
    (B 1).injective (((B 1).apply_symm_apply x).trans (hbdry 1 x hx).symm)
  let F : N.Motion :=
    { toDiffeomorph := Φ 1
      base := B 1
      preserves_base := X.orientation.preserves_of_diffeomorph_family B hBs hB0 1
      slice := fun _ _ _ => Eventually.of_forall (hslice 1)
      vertical := fun c q _ => hvert 1 (N.plaque c q) }
  have hfix : ∀ s, Φ 1 (D.incl s) = D.incl s := fun s =>
    hlevel 1 _ (D.range_incl.subset (mem_range_self s))
  have hregion : ∀ p, (Φ 1 p).2 ^ 2 ≤ D.height (Φ 1 p).1 ↔ p.2 ^ 2 ≤ D.height p.1 := fun p => by
    rw [(hheight 1 p).1, (hheight 1 p).2]
  have hN' : N.IsSettled D ((depth ∘ (B 1).symm) ∘ F.base) ((proj ∘ (B 1).symm) ∘ F.base) W := by
    convert hN using 1 <;> exact funext fun x => by simp [F]
  have hdeep : ∀ b, ∀ x ∈ (W b).carrier, 1 < (depth ∘ (B 1).symm) x := fun b x hx => by
    have hx' : B 1 x = x :=
      (Prod.mk.inj ((hslice 1 x).symm.trans (hΦK 1 (x, 0) (mem_iUnion.2 ⟨b, hx⟩)))).1
    rw [Function.comp_apply, show (B 1).symm x = x from
      (B 1).injective (((B 1).apply_symm_apply x).trans hx'.symm)]
    exact hN.disc_deep b x hx
  obtain ⟨h1, h2, h3⟩ := hN'.moved F (hN.isCollar.comp_diffeomorph (B 1).symm hBsymm) hdeep
    (hslice 1) (hvert 1) (hbdry 1)
    (fun b p hp => hΦK 1 p (mem_iUnion.2 ⟨b, hp⟩)) hregion hfix
  refine ⟨F.moved, _, _, h1, F.haveEqualVectors Z
    ((X.orientation.prod realLine).preserves_of_diffeomorph_family Φ hΦs hΦ0 1) hregion hfix,
    h2, h3, fun b => ?_⟩
  have hb := X.bdryPt_boundary b
  have hc : Tendsto (B 1).symm (𝓝 (X.bdryPt b)) (𝓝 (X.bdryPt b)) := by
    have := (B 1).symm.continuous.tendsto (X.bdryPt b)
    rwa [hBsymm _ hb] at this
  filter_upwards [hc.eventually (hgerm _ hb)] with y hy
  simp only [(B 1).apply_symm_apply] at hy
  exact hy.symm

end DefectTQFT.FRS

end
