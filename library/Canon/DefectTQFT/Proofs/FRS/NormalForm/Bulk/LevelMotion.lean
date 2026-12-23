/-
Isotopies of the world sheet run by the level, as motions of networks.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Moved
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LevelRegion

/-!
# Motions run by the level

In level coordinates an isotopy of the world sheet is run for a time which depends on the level
only. This is a motion of a network; if the time is trivial at the levels `±1`, the vectors stay.

## Main definitions and results

* `DefectTQFT.FRS.Network.levelMotion`: the motion.
* `DefectTQFT.FRS.Network.isFlatOnPlanar_levelMotion`: it is flat on planar ribbons.
* `DefectTQFT.FRS.Network.haveEqualVectors_levelMotion`: equal vectors.
-/

open CategoryTheory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {h : X.carrier → ℝ}
  {K : Set X.carrier} {m c₀ : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
  (hΦ : IsLevelCoord h K m Φ) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {χ : ℝ → ℝ}
  (hχ : ContDiff ℝ ∞ χ)

/-- The isotopy run by the level, at the scale `s`. -/
def levelLift (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (s : ℝ) : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ) :=
  (Φ.symm.trans (slabLift ψ χ hχ s)).trans Φ

omit [RightRigidCategory C] in
/-- The formula in level coordinates. -/
theorem levelLift_apply_coord (p : X.carrier × ℝ) :
    levelLift ψ hχ Φ 1 (Φ p) = Φ (ψ.toFun (χ p.2) p.1, p.2) := by
  show Φ (slabLift ψ χ hχ 1 (Φ.symm (Φ p))) = _
  rw [Φ.symm_apply_apply, slabLift_apply, _root_.one_mul]

omit [RightRigidCategory C] in
include hΦ in
/-- Near the slice it is the product of the isotopy at the time there and the identity. -/
theorem levelLift_eventuallyEq (hc : χ =ᶠ[𝓝 0] fun _ => c₀) (x : X.carrier) :
    ⇑(levelLift ψ hχ Φ 1) =ᶠ[𝓝 (x, (0 : ℝ))] Prod.map (ψ.toFun c₀) id := by
  have hm := hΦ.pos
  have ht : Tendsto (fun p : X.carrier × ℝ => p.2 / m) (𝓝 (x, 0)) (𝓝 0) := by
    have := (continuous_snd.div_const m).tendsto ((x, (0 : ℝ)) : X.carrier × ℝ)
    simpa using this
  filter_upwards [ht.eventually hc,
    ht.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))] with p hp hb
  have hb' : |p.2 / m| ≤ 1 / 4 := by rwa [Real.dist_eq, sub_zero] at hb
  have hp' : Φ (p.1, p.2 / m) = p := by
    rw [hΦ.slice _ hb']
    exact Prod.ext rfl (mul_div_cancel₀ _ hm.ne')
  conv_lhs => rw [← hp']
  rw [levelLift_apply_coord, hp, hΦ.slice _ hb']
  exact Prod.ext rfl (mul_div_cancel₀ _ hm.ne')

/-- **An isotopy run by the level**, for the time `c₀` near the slice, as a motion. -/
def Network.levelMotion (N : Network X) (hc : χ =ᶠ[𝓝 0] fun _ => c₀) : N.Motion where
  toDiffeomorph := levelLift ψ hχ Φ 1
  base := ψ.diffeo c₀
  preserves_base := X.orientation.preserves_of_diffeomorph_family ψ.diffeo ψ.contMDiff_toFun
    ψ.diffeo_zero c₀
  slice c q _ := by
    filter_upwards [(continuous_id.prodMk continuous_const).tendsto (N.plaque c q) |>.eventually
      (levelLift_eventuallyEq hΦ ψ hχ hc (N.plaque c q))] with x hx
    exact hx
  vertical c q _ := by
    rw [(levelLift_eventuallyEq hΦ ψ hχ hc (N.plaque c q)).mfderiv_eq,
      mfderiv_prodMap ((ψ.contMDiff c₀).mdifferentiable (by simp) _) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext
      (ContinuousLinearMap.map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ.toFun c₀) (N.plaque c q))) rfl

/-- It is flat on the planar ribbons. -/
theorem Network.isFlatOnPlanar_levelMotion (N : Network X) (hc : χ =ᶠ[𝓝 0] fun _ => c₀)
    (hslice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) :
    (N.levelMotion hΦ ψ hχ hc).IsFlatOnPlanar where
  apply r hr s hs := by
    have e : N.strand r s = ((N.strand r s).1, (0 : ℝ)) := Prod.ext rfl (hslice r hr s hs)
    show levelLift ψ hχ Φ 1 (N.strand r s) = _
    rw [e, (levelLift_eventuallyEq hΦ ψ hχ hc _).self_of_nhds]
    rfl
  differential r hr s hs v := by
    have e : N.strand r s = ((N.strand r s).1, (0 : ℝ)) := Prod.ext rfl (hslice r hr s hs)
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (levelLift ψ hχ Φ 1)
      (N.strand r s) v : EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [e, (levelLift_eventuallyEq hΦ ψ hχ hc _).mfderiv_eq,
      mfderiv_prodMap ((ψ.contMDiff c₀).mdifferentiable (by simp) _) mdifferentiableAt_id,
      mfderiv_id]
    rfl
  boundary x hx := ψ.fixed_of_mem_boundary c₀ hx

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {K : Set X.carrier} {m c₀ : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}

/-- An isotopy run by the level over the compact set keeps the region, and fixes the double if it
is trivial at the levels of the double. -/
theorem Network.levelMotion_keeps (N : Network X) (hΦ : IsLevelCoord D.height K m Φ)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (hK : ψ.support ⊆ K) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : χ =ᶠ[𝓝 0] fun _ => c₀) (h1 : ∀ x, ψ.toFun (χ 1) x = x)
    (hneg : ∀ x, ψ.toFun (χ (-1)) x = x) :
    (∀ p, ((N.levelMotion hΦ ψ hχ hc).toDiffeomorph p).2 ^ 2 ≤
        D.height ((N.levelMotion hΦ ψ hχ hc).toDiffeomorph p).1 ↔ p.2 ^ 2 ≤ D.height p.1) ∧
      ∀ s, (N.levelMotion hΦ ψ hχ hc).toDiffeomorph (D.incl s) = D.incl s := by
  refine ⟨fun p => ?_, fun s => ?_⟩
  · obtain ⟨⟨x, τ⟩, rfl⟩ := Φ.surjective p
    show (levelLift ψ hχ Φ 1 (Φ (x, τ))).2 ^ 2 ≤
        D.height (levelLift ψ hχ Φ 1 (Φ (x, τ))).1 ↔ (Φ (x, τ)).2 ^ 2 ≤ D.height (Φ (x, τ)).1
    simp only [levelLift_apply_coord]
    by_cases hx : x ∈ ψ.support
    · rw [(hΦ.region (hK (ψ.mapsTo_support _ hx)) τ).1, (hΦ.region (hK hx) τ).1]
    · rw [ψ.fixed _ x hx]
  · obtain ⟨⟨x, τ⟩, hp⟩ := Φ.surjective (D.incl s)
    show levelLift ψ hχ Φ 1 (D.incl s) = _
    rw [← hp]
    show levelLift ψ hχ Φ 1 (Φ (x, τ)) = Φ (x, τ)
    rw [levelLift_apply_coord]
    by_cases hx : x ∈ ψ.support
    · have hl : (Φ (x, τ)).2 ^ 2 = D.height (Φ (x, τ)).1 := by
        rw [show Φ (x, τ) = D.incl s from hp]
        exact D.range_incl.subset (mem_range_self s)
      rcases (abs_eq zero_le_one).1 ((hΦ.region (hK hx) τ).2.1 hl) with rfl | rfl
      · rw [h1]
      · rw [hneg]
    · rw [ψ.fixed _ x hx]

/-- **An isotopy run by the level keeps the vectors**, if it is over the compact set and trivial
at the levels of the double. -/
theorem Network.haveEqualVectors_levelMotion (N : Network X) (hΦ : IsLevelCoord D.height K m Φ)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (hK : ψ.support ⊆ K) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : χ =ᶠ[𝓝 0] fun _ => c₀) (h1 : ∀ x, ψ.toFun (χ 1) x = x)
    (hneg : ∀ x, ψ.toFun (χ (-1)) x = x) :
    HaveEqualVectors Z.map Z.unit D N (N.levelMotion hΦ ψ hχ hc).moved := by
  obtain ⟨hreg, hfix⟩ := N.levelMotion_keeps hΦ ψ hK hχ hc h1 hneg
  refine (N.levelMotion hΦ ψ hχ hc).haveEqualVectors Z ?_ hreg hfix
  refine (X.orientation.prod realLine).preserves_of_diffeomorph_family (levelLift ψ hχ Φ)
    ?_ (Diffeomorph.ext fun p => ?_) 1
  · exact Φ.contMDiff.comp (((ψ.contMDiff_toFun.comp
      (((contMDiff_fst.smul (hχ.contMDiff.comp
        (contMDiff_snd.comp (Φ.symm.contMDiff.comp contMDiff_snd)))).congr fun p => rfl).prodMk
        (contMDiff_fst.comp (Φ.symm.contMDiff.comp contMDiff_snd))))).prodMk
          (contMDiff_snd.comp (Φ.symm.contMDiff.comp contMDiff_snd)))
  · show Φ (slabLift ψ χ hχ 0 (Φ.symm p)) = p
    rw [slabLift_apply, zero_mul, ψ.map_zero]
    exact Φ.apply_symm_apply p

end DefectTQFT.FRS

end
