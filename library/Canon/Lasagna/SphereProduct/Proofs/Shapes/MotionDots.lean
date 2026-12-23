/-
Dots along motions.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Sandwich
import Canon.Lasagna.SphereProduct.Proofs.Shapes.StrandDot

/-!
# Dots along motions

In a motion between two standing layers the sheet of each parallel is connected.  So a dot on the
sheet of a parallel before the motion is the dot on the strand to which it goes after it.

## Main results

* `Lasagna.Theory.IsMotionMap.comp_dotMap`: dots go along with motions.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

open Shape

variable {m : ℕ} {σ : Type} [Fintype σ] {cmp : σ → Fin m} {dir : σ → ℝ} {P : σ → ℝ → ℂ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K : SphereLink}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Dots go along with motions**: a dot on the sheet of a standing parallel, then the motion, is
the motion, then the dot on the strand to which the parallel went. -/
theorem Theory.IsMotionMap.comp_dotMap (h : IsMotion cmp dir P)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (g : σ ≃ Strand k)
    (hg : ∀ a, (g a).1 = cmp a ∧ (g a).direction = dir a ∧ P a 1 = (g a).point)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space (cable T k) d}
    (he : A.IsMotionMap cmp dir P T 0 1 e) {I : Diagram (fun _ : Unit => K) K}
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    (hb : ∀ q, (I.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hI : I.surface.HasShape T (motionShape cmp dir P (1 / 2) fun _ => 0)) (hF : I.IsDottedOn F)
    {a : σ}
    (ha : ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1, ∃ t,
      (F.ball none).toFun 0 = shellMap T (cmp a) (ρ, t, P a 0))
    {p : ℤ × ℤ} (hp : Even p.1) (x : A.space roundUnknot p) :
    e ∘ₗ A.dotMap F x = A.strandDot T (g a) x ∘ₗ e := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h4 : (1 / 2 * (1 / 2) : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hK' : IsPlaced T (cable T k) cmp (fun a => P a 1) dir :=
    (isPlaced_cable T k).reindex g (fun a => (hg a).1.symm) (fun a => (hg a).2.2)
      fun a => (hg a).2.1.symm
  -- the three layers
  obtain ⟨I', hb', sI', hF', ⟨ρ', hρ', t', hc'⟩, -⟩ := (exists_strandDotting T (g a)).choose_spec
  have hI' : I'.surface.HasShape T (motionShape cmp dir P (1 / 2) fun _ => 1) := by
    convert sI' using 1
    rw [motionShape_eq h h2.2 contDiff_const, strands_eq_iUnion, ← g.surjective.iUnion_comp]
    refine iUnion_congr fun a => ?_
    rw [(hg a).1, (hg a).2.1, show P a ∘ (fun _ : ℝ => (1 : ℝ)) = constPath k (g a) from
      funext fun _ => (hg a).2.2]
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule h2.2 h0 h1
  obtain ⟨φ₁, hφ₁, hlow₁, hhigh₁⟩ := IsSchedule.glue h2 h2 (isSchedule_const h0) hφ
  obtain ⟨φ₂, hφ₂, hlow₂, hhigh₂⟩ := IsSchedule.glue h2 h2 hφ (isSchedule_const h1)
  obtain ⟨ψ, hψ, hlow, hhigh⟩ := IsSchedule.glue h4 h2 hφ₁ (isSchedule_const h1)
  obtain ⟨B, hB, sB⟩ := exists_motionDiagram h h2 hφ hK hK'
  obtain ⟨B₁, hB₁, sB₁⟩ := exists_motionDiagram h h4 hφ₁ hK hK'
  obtain ⟨B₂, hB₂, sB₂⟩ := exists_motionDiagram h h4 hφ₂ hK hK'
  obtain ⟨Y, hY, sY⟩ := exists_motionDiagram h (r := 1 / 2 * (1 / 2) * (1 / 2)) (by norm_num) hψ
    hK hK'
  have g₁ := motionShape_glue h h2 h2 (isSchedule_const h0) hφ hφ₁.contDiff hlow₁ hhigh₁
  have g₂ := motionShape_glue h h2 h2 hφ (isSchedule_const h1) hφ₂.contDiff hlow₂ hhigh₂
  have gY := motionShape_glue h h4 h2 hφ₁ (isSchedule_const h1) hψ.contDiff hlow hhigh
  -- the two ways of inserting
  have i₁ := Shape.isInsertion hb hB hB₁ rfl hI sB sB₁ g₁
  have i₂ := Shape.isInsertion hB hb' hB₂ rfl sB hI' sB₂ g₂
  have i₃ := Shape.isInsertion hB₁ hb' hY rfl sB₁ hI' sY gY
  have i₄ : IsInsertion I B₂.asOption.ball B₂.asOption.surface Y.asSum.ball Y.asSum.surface :=
    Shape.isInsertion hb hB₂ hY (by ring) hI sB₂ sY (by
      rw [gY, g₁, g₂, scale_union, scale_scale, ← union_assoc])
  obtain ⟨G, hG, hGb, hGe⟩ := A.exists_dotMap_inner i₁ hF
  obtain ⟨G', hG', hG'b, hG'e⟩ := A.exists_dotMap_inner i₃ hG
  obtain ⟨H, hH, hHb, hHe⟩ := A.exists_dotMap_outer i₂ hF'
  obtain ⟨H', hH', hH'b, hH'e⟩ := A.exists_dotMap_outer i₄ hH
  -- the sheet of the parallel in the composite
  obtain ⟨ρ₀, hρ₀, t₀, hc⟩ := ha
  let S : Set (ℝ × ℂ) := (fun ρ => (ρ, P a (ψ ρ))) '' Ioo (1 / 2 * (1 / 2) * (1 / 2) : ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Ioo.image _
    (continuous_id.prodMk ((h.contDiff a).continuous.comp hψ.contDiff.continuous)).continuousOn
  obtain ⟨hZ, hZS⟩ := exists_sheet (i := cmp a) (r := 1 / 2 * (1 / 2) * (1 / 2)) (by norm_num)
    hY sY hS (by
      rintro _ ⟨ρ, hρ, rfl⟩
      rw [motionShape_eq h (by norm_num) hψ.contDiff]
      exact ⟨⟨_, mem_iUnion.2 ⟨a, ρ, Ioo_subset_Icc_self hρ, 1, one_pos, rfl⟩⟩, hρ⟩)
  have hc0 : (0 : E4) ∈ closedBall (0 : E4) 1 := mem_closedBall_self zero_le_one
  have key := A.dotMap_eq_of_slide hG' hH' hZ hZS ?_ ?_ x
  · rw [← hG'e, ← hGe, ← hH'e hp, ← hHe hp, A.totalMap_of_isRadial I
      (isRadial_of_motionShape h h2 hK hb hI), A.totalMap_of_isRadial I'
      (isRadial_of_motionShape h h2 hK' hb' hI'), he _ h2 φ hφ B hB sB, LinearMap.id_comp,
      LinearMap.comp_id] at key
    exact key.symm
  · refine ⟨((ρ₀ / 4, P a 0), t₀), ⟨⟨ρ₀ / 4, ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩, ?_⟩,
      mem_univ _⟩, ?_⟩
    · dsimp only
      rw [hlow _ (by linarith [hρ₀.2]), hlow₁ _ (by linarith [hρ₀.2])]
    · rw [hG'b hc0, comp_apply, hGb hc0, comp_apply, hB, hb', hc]
      simp only [shellMap, smul_smul]
      congr 1
      ring
  · refine ⟨((ρ', (g a).point), t'), ⟨⟨ρ', ⟨by linarith [hρ'.1], hρ'.2⟩, ?_⟩, mem_univ _⟩, ?_⟩
    · dsimp only
      rw [hhigh _ hρ'.1.le, (hg a).2.2]
    · rw [hH'b, hHb, hc', (hg a).1]

end Lasagna

end
