/-
Ribbons of a network of the slice lifted out of it, and their framings turned.
-/
import Canon.DefectTQFT.FRS.Network

/-!
# Redrawing ribbons

In a network of the slice some ribbons with a free start are replaced by curves which come down to
the slice from one side and arrive as the old ribbons do, and framings are changed away from the
attached ends.

## Main definitions

* `DefectTQFT.FRS.Network.IsLift N r σ U f ν`: the curve `f` lifts the ribbon `r`.
* `DefectTQFT.FRS.Network.redrawn`: the redrawn network.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

/-- The framing `ν` along the curve `f` of `X × ℝ` is smooth and nowhere tangent to it. -/
def IsSmoothFraming (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨f s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s]

/-- The curve `f` with framing `ν` comes over the set `U` from the side `σ` down to the slice and
ends as the ribbon `r` ends. -/
structure IsLift (N : Network X) (r : Fin N.graph.ribbons) (σ : ℝ) (U : Set X.carrier)
    (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  free : N.graph.IsFree (r, false)
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)
  framed : IsSmoothFraming f ν
  mem : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ U
  side : ∀ s ∈ Ico (0 : ℝ) 1, 0 < σ * (f s).2
  injective : InjOn f (Icc 0 1)
  end_eq : f 1 = N.strand r 1
  end_velocity : ∃ t > (0 : ℝ), curveVelocity f 1 = t • curveVelocity (N.strand r) 1
  end_framing : ν 1 = N.framing r 1

variable (N : Network X)

/-- **Redrawing.**  Ribbons are lifted, on one side of the slice at most one over each point, and
the framings of the others are changed away from their attached ends. -/
def redrawn (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    (f : Fin N.graph.ribbons → ℝ → X.carrier × ℝ)
    (ν : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (σ : Fin N.graph.ribbons → ℝ) (U : Fin N.graph.ribbons → Set X.carrier)
    (lifted : Set (Fin N.graph.ribbons))
    (hlift : ∀ r ∈ lifted, N.IsLift r (σ r) (U r) (f r) (ν r))
    (hrest : ∀ r ∉ lifted, f r = N.strand r ∧ IsSmoothFraming (f r) (ν r) ∧
      ∀ e, ¬ N.graph.IsFree (r, e) → ν r (level e) = N.framing r (level e))
    (hapart : ∀ r ∈ lifted, ∀ r' ∈ lifted, r ≠ r' → σ r * σ r' < 0 ∨ Disjoint (U r) (U r')) :
    Network X :=
  have hzero : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (f r s).2 = 0 → f r s = N.strand r s := by
    intro r s hs h0
    by_cases hr : r ∈ lifted
    · obtain rfl : s = 1 := hs.2.antisymm (not_lt.1 fun h => by
        have := (hlift r hr).side s ⟨hs.1, h⟩
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this)
      exact (hlift r hr).end_eq
    · rw [(hrest r hr).1]
  have hsm : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (f r) (Icc 0 1) ∧
      IsSmoothFraming (f r) (ν r) := fun r => by
    by_cases hr : r ∈ lifted
    · exact ⟨(hlift r hr).smooth, (hlift r hr).framed⟩
    · exact ⟨(hrest r hr).1 ▸ N.strand_contMDiffOn r, (hrest r hr).2.1⟩
  { graph := N.graph, colouring := N.colouring, kind := N.kind, strand := f, framing := ν,
    plaque := N.plaque, dir_eq := N.dir_eq, annular_eq := N.annular_eq
    strand_contMDiffOn := fun r => (hsm r).1
    framing_continuousOn := fun r => (hsm r).2.1.continuousOn
    framing_independent := fun r => (hsm r).2.2
    plaque_contMDiffOn := N.plaque_contMDiffOn, plaque_interior := N.plaque_interior
    plaque_positive := N.plaque_positive, plaque_injective := N.plaque_injective
    strand_injective := by
      intro r r' s hs s' hs' h
      by_cases h0 : (f r s).2 = 0
      · exact N.strand_injective r r' s hs s' hs'
          ((hzero r s hs h0).symm.trans (h.trans (hzero r' s' hs' (h ▸ h0))))
      · have hr : r ∈ lifted := by_contra fun hr => h0 ((hrest r hr).1 ▸ hslice r s hs)
        have hr' : r' ∈ lifted := by_contra fun hr =>
          h0 (h ▸ (hrest r' hr).1 ▸ hslice r' s' hs')
        by_cases hrr : r = r'
        · subst hrr
          exact ⟨rfl, (hlift r hr).injective hs hs' h⟩
        rcases hapart r hr r' hr' hrr with hσ | hU
        · have hlt : ∀ {r s}, r ∈ lifted → s ∈ Icc (0 : ℝ) 1 → (f r s).2 ≠ 0 →
              0 < σ r * (f r s).2 := fun {r s} hr hs hne =>
            (hlift r hr).side s ⟨hs.1, hs.2.lt_of_ne fun h1 => hne (by
              rw [h1, (hlift r hr).end_eq]
              exact hslice r 1 (right_mem_Icc.2 zero_le_one))⟩
          have h1 := hlt hr hs h0
          have h2 := hlt hr' hs' (h ▸ h0)
          rw [← h] at h2
          have h3 := mul_pos h1 h2
          rw [mul_mul_mul_comm] at h3
          linarith [mul_nonpos_of_nonpos_of_nonneg hσ.le (mul_self_nonneg (f r s).2)]
        · exact absurd ((hlift r hr).mem s hs)
            (fun hm => disjoint_left.1 hU hm (h ▸ (hlift r' hr').mem s' hs'))
    strand_plaque := by
      intro r d s hs q hq h
      exact N.strand_plaque r d s hs q hq ((hzero r s hs (by rw [h])).symm.trans h)
    legs_attached := by
      intro d top
      obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached d top
      refine ⟨xs, h1, h2, ?_⟩
      rw [List.forall₂_iff_get] at h3 ⊢
      refine ⟨h3.1, fun m hm hm' => ?_⟩
      have hleg := List.get_mem (N.graph.legs d top) ⟨m, hm⟩
      have hatt := h3.2 m hm hm'
      revert hleg hatt
      generalize (N.graph.legs d top).get ⟨m, hm⟩ = b
      obtain ⟨r, e⟩ := b
      rintro hleg ⟨hp, ⟨a, β, hβ, hv⟩, hν⟩
      have hfree : ¬ N.graph.IsFree (r, e) := fun h => h.2 d top hleg
      by_cases hr : r ∈ lifted
      · obtain rfl : e = true := by
          cases e
          · exact absurd (hlift r hr).free hfree
          · rfl
        obtain ⟨t, ht, htv⟩ := (hlift r hr).end_velocity
        simp only [level, if_true] at hp hν ⊢
        refine ⟨(hlift r hr).end_eq.trans hp, ⟨t * a, t * β, mul_pos ht hβ, ?_⟩,
          (hlift r hr).end_framing.trans hν⟩
        simp only [level, if_true] at hv ⊢
        rw [htv, smul_comm, hv]
        refine Prod.ext ?_ (smul_zero t)
        show t • (_ + _) = _
        rw [smul_add, smul_smul, smul_smul, mul_assoc]
      · obtain ⟨he, -, hend⟩ := hrest r hr
        exact ⟨he ▸ hp, ⟨a, β, hβ, he ▸ hv⟩, (hend e hfree).trans hν⟩ }

end Network

end DefectTQFT.FRS

end
