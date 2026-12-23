/-
Fusion and invisible walls in the Euler theory.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.FurtherNotions.RTDefect.EulerTheory

/-!
# Walls of the Euler theory

In the theory that weighs walls by their Euler characteristic, walls with matching sides fuse with
the quotient of their weights as the factor, and a wall of weight one is invisible.

## Main results

* `FurtherNotions.RTDefect.isWallFusion_eulerTheory`, `FurtherNotions.RTDefect.isInvisibleWall_eulerTheory`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex

variable {k : Type v} [Field k] {D : DefectData.{u} 3} {wt : (Σ i, D.Label i) → kˣ}
  {x y z : D.Label 2} {r q r' : D.Label 3}

/-- The value of a bordism that is equivalent to another one. -/
theorem eulerValue_eq {S T : DefectSurface D} (M : DefectCobordism S T)
    {P : DefectBordism S.shape T.shape} (e : M.shape.Equivalent P) :
    eulerValue wt M = weight wt P.complex / weight wt T.shape.complex := by
  rw [eulerValue, weight_eq_of_isoRelEnds wt M P.hasEnds e]
  rfl

/-- Replacing a slab multiplies the value by a power of the quotient of the weights. -/
theorem weight_of_isSlabReplacement (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) {S T : DefectSurface D}
    {M M' : DefectCobordism S T} {χ : ℤ} (h : IsSlabReplacement M.shape M'.shape x y z r q χ r') :
    eulerValue wt M' = (wt ⟨2, z⟩ / (wt ⟨2, x⟩ * wt ⟨2, y⟩)) ^ χ * eulerValue wt M := by
  classical
  obtain ⟨P, P', F₀, F₁, G, up, e, e', h₀, h₁, -, hχ, hdis, ⟨hup, hF⟩, -, hq, -, -, -, -, hl, -⟩ :=
    h
  have hG₀ : Disjoint F₀ G := Finset.disjoint_left.2 fun s hs hs' => by
    simpa [h₀.2.1 s hs] using hq s hs'
  have hG₁ : Disjoint F₁ G := Finset.disjoint_left.2 fun s hs hs' => by
    simpa [h₁.2.1 s hs] using hq s hs'
  have hχ' : ∑ s ∈ F₁, (-1 : ℤ) ^ (s.card + 1) = χ := by
    have hsub : ∀ s ∈ F₀, (s : Set ℕ) ⊆ {v | {v} ∈ F₀} := fun s hs v hv =>
      h₀.2.2.1 s hs {v} (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    rw [hF, hχ, wallEulerChar, Finset.sum_image fun s hs t ht hst => Finset.coe_injective
      ((hup.image_eq_image_iff (hsub s hs) (hsub t ht)).1 (by
        rw [← Finset.coe_image, ← Finset.coe_image, hst]))]
    exact Finset.sum_congr rfl fun s hs => by rw [Finset.card_image_of_injOn (hup.mono (hsub s hs))]
  have hw := weight_relabel wt (P := P.complex) (P' := P'.complex) (F := F₀ ∪ (F₁ ∪ G))
    (fun s hs => by
      simp only [Finset.mem_union, not_or] at hs
      rw [hl, if_neg hs.1, if_neg (by simpa using ⟨hs.2.2, hs.2.1⟩)])
    (fun s hs => by
      rcases Finset.mem_union.1 hs with hs | hs
      · rw [mem_faces, h₀.2.1 s hs]; rfl
      rcases Finset.mem_union.1 hs with hs | hs
      · rw [mem_faces, h₁.2.1 s hs]; rfl
      · rw [mem_faces, hq s hs]; rfl)
    (fun s hs => by
      rw [mem_faces, hl]
      split_ifs with h0 h1
      exacts [rfl, rfl, absurd (Finset.union_comm F₁ G ▸
        (Finset.mem_union.1 hs).resolve_left h0) h1])
  have h1 : ∏ s ∈ F₀ ∪ (F₁ ∪ G), faceWeight wt (P.complex.label s) s.card =
      wt ⟨2, x⟩ ^ χ * wt ⟨2, y⟩ ^ χ := by
    rw [Finset.prod_union (Finset.disjoint_union_right.2 ⟨hdis, hG₀⟩), Finset.prod_union hG₁,
      Finset.prod_congr rfl fun s hs => by rw [h₀.2.1 s hs],
      Finset.prod_congr (s₁ := F₁) rfl fun s hs => by rw [h₁.2.1 s hs],
      Finset.prod_congr (s₁ := G) rfl fun s hs => by rw [hq s hs],
      prod_faceWeight, prod_faceWeight, prod_faceWeight, hwt, one_zpow, mul_one, hχ', hχ]
    rfl
  have h2 : ∏ s ∈ F₀ ∪ (F₁ ∪ G), faceWeight wt (P'.complex.label s) s.card = wt ⟨2, z⟩ ^ χ := by
    rw [Finset.prod_union (Finset.disjoint_union_right.2 ⟨hdis, hG₀⟩),
      Finset.prod_congr rfl fun s hs => by rw [hl, if_pos hs],
      Finset.prod_congr (s₁ := F₁ ∪ G) rfl fun s hs => by
        rw [hl, if_neg (Finset.disjoint_right.1 (Finset.disjoint_union_right.2 ⟨hdis, hG₀⟩) hs),
          if_pos (Finset.union_comm F₁ G ▸ hs)],
      prod_faceWeight, prod_faceWeight, hwt, one_zpow, mul_one, hχ]
    rfl
  rw [h1, h2] at hw
  rw [eulerValue_eq M e, eulerValue_eq M' e', div_zpow, mul_zpow, ← mul_div_assoc,
    eq_div_iff_mul_eq'.2 hw, mul_comm (weight wt P.complex), div_mul_eq_mul_div]

/-- In the Euler theory all walls with the right sides fuse, and the factor is the quotient of their
weights. -/
theorem isWallFusion_eulerTheory (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) (hx : LeadsBetween x r q)
    (hy : LeadsBetween y q r') (hz : LeadsBetween z r r') :
    IsWallFusion (eulerTheory wt) r x y z q
      ((wt ⟨2, z⟩ / (wt ⟨2, x⟩ * wt ⟨2, y⟩) : kˣ) : k) r' := by
  refine ⟨⟨⟨hx, hy, hz⟩, Units.ne_zero _⟩, fun S T M M' χ h _ => ?_⟩
  have h' := congrArg Units.val (weight_of_isSlabReplacement hwt h)
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at h'
  exact (congrArg (fun a : k => a • 𝟙 (𝟙_ (ModuleCat.{v} k))) h').trans (mul_smul _ _ _)

/-- Deleting walls of weight one keeps the value. -/
theorem isInvisibleWall_eulerTheory (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) (hx : LeadsBetween x r r)
    (h1 : wt ⟨2, x⟩ = 1) : IsInvisibleWall (eulerTheory wt) r x := by
  refine ⟨hx, fun S T M M' h _ => ?_⟩
  obtain ⟨P, P', F, e, e', hF, -, -, -, hl, -⟩ := h
  change (eulerValue wt M : k) • 𝟙 (𝟙_ (ModuleCat.{v} k)) = (eulerValue wt M' : k) • 𝟙 _
  have hw := weight_relabel wt (P := P.complex) (P' := P'.complex) (F := F)
    (fun s hs => by rw [hl, if_neg hs]) (fun s hs => by rw [mem_faces, hF.2.1 s hs]; rfl)
    (fun s hs => by rw [mem_faces, hl, if_pos hs]; rfl)
  have h2 : ∀ {Q : DefectBordism S.shape T.shape} {u : Σ i, D.Label i}, wt u = 1 →
      (∀ s ∈ F, Q.complex.label s = some u) →
        ∏ s ∈ F, faceWeight wt (Q.complex.label s) s.card = 1 :=
    fun hu h => by
      rw [Finset.prod_congr rfl fun s hs => by rw [h s hs], prod_faceWeight, hu, one_zpow]
  rw [h2 h1 hF.2.1, h2 (hwt r) fun s hs => by rw [hl, if_pos hs], mul_one, mul_one] at hw
  rw [eulerValue_eq M e, eulerValue_eq M' e', hw]

end FurtherNotions.RTDefect

end
