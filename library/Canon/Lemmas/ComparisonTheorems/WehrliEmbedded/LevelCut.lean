/-
Cutting a surface of a local theory at several levels of a window.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RemoveSpheres

/-!
# Cutting at several levels

In a window let a surface of a local theory be compact, and near finitely many levels the product
with disjoint circles.  All these circles may be cut.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_mem_of_isTame`: the circles at the levels may be cut.
-/

open Set Function FurtherNotions Jordan
open FurtherNotions.AnnularCobordism hiding IsProductNear AgreeBelow exists_discWindow

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V}

/-- **Cutting at several levels.**  In the window `b` let the surface `W` have a tame height, and
let it be near each level of `A` the product with disjoint circles.  Its class lies in each subgroup
that contains the classes of the surfaces with a tame height which agree with `W` off the window and
have no points on these levels. -/
theorem cls_mem_of_isTame (H : AddSubgroup V) {b : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow Ω b)
    (A : Finset ℝ) {η : ℝ} {E : Set (ℂ × ℝ)} (hA : ∀ a ∈ A, ∀ a' ∈ A, a < a' → a ≤ a' - η) (W : S)
    (hS : ∀ U : S, L.AgreeOff b W U → IsTame A η E (b ⁻¹' L.carrier U) →
      (∀ q, b q ∈ L.carrier U → q.2 ∉ A) → L.cls U ∈ H)
    (hW : IsTame A η E (b ⁻¹' L.carrier W)) {𝒞 : ℝ → Set (Set ℂ)} (hf : ∀ a ∈ A, (𝒞 a).Finite)
    (hd : ∀ a ∈ A, (𝒞 a).PairwiseDisjoint id) (h : ∀ a ∈ A, ∀ K ∈ 𝒞 a, IsSmoothCircle K) {δ : ℝ}
    (hδ : 0 < δ) (hδη : 2 * δ ≤ η)
    (hprod : ∀ a ∈ A, L.IsProductNear (fun q => b (q.1, a + q.2)) (⋃₀ 𝒞 a) δ W) : L.cls W ∈ H := by
  classical
  induction hn : ∑ a ∈ A, (𝒞 a).ncard generalizing 𝒞 W δ with
  | zero =>
    refine hS W ⟨rfl, rfl⟩ hW fun q hq hqA => ?_
    have h1 := (hprod q.2 hqA q.1 0 (by simpa using hδ)).1
    rw [(ncard_eq_zero (hf _ hqA)).1 (Finset.sum_eq_zero_iff.1 hn _ hqA)] at h1
    simp [hq] at h1
  | succ n ih =>
    obtain ⟨a, ha, han⟩ : ∃ a ∈ A, (𝒞 a).ncard ≠ 0 := by
      by_contra! h0
      rw [Finset.sum_eq_zero h0] at hn
      exact absurd hn (by simp)
    obtain ⟨K, hK, hKd⟩ := exists_innermost (hf a ha) (nonempty_of_ncard_ne_zero han) (hd a ha)
      (h a ha)
    have hcl : IsClosed (⋃₀ (𝒞 a \ {K})) := (isCurveAt_sUnion (hf a ha).sdiff
      ((hd a ha).subset sdiff_subset) fun L hL => h a ha L hL.1).1.isClosed
    have hU : ⋃₀ 𝒞 a = ⋃₀ (𝒞 a \ {K}) ∪ K := by
      rw [union_comm _ K, ← sUnion_insert K, insert_sdiff_singleton, insert_eq_of_mem hK]
    have hWa := hprod a ha
    rw [hU] at hWa
    have hba : IsWindow Ω fun q => b (q.1, a + q.2) := hb.precomp (isWindow_shift a)
    obtain ⟨φ, hf', -, -, hδ', hδδ, hfW⟩ :=
      L.exists_discWindow hba hcl (h a ha K hK) hKd hδ
    obtain ⟨hneck, hcut⟩ := hfW W hWa
    -- the window in the coordinates of `b`
    set g : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, a + δ / 2 * Real.arctan q.2)
    have hbg : neckWindow (fun q => b (q.1, a + q.2)) φ δ = b ∘ g := rfl
    rw [hbg] at hf' hneck hcut
    have hg : Topology.IsOpenEmbedding g := .of_comp g hb.isOpenEmbedding hf'.isOpenEmbedding
    have hgt : ∀ q, |(g q).2 - a| < δ := fun q => by
      rw [show (g q).2 - a = δ / 2 * Real.arctan q.2 from add_sub_cancel_left _ _]
      exact abs_mul_arctan_lt hδ q.2
    -- the circles that are left
    have hup : ∀ a', update 𝒞 a (𝒞 a \ {K}) a' ⊆ 𝒞 a' := fun a' => by
      rcases eq_or_ne a' a with rfl | hne
      · rw [update_self]
        exact sdiff_subset
      · rw [update_of_ne hne]
    have hsum : ∑ x ∈ A, (update 𝒞 a (𝒞 a \ {K}) x).ncard = n := by
      rw [← Finset.add_sum_erase _ _ ha] at hn ⊢
      rw [update_self, ncard_sdiff_singleton_of_mem hK, Finset.sum_congr rfl fun x hx => by
        rw [update_of_ne (Finset.ne_of_mem_erase hx)]]
      omega
    have key : ∀ (U : S) (p : ℂ × ℝ), 1 / 8 < |p.2| → L.LooksLike (b ∘ g) caps {p} U →
        L.AgreeOff (b ∘ g) W U → L.cls U ∈ H := fun U p hp hU hWU => by
      have hWUb : L.AgreeOff b W U := hWU.mono (range_comp_subset_range g b)
      have hoff : ∀ q ∉ range g, (b q ∈ L.carrier W ↔ b q ∈ L.carrier U) ∧
          (b q ∈ L.dots W ↔ b q ∈ L.dots U) := fun q hq =>
        hWU.mem_iff fun ⟨r, hr⟩ => hq ⟨r, hb.injective hr⟩
      refine ih U (fun U' hU' => hS U' (hWUb.trans hU')) ?_
        (fun a' ha' => (hf a' ha').subset (hup a')) (fun a' ha' => (hd a' ha').subset (hup a'))
        (fun a' ha' L hL => h a' ha' L (hup a' hL)) hδ' (by linarith) (fun a' ha' => ?_) hsum
      · refine hW.cut ((L.isClosed U).preimage hb.contDiff.continuous) hg (fun p q => ?_) hneck.1
          hU.1 (Set.ext fun q => and_congr_left fun hq => (hoff q hq).1) ha ?_
        · show a + δ / 2 * Real.arctan p.2 < a + δ / 2 * Real.arctan q.2 ↔ _
          rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (half_pos hδ),
            Real.arctan_strictMono.lt_iff_lt]
        · have h1 := abs_lt.1 (hgt (0, -1 / 4))
          refine ⟨by linarith, add_lt_of_neg_right a (mul_neg_of_pos_of_neg (half_pos hδ) ?_)⟩
          rw [← Real.arctan_zero]
          exact Real.arctan_strictMono (by norm_num)
      · rcases eq_or_ne a' a with rfl | hne
        · rw [update_self]
          exact hcut U p hp hU hWU
        · rw [update_of_ne hne]
          intro x s hs
          have h1 : (x, a' + s) ∉ range g := fun ⟨q, hq⟩ => by
            have h2 := abs_lt.1 (hgt q)
            have h3 := abs_lt.1 hs
            rw [hq] at h2
            rcases lt_or_gt_of_ne hne with h4 | h4
            · linarith [hA a' ha' a ha h4, h2.1, h3.2]
            · linarith [hA a ha a' ha' h4, h2.2, h3.1]
          have h2 := hprod a' ha' x s (hs.trans hδδ)
          exact ⟨(hoff _ h1).1.symm.trans h2.1, fun h3 => h2.2 ((hoff _ h1).2.2 h3)⟩
    obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, h12⟩ := L.exists_neckCut W hf' hneck capCentre_mem.1
      (by norm_num) capCentre_mem.2 (by norm_num)
    rw [h12]
    exact H.add_mem (key W₁ _ (by norm_num) h₁ a₁) (key W₂ _ (by norm_num) h₂ a₂)

end ComparisonTheorems.WehrliEmbedded.LocalTheory
