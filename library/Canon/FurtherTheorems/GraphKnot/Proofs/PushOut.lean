/-
Pushing the complement of the cores of disjoint solid tori off the solid tori.
-/
import Canon.Lemmas.Knot.OpenTube

/-!
# Pushing off the cores, with support in the tubes

The complement of the cores of finitely many disjoint open solid tori is carried onto the complement
of the closed unit solid tori, by a homeomorphism that rests outside the open ones.

## Main results

* `FurtherTheorems.GraphKnot.exists_homeomorph_compl_cores`
-/

noncomputable section

open Set Topology Metric Function
open Knot.Tube (radial)

namespace FurtherTheorems.GraphKnot

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Let `F` be an open embedding of `S × ℂ`, with `S` compact.  The complement of `S × {0}` is
carried onto the complement of the closed unit discs by a homeomorphism that rests outside the
image of `F`. -/
theorem exists_homeomorph_compl_zero {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {F : S × ℂ → M} (hF : IsOpenEmbedding F) :
    ∃ Φ : ↥(F '' {p | p.2 = 0})ᶜ ≃ₜ ↥(F '' {p | ‖p.2‖ ≤ 1})ᶜ,
      ∀ x : ↥(F '' {p | p.2 = 0})ᶜ, (x : M) ∉ range F → (Φ x : M) = x := by
  let push : (ℝ → ℝ) → M → M := fun ρ => extend F (fun q => F (q.1, radial ρ q.2)) id
  have happ : ∀ ρ q, push ρ (F q) = F (q.1, radial ρ q.2) := fun ρ q =>
    hF.injective.extend_apply _ _ q
  have hid : ∀ ρ x, x ∉ range F → push ρ x = x := fun ρ x hx => extend_apply' _ _ _ hx
  have hcont : ∀ {ρ : ℝ → ℝ}, Continuous ρ → (∀ r : ℝ, 2 ≤ r → ρ r = r) → ∀ x : M,
      x ∉ F '' {p | p.2 = 0} → ContinuousAt (push ρ) x := by
    intro ρ hρ hρ2 x hx
    by_cases h : x ∈ range F
    · obtain ⟨q, rfl⟩ := h
      refine hF.continuousAt_iff.1 ?_
      rw [show push ρ ∘ F = fun q => F (q.1, radial ρ q.2) from funext (happ ρ)]
      exact hF.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((Knot.Tube.continuousAt_radial hρ fun h0 => hx ⟨q, h0, rfl⟩).comp continuousAt_snd))
    · have hcl : IsClosed (F '' (univ ×ˢ closedBall (0 : ℂ) 2)) :=
        ((isCompact_univ.prod (isCompact_closedBall 0 2)).image hF.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')] with y hy
      by_cases hy' : y ∈ range F
      · obtain ⟨q, rfl⟩ := hy'
        rw [happ, Knot.Tube.radial_of_eq (hρ2 _ (not_lt.1 fun hq =>
          hy ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 hq.le⟩, rfl⟩))]
        rfl
      · exact (hid ρ y hy').symm
  -- the profiles of the pushes outwards and inwards
  let ρ : ℝ → ℝ := fun r => max r (1 + r / 2)
  let σ : ℝ → ℝ := fun s => min s (2 * (s - 1))
  have hρc : Continuous ρ := by fun_prop
  have hσc : Continuous σ := by fun_prop
  have hρ1 : ∀ r : ℝ, 0 < r → 1 < ρ r := fun r hr => lt_max_of_lt_right (by linarith)
  have hσ1 : ∀ s : ℝ, 1 < s → 0 < σ s := fun s hs => lt_min (by linarith) (by linarith)
  have hσρ : ∀ r : ℝ, 0 < r → σ (ρ r) = r := fun r hr => by
    rcases le_total 2 r with h | h
    · simp only [ρ, σ]
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · simp only [ρ, σ]
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
  have hρσ : ∀ s : ℝ, 1 < s → ρ (σ s) = s := fun s hs => by
    rcases le_total 2 s with h | h
    · simp only [ρ, σ]
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · simp only [ρ, σ]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have hout : ∀ x ∈ (F '' {p | p.2 = 0})ᶜ,
      push ρ x ∈ (F '' {p | ‖p.2‖ ≤ 1})ᶜ ∧ push σ (push ρ x) = x := by
    intro x hx
    by_cases h : x ∈ range F
    · obtain ⟨q, rfl⟩ := h
      have hw : q.2 ≠ 0 := fun h0 => hx ⟨q, h0, rfl⟩
      have hw' : 0 < ‖q.2‖ := norm_pos_iff.2 hw
      rw [happ, happ, Knot.Tube.radial_radial hw (zero_lt_one.trans (hρ1 _ hw')), hσρ _ hw',
        div_self hw'.ne', one_smul]
      refine ⟨?_, rfl⟩
      rintro ⟨p, hp, hpq⟩
      have hp' : ‖p.2‖ ≤ 1 := hp
      rw [hF.injective hpq, Knot.Tube.norm_radial hw (zero_le_one.trans (hρ1 _ hw').le)] at hp'
      exact absurd (hρ1 _ hw') (not_lt.2 hp')
    · rw [hid _ _ h, hid _ _ h]
      exact ⟨fun h' => h (image_subset_range _ _ h'), rfl⟩
  have hin : ∀ x ∈ (F '' {p | ‖p.2‖ ≤ 1})ᶜ,
      push σ x ∈ (F '' {p | p.2 = 0})ᶜ ∧ push ρ (push σ x) = x := by
    intro x hx
    by_cases h : x ∈ range F
    · obtain ⟨q, rfl⟩ := h
      have hw1 : 1 < ‖q.2‖ := not_le.1 fun h0 => hx ⟨q, h0, rfl⟩
      have hw' : 0 < ‖q.2‖ := zero_lt_one.trans hw1
      have hw : q.2 ≠ 0 := norm_pos_iff.1 hw'
      rw [happ, happ, Knot.Tube.radial_radial hw (hσ1 _ hw1), hρσ _ hw1, div_self hw'.ne', one_smul]
      refine ⟨?_, rfl⟩
      rintro ⟨p, hp, hpq⟩
      have hp' : p.2 = 0 := hp
      rw [hF.injective hpq, ← norm_eq_zero, Knot.Tube.norm_radial hw (hσ1 _ hw1).le] at hp'
      exact (hσ1 _ hw1).ne' hp'
    · rw [hid _ _ h, hid _ _ h]
      exact ⟨fun h' => h (image_subset_range _ _ h'), rfl⟩
  have hsub : ∀ x ∈ (F '' {p | ‖p.2‖ ≤ 1})ᶜ, x ∉ F '' {p | p.2 = 0} := fun x hx ⟨p, hp, hpx⟩ =>
    hx ⟨p, (norm_eq_zero.2 hp).le.trans zero_le_one, hpx⟩
  refine ⟨{
    toFun := fun x => ⟨push ρ x, (hout x x.2).1⟩
    invFun := fun x => ⟨push σ x, (hin x x.2).1⟩
    left_inv := fun x => Subtype.ext (hout x x.2).2
    right_inv := fun x => Subtype.ext (hin x x.2).2
    continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcont hρc (fun r hr => max_eq_left (by linarith)) x.1 x.2).comp
        continuous_subtype_val.continuousAt) _
    continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcont hσc (fun r hr => min_eq_left (by linarith)) x.1 (hsub x.1 x.2)).comp
        continuous_subtype_val.continuousAt) _ }, fun x hx => hid ρ x hx⟩

/-- The complement of the cores of finitely many disjoint open solid tori is carried onto the
complement of the closed unit solid tori by a homeomorphism that rests outside the open ones. -/
theorem exists_homeomorph_compl_cores {κ : Type*} [Finite κ] {σ : κ → Circle × ℂ → M}
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hd : Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) :
    ∃ Φ : ↥(⋃ i, range fun z => σ i (z, 0))ᶜ ≃ₜ ↥(⋃ i, σ i '' {p | ‖p.2‖ ≤ 1})ᶜ,
      ∀ x : ↥(⋃ i, range fun z => σ i (z, 0))ᶜ, (x : M) ∉ ⋃ i, range (σ i) → (Φ x : M) = x := by
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  let G : κ × (Circle × ℂ) → M := fun p => σ p.1 p.2
  have hG : IsOpenEmbedding G := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hσ i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hσ i).isOpenMap)
    rintro ⟨i, p⟩ ⟨k, q⟩ h
    have h' : σ i p = σ k q := h
    obtain rfl : i = k := by_contra fun hik =>
      disjoint_left.1 (hd hik) (mem_range_self p) (h' ▸ mem_range_self q)
    rw [(hσ i).injective h']
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_zero
    (hG.comp (Homeomorph.prodAssoc κ Circle ℂ).isOpenEmbedding)
  have h0 : (G ∘ Homeomorph.prodAssoc κ Circle ℂ) '' {p | p.2 = 0} =
      ⋃ i, range fun z => σ i (z, 0) := by
    ext x
    simp [G, Homeomorph.prodAssoc]
  have h1 : (G ∘ Homeomorph.prodAssoc κ Circle ℂ) '' {p | ‖p.2‖ ≤ 1} =
      ⋃ i, σ i '' {p | ‖p.2‖ ≤ 1} := by
    ext x
    simp [G, Homeomorph.prodAssoc]
  refine ⟨((Homeomorph.setCongr (congrArg compl h0.symm)).trans Φ).trans
    (Homeomorph.setCongr (congrArg compl h1)), fun x hx => hΦ _ fun ⟨p, hp⟩ => hx ?_⟩
  exact mem_iUnion.2 ⟨p.1.1, (p.1.2, p.2), hp⟩

end FurtherTheorems.GraphKnot
