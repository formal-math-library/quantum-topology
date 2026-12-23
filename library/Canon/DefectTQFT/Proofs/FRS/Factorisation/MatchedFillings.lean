/-
Connecting manifolds of a sheet and of sheets cut from it along a circle with matched collars.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Adapted
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Retraction

/-!
# Matched connecting manifolds

For collars of a world sheet and of finitely many sheets cut from it along a circle which
correspond through the rests, connecting manifolds of their doubles may be chosen, one for the
sheet, whose outgoing collars correspond through the rests: all push along the collars at one
speed and up to one depth.  Over the caps, and over given interior points, the collar lines stand
vertically.

## Main results

* `DefectTQFT.FRS.exists_matched_family`: the connecting manifolds.
-/

open CategoryTheory Set Filter DGGPR Manifold
open scoped Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **Matched connecting manifolds of a sheet and of finitely many cut sheets.**  Their collars
are adapted to `c` and `c'` with one speed and one depth, stand vertically over the closed caps and
over the points of `K`, and correspond through the rests at points which correspond. -/
theorem exists_matched_family {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} (hf : IsCircleCollar X f r)
    (D : Double X) {ι : Type} [Finite ι] {i j i' j' : ι → C}
    {φ : ∀ m, bulkFields k A (i m) (j m)} {φ' : ∀ m, bulkFields k A (i' m) (j' m)}
    (Y : ∀ m, CircleCut X f r (i m) (j m) (i' m) (j' m) (φ m) (φ' m))
    (D' : ∀ m, Double (Y m).sheet) (c : BoundaryCollar X.carrier)
    (c' : ∀ m, BoundaryCollar (Y m).sheet.carrier)
    (β : ∀ m, (c' m).base.carrier ≃ c.base.carrier)
    (hcc : ∀ m s x, halfLineCoord s ≤ 1 →
      c.map (s, β m x) ∉ f '' equator ∧ (c' m).map (s, x) = (Y m).rest (c.map (s, β m x)))
    {K : Set X.carrier} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X.carrier) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ)
      (W' : ∀ m, BordismB (DecoratedSurface.empty (C := C)).surface (D' m).surface.surface)
      (e' : ∀ m, (W' m).carrier → (Y m).sheet.carrier × ℝ) (ρ δ : ℝ),
      D.IsConnectingManifold W e ∧ IsAdaptedTo D W e c ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ z, (D.incl z).1 ∈ K →
        e (W.outCollar (halfLineMk σ, z)) = ((D.incl z).1, (1 - σ) * (D.incl z).2)) ∧
      ∀ m, (D' m).IsConnectingManifold (W' m) (e' m) ∧
      IsAdaptedTo (D' m) (W' m) (e' m) (c' m) ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ y, ((∃ b, ∃ p ∈ hemisphere b, ((D' m).incl y).1 = (Y m).cap b p) ∨
          ∃ x ∈ K, x ∉ f '' equator ∧ ((D' m).incl y).1 = (Y m).rest x) →
        e' m ((W' m).outCollar (halfLineMk σ, y)) =
          (((D' m).incl y).1, (1 - σ) * ((D' m).incl y).2)) ∧
      ∀ σ ∈ Icc 0 δ, ∀ y z, (D.incl z).1 ∉ f '' equator →
        ((D' m).incl y).1 = (Y m).rest (D.incl z).1 → ((D' m).incl y).2 = (D.incl z).2 →
        (e (W.outCollar (halfLineMk σ, z))).1 ∉ f '' equator ∧
          e' m ((W' m).outCollar (halfLineMk σ, y)) =
            ((Y m).rest (e (W.outCollar (halfLineMk σ, z))).1,
              (e (W.outCollar (halfLineMk σ, z))).2) := by
  -- one depth for all pushes
  obtain ⟨δX, hδX, havX⟩ := c.exists_depth_avoid (hK.union (finite_range X.bulkPt).isClosed)
    (union_subset hKi (range_subset_iff.2 X.bulkPt_interior))
  choose δY hδY havY using fun m => (c' m).exists_depth_avoid
    (finite_range (Y m).sheet.bulkPt).isClosed (range_subset_iff.2 (Y m).sheet.bulkPt_interior)
  obtain ⟨a, ⟨ha0, ha⟩, haY'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT
    (lt_min hδX one_half_pos))).and (eventually_all.2 fun m =>
      eventually_mem_set.2 (Ioc_mem_nhdsGT (hδY m)))).exists
  have haX : a ≤ δX := ha.trans (min_le_left _ _)
  have haY : ∀ m, a ≤ δY m := fun m => (haY' m).2
  have ha1 : a ≤ 1 / 2 := ha.trans (min_le_right _ _)
  obtain ⟨Ψ, hΨ, hΨ0, hcl, hout, hmap, hline, hrate⟩ := c.exists_linePush ha0
  choose Ψ' hΨ' hΨ0' hcl' hout' hmap' hline' hrate' using fun m => (c' m).exists_linePush ha0
  have hoff : ∀ x ∈ K ∪ range X.bulkPt, x ∉ c.map '' {q | halfLineCoord q.1 ≤ a} :=
    fun x hx ⟨q, hq, e⟩ => havX q (hq.trans haX) (e ▸ hx)
  have hfix : ∀ x ∈ range X.bulkPt, ∀ᶠ y in 𝓝 x, ∀ s, Ψ (s, y) = y := fun x hx => by
    filter_upwards [hcl.isOpen_compl.mem_nhds (hoff x (Or.inr hx))] with y hy s
    exact hout s y hy
  have hfix' : ∀ m, ∀ x ∈ range (Y m).sheet.bulkPt, ∀ᶠ y in 𝓝 x, ∀ s, Ψ' m (s, y) = y :=
    fun m x hx => by
    have hx' : x ∉ (c' m).map '' {q | halfLineCoord q.1 ≤ a} :=
      fun ⟨q, hq, e⟩ => havY m q (hq.trans (haY m)) (e ▸ hx)
    filter_upwards [(hcl' m).isOpen_compl.mem_nhds hx'] with y hy s
    exact hout' m s y hy
  -- one speed
  obtain ⟨ρ₁, hρ₁, h₁⟩ :=
    exists_isAdaptedTo_of_push D c hΨ hΨ0 hfix hline (hrate _ D.isBoundaryDefining)
  choose ρ₂ hρ₂ h₂ using fun m => exists_isAdaptedTo_of_push (D' m) (c' m) (hΨ' m) (hΨ0' m)
    (hfix' m) (hline' m) (hrate' m _ (D' m).isBoundaryDefining)
  obtain ⟨ρ, hρ₁', hρ₂'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hρ₁)).and
    (eventually_all.2 fun m => eventually_mem_set.2 (Ioc_mem_nhdsGT (hρ₂ m)))).exists
  have hρ : 0 < ρ := hρ₁'.1
  obtain ⟨W, e, hD, δ₁, hδ₁, hform, had⟩ := h₁ ρ hρ₁'
  choose W' e' hD' δ₂ hδ₂ hform' had' using fun m => h₂ m ρ (hρ₂' m)
  obtain ⟨δ, ⟨hδ, hδle⟩, hδY'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT
    (lt_min hδ₁ (show (0 : ℝ) < 1 / (2 * ρ) by positivity)))).and (eventually_all.2 fun m =>
      eventually_mem_set.2 (Ioc_mem_nhdsGT (hδ₂ m)))).exists
  have hδ₁' : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
  refine ⟨W, e, W', e', ρ, δ, hD, had δ ⟨hδ, hδ₁'⟩, fun σ hσ z hz => ?_,
    fun m => ⟨hD' m, had' m δ (hδY' m), fun σ hσ y hy => ?_, fun σ hσ y z hz hπ ht => ?_⟩⟩
  · rw [hform σ ⟨hσ.1, hσ.2.trans hδ₁'⟩, hout _ _ (hoff _ (Or.inl hz))]
  all_goals
    have hδ₂' : δ ≤ δ₂ m := (hδY' m).2
    have hXout : ∀ x, x ∉ c.map '' {q | halfLineCoord q.1 ≤ a} → x ∉ f '' equator →
        (Y m).rest x ∉ (c' m).map '' {q | halfLineCoord q.1 ≤ a} :=
      fun x hx hxZ ⟨⟨s, p⟩, hs, e⟩ => by
        obtain ⟨h1, h2⟩ := hcc m s p (le_trans hs (ha1.trans (by norm_num)))
        exact hx ⟨(s, β m p), hs, (Y m).rest_injOn h1 hxZ (h2.symm.trans e)⟩
  · rw [hform' m σ ⟨hσ.1, hσ.2.trans hδ₂'⟩, hout']
    rcases hy with ⟨b, p, hp, h⟩ | ⟨x, hxK, hxZ, h⟩
    · rintro ⟨⟨s, p'⟩, hs, e⟩
      obtain ⟨h1, h2⟩ := hcc m s p' (le_trans hs (ha1.trans (by norm_num)))
      exact (Y m).rest_ne_cap hf h1 hp (h2.symm.trans (e.trans h))
    · exact h ▸ hXout x (hoff x (Or.inl hxK)) hxZ
  rw [hform σ ⟨hσ.1, hσ.2.trans hδ₁'⟩, hform' m σ ⟨hσ.1, hσ.2.trans hδ₂'⟩, ht, hπ]
  by_cases hx : (D.incl z).1 ∈ c.map '' {q | halfLineCoord q.1 ≤ a}
  · obtain ⟨⟨s, p⟩, hs, e⟩ := hx
    obtain ⟨p, rfl⟩ := (β m).surjective p
    obtain ⟨-, h2⟩ := hcc m s p (le_trans hs (ha1.trans (by norm_num)))
    rw [← e, ← h2, hmap, hmap']
    have hu : halfLineCoord (halfLineMk (ρ * σ)) ≤ 1 / 2 := by
      rw [halfLineCoord_mk_of_nonneg (mul_nonneg hρ.le hσ.1)]
      calc ρ * σ ≤ ρ * (1 / (2 * ρ)) :=
            mul_le_mul_of_nonneg_left (hσ.2.trans (hδle.trans (min_le_right _ _))) hρ.le
        _ = 1 / 2 := by field_simp
    have hdepth : halfLineCoord (halfLineMk (halfLineCoord s +
        halfLineCoord (halfLineMk (ρ * σ)) * pushCutoff a (halfLineCoord s))) ≤ 1 := by
      have hp := mul_le_of_le_one_right (halfLineCoord_nonneg (halfLineMk (ρ * σ)))
        (pushCutoff_le_one a (halfLineCoord s))
      rw [halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _)
        (mul_nonneg (halfLineCoord_nonneg _) (pushCutoff_nonneg _ _)))]
      linarith [show halfLineCoord s ≤ a from hs]
    obtain ⟨h3, h4⟩ := hcc m _ p hdepth
    exact ⟨h3, Prod.ext h4 rfl⟩
  · rw [hout _ _ hx, hout' m _ _ (hXout _ hx hz)]
    exact ⟨hz, rfl⟩

end DefectTQFT.FRS

end
