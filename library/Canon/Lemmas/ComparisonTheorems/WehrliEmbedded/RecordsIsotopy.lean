/-
Isotopic surfaces in the cylinder have the same record.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfacePieces

/-!
# The records of isotopic surfaces

A homeomorphism of the solid cylinder that fixes its boundary respects the components of a surface,
with their genera and dots.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Records.of_isotopic`: isotopic surfaces have the same record.
-/

open Set Metric Topology BarNatan BarNatan.CylinderCobordism FurtherNotions

namespace ComparisonTheorems.WehrliEmbedded

/-- A point of the solid cylinder that is not inside lies on the boundary. -/
theorem mem_boundary_of_notMem {q : ℂ × ℝ} (hq : q ∈ solidCylinder)
    (h : q ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) : ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
  have h1 := EmbeddedCob3.mem_solidCylinder'.1 hq
  by_contra h'
  simp only [not_or] at h'
  exact h ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h1.1 h'.1), lt_of_le_of_ne' h1.2.1 h'.2.1,
    lt_of_le_of_ne h1.2.2 h'.2.2⟩

/-- The boundary of the solid cylinder consists of the side wall and the two discs. -/
theorem mem_boundary_of_mem_frontier {q : ℂ × ℝ} (hq : q ∈ frontier solidCylinder) :
    ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
  rw [isCompact_solidCylinder.isClosed.frontier_eq, interior_solidCylinder] at hq
  exact mem_boundary_of_notMem hq.1 hq.2

/-- A homeomorphism of the solid cylinder that fixes its boundary extends to the whole space, by the
identity. -/
theorem exists_homeomorph_eqOn {f : ℂ × ℝ → ℂ × ℝ} (hc : ContinuousOn f solidCylinder)
    (hb : BijOn f solidCylinder solidCylinder)
    (hf : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → f q = q) :
    ∃ Φ : ℂ × ℝ ≃ₜ ℂ × ℝ, EqOn Φ f solidCylinder ∧ EqOn Φ id solidCylinderᶜ := by
  classical
  have key : ∀ {g : ℂ × ℝ → ℂ × ℝ}, ContinuousOn g solidCylinder →
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → g q = q) →
      Continuous (solidCylinder.piecewise g id) := fun {g} hg hg' => by
    refine continuous_piecewise (fun q hq => hg' q ?_ (mem_boundary_of_mem_frontier hq)) ?_
      continuousOn_id
    · exact isCompact_solidCylinder.isClosed.frontier_subset hq
    · rwa [isCompact_solidCylinder.isClosed.closure_eq]
  set g := Function.invFunOn f solidCylinder
  have hinv : InvOn g f solidCylinder solidCylinder := hb.invOn_invFunOn
  have hg : MapsTo g solidCylinder solidCylinder := hb.surjOn.mapsTo_invFunOn
  have hgc : ContinuousOn g solidCylinder := by
    have := Jordan.continuousOn_invFunOn isCompact_solidCylinder hc hb.injOn
    rwa [hb.image_eq] at this
  refine ⟨{ toFun := solidCylinder.piecewise f id
            invFun := solidCylinder.piecewise g id
            left_inv := fun q => ?_
            right_inv := fun q => ?_
            continuous_toFun := key hc hf
            continuous_invFun := key hgc fun q hq h => ?_ },
    piecewise_eqOn _ _ _, piecewise_eqOn_compl _ _ _⟩
  · by_cases hq : q ∈ solidCylinder
    · rw [piecewise_eq_of_mem _ _ _ hq, piecewise_eq_of_mem _ _ _ (hb.mapsTo hq), hinv.1 hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, id, piecewise_eq_of_notMem _ _ _ hq, id]
  · by_cases hq : q ∈ solidCylinder
    · rw [piecewise_eq_of_mem _ _ _ hq, piecewise_eq_of_mem _ _ _ (hg hq), hinv.2 hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, id, piecewise_eq_of_notMem _ _ _ hq, id]
  · conv_lhs => rw [← hf q hq h]
    exact hinv.1 hq

variable {k : ℕ} {p : Fin k → ℂ} {X Y : Smoothing k} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {S D K : Set (ℂ × ℝ)} {C C' : DottedCobordism X Y}

/-- A homeomorphism respects the genus and the number of dots. -/
theorem hasGenusAndDots_image (Φ : ℂ × ℝ ≃ₜ ℂ × ℝ) {g d : ℕ} :
    HasGenusAndDots (Φ '' D) (Φ '' K) g d ↔ HasGenusAndDots D K g d := by
  unfold HasGenusAndDots
  rw [← image_inter Φ.injective, Φ.injective.encard_image]
  exact and_congr_left fun _ => exists_congr fun n =>
    ⟨fun h => h.of_homeomorph (Φ.image K).symm, fun h => h.of_homeomorph (Φ.image K)⟩

/-- A homeomorphism that keeps the ports respects records. -/
theorem Records.image (Φ : ℂ × ℝ ≃ₜ ℂ × ℝ) (hp : ∀ x, Φ '' portSet p γ γ' x = portSet p γ γ' x)
    (hi : Φ '' (ball 0 1 ×ˢ Ioo 0 1) = ball 0 1 ×ˢ Ioo 0 1) (h : Records p γ γ' S D C) :
    Records p γ γ' (Φ '' S) (Φ '' D) C := by
  have hpieces : connectedComponentIn (Φ '' S) '' (Φ '' S) =
      Set.image Φ '' (connectedComponentIn S '' S) := pieces_image Φ
  refine ⟨fun x => ?_, fun g d => ?_⟩
  · obtain ⟨K, hK, hg, hr⟩ := h.1 x
    refine ⟨Φ '' K, hpieces.ge (mem_image_of_mem _ hK), (hasGenusAndDots_image Φ).2 hg, fun y => ?_⟩
    rw [hr, ← image_subset_image_iff Φ.injective, hp y]
  · rw [h.2, ← Φ.injective.image_injective.encard_image]
    congr 1
    ext L
    constructor
    · rintro ⟨K, ⟨hK, hi', hg⟩, rfl⟩
      exact ⟨hpieces.ge (mem_image_of_mem _ hK), hi ▸ image_mono hi',
        (hasGenusAndDots_image Φ).2 hg⟩
    · rintro ⟨hL, hi', hg⟩
      obtain ⟨K, hK, rfl⟩ := hpieces.le hL
      rw [← hi, image_subset_image_iff Φ.injective] at hi'
      exact ⟨K, ⟨hK, hi', (hasGenusAndDots_image Φ).1 hg⟩, rfl⟩

variable {T T' : Set ℂ}

/-- Isotopic surfaces have the same record. -/
theorem Records.of_isotopic {A B : DecoratedCobordism (range p) T T'} (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (h : A.Isotopic B) (hA : Records p γ γ' A.surface A.dots C) :
    Records p γ γ' B.surface B.dots C := by
  obtain ⟨H, hH, hb, -, hs, hd⟩ := h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_eqOn (f := H 1)
    (hH.comp (f := fun q : ℂ × ℝ => ((1 : ℝ), q)) (by fun_prop) fun q hq => ⟨h1, hq⟩) (hb 1 h1).1
    (hb 1 h1).2
  have h2 := hA.image Φ (fun x => (EqOn.image_eq (f₂ := id) fun q hq => by
    have h2 := A.surface_subset (portSet_subset hX hY A.isCobordism x hq)
    exact (hΦ h2).trans ((hb 1 h1).2 q h2 (mem_boundary_of_notMem h2
      (notMem_of_mem_portSet A.isCobordism.1 hq)))).trans (image_id _)) (by
      rw [← interior_solidCylinder, Φ.image_interior, hΦ.image_eq, (hb 1 h1).1.image_eq])
  rwa [(hΦ.mono A.surface_subset).image_eq, hs,
    (hΦ.mono (A.dots_subset_surface.trans A.surface_subset)).image_eq, hd] at h2

end ComparisonTheorems.WehrliEmbedded
