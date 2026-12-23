/-
A Heegaard diagram determines its three-manifold up to homeomorphism.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.CutExtension
import Canon.Lemmas.Logic.EquivOfRange
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# Spaces with the same Heegaard diagram

The circles of a Heegaard diagram cut its two handlebodies into balls.  If the Heegaard surface is
mapped onto the common surface of two sides of another space, so that the circles go to curves
which cut these sides into balls, then the map extends to a homeomorphism.

## Main results

* `FloerAnalysis.TwoHandleLink.exists_isBallCut_fst`: the lower handlebody of a diagram.
* `FloerAnalysis.TwoHandleLink.exists_homeomorph_of_isBallCut`: the homeomorphism.
-/

open Set Function Metric Topology BorderedFloer.Gluing

noncomputable section

namespace FloerAnalysis.TwoHandleLink

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {H₁ H₂ : Set Y}
  {α β : Fin g → Circle → Y}

/-- **The lower circles of a Heegaard diagram cut the lower handlebody into a ball.** -/
theorem exists_isBallCut_fst (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) :
    ∃ (G : E3 → Y) (d : Fin g × Bool → E2 → E3),
      IsBallCut H₁ (H₁ ∩ H₂) (fun i => range (α i)) G d := by
  obtain ⟨Φ, hΦ⟩ := h.isHeegaardSplitting.exists_homeomorph_fst
  refine exists_isBallCut_of_discs inter_subset_left Φ
    (fun x => (and_iff_right x.2).trans (hΦ x)) (Equiv.refl _) (fun i => ?_) h.lower_disjoint
    h.lower_connected
  obtain ⟨F, hF, hF₁, hF₂, hFα⟩ := h.lower_bounds i
  refine ⟨F, hF, hF₁, fun z => (and_iff_right (hF₁ (mem_range_self z))).trans (hF₂ z), ?_⟩
  refine subset_antisymm ?_ (range_subset_iff.2 fun u => ⟨⟨u, ?_⟩, u.norm_coe, hFα _ u rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, (hFα z ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl).symm⟩
  · exact mem_closedBall_zero_iff.2 u.norm_coe.le

variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} {U V F : Set M} {a : ι → Set M}
  {b : κ → Set M} {G G' : E3 → M} {d : ι × Bool → E2 → E3} {d' : κ × Bool → E2 → E3}

/-- The curves of a cut ball are different from one another. -/
theorem injective_curve (h : IsBallCut U F a G d) : Injective a := fun i j hij => by
  by_contra hne
  have hd := FarFloer.LensSpace.disjoint_curves_of_isBallCut h hne
  rw [← hij, disjoint_self, ← h.rim_eq (i, true), bot_eq_empty, image_eq_empty,
    image_eq_empty] at hd
  exact (NormedSpace.sphere_nonempty.2 zero_le_one).ne_empty hd

variable [T2Space M]

/-- A map of the Heegaard surface onto that of a cut ball, carrying circles to curves, extends over
the handlebody of the circles. -/
theorem exists_extend_handlebody (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β)
    (hU : IsBallCut U F a G d) {f : Y → M} (hf : ContinuousOn f (H₁ ∩ H₂))
    (hb : BijOn f (H₁ ∩ H₂) F) (ha : range (fun i => f '' range (α i)) = range a) :
    ∃ Ψ : Y → M, ContinuousOn Ψ H₁ ∧ BijOn Ψ H₁ U ∧ EqOn Ψ f (H₁ ∩ H₂) := by
  obtain ⟨G₁, d₁, h₁⟩ := exists_isBallCut_fst h
  obtain ⟨Φ, hΦ⟩ := h.isHeegaardSplitting.exists_homeomorph_fst
  have hi : Injective fun i => f '' range (α i) := fun i j hij =>
    injective_curve h₁ ((hb.injOn.image_eq_image_iff (h.lower_subset i) (h.lower_subset j)).1 hij)
  obtain ⟨σ, hσ⟩ := hi.exists_equiv_of_range_eq (injective_curve hU) ha
  refine FloerTheory.BorderedSides.exists_extend_isBallCut (hU.reindex σ) h₁ (Equiv.refl _) ?_ Φ
    (fun x => (and_iff_right x.2).trans (hΦ x)) hf hb fun i => (hσ i).symm
  have := h.isHeegaardSplitting.isCompact_fst.inter_right h.isHeegaardSplitting.isClosed_snd
  exact hb.image_eq ▸ (this.image_of_continuousOn hf).isClosed

/-- **A Heegaard diagram determines its space.**  A map of the Heegaard surface onto the common
surface of two sides that cover a space extends to a homeomorphism, if it carries the circles to
curves which cut the sides into balls. -/
theorem exists_homeomorph_of_isBallCut (h : Manifold3.IsHeegaardDiagram g H₁ H₂ α β)
    (hun : U ∪ V = univ) (hin : U ∩ V ⊆ F) (hU : IsBallCut U F a G d)
    (hV : IsBallCut V F b G' d') {f : Y → M} (hf : ContinuousOn f (H₁ ∩ H₂))
    (hb : BijOn f (H₁ ∩ H₂) F) (hα : range (fun i => f '' range (α i)) = range a)
    (hβ : range (fun i => f '' range (β i)) = range b) :
    ∃ Φ : Y ≃ₜ M, EqOn Φ f (H₁ ∩ H₂) ∧ (∀ y, Φ y ∈ U ↔ y ∈ H₁) ∧ ∀ y, Φ y ∈ V ↔ y ∈ H₂ := by
  classical
  have hs := h.isHeegaardSplitting
  have := hs.compactSpace
  obtain ⟨Ψ₁, hc₁, hb₁, hf₁⟩ := exists_extend_handlebody h hU hf hb hα
  obtain ⟨Ψ₂, hc₂, hb₂, hf₂⟩ := exists_extend_handlebody h.symm hV (by rwa [inter_comm])
    (by rwa [inter_comm]) hβ
  rw [inter_comm] at hf₂
  set Ψ : Y → M := H₁.piecewise Ψ₁ Ψ₂
  have e₁ : EqOn Ψ Ψ₁ H₁ := piecewise_eqOn H₁ Ψ₁ Ψ₂
  have e₂ : EqOn Ψ Ψ₂ H₂ := fun y hy => by
    by_cases hy' : y ∈ H₁
    · exact (e₁ hy').trans ((hf₁ ⟨hy', hy⟩).trans (hf₂ ⟨hy', hy⟩).symm)
    · exact piecewise_eq_of_notMem _ _ _ hy'
  have hb₁' : BijOn Ψ H₁ U := hb₁.congr e₁.symm
  have hb₂' : BijOn Ψ H₂ V := hb₂.congr e₂.symm
  have hef : EqOn Ψ f (H₁ ∩ H₂) := (e₁.mono inter_subset_left).trans hf₁
  -- a value on both sides is one at the surface
  have hmeet : ∀ {y y'}, y ∈ H₁ → y' ∈ H₂ → Ψ y = Ψ y' → y = y' := fun {y y'} hy hy' he => by
    obtain ⟨s, hs, hse⟩ := hb.surjOn (hin ⟨hb₁'.mapsTo hy, he ▸ hb₂'.mapsTo hy'⟩)
    rw [← hef hs] at hse
    rw [← hb₁'.injOn hs.1 hy hse, hb₂'.injOn hs.2 hy' (hse.trans he)]
  have hinj : Injective Ψ := fun y y' he => by
    rcases hs.union_eq_univ.ge (mem_univ y) with hy | hy <;>
      rcases hs.union_eq_univ.ge (mem_univ y') with hy' | hy'
    exacts [hb₁'.injOn hy hy' he, hmeet hy hy' he, (hmeet hy' hy he.symm).symm,
      hb₂'.injOn hy hy' he]
  have hsurj : Surjective Ψ := fun x => by
    rcases hun.ge (mem_univ x) with hx | hx
    exacts [let ⟨y, _, hy⟩ := hb₁'.surjOn hx; ⟨y, hy⟩, let ⟨y, _, hy⟩ := hb₂'.surjOn hx; ⟨y, hy⟩]
  have hcont : Continuous Ψ := by
    rw [← continuousOn_univ, ← hs.union_eq_univ]
    exact (hc₁.congr e₁).union_of_isClosed (hc₂.congr e₂) hs.isClosed_fst hs.isClosed_snd
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩) hcont, hef,
    fun y => ⟨fun hy => ?_, fun hy => hb₁'.mapsTo hy⟩,
    fun y => ⟨fun hy => ?_, fun hy => hb₂'.mapsTo hy⟩⟩
  · obtain ⟨y', hy', he⟩ := hb₁'.surjOn hy
    exact hinj he ▸ hy'
  · obtain ⟨y', hy', he⟩ := hb₂'.surjOn hy
    exact hinj he ▸ hy'

end FloerAnalysis.TwoHandleLink

end
