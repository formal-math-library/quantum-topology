/-
The field of a flow is compatible with the cores on its middle surface.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction

/-!
# The field of a node

The field of a flow with one source and one sink is compatible with the middle surface, as the
common boundary of the sides below and above it, and the cores of the two kinds of saddles.

## Main results

* `FloerAnalysis.SpinClass.isCompatibleField_middleSurface`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SpinClass

open Canon HeegaardFloer.IsGeneratorSpinClass

variable {M : Canon.ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- **The field of a node.**  Circles which go onto the cores of the two kinds of saddles make
the field compatible with the sides below and above the middle surface. -/
theorem isCompatibleField_middleSurface {g : ℕ} {α β : Fin g → Circle → M.carrier}
    (e₁ : Fin g ≃ H.zeros 1) (e₂ : Fin g ≃ H.zeros 2)
    (hα : ∀ i, range (α i) = (fun y => m.collar (y, 0)) '' m.comingFrom (e₁ i).1)
    (hβ : ∀ j, range (β j) = (fun y => m.collar (y, 0)) '' m.reverse.comingFrom (e₂ j).1) :
    IsCompatibleField (m.sideBelow 0) (m.reverse.sideBelow 0) α β H.field := by
  obtain ⟨f, hf, hpos, hsurf, hlow, hhigh⟩ := exists_function_cut m
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.1 H.card_zeros_three
  have hrev : m.reverse.sideBelow 0 = H.highGraph ∪ m.collar '' (univ ×ˢ Ici 0) := by
    simpa using m.reverse_sideBelow 0
  have hint : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = range fun y => m.collar (y, (0 : ℝ)) := by
    have h := m.sideBelow_inter_reverse 0
    rw [neg_zero] at h
    rw [h, prod_singleton, image_image, image_univ]
  have hfix : ∀ {i p}, p ∈ H.zeros i → ∀ l : Filter ℝ,
      Tendsto (fun t => H.flow t p) l (𝓝 p) := fun hp l =>
    tendsto_const_nhds.congr fun t => (H.flow_zero_eq hp t).symm
  have hlg : ∀ {i p}, p ∈ H.zeros i → i ≤ 1 → p ∈ H.lowGraph := fun {i p} hp hi => by
    interval_cases i
    exacts [Or.inl hp, Or.inr ⟨p, hp, hfix hp _⟩]
  have hhg : ∀ {i p}, p ∈ H.zeros i → 2 ≤ i → p ∈ H.highGraph := fun {i p} hp hi => by
    have := H.le_three_of_mem_zeros hp
    interval_cases i
    exacts [Or.inr ⟨p, hp, hfix hp _⟩, Or.inl hp]
  have hdis := m.isTame.disjoint
  have hlow' : ∀ x ∈ H.lowGraph, x ∈ m.sideBelow 0 \ m.reverse.sideBelow 0 := fun x hx => by
    refine ⟨Or.inl hx, ?_⟩
    rw [hrev]
    rintro (h | h)
    · exact disjoint_left.1 hdis hx h
    · exact m.mem_lowGraph_union_highGraph_iff.1 (Or.inl hx) (image_subset_range _ _ h)
  have hhigh' : ∀ x ∈ H.highGraph, x ∈ m.reverse.sideBelow 0 \ m.sideBelow 0 := fun x hx => by
    refine ⟨hrev ▸ Or.inl hx, ?_⟩
    rintro (h | h)
    · exact disjoint_left.1 hdis h hx
    · exact m.mem_lowGraph_union_highGraph_iff.1 (Or.inr hx) (image_subset_range _ _ h)
  have hstd : ∀ {i p}, p ∈ H.zeros i → HasStandardZero H.field p i := fun {i p} hp => by
    obtain ⟨-, φ, hφ, hs, h0, hd⟩ := H.isLinearZero i p hp
    exact ⟨φ, hφ, hs, h0, fun q hq => by ext l; exact hd q hq l⟩
  have hcirc : ∀ {l : Filter ℝ} {p : M.carrier},
      (fun y => m.collar (y, 0)) '' {y | Tendsto (fun t => m.collar (y, t)) l (𝓝 p)} =
        {q ∈ m.sideBelow 0 ∩ m.reverse.sideBelow 0 | ∃ γ : ℝ → M.carrier,
          IsMIntegralCurve (I := 𝓡 3) γ H.field ∧ γ 0 = q ∧ Tendsto γ l (𝓝 p)} := by
    intro l p
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hint ▸ ⟨y, rfl⟩, fun t => m.collar (y, t), ?_, rfl, hy⟩
      simpa only [m.flow_collar, add_zero] using H.isFlow.isIntegralCurve (m.collar (y, 0))
    · rintro ⟨hq, γ, hγ, h0, hlim⟩
      obtain ⟨y, rfl⟩ := hint.le hq
      refine ⟨y, ?_, rfl⟩
      have e : γ = fun t => H.flow t (m.collar (y, 0)) :=
        isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (H.contMDiff_field.of_le (by simp)) hγ
          (H.isFlow.isIntegralCurve _) (t₀ := 0) (h0.trans (H.isFlow.map_zero _).symm)
      rw [e] at hlim
      show Tendsto (fun t => m.collar (y, t)) l (𝓝 p)
      simpa only [m.flow_collar, add_zero] using hlim
  have hne : ∀ {i j p q}, p ∈ H.zeros i → q ∈ H.zeros j → i ≠ j → p ≠ q := fun hp hq hij e =>
    hij (LinearZeroFlow.eq_of_mem_zeros (H := H.toLinearZeroFlow) (e ▸ hp) hq)
  refine ⟨H.contMDiff_field, H.source, b₀, fun i => (e₁ i).1, fun j => (e₂ j).1, f, 3 / 2,
    insert_subset (hlow' _ (hlg (H.mem_zeros_zero_iff.2 rfl) zero_le_one)) ?_,
    insert_subset (hhigh' _ (hhg (hb₀ ▸ Finset.mem_singleton_self b₀) (by norm_num))) ?_,
    Subtype.val_injective.comp e₁.injective, Subtype.val_injective.comp e₂.injective, ?_, ?_,
    fun q => ⟨fun hq => ?_, ?_⟩,
    ⟨hstd (H.mem_zeros_zero_iff.2 rfl), fun i => hstd (e₁ i).2, fun j => hstd (e₂ j).2,
      hstd (hb₀ ▸ Finset.mem_singleton_self b₀)⟩, hf, hpos, ⟨fun q hq => ?_, fun q hq => ?_,
      fun q hq => ?_⟩, fun i => (hα i).trans hcirc, fun j => (hβ j).trans ?_⟩
  · rintro _ ⟨i, rfl⟩; exact hlow' _ (hlg (e₁ i).2 le_rfl)
  · rintro _ ⟨j, rfl⟩; exact hhigh' _ (hhg (e₂ j).2 le_rfl)
  · rintro ⟨i, hi⟩
    exact hne (e₁ i).2 (H.mem_zeros_zero_iff.2 rfl) one_ne_zero hi
  · rintro ⟨j, hj⟩
    exact hne (e₂ j).2 (hb₀ ▸ Finset.mem_singleton_self b₀) (by norm_num) hj
  · obtain ⟨i, hi⟩ := H.exists_mem_zeros q hq
    have := H.le_three_of_mem_zeros hi
    interval_cases i
    · exact Or.inl (Or.inl (H.mem_zeros_zero_iff.1 hi))
    · exact Or.inl (Or.inr ⟨e₁.symm ⟨q, hi⟩, by simp⟩)
    · exact Or.inr (Or.inr ⟨e₂.symm ⟨q, hi⟩, by simp⟩)
    · exact Or.inr (Or.inl (Finset.mem_singleton.1 (hb₀ ▸ hi)))
  · rintro ((rfl | ⟨i, rfl⟩) | (rfl | ⟨j, rfl⟩))
    exacts [LinearZeroFlow.field_eq_zero (H.mem_zeros_zero_iff.2 rfl),
      LinearZeroFlow.field_eq_zero (e₁ i).2,
      LinearZeroFlow.field_eq_zero (hb₀ ▸ Finset.mem_singleton_self q),
      LinearZeroFlow.field_eq_zero (e₂ j).2]
  · obtain ⟨y, rfl⟩ := hint.le hq
    exact hsurf y
  · refine hlow q ?_
    rcases hq.1 with h | ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨(y, t), ⟨trivial, lt_of_le_of_ne (α := ℝ) ht ?_⟩, rfl⟩
      rintro rfl
      exact hq.2 (hrev ▸ Or.inr ⟨(y, 0), ⟨trivial, self_mem_Ici⟩, rfl⟩)
  · refine hhigh q ?_
    rcases hrev.le hq.1 with h | ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨(y, t), ⟨trivial, lt_of_le_of_ne (α := ℝ) ht ?_⟩, rfl⟩
      rintro rfl
      exact hq.2 (Or.inr ⟨(y, 0), ⟨trivial, self_mem_Iic⟩, rfl⟩)
  · rw [← hcirc]
    refine congrArg (image _) (Set.ext fun y => ?_)
    constructor
    · intro h
      have h' := Tendsto.comp (show Tendsto (fun t => m.reverse.collar (y, t)) atBot _ from h)
          tendsto_neg_atTop_atBot
      show Tendsto (fun t => m.collar (y, t)) atTop _
      exact h'.congr fun t => (m.reverse_collar y (-t)).trans (by rw [neg_neg])
    · intro h
      show Tendsto (fun t => m.reverse.collar (y, t)) atBot _
      exact ((show Tendsto (fun t => m.collar (y, t)) atTop _ from h).comp
        tendsto_neg_atBot_atTop).congr fun t => (m.reverse_collar y t).symm

end FloerAnalysis.SpinClass
