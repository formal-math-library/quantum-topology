/-
Labels on the boundaries of two discs that are joined by a node.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.FreeLabels
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Pieces

/-!
# Labels of two discs joined by a node

The boundary of a disc with at most two special points has at most two labels.  Two such discs
joined by a node have the same labels, if the branch of the node on each disc is identified with the
other special point of the other disc.

## Main results

* `Before.comp`, `After.comp`: homeomorphisms that keep the orientation keep the two sides.
* `finite_ne`: two labels with the same values on both sides of every point differ at finitely many
  points.
* `finite_ne_swap`: the labels of two discs joined by a node.
-/

open Filter Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {L : Type*} {F F' : Circle → L} {ψ : Circle ≃ₜ Circle} {ζ : Circle} {l : L}

/-- The label just before a point. -/
theorem Before.comp (hψ : IsIncreasing ψ) (h : Before F (ψ ζ) l) : Before (F ∘ ψ) ζ l := by
  obtain ⟨f, hf, hc, hfψ⟩ := hψ
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = ζ := ⟨_, Circle.exp_arg ζ⟩
  have ht : Tendsto (fun t => f s - f (s - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      sub_pos.2 (hf (sub_lt_self s ht))⟩
    exact ((continuous_const.sub (hc.comp (continuous_const.sub continuous_id))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with t ht
  rwa [hfψ, ← Circle.exp_add, show f s + -(f s - f (s - t)) = f (s + -t) by ring_nf, ← hfψ,
    Circle.exp_add] at ht

/-- The label just after a point. -/
theorem After.comp (hψ : IsIncreasing ψ) (h : After F (ψ ζ) l) : After (F ∘ ψ) ζ l := by
  obtain ⟨f, hf, hc, hfψ⟩ := hψ
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = ζ := ⟨_, Circle.exp_arg ζ⟩
  have ht : Tendsto (fun t => f (s + t) - f s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      sub_pos.2 (hf (lt_add_of_pos_right s ht))⟩
    exact (((hc.comp (continuous_const.add continuous_id)).sub continuous_const).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with t ht
  rwa [hfψ, ← Circle.exp_add, add_sub_cancel, ← hfψ, Circle.exp_add] at ht

/-- Two labels that agree on one side of one point, and on the two sides of every point either agree
or do not change, differ at finitely many points. -/
theorem finite_ne (h : ∀ ζ, (∃ l l', (Before F ζ l ∧ After F ζ l) ∧ Before F' ζ l' ∧ After F' ζ l') ∨
      ∃ l l', (Before F ζ l ∧ Before F' ζ l) ∧ After F ζ l' ∧ After F' ζ l')
    (h0 : After F ζ l) (h0' : After F' ζ l) : {ζ | F ζ ≠ F' ζ}.Finite := by
  let K : Circle → Prop := fun ζ => F ζ = F' ζ
  have hK : ∀ ζ, ∃ P, Before K ζ P ∧ After K ζ P := fun ζ => by
    rcases h ζ with ⟨l, l', ⟨h1, h2⟩, h3, h4⟩ | ⟨l, l', ⟨h1, h2⟩, h3, h4⟩
    · refine ⟨l = l', ?_, ?_⟩
      · filter_upwards [h1, h3] with t ht ht'
        exact congrArg₂ Eq ht ht'
      · filter_upwards [h2, h4] with t ht ht'
        exact congrArg₂ Eq ht ht'
    · refine ⟨True, ?_, ?_⟩
      · filter_upwards [h1, h2] with t ht ht'
        exact eq_true (ht.trans ht'.symm)
      · filter_upwards [h3, h4] with t ht ht'
        exact eq_true (ht.trans ht'.symm)
  have hζ : After K ζ True := by
    filter_upwards [h0, h0'] with t ht ht'
    exact eq_true (ht.trans ht'.symm)
  by_contra hfin
  obtain ⟨η, hη⟩ := Set.Infinite.exists_accPt_principal hfin
  obtain ⟨P, hb, ha⟩ := hK η
  obtain rfl : True = P := eq_of_after_of_before (fun ζ _ _ => hK ζ) hζ hb
  exact accPt_iff_frequently_nhdsNE.1 hη
    ((eventually_of_sides hb ha).mono fun ζ h h' => h' (of_eq_true h))

/-- **The labels of two discs joined by a node.**  The node has the branches `r` and `q`; the other
special points are `η` and `ξ`. -/
theorem finite_ne_swap (hψ : IsIncreasing ψ) {r η q ξ : Circle} (hr : ψ r = ξ) (hη : ψ η = q)
    (hF : ∀ ζ, ζ ≠ r → ζ ≠ η → ∃ l, Before F ζ l ∧ After F ζ l)
    (hF' : ∀ ζ, ζ ≠ q → ζ ≠ ξ → ∃ l, Before F' ζ l ∧ After F' ζ l)
    {a b : L} (hbr : Before F r b) (har : After F r a) (hbq : Before F' q a) (haq : After F' q b)
    (hη' : ∃ l l', Before F η l ∧ After F η l') (hξ : ∃ l l', Before F' ξ l ∧ After F' ξ l') :
    {ζ | F' (ψ ζ) ≠ F ζ}.Finite := by
  obtain ⟨l₁, l₂, h1, h2⟩ := hη'
  obtain ⟨l₃, l₄, h3, h4⟩ := hξ
  obtain rfl : a = l₁ := eq_of_after_of_before hF har h1
  obtain rfl : l₂ = b := eq_of_after_of_before (fun ζ h h' => hF ζ h' h) h2 hbr
  obtain rfl : l₂ = l₃ := eq_of_after_of_before hF' haq h3
  obtain rfl : l₄ = a := eq_of_after_of_before (fun ζ h h' => hF' ζ h' h) h4 hbq
  subst hr hη
  refine finite_ne (F := F' ∘ ψ) (F' := F) (ζ := r) (fun ζ => ?_) (h4.comp hψ) har
  by_cases hζr : ζ = r
  · subst hζr
    exact .inr ⟨_, _, ⟨h3.comp hψ, hbr⟩, h4.comp hψ, har⟩
  · by_cases hζη : ζ = η
    · subst hζη
      exact .inr ⟨_, _, ⟨hbq.comp hψ, h1⟩, haq.comp hψ, h2⟩
    · obtain ⟨l, hl⟩ := hF ζ hζr hζη
      obtain ⟨l', hl'⟩ := hF' (ψ ζ) (ψ.injective.ne hζη) (ψ.injective.ne hζr)
      exact .inl ⟨l', l, ⟨hl'.1.comp hψ, hl'.2.comp hψ⟩, hl⟩

end ComplementaryLemmas.GluingStage
