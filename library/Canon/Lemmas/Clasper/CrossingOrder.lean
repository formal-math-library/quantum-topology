/-
Two moving compact sets that each meet a closed set in one point: the two points keep their
order as long as they stay apart.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# The order of two crossings

Let two compact sets `K₀` and `K₁` move by a family of maps `f t`, continuous in `t ∈ [0, 1]` and
the point together, so that at every time the image of each of them meets a closed set `γ` in
exactly one point.  Let `u` be a continuous real function which takes different values at the
two points at every time.  Then the order of the two values does not change.

## Main result

* `Clasper.lt_of_forall_inter_eq_singleton`: if the value of `u` at the point of `K₀` is less than
  that at the point of `K₁` at the time `0`, then it is so at the time `1`.
-/

open Set

namespace Clasper

/-- **Two crossings keep their order.**  Let the compact sets `K₀` and `K₁` move by a family of
maps `f t`, continuous in `t ∈ [0, 1]` and the point together, and let `γ` be a closed set which
the image of `K₀` and the image of `K₁` meet in exactly one point each at every time.  If the
continuous function `u` takes different values at these two points at every time, and a smaller
value at the point of `K₀` at the time `0`, then it takes a smaller value at the point of `K₀`
at the time `1`. -/
theorem lt_of_forall_inter_eq_singleton {X : Type*} [TopologicalSpace X] {K₀ K₁ : Set X}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) {f : ℝ → X → X}
    (hf₀ : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K₀))
    (hf₁ : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K₁)) {γ : Set X}
    (hγ : IsClosed γ) {u : X → ℝ} (hu : Continuous u)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p, f t '' K₀ ∩ γ = {p})
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p, f t '' K₁ ∩ γ = {p})
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ f t '' K₀ ∩ γ, ∀ q ∈ f t '' K₁ ∩ γ, u p ≠ u q)
    (h0 : ∃ p ∈ f 0 '' K₀ ∩ γ, ∃ q ∈ f 0 '' K₁ ∩ γ, u p < u q) :
    ∀ p ∈ f 1 '' K₀ ∩ γ, ∀ q ∈ f 1 '' K₁ ∩ γ, u p < u q := by
  -- the pairs of points of the two sets, moved together
  set G : ℝ × X × X → X × X := fun q => (f q.1 q.2.1, f q.1 q.2.2) with hG
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ K₀ ×ˢ K₁) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact hf₀.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, hq.2.1⟩
    · exact hf₁.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, hq.2.2⟩
  have hcl : ∀ C : Set (X × X), IsClosed C →
      IsClosed {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ K₀ ×ˢ K₁, G (t, z) ∈ C} := by
    intro C hC
    obtain ⟨v, hv, hv'⟩ := continuousOn_iff_isClosed.1 hGc C hC
    have hcomp : IsCompact ((Icc (0 : ℝ) 1 ×ˢ K₀ ×ˢ K₁) ∩ v) :=
      (isCompact_Icc.prod (hK₀.prod hK₁)).inter_right hv
    have e : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ K₀ ×ˢ K₁, G (t, z) ∈ C} =
        Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ K₀ ×ˢ K₁) ∩ v) := by
      rw [inter_comm, ← hv']
      ext t
      constructor
      · rintro ⟨ht, z, hz, hzC⟩
        exact ⟨(t, z), ⟨hzC, ht, hz⟩, rfl⟩
      · rintro ⟨⟨t', z⟩, ⟨hzC, ht, hz⟩, rfl⟩
        exact ⟨ht, z, hz, hzC⟩
    rw [e]
    exact (hcomp.image continuous_fst).isClosed
  -- the pairs of points of `γ` in one order and in the other
  have hA : IsClosed {z : X × X | z.1 ∈ γ ∧ z.2 ∈ γ ∧ u z.1 ≤ u z.2} :=
    (hγ.preimage continuous_fst).inter ((hγ.preimage continuous_snd).inter
      (isClosed_le (hu.comp continuous_fst) (hu.comp continuous_snd)))
  have hB : IsClosed {z : X × X | z.1 ∈ γ ∧ z.2 ∈ γ ∧ u z.2 ≤ u z.1} :=
    (hγ.preimage continuous_fst).inter ((hγ.preimage continuous_snd).inter
      (isClosed_le (hu.comp continuous_snd) (hu.comp continuous_fst)))
  have hcov : Icc (0 : ℝ) 1 ⊆
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ K₀ ×ˢ K₁,
        G (t, z) ∈ {z : X × X | z.1 ∈ γ ∧ z.2 ∈ γ ∧ u z.1 ≤ u z.2}} ∪
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ K₀ ×ˢ K₁,
        G (t, z) ∈ {z : X × X | z.1 ∈ γ ∧ z.2 ∈ γ ∧ u z.2 ≤ u z.1}} := by
    intro t ht
    obtain ⟨p, hp⟩ := h₀ t ht
    obtain ⟨q, hq⟩ := h₁ t ht
    have hp' : p ∈ f t '' K₀ ∩ γ := by rw [hp]; exact mem_singleton p
    have hq' : q ∈ f t '' K₁ ∩ γ := by rw [hq]; exact mem_singleton q
    obtain ⟨⟨x₀, hx₀, rfl⟩, hpγ⟩ := hp'
    obtain ⟨⟨x₁, hx₁, rfl⟩, hqγ⟩ := hq'
    rcases le_total (u (f t x₀)) (u (f t x₁)) with h | h
    · exact Or.inl ⟨ht, (x₀, x₁), ⟨hx₀, hx₁⟩, hpγ, hqγ, h⟩
    · exact Or.inr ⟨ht, (x₀, x₁), ⟨hx₀, hx₁⟩, hpγ, hqγ, h⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rintro p ⟨⟨x₀, hx₀, rfl⟩, hpγ⟩ q ⟨⟨x₁, hx₁, rfl⟩, hqγ⟩
  by_contra hlt
  obtain ⟨p₀, ⟨⟨y₀, hy₀, rfl⟩, hp₀γ⟩, q₀, ⟨⟨y₁, hy₁, rfl⟩, hq₀γ⟩, hpq⟩ := h0
  obtain ⟨t, ht, ⟨-, z, hz, hzγ₁, hzγ₂, hzle⟩, -, z', hz', hzγ₁', hzγ₂', hzle'⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hcl _ hA) (hcl _ hB) hcov
      ⟨0, h01, h01, (y₀, y₁), ⟨hy₀, hy₁⟩, hp₀γ, hq₀γ, hpq.le⟩
      ⟨1, h11, h11, (x₀, x₁), ⟨hx₀, hx₁⟩, hpγ, hqγ, not_lt.1 hlt⟩
  obtain ⟨a, ha⟩ := h₀ t ht
  obtain ⟨b, hb⟩ := h₁ t ht
  have e1 : f t z.1 = a := by
    have : f t z.1 ∈ f t '' K₀ ∩ γ := ⟨mem_image_of_mem _ hz.1, hzγ₁⟩
    rw [ha] at this
    exact this
  have e1' : f t z'.1 = a := by
    have : f t z'.1 ∈ f t '' K₀ ∩ γ := ⟨mem_image_of_mem _ hz'.1, hzγ₁'⟩
    rw [ha] at this
    exact this
  have e2 : f t z.2 = b := by
    have : f t z.2 ∈ f t '' K₁ ∩ γ := ⟨mem_image_of_mem _ hz.2, hzγ₂⟩
    rw [hb] at this
    exact this
  have e2' : f t z'.2 = b := by
    have : f t z'.2 ∈ f t '' K₁ ∩ γ := ⟨mem_image_of_mem _ hz'.2, hzγ₂'⟩
    rw [hb] at this
    exact this
  have hle : u a ≤ u b := by
    have := hzle
    simp only [hG, e1, e2] at this
    exact this
  have hle' : u b ≤ u a := by
    have := hzle'
    simp only [hG, e1', e2'] at this
    exact this
  have haγ : a ∈ f t '' K₀ ∩ γ := by rw [ha]; exact mem_singleton a
  have hbγ : b ∈ f t '' K₁ ∩ γ := by rw [hb]; exact mem_singleton b
  exact hne t ht a haγ b hbγ (le_antisymm hle hle')

end Clasper
