import Canon.Lemmas.Topology.ShrinkingCriterion
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Decomposition spaces of compact metrisable spaces

A decomposition is given by a setoid with closed graph. Its quotient is compact, Hausdorff and
metrisable, so Bing's criterion applies to the quotient map. We give the criterion in the form
with open covers, and the case of a decomposition with one non-degenerate element.
-/

open Set Metric Topology

namespace DecompositionSpace

section Quotient

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {s : Setoid X}

/-- For a closed equivalence relation on a compact space the quotient map is closed. -/
theorem isClosedMap_mk (hs : IsClosed {p : X × X | s p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro C hC
  rw [← (isQuotientMap_quotient_mk' (s := s)).isClosed_preimage]
  have heq : Quotient.mk' ⁻¹' (Quotient.mk s '' C) =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ Prod.fst ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      exact ⟨(a, x), ⟨Quotient.exact hax, ha⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, rfl⟩
      exact ⟨a, ha, Quotient.sound hab⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (hs.inter (hC.preimage continuous_fst))

/-- The quotient of a normal compact space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient [T2Space X] (hs : IsClosed {p : X × X | s p.1 p.2}) :
    T2Space (Quotient s) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hclass : ∀ z : X, IsClosed (Quotient.mk s ⁻¹' {Quotient.mk s z}) := by
    intro z
    have heq : Quotient.mk s ⁻¹' {Quotient.mk s z} =
        (fun w => (w, z)) ⁻¹' {p : X × X | s p.1 p.2} := by
      ext w
      exact ⟨Quotient.exact, fun h => Quotient.sound h⟩
    rw [heq]
    exact hs.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hclass x) (hclass y)
    (disjoint_left.2 fun z hz hz' => hab (hz.symm.trans hz'))
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ,
    ((isClosedMap_mk hs) _ hU.isClosed_compl).isOpen_compl,
    ((isClosedMap_mk hs) _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, hz, hzx⟩
    exact hz (hxU hzx)
  · rintro ⟨z, hz, hzy⟩
    exact hz (hyV hzy)
  · refine disjoint_left.2 fun q hqU hqV => ?_
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    exact disjoint_left.1 hUV (by_contra fun h => hqU ⟨z, h, rfl⟩)
      (by_contra fun h => hqV ⟨z, h, rfl⟩)

end Quotient

/-- A Hausdorff continuous image of a compact metrisable space is metrisable. -/
theorem metrizableSpace_of_surjective {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : TopologicalSpace.MetrizableSpace Y := by
  have : CompactSpace Y := ⟨hs.range_eq ▸ isCompact_range hf⟩
  let T : Set C(X, ℝ) := range fun g : C(Y, ℝ) => g.comp ⟨f, hf⟩
  obtain ⟨D, hDT, hD, hTD⟩ :=
    TopologicalSpace.IsSeparable.exists_countable_dense_subset
      (TopologicalSpace.IsSeparable.of_separableSpace T)
  have : Countable D := hD.to_subtype
  choose g hg using fun d : D => hDT d.2
  have hemb : IsEmbedding fun y : Y => fun d : D => g d y := by
    refine (Continuous.isClosedEmbedding (continuous_pi fun d => (g d).continuous) ?_).isEmbedding
    intro y y' hyy'
    by_contra hne
    obtain ⟨k, hk0, hk1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := y)) (isClosed_singleton (x := y'))
      (disjoint_singleton.2 hne)
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.1
      (hTD ⟨k, rfl⟩ : k.comp ⟨f, hf⟩ ∈ closure D) (1 / 2) (by norm_num)
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨x', rfl⟩ := hs y'
    have h₁ := (k.comp ⟨f, hf⟩).dist_apply_le_dist (g := d) x
    have h₂ := (k.comp ⟨f, hf⟩).dist_apply_le_dist (g := d) x'
    have he : g ⟨d, hd⟩ (f x) = g ⟨d, hd⟩ (f x') := congrFun hyy' ⟨d, hd⟩
    have hgd := hg ⟨d, hd⟩
    have hx : d x = g ⟨d, hd⟩ (f x) := (congrArg (fun u : C(X, ℝ) => u x) hgd).symm
    have hx' : d x' = g ⟨d, hd⟩ (f x') := (congrArg (fun u : C(X, ℝ) => u x') hgd).symm
    have hc : (k.comp ⟨f, hf⟩) x = 0 := hk0 rfl
    have hc' : (k.comp ⟨f, hf⟩) x' = 1 := hk1 rfl
    rw [hc, hx, he, Real.dist_eq, abs_le] at h₁
    rw [hc', hx', Real.dist_eq, abs_le] at h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  exact hemb.metrizableSpace

/-- The quotient of a compact metric space by a closed equivalence relation is metrisable. -/
theorem metrizableSpace_quotient {X : Type*} [MetricSpace X] [CompactSpace X] {s : Setoid X}
    (hs : IsClosed {p : X × X | s p.1 p.2}) : TopologicalSpace.MetrizableSpace (Quotient s) :=
  have := t2Space_quotient hs
  metrizableSpace_of_surjective continuous_quotient_mk' Quotient.mk_surjective

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]

omit [CompactSpace X] in
/-- The shrinking condition can be tested with open covers of the target. -/
theorem shrink_iff_cover {f : X → Y} :
    (∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, diam (h '' (f ⁻¹' {y})) < ε) ↔
      ∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ → ∀ ε > 0, ∃ h : X ≃ₜ X,
        (∀ x, ∃ U ∈ 𝒰, f x ∈ U ∧ f (h x) ∈ U) ∧ ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  constructor
  · intro H 𝒰 ho hc ε hε
    obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ ho hc.ge
    obtain ⟨h, hclose, hsmall⟩ := H (min δ ε) (lt_min hδ hε)
    refine ⟨h, fun x => ?_, fun y => (hsmall y).trans_le (min_le_right _ _)⟩
    obtain ⟨U, hU, hball⟩ := hL (f x) (mem_univ _)
    exact ⟨U, hU, hball (mem_ball_self hδ), hball ((hclose x).trans_le (min_le_left _ _))⟩
  · intro H ε hε
    obtain ⟨h, hclose, hsmall⟩ := H (range fun y => ball y (ε / 2))
      (forall_mem_range.2 fun _ => isOpen_ball)
      (eq_univ_of_forall fun y =>
        mem_sUnion.2 ⟨_, ⟨y, rfl⟩, mem_ball_self (half_pos hε)⟩) ε hε
    refine ⟨h, fun x => ?_, hsmall⟩
    obtain ⟨_, ⟨c, rfl⟩, hx, hhx⟩ := hclose x
    exact (dist_triangle_right _ _ c).trans_lt ((add_lt_add hhx hx).trans_eq (add_halves ε))

/-- Let `f` be a continuous surjection whose only possibly non-degenerate fibre lies over `y₀`.
If that fibre can be made small by homeomorphisms supported in any neighbourhood of it and fixed
on `A`, then homeomorphisms agreeing with `f` on `A` lie arbitrarily near `f`. -/
theorem exists_homeomorph_near_of_single {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) (y₀ : Y)
    (hinj : ∀ x x', f x = f x' → f x ≠ y₀ → x = x') {A : Set X}
    (H : ∀ V : Set X, IsOpen V → f ⁻¹' {y₀} ⊆ V → ∀ ε > 0, ∃ h : X ≃ₜ X,
      EqOn h id Vᶜ ∧ EqOn h id A ∧ diam (h '' (f ⁻¹' {y₀})) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, dist (f x) (g x) < ε) ∧ EqOn g f A := by
  refine ShrinkingCriterion.exists_homeomorph_near_eqOn hf hs (fun δ hδ => ?_) hε
  obtain ⟨h, hV, hA, hsmall⟩ := H (f ⁻¹' ball y₀ (δ / 2)) (isOpen_ball.preimage hf)
    (preimage_mono (singleton_subset_iff.2 (mem_ball_self (half_pos hδ)))) δ hδ
  refine ⟨h, fun x => ?_, fun y => ?_, hA⟩
  · by_cases hx : f x ∈ ball y₀ (δ / 2)
    · have hhx : f (h x) ∈ ball y₀ (δ / 2) := by
        by_contra hn
        have h1 : h (h x) = h x := hV hn
        exact hn ((congrArg f (h.injective h1)).symm ▸ hx)
      exact (dist_triangle_right _ _ y₀).trans_lt ((add_lt_add hhx hx).trans_eq (add_halves δ))
    · rw [show h x = x from hV hx, dist_self]
      exact hδ
  · by_cases hy : y = y₀
    · exact hy ▸ hsmall
    · have hsub : (h '' (f ⁻¹' {y})).Subsingleton :=
        Set.Subsingleton.image (fun a ha b hb => hinj a b ((ha : f a = y).trans hb.symm)
          (fun h' => hy ((ha : f a = y).symm.trans h'))) _
      rw [diam_subsingleton hsub]
      exact hδ

end DecompositionSpace
