import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two complementary bases among points in general position

Of `2n` vectors in a space of dimension `n` such that any `g` are independent and a proper
subspace contains fewer than `n + g`, some `n` form a basis whose complement is one as well. For
the points of a curve of genus `g` embedded by a line bundle of large degree this says that the
products of two complementary evaluation determinants have no common zero.

## Main results

* `ClassicalLanglands.Picard.exists_complementary_linearIndepOn`.
-/

open Module Submodule

namespace ClassicalLanglands.Picard

variable {K W C : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Fintype C] [DecidableEq C]

omit [FiniteDimensional K W] [Fintype C] [DecidableEq C] in
/-- A family of `finrank` vectors is independent as soon as it spans. -/
theorem linearIndepOn_of_span_eq_top {v : C → W} {s : Finset C} (hcard : s.card = finrank K W)
    (hspan : span K (v '' s) = ⊤) : LinearIndepOn K v (s : Set C) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [hcard])
  rw [show Set.range (fun x : (s : Set C) ↦ v x) = v '' s by ext; simp]
  exact hspan.ge

/-- Of `2n` vectors in general position in an `n`-dimensional space some `n` and the other `n`
both form bases. -/
theorem exists_complementary_linearIndepOn {v : C → W} {n g : ℕ} (hn : finrank K W = n)
    (hcard : Fintype.card C = 2 * n) (hgn : g ≤ n)
    (hindep : ∀ s : Finset C, s.card ≤ g → LinearIndepOn K v (s : Set C))
    (hsub : ∀ U : Submodule K W, U ≠ ⊤ → ∀ s : Finset C, (∀ c ∈ s, v c ∈ U) → s.card < n + g) :
    ∃ s : Finset C, s.card = n ∧ LinearIndepOn K v (s : Set C) ∧
      LinearIndepOn K v ((sᶜ : Finset C) : Set C) := by
  classical
  have htop : span K (Set.range v) = ⊤ := by
    by_contra h
    have h2 := hsub _ h Finset.univ fun c _ ↦ subset_span ⟨c, rfl⟩
    rw [Finset.card_univ, hcard] at h2
    omega
  let bases : Finset (Finset C) :=
    Finset.univ.filter fun s ↦ s.card = n ∧ span K (v '' s) = ⊤
  have hne : bases.Nonempty := by
    obtain ⟨b, -, -, hb, hbi⟩ := exists_linearIndepOn_extension (K := K)
      (linearIndepOn_empty K v) (Set.empty_subset (Set.univ : Set C))
    have hspan : span K (v '' b) = ⊤ := by
      rw [eq_top_iff, ← htop, span_le, ← Set.image_univ]
      exact hb
    have hcardb : b.toFinset.card = n := by
      have h1 : LinearIndependent K (fun x : b ↦ v x) := hbi
      rw [← hn, ← finrank_top K W, ← hspan, Set.image_eq_range,
        finrank_span_eq_card h1, Set.toFinset_card]
    exact ⟨b.toFinset, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcardb, by simpa using hspan⟩⟩
  obtain ⟨s, hs, hmax⟩ := bases.exists_max_image
    (fun s ↦ finrank K (span K (v '' ((sᶜ : Finset C) : Set C)))) hne
  obtain ⟨-, hsn, hspan⟩ := Finset.mem_filter.1 hs
  have hcompl : (sᶜ : Finset C).card = n := by rw [Finset.card_compl, hsn, hcard]; omega
  refine ⟨s, hsn, linearIndepOn_of_span_eq_top (hsn.trans hn.symm) hspan, ?_⟩
  by_contra hdep
  set W' := span K (v '' ((sᶜ : Finset C) : Set C))
  have hW' : W' ≠ ⊤ := fun h ↦ hdep (linearIndepOn_of_span_eq_top (hcompl.trans hn.symm) h)
  obtain ⟨q, hq, hqmem⟩ : ∃ q ∈ (sᶜ : Finset C),
      v q ∈ span K (v '' (((sᶜ : Finset C) : Set C) \ {q})) := by
    by_contra h
    push Not at h
    exact hdep (linearIndepOn_iff_notMem_span.2 fun q hq ↦ h q hq)
  let t := s.filter fun c ↦ v c ∈ W'
  have hqt : q ∉ t := fun h ↦ Finset.mem_compl.1 hq (Finset.mem_filter.1 h).1
  have ht : t.card < g := by
    have h := hsub W' hW' (t ∪ sᶜ) fun c hc ↦ by
      rcases Finset.mem_union.1 hc with hc | hc
      · exact (Finset.mem_filter.1 hc).2
      · exact subset_span ⟨c, hc, rfl⟩
    rw [Finset.card_union_of_disjoint, hcompl] at h
    · omega
    exact Finset.disjoint_left.2 fun c hc hc' ↦
      Finset.mem_compl.1 hc' (Finset.mem_filter.1 hc).1
  have hnot : v q ∉ span K (v '' (t : Set C)) := by
    have h := hindep (insert q t) (by rw [Finset.card_insert_of_notMem hqt]; omega)
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hqt)] at h
    exact h.2
  -- a smallest subfamily of the basis with `v q` in its span
  obtain ⟨a, ha, hamin⟩ := (s.powerset.filter fun a : Finset C ↦
      v q ∈ span K (v '' (a : Set C))).exists_min_image Finset.card
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_powerset_self s, hspan ▸ mem_top⟩⟩
  obtain ⟨has, haq⟩ := Finset.mem_filter.1 ha
  rw [Finset.mem_powerset] at has
  obtain ⟨p, hpa, hpt⟩ : ∃ p ∈ a, p ∉ t := by
    by_contra h
    push Not at h
    exact hnot (span_mono (Set.image_mono fun c hc ↦ h c hc) haq)
  have hp_notW : v p ∉ W' := fun h ↦ hpt (Finset.mem_filter.2 ⟨has hpa, h⟩)
  have haq' : v q ∉ span K (v '' ((a.erase p : Finset C) : Set C)) := fun h ↦ by
    have := hamin (a.erase p) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset p a).trans has), h⟩)
    rw [Finset.card_erase_of_mem hpa] at this
    have := Finset.card_pos.2 ⟨p, hpa⟩
    omega
  have hp_mem : v p ∈ span K (insert (v q) (v '' ((a.erase p : Finset C) : Set C))) := by
    refine mem_span_insert_exchange ?_ haq'
    rw [← Set.image_insert_eq, ← Finset.coe_insert, Finset.insert_erase hpa]
    exact haq
  let s' := insert q (s.erase p)
  have hps : p ∈ s := has hpa
  have hpq : p ≠ q := fun h ↦ Finset.mem_compl.1 hq (h ▸ hps)
  have hs'n : s'.card = n := by
    rw [Finset.card_insert_of_notMem
      (fun h ↦ Finset.mem_compl.1 hq (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hps, hsn]
    have := Finset.card_pos.2 ⟨p, hps⟩
    omega
  have hspan' : span K (v '' (s' : Set C)) = ⊤ := by
    rw [eq_top_iff, ← hspan, span_le]
    rintro _ ⟨c, hc, rfl⟩
    by_cases hcp : c = p
    · subst hcp
      refine span_mono ?_ hp_mem
      rw [← Set.image_insert_eq]
      refine Set.image_mono ?_
      rw [← Finset.coe_insert, Finset.coe_subset]
      exact Finset.insert_subset_insert _ (Finset.erase_subset_erase _ has)
    · exact subset_span ⟨c, Finset.mem_coe.2
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcp, hc⟩)), rfl⟩
  have hgt : W' < span K (v '' ((s'ᶜ : Finset C) : Set C)) := by
    have hsub' : ((sᶜ : Finset C) : Set C) \ {q} ⊆ ((s'ᶜ : Finset C) : Set C) := fun c hc ↦ by
      simp only [s', Finset.coe_compl, Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase] at hc ⊢
      rintro (h | ⟨-, h⟩) <;> tauto
    have hp' : p ∈ (s'ᶜ : Finset C) := by simp [s', hpq]
    refine lt_of_le_of_ne (span_le.2 ?_) fun h ↦
      hp_notW (h ▸ subset_span ⟨p, hp', rfl⟩)
    rintro _ ⟨c, hc, rfl⟩
    by_cases hcq : c = q
    · subst hcq
      exact span_mono (Set.image_mono hsub') hqmem
    · exact subset_span ⟨c, hsub' ⟨hc, hcq⟩, rfl⟩
  exact absurd (finrank_lt_finrank_of_lt hgt)
    (not_lt.2 (hmax s' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'n, hspan'⟩)))

end ClassicalLanglands.Picard
