import Canon.Lemmas.DecompositionSpace.RecursiveShrink

/-!
# Collapsing a null family of shrinkable sets

A null family of pairwise disjoint compact sets in a compact metric space, each shrinking in null
families, is collapsed by a continuous surjection of the space onto itself which is the identity
off any prescribed open set containing the family and has no further identifications.
-/

open Set Metric Function

namespace DecompositionSpace

variable {X : Type*} [MetricSpace X]

/-- The pairs identified by a null family of compact sets form a closed set. -/
theorem isClosed_related_of_null {𝓐 : Set (Set X)} (hc : ∀ A ∈ 𝓐, IsCompact A)
    (hnull : ∀ δ : ℝ, 0 < δ → {A ∈ 𝓐 | δ ≤ diam A}.Finite) :
    IsClosed {p : X × X | p.1 = p.2 ∨ ∃ A ∈ 𝓐, p.1 ∈ A ∧ p.2 ∈ A} := by
  refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun p hp => ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_and] at hp
  set d := dist p.1 p.2 with hd
  have hd0 : 0 < d := dist_pos.mpr hp.1
  set F := ⋃ A ∈ {A ∈ 𝓐 | d / 2 ≤ diam A}, A ×ˢ A with hF
  have hFc : IsClosed F :=
    (hnull _ (half_pos hd0)).isClosed_biUnion fun A hA => ((hc A hA.1).prod (hc A hA.1)).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hFc.isOpen_compl p (by
    simp only [hF, mem_compl_iff, mem_iUnion₂, not_exists]
    exact fun A hA hpA => hp.2 A hA.1 hpA.1 hpA.2)
  refine ⟨min r (d / 4), lt_min hr (by positivity), fun q hq => ?_⟩
  have h1 : dist q.1 p.1 < d / 4 := (le_max_left _ _).trans_lt (hq.trans_le (min_le_right _ _))
  have h2 : dist q.2 p.2 < d / 4 := (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
  have hq12 : d / 2 < dist q.1 q.2 := by
    linarith [dist_triangle4 p.1 q.1 q.2 p.2, dist_comm p.1 q.1]
  rintro (he | ⟨A, hA, hq1, hq2⟩)
  · rw [he, dist_self] at hq12; linarith
  · refine hball (mem_ball.mpr (hq.trans_le (min_le_left _ _))) (mem_biUnion ⟨hA, ?_⟩ ⟨hq1, hq2⟩)
    linarith [dist_le_diam_of_mem (hc A hA).isBounded hq1 hq2]

/-- **Collapsing a null family.** Pairwise disjoint compact sets forming a null family, each
shrinking in null families, are the non-degenerate fibres of a continuous surjection of the space
to itself that fixes the complement of a prescribed neighbourhood of them. -/
theorem exists_collapse_of_null [CompactSpace X] {𝓐 : Set (Set X)}
    (hc : ∀ A ∈ 𝓐, IsCompact A) (hdisj : 𝓐.PairwiseDisjoint id)
    (hnull : ∀ δ : ℝ, 0 < δ → {A ∈ 𝓐 | δ ≤ diam A}.Finite)
    (hshr : ∀ A ∈ 𝓐, ShrinksInNullFamilies A) {W : Set X} (hW : IsOpen W)
    (hAW : ∀ A ∈ 𝓐, A ⊆ W) :
    ∃ q : X → X, Continuous q ∧ Surjective q ∧ EqOn q id Wᶜ ∧
      ∀ x y, q x = q y ↔ x = y ∨ ∃ A ∈ 𝓐, x ∈ A ∧ y ∈ A := by
  let s : Setoid X :=
    { r := fun x y => x = y ∨ ∃ A ∈ 𝓐, x ∈ A ∧ y ∈ A
      iseqv :=
        ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm fun ⟨A, hA, hx, hy⟩ => ⟨A, hA, hy, hx⟩,
          fun {x y z} h h' => by
            rcases h with rfl | ⟨A, hA, hx, hy⟩
            · exact h'
            rcases h' with rfl | ⟨B, hB, hy', hz⟩
            · exact Or.inr ⟨A, hA, hx, hy⟩
            · obtain rfl : A = B := hdisj.elim_set hA hB y hy hy'
              exact Or.inr ⟨A, hA, hx, hz⟩⟩ }
  have hs : IsClosed {p : X × X | s p.1 p.2} := isClosed_related_of_null hc hnull
  have := metrizableSpace_quotient hs
  let : MetricSpace (Quotient s) := TopologicalSpace.metrizableSpaceMetric (Quotient s)
  set π : X → Quotient s := Quotient.mk s with hπ
  have hπs : Surjective π := Quotient.mk_surjective
  have hfib : ∀ y, (π ⁻¹' {y}).Nontrivial → π ⁻¹' {y} ∈ 𝓐 := by
    intro y ⟨x, hx, x', hx', hne⟩
    obtain ⟨A, hA, hxA, -⟩ :=
      ((Quotient.exact (hx.trans hx'.symm) : s x x')).resolve_left hne
    have hcls : π ⁻¹' {y} = A := by
      ext z
      refine ⟨fun hz => ?_, fun hz => (Quotient.sound (Or.inr ⟨A, hA, hz, hxA⟩)).trans hx⟩
      rcases (Quotient.exact (hz.trans hx.symm) : s z x) with rfl | ⟨B, hB, hzB, hxB⟩
      · exact hxA
      · rwa [hdisj.elim_set hA hB x hxA hxB]
    rwa [hcls]
  have hnontriv : ∀ δ : ℝ, 0 < δ → ∀ y, δ ≤ diam (π ⁻¹' {y}) → (π ⁻¹' {y}).Nontrivial := by
    intro δ hδ y hy
    by_contra hn
    linarith [diam_subsingleton (not_nontrivial_iff.mp hn)]
  obtain ⟨G, -, hG⟩ := exists_homeomorph_near_of_null (f := π) continuous_quotient_mk' hπs
    (fun δ hδ => Set.Finite.of_finite_image
      ((hnull δ hδ).subset (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨hfib y (hnontriv δ hδ y hy), hy⟩))
      (fun y _ y' _ he => by
        obtain ⟨x, rfl⟩ := hπs y
        exact (Set.ext_iff.mp he x).mp rfl))
    (fun y hy => hshr _ (hfib y hy)) hW.isClosed_compl
    (fun y hy => disjoint_compl_left_iff_subset.mpr (hAW _ (hfib y hy))) one_pos
  refine ⟨G.symm ∘ π, G.symm.continuous.comp continuous_quotient_mk',
    G.symm.surjective.comp hπs, fun x hx => ?_, fun x y => ?_⟩
  · rw [comp_apply, G.symm_apply_eq]; exact (hG hx).symm
  · simp only [comp_apply, G.symm.injective.eq_iff]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A single set that shrinks in null families is collapsed by a continuous surjection of the
space to itself which fixes the complement of a prescribed neighbourhood. -/
theorem exists_collapse [CompactSpace X] {A : Set X} (hA : IsCompact A)
    (hshr : ShrinksInNullFamilies A) {W : Set X} (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ q : X → X, Continuous q ∧ Surjective q ∧ EqOn q id Wᶜ ∧
      ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) := by
  obtain ⟨q, hq, hqs, hqW, hqr⟩ := exists_collapse_of_null (𝓐 := {A}) (by simpa using hA)
    (pairwiseDisjoint_singleton _ _) (fun δ _ => (finite_singleton A).subset fun _ h => h.1)
    (by simpa using hshr) hW (by simpa using hAW)
  exact ⟨q, hq, hqs, hqW, fun x y => by simpa using hqr x y⟩

/-- **Shrinking in stages, with the collapse constructed.** A compact set `K` containing a
nonempty set `A` shrinks in null families once `A` does and `K` does after every collapse of
`A` supported in a neighbourhood `W`. -/
theorem shrinksInNullFamilies_of_forall_collapse [CompactSpace X] {A K : Set X}
    (hA : IsCompact A) (hAne : A.Nonempty) (hshr : ShrinksInNullFamilies A) (hK : IsCompact K)
    (hAK : A ⊆ K) {W : Set X} (hW : IsOpen W) (hAW : A ⊆ W)
    (hqK : ∀ q : X → X, Continuous q → Surjective q → EqOn q id Wᶜ →
      (∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) → ShrinksInNullFamilies (q '' K)) :
    ShrinksInNullFamilies K := by
  obtain ⟨q, hq, hqs, hqW, hqr⟩ := exists_collapse hA hshr hW hAW
  obtain ⟨a, ha⟩ := hAne
  have hpre : q ⁻¹' {q a} = A := by
    ext x
    rw [mem_preimage, mem_singleton_iff, hqr]
    exact ⟨fun h => h.elim (fun he => he ▸ ha) And.left, fun hx => Or.inr ⟨hx, ha⟩⟩
  refine shrinksInNullFamilies_of_collapse hq hqs (a := q a) (fun x x' he hne => ?_)
    (by rwa [hpre]) hK (by rwa [hpre]) (hqK q hq hqs hqW hqr)
  exact ((hqr x x').mp he).resolve_right fun h => hne ((hqr x a).mpr (Or.inr ⟨h.1, ha⟩))

end DecompositionSpace
