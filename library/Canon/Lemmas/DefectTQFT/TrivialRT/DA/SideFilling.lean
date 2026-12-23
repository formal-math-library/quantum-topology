import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.DefectTQFT.Orbifold.Filling
import Canon.Lemmas.DefectTQFT.Orbifold.LinkModel

/-!
# A side of a move fills the common boundary of the two sides

For disjoint nonempty sets `A` and `Q` with `n + 2` members together, the faces of the simplex on
them that omit a member of `A` fill the join of the boundaries of `A` and `Q`, and the signs of
the boundary of the simplex orient this filling.

## Main results

* `DefectTQFT.isSphere_join_boundaries`: the join of two boundaries of simplices is a sphere.
* `DefectTQFT.exists_isCycleSigns_boundary`: the signs of the boundary of a simplex are a cycle.
* `DefectTQFT.isFilling_side`: the filling.
* `DefectTQFT.exists_isOrientation_side`: its orientation and the boundary values.
-/

open Finset Pachner

namespace DefectTQFT

/-- The join of the boundaries of two disjoint simplices is a sphere. -/
theorem isSphere_join_boundaries {V : Type*} [DecidableEq V] [Infinite V] {A Q : Finset V}
    (hd : Disjoint A Q) (hA : A.Nonempty) (hQ : Q.Nonempty) {d : ℕ}
    (hcard : A.card + Q.card = d + 2) {B : Set (Finset V)}
    (hB : ∀ t, t ∈ B ↔ t ⊆ A ∪ Q ∧ ¬A ⊆ t ∧ ¬Q ⊆ t) : IsSphere d B := by
  obtain ⟨o, ho⟩ := Infinite.exists_notMem_finset (A ∪ Q)
  have hoA : o ∉ A := fun h => ho (mem_union_left _ h)
  have hU : (A ∪ Q).card = d + 1 + 1 := by rw [card_union_of_disjoint hd, hcard]
  have hfin := isFiniteComplex_boundary (hA.mono subset_union_left : (A ∪ Q).Nonempty)
  have hch := chain_exchange_singleton_of_join hfin hA (P := {Q}) (D := d + 1)
    (by simp [Set.PairwiseDisjoint, Set.Pairwise]) (by simpa using hd)
    (by simpa using (by omega : A.card + Q.card = d + 1 + 1))
    (fun t ht => by
      simp only [mem_boundary, singleton_biUnion, id_eq, mem_singleton, forall_eq]
      constructor
      · rintro ⟨hsub, hne⟩
        refine ⟨fun x hx => (mem_union.1 (hsub (mem_union_right _ hx))).resolve_left
          fun h => disjoint_left.1 ht h hx, fun h => hne (union_subset_union_right h)⟩
      · rintro ⟨hsub, hne⟩
        refine ⟨union_subset_union_right hsub, fun h => hne fun x hx => ?_⟩
        exact (mem_union.1 (h (mem_union_right _ hx))).resolve_left
          fun h' => disjoint_right.1 hd hx h')
    (a := o) (fun t ht hot => ho ((mem_boundary.1 ht).1 hot)) (by simpa using ho)
  have hsph : IsSphere (d + 1) (exchange (boundary (A ∪ Q)) A {o}) := ⟨A ∪ Q, hU, hch⟩
  have hAm : A ∈ boundary (A ∪ Q) := mem_boundary.2 ⟨subset_union_left, fun h => by
    obtain ⟨q, hq⟩ := hQ
    exact disjoint_right.1 hd hq (h (mem_union_right _ hq))⟩
  have hom : {o} ∈ exchange (boundary (A ∪ Q)) A {o} := by
    refine ⟨fun h => hoA ?_, Or.inr (by simpa using hAm)⟩
    obtain ⟨a, ha⟩ := hA
    exact mem_singleton.1 (h ha) ▸ ha
  have h := hsph.hasSphereLinks o hom
  rw [Nat.add_sub_cancel] at h
  suffices e : Pachner.link (exchange (boundary (A ∪ Q)) A {o}) {o} = B from e ▸ h
  ext t
  rw [mem_link, mem_exchange, hB, disjoint_singleton_left]
  constructor
  · rintro ⟨hot, hAt, hm | hm⟩
    · exact absurd ((mem_boundary.1 hm).1 (mem_union_left _ (mem_singleton_self o))) ho
    · obtain ⟨hsub, hne⟩ := mem_boundary.1 hm
      refine ⟨fun x hx => hsub (mem_union_right _ (mem_sdiff.2 ⟨mem_union_right _ hx,
        fun e => hot (mem_singleton.1 e ▸ hx)⟩)), fun h => hAt (h.trans subset_union_right),
        fun h => hne (union_subset subset_union_left fun x hx => mem_union_right _
          (mem_sdiff.2 ⟨mem_union_right _ (h hx),
            fun e => hot (mem_singleton.1 e ▸ h hx)⟩))⟩
  · rintro ⟨hsub, hAt, hQt⟩
    have hot : o ∉ t := fun h => ho (hsub h)
    refine ⟨hot, fun h => hAt fun x hx => (mem_union.1 (h hx)).resolve_left
      fun e => hoA (mem_singleton.1 e ▸ hx), Or.inr (mem_boundary.2 ⟨?_, ?_⟩)⟩
    · refine union_subset subset_union_left fun x hx => ?_
      obtain ⟨hx, hxo⟩ := mem_sdiff.1 hx
      exact hsub ((mem_union.1 hx).resolve_left hxo)
    · refine fun h => hQt fun x hx => ?_
      rcases mem_union.1 (h (mem_union_right _ hx)) with hx' | hx'
      · exact absurd hx' (disjoint_right.1 hd hx)
      · exact (mem_union.1 (mem_sdiff.1 hx').1).resolve_left (mem_sdiff.1 hx').2

/-- The induced signs on the boundary of the simplex on `0, …, N + 1` form a cycle. -/
theorem exists_isCycleSigns_boundary (N : ℕ) (e : ℤˣ) :
    ∃ ω, IsCycleSigns N (boundary (range (N + 2)))
      (fun F => e * (-1) ^ ((range (N + 2) \ F).sum id)) ω := by
  classical
  have he : Function.Injective (fun i : Fin (N + 2) => (i : ℕ)) := Fin.val_injective
  have hb := Away.isTopCycle_simplexCycle he
  rw [show univ.image (fun i : Fin (N + 2) => (i : ℕ)) = range (N + 2) by
    ext x; simp [Fin.exists_iff]] at hb
  change Away.IsTopCycle N (boundary (range (N + 2))) _ at hb
  obtain ⟨σ₁, hσ₁⟩ := exists_isCycleSigns hb fun g hg hm => by
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (N + 2)),
        (fun i : Fin (N + 1) => ((σ i.succ : Fin (N + 2)) : ℕ)) = g := by
      have hlt : ∀ i, g i < N + 2 := fun i =>
        mem_range.1 ((mem_boundary.1 hm).1 (mem_image_of_mem g (mem_univ i)))
      obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
        (s := univ.image fun i => (⟨g i, hlt i⟩ : Fin (N + 2)))
        (t := (univ : Finset (Fin (N + 2))))
        (lt_of_le_of_lt card_image_le (by simp))
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1
        ((Fin.cons_injective_iff (x₀ := z) (x := fun i => (⟨g i, hlt i⟩ : Fin (N + 2)))).2
          ⟨by simpa [eq_comm] using hz, fun a b hab => hg (congrArg Fin.val hab)⟩)),
        funext fun i => by simp⟩
    rw [Away.simplexCycle, sum_eq_single σ, if_pos hσ, Int.units_natAbs]
    · intro τ _ hτ
      refine if_neg fun hh => hτ (Equiv.ext (Fin.cases ?_ fun j =>
        he ((congrFun hh j).trans (congrFun hσ j).symm)))
      obtain ⟨j, hj⟩ := τ.surjective (σ 0)
      induction j using Fin.cases with
      | zero => exact hj
      | succ j => exact absurd (σ.injective ((he ((congrFun hh j).trans
          (congrFun hσ j).symm)).symm.trans hj)) (Fin.succ_ne_zero j)
    · exact fun hh => absurd (mem_univ _) hh
  obtain ⟨o₁, ho₁⟩ := hσ₁.exists_boundary_range
  refine ⟨fun g => ((e * o₁ : ℤˣ) : ℤ) * _,
    ⟨⟨fun g hg => hσ₁.mem_of_ne_zero g (right_ne_zero_of_mul hg),
      hσ₁.finite.subset fun g hg => right_ne_zero_of_mul hg,
      fun g τ => by rw [hσ₁.alternating g τ]; ring,
      fun h => by rw [← mul_finsum, hσ₁.boundary h, mul_zero]⟩,
    fun g hg hm => ?_⟩⟩
  rw [← hσ₁.natSign_eq g hg hm, ← Units.val_mul]
  refine congrArg Units.val ?_
  obtain ⟨i, hi, -, he'⟩ := exists_erase_of_mem_boundary (d := N + 1) (card_range _) hm
  have hi' : univ.image g = (range (N + 2)).erase i :=
    he' (by simp [card_image_of_injective _ hg])
  rw [natSign, natSign, toFinset_ofFn, hi', ho₁ i (mem_range.1 hi), sdiff_erase_self hi,
    sum_singleton, id_eq, show e * o₁ * (o₁ * (-1) ^ i *
        (-1) ^ inversions (List.ofFn g)) = o₁ * o₁ * (e * (-1) ^ i *
        (-1) ^ inversions (List.ofFn g)) by ac_rfl, Int.units_mul_self, one_mul]

variable {n : ℕ} {A Q : Finset ℕ} {B K : Set (Finset ℕ)}

/-- **A side of a move is a filling** of the common boundary. -/
theorem isFilling_side (hd : Disjoint A Q) (hA : A.Nonempty) (hQ : Q.Nonempty)
    (hcard : A.card + Q.card = n + 2) (hK : ∀ t, t ∈ K ↔ t ⊆ A ∪ Q ∧ ¬A ⊆ t)
    (hB : ∀ t, t ∈ B ↔ t ⊆ A ∪ Q ∧ ¬A ⊆ t ∧ ¬Q ⊆ t) : IsFilling n B K := by
  have hU : (A ∪ Q).card = n + 2 := by rw [card_union_of_disjoint hd, hcard]
  have hKfin : IsFiniteComplex K := ⟨(hK _).2 ⟨empty_subset _, fun h =>
      hA.ne_empty (subset_empty.1 h)⟩,
    fun hs hts => (hK _).2 ⟨hts.trans ((hK _).1 hs).1, fun h => ((hK _).1 hs).2 (h.trans hts)⟩,
    ⟨A ∪ Q, fun t ht => ((hK t).1 ht).1⟩⟩
  have hBfin : IsFiniteComplex B := ⟨(hB _).2 ⟨empty_subset _, fun h =>
      hA.ne_empty (subset_empty.1 h), fun h => hQ.ne_empty (subset_empty.1 h)⟩,
    fun hs hts => (hB _).2 ⟨hts.trans ((hB _).1 hs).1, fun h => ((hB _).1 hs).2.1 (h.trans hts),
      fun h => ((hB _).1 hs).2.2 (h.trans hts)⟩,
    ⟨A ∪ Q, fun t ht => ((hB t).1 ht).1⟩⟩
  have hsplit : ∀ {t : Finset ℕ}, t ⊆ A ∪ Q → (A \ t).card + (Q \ t).card + t.card = n + 2 :=
    fun {t} ht => by
      rw [← card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset), ← union_sdiff_distrib,
        card_sdiff_add_card_eq_card ht, hU]
  have hlink : ∀ {t : Finset ℕ}, t ⊆ A ∪ Q → ∀ s, s ∈ Pachner.link K t ↔
      s ⊆ A \ t ∪ Q \ t ∧ ¬A \ t ⊆ s := fun {t} ht s => by
    rw [mem_link, hK, union_subset_iff, ← union_sdiff_distrib, subset_sdiff,
      show (¬A ⊆ t ∪ s) ↔ ¬A \ t ⊆ s from not_congr sdiff_le_iff.symm]
    exact ⟨fun ⟨h, ⟨_, h'⟩, h''⟩ => ⟨⟨h', h.symm⟩, h''⟩,
      fun ⟨⟨h', h⟩, h''⟩ => ⟨h.symm, ⟨ht, h'⟩, h''⟩⟩
  have hlinkB : ∀ {t : Finset ℕ}, t ⊆ A ∪ Q → ∀ s, s ∈ Pachner.link B t ↔
      s ⊆ A \ t ∪ Q \ t ∧ ¬A \ t ⊆ s ∧ ¬Q \ t ⊆ s := fun {t} ht s => by
    rw [mem_link, hB, union_subset_iff, ← union_sdiff_distrib, subset_sdiff,
      show (¬A ⊆ t ∪ s) ↔ ¬A \ t ⊆ s from not_congr sdiff_le_iff.symm,
      show (¬Q ⊆ t ∪ s) ↔ ¬Q \ t ⊆ s from not_congr sdiff_le_iff.symm]
    exact ⟨fun ⟨h, ⟨_, h'⟩, h''⟩ => ⟨⟨h', h.symm⟩, h''⟩,
      fun ⟨⟨h', h⟩, h''⟩ => ⟨h.symm, ⟨ht, h'⟩, h''⟩⟩
  refine ⟨hKfin, hBfin, fun t ht => (hK t).2 ⟨((hB t).1 ht).1, ((hB t).1 ht).2.1⟩,
    fun t ht => ?_, fun t ht htB => ?_, fun t ht hne => ?_, fun t ht hne => ?_⟩
  · obtain ⟨hsub, hAt⟩ := (hK t).1 ht
    have := hsplit hsub
    have := (sdiff_nonempty.2 hAt).card_pos
    omega
  · obtain ⟨hsub, hAt⟩ := (hK t).1 ht
    have hQt : Q \ t = ∅ := sdiff_eq_empty_iff_subset.2
      (not_not.1 fun h => htB ((hB t).2 ⟨hsub, hAt, h⟩))
    have e : Pachner.link K t = boundary (A \ t) := by
      ext s
      rw [hlink hsub, hQt, union_empty, mem_boundary]
    rw [e]
    refine isSphere_boundary ?_
    have h := hsplit hsub
    rw [hQt, card_empty] at h
    have := (sdiff_nonempty.2 hAt).card_pos
    omega
  · obtain ⟨hsub, hAt, hQt⟩ := (hB t).1 ht
    have h := hsplit hsub
    have := (sdiff_nonempty.2 hAt).card_pos
    have := (sdiff_nonempty.2 hQt).card_pos
    exact ⟨by omega, isSphere_join_boundaries (hd.mono sdiff_subset sdiff_subset)
      (sdiff_nonempty.2 hAt) (sdiff_nonempty.2 hQt) (by omega) (hlinkB hsub)⟩
  · obtain ⟨hsub, hAt, hQt⟩ := (hB t).1 ht
    obtain ⟨d, hdU⟩ := Infinite.exists_notMem_finset (A ∪ Q)
    set A' := A \ t
    set Q' := Q \ t
    set L := Pachner.link B t
    have hd' : Disjoint A' Q' := hd.mono sdiff_subset sdiff_subset
    have hA' : A'.Nonempty := sdiff_nonempty.2 hAt
    have hQ' : Q'.Nonempty := sdiff_nonempty.2 hQt
    have hdL : ∀ s ∈ L, d ∉ s := fun s hs h =>
      hdU (union_subset_union sdiff_subset sdiff_subset (((hlinkB hsub s).1 hs).1 h))
    have hdQ : d ∉ Q' := fun h => hdU (mem_union_right _ (mem_sdiff.1 h).1)
    have hQL : Q' ∉ L := fun h => ((hlinkB hsub _).1 h).2.2 subset_rfl
    have hmemC : ∀ s, s ∈ coneOn d L ↔ s.erase d ∈ L := fun s => Iff.rfl
    have hex : IsExchange (coneOn d L) {d} Q' := by
      refine ⟨singleton_nonempty d, hQ', disjoint_singleton_left.2 hdQ, ?_, ?_,
        fun s hds hQs hm => ?_⟩
      · rw [hmemC, erase_singleton, hlinkB hsub]
        exact ⟨empty_subset _, fun h => hA'.ne_empty (subset_empty.1 h),
          fun h => hQ'.ne_empty (subset_empty.1 h)⟩
      · rw [hmemC, erase_eq_of_notMem hdQ]
        exact hQL
      · rw [disjoint_singleton_left] at hds
        have he : ({d} ∪ s \ Q').erase d = s \ Q' := by
          rw [← insert_eq, erase_insert fun h => hds (mem_sdiff.1 h).1]
        rw [hmemC, he, hlinkB hsub] at hm
        rw [hmemC, ← insert_eq, erase_insert hds, hlinkB hsub]
        refine ⟨fun x hx => ?_, fun h => hm.2.1 (subset_sdiff.2 ⟨h, hd'⟩), hQs⟩
        by_cases hxQ : x ∈ Q'
        · exact mem_union_right _ hxQ
        · exact hm.1 (mem_sdiff.2 ⟨hx, hxQ⟩)
    refine ⟨d, hdL, Relation.ReflTransGen.single
      ⟨isFiniteComplex_coneOn (hBfin.link ht) d, Or.inl ⟨{d}, Q', hex,
        fun h => hdL _ h (mem_singleton_self d), hQL, ?_⟩⟩⟩
    ext s
    rw [mem_exchange, singleton_subset_iff, hlink hsub]
    constructor
    · rintro ⟨hs, hne⟩
      have hds : d ∉ s := fun h => hdU (union_subset_union sdiff_subset sdiff_subset (hs h))
      refine ⟨hds, Or.inr ?_⟩
      rw [hmemC, ← insert_eq, erase_insert fun h => hds (mem_sdiff.1 h).1, hlinkB hsub]
      refine ⟨sdiff_subset.trans hs, fun h => hne (h.trans sdiff_subset), fun h => ?_⟩
      obtain ⟨q, hq⟩ := hQ'
      exact (mem_sdiff.1 (h hq)).2 hq
    · rintro ⟨hds, hm | hm⟩
      · rw [hmemC, erase_eq_of_notMem hds, hlinkB hsub] at hm
        exact ⟨hm.1, hm.2.1⟩
      · rw [hmemC, ← insert_eq, erase_insert fun h => hds (mem_sdiff.1 h).1, hlinkB hsub] at hm
        refine ⟨fun x hx => ?_, fun h => hm.2.1 (subset_sdiff.2 ⟨h, hd'⟩)⟩
        by_cases hxQ : x ∈ Q'
        · exact mem_union_right _ hxQ
        · exact hm.1 (mem_sdiff.2 ⟨hx, hxQ⟩)

/-- A cycle of signs on the boundary of the simplex orients a side; at a ridge of the common
boundary its value puts the missing vertex of the opposite side first. -/
theorem exists_isOrientation_side (hd : Disjoint A Q) (hcard : A.card + Q.card = n + 2)
    (hK : ∀ t, t ∈ K ↔ t ⊆ A ∪ Q ∧ ¬A ⊆ t)
    (hB : ∀ t, t ∈ B ↔ t ⊆ A ∪ Q ∧ ¬A ⊆ t ∧ ¬Q ⊆ t) {σ : Finset ℕ → ℤˣ}
    {ω : (Fin (n + 1) → ℕ) → ℤ} (h : IsCycleSigns n (boundary (A ∪ Q)) σ ω) :
    ∃ α, IsOrientation n B K α ∧
      (∀ g, Function.Injective g → univ.image g ∈ K →
        ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = α g) ∧
      ∀ f : Fin n → ℕ, Function.Injective f → univ.image f ∈ B →
        ∑ᶠ y, α (Fin.cons y f) = ((natSign (fun F => natSign σ
          ((Q \ F).sort (· ≤ ·) ++ F.sort (· ≤ ·))) (List.ofFn f) : ℤˣ) : ℤ) := by
  classical
  have hsubK : ∀ {t}, t ∈ K → t.card = n + 1 → t ∈ boundary (A ∪ Q) := fun {t} ht hc => by
    refine mem_boundary.2 ⟨((hK t).1 ht).1, fun h => ?_⟩
    have := card_le_card h
    rw [card_union_of_disjoint hd] at this
    omega
  let α : (Fin (n + 1) → ℕ) → ℤ := fun g => if univ.image g ∈ K then ω g else 0
  have hval : ∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = α g := fun g hg hm => by
    rw [h.natSign_eq g hg (hsubK hm (by simp [card_image_of_injective _ hg]))]
    exact (if_pos hm).symm
  refine ⟨α, ⟨fun g hg => ?_, h.finite.subset fun g hg => ?_, fun g hg hm => ?_, fun g τ => ?_,
    fun f hf => ?_⟩, hval, fun f hf hm => ?_⟩
  · have hm : univ.image g ∈ K := by
      by_contra hm
      exact hg (if_neg hm)
    exact ⟨(h.mem_of_ne_zero g fun e => hg ((if_pos hm).trans e)).1, hm⟩
  · refine fun e => hg ?_
    change (if univ.image g ∈ K then ω g else 0) = 0
    rw [show ω g = 0 from e, ite_self]
  · rw [← hval g hg hm, Int.units_natAbs]
  · have e : univ.image (g ∘ τ) = univ.image g := by
      rw [← image_image, image_univ_equiv]
    simp only [α, e, h.alternating g τ]
    split_ifs <;> simp
  · have e : ∀ x, univ.image (Fin.cons x f : Fin (n + 1) → ℕ) = insert x (univ.image f) :=
      fun x => by
        ext y
        simp [Fin.exists_fin_succ, eq_comm]
    by_cases hAf : A ⊆ univ.image f
    · refine finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun hx => ((hK _).1 hx).2 ?_
      rw [e]
      exact hAf.trans (subset_insert _ _)
    · refine (finsum_congr fun x => ?_).trans (h.boundary f)
      change (if univ.image (Fin.cons x f : Fin (n + 1) → ℕ) ∈ K then ω (Fin.cons x f) else 0) = _
      split_ifs with hx
      · rfl
      · by_contra hne
        obtain ⟨-, hmem⟩ := h.mem_of_ne_zero _ fun e => hne e.symm
        rw [e] at hx hmem
        obtain ⟨hsub, hnU⟩ := mem_boundary.1 hmem
        have hA : A ⊆ insert x (univ.image f) := not_not.1 fun hA => hx ((hK _).2 ⟨hsub, hA⟩)
        refine hf ((hB _).2 ⟨(subset_insert _ _).trans hsub, hAf, fun hQ => ?_⟩)
        exact hnU (union_subset hA (hQ.trans (subset_insert _ _)))
  · obtain ⟨hsub, hAf, hQf⟩ := (hB _).1 hm
    have hfc : (univ.image f).card = n := by simp [card_image_of_injective _ hf]
    have hs := hsub
    have hcnt : (A \ univ.image f).card + (Q \ univ.image f).card + n = n + 2 := by
      rw [← card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset), ← union_sdiff_distrib]
      conv_lhs => arg 2; rw [← hfc]
      rw [card_sdiff_add_card_eq_card hs, card_union_of_disjoint hd, hcard]
    have hA1 := (sdiff_nonempty.2 hAf).card_pos
    have hQ1 := (sdiff_nonempty.2 hQf).card_pos
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (Q \ univ.image f).card = 1 by omega)
    obtain ⟨hqQ, hqf⟩ := mem_sdiff.1 (hq.symm ▸ mem_singleton_self q : q ∈ Q \ univ.image f)
    have hcons : univ.image (Fin.cons q f : Fin (n + 1) → ℕ) = insert q (univ.image f) := by
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
    have hqK : insert q (univ.image f) ∈ K := (hK _).2
      ⟨insert_subset (mem_union_right _ hqQ) hsub, fun h' => hAf fun a ha =>
        (mem_insert.1 (h' ha)).resolve_left fun e => disjoint_left.1 hd ha (e ▸ hqQ)⟩
    have hinj : Function.Injective (Fin.cons q f : Fin (n + 1) → ℕ) :=
      Fin.cons_injective_iff.2 ⟨by simpa [mem_image, eq_comm] using hqf, hf⟩
    rw [finsum_eq_single _ q fun y hy => ?_, ← hval _ hinj (hcons ▸ hqK), List.ofFn_cons]
    · refine congrArg Units.val ?_
      have hl := List.nodup_ofFn.2 hf
      rw [← natSign_cons_shift σ hl]
      unfold natSign
      simp only [toFinset_ofFn, hq, sort_singleton, List.singleton_append]
    · by_contra hne
      have hmem : univ.image (Fin.cons y f : Fin (n + 1) → ℕ) ∈ K := by
        by_contra hm'
        exact hne (if_neg hm')
      obtain ⟨hinj', -⟩ := h.mem_of_ne_zero _ fun e => hne ((if_pos hmem).trans e)
      have e : univ.image (Fin.cons y f : Fin (n + 1) → ℕ) = insert y (univ.image f) := by
        ext z
        simp [Fin.exists_fin_succ, eq_comm]
      rw [e] at hmem
      obtain ⟨hsub', hA'⟩ := (hK _).1 hmem
      have hyf : y ∉ univ.image f := by
        simpa [mem_image, eq_comm] using (Fin.cons_injective_iff.1 hinj').1
      rcases mem_union.1 (hsub' (mem_insert_self y _)) with hyA | hyQ
      · obtain ⟨a, ha⟩ := card_eq_one.1 (show (A \ univ.image f).card = 1 by omega)
        refine hA' fun x hx => ?_
        by_cases hxf : x ∈ univ.image f
        · exact mem_insert_of_mem hxf
        · have hx1 : x = a := mem_singleton.1 (ha ▸ mem_sdiff.2 ⟨hx, hxf⟩)
          have hy1 : y = a := mem_singleton.1 (ha ▸ mem_sdiff.2 ⟨hyA, hyf⟩)
          rw [hx1, ← hy1]
          exact mem_insert_self _ _
      · exact hy (mem_singleton.1 (hq ▸ mem_sdiff.2 ⟨hyQ, hyf⟩))

end DefectTQFT
