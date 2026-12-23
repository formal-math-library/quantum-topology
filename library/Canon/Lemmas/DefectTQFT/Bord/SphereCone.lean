/-
A decorated join of spheres as two cones on the join one dimension lower.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cone
import Canon.Lemmas.DefectTQFT.Bord.MapLaws

/-!
# The two cones of a join of spheres

The join of the boundary of the simplex on `0, …, i` with a sphere `S` is the union of the cone at
the vertex `i` and of the simplices that miss `i`; the second half is, after subdivision at the
barycentre of the opposite facet, the first with all orientations reversed.

* `DefectTQFT.StratifiedComplex.restrict`: the subcomplex of the simplices with a property.
* `DefectTQFT.StratifiedComplex.link_topCone`: the link of the apex is the smaller join.
* `DefectTQFT.StratifiedComplex.exists_iso_reverse_topCone_botCone`: the retriangulation.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- The shuffle sign of a disjoint union on the left is the product of the two. -/
theorem shuffleSign_union_left {s s' t : Finset ℕ} (h : Disjoint s s') :
    shuffleSign (s ∪ s') t = shuffleSign s t * shuffleSign s' t := by
  rw [shuffleSign, shuffleSign, shuffleSign, ← pow_add, union_product, filter_union,
    card_union_of_disjoint]
  exact disjoint_filter_filter (disjoint_product.2 (Or.inl h))

/-- The shuffle sign with one more element on the right. -/
theorem shuffleSign_insert_right {s t : Finset ℕ} {a : ℕ} (h : a ∉ t) :
    shuffleSign s (insert a t) = shuffleSign s t * shuffleSign s {a} := by
  rw [shuffleSign, shuffleSign, shuffleSign, ← pow_add, insert_eq, product_union, filter_union,
    card_union_of_disjoint, add_comm]
  exact disjoint_filter_filter (disjoint_product.2 (Or.inr (disjoint_singleton_left.2 h)))

/-- The sign of moving one element past a set counts the larger elements. -/
theorem shuffleSign_singleton_right (s : Finset ℕ) (a : ℕ) :
    shuffleSign s {a} = (-1) ^ (s.filter (a < ·)).card := by
  rw [shuffleSign]
  congr 1
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_) fun b hb => ?_
  · obtain ⟨hp, hlt⟩ := mem_filter.1 hp
    obtain ⟨hps, hpa⟩ := mem_product.1 hp
    exact mem_filter.2 ⟨hps, mem_singleton.1 hpa ▸ hlt⟩
  · refine Prod.ext h ?_
    rw [mem_singleton.1 (mem_product.1 (mem_filter.1 hp).1).2,
      mem_singleton.1 (mem_product.1 (mem_filter.1 hq).1).2]
  · exact ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨(mem_filter.1 hb).1, mem_singleton_self a⟩,
      (mem_filter.1 hb).2⟩, rfl⟩

/-- Two different numbers stand in one of the two orders. -/
theorem shuffleSign_singleton_swap {a b : ℕ} (h : a ≠ b) :
    shuffleSign {a} {b} = -shuffleSign {b} {a} := by
  rcases h.lt_or_gt with h | h <;> simp [shuffleSign, filter_singleton, h, h.not_gt]

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

open Classical in
/-- The subcomplex of the simplices with the property `p`, which passes to faces. -/
def restrict (P : StratifiedComplex L c) (p : Finset ℕ → Prop)
    (hp : ∀ ⦃s t : Finset ℕ⦄, s ∈ P.faces → p s → t ⊆ s → t.Nonempty → p t) :
    StratifiedComplex L c where
  label s := if p s then P.label s else none
  label_empty := by simp [P.label_empty]
  finite_faces := P.finite_faces.subset fun s hs => by
    simp only [Set.mem_ofPred_eq] at hs ⊢
    split_ifs at hs
    · exact hs
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · rw [if_pos (hp hs h hts ht)]
      exact P.isSome_of_subset hs hts ht
    · simp at hs
  card_le s x hx := by
    split_ifs at hx
    exact P.card_le hx
  orient s := if p s then P.orient s else 1
  orient_eq_one s h := by
    split_ifs with hs
    · exact P.orient_eq_one s fun x hx => h x (by rw [if_pos hs, hx])
    · rfl

theorem mem_faces_restrict {P : StratifiedComplex L c} {p : Finset ℕ → Prop} {hp}
    {s : Finset ℕ} : s ∈ (P.restrict p hp).faces ↔ s ∈ P.faces ∧ p s := by
  classical
  change (if p s then P.label s else none).isSome ↔ _
  split_ifs with h <;> simp [h, mem_faces]

theorem sub_restrict (P : StratifiedComplex L c) (p : Finset ℕ → Prop) (hp) :
    Sub (P.restrict p hp) P := by
  classical
  refine ⟨fun s hs => (if_pos (mem_faces_restrict.1 hs).2).symm,
    fun s hs => (if_pos (mem_faces_restrict.1 hs.mem_faces).2).symm⟩

theorem image_oddPart (u : Finset ℕ) :
    (oddPart u).image (2 * · + 1) = u.filter fun w => w % 2 = 1 := by
  ext w
  simp only [oddPart, mem_image, mem_filter]
  refine ⟨?_, fun h => ⟨w / 2, ⟨w, h, rfl⟩, by omega⟩⟩
  rintro ⟨_, ⟨a, ⟨ha, ha'⟩, rfl⟩, rfl⟩
  rw [show 2 * (a / 2) + 1 = a by omega]
  exact ⟨ha, ha'⟩

theorem image_evenPart (u : Finset ℕ) :
    (evenPart u).image (2 * ·) = u.filter fun w => w % 2 = 0 := by
  ext w
  simp only [evenPart, mem_image, mem_filter]
  refine ⟨?_, fun h => ⟨w / 2, ⟨w, h, rfl⟩, by omega⟩⟩
  rintro ⟨_, ⟨a, ⟨ha, ha'⟩, rfl⟩, rfl⟩
  rw [show 2 * (a / 2) = a by omega]
  exact ⟨ha, ha'⟩

theorem mem_evenPart {u : Finset ℕ} {k : ℕ} : k ∈ evenPart u ↔ 2 * k ∈ u := by
  simp only [evenPart, mem_image, mem_filter]
  refine ⟨?_, fun h => ⟨2 * k, ⟨h, by omega⟩, by omega⟩⟩
  rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
  rwa [show 2 * (a / 2) = a by omega]

theorem mem_oddPart {u : Finset ℕ} {k : ℕ} : k ∈ oddPart u ↔ 2 * k + 1 ∈ u := by
  simp only [oddPart, mem_image, mem_filter]
  refine ⟨?_, fun h => ⟨2 * k + 1, ⟨h, by omega⟩, by omega⟩⟩
  rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
  rwa [show 2 * (a / 2) + 1 = a by omega]

theorem oddPart_insert_two_mul (u : Finset ℕ) (k : ℕ) :
    oddPart (insert (2 * k) u) = oddPart u := by
  ext m
  simp [mem_oddPart, show 2 * m + 1 ≠ 2 * k by omega]

theorem evenPart_insert_two_mul (u : Finset ℕ) (k : ℕ) :
    evenPart (insert (2 * k) u) = insert k (evenPart u) := by
  ext m
  simp [mem_evenPart]

section Join

variable (x : Σ i, L i) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1))

theorem label_joinSphere_one (u : Finset ℕ) :
    (joinSphere 1 x o S).label u = if u = ∅ ∨ ¬ evenPart u ⊂ range (x.1 + 1) then none
      else if oddPart u = ∅ then some x else S.label (oddPart u) := by
  change joinLabel 1 x S u = _
  unfold joinLabel
  rw [show (x.1 : ℕ) + 1 - 1 + 1 = x.1 + 1 by omega,
    if_congr (or_congr_right (or_iff_left (Nat.not_lt.2 (Nat.le_add_left 1 x.1)))) rfl rfl]

theorem label_joinSphere_two (hi : 1 ≤ (x.1 : ℕ)) (u : Finset ℕ) :
    (joinSphere 2 x o S).label u = if u = ∅ ∨ ¬ evenPart u ⊂ range x.1 then none
      else if oddPart u = ∅ then some x else S.label (oddPart u) := by
  change joinLabel 2 x S u = _
  unfold joinLabel
  rw [show (x.1 : ℕ) + 1 - 2 + 1 = x.1 by omega,
    if_congr (or_congr_right (or_iff_left (Nat.not_lt.2 (by omega)))) rfl rfl]

theorem insert_mem_of_subset {s t : Finset ℕ}
    (hs : insert (2 * (x.1 : ℕ)) s ∈ (joinSphere 1 x o S).faces) (hts : t ⊆ s) :
    insert (2 * (x.1 : ℕ)) t ∈ (joinSphere 1 x o S).faces :=
  (joinSphere 1 x o S).isSome_of_subset hs (insert_subset_insert _ hts) (insert_nonempty _ _)

/-- The cone at the last vertex of the sphere of the stratum. -/
def topCone : StratifiedComplex L 1 :=
  (joinSphere 1 x o S).restrict
    (fun u => insert (2 * (x.1 : ℕ)) u ∈ (joinSphere 1 x o S).faces)
    fun _ _ _ h hts _ => insert_mem_of_subset x o S h hts

/-- The simplices that miss the last vertex of the sphere of the stratum. -/
def botCone : StratifiedComplex L 1 :=
  (joinSphere 1 x o S).restrict (fun u => 2 * (x.1 : ℕ) ∉ u) fun _ _ _ h hts _ ha => h (hts ha)

theorem faces_subset_topCone_union_botCone :
    (joinSphere 1 x o S).faces ⊆ (topCone x o S).faces ∪ (botCone x o S).faces := fun u hu => by
  by_cases h : 2 * (x.1 : ℕ) ∈ u
  · exact Or.inl (mem_faces_restrict.2 ⟨hu, by rwa [insert_eq_of_mem h]⟩)
  · exact Or.inr (mem_faces_restrict.2 ⟨hu, h⟩)

theorem mem_faces_topCone {u : Finset ℕ} : u ∈ (topCone x o S).faces ↔
    u.Nonempty ∧ insert (2 * (x.1 : ℕ)) u ∈ (joinSphere 1 x o S).faces := by
  rw [topCone, mem_faces_restrict]
  exact ⟨fun h => ⟨nonempty_of_mem_faces h.1, h.2⟩,
    fun h => ⟨(joinSphere 1 x o S).isSome_of_subset h.2 (subset_insert _ _) h.1, h.2⟩⟩

theorem label_topCone {u : Finset ℕ} (hu : u ∈ (topCone x o S).faces) :
    (topCone x o S).label u = (joinSphere 1 x o S).label u :=
  ((sub_restrict _ _ _).label_eq u hu).symm

theorem isConeAt_topCone (hi : 1 ≤ (x.1 : ℕ)) : IsConeAt (topCone x o S) (2 * (x.1 : ℕ)) := by
  have hmem : ∀ s, s.Nonempty → insert (2 * (x.1 : ℕ)) s ∈ (joinSphere 1 x o S).faces →
      insert (2 * (x.1 : ℕ)) s ∈ (topCone x o S).faces := fun s _ h =>
    (mem_faces_topCone x o S).2 ⟨insert_nonempty _ _, by rwa [insert_idem]⟩
  have hA : ({2 * (x.1 : ℕ)} : Finset ℕ) ∈ (joinSphere 1 x o S).faces := by
    rw [mem_faces, label_joinSphere_one, if_neg, if_pos]
    · rfl
    · ext m
      simp [mem_oddPart, show 2 * m + 1 ≠ 2 * (x.1 : ℕ) by omega]
    · simp only [singleton_ne_empty, false_or, not_not,
        show evenPart ({2 * (x.1 : ℕ)} : Finset ℕ) = {(x.1 : ℕ)} by ext m; simp [mem_evenPart]]
      refine (ssubset_iff_of_subset (singleton_subset_iff.2 (self_mem_range_succ _))).2
        ⟨0, by simp, ?_⟩
      simp only [mem_singleton]
      omega
  refine ⟨(mem_faces_topCone x o S).2 ⟨singleton_nonempty _, by
      rwa [insert_eq_of_mem (mem_singleton_self _)]⟩,
    fun s hs => hmem s ((mem_faces_topCone x o S).1 hs).1 ((mem_faces_topCone x o S).1 hs).2,
    fun s hs hne => ?_⟩
  obtain ⟨hne', hins⟩ := (mem_faces_topCone x o S).1 hs
  rw [label_topCone x o S hs, label_topCone x o S (hmem s hne' hins)]
  have hins' : ((joinSphere 1 x o S).label (insert (2 * (x.1 : ℕ)) s)).isSome := hins
  have hs' : ((joinSphere 1 x o S).label s).isSome :=
    (joinSphere 1 x o S).isSome_of_subset hins (subset_insert _ _) hne'
  rw [label_joinSphere_one] at hins' hs'
  split_ifs at hins' with h h' <;> try simp at hins'
  all_goals rw [label_joinSphere_one, label_joinSphere_one, if_neg h, oddPart_insert_two_mul]
  all_goals split_ifs at hs' with g g' <;> try simp at hs'
  all_goals rw [if_neg g]

/-- The link of the apex of the upper cone is the join one dimension lower. -/
theorem link_topCone (hi : 1 ≤ (x.1 : ℕ)) :
    (topCone x o S).link (2 * (x.1 : ℕ)) = joinSphere 2 x o S := by
  set A := 2 * (x.1 : ℕ)
  have hlab : ∀ u, ((topCone x o S).link A).label u = (joinSphere 2 x o S).label u := fun u => by
    change (if A ∈ u ∨ u = ∅ then none else (topCone x o S).label (insert A u)) = _
    rw [label_joinSphere_two x o S hi]
    by_cases h : A ∈ u ∨ u = ∅
    · rw [if_pos h, if_pos]
      rcases h with h | h
      · refine Or.inr fun hsub => ?_
        exact absurd (mem_range.1 (hsub.1 (mem_evenPart.2 h))) (lt_irrefl _)
      · exact Or.inl h
    · obtain ⟨hA, hne⟩ := not_or.1 h
      rw [if_neg h]
      have hiff : evenPart (insert A u) ⊂ range (x.1 + 1) ↔ evenPart u ⊂ range x.1 := by
        rw [evenPart_insert_two_mul, range_add_one]
        have hiu : (x.1 : ℕ) ∉ evenPart u := fun h => hA (mem_evenPart.1 h)
        simp only [ssubset_iff_subset_ne, ne_eq]
        refine and_congr ⟨fun hsub k hk => ?_, insert_subset_insert _⟩ (not_congr ⟨fun he => ?_,
          fun he => he ▸ rfl⟩)
        · rcases mem_insert.1 (hsub (mem_insert_of_mem hk)) with rfl | hk'
          · exact absurd hk hiu
          · exact hk'
        · have := congrArg (erase · (x.1 : ℕ)) he
          simpa [erase_insert hiu] using this
      by_cases hE : evenPart u ⊂ range x.1
      · have hT : (joinSphere 1 x o S).label (insert A u) =
            if oddPart u = ∅ then some x else S.label (oddPart u) := by
          rw [label_joinSphere_one, if_neg (not_or.2 ⟨insert_ne_empty _ _, not_not.2 (hiff.2 hE)⟩),
            oddPart_insert_two_mul]
        rw [if_neg (not_or.2 ⟨hne, not_not.2 hE⟩), ← hT]
        by_cases hf : insert A u ∈ (joinSphere 1 x o S).faces
        · exact label_topCone x o S ((mem_faces_topCone x o S).2
            ⟨insert_nonempty _ _, by rwa [insert_idem]⟩)
        · rw [Option.not_isSome_iff_eq_none.1 (mt (mem_faces.2) hf)]
          refine Option.not_isSome_iff_eq_none.1 fun hs => hf ?_
          exact (mem_faces_restrict.1 hs).1
      · rw [if_pos (Or.inr hE)]
        refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
        have := (mem_faces_restrict.1 hs).1
        rw [mem_faces, label_joinSphere_one,
          if_pos (Or.inr fun h' => hE (hiff.1 h'))] at this
        simp at this
  ext s : 2
  · exact hlab s
  by_cases hT : ((topCone x o S).link A).IsTop s
  · obtain ⟨y, hy, hc⟩ := hT
    have hy' := (hlab s).symm.trans hy
    simp only [link, joinSphere, topOrient]
    rw [if_pos ⟨y, hy, hc⟩, if_pos ⟨y, hy', hc⟩]
    have hy1 : (if A ∈ s ∨ s = ∅ then none else (topCone x o S).label (insert A s)) = some y := hy
    split_ifs at hy1 with h
    obtain ⟨hA, hne⟩ := not_or.1 h
    have hins : insert A s ∈ (topCone x o S).faces := mem_faces.2 (by rw [hy1]; rfl)
    have htop : (topCone x o S).IsTop (insert A s) :=
      ⟨y, hy1, by rw [card_insert_of_notMem hA]; omega⟩
    rw [show (topCone x o S).orient (insert A s) = (joinSphere 1 x o S).orient (insert A s) from
      ((sub_restrict _ _ _).orient_eq _ htop).symm]
    obtain ⟨z, hz, hzc⟩ := (sub_restrict _ _ _).isTop htop
    simp only [joinSphere, topOrient]
    rw [if_pos ⟨z, hz, hzc⟩, evenPart_insert_two_mul, oddPart_insert_two_mul]
    rw [show (x.1 : ℕ) + 1 - 1 + 1 = x.1 + 1 by omega, show (x.1 : ℕ) + 1 - 2 + 1 = x.1 by omega]
    have hiE : (x.1 : ℕ) ∉ evenPart s := fun h => hA (mem_evenPart.1 h)
    have hsum : range (x.1 + 1) \ insert (x.1 : ℕ) (evenPart s) =
        range x.1 \ evenPart s := by
      ext k
      simp only [mem_sdiff, mem_range, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        push Not at h2
        exact ⟨by omega, h2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, by push Not; exact ⟨by omega, h2⟩⟩
    have hsub : evenPart s ⊂ range x.1 := by
      have := hy'
      rw [label_joinSphere_two x o S hi] at this
      split_ifs at this with h1 <;> exact (not_not.1 (not_or.1 h1).2)
    have hev : ∀ w ∈ s, w % 2 = 0 → w < A := fun w hw he => by
      have := mem_range.1 (hsub.1 (mem_evenPart.2 (show 2 * (w / 2) ∈ s by
        rwa [show 2 * (w / 2) = w by omega])))
      omega
    have hmove : shuffleSign s {A} = shuffleSign ((oddPart s).image (2 * · + 1)) {A} := by
      rw [shuffleSign_singleton_right, shuffleSign_singleton_right, image_oddPart, filter_filter]
      congr 2
      refine filter_congr fun w hw => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      by_contra hodd
      have := hev w hw (by omega)
      omega
    rw [hsum, image_insert, shuffleSign_insert_right (fun hm => by
      rw [image_evenPart, mem_filter] at hm
      exact hA hm.1), hmove, show 2 * (x.1 : ℕ) = A from rfl]
    simp only [mul_assoc, Int.units_mul_self, mul_one]
  · rw [((topCone x o S).link A).orient_eq_one s fun y hy hc => hT ⟨y, hy, hc⟩,
      (joinSphere 2 x o S).orient_eq_one s fun y hy hc => hT ⟨y, (hlab s).trans hy, hc⟩]

/-- The upper cone with all orientations reversed, its apex moved to the barycentre of the facet
opposite to the apex, is the lower half. -/
theorem exists_iso_reverse_topCone_botCone (hi : 1 ≤ (x.1 : ℕ)) :
    ∃ R : Iso (topCone x o S).reverse (botCone x o S),
      ∀ z : (topCone x o S).reverse.Space, z.1 (2 * (x.1 : ℕ)) = 0 →
        (R.toHomeomorph z).1 = z.1 := by
  classical
  set A := 2 * (x.1 : ℕ) with hAdef
  let E₀ : Finset ℕ := (range x.1).image (2 * ·)
  have hE₀ : ∀ p, p ∈ E₀ ↔ ∃ j < (x.1 : ℕ), 2 * j = p := fun p => by simp [E₀]
  have hAE : A ∉ E₀ := fun h => by
    obtain ⟨j, hj, h⟩ := (hE₀ _).1 h
    omega
  have hcardE : E₀.card = x.1 :=
    (card_image_of_injective _ fun a b (h : 2 * a = 2 * b) => by omega).trans (card_range _)
  have hr : (0 : ℝ) < (x.1 : ℕ) := by exact_mod_cast hi
  let bary : ℕ → ℝ := fun p => if p ∈ E₀ then ((x.1 : ℕ) : ℝ)⁻¹ else 0
  let g : ℕ → ℕ → ℝ := fun p => if p = A then bary else Pi.single p 1
  let g' : ℕ → ℕ → ℝ := fun p => Pi.single p 1
  let P := (topCone x o S).reverse
  let Q := botCone x o S
  have hcone := isConeAt_topCone x o S hi
  have hAV : A ∈ P.vertexFinset :=
    subset_vertexFinset (P := P) hcone.apex (mem_singleton_self _)
  have heval : ∀ (z : P.Space) p,
      evalAt P g z p = (if p = A then 0 else z.1 p) + z.1 A * bary p := fun z p => by
    rw [evalAt, ← add_sum_erase _ _ hAV]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, if_pos, Finset.sum_apply]
    rw [add_comm]
    congr 1
    by_cases hp : p = A
    · subst hp
      rw [if_pos rfl]
      exact sum_eq_zero fun q hq => by
        rw [if_neg (ne_of_mem_erase hq), Pi.single_eq_of_ne (ne_of_mem_erase hq).symm, mul_zero]
    · rw [if_neg hp]
      by_cases hpV : p ∈ P.vertexFinset
      · rw [sum_eq_single_of_mem p (mem_erase.2 ⟨hp, hpV⟩) fun q hq hqp => by
          rw [if_neg (ne_of_mem_erase hq), Pi.single_eq_of_ne hqp.symm, mul_zero]]
        simp [hp]
      · rw [z.2.2.1 p hpV]
        exact sum_eq_zero fun q hq => by
          rw [if_neg (ne_of_mem_erase hq),
            Pi.single_eq_of_ne fun h => hpV (by rw [h]; exact mem_of_mem_erase hq), mul_zero]
  have heval' : ∀ w : Q.Space, evalAt Q g' w = w.1 := fun w => by
    funext p
    simp only [evalAt, g', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (w.2.2.1 p h).symm
  have hPface : ∀ u : Finset ℕ, u ∈ P.faces → u.Nonempty ∧
      insert A u ∈ (joinSphere 1 x o S).faces ∧ evenPart (insert A u) ⊂ range (x.1 + 1) ∧
      P.label u = if oddPart u = ∅ then some x else S.label (oddPart u) := fun u hu => by
    obtain ⟨hne, hins⟩ := (mem_faces_topCone x o S).1 hu
    have hins' : ((joinSphere 1 x o S).label (insert A u)).isSome := hins
    have hu' : ((joinSphere 1 x o S).label u).isSome :=
      (joinSphere 1 x o S).isSome_of_subset hins (subset_insert _ _) hne
    have hlab : P.label u = (joinSphere 1 x o S).label u := label_topCone x o S hu
    rw [label_joinSphere_one] at hins' hu' hlab
    split_ifs at hins' with h <;> try simp at hins'
    all_goals refine ⟨hne, hins, not_not.1 (not_or.1 h).2, ?_⟩
    all_goals split_ifs at hu' hlab ⊢ with g <;> first | exact hlab | simp at hu'
  have hzero : ∀ z : P.Space, ∃ j < (x.1 : ℕ), z.1 (2 * j) = 0 := fun z => by
    by_contra h
    push Not at h
    have hsub := (hPface _ z.2.2.2.1).2.2.1
    refine hsub.2 fun k hk => mem_evenPart.2 ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)) with rfl | hlt
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((ne_zero_iff_mem_support z _).1 (h k hlt))
  have hbary : ∀ j < (x.1 : ℕ), bary (2 * j) = ((x.1 : ℕ) : ℝ)⁻¹ := fun j hj =>
    if_pos ((hE₀ _).2 ⟨j, hj, rfl⟩)
  have hinj : Function.Injective (evalAt P g) := fun z z' h => by
    have hp := fun p => (heval z p).symm.trans ((congrFun h p).trans (heval z' p))
    obtain ⟨j, hj, hzj⟩ := hzero z
    obtain ⟨j', hj', hzj'⟩ := hzero z'
    have h1 := hp (2 * j)
    have h2 := hp (2 * j')
    rw [if_neg (show 2 * j ≠ A by omega), if_neg (show 2 * j ≠ A by omega), hzj, hbary j hj] at h1
    rw [if_neg (show 2 * j' ≠ A by omega), if_neg (show 2 * j' ≠ A by omega), hzj',
      hbary j' hj'] at h2
    have hri : (0 : ℝ) < ((x.1 : ℕ) : ℝ)⁻¹ := inv_pos.2 hr
    have hA : z.1 A = z'.1 A := mul_right_cancel₀ hri.ne'
      (le_antisymm (by linarith [z.2.1 (2 * j')]) (by linarith [z'.2.1 (2 * j)]))
    refine Subtype.ext (funext fun p => ?_)
    by_cases hpA : p = A
    · rw [hpA, hA]
    · have := hp p
      rw [if_neg hpA, if_neg hpA, hA] at this
      exact add_right_cancel this
  have hinj' : Function.Injective (evalAt Q g') := fun w w' h => by
    rw [heval', heval'] at h
    exact Subtype.ext h
  have himage : ∀ z : P.Space,
      ∃ w : Q.Space, w.1 = evalAt P g z ∧ Q.labelAt w = P.labelAt z := fun z => by
    set u := P.support z.1
    obtain ⟨hne, hins, hsub, hlab⟩ := hPface u z.2.2.2.1
    let s : Finset ℕ := if z.1 A = 0 then u else u.erase A ∪ E₀
    have hAs : A ∉ s := by
      simp only [s]
      split_ifs with h0
      · exact fun h => (ne_zero_iff_mem_support z A).2 h h0
      · exact fun h => (mem_union.1 h).elim (fun h => (mem_erase.1 h).1 rfl) hAE
    have hu : ∀ k : ℕ, 2 * k ∈ u → k ≤ (x.1 : ℕ) := fun k hk =>
      Nat.lt_succ_iff.1 (mem_range.1 (hsub.1 (mem_evenPart.2 (mem_insert_of_mem hk))))
    have hEs : evenPart s ⊆ range x.1 := fun k hk => by
      have hk' := mem_evenPart.1 hk
      have hne : k ≠ x.1 := fun h => hAs (by rw [hAdef, ← h]; exact hk')
      refine mem_range.2 (lt_of_le_of_ne ?_ hne)
      simp only [s] at hk'
      split_ifs at hk'
      · exact hu k hk'
      · rcases mem_union.1 hk' with h | h
        · exact hu k (mem_of_mem_erase h)
        · obtain ⟨j, hj, hjk⟩ := (hE₀ _).1 h
          omega
    have hOs : oddPart s = oddPart u := by
      simp only [s]
      split_ifs
      · rfl
      · ext k
        simp [mem_oddPart, E₀, show ∀ j, 2 * j ≠ 2 * k + 1 by omega,
          show 2 * k + 1 ≠ A by omega]
    have hsne : s.Nonempty := by
      simp only [s]
      split_ifs
      · exact hne
      · exact ⟨0, mem_union_right _ ((hE₀ 0).2 ⟨0, hi, rfl⟩)⟩
    have hlabT : (joinSphere 1 x o S).label s = P.label u := by
      rw [label_joinSphere_one, if_neg (not_or.2 ⟨hsne.ne_empty, not_not.2 ?_⟩), hOs, hlab]
      exact lt_of_le_of_lt hEs ((ssubset_iff_of_subset (range_mono (Nat.le_succ _))).2
        ⟨x.1, self_mem_range_succ _, notMem_range_self⟩)
    have hface : s ∈ Q.faces := mem_faces_restrict.2
      ⟨mem_faces.2 (by rw [hlabT]; exact z.2.2.2.1), hAs⟩
    have hpos : ∀ p ∈ s, 0 < evalAt P g z p := fun p hp => by
      have hpA : p ≠ A := fun h => hAs (h ▸ hp)
      rw [heval, if_neg hpA]
      have hb : 0 ≤ bary p := by simp only [bary]; split_ifs <;> positivity
      simp only [s] at hp
      split_ifs at hp with h0
      · rw [h0, zero_mul, add_zero]
        exact (z.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support z p).2 hp)
      · rcases mem_union.1 hp with h | h
        · exact add_pos_of_pos_of_nonneg
            ((z.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support z p).2 (mem_of_mem_erase h)))
            (mul_nonneg (z.2.1 A) hb)
        · refine add_pos_of_nonneg_of_pos (z.2.1 p) (mul_pos ((z.2.1 A).lt_of_ne' h0) ?_)
          simp only [bary, if_pos h]
          positivity
    have hout : ∀ p ∉ s, evalAt P g z p = 0 := fun p hp => by
      rw [heval]
      simp only [s] at hp
      split_ifs at hp with h0
      · rw [h0, zero_mul, add_zero]
        split_ifs
        · rfl
        · exact eq_zero_of_support_subset z subset_rfl hp
      · obtain ⟨h1, h2⟩ := not_or.1 (mt mem_union.2 hp)
        simp only [bary, if_neg h2, mul_zero, add_zero]
        split_ifs with hpA
        · rfl
        · exact eq_zero_of_support_subset z subset_rfl fun h => h1 (mem_erase.2 ⟨hpA, h⟩)
    have hsum : ∑ p ∈ s, evalAt P g z p = 1 := by
      have h1 : ∀ U : Finset ℕ, s ⊆ U → ∑ p ∈ s, evalAt P g z p = ∑ p ∈ U, evalAt P g z p :=
        fun U hU => sum_subset hU fun p _ hp => hout p hp
      rw [h1 (s ∪ P.vertexFinset ∪ E₀) (subset_union_left.trans subset_union_left)]
      simp only [heval, sum_add_distrib, ← mul_sum]
      have h2 : ∀ f : ℕ → ℝ, (∀ p ∉ P.vertexFinset, f p = 0) →
          ∑ p ∈ s ∪ P.vertexFinset ∪ E₀, f p = ∑ p ∈ P.vertexFinset, f p := fun f hf =>
        (sum_subset (subset_union_right.trans subset_union_left) fun p _ hp => hf p hp).symm
      rw [h2 _ fun p hp => by rw [z.2.2.1 p hp, ite_self],
        ← sum_subset (show E₀ ⊆ s ∪ P.vertexFinset ∪ E₀ from subset_union_right)
          fun p _ hp => if_neg hp]
      have h3 : ∑ p ∈ E₀, bary p = 1 := by
        rw [sum_congr rfl fun p hp => if_pos hp, sum_const, nsmul_eq_mul, hcardE,
          mul_inv_cancel₀ hr.ne']
      rw [h3, mul_one, ← add_sum_erase _ _ hAV, if_pos rfl, zero_add,
        sum_congr rfl fun p hp => if_neg (ne_of_mem_erase hp), sum_erase_add _ _ hAV]
      exact z.2.2.2.2
    let w : Q.Space := ⟨evalAt P g z, mem_points_of_mem_faces hface
      (fun p => if hp : p ∈ s then (hpos p hp).le else (hout p hp).ge) hout hsum⟩
    refine ⟨w, rfl, ?_⟩
    have hsupp : Q.support w.1 = s := by
      ext p
      rw [← ne_zero_iff_mem_support w p]
      exact ⟨fun h => by_contra fun hp => h (hout p hp), fun hp => (hpos p hp).ne'⟩
    rw [labelAt, labelAt, hsupp,
      show Q.label s = (joinSphere 1 x o S).label s from
        ((sub_restrict _ _ _).label_eq s hface).symm, hlabT]
  have hrange : Set.range (evalAt P g) = Set.range (evalAt Q g') := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun z => ?_)
      (Set.range_subset_iff.2 fun w => ?_)
    · obtain ⟨w, hw, -⟩ := himage z
      exact ⟨w, (heval' w).trans hw⟩
    · rw [heval']
      set t := Q.support w.1
      obtain ⟨htT, hAt⟩ := mem_faces_restrict.1 w.2.2.2.1
      change A ∉ t at hAt
      have htne := nonempty_of_mem_faces htT
      have htT' : ((joinSphere 1 x o S).label t).isSome := htT
      rw [label_joinSphere_one] at htT'
      have hsub : evenPart t ⊂ range (x.1 + 1) := by
        split_ifs at htT' with h <;>
          first | exact not_not.1 (not_or.1 h).2 | simp at htT'
      obtain ⟨j, hj, hmin⟩ := exists_min_image (range (x.1 : ℕ)) (fun k => w.1 (2 * k))
        ⟨0, mem_range.2 hi⟩
      rw [mem_range] at hj
      set m := w.1 (2 * j)
      let v : ℕ → ℝ := fun p =>
        if p = A then (x.1 : ℕ) * m else w.1 p - if p ∈ E₀ then m else 0
      let s : Finset ℕ := insert A (t.erase (2 * j))
      have hs : s ∈ P.faces := by
        refine (mem_faces_topCone x o S).2 ⟨insert_nonempty _ _, ?_⟩
        rw [← hAdef, insert_idem, mem_faces, label_joinSphere_one,
          if_neg (not_or.2 ⟨insert_ne_empty _ _, not_not.2 ?_⟩)]
        · rw [oddPart_insert_two_mul,
            show oddPart (t.erase (2 * j)) = oddPart t by
              ext k; simp [mem_oddPart, show 2 * k + 1 ≠ 2 * j by omega]]
          split_ifs at htT' ⊢ with h <;> first | rfl | exact htT' | simp at htT'
        · rw [evenPart_insert_two_mul]
          refine (ssubset_iff_of_subset (insert_subset (self_mem_range_succ _) fun k hk =>
            hsub.1 (mem_evenPart.2 (mem_of_mem_erase (mem_evenPart.1 hk))))).2
            ⟨j, mem_range.2 (by omega), ?_⟩
          rw [mem_insert, mem_evenPart, mem_erase]
          rintro (h | h)
          · omega
          · exact h.1 rfl
      have hv0 : ∀ p, 0 ≤ v p := fun p => by
        simp only [v]
        split_ifs with h h'
        · exact mul_nonneg hr.le (w.2.1 _)
        · obtain ⟨k, hk, rfl⟩ := (hE₀ p).1 h'
          exact sub_nonneg.2 (hmin k (mem_range.2 hk))
        · rw [sub_zero]
          exact w.2.1 p
      have hvs : ∀ p ∉ s, v p = 0 := fun p hp => by
        obtain ⟨hpA, hpt⟩ := not_or.1 (mt mem_insert.2 hp)
        simp only [v, if_neg hpA]
        by_cases hpj : p = 2 * j
        · rw [hpj, if_pos ((hE₀ _).2 ⟨j, hj, rfl⟩), sub_self]
        · have h0 : w.1 p = 0 := eq_zero_of_support_subset w subset_rfl
            fun h => hpt (mem_erase.2 ⟨hpj, h⟩)
          split_ifs with hpE
          · obtain ⟨k, hk, rfl⟩ := (hE₀ p).1 hpE
            linarith [hmin k (mem_range.2 hk), w.2.1 (2 * j)]
          · rw [h0, sub_zero]
      have hvsum : ∑ p ∈ s, v p = 1 := by
        have hAU : A ∉ t ∪ E₀ := fun h => (mem_union.1 h).elim hAt hAE
        rw [sum_subset (show s ⊆ insert A (t ∪ E₀) from insert_subset_insert _
          ((erase_subset _ _).trans subset_union_left)) fun p _ hp => hvs p hp,
          sum_insert hAU, sum_congr rfl fun p hp =>
            if_neg (fun h : p = A => hAU (h ▸ hp)), sum_sub_distrib,
          ← sum_subset subset_union_left fun p _ hp =>
            eq_zero_of_support_subset w subset_rfl hp,
          ← sum_subset (subset_union_right (s₁ := t)) fun p _ hp => if_neg hp,
          sum_congr rfl fun p (hp : p ∈ E₀) => if_pos hp, sum_const, nsmul_eq_mul, hcardE,
          show ∑ p ∈ t, w.1 p = 1 from sum_eq_one Q w (filter_subset _ _) subset_rfl]
        simp only [v, if_pos]
        ring
      refine ⟨⟨v, mem_points_of_mem_faces hs hv0 hvs hvsum⟩, funext fun p => ?_⟩
      rw [heval]
      by_cases hpA : p = A
      · rw [hpA, if_pos rfl, zero_add]
        simp only [bary, if_neg hAE, mul_zero]
        exact (eq_zero_of_support_subset w subset_rfl hAt).symm
      · simp only [v, bary, if_pos, if_neg hpA]
        split_ifs
        · field_simp
          ring
        · ring
  have hlab : ∀ z w, evalAt P g z = evalAt Q g' w → Q.labelAt w = P.labelAt z := fun z w h => by
    obtain ⟨w', hw', hl⟩ := himage z
    obtain rfl : w' = w := Subtype.ext (hw'.trans (h.trans (heval' w)))
    exact hl
  have horient : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
      (M : Matrix (Fin k) (Fin k) ℝ), P.IsTop s → Q.IsTop t → M.det ≠ 0 →
      (∀ r, ∑ l, M r l = 1) →
      (∀ r, g' (t.orderEmbOfFin ht r) = ∑ l, M r l • g (s.orderEmbOfFin hs l)) →
      0 < ((P.orient s : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) * M.det := by
    intro s t k hs ht M hsT htT hM _ hrow
    have hsT' : (topCone x o S).IsTop s := hsT
    have hAs : A ∈ s := hcone.mem_of_isTop hsT'
    obtain ⟨htf, hAt⟩ := mem_faces_restrict.1 htT.mem_faces
    change A ∉ t at hAt
    have hinv : ∀ l, g (s.orderEmbOfFin hs l) =
        ∑ r, M⁻¹ l r • g' (t.orderEmbOfFin ht r) := fun l => by
      simp only [hrow, smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, ← Matrix.mul_apply,
        Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM), Matrix.one_apply, ite_smul, one_smul,
        zero_smul, sum_ite_eq, mem_univ, if_true]
    have hsupp : ∀ l, ∀ p ∉ t, g (s.orderEmbOfFin hs l) p = 0 := fun l p hp => by
      rw [hinv, Finset.sum_apply]
      refine sum_eq_zero fun r _ => ?_
      simp [g', Pi.single_eq_of_ne fun h : p = t.orderEmbOfFin ht r =>
        hp (h ▸ t.orderEmbOfFin_mem ht r)]
    have hmem : ∀ p ∈ s, ∃ l, s.orderEmbOfFin hs l = p := fun p hp =>
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hp)
    have hEt : E₀ ⊆ t := fun p hp => by
      obtain ⟨l, hl⟩ := hmem A hAs
      by_contra hpt
      have := hsupp l p hpt
      simp only [g, hl, if_pos, bary, if_pos hp, inv_eq_zero] at this
      exact hr.ne' this
    set e := s.erase A with hedef
    have het : e ⊆ t := fun p hp => by
      obtain ⟨l, hl⟩ := hmem p (mem_of_mem_erase hp)
      by_contra hpt
      have := hsupp l p hpt
      simp [g, hl, ne_of_mem_erase hp] at this
    have htsub : t ⊆ e ∪ E₀ := fun p hp => by
      obtain ⟨r, rfl⟩ : ∃ r, t.orderEmbOfFin ht r = p :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hp)
      by_contra hpt
      obtain ⟨h1, h2⟩ := not_or.1 (mt mem_union.2 hpt)
      have := congrFun (hrow r) (t.orderEmbOfFin ht r)
      rw [Finset.sum_apply, sum_eq_zero fun l _ => ?_] at this
      · simp [g'] at this
      · simp only [Pi.smul_apply, smul_eq_mul, g]
        split_ifs with hl
        · simp [bary, h2]
        · rw [Pi.single_eq_of_ne fun h => h1
            (by rw [h]; exact mem_erase.2 ⟨hl, s.orderEmbOfFin_mem hs l⟩),
            mul_zero]
    have htu : t = e ∪ E₀ := subset_antisymm htsub (union_subset het hEt)
    have hek : e.card + 1 = k := (card_erase_add_one hAs).trans hs
    have hone : (E₀ \ e).card = 1 := by
      have h := card_union_of_disjoint (disjoint_sdiff (s := e) (t := E₀))
      rw [union_sdiff_self_eq_union, ← htu, ht] at h
      omega
    obtain ⟨p₀, hp₀⟩ := card_eq_one.1 hone
    obtain ⟨hp₀E, hp₀e⟩ := mem_sdiff.1 (hp₀ ▸ mem_singleton_self p₀)
    obtain ⟨j, hj, rfl⟩ := (hE₀ p₀).1 hp₀E
    have htins : t = insert (2 * j) e := by
      rw [htu, ← union_sdiff_self_eq_union, hp₀, Finset.union_comm, ← insert_eq]
    let f : ℕ → ℕ := Function.update id A (2 * j)
    have hfe : ∀ p ∈ e, f p = p := fun p hp => Function.update_of_ne (ne_of_mem_erase hp) _ _
    have hfA : f A = 2 * j := Function.update_self _ _ _
    have hfim : e.image f = e := (image_congr fun p hp => hfe p hp).trans image_id
    have hfinj : Set.InjOn f (insert A e : Finset ℕ) := fun p hp q hq h => by
      rcases mem_insert.1 (mem_coe.1 hp) with rfl | hp' <;>
        rcases mem_insert.1 (mem_coe.1 hq) with rfl | hq'
      · rfl
      · exact (hp₀e (by rwa [← hfA, h, hfe q hq'])).elim
      · exact (hp₀e (by rwa [← hfA, ← h, hfe p hp'])).elim
      · rwa [hfe p hp', hfe q hq'] at h
    have hsins : insert A e = s := insert_erase hAs
    have hsim : s.image f = t := by rw [← hsins, image_insert, hfA, hfim, htins]
    let G : ℕ → ℕ → ℝ := fun p => if p = 2 * j then bary else Pi.single p 1
    have hgG : ∀ p ∈ s, g p = G (f p) := fun p hp => by
      by_cases hpA : p = A
      · subst hpA
        simp [g, G, hfA]
      · have hpe : p ∈ e := mem_erase.2 ⟨hpA, hp⟩
        have hne : p ≠ 2 * j := fun h => hp₀e (h ▸ hpe)
        simp [g, G, hfe p hpe, hpA, hne]
    let N : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun l r => g (s.orderEmbOfFin hs l) (t.orderEmbOfFin ht r)
    have hMN : M * N = 1 := by
      ext r r'
      have h := congrFun (hrow r) (t.orderEmbOfFin ht r')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply]
      exact h.symm.trans (by simp [g', Matrix.one_apply, Pi.single_apply, eq_comm])
    have hN : N.det = ((relabelSign f s : ℤ) : ℝ) * ((x.1 : ℕ) : ℝ)⁻¹ := by
      subst hsim
      rw [hsins] at hfinj
      rw [show N = Matrix.of fun l r => (fun p r => G p ((s.image f).orderEmbOfFin ht r))
          (f (s.orderEmbOfFin hs l)) r from Matrix.ext fun l r => by
            simp [N, hgG _ (s.orderEmbOfFin_mem hs l)],
        det_of_relabel hfinj hs ht fun p r => G p ((s.image f).orderEmbOfFin ht r)]
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, (s.image f).orderEmbOfFin ht r₀ = 2 * j :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hEt hp₀E)
      congr 1
      let b : Fin k → ℝ := fun r => bary ((s.image f).orderEmbOfFin ht r)
      rw [show (Matrix.of fun i r => G ((s.image f).orderEmbOfFin ht i)
          ((s.image f).orderEmbOfFin ht r)) = (1 : Matrix (Fin k) (Fin k) ℝ).updateRow r₀
            (∑ l, b l • (1 : Matrix (Fin k) (Fin k) ℝ) l) from Matrix.ext fun i r => ?_,
        Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
      · simp only [b, hr₀]
        exact hbary j hj
      · by_cases hir : i = r₀
        · subst hir
          simp [G, hr₀, b, Matrix.one_apply]
        · have hne : (s.image f).orderEmbOfFin ht i ≠ 2 * j := fun h =>
            hir (((s.image f).orderEmbOfFin ht).injective (h.trans hr₀.symm))
          simp only [G, if_neg hne, Matrix.of_apply, Matrix.updateRow_ne hir]
          simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    -- the sign of the change of vertices
    have hO : (oddPart e).image (2 * · + 1) = e.filter fun w => w % 2 = 1 := image_oddPart e
    have hFe : ∀ p, p ∈ e.filter (fun w => w % 2 = 0) ↔ p ∈ E₀ ∧ p ≠ 2 * j := fun p => by
      refine ⟨fun hp => ?_, fun ⟨hpE, hne⟩ => ?_⟩
      · obtain ⟨hpe, hpev⟩ := mem_filter.1 hp
        obtain ⟨z, hz, hzc⟩ := (sub_restrict _ _ _).isTop htT
        have hsub : evenPart t ⊂ range (x.1 + 1) := by
          rw [label_joinSphere_one] at hz
          split_ifs at hz with h <;> exact (not_not.1 (not_or.1 h).2)
        have hk := mem_range.1 (hsub.1 (mem_evenPart.2 (show 2 * (p / 2) ∈ t by
          rw [show 2 * (p / 2) = p by omega]; exact het hpe)))
        have hne : p ≠ A := ne_of_mem_erase hpe
        exact ⟨(hE₀ p).2 ⟨p / 2, by omega, by omega⟩, fun h => hp₀e (h ▸ hpe)⟩
      · obtain ⟨q, hq, rfl⟩ := (hE₀ p).1 hpE
        have : 2 * q ∈ t := hEt hpE
        rw [htins, mem_insert] at this
        exact mem_filter.2 ⟨this.resolve_left hne, by omega⟩
    have hsplit : ∀ a, shuffleSign e {a} = shuffleSign ((oddPart e).image (2 * · + 1)) {a} *
        shuffleSign (e.filter fun w => w % 2 = 0) {a} := fun a => by
      rw [← shuffleSign_union_left, hO]
      · congr 1
        ext w
        simp only [mem_union, mem_filter]
        refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
        rcases Nat.mod_two_eq_zero_or_one w with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl ⟨h, h'⟩
      · rw [hO]
        exact disjoint_filter.2 fun w _ h1 h2 => by omega
    have hFA : shuffleSign (e.filter fun w => w % 2 = 0) {A} = 1 := by
      rw [shuffleSign_singleton_right, filter_eq_empty_iff.2 fun w hw hlt => ?_]
      · simp
      · obtain ⟨q, hq, rfl⟩ := (hE₀ w).1 ((hFe w).1 hw).1
        omega
    have hFj : shuffleSign (e.filter fun w => w % 2 = 0) {2 * j} =
        (-1) ^ ((x.1 : ℕ) - j - 1) := by
      rw [shuffleSign_singleton_right, ← Nat.card_Ioo, ← card_image_of_injective (Ioo j (x.1 : ℕ))
        (f := fun q => 2 * q) fun a b h => by simp only at h; omega]
      congr 2
      ext w
      rw [mem_filter, hFe, hE₀, mem_image]
      simp only [mem_Ioo]
      constructor
      · rintro ⟨⟨⟨q, hq, rfl⟩, hne⟩, hlt⟩
        exact ⟨q, ⟨by omega, hq⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨⟨⟨q, hq2, rfl⟩, by omega⟩, by omega⟩
    have hrel : relabelSign f s = shuffleSign e {A} * shuffleSign e {2 * j} := by
      have h := relabelSign_insert (f := f) (notMem_erase A s) hfinj
      have h1 : relabelSign f e = 1 := by
        rw [relabelSign, filter_eq_empty_iff.2 fun q hq hlt => ?_]
        · simp
        · obtain ⟨h1, h2⟩ := mem_product.1 hq
          rw [hfe _ h1, hfe _ h2] at hlt
          omega
      rw [hsins, hfim, hfA, h1, mul_one] at h
      rw [← h, mul_assoc, Int.units_mul_self, mul_one]
    have hTs : (joinSphere 1 x o S).IsTop s := (sub_restrict _ _ _).isTop hsT'
    have hTt : (joinSphere 1 x o S).IsTop t := (sub_restrict _ _ _).isTop htT
    have hPo : P.orient s = -(joinSphere 1 x o S).orient s := by
      rw [show P.orient s = -(topCone x o S).orient s from orient_reverse hsT',
        show (topCone x o S).orient s = (joinSphere 1 x o S).orient s from
          ((sub_restrict _ _ _).orient_eq _ hsT').symm]
    have hQo : Q.orient t = (joinSphere 1 x o S).orient t :=
      ((sub_restrict _ _ _).orient_eq _ htT).symm
    have horT : ∀ u, (joinSphere 1 x o S).IsTop u → (joinSphere 1 x o S).orient u =
        o * (-1) ^ ((range (x.1 + 1) \ evenPart u).sum id) *
          (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
          shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) := by
      intro u hu
      obtain ⟨y, hy, hyc⟩ := hu
      simp only [joinSphere, topOrient]
      rw [if_pos ⟨y, hy, hyc⟩, show (x.1 : ℕ) + 1 - 1 + 1 = x.1 + 1 by omega]
    have hev : ∀ q, q ∈ evenPart e ↔ q < (x.1 : ℕ) ∧ q ≠ j := fun q => by
      rw [mem_evenPart]
      constructor
      · intro h
        obtain ⟨hE, hne⟩ := (hFe _).1 (mem_filter.2 ⟨h, by omega⟩)
        obtain ⟨q', hq', hqq⟩ := (hE₀ _).1 hE
        exact ⟨by omega, fun h => hne (h ▸ rfl)⟩
      · exact fun ⟨h1, h2⟩ => (mem_filter.1 ((hFe _).2
          ⟨(hE₀ _).2 ⟨q, h1, rfl⟩, by omega⟩)).1
    have hkey : -(joinSphere 1 x o S).orient s * (joinSphere 1 x o S).orient t *
        relabelSign f s = 1 := by
      rw [horT s hTs, horT t hTt, hrel, hsplit A, hsplit (2 * j), hFA, hFj]
      rw [← hsins, htins, hAdef, oddPart_insert_two_mul, oddPart_insert_two_mul,
        evenPart_insert_two_mul, evenPart_insert_two_mul, image_insert, image_insert, ← hAdef,
        shuffleSign_insert_right, shuffleSign_insert_right]
      · have e1 : range ((x.1 : ℕ) + 1) \ insert (x.1 : ℕ) (evenPart e) = {j} := by
          ext q
          simp only [mem_sdiff, mem_range, mem_insert, mem_singleton, hev]
          omega
        have e2 : range ((x.1 : ℕ) + 1) \ insert j (evenPart e) = {(x.1 : ℕ)} := by
          ext q
          simp only [mem_sdiff, mem_range, mem_insert, mem_singleton, hev]
          omega
        rw [e1, e2, sum_singleton, sum_singleton, id, id]
        have hpow : (-1 : ℤˣ) ^ (j + x.1 + ((x.1 : ℕ) - j - 1)) = -1 := by
          rw [show j + x.1 + ((x.1 : ℕ) - j - 1) = 2 * ((x.1 : ℕ) - 1) + 1 by omega, pow_succ,
            pow_mul]
          simp
        rw [pow_add, pow_add] at hpow
        generalize shuffleSign ((oddPart e).image (2 * · + 1)) {A} = a
        generalize shuffleSign ((oddPart e).image (2 * · + 1)) {2 * j} = b
        generalize shuffleSign ((oddPart e).image (2 * · + 1)) ((evenPart e).image (2 * ·)) = d
        generalize (if oddPart e = ∅ then 1 else -(S.orient (oddPart e))) = σ
        calc _ = -((o * o) * (σ * σ) * (d * d) * (a * a) * (b * b) *
              ((-1) ^ j * (-1) ^ (x.1 : ℕ) * (-1) ^ ((x.1 : ℕ) - j - 1))) := by
              simp only [mul_one, mul_neg, mul_assoc, mul_comm, mul_left_comm]
          _ = 1 := by rw [hpow]; simp [Int.units_mul_self]
      · rw [image_evenPart]
        exact fun h => hp₀e (mem_filter.1 h).1
      · rw [image_evenPart]
        exact fun h => notMem_erase A s (mem_filter.1 h).1
    have hprod : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hN] at hprod
    have hkey' : ((-(joinSphere 1 x o S).orient s * (joinSphere 1 x o S).orient t *
        relabelSign f s : ℤˣ) : ℤ) = 1 := by rw [hkey]; rfl
    push_cast at hkey'
    have hkeyR := congrArg (fun a : ℤ => (a : ℝ)) hkey'
    push_cast at hkeyR
    rw [hPo, hQo]
    push_cast
    rcases Int.units_eq_one_or (relabelSign f s) with h1 | h1 <;> rw [h1] at hprod hkeyR <;>
      push_cast at hprod hkeyR <;> field_simp at hprod <;> nlinarith
  refine ⟨isoOfEmbeddings P Q g g' hinj hinj' hrange hlab horient, fun z hz => ?_⟩
  rw [← heval', evalAt_isoOfEmbeddings]
  funext p
  rw [heval, show z.1 A = 0 from hz, zero_mul, add_zero]
  split_ifs with h
  · rw [h]
    exact hz.symm
  · rfl

end Join

end StratifiedComplex

end DefectTQFT

end
