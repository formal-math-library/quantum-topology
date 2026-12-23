/-
Parts of a prime knot diagram with eight ends and at most ten crossings.
-/
import Canon.Lemmas.Diagram.ArcsTo
import Canon.Lemmas.Diagram.TenCrossings

/-!
# Parts of a prime knot diagram with eight ends and at most ten crossings

Most parts of a prime knot diagram with eight ends and at most ten crossings give off a crossing or
a clasp, that is, two crossings with two arcs between them, so that at most eight ends are left.
This fails for two kinds of parts.

Suppose that neither a crossing nor a clasp comes off.  If one of them has two free ends, then it
cuts the part in two, and a side with at most four crossings hangs on a single arc.  Otherwise each
crossing has at most one free end, and some crossing `x` with a free end has another such crossing
`y` straight ahead, since there are at most ten crossings.  The two crossings cut the part in two
sides, and each side contains a crossing without free ends.  So there are ten crossings, and `x` and
`y` can be given to the two sides so that either of them gets six ends and five crossings.

## Main results

* `Diagram.PD.IsPrime.exists_numOut_eq_four`: small parts with four ends are made up of two such
  parts.
* `Diagram.PD.IsPrime.exists_two_parts`: parts with eight ends and at most ten crossings.
-/

namespace Diagram

namespace PD

variable {D : PD} {X T U K M : Set D.Crossing} {c : D.Crossing}

/-- A part of a knot diagram with four ends and two to five crossings is made up of two such
parts. -/
theorem IsPrime.exists_numOut_eq_four (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hT : D.numOut T = 4) (hT' : Tᶜ.Nonempty) (h1 : 1 < T.ncard) (h5 : T.ncard ≤ 5) :
    ∃ V ⊂ T, V.Nonempty ∧ D.numOut V = 4 ∧ D.numOut (T \ V) = 4 := by
  by_contra! h
  have h2 := hP.five_mul_numOut_lt hk (hP.isDiscPart_of_numOut_lt
    ((Set.ncard_pos (Set.toFinite _)).1 (by omega)) (by omega)) hT' (by omega) h1
    fun U hU hne hU4 => by
      obtain ⟨x, hx, hxU⟩ := Set.exists_of_ssubset hU
      have h3 := hP.four_le_numOut (S := T \ U) ⟨x, hx, hxU⟩
        (hT'.mono (Set.compl_subset_compl.2 Set.sdiff_subset))
      have h4 := h U hU hne hU4
      omega
  omega

/-- If a part with four ends cuts a part in two, then each of the two sides comes off. -/
theorem IsPrime.exists_sides_sdiff (hP : D.IsPrime) (hX : D.IsDiscPart X) (hU : U ⊆ X)
    (hU4 : D.numOut U = 4) (hU8 : D.numOut (X \ U) ≤ 8)
    (hin : ¬ ((SimpleGraph.fromRel D.Adj).induce (X \ U)).Preconnected) :
    ∃ K L, Disjoint K L ∧ K ∪ L = X \ U ∧ (D.numOut K = 4 ∧ D.numOut (X \ K) ≤ 6) ∧
      D.numOut L = 4 ∧ D.numOut (X \ L) ≤ 6 := by
  have key : ∀ K ⊆ X \ U, K.Nonempty → ((X \ U) \ K).Nonempty →
      D.numOut ((X \ U) \ K) = 4 → (∀ d : D.Dart, d.1 ∈ K → (D.edge d).1 ∉ (X \ U) \ K) →
        D.numOut (X \ K) ≤ 6 := by
    intro K hK hne hL hL4 hcl
    obtain ⟨d, hd, hd'⟩ := hX.exists_arc (Set.sdiff_subset.trans Set.sdiff_subset) hL
      (hne.mono fun x hx => ⟨(hK hx).1, fun h => h.2 hx⟩)
    have h1 := numOut_union_lt hd hd'.2 (T := U) (by_contra fun h => hcl (D.edge d)
      (by_contra fun h' => hd'.2 ⟨⟨hd'.1, h⟩, h'⟩) (by rwa [D.edge_edge]))
    have e : (X \ U) \ K ∪ U = X \ K := by
      ext x
      have h1 : x ∈ U → x ∈ X := fun h => hU h
      have h2 : x ∈ K → x ∉ U := fun h => (hK h).2
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    obtain ⟨m, hm⟩ := D.even_numOut (X \ K)
    rw [e] at h1
    omega
  obtain ⟨u, hu, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut U ≠ 0 by omega)
  obtain ⟨K, hK, hne, hL, hK4, hL4, hcl⟩ := hP.exists_sides hU8 (fun h => h.2 hu) hin
  have e : (X \ U) \ ((X \ U) \ K) = K := Set.sdiff_sdiff_cancel_left hK
  refine ⟨K, _, Set.disjoint_sdiff_right, Set.union_sdiff_cancel hK, ⟨hK4, key K hK hne hL hL4 hcl⟩,
    hL4, key _ Set.sdiff_subset hL (by rwa [e]) (by rwa [e]) fun d hd hd' => ?_⟩
  rw [e] at hd'
  exact hcl _ hd' (by rwa [D.edge_edge])

/-- Two crossings on the rim of a part with one free end each, one straight ahead of the other, cut
the part in two. -/
theorem IsPrime.exists_sides_of_opp (hP : D.IsPrime) (hX : D.IsDiscPart X)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) {x y : D.Crossing} {i j : ZMod 4} (hx : x ∈ X)
    (hxi : (D.edge (x, i)).1 ∉ X) (hx1 : D.numTo x Xᶜ ≤ 1) (hxy' : (D.edge (x, i + 2)).1 = y)
    (hy : y ∈ X) (hyj : (D.edge (y, j)).1 ∉ X) (h1 : D.numTo x {y} = 1) :
    ∃ M ⊆ X \ {x, y}, (∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ (X \ {x, y}) \ M) ∧
      (D.edge (x, i + 1)).1 ∈ M ∧ (D.edge (x, i + 3)).1 ∈ (X \ {x, y}) \ M := by
  have hxy : x ≠ y := fun h => hloop x (i + 2) (hxy'.trans h.symm)
  set Z := X \ {x, y} with hZ
  have hxZ' : x ∉ Z := fun h => h.2 (by simp)
  have hyZ' : y ∉ Z := fun h => h.2 (by simp)
  have hxyX := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
  -- the closed curve through the two crossings separates the others
  have hA : ((SimpleGraph.fromRel D.Adj).induce {x, y}).Preconnected :=
    preconnected_induce_insert (hP.isDiscPart_singleton y).inside (by simpa using hxy) ⟨_, hxy'⟩
  obtain ⟨g, hg, hg'⟩ := exists_potential_of_preconnected hA hX.outside (x := (x, i)) (y := (y, j))
    (by simp) hxi (by simp) hyj
  have hrot : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by rw [← nextCorner_edge, hg]
  have hflow : ∀ c ∈ X, ∀ k, (c, k) ≠ (x, i) → (c, k) ≠ (y, j) →
      ¬ (c ∈ ({x, y} : Set D.Crossing) ∧ (D.edge (c, k)).1 ∈ ({x, y} : Set D.Crossing)) →
      g (D.edge (c, k)) = g (c, k) := by
    intro c hc k h7 h8 h9
    have h10 : ∀ {z : D.Dart}, (D.edge z).1 ∉ X → (c, k) ≠ D.edge z := fun h e => h (e ▸ hc)
    have h11 := hg' (c, k) h9 fun h => h.1 hc
    simp only [arcFlow, Pi.sub_apply, Pi.single_apply, if_neg h7, if_neg h8, if_neg (h10 hxi),
      if_neg (h10 hyj)] at h11
    exact (sub_eq_zero.1 (by simpa using h11)).symm
  have hconst : ∀ c ∈ Z, ∀ k l, g (c, k) = g (c, l) := fun c hc =>
    eq_of_forall_add_one fun k => (hrot (c, k)).trans (hflow c hc.1 k
      (fun h => hxZ' ((Prod.ext_iff.1 h).1.subst hc))
      (fun h => hyZ' ((Prod.ext_iff.1 h).1.subst hc)) fun h => hc.2 h.1)
  have hxk : ∀ k, k ≠ i → k ≠ i + 2 → (D.edge (x, k)).1 ∈ Z := by
    intro k hk hk'
    refine ⟨by_contra fun h9 => hk (eq_of_numTo_le_one hx1 h9 hxi), fun h9 => ?_⟩
    rcases h9 with h9 | h9
    · exact hloop _ _ h9
    · exact hk' (eq_of_numTo_le_one h1.le h9 hxy')
  have key : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 2 ∧
      i + 3 + 1 = i := by
    decide
  obtain ⟨k1, k2, k3, k4, k5⟩ := key i
  refine ⟨{c | c ∈ Z ∧ g (c, 0) = g (x, i + 1)}, fun c hc => hc.1, ?_, ?_, ?_⟩
  · rintro ⟨c, k⟩ hc ⟨h7, h8⟩
    refine h8 ⟨h7, (hconst _ h7 0 (D.edge (c, k)).2).trans ((hflow c hc.1.1 k ?_ ?_ ?_).trans
      ((hconst c hc.1 k 0).trans hc.2))⟩
    · exact fun h => hxZ' ((Prod.ext_iff.1 h).1.subst hc.1)
    · exact fun h => hyZ' ((Prod.ext_iff.1 h).1.subst hc.1)
    · exact fun h => hc.1.2 h.1
  · have h7 := hxk _ k1 k2
    refine ⟨h7, (hconst _ h7 0 (D.edge (x, i + 1)).2).trans (hflow x hx (i + 1) ?_ ?_ ?_)⟩
    · exact fun h => k1 (congrArg Prod.snd h)
    · exact fun h => hxy (congrArg Prod.fst h)
    · exact fun h => h7.2 h.2
  · have h7 := hxk _ k3 k4
    refine ⟨h7, fun h => ?_⟩
    have h8 : g (x, i) = g (D.edge (x, i)) := calc
      g (x, i) = g (D.edge (x, i + 3)) := by
        rw [← hrot, show D.rot (x, i + 3) = (x, i) from Prod.ext rfl k5]
      _ = g (x, i + 1) := (hconst _ h7 (D.edge (x, i + 3)).2 0).trans h.2
      _ = g (D.edge (x, i)) := hrot (x, i)
    have h9 := hg' (x, i) (fun h => hxi (hxyX h.2)) fun h => h.1 hx
    have h10 : ((x, i) : D.Dart) ≠ (y, j) := fun h => hxy (congrArg Prod.fst h)
    have h11 : ∀ {z : D.Dart}, (D.edge z).1 ∉ X → (x, i) ≠ D.edge z := fun h e => h (e ▸ hx)
    simp [h8, arcFlow, h10, h11 hxi, h11 hyj] at h9

/-- Let each crossing of a part of a prime knot diagram have at most one free end, and let the arc
straight ahead of it lead to a crossing without free ends.  Then the part is large. -/
theorem IsPrime.five_mul_numOut_lt_of_opp (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hX : D.IsDiscPart X) (hX' : Xᶜ.Nonempty) (hone : ∀ c ∈ X, D.numTo c Xᶜ ≤ 1)
    (hopp : ∀ d : D.Dart, d.1 ∈ X → (D.edge d).1 ∉ X → D.numTo (D.edge (D.opp d)).1 Xᶜ = 0) :
    5 * D.numOut X < 4 * X.ncard := by
  set F := {d : D.Dart | d.1 ∈ X ∧ (D.edge d).1 ∉ X} with hF
  have hF8 : F.ncard = D.numOut X := rfl
  obtain ⟨d₀, hd₀⟩ : F.Nonempty := (Set.ncard_pos (Set.toFinite _)).1
    (four_pos.trans_le (hP.four_le_numOut hX.nonempty hX'))
  replace hone : ∀ d ∈ F, ∀ e : D.Dart, e.1 = d.1 → (D.edge e).1 ∉ X → e = d := by
    rintro d hd ⟨c, j⟩ (rfl : c = d.1) he
    exact Prod.ext rfl (eq_of_numTo_le_one (hone d.1 hd.1) he hd.2)
  set I := {c | c ∈ X ∧ ∀ k, (D.edge (c, k)).1 ∈ X} with hI
  replace hopp : ∀ d ∈ F, (D.edge (D.opp d)).1 ∈ I := by
    intro d hd
    have h1 : (D.edge (D.opp d)).1 ∈ X := by
      by_contra h
      exact (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2
        (congrArg Prod.snd (hone d hd (D.opp d) rfl h))
    exact ⟨h1, fun j => by_contra fun h => (numTo_pos_iff.2 ⟨j, h⟩).ne' (hopp d hd.1 hd.2)⟩
  have hmore : ∃ w : D.Dart, w.1 ∈ I ∧ w ∉ (fun d => D.edge (D.opp d)) '' F := by
    by_contra! hcon
    have hsub : Subsingleton D.Component :=
      Fintype.card_le_one_iff_subsingleton.1 (D.card_component.trans hk).le
    have hrim : ∀ d ∈ F, d.1 ∉ I := fun d hd h => hd.2 (h.2 d.2)
    -- a free end at the crossing of a dart that leads inside is opposite to it
    have hfree : ∀ u : D.Dart, (D.edge u).1 ∈ I → D.opp u ∈ F := by
      intro u hu
      obtain ⟨d, hd, h⟩ := hcon _ hu
      rw [← D.edgePerm.injective h, D.opp_opp]
      exact hd
    let f : D.Dart → Prop := fun u => (u.1 ∈ X ∧ u.1 ∉ I) ∧ (D.edge u).1 ∈ X ∧ (D.edge u).1 ∉ I
    have hfopp : ∀ u, f u → f (D.opp u) := by
      rintro u ⟨hu, hu1, hu2⟩
      refine ⟨hu, by_contra fun h => ?_, fun h => ?_⟩
      · have h1 := hopp (D.opp u) ⟨hu.1, h⟩
        rw [D.opp_opp] at h1
        exact hu2 h1
      · have h1 := hfree _ h
        rw [D.opp_opp] at h1
        exact h1.2 hu1
    have h1 : f (D.rot d₀) := by
      refine ⟨⟨hd₀.1, hrim d₀ hd₀⟩, by_contra fun h => ?_, fun h => ?_⟩
      · exact (by decide : ∀ i : ZMod 4, i + 1 ≠ i) d₀.2
          (congrArg Prod.snd (hone d₀ hd₀ (D.rot d₀) rfl h))
      · exact (by decide : ∀ i : ZMod 4, i + 1 + 2 ≠ i) d₀.2
          (congrArg Prod.snd (hone d₀ hd₀ (D.opp (D.rot d₀)) rfl (hfree _ h).2))
    have h2 := D.eq_of_componentOf_eq f (fun u => by simp [f, D.edge_edge, and_comm])
      (fun u => propext ⟨fun h => D.opp_opp u ▸ hfopp _ h, hfopp u⟩) (Subsingleton.elim
        (D.componentOf (D.rot d₀)) (D.componentOf d₀))
    exact hd₀.2 (h2.mp h1).2.1
  obtain ⟨w, hw, hw'⟩ := hmore
  have h1 : (insert w ((fun d => D.edge (D.opp d)) '' F)).ncard ≤
      (I ×ˢ (Set.univ : Set (ZMod 4))).ncard := by
    refine Set.ncard_le_ncard (Set.insert_subset ⟨hw, trivial⟩ ?_) (Set.toFinite _)
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨hopp d hd, trivial⟩
  rw [Set.ncard_insert_of_notMem hw' (Set.toFinite _), Set.ncard_image_of_injective, hF8,
    Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h1
  · have h2 : ((fun d : D.Dart => d.1) '' F ∪ I).ncard ≤ X.ncard := by
      refine Set.ncard_le_ncard (Set.union_subset ?_ fun c hc => hc.1) (Set.toFinite _)
      rintro _ ⟨d, hd, rfl⟩
      exact hd.1
    rw [Set.ncard_union_eq, Set.InjOn.ncard_image, hF8] at h2
    · omega
    · exact fun d hd e he hde => hone e he d hde hd.2
    · rw [Set.disjoint_left]
      rintro _ ⟨d, hd, rfl⟩ h
      exact hd.2 (h.2 d.2)
  · exact D.edgePerm.injective.comp D.oppPerm.injective

/-- A connected set of crossings lies on one side or on the other one. -/
theorem disjoint_or_disjoint_sdiff (hK : ((SimpleGraph.fromRel D.Adj).induce K).Preconnected)
    (hKT : K ⊆ T) (hM : ∀ d : D.Dart, d.1 ∈ M → (D.edge d).1 ∉ T \ M) :
    Disjoint M K ∨ Disjoint (T \ M) K := by
  rcases (M ∩ K).eq_empty_or_nonempty with h | h
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.2 h)
  refine Or.inr (Set.disjoint_right.2 fun a ha ha' => ha'.2 ?_)
  refine ((SimpleGraph.preconnected_iff_closed.1 hK (M ∩ K) Set.inter_subset_right h
    fun a ha b hb hab => ?_).ge ha).1
  obtain ⟨i, rfl⟩ : D.Adj a b := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
    · exact h
    · exact D.adj_symm h
  exact ⟨by_contra fun h => hM (a, i) ha.1 ⟨hKT hb, h⟩, hb⟩

/-- The other side of a part together with the two crossings that cut it. -/
theorem sdiff_sdiff_pair {x y : D.Crossing} (hx : x ∈ X) (hy : y ∈ X) (hM : M ⊆ X \ {x, y}) :
    X \ ((X \ {x, y}) \ M) = insert x (insert y M) := by
  ext a
  have h : a ∈ M → a ∈ X := fun h => (hM h).1
  rcases eq_or_ne a x with rfl | h1
  · simp [hx]
  rcases eq_or_ne a y with rfl | h2
  · simp [hy]
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- One of the two crossings belongs to each side. -/
theorem sdiff_insert_pair {x y : D.Crossing} (hy : y ∈ X) (hxy : x ≠ y) (hM : y ∉ M) :
    X \ insert x M = insert y ((X \ {x, y}) \ M) := by
  ext a
  rcases eq_or_ne a y with rfl | h1
  · simp [hy, hxy.symm, hM]
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Let one or two crossings with four ends be taken off a part with eight ends and at most ten
crossings so that at most eight ends are left.  If what is left is not connected, then a part with
four ends and at most four crossings hangs on a single arc. -/
theorem IsPrime.exists_hanging (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X = 8)
    (h10 : X.ncard ≤ 10) (hS : ¬ D.Sheds X) {U : Set D.Crossing} (hU : U ⊆ X) (hne : U.Nonempty)
    (hU2 : U.ncard ≤ 2) (hU4 : D.numOut U = 4) (hU8 : D.numOut (X \ U) ≤ 8) :
    ∃ K ⊆ X, K.ncard ≤ 4 ∧ D.numOut K = 4 ∧ D.numOut (X \ K) = 6 := by
  have hproper : ∀ K ⊆ X, D.numOut K = 4 → (X \ K).Nonempty := fun K hK hK4 =>
    Set.sdiff_nonempty.2 fun h => by
      rw [hK.antisymm h] at hK4
      omega
  by_cases hin : ((SimpleGraph.fromRel D.Adj).induce (X \ U)).Preconnected
  · exact absurd ⟨U, hU, hne, hU2, hU4, hP.isDiscPart_sdiff hX hU hU4 (by omega)
      (hproper U hU hU4) hin, hU8⟩ hS
  obtain ⟨K, L, hKL, e, ⟨hK4, hK6⟩, hL4, hL6⟩ := hP.exists_sides_sdiff hX hU hU4 hU8 hin
  have key : ∀ K ⊆ X, D.numOut K = 4 → D.numOut (X \ K) ≤ 6 → D.numOut (X \ K) = 6 := by
    intro K hK hK4 hK6
    obtain ⟨k, hk, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut K ≠ 0 by omega)
    obtain ⟨d, hd, hd'⟩ := hX.exists_arc hK ⟨_, hk⟩ (hproper K hK hK4)
    have h1 := numOut_union_lt hd hd'.2 hd'
    rw [Set.union_sdiff_cancel hK, h8] at h1
    obtain ⟨m, hm⟩ := D.even_numOut (X \ K)
    omega
  have hKX := (e ▸ Set.subset_union_left : K ⊆ X \ U).trans Set.sdiff_subset
  have hLX := (e ▸ Set.subset_union_right : L ⊆ X \ U).trans Set.sdiff_subset
  have h2 := Set.ncard_union_eq hKL (Set.toFinite _) (Set.toFinite _)
  have h3 := Set.ncard_sdiff_add_ncard_of_subset hU
  have h4 := hne.ncard_pos
  rw [e] at h2
  rcases (by omega : K.ncard ≤ 4 ∨ L.ncard ≤ 4) with h | h
  exacts [⟨K, hKX, h, hK4, key K hKX hK4 hK6⟩, ⟨L, hLX, h, hL4, key L hLX hL4 hL6⟩]

/-- Let a part with four ends and at most four crossings hang on a single arc.  If neither a
crossing nor a clasp comes off, then four ends are left of the part without one of its crossings. -/
theorem IsPrime.exists_mem_of_hanging (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hX : D.IsDiscPart X) (hX' : Xᶜ.Nonempty) (h8 : D.numOut X = 8) (hS : ¬ D.Sheds X) (hK : K ⊆ X)
    (h4 : K.ncard ≤ 4) (hK4 : D.numOut K = 4) (hK6 : D.numOut (X \ K) = 6) :
    ∃ c ∈ K, D.numOut (K \ {c}) = 4 := by
  have hoff : ∀ U ⊆ K, U.ncard ≤ 2 → D.numOut U = 4 → K \ U = ∅ ∨ D.numOut (K \ U) = 4 →
      8 < D.numOut (X \ U) := by
    intro U hU hU2 hU4 hKU
    by_contra h
    obtain ⟨u, hu, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut U ≠ 0 by omega)
    have e : X \ U = (K \ U) ∪ (X \ K) := by
      rw [Set.union_comm, Set.sdiff_union_sdiff_cancel hK hU]
    obtain ⟨l, hl, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut (X \ K) ≠ 0 by omega)
    have hin := hP.preconnected_of_numOut_lt (show D.numOut (X \ K) < 8 by omega)
    refine hS ⟨U, hU.trans hK, ⟨_, hu⟩, hU2, hU4, hP.isDiscPart_sdiff hX (hU.trans hK) hU4
      (by omega) ⟨_, e.ge (Or.inr hl)⟩ ?_, not_lt.1 h⟩
    rw [e]
    rcases hKU with h1 | h1
    · rwa [h1, Set.empty_union]
    · have h2 := numOut_union_add (D := D) (S := K \ U) (T := X \ K)
        (Set.disjoint_sdiff_right.mono_left Set.sdiff_subset)
      rw [← e] at h2
      obtain ⟨a, ha, ha'⟩ := (Set.ncard_pos (Set.toFinite _)).1
        (show 0 < D.arcsTo (K \ U) (X \ K) by omega)
      exact preconnected_induce_union (hP.preconnected_of_numOut_lt (by omega)) hin ha ha'
        fun h => ha'.2 (h ▸ ha.1)
  obtain ⟨c, hc, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut K ≠ 0 by omega)
  rcases (Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite _) |>.2 ⟨_, hc⟩)).lt_or_eq with h1 | h1
  · obtain ⟨V, hV, -, hV4, hW4⟩ := hP.exists_numOut_eq_four hk hK4
      (hX'.mono (Set.compl_subset_compl.2 hK)) h1 (by omega)
    have e : K \ (K \ V) = V := Set.sdiff_sdiff_cancel_left hV.subset
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hV.subset
    by_cases hV1 : V.ncard = 1
    · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.1 hV1
      exact ⟨v, hV.subset rfl, hW4⟩
    by_cases hW1 : (K \ V).ncard = 1
    · obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 hW1
      exact ⟨w, (hw.ge rfl).1, by rwa [← hw, e]⟩
    have hne : ∀ {U : Set D.Crossing}, D.numOut U = 4 → 0 < U.ncard := fun hU => by
      obtain ⟨u, hu, -⟩ := Set.nonempty_of_ncard_ne_zero (show D.numOut _ ≠ 0 by rw [hU]; norm_num)
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hu⟩
    have h3 := hne hV4
    have h5 := hne hW4
    have h6 := hoff V hV.subset (by omega) hV4 (Or.inr hW4)
    have h7 := hoff (K \ V) Set.sdiff_subset (by omega) hW4 (Or.inr (by rwa [e]))
    have h8' := numOut_sdiff_add_numOut_sdiff (D := D) (hV.subset.trans hK)
      (Set.sdiff_subset.trans hK) (Set.disjoint_sdiff_right (s := V) (t := K))
    rw [Set.union_sdiff_cancel hV.subset] at h8'
    obtain ⟨m, hm⟩ := D.even_numOut (X \ V)
    omega
  · obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 h1.symm
    have := hoff {c} le_rfl (by simp) hK4 (Or.inl Set.sdiff_self)
    omega

/-- Let a part with four ends hang on a single arc.  If a crossing of it has two free ends and four
ends are left without it, then this crossing comes off. -/
theorem IsPrime.sheds_of_hanging (hP : D.IsPrime) (hX : D.IsDiscPart X) (h8 : D.numOut X = 8)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (hK : K ⊆ X) (hK4 : D.numOut K ≤ 4)
    (hK6 : D.numOut (X \ K) ≤ 6) (hc : c ∈ K) (hcK : D.numOut (K \ {c}) ≤ 4)
    (hcX : D.numOut (X \ {c}) ≤ 8) : D.Sheds X := by
  have hKX : (X \ K).Nonempty := Set.sdiff_nonempty.2 fun h => by
    rw [hK.antisymm h] at hK4
    omega
  have e : X \ {c} = (K \ {c}) ∪ (X \ K) := by
    rw [Set.union_comm, Set.sdiff_union_sdiff_cancel hK (Set.singleton_subset_iff.2 hc)]
  refine (hX.sdiff_singleton (hK hc) ?_ (e ▸ hKX.mono Set.subset_union_right) ?_).sheds hcX (hK hc)
    hloop
  · have h1 := numOut_sdiff_singleton (hK hc) (hloop c)
    have h2 := numTo_add_numTo_compl c X
    rw [numTo_sdiff_self hloop] at h1
    omega
  rw [e]
  rcases (K \ {c}).eq_empty_or_nonempty with h | h
  · rw [h, Set.empty_union]
    exact hP.preconnected_of_numOut_lt (by omega)
  obtain ⟨d, hd, hd'⟩ := hX.exists_arc hK ⟨c, hc⟩ hKX
  have h1 := numOut_union_lt hd hd'.2 hd'
  rw [Set.union_sdiff_cancel hK, h8] at h1
  have h2 := numOut_union_add (D := D) (S := K \ {c}) (T := X \ K)
    (Set.disjoint_sdiff_right.mono_left Set.sdiff_subset)
  have h3 := hP.four_le_numOut h ⟨c, fun h => h.2 rfl⟩
  obtain ⟨m, hm⟩ := D.even_numOut (X \ K)
  rw [← e] at h2
  obtain ⟨a, ha, ha'⟩ := (Set.ncard_pos (Set.toFinite _)).1
    (show 0 < D.arcsTo (K \ {c}) (X \ K) by omega)
  exact preconnected_induce_union (hP.preconnected_of_numOut_lt (by omega))
    (hP.preconnected_of_numOut_lt (by omega)) ha ha' (hloop _ _)

/-- **Parts with eight ends and at most ten crossings.**  If neither a crossing nor a clasp comes
off such a part, then a part with four ends and at most four crossings hangs on a single arc, or the
part is made up of two parts with six ends and five crossings each. -/
theorem IsPrime.exists_two_parts (hP : D.IsPrime) (hk : D.numComponentsB = 1) (hX : D.IsDiscPart X)
    (hX' : Xᶜ.Nonempty) (h8 : D.numOut X = 8) (h10 : X.ncard ≤ 10) (hS : ¬ D.Sheds X) :
    (∃ K ⊆ X, K.ncard ≤ 4 ∧ D.numOut K = 4 ∧ D.numOut (X \ K) = 6) ∨
      ∃ K ⊆ X, (K.ncard = 5 ∧ D.numOut K = 6) ∧ (X \ K).ncard = 5 ∧ D.numOut (X \ K) = 6 := by
  obtain ⟨x₀, hx₀⟩ := hX.nonempty
  obtain ⟨y₀, hy₀⟩ := hX'
  have hloop := hP.edge_fst_ne_self fun h : x₀ = y₀ => hy₀ (h ▸ hx₀)
  refine or_iff_not_imp_left.2 fun hcon => ?_
  push Not at hcon
  -- no crossing and no clasp has two free ends
  have hoff : ∀ U ⊆ X, U.Nonempty → U.ncard ≤ 2 → D.numOut U = 4 → D.arcsTo U Xᶜ ≤ 1 := by
    intro U hU hne hU2 hU4
    by_contra h
    have h1 := numOut_sdiff_add (D := D) hU
    obtain ⟨K, hK, hK4, h4, h6⟩ := hP.exists_hanging hX h8 h10 hS hU hne hU2 hU4 (by omega)
    exact hcon K hK hK4 h4 h6
  have hone : ∀ c ∈ X, D.numTo c Xᶜ ≤ 1 := fun c hc => by
    have h1 := hoff {c} (Set.singleton_subset_iff.2 hc) (Set.singleton_nonempty c) (by simp)
      (numOut_singleton (hloop c))
    rwa [arcsTo_singleton] at h1
  have hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → D.numTo x Xᶜ = 1 → D.numTo y Xᶜ = 1 →
      0 < D.numTo x {y} → D.numTo x {y} = 1 := by
    intro x hx y hy hxy hx1 hy1 h0
    have h1 := numOut_insert (S := {y}) (c := x) (by simpa using hxy) (hloop x)
    rw [numOut_singleton (hloop y)] at h1
    have h2 := hP.four_le_numOut (S := {x, y}) (Set.insert_nonempty _ _)
      ⟨y₀, by rintro (rfl | rfl) <;> exact hy₀ ‹_›⟩
    by_contra h3
    have h4 := hoff {x, y} (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))
      (Set.insert_nonempty _ _) (Set.ncard_pair hxy).le (by omega)
    rw [Set.insert_eq, arcsTo_union (by simpa using hxy), arcsTo_singleton, arcsTo_singleton] at h4
    omega
  have hnum : ∀ {x y K}, D.IsSide X x y K → D.numTo x {y} = 1 ∧
      D.numTo x K + D.numTo x ((X \ {x, y}) \ K) = 2 ∧
        D.numOut K + D.numOut ((X \ {x, y}) \ K) = 10 ∧ 4 ≤ D.numOut K ∧
          4 ≤ D.numOut ((X \ {x, y}) \ K) := by
    intro x y K h
    have hxy : Disjoint ({x} : Set D.Crossing) {y} := by simpa using h.ne
    have h1 := hpair x h.left_mem y h.right_mem h.ne h.numTo_left h.numTo_right h.numTo_pos
    have h2 := numOut_union h.notMem Set.disjoint_sdiff_right
    have h3 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := K) (t := X \ {x, y})) x
    rw [Set.union_sdiff_cancel h.subset] at h2 h3
    have h4 : ({x, y} : Set D.Crossing) ⊆ X :=
      Set.insert_subset h.left_mem (Set.singleton_subset_iff.2 h.right_mem)
    have h5 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := {x, y}) (t := X)) x
    rw [Set.union_sdiff_cancel h4, Set.insert_eq, numTo_union hxy, ← Set.insert_eq,
      ← numTo_sdiff_self hloop x {x}, Set.sdiff_self] at h5
    have h6 := numOut_sdiff_add (D := D) h4
    have h7 := numOut_insert (S := {y}) (c := x) (by simpa using h.ne) (hloop x)
    rw [numOut_singleton (hloop y)] at h7
    rw [Set.insert_eq, arcsTo_union hxy, arcsTo_singleton, arcsTo_singleton, h.numTo_left,
      h.numTo_right, ← Set.insert_eq] at h6
    have h8 := numTo_add_numTo_compl x X
    have h9 := h.numTo_left
    have h10 : D.numTo x ∅ = 0 := by simp [numTo]
    exact ⟨h1, by omega, by omega, hP.four_le_numOut h.nonempty ⟨y₀, fun h' => hy₀ (h.subset h').1⟩,
      hP.four_le_numOut h.nonempty_sdiff ⟨y₀, fun h' => hy₀ h'.1.1⟩⟩
  -- the sides of two crossings on the rim, one straight ahead of the other
  have hside : ∀ x ∈ X, ∀ i, (D.edge (x, i)).1 ∉ X → D.numTo (D.edge (x, i + 2)).1 Xᶜ ≠ 0 →
      ∃ K, D.IsSide X x (D.edge (x, i + 2)).1 K ∧ D.numTo x K = 1 := by
    intro x hx i hxi hy0
    have hx1 : D.numTo x Xᶜ = 1 := (hone x hx).antisymm (numTo_pos_iff.2 ⟨i, hxi⟩)
    have hy : (D.edge (x, i + 2)).1 ∈ X := by_contra fun h =>
      (by decide : ∀ i : ZMod 4, i + 2 ≠ i) i (eq_of_numTo_le_one hx1.le h hxi)
    have hy1 := (hone _ hy).antisymm (Nat.pos_of_ne_zero hy0)
    obtain ⟨j, hj⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero hy0)
    have h0 : 0 < D.numTo x {(D.edge (x, i + 2)).1} := numTo_pos_iff.2 ⟨i + 2, rfl⟩
    have h1 := hpair x hx _ hy (hloop _ _).symm hx1 hy1 h0
    obtain ⟨M, hM, hcl, hM1, hN1⟩ := hP.exists_sides_of_opp hX hloop hx hxi hx1.le rfl hy hj h1
    have h2 : D.IsSide X x (D.edge (x, i + 2)).1 M :=
      ⟨hx, hy, (hloop _ _).symm, hx1, hy1, h0, hM, ⟨_, hM1⟩, ⟨_, hN1⟩, hcl⟩
    have h3 := (hnum h2).2.1
    have h4 := numTo_pos_iff.2 ⟨_, hM1⟩
    have h5 := numTo_pos_iff.2 ⟨_, hN1⟩
    exact ⟨M, h2, by omega⟩
  -- each side contains a crossing without free ends
  have hinner : ∀ {x y K}, D.IsSide X x y K → D.numTo x K = 1 → ∃ a ∈ K, D.numTo a Xᶜ = 0 := by
    by_contra! hex
    obtain ⟨K, ⟨⟨x, y, h, hx⟩, hK⟩, hmin⟩ := Set.exists_min_image
      {K | (∃ x y, D.IsSide X x y K ∧ D.numTo x K = 1) ∧ ∀ a ∈ K, D.numTo a Xᶜ ≠ 0} Set.ncard
      (Set.toFinite _) (by
        obtain ⟨x, y, K, h, hx, hK⟩ := hex
        exact ⟨K, ⟨x, y, h, hx⟩, hK⟩)
    obtain ⟨z, hz⟩ := h.nonempty
    set L := (X \ {x, y}) \ K with hL
    have hKX : K ⊆ X := fun a ha => (h.subset ha).1
    have hzX := hKX hz
    obtain ⟨k, hk⟩ := numTo_pos_iff.1 (Nat.pos_of_ne_zero (hK z hz))
    set z' := (D.edge (z, k + 2)).1 with hz'
    have hz'X : z' ∈ X := by_contra fun h => (by decide : ∀ i : ZMod 4, i + 2 ≠ i) k
      (eq_of_numTo_le_one (hone z hzX) h hk)
    -- what does not lie on the other side is on the rim
    have hrim : ∀ a ∈ X, a ∉ L → a ∈ insert x (insert y K) := fun a ha haL => by
      by_contra h1
      exact haL ⟨⟨ha, fun h2 => h1 (h2.imp_right fun h2 => Or.inl h2)⟩,
        fun h2 => h1 (Or.inr (Or.inr h2))⟩
    have hrim' : ∀ a ∈ insert x (insert y K), D.numTo a Xᶜ ≠ 0 := by
      rintro a (rfl | rfl | ha)
      exacts [h.numTo_left.trans_ne one_ne_zero, h.numTo_right.trans_ne one_ne_zero, hK a ha]
    have hz'L : z' ∉ L := h.notMem _ hz
    have hcard2 : ∀ {x y : D.Crossing} {S : Set D.Crossing}, x ≠ y → S ⊆ X \ {x, y} →
        (insert x (insert y S)).ncard = S.ncard + 2 := by
      intro x y S hxy hS
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem fun h => (hS h).2 (Or.inr rfl)]
      rintro (h | h)
      exacts [hxy h, (hS h).2 (Or.inl rfl)]
    obtain ⟨K₁, h₁, hz1, hd⟩ : ∃ K₁, D.IsSide X z z' K₁ ∧ D.numTo z K₁ = 1 ∧ Disjoint K₁ L := by
      obtain ⟨K₁, h₁, hz1⟩ := hside z hzX k hk (hrim' _ (hrim _ hz'X hz'L))
      have h2 := hnum h
      have h3 : L ⊆ X \ {z, z'} := fun a ha =>
        ⟨ha.1.1, by rintro (rfl | rfl); exacts [ha.2 hz, hz'L ha]⟩
      rw [← hL] at h2
      rcases disjoint_or_disjoint_sdiff (hP.preconnected_of_numOut_lt (S := L) (by omega)) h3
        h₁.notMem with h3 | h3
      · exact ⟨K₁, h₁, hz1, h3⟩
      · have h4 := hnum h₁
        exact ⟨_, h₁.sdiff, by omega, h3⟩
    have h2 := hnum h₁
    obtain ⟨i, hi⟩ := numTo_pos_iff.1 (show 0 < D.numTo z ((X \ {z, z'}) \ K₁) by omega)
    have h3 : insert z (insert z' (insert (D.edge (z, i)).1 K₁)) ⊆ insert x (insert y K) := by
      have h4 : ∀ a ∈ K₁, a ∈ insert x (insert y K) := fun a ha =>
        hrim a (h₁.subset ha).1 (Set.disjoint_left.1 hd ha)
      rintro a (rfl | rfl | rfl | ha)
      exacts [Or.inr (Or.inr hz), hrim _ hz'X hz'L, hrim _ hi.1.1 (h.notMem _ hz), h4 a ha]
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    rw [hcard2 h.ne h.subset, hcard2 h₁.ne (Set.insert_subset hi.1 h₁.subset),
      Set.ncard_insert_of_notMem hi.2] at h4
    have h5 := hmin K₁ ⟨⟨_, _, h₁, hz1⟩, fun a ha => hrim' a (h3 (by simp [ha]))⟩
    omega
  -- two crossings on the rim, one straight ahead of the other
  obtain ⟨x, y, M, h, hxM, hM4⟩ :
      ∃ x y M, D.IsSide X x y M ∧ D.numTo x M = 1 ∧ D.numOut M = 4 := by
    obtain ⟨x, y, M, h, hxM⟩ : ∃ x y M, D.IsSide X x y M ∧ D.numTo x M = 1 := by
      by_contra! hex
      have h1 := hP.five_mul_numOut_lt_of_opp hk hX ⟨y₀, hy₀⟩ hone fun d hd hd' => by
        by_contra h2
        obtain ⟨K, hK, hK1⟩ := hside d.1 hd d.2 hd' h2
        exact hex _ _ K hK hK1
      omega
    have h1 := hnum h
    obtain ⟨m, hm⟩ := D.even_numOut M
    rcases (by omega : D.numOut M = 4 ∨ D.numOut ((X \ {x, y}) \ M) = 4) with h2 | h2
    · exact ⟨x, y, M, h, hxM, h2⟩
    · exact ⟨x, y, _, h.sdiff, by omega, h2⟩
  set N := (X \ {x, y}) \ M with hN
  have h1 := hnum h
  have h2 := hnum (h.symm hloop)
  rw [Set.pair_comm, ← hN] at h2
  rw [← hN] at h1
  -- the free ends of the two sides
  have hfree : ∀ {K : Set D.Crossing}, D.IsSide X x y K → D.numTo x K = 1 →
      D.numOut K ≤ K.ncard + D.numTo y K := by
    intro K h hK
    obtain ⟨a, ha, ha0⟩ := hinner h hK
    have h1 : D.arcsTo K Xᶜ ≤ (K \ {a}).ncard := by
      refine Set.ncard_le_ncard_of_injOn Prod.fst (fun d hd => ⟨hd.1, fun h => ?_⟩) ?_
        (Set.toFinite _)
      · rw [← Set.mem_singleton_iff.1 h] at ha0
        exact (numTo_pos_iff.2 ⟨d.2, hd.2⟩).ne' ha0
      · rintro ⟨u, i⟩ hd ⟨u', j⟩ he (rfl : u = u')
        exact Prod.ext rfl (eq_of_numTo_le_one (hone u (h.subset hd.1).1) hd.2 he.2)
    have h2 : D.numOut K ≤ D.arcsTo K Xᶜ + (D.arcsTo K {x} + D.arcsTo K {y}) := by
      refine (Set.ncard_le_ncard (t := {d : D.Dart | d.1 ∈ K ∧ (D.edge d).1 ∈ Xᶜ} ∪
        ({d : D.Dart | d.1 ∈ K ∧ (D.edge d).1 ∈ ({x} : Set _)} ∪
          {d : D.Dart | d.1 ∈ K ∧ (D.edge d).1 ∈ ({y} : Set _)})) (fun d hd => ?_)
        (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
      by_contra h1
      simp only [Set.mem_union, Set.mem_ofPred_eq, hd.1, true_and, not_or] at h1
      exact h.notMem d hd.1 ⟨⟨not_not.1 h1.1, fun h2 => h2.elim h1.2.1 h1.2.2⟩, hd.2⟩
    rw [arcsTo_comm K {x}, arcsTo_comm K {y}, arcsTo_singleton, arcsTo_singleton] at h2
    have h3 := Set.ncard_sdiff_singleton_add_one ha (Set.toFinite _)
    omega
  have hxN : D.numTo x N = 1 := by omega
  have h3 := hfree h hxM
  have h4 := hfree h.sdiff hxN
  rw [← hN] at h4
  have hxM' : x ∉ M := fun h' => (h.subset h').2 (Or.inl rfl)
  have hyM : y ∉ M := fun h' => (h.subset h').2 (Or.inr rfl)
  have hMX : M ⊆ X := fun a ha => (h.subset ha).1
  have hNX : N ⊆ X := fun a ha => ha.1.1
  have h5 := Set.ncard_sdiff_add_ncard_of_subset hNX
  have h6 := numOut_insert hyM (hloop y)
  have e1 : X \ N = insert x (insert y M) := sdiff_sdiff_pair h.left_mem h.right_mem h.subset
  have hxyM : x ∉ insert y M := fun h' => h'.elim h.ne hxM'
  have h7 := numOut_insert hxyM (hloop x)
  have h8 := Set.ncard_insert_of_notMem hxyM (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hyM (Set.toFinite _)] at h8
  rw [Set.insert_eq y M, numTo_union (by simpa using hyM), ← Set.insert_eq, ← e1] at h7
  rw [← e1] at h8
  by_cases ht : D.numTo y M = 0
  · have e2 : X \ insert x M = insert y N := sdiff_insert_pair h.right_mem h.ne hyM
    have hyN : y ∉ N := fun h' => h'.1.2 (Or.inr rfl)
    have h9 := numOut_insert hxM' (hloop x)
    have h10 := numOut_insert hyN (hloop y)
    rw [← e2] at h10
    refine ⟨insert x M, Set.insert_subset h.left_mem hMX, ⟨?_, by omega⟩, ?_, by omega⟩
    · rw [Set.ncard_insert_of_notMem hxM' (Set.toFinite _)]
      omega
    · rw [e2, Set.ncard_insert_of_notMem hyN (Set.toFinite _)]
      omega
  by_cases ht2 : D.numTo y M = 1
  · refine ⟨N, hNX, ?_⟩
    omega
  · refine (hcon (X \ N) Set.sdiff_subset (by omega) (by omega) ?_).elim
    rw [Set.sdiff_sdiff_cancel_left hNX]
    omega

end PD

end Diagram
