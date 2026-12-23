/-
Maps of a decorated sphere carry pieces of wall to pieces of wall.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.LikePunctures
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Basic

/-!
# Pieces of wall and maps of a decorated sphere

The walls of a drawn sphere without its punctures fall into pieces, each from a puncture to a
puncture.  A map of the sphere to itself that keeps punctures and labels carries pieces to pieces,
so it joins the walls that are turned as `HasRibbonBraid` says.

## Main results

* `DefectTQFT.RTDefect.joinedIn_openWalls`: along a piece one can go between the punctures.
* `DefectTQFT.RTDefect.isJoined_of_isPreconnected`: walls connected off the punctures are joined.
* `DefectTQFT.RTDefect.HasRibbonBraid.isJoined`: a map with a ribbon braid keeps the joined walls.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Edges

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {W : Set S.Space}

/-- Inside a part of an edge one can go from every point to every other one. -/
theorem joinedIn_edgePoint {a b : ℕ} (h : {a, b} ∈ S.faces) {J : Set ℝ} (hJ : J.OrdConnected)
    (hW : ∀ r ∈ J, edgePoint h r ∈ W) {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) :
    JoinedIn W (edgePoint h r) (edgePoint h s) :=
  ((((convex_iff_ordConnected.2 hJ).isPathConnected ⟨r, hr⟩).image
    (continuous_edgePoint h)).joinedIn _ (mem_image_of_mem _ hr) _ (mem_image_of_mem _ hs)).mono
      (image_subset_iff.2 hW)

/-- Near a vertex there are points on the edges there. -/
theorem exists_near {a b : ℕ} (hab : IsWallEdge S a b) {p : S.Space → Prop}
    (hp : ∀ x₀ : S.Space, S.support x₀.1 = {a} → ∀ᶠ x in 𝓝 x₀, p x) :
    ∃ x : S.Space, S.support x.1 = {a, b} ∧ p x := by
  have hf : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
  obtain ⟨t, ht, ht'⟩ := (((continuous_edgePoint hf).continuousAt.eventually
    (hp _ (support_edgePoint_zero hf))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨_, support_edgePoint hf hab.1 ht', ht⟩

/-- Along a path of edges one can go from its first edge to its last one. -/
theorem joinedIn_of_isChain {l : List ℕ} :
    ∀ {a c p u : ℕ} {x y : S.Space}, (a :: c :: l).IsChain (IsWallEdge S) →
      (∀ v ∈ (c :: l).dropLast, ∀ z : S.Space, S.support z.1 = {v} → z ∈ W) →
      (∀ u w, [u, w] <:+: a :: c :: l → ∀ z : S.Space, S.support z.1 = {u, w} → z ∈ W) →
      [u, p] <:+ a :: c :: l → S.support x.1 = {a, c} → S.support y.1 = {p, u} →
        JoinedIn W x y := by
  induction l with
  | nil =>
    intro a c p u x y hc _ hW hp hx hy
    obtain ⟨rfl, rfl⟩ : u = a ∧ p = c := by simpa using hp.eq_of_length rfl
    have hab := List.isChain_pair.1 hc
    have hf : {u, p} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
    obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint hf hab.1 hx
    obtain ⟨s, hs, rfl⟩ := exists_eq_edgePoint hf hab.1 (hy.trans (Finset.pair_comm _ _))
    exact joinedIn_edgePoint hf ordConnected_Ioo (fun t ht =>
      hW u p List.infix_rfl _ (support_edgePoint hf hab.1 ht)) hr hs
  | cons e l ih =>
    intro a c p u x y hc hV hW hp hx hy
    obtain ⟨hac, hc⟩ := List.isChain_cons_cons.1 hc
    have hce := (List.isChain_cons_cons.1 hc).1
    have hf : {a, c} ∈ S.faces := mem_faces.2 (by rw [hac.2.choose_spec]; rfl)
    have hf' : {c, e} ∈ S.faces := mem_faces.2 (by rw [hce.2.choose_spec]; rfl)
    obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint hf hac.1 hx
    have h₁ : JoinedIn W (edgePoint hf r) (edgePoint hf 1) := by
      refine joinedIn_edgePoint hf ordConnected_Ioc (fun t ht => ?_) (Ioo_subset_Ioc_self hr)
        (right_mem_Ioc.2 zero_lt_one)
      rcases ht.2.eq_or_lt with rfl | h
      · exact hV c (by simp) _ (support_edgePoint_one hf)
      · exact hW a c ⟨[], e :: l, rfl⟩ _ (support_edgePoint hf hac.1 ⟨ht.1, h⟩)
    have h₂ : JoinedIn W (edgePoint hf' 0) (edgePoint hf' (1 / 2)) := by
      refine joinedIn_edgePoint hf' ordConnected_Ico (fun t ht => ?_) (left_mem_Ico.2 zero_lt_one)
        ⟨by norm_num, by norm_num⟩
      rcases ht.1.eq_or_lt with rfl | h
      · exact hV c (by simp) _ (support_edgePoint_zero hf')
      · exact hW c e ⟨[a], l, rfl⟩ _ (support_edgePoint hf' hce.1 ⟨h, ht.2⟩)
    have h₃ := ih hc (fun v hv => hV v (List.mem_cons_of_mem c hv))
      (fun u w h => hW u w (h.trans (List.suffix_cons a _).isInfix))
      ((List.suffix_cons_iff.1 hp).resolve_left fun h => by simp at h)
      (support_edgePoint hf' hce.1 (r := 1 / 2) ⟨by norm_num, by norm_num⟩) hy
    rw [eq_of_support_eq_singleton (support_edgePoint_zero hf') (support_edgePoint_one hf)] at h₂
    exact (h₁.trans h₂).trans h₃

end Edges

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} (d : SphereDrawing P E)

/-- The points of walls between the punctures. -/
def openWalls : Set d.sphere.Space :=
  wallPoints d.sphere \ {x | ∃ q : Puncture d.marks, d.sphere.support x.1 = {(d.marks q.1)[q.2]}}

variable {d}

/-- Along a piece of wall one can go from its first edge to its last one. -/
theorem joinedIn_openWalls {l : List ℕ} {p u p' u' : ℕ} {x y : d.sphere.Space}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [p, u] <+: l)
    (hp' : [p', u'] <+: l.reverse) (hx : d.sphere.support x.1 = {p, u})
    (hy : d.sphere.support y.1 = {p', u'}) : JoinedIn (openWalls d) x y := by
  obtain ⟨l, rfl⟩ := hp
  refine joinedIn_of_isChain hl.1 (fun v hv z hz => ?_) (fun a b hab z hz => ?_)
    (by simpa using List.reverse_suffix.2 hp') hx hy
  · have hvM := notMem_of_isPiece hl hv
    refine ⟨?_, fun ⟨q, hq⟩ => hvM ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_dropLast hv)
      have h := List.isChain_iff_getElem.1 hl.1 i (by simpa using hi)
      rcases label_of_isWallEdge (isModelledAt_sphere d) (isWallEdge_symm h) with ⟨w, hw⟩ | ⟨x, hx⟩
      · exact ⟨w, by rw [labelAt, hz]; exact hw⟩
      · exact (hvM ⟨_, d.mem_marks _ x hx⟩).elim
    · exact ⟨q.1, Finset.singleton_injective (hz.symm.trans hq) ▸ List.getElem_mem _⟩
  · obtain ⟨hne, w, hw⟩ := List.isChain_pair.1 (hl.1.infix hab)
    refine ⟨⟨w, by rw [labelAt, hz, hw]⟩, fun ⟨q, hq⟩ => ?_⟩
    exact absurd (congrArg Finset.card (hz.symm.trans hq)) (by simp [Finset.card_pair hne])

/-- A connected part of the walls between the punctures lies on one piece of wall. -/
theorem exists_infix_of_isPreconnected {l : List ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) {D : Set d.sphere.Space}
    (hD : _root_.IsPreconnected D) (hDW : D ⊆ openWalls d) {x y : d.sphere.Space} (hx : x ∈ D)
    (hy : y ∈ D) (h : ∃ a b, [a, b] <:+: l ∧ d.sphere.support x.1 ⊆ {a, b}) :
    ∃ a b, [a, b] <:+: l ∧ d.sphere.support y.1 ⊆ {a, b} := by
  refine hD.induction₂' (fun x y => (∃ a b, [a, b] <:+: l ∧ d.sphere.support x.1 ⊆ {a, b}) →
    ∃ a b, [a, b] <:+: l ∧ d.sphere.support y.1 ⊆ {a, b}) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h h' => h' ∘ h) hx hy h
  filter_upwards [nhdsWithin_le_nhds ((isOpen_star (d.sphere.support x.1)).mem_nhds
    (Finset.Subset.refl _)), self_mem_nhdsWithin] with y hxy hy
  refine ⟨fun ⟨a, b, hab, h⟩ => ?_, fun ⟨a, b, hab, h⟩ => ⟨a, b, hab, hxy.trans h⟩⟩
  by_cases hs : d.sphere.support y.1 ⊆ {a, b}
  · exact ⟨a, b, hab, hs⟩
  obtain ⟨e, he, hne⟩ := Finset.not_subset.1 hs
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  have hve : v ≠ e := fun h' => hne (h' ▸ h hv)
  obtain ⟨⟨w, hw⟩, -⟩ := hDW hy
  have hys : {v, e} = d.sphere.support y.1 := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hxy hv) (Finset.singleton_subset_iff.2 he)) (by
      rw [Finset.card_pair hve]
      exact card_le_two y.2.2.2.1 (labelAt_ne hw (by decide)))
  have hxs : d.sphere.support x.1 = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 (hys.ge (hxy hz)) with h' | h'
    · exact h'
    · exact (hne (Finset.mem_singleton.1 h' ▸ h hz)).elim
  have hvM : ¬ ∃ b, v ∈ d.marks b := by
    rintro ⟨b, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    exact (hDW hx).2 ⟨⟨b, i, hi⟩, hxs⟩
  have hvl : v ∈ l := hab.subset (by simpa using h hv)
  rcases infix_or_infix_of_isWallEdge hl hvl hvM ⟨hve, w, by rw [hys]; exact hw⟩ with h' | h'
  · exact ⟨e, v, h', by rw [← hys, Finset.pair_comm]⟩
  · exact ⟨v, e, h', hys.ge⟩

/-- A mark on a piece of wall with an edge after it is its beginning. -/
theorem prefix_of_infix {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ} {l : List ℕ}
    (hl : IsPiece S M l) {a b : ℕ} (ha : a ∈ M) (h : [a, b] <:+: l) : [a, b] <+: l := by
  obtain ⟨s, t, rfl⟩ := h
  have h := (hl.2.2 s.length (by simp)).1 (by simpa using ha)
  rcases h with h | h
  · rw [List.length_eq_zero_iff.1 h]
    exact ⟨t, rfl⟩
  · simp at h

/-- Two walls at punctures that are connected between the punctures are the ends of a piece. -/
theorem isJoined_of_isPreconnected {D : Set d.sphere.Space} (hD : _root_.IsPreconnected D)
    (hDW : D ⊆ openWalls d) {x y : d.sphere.Space} (hx : x ∈ D) (hy : y ∈ D)
    {q q' : Puncture d.marks} {m m' : ℤ} {u u' : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u)
    (hu' : (d.around q'.1 q'.2)[(m' % (d.around q'.1 q'.2).length).toNat]? = some u')
    (hxs : d.sphere.support x.1 = {(d.marks q.1)[q.2], u})
    (hys : d.sphere.support y.1 = {(d.marks q'.1)[q'.2], u'}) (hne : ¬ (q = q' ∧ u = u')) :
    IsJoined d.around d.sphere q q' m m' := by
  have hM (q : Puncture d.marks) : (d.marks q.1)[q.2] ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨q.1, List.getElem_mem _⟩
  obtain ⟨l, hl, hp⟩ := exists_isPiece d (hM q) (isInward_of_getElem? q hu).1
  obtain ⟨a, b, hab, hs⟩ := exists_infix_of_isPreconnected hl hD hDW hx hy
    ⟨_, u, hp.isInfix, hxs.le⟩
  have hne' := (isInward_of_getElem? q' hu').1.1
  have h₁ := hs (hys.ge (Finset.mem_insert_self _ _))
  have h₂ := hs (hys.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self u')))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl
  · obtain rfl := h₂.resolve_left hne'.symm
    have h := (List.prefix_of_prefix_length_le hp (prefix_of_infix hl (hM q') hab)
      le_rfl).eq_of_length rfl
    simp only [List.cons.injEq, and_true] at h
    exact (hne ⟨Supplements.injective_getElem d.nodup_marks h.1, h.2⟩).elim
  · obtain rfl := h₂.resolve_right hne'.symm
    exact ⟨l, u, u', hu, hu', hl, hp, prefix_of_infix (isPiece_reverse hl) (hM q')
      (by simpa using List.reverse_infix.2 hab)⟩

/-- The two ends of a piece of wall are different. -/
theorem ne_of_isPiece {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) {p u : ℕ}
    (hp : [p, u] <+: l) : ¬ [p, u] <+: l.reverse := by
  intro hp'
  obtain ⟨l, rfl⟩ := hp
  exact iff_not_self (isInward_of_isChain (isModelledAt_sphere d) l hl.2.1 hl.1
    (fun v hv x hx => notMem_of_isPiece hl hv ⟨_, d.mem_marks v x hx⟩)
    (by simpa using List.reverse_suffix.2 hp'))

variable {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {f : d.sphere.Space ≃ₜ d.sphere.Space}
  {β : Braid.BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
  {r : Puncture d.marks → ℤ}

/-- A map that keeps labels and punctures keeps the walls between the punctures. -/
theorem HasRibbonBraid.mapsTo_openWalls (H : HasRibbonBraid h f β π r)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) :
    MapsTo f (openWalls d) (openWalls d) := by
  rintro x ⟨⟨w, hw⟩, hx⟩
  refine ⟨⟨w, (hf x).trans hw⟩, fun ⟨q', hq⟩ => ?_⟩
  obtain ⟨q, rfl⟩ := π.surjective q'
  obtain ⟨y, hy⟩ := exists_support_eq (P := d.sphere) (s := {(d.marks q.1)[q.2]}) (mem_faces.2 (by
    rcases label_mark d q with ⟨x, -, h, -⟩ | ⟨w, -, h⟩ <;> rw [h] <;> rfl))
  exact hx ⟨q, by rw [f.injective (eq_of_support_eq_singleton hq (H.2.1 q y hy)), hy]⟩

/-- **A map with a ribbon braid carries pieces of walls to pieces of walls.** -/
theorem HasRibbonBraid.isJoined (H : HasRibbonBraid h f β π r)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) {q q' : Puncture d.marks} {m m' : ℤ}
    (hj : IsJoined d.around d.sphere q q' m m') :
    IsJoined d.around d.sphere (π q) (π q') (m + r q) (m' + r q') := by
  obtain ⟨l, u, u', hu, hu', hl, hp, hp'⟩ := hj
  have hlen (q) : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (H.1 q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  have key {q : Puncture d.marks} {m : ℤ} {u : ℕ}
      (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u) :
      ∃ x : d.sphere.Space, d.sphere.support x.1 = {(d.marks q.1)[q.2], u} ∧ ∃ u',
        (d.around (π q).1 (π q).2)[((m + r q) % (d.around (π q).1 (π q).2).length).toNat]? =
          some u' ∧ d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2], u'} := by
    obtain ⟨-, -, c, g, ε, -, -, -, hc⟩ := H
    obtain ⟨x, hx, h⟩ := exists_near (isInward_of_getElem? q hu).1 (hc q)
    rw [hlen]
    exact ⟨x, hx, (h m u hu hx).1⟩
  obtain ⟨x, hx, v, hv, hfx⟩ := key hu
  obtain ⟨y, hy, v', hv', hfy⟩ := key hu'
  obtain ⟨σ, hσ⟩ := joinedIn_openWalls hl hp hp' hx hy
  refine isJoined_of_isPreconnected (isPreconnected_range (f.continuous.comp σ.continuous))
    (range_subset_iff.2 fun t => H.mapsTo_openWalls hf (hσ t)) ⟨0, by simp⟩ ⟨1, by simp⟩ hv hv' hfx
    hfy ?_
  rintro ⟨h₁, rfl⟩
  obtain rfl := π.injective h₁
  refine ne_of_isPiece hl hp ?_
  convert hp' using 3
  rw [← Option.some_inj, ← hu, ← hu']
  have hn : (d.around (π q).1 (π q).2).Nodup := by
    obtain ⟨-, star, hs, hn, -⟩ := (d.isPuncture (π q).1 (π q).2).isAround
    exact (List.nodup_cons.1 (hn.sublist hs)).2
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hv
  have hT : ((d.around (π q).1 (π q).2).length : ℤ) ≠ 0 := by
    have := Nat.zero_lt_of_lt hi
    omega
  have e := (List.getElem?_inj hi hn).1 (hv.trans hv'.symm)
  have e' : (m + r q) % (d.around (π q).1 (π q).2).length =
      (m' + r q) % (d.around (π q).1 (π q).2).length := by
    have h₁ := Int.emod_nonneg (m + r q) hT
    have h₂ := Int.emod_nonneg (m' + r q) hT
    omega
  rw [hlen] at e'
  have e'' : m % (d.around q.1 q.2).length = m' % (d.around q.1 q.2).length :=
    Int.ModEq.add_right_cancel' (r q) e'
  simp only [e'']

end DefectTQFT.RTDefect
