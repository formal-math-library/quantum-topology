/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Degree
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFacets

/-!
# The orientation by the carrier along the starring of an edge

Starring an edge of a carried complex at a vertex carried by the union of the carriers of its
ends changes neither the signed count of the simplices over a general point nor the connectedness
over a top simplex: what the new vertex adds cancels at the faces with two cofaces.

## Main results

* `DefectTQFT.StratifiedComplex.IsCarried.starEdge`: the starred complex is carried;
* `DefectTQFT.StratifiedComplex.isOrientedBy_starEdge_iff`.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- The sign `σ` of a simplex times that with which its vertices, placed at `P`, cover `y`. -/
def signedHit (σ : Finset ℕ → ℤˣ) (t : Finset ℕ) (y : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (s : Finset ℕ) :
    ℤ :=
  if hs : s.card = t.card then (σ s : ℤ) * hitSign t rfl y fun i => P (s.orderEmbOfFin hs i) else 0

/-- Any listing of a simplex gives its signed count. -/
theorem natSign_mul_hitSign (σ : Finset ℕ → ℤˣ) (t : Finset ℕ) (y : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    {g : Fin t.card → ℕ} (hg : Function.Injective g) :
    (natSign σ (List.ofFn g) : ℤ) * hitSign t rfl y (P ∘ g) =
      signedHit σ t y P (univ.image g) := by
  have hs : (univ.image g).card = t.card := by
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  set e := (univ.image g).orderEmbOfFin hs with he
  have hmem : ∀ i, ∃ j, e j = g i := fun i =>
    Set.mem_range.1 (by rw [he, range_orderEmbOfFin]; exact mem_image_of_mem g (mem_univ i))
  choose π hπ using hmem
  have hinj : Function.Injective π := fun i j h => hg (by rw [← hπ i, ← hπ j, h])
  have hge : g = e ∘ ⇑(Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)) :=
    funext fun i => (hπ i).symm
  rw [signedHit, dif_pos hs, natSign, toFinset_ofFn, ← he]
  conv_lhs => rw [show (-1 : ℤˣ) ^ inversions (List.ofFn g) =
    Equiv.Perm.sign (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)) by
      rw [hge, neg_one_pow_inversions_ofFn]]
  rw [show P ∘ g = (fun i => P (e i)) ∘
      ⇑(Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)) from
    funext fun i => congrArg P (hπ i).symm, hitSign_comp_perm, ← mul_assoc, ← Units.val_mul,
    mul_assoc, Int.units_mul_self, mul_one]

variable {A W : StratifiedComplex L 0} {car : ℕ → Finset ℕ} {p q w : ℕ}

theorem biUnion_starParent (hcw : car w = car p ∪ car q) (s : Finset ℕ) :
    (starParent p q w s).biUnion car = s.biUnion car := by
  unfold starParent
  split_ifs with h
  · conv_rhs => rw [← insert_erase h, biUnion_insert, hcw]
    rw [union_biUnion, biUnion_insert, singleton_biUnion]
    exact Finset.union_comm _ _
  · rfl

/-- The starred complex is carried. -/
theorem IsCarried.starEdge (hcar : W.IsCarried A car) (hcw : car w = car p ∪ car q) :
    W.IsCarried (A.starEdge p q w) car where
  biUnion_mem s hs := biUnion_starParent hcw s ▸ hcar.biUnion_mem _ (mem_faces_starEdge.1 hs).2
  label_eq s hs := by
    rw [label_starEdge_eq (mem_faces_starEdge.1 hs).1, hcar.label_eq _ (mem_faces_starEdge.1 hs).2,
      biUnion_starParent hcw]
  card_le_biUnion s hs := by
    refine (card_le_card_starParent (w := w) (mem_faces_starEdge.1 hs).1).trans ?_
    rw [← biUnion_starParent hcw s]
    exact hcar.card_le_biUnion _ (mem_faces_starEdge.1 hs).2

/-- The simplices of `K` with as many vertices as `t` that lie over it. -/
def simplicesOver (K : StratifiedComplex L 0) (car : ℕ → Finset ℕ) (t : Finset ℕ) :
    Finset (Finset ℕ) :=
  K.finite_faces.toFinset.filter fun s => s.biUnion car = t ∧ s.card = t.card

theorem mem_simplicesOver {K : StratifiedComplex L 0} {t s : Finset ℕ} :
    s ∈ K.simplicesOver car t ↔ s ∈ K.faces ∧ s.biUnion car = t ∧ s.card = t.card := by
  rw [simplicesOver, mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- The count in `IsOrientedBy` is that of the simplices with as many vertices. -/
theorem sum_signedHit_eq (K : StratifiedComplex L 0) (t : Finset ℕ) (y : ℕ → ℝ)
    (P : ℕ → ℕ → ℝ) [DecidablePred fun s : Finset ℕ => s.biUnion car = t] :
    ∑ s ∈ K.finite_faces.toFinset.filter (fun s => s.biUnion car = t),
        (if hs : s.card = t.card then
          (K.orient s : ℤ) * hitSign t rfl y fun i => P (s.orderEmbOfFin hs i)
        else 0) =
      ∑ s ∈ K.simplicesOver car t, signedHit K.orient t y P s := by
  refine (sum_subset (fun s hs => ?_) fun s hs hs' => dif_neg fun h => hs' ?_).symm
  · obtain ⟨h1, h2, -⟩ := mem_simplicesOver.1 hs
    exact mem_filter.2 ⟨K.finite_faces.mem_toFinset.2 h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hs
    exact mem_simplicesOver.2 ⟨K.finite_faces.mem_toFinset.1 h1, h2, h⟩

/-- The simplices over a top simplex with as many vertices are top. -/
theorem IsCarried.isTop (hcar : W.IsCarried A car) {t s : Finset ℕ} (ht : W.IsTop t)
    (hs : s ∈ A.simplicesOver car t) : A.IsTop s := by
  obtain ⟨h1, h2, h3⟩ := mem_simplicesOver.1 hs
  obtain ⟨x, hx, hc⟩ := ht
  exact ⟨x, by rw [hcar.label_eq s h1, h2, hx], by rw [h3, hc]⟩

variable (hcar : W.IsCarried A car) (hpq : p ≠ q) (hw : w ∉ A.vertices) (he : {p, q} ∈ A.faces)
  (hcw : car w = car p ∪ car q)
include hcar hpq hw he hcw

omit hpq hcar in
/-- The pieces of a simplex that is over a top simplex with as many vertices. -/
theorem simplicesOver_fiber {t s : Finset ℕ} (hpq' : p ≠ q)
    (hs : s ∈ A.simplicesOver car t) :
    ((A.starEdge p q w).simplicesOver car t).filter (fun c => starParent p q w c = s) =
      if {p, q} ⊆ s then {insert w (s.erase q), insert w (s.erase p)} else {s} := by
  obtain ⟨hsA, hst, hsc⟩ := mem_simplicesOver.1 hs
  have hws : w ∉ s := fun h => hw (mem_vertices_of_mem hsA h)
  ext c
  rw [mem_filter, mem_simplicesOver, mem_faces_starEdge]
  constructor
  · rintro ⟨⟨⟨hn, -⟩, -, hc⟩, hpar⟩
    by_cases hwc : w ∈ c
    · have hpar' : c.erase w ∪ {p, q} = s := (if_pos hwc).symm.trans hpar
      rw [if_pos (hpar' ▸ subset_union_right)]
      have hcs := card_erase_add_one hwc
      by_cases hp : p ∈ c
      · have hq : q ∉ c := fun h => hn (by simp [insert_subset_iff, hp, h])
        refine mem_insert.2 (.inl ?_)
        rw [← hpar']
        have := ne_new_left hw he
        ext a
        simp only [mem_insert, mem_erase, mem_union, mem_singleton]
        grind
      · by_cases hq : q ∈ c
        · refine mem_insert_of_mem (mem_singleton.2 ?_)
          rw [← hpar']
          have := ne_new_right hw he
          ext a
          simp only [mem_insert, mem_erase, mem_union, mem_singleton]
          grind
        · have h := congrArg Finset.card hpar'
          rw [card_union_of_disjoint (by simp [hp, hq]), card_pair hpq'] at h
          omega
    · rw [starParent_of_notMem hwc] at hpar
      rw [if_neg fun h => hn (hpar ▸ h), hpar]
      exact mem_singleton_self s
  · intro hc
    split_ifs at hc with hsub
    · obtain ⟨hp, hq⟩ : p ∈ s ∧ q ∈ s := by simpa [insert_subset_iff] using hsub
      have key : ∀ a b, ({a, b} : Finset ℕ) = {p, q} → b ∈ s → a ∈ s → a ≠ b →
          ¬ {p, q} ⊆ insert w (s.erase b) ∧
            starParent p q w (insert w (s.erase b)) = s ∧
            (insert w (s.erase b)).card = s.card := fun a b hab hb ha hne => by
        refine ⟨fun h => ?_, ?_, ?_⟩
        · have := h (hab ▸ (by simp : b ∈ ({a, b} : Finset ℕ)))
          have hbw : b ≠ w := fun h' => hws (h' ▸ hb)
          simp [hbw] at this
        · rw [starParent, if_pos (mem_insert_self _ _), ← hab,
            erase_insert fun h => hws (mem_of_mem_erase h)]
          ext c
          simp only [mem_union, mem_erase, mem_insert, mem_singleton]
          grind
        · rw [card_insert_of_notMem fun h => hws (mem_of_mem_erase h), card_erase_add_one hb]
      rcases mem_insert.1 hc with rfl | hc
      · obtain ⟨h1, h2, h3⟩ := key p q rfl hq hp hpq'
        exact ⟨⟨⟨h1, h2.symm ▸ hsA⟩, by rw [← biUnion_starParent hcw, h2, hst], h3.trans hsc⟩, h2⟩
      · obtain rfl := mem_singleton.1 hc
        obtain ⟨h1, h2, h3⟩ := key q p (pair_comm q p) hp hq hpq'.symm
        exact ⟨⟨⟨h1, h2.symm ▸ hsA⟩, by rw [← biUnion_starParent hcw, h2, hst], h3.trans hsc⟩, h2⟩
    · obtain rfl := mem_singleton.1 hc
      exact ⟨⟨⟨hsub, by rwa [starParent_of_notMem hws]⟩, hst, hsc⟩, starParent_of_notMem hws⟩

omit hpq hw he in
/-- The parent of a piece over a top simplex with as many vertices has as many. -/
theorem starParent_mem_simplicesOver {t c : Finset ℕ} (ht : W.IsTop t)
    (hc : c ∈ (A.starEdge p q w).simplicesOver car t) :
    starParent p q w c ∈ A.simplicesOver car t := by
  obtain ⟨hcB, hct, hcc⟩ := mem_simplicesOver.1 hc
  obtain ⟨hn, hA⟩ := mem_faces_starEdge.1 hcB
  obtain ⟨x, hx, hxc⟩ := ht
  refine mem_simplicesOver.2 ⟨hA, (biUnion_starParent hcw c).trans hct,
    le_antisymm ?_ (hcc.ge.trans (card_le_card_starParent hn))⟩
  have := A.card_le (x := x) (s := starParent p q w c)
    (by rw [hcar.label_eq _ hA, biUnion_starParent hcw, hct, hx])
  omega

/-- The parts at the remaining vertices cancel. -/
theorem sum_signedHit_update_eq_zero {E : Set (Finset ℕ)} (hA : A.HasFacets E) {t : Finset ℕ}
    (ht : W.IsTop t) (htop : ∀ s ∈ E, ¬ W.IsTop (s.biUnion car)) (y : ℕ → ℝ) {Q : ℕ → ℕ → ℝ}
    (hQ : ∀ x ∈ (A.starEdge p q w).vertices, ∀ v ∉ car x, Q x v = 0) :
    ∑ s ∈ (A.simplicesOver car t).filter (fun s => {p, q} ⊆ s), ∑ r ∈ (s.erase p).erase q,
      signedHit A.orient t y (Q ∘ Function.update id r w) s = 0 := by
  rw [sum_sigma']
  set Pi := ((A.simplicesOver car t).filter fun s => {p, q} ⊆ s).sigma
    fun s => (s.erase p).erase q with hPi
  rw [← sum_fiberwise_of_maps_to (s := Pi) (t := Pi.image fun sr => sr.1.erase sr.2)
    (g := fun sr => sr.1.erase sr.2) fun sr h => mem_image_of_mem _ h]
  refine sum_eq_zero fun f hf => ?_
  obtain ⟨⟨s₀, r₀⟩, h₀, rfl⟩ := mem_image.1 hf
  have hmem : ∀ {s r}, (⟨s, r⟩ : Σ _ : Finset ℕ, ℕ) ∈ Pi ↔
      s ∈ A.simplicesOver car t ∧ {p, q} ⊆ s ∧ r ∈ s ∧ r ≠ p ∧ r ≠ q := fun {s r} => by
    simp only [hPi, mem_sigma, mem_filter, mem_erase]
    tauto
  obtain ⟨hs₀, hsub₀, hr₀, hrp, hrq⟩ := hmem.1 h₀
  obtain ⟨hsA, hst, hsc⟩ := mem_simplicesOver.1 hs₀
  set f := s₀.erase r₀ with hfdef
  have hfc : f.card + 1 = t.card := by rw [card_erase_add_one hr₀, hsc]
  have hsubf : {p, q} ⊆ f := by
    rw [insert_subset_iff, singleton_subset_iff] at hsub₀ ⊢
    exact ⟨mem_erase.2 ⟨hrp.symm, hsub₀.1⟩, mem_erase.2 ⟨hrq.symm, hsub₀.2⟩⟩
  have hfA : f ∈ A.faces :=
    A.isSome_of_subset hsA (erase_subset _ _) ⟨p, hsubf (mem_insert_self p {q})⟩
  have hwf : w ∉ f := fun h => hw (mem_vertices_of_mem hfA h)
  have hlenw : (f.sort (· ≤ ·) ++ [w]).length = t.card := by simp [hfc]
  let H : ℤ := hitSign t rfl y fun i => Q ((f.sort (· ≤ ·) ++ [w]).getD i 0)
  -- the summand at a coface
  have hterm : ∀ a, a ∉ f → insert a f ∈ A.simplicesOver car t →
      signedHit A.orient t y (Q ∘ Function.update id a w) (insert a f) =
        (A.cofaceSign f a : ℤ) * H := by
    intro a ha hins
    set l := f.sort (· ≤ ·) ++ [a] with hl
    have hlen : l.length = t.card := by simp [hl, hfc]
    have hnd : l.Nodup :=
      (sort_nodup f _).append (List.nodup_singleton a) (by simpa using ha)
    have hset : l.toFinset = insert a f := by ext c; simp [hl]
    let g : Fin t.card → ℕ := fun i => l.getD i 0
    have hgl : List.ofFn g = l := List.ext_getElem (by simp [hlen]) fun i h1 h2 => by
      simp [g, List.getElem?_eq_getElem h2]
    have hg : Function.Injective g := List.nodup_ofFn.1 (hgl ▸ hnd)
    rw [← hset, ← hgl, toFinset_ofFn, ← natSign_mul_hitSign _ _ _ _ hg, hgl, cofaceSign, ← hl]
    refine congrArg _ (congrArg _ (funext fun i => congrArg Q ?_))
    have hi : (i : ℕ) < (f.sort (· ≤ ·) ++ [a]).length := by rw [← hl, hlen]; exact i.2
    have hi' : (i : ℕ) < (f.sort (· ≤ ·) ++ [w]).length := by rw [hlenw]; exact i.2
    simp only [g, hl]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', List.getElem_append,
      List.getElem_append]
    split_ifs with hlt
    · refine Function.update_of_ne (fun h => ha ?_) _ _
      rw [← h]
      exact (mem_sort _).1 (List.getElem_mem hlt)
    · simp
  by_cases hft : f.biUnion car = t
  swap
  · -- all vectors lie in a proper face
    have hfsub : f.biUnion car ⊆ t :=
      hst ▸ biUnion_subset_biUnion_of_subset_left _ (erase_subset ..)
    obtain ⟨v, hvt, hvf⟩ := exists_of_ssubset (hfsub.ssubset_of_ne hft)
    have hH : H = 0 := hitSign_eq_zero hvt fun i => by
      have hi' : (i : ℕ) < (f.sort (· ≤ ·) ++ [w]).length := by rw [hlenw]; exact i.2
      rw [List.getD_eq_getElem _ _ hi']
      have hmemx := List.getElem_mem hi'
      set x := (f.sort (· ≤ ·) ++ [w])[(i : ℕ)]
      simp only [List.mem_append, mem_sort, List.mem_singleton] at hmemx
      rcases hmemx with hx | hx
      · refine hQ x ?_ v fun h => hvf (mem_biUnion.2 ⟨x, hx, h⟩)
        rw [← mem_coe.trans (mem_vertexFinset (P := A.starEdge p q w)),
          vertexFinset_starEdge hpq hw he]
        exact mem_insert_of_mem (subset_vertexFinset hfA hx)
      · rw [hx]
        refine hQ w ?_ v fun h => hvf ?_
        · rw [← mem_coe.trans (mem_vertexFinset (P := A.starEdge p q w)),
            vertexFinset_starEdge hpq hw he]
          exact mem_insert_self _ _
        rw [hcw, mem_union] at h
        rcases h with h | h
        · exact mem_biUnion.2 ⟨p, hsubf (by simp), h⟩
        · exact mem_biUnion.2 ⟨q, hsubf (by simp), h⟩
    refine sum_eq_zero fun sr hsr => ?_
    obtain ⟨⟨s, r⟩, rfl⟩ : ∃ sr', sr' = sr := ⟨sr, rfl⟩
    obtain ⟨hsr, hsf⟩ := mem_filter.1 hsr
    obtain ⟨hs, -, hr, -, -⟩ := hmem.1 hsr
    obtain rfl : insert r f = s := by rw [← hsf]; exact insert_erase hr
    rw [hterm r (by rw [← hsf]; exact notMem_erase _ _) hs, hH, mul_zero]
  · obtain ⟨x, hx, hxc⟩ := id ht
    have hfx : A.label f = some x := by rw [hcar.label_eq f hfA, hft, hx]
    have hfx' : f.card = x.1 := by omega
    obtain ⟨a, b, hab, hall, hsgn⟩ :=
      hA.exists_two f (fun h => htop f h (hft ▸ ht)) x hfx hfx'
    have hco : ∀ d, A.IsCoface f d ↔ d ∉ f ∧ insert d f ∈ A.simplicesOver car t := by
      refine fun d => ⟨fun ⟨hd, hlab⟩ => ⟨hd, ?_⟩, fun ⟨hd, hins⟩ => ⟨hd, ?_⟩⟩
      · have hdA : insert d f ∈ A.faces := mem_faces.2 (by rw [hlab, hfx]; rfl)
        have hle := W.card_le (s := (insert d f).biUnion car) (x := x)
          (by rw [← hcar.label_eq _ hdA, hlab, hfx])
        refine mem_simplicesOver.2 ⟨hdA, (eq_of_subset_of_card_le ?_ ?_).symm, ?_⟩
        · rw [← hft]
          exact biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
        · omega
        · rw [card_insert_of_notMem hd, hfc]
      · obtain ⟨y', hy', -⟩ := hcar.isTop ht hins
        obtain ⟨h1, h2, -⟩ := mem_simplicesOver.1 hins
        rw [hcar.label_eq _ h1, h2, hx, hfx]
    have hfib : Pi.filter (fun sr => sr.1.erase sr.2 = f) =
        {⟨insert a f, a⟩, ⟨insert b f, b⟩} := by
      ext ⟨s, r⟩
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨hs, -, hr, -, -⟩, hsf⟩
        obtain rfl : insert r f = s := by rw [← hsf]; exact insert_erase hr
        rcases (hall r).1 ((hco r).2 ⟨by rw [← hsf]; exact notMem_erase _ _, hs⟩) with
          rfl | rfl <;> simp
      · intro h
        simp only [mem_insert, mem_singleton, Sigma.mk.injEq, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals
          obtain ⟨hd, hins⟩ := (hco r).1 ((hall r).2 (by simp))
          exact ⟨⟨hins, hsubf.trans (subset_insert _ _), mem_insert_self _ _,
            fun h => hd (h ▸ hsubf (by simp)), fun h => hd (h ▸ hsubf (by simp))⟩, erase_insert hd⟩
    obtain ⟨ha1, ha2⟩ := (hco a).1 ((hall a).2 (.inl rfl))
    obtain ⟨hb1, hb2⟩ := (hco b).1 ((hall b).2 (.inr rfl))
    rw [hfib, sum_pair fun h => hab (congrArg Sigma.snd h), hterm a ha1 ha2, hterm b hb1 hb2,
      hsgn, Units.val_neg, neg_mul, add_neg_cancel]

/-- Starring an edge keeps the signed count over a general point. -/
theorem sum_signedHit_starEdge {E : Set (Finset ℕ)} (hA : A.HasFacets E) {t : Finset ℕ}
    (ht : W.IsTop t) (htop : ∀ s ∈ E, ¬ W.IsTop (s.biUnion car)) {y : ℕ → ℝ} {Q : ℕ → ℕ → ℝ}
    (hQ : ∀ x ∈ (A.starEdge p q w).vertices,
      ∑ v ∈ car x, Q x v = 1 ∧ ∀ v ∉ car x, Q x v = 0)
    (hgen : IsGeneralPoint y (Q '' (A.starEdge p q w).vertices) t.card) :
    ∑ c ∈ (A.starEdge p q w).simplicesOver car t, signedHit (A.starEdge p q w).orient t y Q c =
      ∑ s ∈ A.simplicesOver car t, signedHit A.orient t y Q s := by
  have hB := hcar.starEdge hcw (p := p) (q := q)
  have hverts : (A.starEdge p q w).vertices = insert w A.vertices := by
    ext v
    simpa [mem_vertexFinset] using Finset.ext_iff.1 (vertexFinset_starEdge hpq hw he) v
  rw [← sum_fiberwise_of_maps_to (t := A.simplicesOver car t) (g := starParent p q w)
    fun c hc => starParent_mem_simplicesOver hcar hcw ht hc]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hrest := sum_signedHit_update_eq_zero hcar hpq hw he hcw hA ht htop y
    fun x hx => (hQ x hx).2
  rw [sum_filter] at hrest
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine (sum_congr rfl fun s hs => ?_).trans hrest
  rw [simplicesOver_fiber hw he hcw hpq hs]
  obtain ⟨hsA, hst, hsc⟩ := mem_simplicesOver.1 hs
  have hws : w ∉ s := fun h => hw (mem_vertices_of_mem hsA h)
  by_cases hsub : {p, q} ⊆ s
  swap
  · rw [if_neg hsub, if_neg hsub, sum_singleton, signedHit, signedHit,
      orient_starEdge_of_notMem (hB.isTop ht ?_) hws, sub_self, neg_zero]
    exact mem_simplicesOver.2
      ⟨mem_faces_starEdge.2 ⟨hsub, by rwa [starParent_of_notMem hws]⟩, hst, hsc⟩
  obtain ⟨hp, hq⟩ : p ∈ s ∧ q ∈ s := by simpa [insert_subset_iff] using hsub
  -- the cancellation at the new vertex
  have hone : ∀ r ∈ s, signedHit A.orient t y (Q ∘ Function.update id r w) s =
      (A.orient s : ℤ) * hitSign t rfl y
        fun i => Q (Function.update id r w (s.orderEmbOfFin hsc i)) := fun r _ => dif_pos hsc
  have hcoord : ∀ x, x = w ∨ x ∈ s → ∑ v ∈ t, Q x v = 1 ∧ ∀ v ∉ t, Q x v = 0 := by
    intro x hx
    have hxc : car x ⊆ t := by
      rw [← hst]
      rcases hx with rfl | hx
      · rw [hcw]
        exact union_subset (subset_biUnion_of_mem car hp) (subset_biUnion_of_mem car hq)
      · exact subset_biUnion_of_mem car hx
    obtain ⟨h1, h2⟩ := hQ x (by
      rw [hverts]; exact hx.imp id fun hx => mem_vertices_of_mem hsA hx)
    exact ⟨by rw [← sum_subset hxc fun v _ hv => h2 v hv]; exact h1,
      fun v hv => h2 v fun h => hv (hxc h)⟩
  have hcoc := hitSign_eq_sum_update (ht := rfl) (y := y) (t := t)
    (fun i => Q (s.orderEmbOfFin hsc i)) (Q w)
    (fun i => hcoord _ (.inr (orderEmbOfFin_mem ..))) (hcoord w (.inl rfl))
    fun T hT => hgen T (hT.trans ?_)
  swap
  · rw [hverts, Set.image_insert_eq]
    rintro z (rfl | ⟨i, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _
        ⟨_, mem_vertices_of_mem hsA (orderEmbOfFin_mem ..), rfl⟩
  have hall : signedHit A.orient t y Q s =
      ∑ r ∈ s, signedHit A.orient t y (Q ∘ Function.update id r w) s := by
    rw [sum_congr rfl hone, ← mul_sum, signedHit, dif_pos hsc, hcoc]
    congr 1
    refine (sum_congr rfl fun j _ => ?_).trans
      ((sum_image (s.orderEmbOfFin hsc).injective.injOn).symm.trans
        (sum_congr (image_orderEmbOfFin_univ s hsc) fun _ _ => rfl))
    refine congrArg _ (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hij,
        Function.update_of_ne ((s.orderEmbOfFin hsc).injective.ne hij), id_eq]
  have hchild : ∀ a b, ({a, b} : Finset ℕ) = {p, q} → a ≠ b → a ∈ s → b ∈ s →
      (∀ l : List ℕ, l.Nodup → (A.starEdge p q w).IsTop l.toFinset → w ∈ l → a ∈ l →
        natSign (A.starEdge p q w).orient l = natSign A.orient (l.map (Function.update id w b))) →
      signedHit (A.starEdge p q w).orient t y Q (insert w (s.erase b)) =
        signedHit A.orient t y (Q ∘ Function.update id b w) s := by
    intro a b hab hne ha hb hsign
    let g : Fin t.card → ℕ := Function.update id b w ∘ s.orderEmbOfFin hsc
    have himg : univ.image g = insert w (s.erase b) := by
      rw [← image_image, image_orderEmbOfFin_univ]
      ext c
      simp only [mem_image, mem_insert, mem_erase, Function.update_apply, id_eq]
      grind
    have hg : Function.Injective g := by
      intro i j h
      simp only [g, Function.comp_apply, Function.update_apply, id_eq] at h
      split_ifs at h with hi hj hj
      · exact (s.orderEmbOfFin hsc).injective (hi.trans hj.symm)
      · exact absurd (h ▸ orderEmbOfFin_mem s hsc j) hws
      · exact absurd (h ▸ orderEmbOfFin_mem s hsc i) hws
      · exact (s.orderEmbOfFin hsc).injective h
    have htop' : (A.starEdge p q w).IsTop (insert w (s.erase b)) := by
      refine hB.isTop ht ?_
      have hmemc : insert w (s.erase b) ∈
          ((A.starEdge p q w).simplicesOver car t).filter (fun c => starParent p q w c = s) := by
        rw [simplicesOver_fiber hw he hcw hpq hs, if_pos hsub]
        have hbpq : b = p ∨ b = q := by
          have := hab ▸ (by simp : b ∈ ({a, b} : Finset ℕ))
          simpa using this
        rcases hbpq with rfl | rfl <;> simp
      exact (mem_filter.1 hmemc).1
    rw [← himg, ← natSign_mul_hitSign _ _ _ _ hg, hsign _ (List.nodup_ofFn.2 hg)
      (by rw [toFinset_ofFn, himg]; exact htop')
      (by rw [← List.mem_toFinset, toFinset_ofFn, himg]; exact mem_insert_self _ _)
      (by
        rw [← List.mem_toFinset, toFinset_ofFn, himg]
        exact mem_insert_of_mem (mem_erase.2 ⟨hne, ha⟩)), List.map_ofFn,
      show Function.update id w b ∘ g = s.orderEmbOfFin hsc from funext fun i => by
        have := (orderEmbOfFin_mem s hsc i)
        simp only [g, Function.comp_apply, Function.update_apply, id_eq]
        grind,
      ← Function.comp_assoc,
      natSign_mul_hitSign _ _ _ _ (s.orderEmbOfFin hsc).injective, image_orderEmbOfFin_univ]
  have hpw := ne_new_left hw he
  have hqw := ne_new_right hw he
  rw [if_pos hsub, if_pos hsub, sum_pair, hchild p q rfl hpq hp hq
      (fun l hl ht' hwl hal => natSign_starEdge_left hl ht' hwl hal hpw),
    hchild q p (pair_comm q p) hpq.symm hq hp
      (fun l hl ht' hwl hal => natSign_starEdge_right hl ht' hwl hal hqw),
    hall, ← add_sum_erase _ _ hp, ← add_sum_erase _ _ (mem_erase.2 ⟨hpq.symm, hq⟩)]
  · ring
  · intro h
    have : q ∈ insert w (s.erase q) := h.symm ▸ mem_insert_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩)
    simp [hqw] at this

/-- Pieces of one simplex are adjacent. -/
theorem reflTransGen_starChild {t c : Finset ℕ} (ht : W.IsTop t)
    (hc : c ∈ (A.starEdge p q w).simplicesOver car t) :
    Relation.ReflTransGen ((A.starEdge p q w).IsAdjacentOver car t)
        (starChild p q w (starParent p q w c)) c ∧
      Relation.ReflTransGen ((A.starEdge p q w).IsAdjacentOver car t)
        c (starChild p q w (starParent p q w c)) := by
  set s := starParent p q w c with hsdef
  have hs := starParent_mem_simplicesOver hcar hcw ht hc
  rw [← hsdef] at hs
  clear_value s
  have hfib := simplicesOver_fiber hw he hcw hpq hs
  have hmem : c ∈ ((A.starEdge p q w).simplicesOver car t).filter
      (fun c => starParent p q w c = s) := mem_filter.2 ⟨hc, hsdef.symm⟩
  rw [hfib] at hmem
  split_ifs at hmem with hsub
  swap
  · rw [starChild_of_not_subset hsub, mem_singleton.1 hmem]
    exact ⟨.refl, .refl⟩
  rw [starChild, if_pos hsub]
  rcases mem_insert.1 hmem with rfl | hmem
  · exact ⟨.refl, .refl⟩
  obtain rfl := mem_singleton.1 hmem
  obtain ⟨hsA, hst, hsc⟩ := mem_simplicesOver.1 hs
  obtain ⟨hp, hq⟩ : p ∈ s ∧ q ∈ s := by simpa [insert_subset_iff] using hsub
  have hws : w ∉ s := fun h => hw (mem_vertices_of_mem hsA h)
  have hc1 : insert w (s.erase q) ∈ (A.starEdge p q w).simplicesOver car t := by
    have : insert w (s.erase q) ∈ ((A.starEdge p q w).simplicesOver car t).filter
        (fun c => starParent p q w c = s) := by
      rw [hfib, if_pos hsub]; exact mem_insert_self _ _
    exact (mem_filter.1 this).1
  have hint : insert w (s.erase q) ∩ insert w (s.erase p) = insert w ((s.erase p).erase q) := by
    ext a
    simp only [mem_inter, mem_insert, mem_erase]
    tauto
  obtain ⟨h1, h2, h3⟩ := mem_simplicesOver.1 hc1
  obtain ⟨h4, h5, h6⟩ := mem_simplicesOver.1 hc
  have hcard : (insert w ((s.erase p).erase q)).card + 1 = t.card := by
    rw [card_insert_of_notMem fun h => hws (mem_of_mem_erase (mem_of_mem_erase h)),
      card_erase_add_one (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_add_one hp, hsc]
  have hbi : (insert w ((s.erase p).erase q)).biUnion car = t := by
    have := biUnion_starParent hcw (insert w ((s.erase p).erase q))
    rw [← this, ← hst]
    congr 1
    rw [starParent, if_pos (mem_insert_self _ _)]
    ext a
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    grind
  refine ⟨.single ⟨h1, h4, h2, h5, h3, h6, ?_, ?_⟩, .single ⟨h4, h1, h5, h2, h6, h3, ?_, ?_⟩⟩
  all_goals first | rw [hint] | rw [inter_comm, hint]
  all_goals assumption

/-- Starring an edge keeps the connectedness over a top simplex. -/
theorem connected_starEdge_iff {t : Finset ℕ} (ht : W.IsTop t) :
    (∀ c ∈ (A.starEdge p q w).simplicesOver car t, ∀ c' ∈ (A.starEdge p q w).simplicesOver car t,
      Relation.ReflTransGen ((A.starEdge p q w).IsAdjacentOver car t) c c') ↔
    (∀ s ∈ A.simplicesOver car t, ∀ s' ∈ A.simplicesOver car t,
      Relation.ReflTransGen (A.IsAdjacentOver car t) s s') := by
  have hqw := ne_new_right hw he
  have hchild : ∀ {s}, s ∈ A.simplicesOver car t →
      starChild p q w s ∈ (A.starEdge p q w).simplicesOver car t ∧
        starParent p q w (starChild p q w s) = s := fun {s} hs => by
    obtain ⟨hsA, hst, hsc⟩ := mem_simplicesOver.1 hs
    obtain ⟨h1, -, h3⟩ := starChild_spec (p := p) hqw fun h => hw (mem_vertices_of_mem hsA h)
    exact ⟨mem_simplicesOver.2 ⟨starChild_mem_faces hw he hsA,
      by rw [← biUnion_starParent hcw, h1, hst], h3.trans hsc⟩, h1⟩
  have hover : ∀ {K : StratifiedComplex L 0} {s s'}, K.IsAdjacentOver car t s s' →
      s ∈ K.simplicesOver car t ∧ s' ∈ K.simplicesOver car t :=
    fun ⟨h1, h2, h3, h4, h5, h6, _, _⟩ =>
      ⟨mem_simplicesOver.2 ⟨h1, h3, h5⟩, mem_simplicesOver.2 ⟨h2, h4, h6⟩⟩
  refine ⟨fun h s hs s' hs' => ?_, fun h c hc c' hc' => ?_⟩
  · obtain ⟨hs1, hs2⟩ := hchild hs
    obtain ⟨hs'1, hs'2⟩ := hchild hs'
    rw [← hs2, ← hs'2]
    refine Relation.ReflTransGen.lift' (starParent p q w) (fun c c' hcc => ?_) _ _
      (h _ hs1 _ hs'1)
    change Relation.ReflTransGen _ (starParent p q w c) (starParent p q w c')
    obtain ⟨hc, hc'⟩ := hover hcc
    obtain ⟨hcB, hc'B, hct, hc't, -, -, hint, hbi⟩ := hcc
    rcases eq_or_ne (starParent p q w c) (starParent p q w c') with heq | hne
    · rw [heq]
    obtain ⟨h1, h2, h3⟩ := mem_simplicesOver.1 (starParent_mem_simplicesOver hcar hcw ht hc)
    obtain ⟨h4, h5, h6⟩ :=
      mem_simplicesOver.1 (starParent_mem_simplicesOver hcar hcw ht hc')
    refine .single ⟨h1, h4, h2, h5, h3, h6, ?_, ?_⟩
    · have hle : (starParent p q w (c ∩ c')).card ≤
          (starParent p q w c ∩ starParent p q w c').card :=
        card_le_card (subset_inter (starParent_mono inter_subset_left)
          (starParent_mono inter_subset_right))
      have hge := (card_le_card_starParent (w := w)
        fun h => (mem_faces_starEdge.1 hcB).1 (h.trans inter_subset_left)).trans hle
      have hlt : (starParent p q w c ∩ starParent p q w c').card < (starParent p q w c).card :=
        card_lt_card ⟨inter_subset_left, fun h => hne (eq_of_subset_of_card_le
          (h.trans inter_subset_right) (h6.trans h3.symm).le)⟩
      omega
    · refine subset_antisymm ?_ ?_
      · exact (biUnion_subset_biUnion_of_subset_left _ inter_subset_left).trans h2.le
      · rw [← hbi, ← biUnion_starParent hcw (c ∩ c')]
        exact biUnion_subset_biUnion_of_subset_left _ (subset_inter
          (starParent_mono inter_subset_left) (starParent_mono inter_subset_right))
  · refine (reflTransGen_starChild hcar hpq hw he hcw ht hc).2.trans (.trans ?_
      (reflTransGen_starChild hcar hpq hw he hcw ht hc').1)
    refine Relation.ReflTransGen.lift' (starChild p q w) (fun s s' hss => ?_) _ _
      (h _ (starParent_mem_simplicesOver hcar hcw ht hc) _
        (starParent_mem_simplicesOver hcar hcw ht hc'))
    change Relation.ReflTransGen _ (starChild p q w s) (starChild p q w s')
    obtain ⟨hs, hs'⟩ := hover hss
    obtain ⟨hsA, hs'A, hst, hs't, hsc, hs'c, hint, hbi⟩ := hss
    have hwf : w ∉ s ∩ s' := fun h => hw (mem_vertices_of_mem hsA (mem_of_mem_inter_left h))
    obtain ⟨hfpar, -, hfc⟩ := starChild_spec (p := p) hqw hwf
    obtain ⟨c₁, h1, h2, h3, h4⟩ := exists_children hw he hsA (inter_subset_left (s₂ := s'))
    obtain ⟨c₂, h5, h6, h7, h8⟩ := exists_children hw he hs'A (inter_subset_right (s₁ := s))
    have hm1 : c₁ ∈ (A.starEdge p q w).simplicesOver car t := mem_simplicesOver.2
      ⟨mem_faces_starEdge.2 ⟨h3, h2.symm ▸ hsA⟩, by rw [← biUnion_starParent hcw, h2, hst],
        h4.trans hsc⟩
    have hm2 : c₂ ∈ (A.starEdge p q w).simplicesOver car t := mem_simplicesOver.2
      ⟨mem_faces_starEdge.2 ⟨h7, h6.symm ▸ hs'A⟩, by rw [← biUnion_starParent hcw, h6, hs't],
        h8.trans hs'c⟩
    have e1 := (reflTransGen_starChild hcar hpq hw he hcw ht hm1).1
    have e2 := (reflTransGen_starChild hcar hpq hw he hcw ht hm2).2
    rw [h2] at e1
    rw [h6] at e2
    refine e1.trans (.trans ?_ e2)
    rcases eq_or_ne c₁ c₂ with heq | hne
    · rw [heq]
    obtain ⟨g1, g2, g3⟩ := mem_simplicesOver.1 hm1
    obtain ⟨g4, g5, g6⟩ := mem_simplicesOver.1 hm2
    refine .single ⟨g1, g4, g2, g5, g3, g6, ?_, ?_⟩
    · have hle := card_le_card (subset_inter h1 h5)
      have hlt : (c₁ ∩ c₂).card < c₁.card :=
        card_lt_card ⟨inter_subset_left, fun h => hne (eq_of_subset_of_card_le
          (h.trans inter_subset_right) (g6.trans g3.symm).le)⟩
      omega
    · refine subset_antisymm ?_ ?_
      · exact (biUnion_subset_biUnion_of_subset_left _ inter_subset_left).trans g2.le
      · rw [← hbi, ← hfpar, biUnion_starParent hcw]
        exact biUnion_subset_biUnion_of_subset_left _ (subset_inter h1 h5)

/-- Starring an edge keeps the orientation by the carrier in both directions. -/
theorem isOrientedBy_starEdge_iff {E : Set (Finset ℕ)} (hA : A.HasFacets E)
    (htop : ∀ s ∈ E, ¬ W.IsTop (s.biUnion car)) :
    W.IsOrientedBy (A.starEdge p q w) car ↔ W.IsOrientedBy A car := by
  classical
  have hverts : (A.starEdge p q w).vertices = insert w A.vertices := by
    ext v
    simpa [mem_vertexFinset] using Finset.ext_iff.1 (vertexFinset_starEdge hpq hw he) v
  have hconn : ∀ {K : StratifiedComplex L 0}, (∀ t, W.IsTop t →
      ∀ s ∈ K.simplicesOver car t, ∀ s' ∈ K.simplicesOver car t,
        Relation.ReflTransGen (K.IsAdjacentOver car t) s s') ↔
      ∀ t, W.IsTop t → ∀ s ∈ K.faces, ∀ s' ∈ K.faces, s.biUnion car = t →
        s.card = t.card → s'.biUnion car = t → s'.card = t.card →
          Relation.ReflTransGen (K.IsAdjacentOver car t) s s' := fun {K} => by
    simp only [mem_simplicesOver, and_imp]
    exact ⟨fun h t ht s h1 s' h4 h2 h3 h5 h6 => h t ht s h1 h2 h3 s' h4 h5 h6,
      fun h t ht s h1 h2 h3 s' h4 h5 h6 => h t ht s h1 s' h4 h2 h3 h5 h6⟩
  constructor
  · intro h
    refine ⟨fun t ht Q hQ y hy hy0 hy1 hgen => ?_, ?_⟩
    · have hne : ∀ x ∈ A.vertices, Function.update Q w (Q p) x = Q x := fun x hx =>
        Function.update_of_ne (fun h' => hw (by rw [← h']; exact hx)) _ _
      have hp : p ∈ A.vertices := mem_vertices_of_mem he (by simp)
      have himg : Function.update Q w (Q p) '' (A.starEdge p q w).vertices = Q '' A.vertices := by
        rw [hverts, Set.image_insert_eq, Function.update_self, Set.image_congr hne,
          Set.insert_eq_of_mem (Set.mem_image_of_mem Q hp)]
      have hQ' : ∀ x ∈ (A.starEdge p q w).vertices, ∑ v ∈ car x,
          Function.update Q w (Q p) x v = 1 ∧ ∀ v ∉ car x, Function.update Q w (Q p) x v = 0 := by
        intro x hx
        rw [hverts] at hx
        rcases hx with rfl | hx
        · rw [Function.update_self, hcw]
          refine ⟨?_, fun v hv => (hQ p hp).2 v fun h => hv (mem_union_left _ h)⟩
          rw [← sum_subset (subset_union_left (s₂ := car q)) fun v _ hv => (hQ p hp).2 v hv]
          exact (hQ p hp).1
        · rw [hne x hx]
          exact hQ x hx
      have h1 := h.sum_hitSign t ht _ hQ' y hy hy0 hy1 (himg.symm ▸ hgen)
      rw [sum_signedHit_eq, sum_signedHit_starEdge hcar hpq hw he hcw hA ht htop hQ'
        (himg.symm ▸ hgen)] at h1
      rw [sum_signedHit_eq, ← h1]
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hsA, -, hsc⟩ := mem_simplicesOver.1 hs
      rw [signedHit, signedHit, dif_pos hsc, dif_pos hsc]
      congr 2
      exact funext fun i => (hne _ (mem_vertices_of_mem hsA (orderEmbOfFin_mem ..))).symm
    · exact hconn.1 fun t ht => (connected_starEdge_iff hcar hpq hw he hcw ht).1
        (hconn.2 h.connected t ht)
  · intro h
    refine ⟨fun t ht Q hQ y hy hy0 hy1 hgen => ?_, ?_⟩
    · have hsub : A.vertices ⊆ (A.starEdge p q w).vertices := hverts ▸ Set.subset_insert _ _
      rw [sum_signedHit_eq, sum_signedHit_starEdge hcar hpq hw he hcw hA ht htop hQ hgen,
        ← sum_signedHit_eq]
      exact h.sum_hitSign t ht Q (fun x hx => hQ x (hsub hx)) y hy hy0 hy1
        fun T hT => hgen T (hT.trans (Set.image_mono hsub))
    · exact hconn.1 fun t ht => (connected_starEdge_iff hcar hpq hw he hcw ht).2
        (hconn.2 h.connected t ht)

end DefectTQFT.StratifiedComplex
