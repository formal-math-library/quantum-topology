/-
Coherently oriented acyclic closed surfaces, and their contractible edges.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# Contractible edges of triangulated spheres

A connected closed surface of triangles on which every cycle mod 2 bounds has at each vertex an
edge that lies on no empty triangle: of all sides of empty triangles at the vertex take a least
one; a third vertex of a triangle on that side would give a smaller one.

## Main definitions

* `Canon.TriangleSurface.IsOrientedSphere`: connected, closed, acyclic, coherently oriented.

## Main results

* `Canon.TriangleSurface.IsOrientedSphere.reflTransGen_avoiding`: stars and the whole stay
  connected when one edge is forbidden.
* `Canon.TriangleSurface.IsOrientedSphere.exists_contractible_edge`.
* `Canon.TriangleSurface.IsOrientedSphere.eq_tetrahedron`.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α]

/-- A connected closed surface of triangles, acyclic mod 2, with a coherent orientation. -/
structure IsOrientedSphere (T : Finset (Finset α)) (pos : α → α → α → Prop) : Prop
    extends IsSurface T where
  connected : IsConnected T
  boundary_eq : boundary T = ∅
  acyclic : IsAcyclic T
  coherent : IsCoherent T pos

/-- The edges `ua`, `ub`, `ab` span no triangle of `T`. -/
def IsEmptyTriangle (T : Finset (Finset α)) (u a b : α) : Prop :=
  ({u, a} : Finset α) ∈ edges T ∧ ({u, b} : Finset α) ∈ edges T ∧
    ({a, b} : Finset α) ∈ edges T ∧ ({u, a, b} : Finset α) ∉ T

/-- The edges `ua`, `ub`, `ab` as a chain mod 2. -/
def cycleIndicator (u a b : α) (e : Finset α) : ZMod 2 :=
  (if e = {u, a} then 1 else 0) + (if e = {u, b} then 1 else 0) + if e = {a, b} then 1 else 0

namespace IsOrientedSphere

variable {T : Finset (Finset α)} {pos : α → α → α → Prop} (h : IsOrientedSphere T pos)
include h

/-- An edge lies in two triangles. -/
theorem degree_eq {e : Finset α} (he : e ∈ edges T) : degree T e = 2 :=
  degree_eq_two h.degree_le (mem_sdiff.2 ⟨he, by simp [h.boundary_eq]⟩)

/-- The triangles at an edge are any two different ones at it. -/
theorem filter_eq_pair {e t t' : Finset α} (he : e.card = 2) (ht : t ∈ T) (ht' : t' ∈ T)
    (hne : t ≠ t') (het : e ⊆ t) (het' : e ⊆ t') : T.filter (e ⊆ ·) = {t, t'} :=
  (eq_of_subset_of_card_le (by simp [insert_subset_iff, ht, ht', het, het'])
    (by rw [← degree, h.degree_eq (mem_edges.2 ⟨he, t, ht, het⟩), card_pair hne])).symm

/-- A triangle at an edge is one of two given ones. -/
theorem eq_or_eq {e s t t' : Finset α} (he : e.card = 2) (ht : t ∈ T) (ht' : t' ∈ T)
    (hne : t ≠ t') (het : e ⊆ t) (het' : e ⊆ t') (hs : s ∈ T) (hes : e ⊆ s) : s = t ∨ s = t' := by
  have : s ∈ T.filter (e ⊆ ·) := mem_filter.2 ⟨hs, hes⟩
  rw [h.filter_eq_pair he ht ht' hne het het'] at this
  simpa using this

/-- The triangle on the other side of an edge. -/
theorem exists_other {e t : Finset α} (he : e.card = 2) (ht : t ∈ T) (het : e ⊆ t) :
    ∃ t' ∈ T, t' ≠ t ∧ e ⊆ t' := by
  obtain ⟨t', ht', hne⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
    (by rw [← degree, h.degree_eq (mem_edges.2 ⟨he, t, ht, het⟩)]; norm_num) t
  exact ⟨t', (mem_filter.1 ht').1, hne, (mem_filter.1 ht').2⟩

/-- The vertices of a triangle written out are distinct. -/
theorem ne {a b c : α} (ht : ({a, b, c} : Finset α) ∈ T) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ne_of_card_eq_three (h.card_eq _ ht)

/-- Along an edge the coboundary is the sum on its two triangles. -/
theorem coboundary_eq {e t t' : Finset α} (he : e.card = 2) (ht : t ∈ T) (ht' : t' ∈ T)
    (hne : t ≠ t') (het : e ⊆ t) (het' : e ⊆ t') (R : Finset α → ZMod 2) :
    coboundary T R e = R t + R t' := by
  rw [coboundary, h.filter_eq_pair he ht ht' hne het het', sum_pair hne]

omit h in
/-- Two triangles through an edge without coboundary have one value. -/
theorem eq_of_coboundary (h : IsOrientedSphere T pos) {e t t' : Finset α} (he : e.card = 2)
    (ht : t ∈ T) (ht' : t' ∈ T) (het : e ⊆ t) (het' : e ⊆ t') {R : Finset α → ZMod 2}
    (hR : coboundary T R e = 0) : R t = R t' := by
  rcases eq_or_ne t t' with rfl | hne
  · rfl
  rw [h.coboundary_eq he ht ht' hne het het'] at hR
  exact CharTwo.add_eq_zero.1 hR

/-- The triangles at a vertex stay connected when one edge is forbidden. -/
theorem reflTransGen_avoiding {v : α} {s t : Finset α} (hs : s ∈ T) (hvs : v ∈ s) (ht : t ∈ T)
    (hvt : v ∈ t) (e₀ : Finset α) :
    Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ≠ e₀) s t := by
  classical
  set R : Finset α → ZMod 2 := fun r =>
    if Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ≠ e₀) s r then 1 else 0
  have hsame : ∀ e ∈ edges T, v ∈ e → e ≠ e₀ → coboundary T R e = 0 := by
    intro e he hve hne
    obtain ⟨hc, r, hr, her⟩ := mem_edges.1 he
    obtain ⟨r', hr', hrne, her'⟩ := h.exists_other hc hr her
    have hiff : ∀ p ∈ T, ∀ q ∈ T, e ⊆ p → e ⊆ q →
        Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ≠ e₀) s p →
        Relation.ReflTransGen (Adj T fun e => v ∈ e ∧ e ≠ e₀) s q :=
      fun p hp q hq hep heq hsp => hsp.tail ⟨hp, hq, e, he, ⟨hve, hne⟩, hep, heq⟩
    rw [h.coboundary_eq hc hr hr' hrne.symm her her', CharTwo.add_eq_zero]
    simp only [R]
    exact if_congr ⟨hiff r hr r' hr' her her', hiff r' hr' r hr her' her⟩ rfl rfl
  have hall : ∀ e ∈ edges T, v ∈ e → coboundary T R e = 0 := by
    intro e he hve
    by_cases hne : e = e₀
    swap
    · exact hsame e he hve hne
    have hsum := edgeSum_coboundary h.card_eq R v
    rw [edgeSum, sum_eq_single_of_mem e (mem_filter.2 ⟨he, hve⟩) fun e' he' hne' =>
      hsame e' (mem_filter.1 he').1 (mem_filter.1 he').2 (hne ▸ hne')] at hsum
    exact hsum
  have hRt : R t = R s := by
    induction h.star_connected v s hs hvs t ht hvt with
    | refl => rfl
    | @tail p q _ hpq ih =>
      obtain ⟨hp, hq, e, he, hve, hep, heq⟩ := hpq
      exact (h.eq_of_coboundary (mem_edges.1 he).1 hp hq hep heq (hall e he hve)).symm.trans
        (ih hp (hep hve))
  by_contra hn
  simp only [R, Relation.ReflTransGen.refl, if_true, if_neg hn] at hRt
  exact zero_ne_one hRt

/-- The triangles stay connected when one edge is forbidden. -/
theorem reflTransGen_avoiding' {s t : Finset α} (hs : s ∈ T) (ht : t ∈ T) (e₀ : Finset α) :
    Relation.ReflTransGen (Adj T fun e => e ≠ e₀) s t := by
  induction h.connected.2 s hs t ht with
  | refl => exact .refl
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, e, he, -, hep, heq⟩ := hpq
    obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by rw [(mem_edges.1 he).1]; norm_num)
    exact (ih hp).trans (Relation.ReflTransGen.mono (fun _ _ ⟨h1, h2, f, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, f, h3, h4.2, h5, h6⟩) _ _ (h.reflTransGen_avoiding hp (hep hv) hq (heq hv) e₀))

omit h in
/-- The ends of the edges of an empty triangle are distinct. -/
theorem ne_of_emptyTriangle (_ : IsOrientedSphere T pos) {u a b : α}
    (hb : IsEmptyTriangle T u a b) : u ≠ a ∧ u ≠ b ∧ a ≠ b :=
  ⟨fun e => by have := (mem_edges.1 hb.1).1; simp [e] at this,
    fun e => by have := (mem_edges.1 hb.2.1).1; simp [e] at this,
    fun e => by have := (mem_edges.1 hb.2.2.1).1; simp [e] at this⟩

/-- An empty triangle bounds a side. -/
theorem exists_side {u a b : α} (hb : IsEmptyTriangle T u a b) : ∃ R : Finset α → ZMod 2,
    ∀ e ∈ edges T, coboundary T R e = cycleIndicator u a b e := by
  obtain ⟨hua, hub, hab⟩ := h.ne_of_emptyTriangle hb
  refine h.acyclic _ fun x => ?_
  have hpair : ∀ p q : α, p ≠ q → (if x ∈ ({p, q} : Finset α) then (1 : ZMod 2) else 0) =
      (if x = p then 1 else 0) + if x = q then 1 else 0 := by
    intro p q hpq
    by_cases h1 : x = p
    · simp [h1, hpq]
    · simp [h1]
  simp only [cycleIndicator, edgeSum, sum_add_distrib]
  simp only [sum_ite_eq', mem_filter, hb.1, hb.2.1, hb.2.2.1, true_and,
    hpair _ _ hua, hpair _ _ hub, hpair _ _ hab]
  generalize (if x = u then (1 : ZMod 2) else 0) = i
  generalize (if x = a then (1 : ZMod 2) else 0) = j
  generalize (if x = b then (1 : ZMod 2) else 0) = k
  revert i j k
  decide

/-- When every edge at `u` is on an empty triangle, a side of one has a smaller side of one
inside. -/
theorem exists_smaller_side {u a b : α}
    (hcon : ∀ v, ({u, v} : Finset α) ∈ edges T → ∃ q, IsEmptyTriangle T u v q)
    (hab' : IsEmptyTriangle T u a b) {R : Finset α → ZMod 2}
    (hR : ∀ e ∈ edges T, coboundary T R e = cycleIndicator u a b e) :
    ∃ q r F, IsEmptyTriangle T u q r ∧
      (∀ e ∈ edges T, coboundary T F e = cycleIndicator u q r e) ∧
      (T.filter fun s => F s = 1).card < (T.filter fun s => R s = 1).card := by
  obtain ⟨hua, hub, hab⟩ := h.ne_of_emptyTriangle hab'
  have h01 : ∀ x y : ZMod 2, x + y = 1 → x = 1 ∨ y = 1 := by decide
  have hne2 : ∀ {p q p' q' : α}, p ≠ p' → p ≠ q' → ({p, q} : Finset α) ≠ {p', q'} := by
    intro p q p' q' h1 h2 he
    have : p ∈ ({p', q'} : Finset α) := he ▸ mem_insert_self p _
    simp [h1, h2] at this
  -- a triangle at `ua` on the side
  obtain ⟨t, ht, htR, huat⟩ : ∃ t ∈ T, R t = 1 ∧ ({u, a} : Finset α) ⊆ t := by
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 hab'.1
    obtain ⟨t', ht', hne, het'⟩ := h.exists_other hc ht het
    have h1 := hR _ hab'.1
    rw [h.coboundary_eq hc ht ht' hne.symm het het'] at h1
    have h2 : ({u, a} : Finset α) ≠ {u, b} := by
      rw [Finset.pair_comm u a]; exact hne2 hua.symm hab
    have h3 : ({u, a} : Finset α) ≠ {a, b} := hne2 hua hub
    simp only [cycleIndicator, if_true, if_neg h2, if_neg h3, add_zero] at h1
    rcases h01 _ _ h1 with h | h
    exacts [⟨t, ht, h, het⟩, ⟨t', ht', h, het'⟩]
  obtain ⟨q, hq, rfl⟩ := exists_eq_insert huat (by rw [h.card_eq _ ht, card_pair hua])
  have hqu : q ≠ u := fun e => hq (by simp [e])
  have hqa : q ≠ a := fun e => hq (by simp [e])
  have hqb : q ≠ b := by
    rintro rfl
    refine hab'.2.2.2 ?_
    have : ({u, a, q} : Finset α) = insert q {u, a} := by ext; simp; tauto
    rwa [this]
  have huq : ({u, q} : Finset α) ∈ edges T :=
    mem_edges_of_subset ht (card_pair hqu.symm) (by simp [insert_subset_iff])
  -- all triangles at `q` are on the side
  have hqR : ∀ s ∈ T, q ∈ s → R s = 1 := by
    intro s hs hqs
    rw [← htR]
    induction h.star_connected q _ ht (mem_insert_self _ _) s hs hqs with
    | refl => rfl
    | @tail p p' _ hpp ih =>
      obtain ⟨hp, hp', e, he, hqe, hep, hep'⟩ := hpp
      refine (h.eq_of_coboundary (mem_edges.1 he).1 hp' hp hep' hep ?_).trans
        (ih hp (hep hqe))
      rw [hR e he]
      have : ∀ x y : α, q ≠ x → q ≠ y → e ≠ {x, y} := fun x y h1 h2 h => by
        simp [h, h1, h2] at hqe
      simp [cycleIndicator, this _ _ hqu hqa, this _ _ hqu hqb, this _ _ hqa hqb]
  obtain ⟨r, hr⟩ := hcon q huq
  obtain ⟨-, hur, hqr⟩ := h.ne_of_emptyTriangle hr
  have hra : r ≠ a := by
    rintro rfl
    refine hr.2.2.2 ?_
    have : ({u, q, r} : Finset α) = insert q {u, r} := by ext; simp; tauto
    rwa [this]
  obtain ⟨R₂, hR₂⟩ := h.exists_side hr
  -- the part of the side cut off by one of the two halves of the second circle
  obtain ⟨H, hH, hHua⟩ : ∃ H : Finset α → ZMod 2,
      (∀ e ∈ edges T, coboundary T H e = cycleIndicator u q r e) ∧
        coboundary T (fun s => R s * H s) {u, a} = 0 := by
    by_cases h0 : coboundary T (fun s => R s * R₂ s) {u, a} = 0
    · exact ⟨R₂, hR₂, h0⟩
    refine ⟨fun s => R₂ s + 1, fun e he => ?_, ?_⟩
    · rw [← hR₂ e he, coboundary, coboundary, sum_add_distrib, sum_const, ← degree,
        h.degree_eq he, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
    · obtain ⟨hc, s, hs, hes⟩ := mem_edges.1 hab'.1
      obtain ⟨s', hs', hne, hes'⟩ := h.exists_other hc hs hes
      have hua1 := hR _ hab'.1
      rw [h.coboundary_eq hc hs hs' hne.symm hes hes'] at h0 hua1 ⊢
      have h2 : ({u, a} : Finset α) ≠ {u, b} := by
        rw [Finset.pair_comm u a]; exact hne2 hua.symm hab
      simp only [cycleIndicator, if_true, if_neg h2, if_neg (hne2 hua hub), add_zero] at hua1
      exact (by decide : ∀ x y i j : ZMod 2, x + y = 1 → ¬ x * i + y * j = 0 →
        x * (i + 1) + y * (j + 1) = 0) _ _ _ _ hua1 h0
  set F : Finset α → ZMod 2 := fun s => R s * H s with hF
  set six : Finset (Finset α) := {{u, a}, {u, b}, {a, b}, {u, q}, {u, r}, {q, r}} with hsix
  have hzero : ∀ e ∈ edges T, e ∉ six → coboundary T F e = 0 := by
    intro e he hn
    simp only [hsix, mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hc, s, hs, hes⟩ := mem_edges.1 he
    obtain ⟨s', hs', hne, hes'⟩ := h.exists_other hc hs hes
    have h1 := hR e he
    have h2 := hH e he
    rw [h.coboundary_eq hc hs hs' hne.symm hes hes'] at h1 h2 ⊢
    simp only [cycleIndicator, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, if_false,
      add_zero, CharTwo.add_eq_zero] at h1 h2
    simp only [hF, h1, h2, CharTwo.add_self_eq_zero]
  have hone : ∀ e : Finset α, e ∈ edges T → q ∈ e → coboundary T H e = 1 →
      coboundary T F e = 1 := by
    intro e he hqe h1
    obtain ⟨hc, s, hs, hes⟩ := mem_edges.1 he
    obtain ⟨s', hs', hne, hes'⟩ := h.exists_other hc hs hes
    rw [h.coboundary_eq hc hs hs' hne.symm hes hes'] at h1 ⊢
    simp only [hF, hqR s hs (hes hqe), hqR s' hs' (hes' hqe), one_mul, h1]
  have hsum : ∀ (x : α) (S : Finset (Finset α)), S ⊆ edges T → (∀ e ∈ S, x ∈ e) →
      (∀ e ∈ six, x ∈ e → e ∈ S) → ∑ e ∈ S, coboundary T F e = 0 := by
    intro x S hS hxS hcov
    rw [← edgeSum_coboundary h.card_eq F x, edgeSum]
    refine sum_subset (fun e he => mem_filter.2 ⟨hS he, hxS e he⟩) fun e he hn => ?_
    obtain ⟨he, hxe⟩ := mem_filter.1 he
    exact hzero e he fun h6 => hn (hcov e h6 hxe)
  have hz1 : cycleIndicator u q r {u, q} = 1 := by
    have h1 : ({u, q} : Finset α) ≠ {u, r} := by
      rw [Finset.pair_comm u q]; exact hne2 hqu hqr
    simp [cycleIndicator, h1, hne2 (q := q) hqu.symm hur]
  have hz2 : cycleIndicator u q r {q, r} = 1 := by
    simp [cycleIndicator, (hne2 (q := q) hqu.symm hur).symm, (hne2 (q := r) hqu.symm hur).symm]
  have huq1 : coboundary T F {u, q} = 1 := hone _ huq (by simp) (by rw [hH _ huq, hz1])
  have hqr1 : coboundary T F {q, r} = 1 :=
    hone _ hr.2.2.1 (by simp) (by rw [hH _ hr.2.2.1, hz2])
  have hua0 : coboundary T F {u, a} = 0 := hHua
  have hab0 : coboundary T F {a, b} = 0 := by
    have := hsum a {{u, a}, {a, b}} (by simp [insert_subset_iff, hab'.1, hab'.2.2.1])
      (by simp) fun e he hae => by
        simp only [hsix, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (simp; done) | simp [hua.symm, hab, hqa.symm, hra.symm] at hae
    rwa [sum_pair (hne2 hua hub), hua0, zero_add] at this
  have hF' : ∀ e ∈ edges T, coboundary T F e = cycleIndicator u q r e := by
    have hur' : coboundary T F {u, r} = 1 ∧ (r ≠ b → coboundary T F {u, b} = 0) := by
      by_cases hrb : r = b
      · subst hrb
        refine ⟨?_, fun h => absurd rfl h⟩
        have := hsum u {{u, a}, {u, q}, {u, r}}
          (by simp [insert_subset_iff, hab'.1, huq, hr.2.1]) (by simp) fun e he hue => by
            simp only [hsix, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | (simp; done) | simp [hua, hub, hqu.symm] at hue
        have n1 : ({u, a} : Finset α) ∉ ({{u, q}, {u, r}} : Finset (Finset α)) := by
          simp only [mem_insert, mem_singleton, not_or]
          rw [Finset.pair_comm u a]
          exact ⟨hne2 hua.symm hqa.symm, hne2 hua.symm hra.symm⟩
        rw [sum_insert n1, sum_pair (by rw [Finset.pair_comm u q]; exact hne2 hqu hqr), hua0,
          huq1, zero_add] at this
        exact ((by decide : ∀ x : ZMod 2, 1 + x = 0 → x = 1) _ this)
      · refine ⟨?_, fun _ => ?_⟩
        · have := hsum r {{q, r}, {u, r}} (by simp [insert_subset_iff, hr.2.1, hr.2.2.1])
            (by simp) fun e he hre => by
              simp only [hsix, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | (simp; done) | simp [hur.symm, hqr.symm, hra, hrb] at hre
          rw [sum_pair (hne2 hqu hqr), hqr1] at this
          exact ((by decide : ∀ x : ZMod 2, 1 + x = 0 → x = 1) _ this)
        · have := hsum b {{a, b}, {u, b}} (by simp [insert_subset_iff, hab'.2.1, hab'.2.2.1])
            (by simp) fun e he hbe => by
              simp only [hsix, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | (simp; done) | simp [hub.symm, hab.symm, hqb.symm, Ne.symm hrb] at hbe
          rwa [sum_pair (hne2 hua.symm hab), hab0, zero_add] at this
    intro e he
    by_cases e1 : e = {u, q}
    · rw [e1, huq1, hz1]
    by_cases e2 : e = {q, r}
    · rw [e2, hqr1, hz2]
    by_cases e3 : e = {u, r}
    · rw [e3, hur'.1]
      have : ({u, r} : Finset α) ≠ {u, q} := fun h => e1 (e3.trans h)
      simp [cycleIndicator, this, (e3 ▸ e2 : ({u, r} : Finset α) ≠ {q, r})]
    have hz0 : cycleIndicator u q r e = 0 := by simp [cycleIndicator, e1, e2, e3]
    rw [hz0]
    by_cases e4 : e ∈ six
    · simp only [hsix, mem_insert, mem_singleton, e1, e2, e3, or_false] at e4
      rcases e4 with rfl | rfl | rfl
      exacts [hua0, hur'.2 fun hrb => e3 (by rw [hrb]), hab0]
    · exact hzero e he e4
  have hlt : (T.filter fun s => F s = 1).card < (T.filter fun s => R s = 1).card := by
    refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ?_)
    · exact monotone_filter_right T fun s _ hs =>
        (by decide : ∀ x y : ZMod 2, x * y = 1 → x = 1) _ _ hs
    · obtain ⟨hc, s, hs, hes⟩ := mem_edges.1 hr.2.2.1
      obtain ⟨s', hs', hne, hes'⟩ := h.exists_other hc hs hes
      have h1 := hH _ hr.2.2.1
      rw [hz2, h.coboundary_eq hc hs hs' hne.symm hes hes'] at h1
      rcases (by decide : ∀ x y : ZMod 2, x + y = 1 → x = 0 ∨ y = 0) _ _ h1 with h0 | h0
      · exact ⟨s, mem_filter.2 ⟨hs, hqR s hs (hes (by simp))⟩, by simp [hF, h0]⟩
      · exact ⟨s', mem_filter.2 ⟨hs', hqR s' hs' (hes' (by simp))⟩, by simp [hF, h0]⟩
  exact ⟨q, r, F, hr, hF', hlt⟩

/-- At every vertex an edge lies on no empty triangle: its ends have just two common
neighbours. -/
theorem exists_contractible_edge {u : α} (hu : u ∈ vertices T) :
    ∃ v a b, ({u, v, a} : Finset α) ∈ T ∧ ({u, v, b} : Finset α) ∈ T ∧ a ≠ b ∧ pos u v a ∧
      ∀ q, ({u, q} : Finset α) ∈ edges T → ({v, q} : Finset α) ∈ edges T → q = a ∨ q = b := by
  classical
  obtain ⟨v, hv, hgood⟩ : ∃ v, ({u, v} : Finset α) ∈ edges T ∧
      ∀ q, ¬ IsEmptyTriangle T u v q := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, hut₀⟩ := mem_vertices.1 hu
    obtain ⟨a₀, ha₀, hau₀⟩ := exists_mem_ne (s := t₀) (by rw [h.card_eq t₀ ht₀]; norm_num) u
    obtain ⟨b₀, hb₀⟩ := hcon a₀ (mem_edges_of_subset ht₀ (card_pair hau₀.symm)
      (by simp [insert_subset_iff, hut₀, ha₀]))
    have hex : ∃ n, ∃ a b R, IsEmptyTriangle T u a b ∧
        (∀ e ∈ edges T, coboundary T R e = cycleIndicator u a b e) ∧
        (T.filter fun t => R t = 1).card = n := by
      obtain ⟨R, hR⟩ := h.exists_side hb₀
      exact ⟨_, a₀, b₀, R, hb₀, hR, rfl⟩
    obtain ⟨a, b, R, hab', hR, hn⟩ := Nat.find_spec hex
    obtain ⟨q, r, F, hr, hF, hlt⟩ := h.exists_smaller_side hcon hab' hR
    exact Nat.find_min hex (hn ▸ hlt) ⟨q, r, F, hr, hF, rfl⟩
  -- the two triangles at that edge
  obtain ⟨hc, t, ht, hvt⟩ := mem_edges.1 hv
  obtain ⟨t', ht', hne, hvt'⟩ := h.exists_other hc ht hvt
  obtain ⟨a, ha, rfl⟩ := exists_eq_insert hvt (by rw [h.card_eq _ ht, hc])
  obtain ⟨b, hb, rfl⟩ := exists_eq_insert hvt' (by rw [h.card_eq _ ht', hc])
  have hperm : ∀ x : α, insert x ({u, v} : Finset α) = {u, v, x} := fun x => by
    ext y; simp; tauto
  rw [hperm] at ht ht'
  have hab : a ≠ b := fun e => hne (e ▸ rfl)
  have hcommon : ∀ q, ({u, q} : Finset α) ∈ edges T → ({v, q} : Finset α) ∈ edges T →
      q = a ∨ q = b := by
    intro q huq hvq
    have hq : ({u, v, q} : Finset α) ∈ T := by
      by_contra hn
      exact hgood q ⟨hv, huq, hvq, hn⟩
    obtain ⟨-, hvq', huq'⟩ := h.ne hq
    rcases h.eq_or_eq hc ht ht' (fun e => hne (by rw [hperm, hperm, e]))
      (by simp [insert_subset_iff]) (by simp [insert_subset_iff]) hq
      (by simp [insert_subset_iff]) with e | e
    · left
      have : q ∈ ({u, v, a} : Finset α) := e ▸ by simp
      simpa [huq'.symm, hvq'.symm] using this
    · right
      have : q ∈ ({u, v, b} : Finset α) := e ▸ by simp
      simpa [huq'.symm, hvq'.symm] using this
  by_cases hp : pos u v a
  · exact ⟨v, a, b, ht, ht', hab, hp, hcommon⟩
  · exact ⟨v, b, a, ht', ht, hab.symm,
      by_contra fun hn => hp ((h.coherent.opposite u v a b ht ht' hab).2 hn),
      fun q h1 h2 => (hcommon q h1 h2).symm⟩

/-- Four triangles on four vertices are all the triangles. -/
theorem eq_tetrahedron {u v a b : α} (h1 : ({u, v, a} : Finset α) ∈ T)
    (h2 : ({u, v, b} : Finset α) ∈ T) (h3 : ({u, a, b} : Finset α) ∈ T)
    (h4 : ({v, a, b} : Finset α) ∈ T) (hab : a ≠ b) :
    T = {{u, v, a}, {u, v, b}, {u, a, b}, {v, a, b}} := by
  obtain ⟨huv, hva, hua⟩ := h.ne h1
  obtain ⟨-, hvb, hub⟩ := h.ne h2
  set S : Finset α := {u, v, a, b} with hS
  have hS4 : S.card = 4 := by simp [hS, huv, hua, hub, hva, hvb, hab]
  have hin : ∀ t ∈ S.powersetCard 3, t ∈ ({{u, v, a}, {u, v, b}, {u, a, b}, {v, a, b}} :
      Finset (Finset α)) := by
    intro t ht
    obtain ⟨hts, htc⟩ := mem_powersetCard.1 ht
    obtain ⟨x, hxt, hSx⟩ := exists_eq_insert hts (by omega)
    have : x ∈ ({u, v, a, b} : Finset α) := hS ▸ hSx ▸ mem_insert_self x t
    have he : t = ({u, v, a, b} : Finset α).erase x := by rw [← hS, hSx, erase_insert hxt]
    simp only [mem_insert, mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (he.trans (by simp [huv, hua, hub]))))
    · exact .inr (.inr (.inl (he.trans (by ext y; simp; grind))))
    · exact .inr (.inl (he.trans (by ext y; simp; grind)))
    · exact .inl (he.trans (by ext y; simp; grind))
  have hT : ∀ t ∈ S.powersetCard 3, t ∈ T := fun t ht => by
    have := hin t ht
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  refine Subset.antisymm (fun s hs => hin s ?_) (by simp [insert_subset_iff, h1, h2, h3, h4])
  induction h.connected.2 _ h1 s hs with
  | refl => exact mem_powersetCard.2 ⟨by simp [hS, insert_subset_iff], h.card_eq _ h1⟩
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, e, he, -, hep, heq⟩ := hpq
    have hc := (mem_edges.1 he).1
    have heS : e ⊆ S := hep.trans (mem_powersetCard.1 (ih hp)).1
    obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1
      (show (S \ e).card = 2 by rw [card_sdiff_of_subset heS, hS4, hc])
    have hmem : ∀ z ∈ S \ e, insert z e ∈ S.powersetCard 3 := fun z hz =>
      mem_powersetCard.2 ⟨insert_subset (mem_sdiff.1 hz).1 heS,
        by rw [card_insert_of_notMem (mem_sdiff.1 hz).2, hc]⟩
    have hx : x ∈ S \ e := hxy' ▸ by simp
    have hy : y ∈ S \ e := hxy' ▸ by simp
    rcases h.eq_or_eq hc (hT _ (hmem x hx)) (hT _ (hmem y hy))
      (fun he' => hxy ((mem_insert.1 (he' ▸ mem_insert_self x e : x ∈ insert y e)).resolve_right
        (mem_sdiff.1 hx).2)) (subset_insert _ _) (subset_insert _ _) hq heq with rfl | rfl
    exacts [hmem x hx, hmem y hy]

end IsOrientedSphere

end Canon.TriangleSurface
