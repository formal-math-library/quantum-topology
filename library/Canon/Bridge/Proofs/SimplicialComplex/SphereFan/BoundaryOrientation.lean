/-
The orientation that tetrahedra induce on their boundary triangles, apex first.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent

/-!
# Boundary triangles of oriented tetrahedra, apex first

Oriented tetrahedra, at most two at a triangle, orient their free triangles: a listing is
positive when it is so after the apex.  When the free triangles form a surface this is coherent.
Indeed an edge `ab` gives an antisymmetric function of two further vertices, the sign of the
listing `a b x y`.  Its total vanishes, and its sum over `y` vanishes unless `abx` is free, so
the two free triangles at the edge have opposite signs.

## Main results

* `Canon.TriangleSurface.isCoherent_apexFirst`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {Q S : Finset (Finset α)} {P : α → α → α → α → Prop}

/-- The sign of the listing `a b x y` of a tetrahedron, zero for other listings. -/
noncomputable def edgeSign (Q : Finset (Finset α)) (P : α → α → α → α → Prop) (a b x y : α) : ℤ :=
  open scoped Classical in
  if ({a, b, x, y} : Finset α) ∈ Q then if P a b x y then 1 else -1 else 0

/-- The total sign over the tetrahedra at an ordered edge vanishes. -/
theorem sum_edgeSign (hP : IsTetrahedralOrientation Q P) (L : Finset α) (a b : α) :
    ∑ x ∈ L, ∑ y ∈ L, edgeSign Q P a b x y = 0 := by
  classical
  have hanti : ∀ x y, edgeSign Q P a b y x = -edgeSign Q P a b x y := fun x y => by
    by_cases hq : ({a, b, x, y} : Finset α) ∈ Q
    · have hq' : ({a, b, y, x} : Finset α) ∈ Q := by rwa [Finset.pair_comm]
      simp only [edgeSign, if_pos hq, if_pos hq', hP.swap_last a b x y hq]
      split_ifs <;> rfl
    · have hq' : ({a, b, y, x} : Finset α) ∉ Q := by rwa [Finset.pair_comm]
      simp [edgeSign, hq, hq']
  have h : ∑ x ∈ L, ∑ y ∈ L, edgeSign Q P a b x y =
      -∑ x ∈ L, ∑ y ∈ L, edgeSign Q P a b x y :=
    calc _ = ∑ x ∈ L, ∑ y ∈ L, edgeSign Q P a b y x := sum_comm
      _ = _ := by simp only [← sum_neg_distrib, ← hanti]
  omega

/-- A triangle with two tetrahedra adds nothing. -/
theorem sum_edgeSign_of_degree_ne_one (hP : IsTetrahedralOrientation Q P)
    (hQ : ∀ q ∈ Q, q.card = 4) (hdeg : ∀ u : Finset α, u.card = 3 → degree Q u ≤ 2)
    {a b x : α} (hd : ({a, b, x} : Finset α).card = 3 → degree Q {a, b, x} ≠ 1) (L : Finset α)
    (hL : ∀ q ∈ Q, q ⊆ L) : ∑ y ∈ L, edgeSign Q P a b x y = 0 := by
  classical
  have hperm : ∀ y, ({a, b, x, y} : Finset α) = insert y {a, b, x} := fun y => by
    ext; simp; tauto
  by_cases h3 : ({a, b, x} : Finset α).card = 3
  swap
  · refine sum_eq_zero fun y _ => if_neg fun hq => ?_
    have h4 := hQ _ hq
    rw [hperm] at h4
    have := card_le_three (a := a) (b := b) (c := x)
    have := card_insert_le y ({a, b, x} : Finset α)
    omega
  rcases Nat.lt_or_ge (degree Q ({a, b, x} : Finset α)) 1 with h0 | h1
  · refine sum_eq_zero fun y _ => if_neg fun hq => ?_
    have : 0 < degree Q ({a, b, x} : Finset α) := card_pos.2 ⟨_, mem_filter.2 ⟨hq, by
      rw [hperm]; exact subset_insert _ _⟩⟩
    omega
  obtain ⟨q, q', hne, hpair⟩ := card_eq_two.1
    (show (Q.filter (({a, b, x} : Finset α) ⊆ ·)).card = 2 from by
      have := hdeg _ h3
      have := hd h3
      change degree Q ({a, b, x} : Finset α) = 2
      omega)
  obtain ⟨hq, hsub⟩ := mem_filter.1 (hpair ▸ mem_insert_self q {q'})
  obtain ⟨hq', hsub'⟩ := mem_filter.1 (hpair ▸ mem_insert_of_mem (mem_singleton_self q'))
  obtain ⟨y, hy, rfl⟩ := exists_eq_insert hsub (by rw [hQ _ hq, h3])
  obtain ⟨y', hy', rfl⟩ := exists_eq_insert hsub' (by rw [hQ _ hq', h3])
  rw [← hperm] at hq hq'
  have hyy : y ≠ y' := fun e => hne (by rw [e])
  rw [← sum_subset (f := edgeSign Q P a b x) (s₁ := {y, y'})
    (insert_subset (hL _ hq (by simp)) (singleton_subset_iff.2 (hL _ hq' (by simp))))
    fun z _ hz => if_neg fun hq'' => ?_, sum_pair hyy]
  · simp only [edgeSign, if_pos hq, if_pos hq', hP.opposite a b x y y' hq hq' hyy]
    split_ifs <;> rfl
  · have hmem : insert z ({a, b, x} : Finset α) ∈ Q.filter (({a, b, x} : Finset α) ⊆ ·) :=
      mem_filter.2 ⟨by rw [← hperm]; exact hq'', subset_insert _ _⟩
    have hzn : z ∉ ({a, b, x} : Finset α) := fun h => by
      have := hQ _ hq''
      rw [hperm, insert_eq_of_mem h, h3] at this
      omega
    rw [hpair, mem_insert, mem_singleton] at hmem
    simp only [mem_insert, mem_singleton, not_or] at hz
    rcases hmem with e | e
    · exact hz.1 ((mem_insert.1 (e ▸ mem_insert_self z _ :
        z ∈ insert y ({a, b, x} : Finset α))).resolve_right hzn)
    · exact hz.2 ((mem_insert.1 (e ▸ mem_insert_self z _ :
        z ∈ insert y' ({a, b, x} : Finset α))).resolve_right hzn)

/-- Oriented tetrahedra orient the surface of their free triangles coherently, apex first. -/
theorem isCoherent_apexFirst (hP : IsTetrahedralOrientation Q P) (hQ : ∀ q ∈ Q, q.card = 4)
    (hdeg : ∀ u : Finset α, u.card = 3 → degree Q u ≤ 2) (hS : IsSurface S)
    (hSQ : ∀ u, u ∈ S ↔ u.card = 3 ∧ degree Q u = 1) :
    IsCoherent S fun a b c => ∃ w, ({w, a, b, c} : Finset α) ∈ Q ∧ P w a b c := by
  classical
  -- the only apex
  have hone : ∀ a b c, ({a, b, c} : Finset α) ∈ S → ∃ w, ({w, a, b, c} : Finset α) ∈ Q ∧
      ∀ x, ({x, a, b, c} : Finset α) ∈ Q → x = w := by
    intro a b c h
    obtain ⟨h3, hd⟩ := (hSQ _).1 h
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (Q.filter (({a, b, c} : Finset α) ⊆ ·)).card = 1 from hd)
    obtain ⟨hqQ, hsub⟩ := mem_filter.1 (hq ▸ mem_singleton_self q)
    obtain ⟨w, -, rfl⟩ := exists_eq_insert hsub (by rw [hQ _ hqQ, h3])
    refine ⟨w, hqQ, fun x hx => ?_⟩
    have hmem : ({x, a, b, c} : Finset α) ∈ Q.filter (({a, b, c} : Finset α) ⊆ ·) :=
      mem_filter.2 ⟨hx, subset_insert _ _⟩
    rw [hq, mem_singleton] at hmem
    exact (mem_insert.1 (hmem ▸ mem_insert_self x _ :
      x ∈ insert w ({a, b, c} : Finset α))).resolve_right fun h' => by
        have h4 := hQ _ hx
        rw [insert_eq_of_mem h', h3] at h4
        omega
  refine ⟨fun a b c _ ⟨w, hw, hp⟩ => ?_, fun a b c h => ?_, fun a b c d hc hd hcd => ?_⟩
  · have e1 : ({w, b, a, c} : Finset α) ∈ Q := by rwa [Finset.insert_comm b a {c}]
    refine ⟨w, by rwa [Finset.pair_comm c a], ?_⟩
    rw [hP.swap_last w b a c e1, hP.swap_mid w a b c hw, not_not]
    exact hp
  · obtain ⟨w, hw, hu⟩ := hone a b c h
    have hba : ∀ x, ({x, b, a, c} : Finset α) = {x, a, b, c} := fun x => by
      rw [Finset.insert_comm b a {c}]
    constructor
    · rintro ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
      obtain rfl := hu x (hba x ▸ hx)
      obtain rfl := hu y hy
      exact (hP.swap_mid _ a b c hy).1 hxp hyp
    · exact fun hn => ⟨w, (hba w).symm ▸ hw,
        (hP.swap_mid w a b c hw).2 fun hp => hn ⟨w, hw, hp⟩⟩
  -- the two free triangles at an edge
  set L := Q.biUnion id
  have hL : ∀ q ∈ Q, q ⊆ L := fun q hq => subset_biUnion_of_mem id hq
  have key : ∀ z, ({a, b, z} : Finset α) ∈ S → z ∈ L ∧
      ∑ y ∈ L, edgeSign Q P a b z y =
        if (∃ w, ({w, a, b, z} : Finset α) ∈ Q ∧ P w a b z) then -1 else 1 := by
    intro z hz
    obtain ⟨w, hw, hu⟩ := hone a b z hz
    have e1 : ({a, w, b, z} : Finset α) ∈ Q := by rwa [Finset.insert_comm a w]
    have e2 : ({a, b, w, z} : Finset α) ∈ Q := by rwa [Finset.insert_comm b w]
    have e3 : ({a, b, z, w} : Finset α) ∈ Q := by rwa [Finset.pair_comm z w]
    have hflip : P w a b z ↔ ¬ P a b z w := by
      rw [hP.swap_fst a w b z e1, hP.swap_mid a b w z e2, not_not, hP.swap_last a b z w e3]
    have hmem : (∃ x, ({x, a, b, z} : Finset α) ∈ Q ∧ P x a b z) ↔ P w a b z :=
      ⟨fun ⟨x, hx, hp⟩ => hu x hx ▸ hp, fun hp => ⟨w, hw, hp⟩⟩
    refine ⟨hL _ e3 (by simp), ?_⟩
    rw [sum_eq_single_of_mem (f := edgeSign Q P a b z) w (hL _ hw (by simp)) fun y _ hy => if_neg fun hq => hy (hu y ?_)]
    · simp only [edgeSign, if_pos e3, hmem, hflip]
      split_ifs <;> rfl
    · rwa [Finset.insert_comm y a, Finset.insert_comm y b, Finset.pair_comm y z]
  obtain ⟨hcL, hc'⟩ := key c hc
  obtain ⟨hdL, hd'⟩ := key d hd
  have h0 := sum_edgeSign hP L a b
  rw [← sum_sdiff (s₁ := {c, d}) (insert_subset hcL (singleton_subset_iff.2 hdL)),
    sum_pair hcd, hc', hd', sum_eq_zero fun x hx => sum_edgeSign_of_degree_ne_one hP hQ hdeg
      (fun h3 h1 => ?_) L hL] at h0
  · split_ifs at h0 with k1 k2
    · norm_num at h0
    · exact ⟨fun _ => k2, fun _ => k1⟩
    · rename_i k2; exact ⟨fun h => absurd h k1, fun h => absurd k2 h⟩
    · norm_num at h0
  -- no third free triangle
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
  obtain ⟨hab, hbc, hac⟩ := ne_of_card_eq_three (hS.card_eq _ hc)
  obtain ⟨-, hbd, had⟩ := ne_of_card_eq_three (hS.card_eq _ hd)
  obtain ⟨-, hbx, hax⟩ := ne_of_card_eq_three h3
  have hinj : ∀ {y z}, b ≠ y → a ≠ y → y ≠ z → ({a, b, y} : Finset α) ≠ {a, b, z} :=
    fun {y z} hby hay hyz e => by
      have : y ∈ ({a, b, z} : Finset α) := e ▸ by simp
      simp [hyz, hby.symm, hay.symm] at this
  have hle := hS.degree_le {a, b} (mem_edges.2 ⟨card_pair hab, _, hc, by simp [insert_subset_iff]⟩)
  have h3card : ({{a, b, c}, {a, b, d}, {a, b, x}} : Finset (Finset α)).card = 3 :=
    card_eq_three.2 ⟨_, _, _, hinj hbc hac hcd, hinj hbc hac (Ne.symm hx.2.1),
      hinj hbd had (Ne.symm hx.2.2), rfl⟩
  have := card_le_card (show ({{a, b, c}, {a, b, d}, {a, b, x}} : Finset (Finset α)) ⊆
      S.filter (({a, b} : Finset α) ⊆ ·) by
    simp [insert_subset_iff, hc, hd, (hSQ _).2 ⟨h3, h1⟩])
  rw [h3card, ← degree] at this
  omega

end Canon.TriangleSurface
