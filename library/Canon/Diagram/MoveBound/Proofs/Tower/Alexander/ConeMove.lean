/-
Moving the cone on the rim of a disc of triangles onto the disc.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.SimplexMove
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FreeTriangle
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Mathlib.Analysis.Convex.Join

/-!
# The cone on the rim moves onto the disc

A disc of `n` triangles in space is seen from a point `v` without overlaps.  Its triangles are taken
away one at a time from the rim, and each time the facets of the simplex on the triangle and `v`
that stand on rim edges go across it to the other facets.  So a homeomorphism with `9 ^ n` pieces
carries the cone from `v` on the rim onto the disc.  It moves only a bounded set and fixes given
polytopes that meet the cone on the disc only in the rim.

## Main results

* `Canon.TriangleSurface.IsDisc.exists_free_erase`: a disc loses a triangle and stays a disc.
* `LowDimensionalTopology.Tower.exists_coneMove`.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace Canon.TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- A triangle whose inner sides form a curve through the rim is taken away. -/
theorem IsDisc.erase_of_isCurve (hT : IsDisc T) {t : Finset α} (ht : t ∈ T)
    (hZ : IsCurve T (t.powersetCard 2 \ boundary T))
    (hmeet : ¬ Disjoint (vertices (t.powersetCard 2 \ boundary T)) (vertices (boundary T))) :
    IsDisc (T.erase t) ∧ ∀ e, e ∈ boundary (T.erase t) ↔
      (e ∈ boundary T ∧ ¬ e ⊆ t) ∨ (e.card = 2 ∧ e ⊆ t ∧ e ∉ boundary T) := by
  obtain ⟨A, B, hs, hA, hB, -⟩ := hT.exists_split_arc hZ hmeet
  wlog htA : t ∈ A generalizing A B with H
  · refine H B A hs.symm hB hA ?_
    rw [← hs.union_eq, Finset.mem_union] at ht
    exact ht.resolve_left htA
  have hside : ∀ e ⊆ t, e.card = 2 → degree A e = 1 := fun e het he => by
    refine (TriangleSurface.mem_boundary.1 ?_).2
    rw [hs.boundary_left, Finset.mem_union, Finset.mem_inter]
    by_cases hb : e ∈ boundary T
    · exact .inl ⟨mem_edges.2 ⟨he, t, htA, het⟩, hb⟩
    · exact .inr (Finset.mem_sdiff.2 ⟨Finset.mem_powersetCard.2 ⟨het, he⟩, hb⟩)
  have hA1 : A = {t} := Finset.eq_singleton_iff_unique_mem.2 ⟨htA, fun s hs' => by
    induction hA.connected.2 _ htA s hs' with
    | refl => rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
      obtain rfl := ih hx
      exact Finset.card_le_one.1 (hside e hex (mem_edges.1 he).1).le _
        (Finset.mem_filter.2 ⟨hy, hey⟩) _ (Finset.mem_filter.2 ⟨htA, hex⟩)⟩
  have hBeq : B = T.erase t := by
    ext s
    rw [Finset.mem_erase, ← hs.union_eq, hA1, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun h => ⟨fun e => Finset.disjoint_left.1 hs.disjoint htA (e ▸ h), .inr h⟩, ?_⟩
    rintro ⟨hne, h | h⟩
    exacts [absurd h hne, h]
  refine ⟨hBeq ▸ hB, fun e => ?_⟩
  rw [← hBeq, hs.boundary_right, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
    Finset.mem_powersetCard]
  constructor
  · rintro (⟨heB, hb⟩ | ⟨⟨het, he⟩, hb⟩)
    · obtain ⟨-, u, hu, heu⟩ := mem_edges.1 heB
      obtain ⟨hne, huT⟩ := Finset.mem_erase.1 (hBeq ▸ hu)
      exact .inl ⟨hb, fun het => hne (Finset.card_le_one.1 (TriangleSurface.mem_boundary.1 hb).2.le
        _ (Finset.mem_filter.2 ⟨huT, heu⟩) _ (Finset.mem_filter.2 ⟨ht, het⟩))⟩
    · exact .inr ⟨he, het, hb⟩
  · rintro (⟨hb, het⟩ | ⟨he, het, hb⟩)
    · obtain ⟨he, u, hu, heu⟩ := mem_edges.1 (boundary_subset_edges hb)
      exact .inl ⟨mem_edges.2 ⟨he, u, hBeq ▸ Finset.mem_erase.2 ⟨fun e => het (e ▸ heu), hu⟩,
        heu⟩, hb⟩
    · exact .inr ⟨⟨het, he⟩, hb⟩

/-- A disc of more than one triangle loses a triangle with a side on the rim and stays a disc.  Each
of its corners on the rim is on such a side. -/
theorem IsDisc.exists_free_erase (hT : IsDisc T) (hcard : T.card ≠ 1) :
    ∃ t ∈ T, IsDisc (T.erase t) ∧ (∃ e ∈ boundary T, e ⊆ t) ∧
      (∀ z ∈ t, z ∈ vertices (boundary T) → ∃ e ∈ boundary T, e ⊆ t ∧ z ∈ e) ∧
      ∀ e, e ∈ boundary (T.erase t) ↔
        (e ∈ boundary T ∧ ¬ e ⊆ t) ∨ (e.card = 2 ∧ e ⊆ t ∧ e ∉ boundary T) := by
  obtain ⟨S, v, hl⟩ := hT.exists_labelledRim
  obtain ⟨x, y, w, ht, hxy, hfree⟩ := hl.exists_free_triangle hT hcard
  obtain ⟨h3, hd⟩ : ({x, y, w} : Finset α).card = 3 ∧ x ≠ y :=
    ⟨hT.card_eq _ ht, fun e => by simpa [e] using (mem_edges.1 (boundary_subset_edges hxy)).1⟩
  obtain ⟨hxw, hyw⟩ : x ≠ w ∧ y ≠ w :=
    ⟨fun e => by simp [e, Finset.card_pair (e ▸ hd : w ≠ y).symm] at h3,
      fun e => by simp [e, Finset.card_pair (e ▸ hd : x ≠ w)] at h3⟩
  have hpow : ({x, y, w} : Finset α).powersetCard 2 = {{x, y}, {y, w}, {x, w}} := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, he⟩
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he
      have hp := hsub (Finset.mem_insert_self p {q})
      have hq := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hpq
          | exact .inl rfl
          | exact .inl (Finset.pair_comm _ _)
          | exact .inr (.inl rfl)
          | exact .inr (.inl (Finset.pair_comm _ _))
          | exact .inr (.inr rfl)
          | exact .inr (.inr (Finset.pair_comm _ _))
    · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, hd, hyw, hxw]
  have hrim : ∀ {z}, z ∈ ({x, y} : Finset α) → z ∈ vertices (boundary T) :=
    fun hz => mem_vertices.2 ⟨_, hxy, hz⟩
  have hinner : ∀ {p q}, p ∈ ({x, y, w} : Finset α) → q ∈ ({x, y, w} : Finset α) → p ≠ q →
      ({p, q} : Finset α) ∉ boundary T → ({p, q} : Finset α) ∈ interior T := fun hp hq hpq hb =>
    Finset.mem_sdiff.2 ⟨mem_edges.2 ⟨Finset.card_pair hpq, _, ht,
      by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hp, hq⟩⟩, hb⟩
  by_cases hw : w ∈ vertices (boundary T)
  · have hyw' : ({y, w} : Finset α) ∈ boundary T := hfree.resolve_left fun h => h hw
    have hxw' : ({x, w} : Finset α) ∉ boundary T := fun hxw' => hcard <| by
      refine congrArg Finset.card (hT.connected.eq_singleton ht fun e he hec => ?_)
      have : e ∈ ({x, y, w} : Finset α).powersetCard 2 := Finset.mem_powersetCard.2 ⟨he, hec⟩
      rw [hpow] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [(TriangleSurface.mem_boundary.1 hxy).2, (TriangleSurface.mem_boundary.1 hyw').2,
        (TriangleSurface.mem_boundary.1 hxw').2]
    have hZ : ({x, y, w} : Finset α).powersetCard 2 \ boundary T = {{x, w}} := by
      rw [hpow]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hb⟩ => h.resolve_left (fun e' => hb (e' ▸ hxy)) |>.resolve_left
        fun e' => hb (e' ▸ hyw'), fun h => ⟨.inr (.inr h), h ▸ hxw'⟩⟩
    refine ⟨_, ht, ?_⟩
    obtain ⟨hD, hbd⟩ := hT.erase_of_isCurve ht (hZ ▸ ⟨by simp [hinner (p := x) (q := w) (by simp)
      (by simp) hxw hxw'], Finset.singleton_nonempty _, fun e he f hf => by
        rw [Finset.mem_singleton] at he hf
        subst he hf; exact .refl, fun z hz => by
        have hz' : z = x ∨ z = w := by simpa [vertices] using hz
        rw [if_pos]
        · rcases hz' with rfl | rfl <;> simp [Finset.filter_singleton]
        · rcases hz' with rfl | rfl
          exacts [hrim (by simp), hw]⟩)
      (hZ ▸ Finset.not_disjoint_iff.2 ⟨x, by simp [vertices], hrim (by simp)⟩)
    refine ⟨hD, ⟨_, hxy, by simp [Finset.insert_subset_iff]⟩, fun z hz _ => ?_, hbd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨_, hxy, by simp [Finset.insert_subset_iff], by simp⟩,
      ⟨_, hxy, by simp [Finset.insert_subset_iff], by simp⟩,
      ⟨_, hyw', by simp, by simp⟩]
  · have hxw' : ({x, w} : Finset α) ∉ boundary T := fun h => hw (mem_vertices.2 ⟨_, h, by simp⟩)
    have hyw' : ({y, w} : Finset α) ∉ boundary T := fun h => hw (mem_vertices.2 ⟨_, h, by simp⟩)
    have hZ : ({x, y, w} : Finset α).powersetCard 2 \ boundary T = {{y, w}, {x, w}} := by
      rw [hpow]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hb⟩ => h.resolve_left fun e' => hb (e' ▸ hxy), fun h => ⟨.inr h, by
        rcases h with rfl | rfl <;> assumption⟩⟩
    have hne : ({y, w} : Finset α) ≠ {x, w} := fun e => by
      have : y ∈ ({x, w} : Finset α) := e ▸ Finset.mem_insert_self _ _
      simp [hd.symm, hyw] at this
    refine ⟨_, ht, ?_⟩
    obtain ⟨hD, hbd⟩ := hT.erase_of_isCurve ht (hZ ▸ ⟨by
      simp [Finset.insert_subset_iff, hinner (p := y) (q := w) (by simp) (by simp) hyw hyw',
        hinner (p := x) (q := w) (by simp) (by simp) hxw hxw'], Finset.insert_nonempty _ _,
      fun e he f hf => .single ⟨he, hf, w, by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp⟩, fun z hz => by
        have hz' : z = x ∨ z = y ∨ z = w := by
          simp [vertices] at hz; tauto
        rcases hz' with rfl | rfl | rfl
        · rw [if_pos (hrim (by simp))]
          simp [Finset.filter_insert, Finset.filter_singleton, hd, hxw]
        · rw [if_pos (hrim (by simp))]
          simp [Finset.filter_insert, Finset.filter_singleton, hd.symm, hyw]
        · rw [if_neg hw]
          simp [Finset.filter_insert, Finset.filter_singleton, hne]⟩)
      (hZ ▸ Finset.not_disjoint_iff.2 ⟨x, by simp [vertices], hrim (by simp)⟩)
    refine ⟨hD, ⟨_, hxy, by simp [Finset.insert_subset_iff]⟩, fun z hz hzb => ?_, hbd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨_, hxy, by simp [Finset.insert_subset_iff], by simp⟩,
      ⟨_, hxy, by simp [Finset.insert_subset_iff], by simp⟩, absurd hzb hw]

end Canon.TriangleSurface

namespace LowDimensionalTopology.Tower

/-- The cone from `v` on a simplex is the simplex on it and `v`. -/
theorem convexJoin_convexHull (v : Space3) {e : Finset Space3} (he : e.Nonempty) :
    convexJoin ℝ {v} (convexHull ℝ (e : Set Space3)) =
      convexHull ℝ ((insert v e : Finset Space3) : Set Space3) := by
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 he)]

/-- The cones on sides of a triangle opposite to some corners go across the simplex to the triangle
and the other cones. -/
theorem exists_sideMove {v : Space3} {t Q : Finset Space3} (ht : t.card = 3) (hv : v ∉ t)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert v t) → Space3)) (hQ : Q.Nonempty)
    (hQt : Q ⊆ t) (𝒳 : Finset (Finset Space3))
    (hX : ∀ X ∈ 𝒳, ∀ x ∈ convexHull ℝ (X : Set Space3),
      x ∈ convexHull ℝ ((insert v t : Finset Space3) : Set Space3) →
      (∃ q ∈ Q, x ∈ convexJoin ℝ {v} (convexHull ℝ (t.erase q : Set Space3))) ∧
        (x ∈ convexHull ℝ (t : Set Space3) ∨
          ∃ q ∈ t \ Q, x ∈ convexJoin ℝ {v} (convexHull ℝ (t.erase q : Set Space3)))) :
    ∃ h : Space3 ≃ₜ Space3, HasPieces 9 h ∧ Bornology.IsBounded {x | h x ≠ x} ∧
      (∀ X ∈ 𝒳, EqOn h id (convexHull ℝ (X : Set Space3))) ∧
      h '' (⋃ q ∈ Q, convexJoin ℝ {v} (convexHull ℝ (t.erase q : Set Space3))) =
        convexHull ℝ (t : Set Space3) ∪
          ⋃ q ∈ t \ Q, convexJoin ℝ {v} (convexHull ℝ (t.erase q : Set Space3)) := by
  classical
  set s := insert v t with hs
  have hsc : Fintype.card s = Module.finrank ℝ Space3 + 1 := by
    simp [hs, Finset.card_insert_of_notMem hv, ht]
  let b : AffineBasis s ℝ Space3 :=
    ⟨(↑), hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 hsc⟩
  have hrange : range b = (s : Set Space3) := Subtype.range_coe
  -- the facets
  have hface : ∀ (i : s) x, x ∈ convexHull ℝ (s.erase (i : Space3) : Set Space3) ↔
      (∀ j, 0 ≤ b.coord j x) ∧ b.coord i x = 0 := fun i x => by
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have : x ∈ convexHull ℝ (range b) :=
          convexHull_mono (hrange ▸ Finset.coe_subset.2 (Finset.erase_subset _ _)) hx
        rwa [b.convexHull_eq_nonneg_coord] at this
      · have hlin : Convex ℝ (b.coord i ⁻¹' {0}) := (convex_singleton 0).affine_preimage _
        refine convexHull_min (fun y hy => ?_) hlin hx
        obtain ⟨hyi, hys⟩ := Finset.mem_erase.1 hy
        exact b.coord_apply_ne (i := i) (j := ⟨y, hys⟩) fun e => hyi (by rw [e])
    · rintro ⟨h0, hi⟩
      have hsum := b.sum_coord_apply_eq_one x
      rw [← b.linear_combination_coord_eq_self x, ← Finset.sum_erase (s := Finset.univ) (a := i)
        (f := fun j => b.coord j x • b j) (by rw [hi, zero_smul])]
      refine (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) ?_ fun j hj => subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_erase.2
          ⟨fun e => Finset.ne_of_mem_erase hj (Subtype.ext e), j.2⟩))
      rw [← hsum]
      exact Finset.sum_erase _ hi
  have hside : ∀ q ∈ t, ∀ x, x ∈ convexJoin ℝ {v} (convexHull ℝ (t.erase q : Set Space3)) ↔
      (∀ j, 0 ≤ b.coord j x) ∧ ∀ hq : q ∈ s, b.coord ⟨q, hq⟩ x = 0 := fun q hq x => by
    have hqs : q ∈ s := Finset.mem_insert_of_mem hq
    have hqv : q ≠ v := fun e => hv (e ▸ hq)
    rw [convexJoin_convexHull v (Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hq, ht]; norm_num)), ← Finset.erase_insert_of_ne hqv.symm,
      hface ⟨q, hqs⟩]
    exact and_congr_right fun _ => ⟨fun h _ => h, fun h => h hqs⟩
  have htop : ∀ x, x ∈ convexHull ℝ (t : Set Space3) ↔
      (∀ j, 0 ≤ b.coord j x) ∧ b.coord ⟨v, Finset.mem_insert_self v t⟩ x = 0 := fun x => by
    rw [← hface ⟨v, _⟩ x]
    exact Iff.of_eq (by simp only [hs, Finset.erase_insert hv])
  -- the move
  set Qs : Finset s := Finset.univ.filter fun i => (i : Space3) ∈ Q
  have hQs : Qs.Nonempty :=
    let ⟨q, hq⟩ := hQ
    ⟨⟨q, Finset.mem_insert_of_mem (hQt hq)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩
  have hvP : (⟨v, Finset.mem_insert_self v t⟩ : s) ∈ Qsᶜ := by
    simpa [Qs] using fun h => hv (hQt h)
  obtain ⟨h, hh, hbd, hfix, himg⟩ := exists_simplexMove b hQs ⟨_, hvP⟩ rfl 𝒳 fun X hXm x hx h0 => by
    obtain ⟨⟨q, hq, hxq⟩, hP⟩ := hX X hXm x hx (by
      rw [← hrange, b.convexHull_eq_nonneg_coord]; exact h0)
    refine ⟨⟨⟨q, Finset.mem_insert_of_mem (hQt hq)⟩, by simp [Qs, hq],
      ((hside q (hQt hq) x).1 hxq).2 _⟩, ?_⟩
    rcases hP with hP | ⟨p, hp, hxp⟩
    · exact ⟨_, hvP, ((htop x).1 hP).2⟩
    · obtain ⟨hpt, hpQ⟩ := Finset.mem_sdiff.1 hp
      exact ⟨⟨p, Finset.mem_insert_of_mem hpt⟩, by simp [Qs, hpQ], ((hside p hpt x).1 hxp).2 _⟩
  refine ⟨h, hh.mono ?_, hbd, hfix, ?_⟩
  · have h1 : Qs.card + Qsᶜ.card = 4 := by
      rw [Finset.card_add_card_compl, hsc]; simp
    have h2 : Qs.card ≤ 4 := by omega
    generalize Qs.card = a at h1 h2 ⊢
    generalize Qsᶜ.card = c at h1 ⊢
    interval_cases a <;> omega
  refine (congrArg _ ?_).trans (himg.trans ?_)
  · ext x
    simp only [mem_iUnion₂, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hx⟩
      obtain ⟨h0, hz⟩ := (hside q (hQt hq) x).1 hx
      exact ⟨h0, ⟨q, Finset.mem_insert_of_mem (hQt hq)⟩, by simp [Qs, hq], hz _⟩
    · rintro ⟨h0, ⟨q, hqs⟩, hq, hz⟩
      have hqQ : q ∈ Q := by simpa [Qs] using hq
      exact ⟨q, hqQ, (hside q (hQt hqQ) x).2 ⟨h0, fun _ => hz⟩⟩
  · ext x
    simp only [mem_union, mem_iUnion₂, mem_ofPred_eq]
    constructor
    · rintro ⟨h0, ⟨p, hps⟩, hp, hz⟩
      have hpQ : p ∉ Q := by simpa [Qs] using hp
      rcases Finset.mem_insert.1 hps with rfl | hpt
      · exact .inl ((htop x).2 ⟨h0, hz⟩)
      · exact .inr ⟨p, Finset.mem_sdiff.2 ⟨hpt, hpQ⟩, (hside p hpt x).2 ⟨h0, fun _ => hz⟩⟩
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact ⟨((htop x).1 hx).1, _, hvP, ((htop x).1 hx).2⟩
      · obtain ⟨hpt, hpQ⟩ := Finset.mem_sdiff.1 hp
        obtain ⟨h0, hz⟩ := (hside p hpt x).1 hx
        exact ⟨h0, ⟨p, Finset.mem_insert_of_mem hpt⟩, by simp [Qs, hpQ], hz _⟩

/-- The sides of a triangle are named by the opposite corners. -/
theorem exists_eq_erase {α : Type*} [DecidableEq α] {t e : Finset α} (ht : t.card = 3)
    (he : e.card = 2) (het : e ⊆ t) : ∃ q ∈ t, t.erase q = e := by
  obtain ⟨q, hqt, hqe⟩ := Finset.exists_mem_notMem_of_card_lt_card (he.trans_lt (by omega) :
    e.card < t.card)
  exact ⟨q, hqt, (Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨het, hqe⟩) (by
    rw [Finset.card_erase_of_mem hqt, ht, he])).symm⟩


/-- **The cone on the rim moves onto the disc.**  The disc is seen from `v` without overlaps; the
given polytopes meet the cone on it only in its rim. -/
theorem exists_coneMove {v : Space3} {T : Finset (Finset Space3)} (hT : IsDisc T)
    (hind : ∀ t ∈ T, v ∉ t ∧ AffineIndependent ℝ ((↑) : ↥(insert v t) → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hsee : ∀ y ∈ ⋃ t ∈ T, convexHull ℝ (t : Set Space3),
      ∀ y' ∈ ⋃ t ∈ T, convexHull ℝ (t : Set Space3), ∀ x, x ≠ v → x ∈ segment ℝ v y →
        x ∈ segment ℝ v y' → y = y')
    (𝒳 : Finset (Finset Space3))
    (hX : ∀ X ∈ 𝒳, ∀ x ∈ convexHull ℝ (X : Set Space3),
      x ∈ convexJoin ℝ {v} (⋃ t ∈ T, convexHull ℝ (t : Set Space3)) →
        x ∈ ⋃ e ∈ boundary T, convexHull ℝ (e : Set Space3)) :
    ∃ h : Space3 ≃ₜ Space3, HasPieces (9 ^ T.card) h ∧ Bornology.IsBounded {x | h x ≠ x} ∧
      (∀ X ∈ 𝒳, EqOn h id (convexHull ℝ (X : Set Space3))) ∧
      h '' convexJoin ℝ {v} (⋃ e ∈ boundary T, convexHull ℝ (e : Set Space3)) =
        ⋃ t ∈ T, convexHull ℝ (t : Set Space3) := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T 𝒳 with
  | _ n ih =>
  subst hn
  set F : Finset Space3 → Set Space3 := fun e => convexJoin ℝ {v} (convexHull ℝ (e : Set Space3))
    with hF
  have hjoin : ∀ s : Finset (Finset Space3),
      convexJoin ℝ {v} (⋃ e ∈ s, convexHull ℝ (e : Set Space3)) = ⋃ e ∈ s, F e := fun s => by
    simp [hF]
  have hmem : ∀ {t}, t ∈ T → ∀ {y}, y ∈ convexHull ℝ (t : Set Space3) →
      y ∈ ⋃ t ∈ T, convexHull ℝ (t : Set Space3) := fun ht y hy => mem_biUnion ht hy
  -- a point of a triangle and of the cone on another is a shared point
  have hshare : ∀ {t s}, t ∈ T → s ∈ T → ∀ {x}, x ∈ F s → x ∈ convexHull ℝ (t : Set Space3) →
      x ∈ convexHull ℝ ((t : Set Space3) ∩ s) := fun {t s} ht hs {x} hxs hxt => by
    obtain ⟨a, hav, y, hy, hxy⟩ := mem_convexJoin.1 hxs
    rw [mem_singleton_iff.1 hav] at hxy
    have hxv : x ≠ v := fun e => by
      obtain ⟨hvt, hi⟩ := hind t ht
      have := (hi.convexHull_inter (t₁ := {v}) (t₂ := t) (by simp)
        (Finset.subset_insert v t)).symm.subset ⟨by simp, e ▸ hxt⟩
      simp [hvt] at this
    obtain rfl := hsee _ (hmem hs hy) _ (hmem ht hxt) x hxv hxy (right_mem_segment ℝ v x)
    exact hint t ht s hs ⟨hxt, hy⟩
  by_cases hone : T.card = 1
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hone
    obtain ⟨ht3, hvt, hti⟩ : t.card = 3 ∧ v ∉ t ∧ _ :=
      ⟨hT.card_eq t (Finset.mem_singleton_self t), hind t (Finset.mem_singleton_self t)⟩
    have hbd : boundary ({t} : Finset (Finset Space3)) = t.powersetCard 2 := by
      ext e
      simp only [boundary, edges, degree, Finset.singleton_biUnion, Finset.mem_filter,
        Finset.mem_powersetCard]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [Finset.filter_singleton, if_pos h.1]; rfl⟩⟩
    obtain ⟨h, hh, hb, hfix, himg⟩ := exists_sideMove ht3 hvt hti
      (Finset.card_pos.1 (by omega)) subset_rfl 𝒳 fun X hXm x hx hxt => by
        have hxF : x ∈ F t := by
          simp only [hF]; rw [convexJoin_convexHull v (Finset.card_pos.1 (by omega))]; exact hxt
        have := hX X hXm x hx (by simpa [hF] using hxF)
        rw [hbd] at this
        obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 this
        obtain ⟨het, hec⟩ := Finset.mem_powersetCard.1 he
        obtain ⟨q, hq, rfl⟩ := exists_eq_erase ht3 hec het
        exact ⟨⟨q, hq, subset_convexJoin_right (singleton_nonempty v) hxe⟩,
          .inl (convexHull_mono (Finset.coe_subset.2 het) hxe)⟩
    refine ⟨h, by simpa using hh, hb, hfix, ?_⟩
    rw [hjoin, hbd]
    rw [Finset.sdiff_self] at himg
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] at himg
    rw [Finset.set_biUnion_singleton, ← himg]
    refine congrArg _ ?_
    ext x
    simp only [mem_iUnion₂, Finset.mem_powersetCard]
    constructor
    · rintro ⟨e, ⟨het, hec⟩, hx⟩
      obtain ⟨q, hq, rfl⟩ := exists_eq_erase ht3 hec het
      exact ⟨q, hq, hx⟩
    · rintro ⟨q, hq, hx⟩
      exact ⟨_, ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hq, ht3]⟩, hx⟩
  obtain ⟨t, ht, hD, ⟨e₀, he₀, he₀t⟩, hcorner, hbd⟩ := hT.exists_free_erase hone
  obtain ⟨hvt, hti⟩ := hind t ht
  have ht3 := hT.card_eq t ht
  -- where the triangle meets the others
  have hinner : ∀ {s z}, s ∈ T → s ≠ t → z ∈ s → z ∈ t →
      ∃ e, e.card = 2 ∧ e ⊆ t ∧ e ∉ boundary T ∧ z ∈ e := fun {s z} hs hst hzs hzt => by
    have key : ∀ u, Relation.ReflTransGen (Adj T (z ∈ ·)) t u →
        u = t ∨ ∃ e, e.card = 2 ∧ e ⊆ t ∧ e ∉ boundary T ∧ z ∈ e := fun u h => by
      induction h with
      | refl => exact .inl rfl
      | @tail y u _ hyu ih =>
        rcases ih with rfl | ih
        · obtain ⟨-, hu, e, he, hze, het, heu⟩ := hyu
          by_cases hut : u = y
          · exact .inl hut
          refine .inr ⟨e, (mem_edges.1 he).1, het, fun hb => hut ?_, hze⟩
          exact Finset.card_le_one.1 (Canon.TriangleSurface.mem_boundary.1 hb).2.le _
            (Finset.mem_filter.2 ⟨hu, heu⟩) _ (Finset.mem_filter.2 ⟨ht, het⟩)
        · exact .inr ih
    exact (key s (hT.star_connected z t ht hzt s hs hzs)).resolve_left hst
  have hmeet : ∀ {s}, s ∈ T → s ≠ t → ∀ {x}, x ∈ convexHull ℝ ((t : Set Space3) ∩ s) →
      ∃ e, e.card = 2 ∧ e ⊆ t ∧ e ∉ boundary T ∧ x ∈ convexHull ℝ (e : Set Space3) := by
    intro s hs hst x hx
    rw [← Finset.coe_inter] at hx
    have hlt : (t ∩ s).card ≤ 2 := by
      by_contra h
      have h1 : t ∩ s = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact hst (Finset.eq_of_subset_of_card_le (h1 ▸ Finset.inter_subset_right)
        (by rw [hT.card_eq s hs, ht3])).symm
    obtain ⟨z, hz⟩ : (t ∩ s).Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.1 h] at hx
    obtain ⟨hzt, hzs⟩ := Finset.mem_inter.1 hz
    rcases hlt.lt_or_eq with hlt | h2
    · obtain ⟨e, he, het, heb, hze⟩ := hinner hs hst hzs hzt
      rw [show t ∩ s = {z} from Finset.eq_singleton_iff_unique_mem.2
        ⟨hz, fun y hy => Finset.card_le_one.1 (by omega) y hy z hz⟩] at hx
      exact ⟨e, he, het, heb, convexHull_mono (by simpa using hze) hx⟩
    · refine ⟨t ∩ s, h2, Finset.inter_subset_left, fun hb => hst ?_, hx⟩
      exact Finset.card_le_one.1 (Canon.TriangleSurface.mem_boundary.1 hb).2.le _
        (Finset.mem_filter.2 ⟨hs, Finset.inter_subset_right⟩) _
        (Finset.mem_filter.2 ⟨ht, Finset.inter_subset_left⟩)
  have houter : ∀ {e}, e ∈ boundary T → ∀ {x}, x ∈ convexHull ℝ (e : Set Space3) →
      x ∈ convexHull ℝ (t : Set Space3) →
      ∃ f ∈ boundary T, f ⊆ t ∧ x ∈ convexHull ℝ (f : Set Space3) := by
    intro e he x hxe hxt
    by_cases het : e ⊆ t
    · exact ⟨e, he, het, hxe⟩
    obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he)
    have hx := hint t ht s hs ⟨hxt, convexHull_mono (Finset.coe_subset.2 hes) hxe⟩
    rw [← Finset.coe_inter] at hx
    have hsi : AffineIndependent ℝ ((↑) : s → Space3) :=
      (hind s hs).2.mono (Finset.coe_subset.2 (Finset.subset_insert v s))
    have hx' := (hsi.convexHull_inter Finset.inter_subset_right hes).symm.subset ⟨hx, hxe⟩
    rw [← Finset.coe_inter] at hx'
    have hlt : (t ∩ s ∩ e).card ≤ 1 := by
      by_contra h
      have h1 : t ∩ s ∩ e = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact het (h1 ▸ Finset.inter_subset_left.trans Finset.inter_subset_left)
    obtain ⟨z, hz⟩ : (t ∩ s ∩ e).Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.1 h] at hx'
    simp only [Finset.mem_inter] at hz
    obtain ⟨f, hf, hft, hzf⟩ := hcorner z hz.1.1 (mem_vertices.2 ⟨e, he, hz.2⟩)
    rw [show t ∩ s ∩ e = {z} from Finset.eq_singleton_iff_unique_mem.2
      ⟨by simp [hz], fun y hy => Finset.card_le_one.1 hlt y hy z (by simp [hz])⟩] at hx'
    exact ⟨f, hf, hft, convexHull_mono (by simpa using hzf) hx'⟩
  -- first across the simplex on the triangle
  set Q := t.filter fun q => t.erase q ∈ boundary T
  have hQmem : ∀ {e}, e ∈ boundary T → e ⊆ t → ∃ q ∈ Q, t.erase q = e := fun {e} he het => by
    obtain ⟨q, hq, rfl⟩ := exists_eq_erase ht3 (mem_edges.1 (boundary_subset_edges he)).1 het
    exact ⟨q, Finset.mem_filter.2 ⟨hq, he⟩, rfl⟩
  have hQne : Q.Nonempty := let ⟨q, hq, _⟩ := hQmem he₀ he₀t; ⟨q, hq⟩
  set old := ((boundary T).filter fun e => ¬ e ⊆ t).image fun e => insert v e
  obtain ⟨h₁, hh₁, hb₁, hfix₁, himg₁⟩ := exists_sideMove ht3 hvt hti hQne
    (Finset.filter_subset _ _) (𝒳 ∪ old) fun X hXm x hx hxt => by
      have hxF : x ∈ F t := by
        simp only [hF]; rw [convexJoin_convexHull v (Finset.card_pos.1 (by omega))]; exact hxt
      rcases Finset.mem_union.1 hXm with hXm | hXm
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hX X hXm x hx (by
          rw [hjoin]; exact mem_biUnion ht hxF))
        obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he)
        have hxs : x ∈ convexHull ℝ (s : Set Space3) :=
          convexHull_mono (Finset.coe_subset.2 hes) hxe
        have hxt' : x ∈ convexHull ℝ (t : Set Space3) := by
          rw [hF] at hxF
          exact convexHull_mono inter_subset_right (hshare hs ht hxF hxs)
        obtain ⟨f, hf, hft, hxf⟩ := houter he hxe hxt'
        obtain ⟨q, hq, rfl⟩ := hQmem hf hft
        exact ⟨⟨q, hq, subset_convexJoin_right (singleton_nonempty v) hxf⟩, .inl hxt'⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hXm
        obtain ⟨he, het⟩ := Finset.mem_filter.1 he
        obtain ⟨he2, s, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he)
        rw [← convexJoin_convexHull v (Finset.card_pos.1 (by omega)), mem_convexJoin] at hx
        obtain ⟨a, hav, y, hy, hxy⟩ := hx
        rw [mem_singleton_iff.1 hav] at hxy
        obtain ⟨a', hav', y', hy', hxy'⟩ := mem_convexJoin.1 hxF
        rw [mem_singleton_iff.1 hav'] at hxy'
        have hst : s ≠ t := fun h => het (h ▸ hes)
        by_cases hxv : x = v
        · subst hxv
          obtain ⟨q, hq⟩ := hQne
          obtain ⟨z, hz⟩ : (t.erase q).Nonempty := Finset.card_pos.1 (by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hq).1]; omega)
          refine ⟨⟨q, hq, mem_convexJoin.2 ⟨x, rfl, z, subset_convexHull ℝ _ hz,
            left_mem_segment ℝ x z⟩⟩, .inr ?_⟩
          obtain ⟨u, hu, hut⟩ := Finset.exists_mem_ne (by
            have := Finset.card_pos.2 hD.connected.1
            rw [Finset.card_erase_of_mem ht] at this
            omega : 1 < T.card) t
          obtain ⟨p, hp, hpb⟩ : ∃ p ∈ t, t.erase p ∉ boundary T := by
            by_contra hall
            push Not at hall
            exact hut (Finset.mem_singleton.1 (hT.connected.eq_singleton ht (fun f hft hf => by
              obtain ⟨p, hp, rfl⟩ := exists_eq_erase ht3 hf hft
              exact (Canon.TriangleSurface.mem_boundary.1 (hall p hp)).2) ▸ hu))
          obtain ⟨z, hz⟩ : (t.erase p).Nonempty :=
            Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hp]; omega)
          exact ⟨p, Finset.mem_sdiff.2 ⟨hp, fun h => hpb (Finset.mem_filter.1 h).2⟩,
            mem_convexJoin.2 ⟨x, rfl, z, subset_convexHull ℝ _ hz, left_mem_segment ℝ x z⟩⟩
        have hys := convexHull_mono (Finset.coe_subset.2 hes) hy
        obtain rfl := hsee _ (hmem hs hys) _ (hmem ht hy') x hxv hxy hxy'
        obtain ⟨f, hf, hft, hyf⟩ := houter he hy hy'
        obtain ⟨q, hq, rfl⟩ := hQmem hf hft
        obtain ⟨g, hg, hgt, hgb, hyg⟩ := hmeet hs hst (hint t ht s hs ⟨hy', hys⟩)
        obtain ⟨p, hp, rfl⟩ := exists_eq_erase ht3 hg hgt
        exact ⟨⟨q, hq, mem_convexJoin.2 ⟨v, rfl, y, hyf, hxy⟩⟩,
          .inr ⟨p, Finset.mem_sdiff.2 ⟨hp, fun h => hgb (Finset.mem_filter.1 h).2⟩,
            mem_convexJoin.2 ⟨v, rfl, y, hyg, hxy⟩⟩⟩
  -- then over the smaller disc
  have hsubT : ∀ s ∈ T.erase t, s ∈ T := fun s => Finset.mem_of_mem_erase
  have hU : ∀ {y}, y ∈ ⋃ s ∈ T.erase t, convexHull ℝ (s : Set Space3) →
      y ∈ ⋃ s ∈ T, convexHull ℝ (s : Set Space3) :=
    fun hy => let ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy; hmem (hsubT s hs) hys
  obtain ⟨h₂, hh₂, hb₂, hfix₂, himg₂⟩ := ih _ (Finset.card_erase_lt_of_mem ht) hD
    (fun s hs => hind s (hsubT s hs)) (fun s hs u hu => hint s (hsubT s hs) u (hsubT u hu))
    (fun y hy y' hy' => hsee y (hU hy) y' (hU hy')) (insert t 𝒳) (fun X hXm x hx hxc => by
      rw [hjoin] at hxc
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxc
      obtain ⟨hst, hsT⟩ := Finset.mem_erase.1 hs
      have fin : x ∈ convexHull ℝ (t : Set Space3) →
          x ∈ ⋃ e ∈ boundary (T.erase t), convexHull ℝ (e : Set Space3) := fun hxt => by
        obtain ⟨g, hg, hgt, hgb, hxg⟩ := hmeet hsT hst (hshare ht hsT hxs hxt)
        exact mem_biUnion ((hbd g).2 (.inr ⟨hg, hgt, hgb⟩)) hxg
      rcases Finset.mem_insert.1 hXm with rfl | hXm
      · exact fin hx
      obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hX X hXm x hx (by
        rw [hjoin]; exact mem_biUnion hsT hxs))
      by_cases het : e ⊆ t
      · exact fin (convexHull_mono (Finset.coe_subset.2 het) hxe)
      · exact mem_biUnion ((hbd e).2 (.inl ⟨he, het⟩)) hxe) rfl
  refine ⟨h₁.trans h₂, ?_, ?_, fun X hXm x hx => ?_, ?_⟩
  · refine (HasPieces.comp hh₂ hh₁).mono ?_
    rw [Finset.card_erase_of_mem ht, ← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 ⟨t, ht⟩)]
  · refine (hb₁.union hb₂).subset fun x hx => ?_
    by_cases h : h₁ x = x
    · exact .inr fun h' => hx (by simp [h, h'])
    · exact .inl h
  · show h₂ (h₁ x) = x
    rw [hfix₁ X (Finset.mem_union_left _ hXm) hx]
    exact hfix₂ X (Finset.mem_insert_of_mem hXm) hx
  show (h₂ ∘ h₁) '' _ = _
  rw [image_comp, hjoin]
  have hsplit : ⋃ e ∈ boundary T, F e =
      (⋃ q ∈ Q, F (t.erase q)) ∪ ⋃ X ∈ old, convexHull ℝ (X : Set Space3) := by
    ext x
    simp only [old, mem_union, mem_iUnion₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, he, hx⟩
      by_cases het : e ⊆ t
      · obtain ⟨q, hq, rfl⟩ := hQmem he het
        exact .inl ⟨q, hq, hx⟩
      · refine .inr ⟨_, ⟨e, ⟨he, het⟩, rfl⟩, ?_⟩
        rwa [← convexJoin_convexHull v (Finset.card_pos.1 (by
          rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num))]
    · rintro (⟨q, hq, hx⟩ | ⟨_, ⟨e, ⟨he, -⟩, rfl⟩, hx⟩)
      · exact ⟨_, (Finset.mem_filter.1 hq).2, hx⟩
      · refine ⟨e, he, ?_⟩
        simp only [hF]; rwa [convexJoin_convexHull v (Finset.card_pos.1 (by
          rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num))]
  have hnew : (⋃ q ∈ t \ Q, F (t.erase q)) ∪ ⋃ X ∈ old, convexHull ℝ (X : Set Space3) =
      ⋃ e ∈ boundary (T.erase t), F e := by
    ext x
    simp only [old, mem_union, mem_iUnion₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨q, hq, hx⟩ | ⟨_, ⟨e, ⟨he, het⟩, rfl⟩, hx⟩)
      · obtain ⟨hqt, hqQ⟩ := Finset.mem_sdiff.1 hq
        exact ⟨_, (hbd _).2 (.inr ⟨by rw [Finset.card_erase_of_mem hqt, ht3],
          Finset.erase_subset _ _, fun h => hqQ (Finset.mem_filter.2 ⟨hqt, h⟩)⟩), hx⟩
      · refine ⟨e, (hbd e).2 (.inl ⟨he, het⟩), ?_⟩
        simp only [hF]; rwa [convexJoin_convexHull v (Finset.card_pos.1 (by
          rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num))]
    · rintro ⟨e, he, hx⟩
      rcases (hbd e).1 he with ⟨he, het⟩ | ⟨he2, het, heb⟩
      · refine .inr ⟨_, ⟨e, ⟨he, het⟩, rfl⟩, ?_⟩
        rwa [← convexJoin_convexHull v (Finset.card_pos.1 (by
          rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num))]
      · obtain ⟨q, hq, rfl⟩ := exists_eq_erase ht3 he2 het
        exact .inl ⟨q, Finset.mem_sdiff.2 ⟨hq, fun h => heb (Finset.mem_filter.1 h).2⟩, hx⟩
  have hold : h₁ '' (⋃ X ∈ old, convexHull ℝ (X : Set Space3)) =
      ⋃ X ∈ old, convexHull ℝ (X : Set Space3) :=
    (image_congr fun x hx => by
      obtain ⟨X, hXo, hxX⟩ := mem_iUnion₂.1 hx
      exact hfix₁ X (Finset.mem_union_right _ hXo) hxX).trans (image_id _)
  rw [hsplit, image_union, hold, himg₁, union_assoc, hnew, image_union, ← hjoin, himg₂,
    (image_congr fun x hx => hfix₂ t (Finset.mem_insert_self t 𝒳) hx).trans (image_id _)]
  rw [← Finset.set_biUnion_insert t (T.erase t)
    fun s : Finset Space3 => convexHull ℝ (s : Set Space3),
    Finset.insert_erase ht]

end LowDimensionalTopology.Tower
