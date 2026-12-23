/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearCofaces

/-!
# Cofaces and points along isomorphisms

An isomorphism of complexes keeps the property that the simplices of codimension one in their
strata have two cofaces with opposite signs, and it carries the strata of dimension zero point
by point with their signs.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.exists_cofaces`: where a simplex of codimension one goes;
* `DefectTQFT.StratifiedComplex.IsClosedFacets.of_iso`;
* `DefectTQFT.StratifiedComplex.Iso.exists_point_map`: the strata of dimension zero.
-/

open Finset Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- An isomorphism is linear on the simplices of a subdivision of its source. -/
theorem Iso.exists_linearCharts (e : Iso P Q) :
    ∃ (R : StratifiedComplex L c) (g g' : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ P.Space),
      IsLinearChart R P g C ∧ IsLinearChart R Q g' (C.trans e.toHomeomorph) := by
  classical
  choose U hU A hA using e.isPL
  obtain ⟨K, -, hK⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  obtain ⟨R, g, C, hC, hlab, hmem, hpiece, htop⟩ := exists_linear_subdivision P
    (fun z => (e.toHomeomorph z).1) (continuous_subtype_val.comp e.toHomeomorph.continuous)
    Q.vertexFinset (fun z k hk => (e.toHomeomorph z).2.2.1 k hk) (K.biUnion A) fun z => by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hK (Set.mem_univ z))
      obtain ⟨a, ha, hza⟩ := hA x z hzx
      exact ⟨a, mem_biUnion.2 ⟨x, hx, ha⟩, hza⟩
  let g' : ℕ → ℕ → ℝ := fun i =>
    if hi : g i ∈ P.points then (e.toHomeomorph ⟨g i, hi⟩).1 else 0
  have hg' : ∀ i (z : P.Space), z.1 = g i → (e.toHomeomorph z).1 = g' i := fun i z hz => by
    simp only [g', dif_pos (hz ▸ z.2 : g i ∈ P.points)]
    exact congrArg (fun y => (e.toHomeomorph y).1) (Subtype.ext hz)
  have heval : ∀ z, (e.toHomeomorph (C z)).1 = evalAt R g' z := fun z => by
    rw [evalAt_eq_sum R g' z (subset_vertexFinset z.2.2.2.1) subset_rfl]
    exact hpiece _ z.2.2.2.1 z subset_rfl g' fun i _ y hy => hg' i y hy
  refine ⟨R, g, g', C, ⟨hC, hlab, fun s t k hs ht hsT htT hsupp _ => ?_⟩,
    ⟨heval, fun z => (e.labelAt_eq _).trans (hlab z), fun s t k hs ht hsT htT hsupp hne => ?_⟩⟩
  · obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
    obtain rfl : V = t := eq_of_subset_of_card_le (fun l hl => by
      by_contra hlt
      obtain ⟨j, hj⟩ := hVne l hl
      exact hj (hsupp j l hlt)) (by omega)
    exact hsgn
  · obtain ⟨V, hV, hVT, hVsupp, -, hsgn⟩ := htop s k hs hsT
    have hgs : ∀ j, g (s.orderEmbOfFin hs j) ∈ P.points := fun j =>
      hmem _ (mem_vertices_of_mem hsT.mem_faces (orderEmbOfFin_mem s hs j))
    have he : ∀ j, (e.toHomeomorph ⟨_, hgs j⟩).1 = g' (s.orderEmbOfFin hs j) := fun j =>
      hg' _ _ rfl
    have key := e.orientation_eq V t k hV ht (fun j => ⟨_, hgs j⟩) hVT htT
      (fun j l hl => by_contra fun hlV => (mem_support.1 hl).2 (hVsupp j l hlV))
      (fun j l hl => by_contra fun hlt =>
        (mem_support.1 hl).2 (by rw [he]; exact hsupp j l hlt)) ?_ ?_ ?_
    · rw [show (fun a => (e.toHomeomorph ⟨_, hgs a⟩).1) = fun a => g' (s.orderEmbOfFin hs a) from
        funext he] at key
      simp only at key
      rcases Int.units_eq_one_or (R.orient s) with e1 | e1 <;>
        rcases Int.units_eq_one_or (P.orient V) with e2 | e2 <;>
        rcases Int.units_eq_one_or (Q.orient t) with e3 | e3 <;>
        simp only [e1, e2, e3] at key hsgn ⊢ <;> push_cast at key hsgn ⊢ <;> nlinarith
    · intro w hw
      let z : ℕ → ℝ := fun i => ∑ j, if s.orderEmbOfFin hs j = i then w j else 0
      have hzj : ∀ j, z (s.orderEmbOfFin hs j) = w j := fun j => by
        simp [z, (s.orderEmbOfFin hs).injective.eq_iff]
      have hsum : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (v : ℕ → W),
          ∑ i ∈ s, z i • v i = ∑ j, w j • v (s.orderEmbOfFin hs j) := fun v => by
        conv_lhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
        exact sum_congr rfl fun j _ => by rw [RelEmbedding.coe_toEmbedding, hzj]
      have hzout : ∀ i ∉ s, z i = 0 := fun i hi => sum_eq_zero fun j _ =>
        if_neg fun h : s.orderEmbOfFin hs j = i => hi (by rw [← h]; exact orderEmbOfFin_mem s hs j)
      have hz : z ∈ R.points := mem_points_of_mem_faces hsT.mem_faces
        (fun i => sum_nonneg fun j _ => by split_ifs; exacts [hw.1 j, le_rfl]) hzout
        (by simpa [hw.2] using hsum fun _ => (1 : ℝ))
      have hzs : R.support z ⊆ s := fun i hi =>
        by_contra fun h => (mem_support.1 hi).2 (hzout i h)
      refine ⟨C ⟨z, hz⟩, ?_, ?_⟩
      · rw [hC, evalAt_eq_sum R g _ (subset_vertexFinset hsT.mem_faces) hzs]
        exact hsum g
      · rw [heval, evalAt_eq_sum R g' _ (subset_vertexFinset hsT.mem_faces) hzs]
        simp only [he]
        exact hsum g'
    · intro h0
      simp [h0] at hsgn
    · simp only [he]
      exact hne

/-- The simplex into which a simplex of codimension one goes is either top in the stratum, and
then there are two cofaces, or has the same cofaces. -/
theorem Iso.exists_cofaces (e : Iso P Q) {f : Finset ℕ} {x : Σ i, L i}
    (hf : P.label f = some x) (hfc : f.card + c = x.1) :
    ∃ a : P.Space, P.support a.1 = f ∧
      (Q.IsTop (Q.support (e.toHomeomorph a).1) ∧ P.HasTwoCofaces f ∨
        (Q.support (e.toHomeomorph a).1).card = f.card ∧
          SameCofaces P f Q (Q.support (e.toHomeomorph a).1)) := by
  obtain ⟨R, g, g', C, HP, HQ⟩ := e.exists_linearCharts
  obtain ⟨r, hr, hrc, hrf⟩ := HP.exists_imageSimplex_eq hf
  have hrF : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  obtain ⟨z, hz⟩ := exists_support_eq hrF
  have ht : Q.support (e.toHomeomorph (C z)).1 = imageSimplex Q g' r := by
    rw [← hz, ← HQ.support_apply]; rfl
  have hP : SameCofaces R r P f := hrf ▸ HP.sameCofaces hr (hrc ▸ hfc) (by rw [hrf, hrc])
  refine ⟨C z, by rw [HP.support_apply, hz, hrf], ?_⟩
  rw [ht]
  have hle := HQ.card_le_imageSimplex hrF
  have hQ := HQ.label_imageSimplex hr
  have hge := Q.card_le hQ
  rcases hle.eq_or_lt with heq | hlt
  · exact .inr ⟨heq.symm.trans hrc, hP.symm.trans (HQ.sameCofaces hr (hrc ▸ hfc) heq.symm)⟩
  · exact .inl ⟨⟨x, hQ, by omega⟩,
      hP.symm.hasTwoCofaces (HQ.hasTwoCofaces hr (hrc ▸ hfc) (by omega))⟩

/-- Having two cofaces everywhere is invariant under isomorphism. -/
theorem IsClosedFacets.of_iso (hQ : Q.IsClosedFacets) (e : Iso P Q) : P.IsClosedFacets := by
  intro f x hf hfc
  obtain ⟨a, ha, ⟨-, h⟩ | ⟨hcard, h⟩⟩ := e.exists_cofaces hf hfc
  · exact h
  · have he := e.labelAt_eq a
    rw [labelAt, labelAt, ha, hf] at he
    exact h.hasTwoCofaces (hQ _ x he (by omega))

/-- The stratum of `x`, of dimension zero, is one point. -/
def HasOnePoint (K : StratifiedComplex L c) (x : Σ i, L i) : Prop :=
  ∃ a, ∀ b, K.label {b} = some x ↔ b = a

/-- The stratum of `x`, of dimension zero, is two points with opposite signs. -/
def HasTwoPoints (K : StratifiedComplex L c) (x : Σ i, L i) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ d, K.label {d} = some x ↔ d = a ∨ d = b) ∧ K.orient {b} = -K.orient {a}

/-- The points of a stratum of dimension zero correspond with their signs. -/
theorem Iso.exists_point_map (e : Iso P Q) {x : Σ i, L i} (hx : (x.1 : ℕ) = c) :
    ∃ φ : ℕ → ℕ, (∀ a, P.label {a} = some x → Q.label {φ a} = some x) ∧
      (∀ a a', P.label {a} = some x → P.label {a'} = some x → φ a = φ a' → a = a') ∧
      (∀ b, Q.label {b} = some x → ∃ a, P.label {a} = some x ∧ φ a = b) ∧
      ∀ a, P.label {a} = some x → Q.orient {φ a} = P.orient {a} := by
  classical
  have hsingle : ∀ {S : StratifiedComplex L c} (y : S.Space), S.labelAt y = some x →
      ∃ b, S.support y.1 = {b} ∧ y.1 = Pi.single b 1 := fun {S} y hy => by
    have h1 := S.card_le hy
    obtain ⟨b, hb⟩ := card_eq_one.1 (show (S.support y.1).card = 1 by
      have := (nonempty_of_mem_faces y.2.2.2.1).card_pos
      omega)
    refine ⟨b, hb, funext fun l => ?_⟩
    rcases eq_or_ne l b with rfl | hl
    · simpa using sum_eq_one S y (s := {l}) (hb ▸ filter_subset _ _) hb.le
    · rw [Pi.single_eq_of_ne hl]
      exact eq_zero_of_support_subset y hb.le (by simpa using hl)
  have hpt : ∀ {S : StratifiedComplex L c} {b : ℕ}, S.label {b} = some x →
      ∃ y : S.Space, y.1 = Pi.single b 1 ∧ S.support y.1 = {b} ∧ S.labelAt y = some x :=
    fun {S b} hb => by
    obtain ⟨y, hy⟩ := exists_support_eq (P := S) (s := {b}) (by rw [mem_faces, hb]; rfl)
    have hy' : S.labelAt y = some x := by rw [labelAt, hy, hb]
    obtain ⟨b', hb', hyb'⟩ := hsingle y hy'
    rw [hy, singleton_inj] at hb'
    exact ⟨y, hb' ▸ hyb', hy, hy'⟩
  have hmap : ∀ a, P.label {a} = some x → ∃ b, Q.label {b} = some x ∧
      (∀ y : P.Space, y.1 = Pi.single a 1 → (e.toHomeomorph y).1 = Pi.single b 1) ∧
        Q.orient {b} = P.orient {a} := fun a ha => by
    obtain ⟨y, hy1, hy2, hy3⟩ := hpt ha
    have hey : Q.labelAt (e.toHomeomorph y) = some x := (e.labelAt_eq y).trans hy3
    obtain ⟨b, hb, hyb⟩ := hsingle (e.toHomeomorph y) hey
    rw [labelAt, hb] at hey
    refine ⟨b, hey, fun y' hy' => Subtype.ext (hy'.trans hy1.symm) ▸ hyb, ?_⟩
    have hd : ∀ (v : ℕ) (p : Fin 1 → ℕ → ℝ), (∀ i, p i = Pi.single v 1) →
        frameDet {v} (card_singleton v) p = 1 := fun v p hp => by
      simp [frameDet, hp]
    have key := e.orientation_eq {a} {b} 1 (card_singleton a) (card_singleton b) (fun _ => y)
      ⟨x, ha, by simp [hx, add_comm]⟩ ⟨x, hey, by simp [hx, add_comm]⟩ (fun _ => hy2.le)
      (fun _ => hb.le) (fun w hw => by
        have hw1 : w 0 = 1 := by simpa using hw.2
        exact ⟨y, by simp [hw1], by simp [hw1]⟩)
      (by rw [hd a _ fun _ => hy1]; exact one_ne_zero)
      (by rw [hd b _ fun _ => hyb]; exact one_ne_zero)
    rw [hd a _ fun _ => hy1, hd b _ fun _ => hyb] at key
    rcases Int.units_eq_one_or (P.orient {a}) with e1 | e1 <;>
      rcases Int.units_eq_one_or (Q.orient {b}) with e2 | e2 <;>
      simp_all <;> linarith
  choose! φ hφ hey hor using hmap
  refine ⟨φ, hφ, fun a a' ha ha' h => ?_, fun b hb => ?_, hor⟩
  · obtain ⟨y, hy, -⟩ := hpt ha
    obtain ⟨y', hy', -⟩ := hpt ha'
    have e1 : e.toHomeomorph y = e.toHomeomorph y' :=
      Subtype.ext (by rw [hey a ha y hy, hey a' ha' y' hy', h])
    have e2 := congrArg Subtype.val (e.toHomeomorph.injective e1)
    rw [hy, hy'] at e2
    simpa [Pi.single_apply] using congrFun e2 a
  · obtain ⟨z, hz1, -, hz3⟩ := hpt hb
    obtain ⟨a, ha, hza⟩ := hsingle (e.toHomeomorph.symm z) (by
      rw [← e.labelAt_eq, e.toHomeomorph.apply_symm_apply, hz3])
    have hla : P.label {a} = some x := by
      rw [← ha]
      change P.labelAt (e.toHomeomorph.symm z) = _
      rw [← e.labelAt_eq, e.toHomeomorph.apply_symm_apply, hz3]
    refine ⟨a, hla, ?_⟩
    have e2 := hey a hla _ hza
    rw [e.toHomeomorph.apply_symm_apply, hz1] at e2
    simpa [Pi.single_apply, eq_comm] using congrFun e2 (φ a)

/-- Two points with opposite signs go to two points with opposite signs. -/
theorem HasTwoPoints.of_iso {x : Σ i, L i} (hQ : Q.HasTwoPoints x) (e : Iso P Q)
    (hx : (x.1 : ℕ) = c) : P.HasTwoPoints x := by
  obtain ⟨φ, hto, hinj, hsurj, hor⟩ := e.exists_point_map hx
  obtain ⟨a', b', hab, hall, hneg⟩ := hQ
  obtain ⟨a, ha, rfl⟩ := hsurj a' ((hall _).2 (.inl rfl))
  obtain ⟨b, hb, rfl⟩ := hsurj b' ((hall _).2 (.inr rfl))
  refine ⟨a, b, fun h => hab (congrArg φ h), fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
  · exact ((hall _).1 (hto d hd)).imp (hinj d a hd ha) (hinj d b hd hb)
  · rintro (rfl | rfl) <;> assumption
  · rw [← hor a ha, ← hor b hb, hneg]

/-- One point goes to one point. -/
theorem HasOnePoint.of_iso {x : Σ i, L i} (hQ : Q.HasOnePoint x) (e : Iso P Q)
    (hx : (x.1 : ℕ) = c) : P.HasOnePoint x := by
  obtain ⟨φ, hto, hinj, hsurj, -⟩ := e.exists_point_map hx
  obtain ⟨a', ha'⟩ := hQ
  obtain ⟨a, ha, rfl⟩ := hsurj a' ((ha' _).2 rfl)
  exact ⟨a, fun d => ⟨fun hd => hinj d a hd ha ((ha' _).1 (hto d hd)), fun h => h ▸ ha⟩⟩

end DefectTQFT.StratifiedComplex

end
