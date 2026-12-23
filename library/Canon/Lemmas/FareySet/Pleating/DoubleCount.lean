/-
The number of crossings in the links is even.
-/
import Canon.Lemmas.FareySet.Pleating.LinkShape
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.LiftedCusp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Group

/-!
# The crossings in the links are even in number

Pairs of lifted faces modulo the group are triples `(φ, g, φ')`, the face `φ` and the translate by
`g` of the face `φ'`.  Each piercing of a face by a side is seen from the two faces at that side,
so over a symmetric finite set of pairs that is closed under this change the piercings are even in
number, and with them the crossings in the links.

## Main result

* `FareySet.LiftData.even_crossings`.
-/

open Finset
open FareySet.Developing (hdet IsDeveloping exists_hdet_eq isDeveloping_comp_smul)
open PlanarPolygon (cr ind ind_of ind_not Pierces LinkCrosses crossings)
open scoped Real

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

namespace LiftData

variable (D : LiftData T)

/-- A pair of lifted faces: a chosen one and a translate of a chosen one. -/
abbrev Pair : Type _ := Fin D.n × G × Fin D.n

/-- The vertices of the second face of a pair. -/
def moved (q : D.Pair) (j : Fin 3) : C := q.2.1 • D.vertex q.2.2 j

/-- The same pair in the other order, moved back. -/
def flipPair (q : D.Pair) : D.Pair := (q.2.2, q.2.1⁻¹, q.1)

/-- The side `k` of the first face pierces the second face. -/
def SidePierces (Z : C → ℂ × ℂ) (q : D.Pair) (k : Fin 3) : Prop :=
  Pierces (Z (D.vertex q.1 k)) (Z (D.vertex q.1 (k + 1))) (Z (D.moved q 0)) (Z (D.moved q 1))
    (Z (D.moved q 2))

/-- The vertices `k`, `k'` of the two faces agree and the opposite sides cross in the link. -/
def CornersCross (Z : C → ℂ × ℂ) (q : D.Pair) (k k' : Fin 3) : Prop :=
  D.vertex q.1 k = D.moved q k' ∧ LinkCrosses (Z (D.vertex q.1 k)) (Z (D.vertex q.1 (k + 1)))
    (Z (D.vertex q.1 (k + 2))) (Z (D.moved q (k' + 1))) (Z (D.moved q (k' + 2)))

/-- The first segment of the link at a corner crosses the one `δ` steps on. -/
def CrossesAt (Z : C → ℂ × ℂ) (a : Fin D.n × Fin 3) (δ : ℤ) : Prop :=
  LinkCrosses (Z (D.apex a)) (Z (D.fan a 0)) (Z (D.fan a 1)) (Z (D.fan a δ))
    (Z (D.fan a (δ + 1)))

/-- Changing the face from which a pair is seen is an involution. -/
theorem flipPair_flipPair (q : D.Pair) : D.flipPair (D.flipPair q) = q := by
  simp [flipPair]

/-- A pair of two different faces is not its own flip. -/
theorem flipPair_ne {q : D.Pair} (hq : ¬ (q.1 = q.2.2 ∧ q.2.1 = 1)) : D.flipPair q ≠ q := by
  obtain ⟨φ, g, φ'⟩ := q
  intro h
  simp only [flipPair, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  refine hq ⟨h1.symm, T.eq_one_of_pow_eq_one g 2 two_ne_zero ?_⟩
  rw [sq]
  nth_rewrite 1 [← h2]
  exact inv_mul_cancel g

/-- The vertices of a lifted face are different. -/
theorem vertex_injective (φ : Fin D.n) : Function.Injective (D.vertex φ) := by
  intro i j h
  by_contra hne
  obtain ⟨-, e1, e2, e3⟩ := D.isCorner φ i
  have o : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ j = i + 2 := by decide
  rcases o i j hne with rfl | rfl
  · exact (T.isEdge_comm.mp e1).ne h.symm
  · exact (T.isEdge_comm.mp e3).ne h

/-- The translates of the fan by which it is carried to itself. -/
theorem exists_smul_fan_zpow (m : ℤ) (a : Fin D.n × Fin 3) :
    ∃ g : G, g • D.apex ((D.next ^ m) a) = D.apex a ∧
      ∀ i, g • D.fan ((D.next ^ m) a) i = D.fan a (i + m) := by
  induction m using Int.induction_on generalizing a with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, hf⟩ := ih a
    obtain ⟨g', hg', hf'⟩ := D.exists_smul_fan ((D.next ^ (k : ℤ)) a)
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    refine ⟨g * g', ?_, fun i => ?_⟩
    · simp only [apex] at hg hg' ⊢
      rw [mul_smul, hg', hg]
    · rw [mul_smul, hf', hf]
      ring_nf
  | pred k ih =>
    obtain ⟨g, hg, hf⟩ := ih a
    obtain ⟨g', hg', hf'⟩ := D.exists_smul_fan ((D.next ^ (-(k : ℤ) - 1)) a)
    rw [← Equiv.Perm.mul_apply, mul_self_zpow, sub_add_cancel] at hg' hf'
    refine ⟨g * g'⁻¹, ?_, fun i => ?_⟩
    · simp only [apex] at hg hg' ⊢
      rw [mul_smul, ← hg', inv_smul_smul, hg]
    · have := hf' (i - 1)
      rw [sub_add_cancel] at this
      rw [mul_smul, ← this, inv_smul_smul, hf]
      ring_nf

section Invariance

variable {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z)
include hx hZ

/-- Piercing is invariant under the group. -/
theorem pierces_smul_iff (g : G) (u v a b c : C) :
    Pierces (Z (g • u)) (Z (g • v)) (Z (g • a)) (Z (g • b)) (Z (g • c)) ↔
      Pierces (Z u) (Z v) (Z a) (Z b) (Z c) := by
  obtain ⟨μ, l, hμ, hl, h⟩ := exists_hdet_eq hx hZ (isDeveloping_comp_smul hZ g)
  exact Developing.pierces_iff hμ hl h u v a b c

/-- Crossing in the links is invariant under the group. -/
theorem linkCrosses_smul_iff (g : G) (v a b c d : C) :
    LinkCrosses (Z (g • v)) (Z (g • a)) (Z (g • b)) (Z (g • c)) (Z (g • d)) ↔
      LinkCrosses (Z v) (Z a) (Z b) (Z c) (Z d) := by
  obtain ⟨μ, l, hμ, hl, h⟩ := exists_hdet_eq hx hZ (isDeveloping_comp_smul hZ g)
  exact Developing.linkCrosses_iff hμ hl h v a b c d

/-- Crossing corners of the flipped pair. -/
theorem cornersCross_flipPair (q : D.Pair) (k k' : Fin 3) :
    D.CornersCross Z (D.flipPair q) k' k ↔ D.CornersCross Z q k k' := by
  obtain ⟨φ, g, φ'⟩ := q
  simp only [CornersCross, flipPair, moved]
  rw [← linkCrosses_smul_iff hx hZ g, smul_inv_smul, smul_inv_smul,
    PlanarPolygon.linkCrosses_comm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, smul_inv_smul], by rwa [h1, smul_inv_smul] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, inv_smul_smul], by rwa [← h1]⟩

/-- The crossings with a segment further back are those with a segment further on. -/
theorem crossesAt_zpow (a : Fin D.n × Fin 3) (δ : ℤ) :
    D.CrossesAt Z ((D.next ^ δ) a) (-δ) ↔ D.CrossesAt Z a δ := by
  obtain ⟨g, hg, hf⟩ := D.exists_smul_fan_zpow δ a
  simp only [CrossesAt]
  rw [← linkCrosses_smul_iff hx hZ g, hg, hf, hf, hf, hf, PlanarPolygon.linkCrosses_comm,
    neg_add_cancel, zero_add, add_comm (1 : ℤ) δ, show -δ + 1 + δ = (1 : ℤ) by ring]

variable {D} {L : Finset D.Pair}

/-- The piercings over the pairs are even in number: each is seen from both faces at its side. -/
theorem sum_sidePierces_eq_zero
    (hside : ∀ q ∈ L, ∀ k, D.SidePierces Z q k → ∀ (h : G) (b : Fin D.n × Fin 3),
      h • D.vertex b.1 (b.2 + 1) = D.vertex q.1 k → h • D.vertex b.1 b.2 = D.vertex q.1 (k + 1) →
        ((b.1, h⁻¹ * q.2.1, q.2.2) : D.Pair) ∈ L) :
    ∑ q ∈ L, ∑ k, ind (D.SidePierces Z q k) = 0 := by
  classical
  choose h b hb h1 h2 using D.exists_smul_side
  let partner : D.Pair × Fin 3 → D.Pair × Fin 3 := fun s =>
    (((b (s.1.1, s.2)).1, (h (s.1.1, s.2))⁻¹ * s.1.2.1, s.1.2.2), (b (s.1.1, s.2)).2)
  have hp : ∀ s, D.SidePierces Z s.1 s.2 → D.SidePierces Z (partner s).1 (partner s).2 := by
    rintro ⟨q, k⟩ hs
    simp only [SidePierces, moved] at hs ⊢
    rw [← pierces_smul_iff hx hZ (h (q.1, k))]
    simp only [partner, h1, h2, ← mul_smul, mul_inv_cancel_left]
    exact hs.reverse
  have hinv : ∀ s, partner (partner s) = s := by
    rintro ⟨⟨φ, g, φ'⟩, k⟩
    have e1 := h1 (b (φ, k))
    have e2 := h2 (b (φ, k))
    obtain ⟨eh, eb⟩ := D.smul_side_unique (b (φ, k)) (h (b (φ, k))) (h (φ, k))⁻¹
      (b (b (φ, k))) (φ, k) e1 e2 (eq_inv_smul_iff.mpr (h2 (φ, k))).symm
      (eq_inv_smul_iff.mpr (h1 (φ, k))).symm
    simp only [partner, Prod.mk.eta, eh, eb, inv_inv, mul_inv_cancel_left]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun s _ => if D.SidePierces Z s.1 s.2 then partner s else s) (fun s _ => ?_)
    (fun s _ hs => ?_) (fun s hs => ?_) (fun s _ => ?_)
  · split_ifs with h'
    · rw [ind_of h', ind_of (hp s h')]; decide
    · exact CharTwo.add_self_eq_zero _
  · have h' : D.SidePierces Z s.1 s.2 := by
      by_contra h'
      exact hs (ind_not h')
    simp only [if_pos h']
    intro e
    have e' : (b (s.1.1, s.2)).2 = s.2 := (Prod.ext_iff.mp e).2
    exact hb (s.1.1, s.2) (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp e).1).1 e')
  · split_ifs with h'
    · exact Finset.mem_product.mpr ⟨hside _ (Finset.mem_product.mp hs).1 _ h' _ _
        (h1 (s.1.1, s.2)) (h2 (s.1.1, s.2)), Finset.mem_univ _⟩
    · exact hs
  · by_cases h' : D.SidePierces Z s.1 s.2
    · simp only [if_pos h', if_pos (hp s h'), hinv]
    · simp only [if_neg h']

/-- **The crossings in the links are even in number**, when no two sides in question meet and the
set of pairs holds all the crossing ones. -/
theorem even_crossings {K : ℕ} (hvalid : ∀ q ∈ L, ¬ (q.1 = q.2.2 ∧ q.2.1 = 1))
    (hflip : ∀ q ∈ L, D.flipPair q ∈ L)
    (hside : ∀ q ∈ L, ∀ k, D.SidePierces Z q k → ∀ (h : G) (b : Fin D.n × Fin 3),
      h • D.vertex b.1 (b.2 + 1) = D.vertex q.1 k → h • D.vertex b.1 b.2 = D.vertex q.1 (k + 1) →
        ((b.1, h⁻¹ * q.2.1, q.2.2) : D.Pair) ∈ L)
    (hne : ∀ q ∈ L, ∀ i j, D.vertex q.1 i ≠ D.moved q j →
      hdet (Z (D.vertex q.1 i)) (Z (D.moved q j)) ≠ 0)
    (hcr : ∀ q ∈ L, ∀ i j, D.vertex q.1 i ≠ D.moved q j → D.vertex q.1 i ≠ D.moved q (j + 1) →
      D.vertex q.1 (i + 1) ≠ D.moved q j → D.vertex q.1 (i + 1) ≠ D.moved q (j + 1) →
      Complex.arg (cr (Z (D.vertex q.1 i)) (Z (D.vertex q.1 (i + 1))) (Z (D.moved q j))
        (Z (D.moved q (j + 1)))) ≠ π)
    (hnear : ∀ a (δ : ℤ) g (b : Fin D.n × Fin 3), 2 ≤ |δ| → |δ| ≤ K → g • D.apex b = D.apex a →
      g • D.fan b 0 = D.fan a δ → g • D.fan b 1 = D.fan a (δ + 1) →
        ((a.1, g, b.1) : D.Pair) ∈ L)
    (hfar : ∀ a (δ : ℤ) g (b : Fin D.n × Fin 3), (K : ℤ) < |δ| → ((a.1, g, b.1) : D.Pair) ∈ L →
      g • D.fan b 0 = D.fan a δ → g • D.fan b 1 = D.fan a (δ + 1) → ¬ D.CrossesAt Z a δ) :
    Even (crossings (D.link Z) K) := by
  classical
  let p : D.Pair → ZMod 2 := fun q => ∑ k, ind (D.SidePierces Z q k)
  have hparity : ∀ q ∈ L, p q + p (D.flipPair q) = ∑ k, ∑ k', ind (D.CornersCross Z q k k') := by
    intro q hq
    have e := PlanarPolygon.piercings_add_eq_crossings Z (D.vertex_injective q.1)
      ((MulAction.injective q.2.1).comp (D.vertex_injective q.2.2)) (hne q hq) (hcr q hq)
    refine Eq.trans ?_ e
    congr 1
    refine Finset.sum_congr rfl fun k _ => congrArg ind (propext ?_)
    simp only [SidePierces, moved, flipPair, Function.comp_apply]
    rw [← pierces_smul_iff hx hZ q.2.1, smul_inv_smul, smul_inv_smul, smul_inv_smul]
  -- one of the two orders of every pair
  let ord : D.Pair → ℕ := fun q => if h : q ∈ L then (L.equivFin ⟨q, h⟩ : ℕ) else 0
  have hord : ∀ q ∈ L, ∀ q' ∈ L, ord q = ord q' → q = q' := fun q hq q' hq' e => by
    simp only [ord, dif_pos hq, dif_pos hq'] at e
    exact congrArg Subtype.val (L.equivFin.injective (Fin.ext e))
  let U := L.filter fun q => ord q < ord (D.flipPair q)
  have hmemU : ∀ q, q ∈ U ↔ q ∈ L ∧ ord q < ord (D.flipPair q) := fun q => Finset.mem_filter
  have hU : ∀ q ∈ L, (q ∈ U ↔ D.flipPair q ∉ U) := fun q hq => by
    have hne' : ord q ≠ ord (D.flipPair q) := fun e =>
      D.flipPair_ne (hvalid q hq) (hord q hq _ (hflip q hq) e).symm
    simp only [hmemU, D.flipPair_flipPair, hq, hflip q hq, true_and]
    omega
  let IL := (L ×ˢ (univ : Finset (Fin 3 × Fin 3))).filter fun s => D.CornersCross Z s.1 s.2.1 s.2.2
  let IU := IL.filter fun s => s.1 ∈ U
  have hIU : Even IU.card := by
    have h0 : ∑ q ∈ L, p q = 0 := sum_sidePierces_eq_zero hx hZ hside
    have hnot : ∑ q ∈ L with q ∉ U, p q = ∑ q ∈ L with q ∈ U, p (D.flipPair q) := by
      refine Finset.sum_nbij' D.flipPair D.flipPair ?_ ?_ (fun q _ => D.flipPair_flipPair q)
        (fun q _ => D.flipPair_flipPair q) (fun q _ => by rw [D.flipPair_flipPair])
      · intro q hq
        obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hflip q hq, ?_⟩
        by_contra h'
        exact hq' ((hU q hq).mpr h')
      · intro q hq
        obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hflip q hq, (hU q hq).mp hq'⟩
    rw [← Finset.sum_filter_add_sum_filter_not L (· ∈ U), hnot,
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun q hq =>
        hparity q (Finset.mem_filter.mp hq).1] at h0
    rw [← ZMod.natCast_eq_zero_iff_even, ← h0, Finset.natCast_card_filter, Finset.sum_filter,
        Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hq : q ∈ U
    · simp only [if_pos hq, ind]
    · simp [hq]
  have hIL : IL.card = IU.card + IU.card := by
    conv_lhs => rw [← Finset.card_filter_add_card_filter_not (s := IL) fun s => s.1 ∈ U]
    congr 1
    have hmem : ∀ s, s ∈ IL → (D.flipPair s.1, s.2.2, s.2.1) ∈ IL := fun s hs => by
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hflip _ (Finset.mem_product.mp hs).1,
        Finset.mem_univ _⟩, (cornersCross_flipPair D hx hZ _ _ _).mpr hc⟩
    refine Finset.card_nbij' (fun s => (D.flipPair s.1, s.2.2, s.2.1))
      (fun s => (D.flipPair s.1, s.2.2, s.2.1)) ?_ ?_
      (fun s _ => by simp [D.flipPair_flipPair]) (fun s _ => by simp [D.flipPair_flipPair])
    · intro s hs
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp hs
      have hL := (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).1
      refine Finset.mem_filter.mpr ⟨hmem s hs, ?_⟩
      by_contra h'
      exact hs' ((hU _ hL).mpr h')
    · intro s hs
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hmem s hs,
        (hU _ (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).1).mp hs'⟩
  let J := ((univ : Finset (Fin D.n × Fin 3)) ×ˢ Finset.Icc (-(K : ℤ)) K).filter fun s =>
    2 ≤ |s.2| ∧ D.CrossesAt Z s.1 s.2
  have hJ : J.card = IL.card := by
    have hloc : ∀ (a : Fin D.n × Fin 3) (δ : ℤ), ∃ (g : G) (b : Fin D.n × Fin 3),
        g • D.apex b = D.apex a ∧ g • D.fan b 0 = D.fan a δ ∧
          g • D.fan b 1 = D.fan a (δ + 1) := by
      intro a δ
      obtain ⟨⟨g, b⟩, ⟨e1, e2, e3⟩, -⟩ := D.existsUnique _ _ _ (D.isCorner_fan a δ)
      exact ⟨g, b, e1, by rw [D.fan_zero]; exact e2, by rw [D.fan_one]; exact e3⟩
    choose g b e1 e2 e3 using hloc
    have e2' : ∀ a δ, g a δ • D.vertex (b a δ).1 ((b a δ).2 + 1) = D.fan a δ := fun a δ => by
      rw [← D.fan_zero]; exact e2 a δ
    have e3' : ∀ a δ, g a δ • D.vertex (b a δ).1 ((b a δ).2 + 2) = D.fan a (δ + 1) := fun a δ => by
      rw [← D.fan_one]; exact e3 a δ
    refine Finset.card_bij
      (fun s _ => (((s.1.1, g s.1 s.2, (b s.1 s.2).1) : D.Pair), s.1.2, (b s.1 s.2).2)) ?_ ?_ ?_
    · rintro ⟨a, δ⟩ hs
      simp only [J, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hs
      obtain ⟨hK, h2, hc⟩ := hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hnear a δ _ _ h2 (abs_le.mpr hK)
        (e1 a δ) (e2 a δ) (e3 a δ), Finset.mem_univ _⟩, (e1 a δ).symm, ?_⟩
      simp only [moved, e2', e3']
      rw [← D.fan_zero, ← D.fan_one]
      exact hc
    · rintro ⟨a, δ⟩ - ⟨a', δ'⟩ - e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨ha, hg, hb⟩, hk, hk'⟩ := e
      obtain rfl : a = a' := Prod.ext ha hk
      have := e2 a δ
      rw [hg, show b a δ = b a δ' from Prod.ext hb hk', e2] at this
      rw [D.fan_injective a this]
    · rintro ⟨⟨φ, g', φ'⟩, k, k'⟩ hs
      obtain ⟨hs, hv, hc⟩ := Finset.mem_filter.mp hs
      have hL := (Finset.mem_product.mp hs).1
      simp only [moved] at hv hc
      have := T.isFareyAction
      have hcor := IdealTriangulation.isCorner_smul T.label_smul g' (D.isCorner φ' k')
      rw [← hv] at hcor
      obtain ⟨δ, d1, d2⟩ := D.exists_fan_eq (φ, k) _ _ hcor
      have hcross : D.CrossesAt Z (φ, k) δ := by
        simp only [CrossesAt, apex, d1, d2, D.fan_zero, D.fan_one]
        exact hc
      have h2 : 2 ≤ |δ| := by
        by_contra h'
        rw [not_le, abs_lt] at h'
        obtain rfl | rfl | rfl : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
        all_goals exact PlanarPolygon.not_linkCrosses_of_eq (by simp) hcross
      have hK : |δ| ≤ K := by
        by_contra h'
        exact hfar (φ, k) δ g' (φ', k') (not_le.mp h') hL (by rw [D.fan_zero]; exact d1.symm)
          (by rw [D.fan_one]; exact d2.symm) hcross
      refine ⟨((φ, k), δ), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (abs_le.mp hK)⟩, h2,
          hcross⟩, ?_⟩
      obtain ⟨q, -, huniq⟩ := D.existsUnique _ _ _ (D.isCorner_fan (φ, k) δ)
      have u1 := huniq (g (φ, k) δ, b (φ, k) δ) ⟨e1 _ _, e2' _ _, e3' _ _⟩
      have u2 := huniq (g', (φ', k')) ⟨hv.symm, d1.symm, d2.symm⟩
      obtain ⟨eg, eb⟩ := Prod.ext_iff.mp (u1.trans u2.symm)
      simp only at eg eb
      rw [eg, eb]
  have hJ' : J.card = crossings (D.link Z) K + crossings (D.link Z) K := by
    have hplus : (J.filter fun s => 0 < s.2).card = crossings (D.link Z) K := by
      rw [crossings]
      refine Finset.card_nbij' (fun s => (s.1, s.2.toNat)) (fun s => (s.1, (s.2 : ℤ))) ?_ ?_ ?_ ?_
      · rintro ⟨a, δ⟩ hs
        simp only [J, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_Icc, Set.mem_ofPred_eq] at hs ⊢
        obtain ⟨⟨⟨-, hK⟩, h2, hc⟩, hpos⟩ := hs
        rw [abs_of_pos hpos] at h2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [linkChord_eq hZ, linkChord, Int.toNat_of_nonneg hpos.le]
        exact hc
      · rintro ⟨a, d⟩ hs
        simp only [J, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Finset.mem_Icc, Set.mem_ofPred_eq] at hs ⊢
        obtain ⟨⟨h2, hK⟩, hc⟩ := hs
        simp only [linkChord_eq hZ, linkChord] at hc
        exact ⟨⟨⟨by omega, by omega⟩, by rw [abs_of_nonneg (by positivity)]; omega, hc⟩, by omega⟩
      · rintro ⟨a, δ⟩ hs
        have := (Finset.mem_filter.mp hs).2
        simp [Int.toNat_of_nonneg this.le]
      · rintro ⟨a, d⟩ -
        simp
    conv_lhs => rw [← Finset.card_filter_add_card_filter_not (s := J) fun s => 0 < s.2]
    rw [hplus]
    congr 1
    rw [← hplus]
    refine Finset.card_nbij' (fun s => ((D.next ^ s.2) s.1, -s.2))
      (fun s => ((D.next ^ s.2) s.1, -s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, δ⟩ hs
      simp only [J, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨⟨hK, h2, hc⟩, hneg⟩ := hs
      refine ⟨⟨⟨by omega, by omega⟩, by rwa [abs_neg], (crossesAt_zpow D hx hZ a δ).mpr hc⟩, ?_⟩
      rcases abs_cases δ with h | h <;> omega
    · rintro ⟨a, δ⟩ hs
      simp only [J, Finset.coe_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨⟨hK, h2, hc⟩, hpos⟩ := hs
      exact ⟨⟨⟨by omega, by omega⟩, by rwa [abs_neg], (crossesAt_zpow D hx hZ a δ).mpr hc⟩,
        by omega⟩
    · rintro ⟨a, δ⟩ -
      simp [← Equiv.Perm.mul_apply]
    · rintro ⟨a, δ⟩ -
      simp [← Equiv.Perm.mul_apply]
  have e : crossings (D.link Z) K = IU.card := by omega
  rwa [e]

end Invariance

end LiftData

end FareySet
