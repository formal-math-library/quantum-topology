import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Relation

/-!
# Exhausting a triangulated sphere by discs

The triangles of a closed surface with connected dual graph and Euler characteristic two can be
added one by one so that each new triangle has an edge among those of the earlier ones and, if it
has only one, its opposite vertex is new. The proof needs no separation theorem: every cycle of
edges bounds triangles modulo two, so an edge between two vertices of the earlier triangles that
is none of their edges separates the others.

## Main results

* `Canon.Pachner.IsSphereTriangles.exists_bounding`: a cycle of edges bounds modulo two.
* `Canon.Pachner.IsSphereTriangles.exhaustion_induction`: induction along such an order.
-/

namespace Canon.Pachner

variable {V : Type*} [DecidableEq V]

/-- The edges of a set of triangles. -/
def edgesOf (L : Finset (Finset V)) : Finset (Finset V) := L.biUnion (Finset.powersetCard 2)

/-- The vertices of a set of triangles. -/
def vertsOf (L : Finset (Finset V)) : Finset V := L.biUnion id

/-- An edge of a set of triangles is a pair in one of them. -/
theorem mem_edgesOf {L : Finset (Finset V)} {e : Finset V} :
    e ∈ edgesOf L ↔ ∃ t ∈ L, e ⊆ t ∧ e.card = 2 := by
  simp [edgesOf, Finset.mem_powersetCard]

/-- A vertex of a set of triangles lies in one of them. -/
theorem mem_vertsOf {L : Finset (Finset V)} {a : V} : a ∈ vertsOf L ↔ ∃ t ∈ L, a ∈ t := by
  simp [vertsOf]

/-- A connected closed surface of Euler characteristic two, given by its triangles. -/
structure IsSphereTriangles (L : Finset (Finset V)) : Prop where
  /-- A triangle has three vertices. -/
  card_eq : ∀ t ∈ L, t.card = 3
  /-- An edge lies in exactly two triangles. -/
  edge : ∀ e ∈ edgesOf L, (L.filter fun t => e ⊆ t).card = 2
  /-- The triangles are connected through edges. -/
  connected : ∀ s ∈ L, ∀ t ∈ L,
    Relation.ReflTransGen (fun p q => p ∈ L ∧ q ∈ L ∧ (p ∩ q).card = 2) s t
  /-- The Euler characteristic is two. -/
  euler : ((vertsOf L).card : ℤ) - (edgesOf L).card + L.card = 2

/-- The boundary modulo two of a chain of edges, at a vertex. -/
def chainBoundary (L : Finset (Finset V)) (P : Finset V → ZMod 2) (a : V) : ZMod 2 :=
  ∑ e ∈ (edgesOf L).filter (a ∈ ·), P e

/-- Any two vertices of `D` are joined by a chain of edges of `D`. -/
def IsLinked (L D : Finset (Finset V)) : Prop :=
  ∀ a ∈ vertsOf D, ∀ b ∈ vertsOf D, ∃ P : Finset V → ZMod 2,
    (∀ e, e ∉ edgesOf D → P e = 0) ∧
      ∀ v, chainBoundary L P v = (if v = a then 1 else 0) + if v = b then 1 else 0

namespace IsSphereTriangles

variable {L : Finset (Finset V)} (hL : IsSphereTriangles L)
include hL

/-- The two triangles at an edge. -/
theorem sum_filter_edge {e t t' : Finset V} (he : e.card = 2) (ht : t ∈ L) (ht' : t' ∈ L)
    (hne : t ≠ t') (h : e ⊆ t) (h' : e ⊆ t') (S : Finset V → ZMod 2) :
    ∑ s ∈ L.filter (e ⊆ ·), S s = S t + S t' := by
  have hsub : {t, t'} ⊆ L.filter fun s => e ⊆ s := by
    simp [Finset.insert_subset_iff, ht, ht', h, h']
  rw [← Finset.eq_of_subset_of_card_le hsub (by
    rw [hL.edge e (mem_edgesOf.2 ⟨t, ht, h, he⟩), Finset.card_pair hne]), Finset.sum_pair hne]

/-- The boundary of a boundary is zero. -/
theorem chainBoundary_boundary (S : Finset V → ZMod 2) (a : V) :
    chainBoundary L (fun e => ∑ t ∈ L.filter (e ⊆ ·), S t) a = 0 := by
  simp only [chainBoundary, Finset.sum_filter (s := L)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  have hset : ((edgesOf L).filter (a ∈ ·)).filter (· ⊆ t) =
      if a ∈ t then (t.erase a).image fun x => {a, x} else ∅ := by
    ext e
    split_ifs with ha
    · simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨-, -, -, hc⟩, hae⟩, het⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
        rcases Finset.mem_insert.1 hae with rfl | hy
        · exact ⟨y, ⟨hxy.symm, het (by simp)⟩, rfl⟩
        · obtain rfl := Finset.mem_singleton.1 hy
          exact ⟨x, ⟨hxy, het (by simp)⟩, Finset.pair_comm _ _⟩
      · rintro ⟨x, ⟨hxa, hxt⟩, rfl⟩
        have hs : {a, x} ⊆ t := by simp [Finset.insert_subset_iff, ha, hxt]
        exact ⟨⟨⟨t, ht, hs, Finset.card_pair hxa.symm⟩, by simp⟩, hs⟩
    · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun h h' => ha (h' h.2)
  rw [hset]
  split_ifs with ha
  · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem ha, hL.card_eq t ht, two_nsmul]
    · exact CharTwo.add_self_eq_zero _
    · intro x hx y hy hxy
      have hx' := (Finset.mem_erase.1 hx).1
      have : x ∈ ({a, y} : Finset V) := (congrArg (x ∈ ·) hxy).mp (by simp)
      simpa [hx'] using this
  · simp

/-- A cycle of edges bounds a set of triangles modulo two. -/
theorem exists_bounding (z : Finset V → ZMod 2) (hz : ∀ a, chainBoundary L z a = 0) :
    ∃ S : Finset V → ZMod 2, ∀ e t t' : Finset V, e.card = 2 → t ∈ L → t' ∈ L → t ≠ t' →
      e ⊆ t → e ⊆ t' → S t + S t' = z e := by
  classical
  let d₂ : ({t // t ∈ L} → ZMod 2) →ₗ[ZMod 2] ({e // e ∈ edgesOf L} → ZMod 2) :=
    Matrix.mulVecLin (Matrix.of fun e t => if e.1 ⊆ t.1 then 1 else 0)
  let d₁ : ({e // e ∈ edgesOf L} → ZMod 2) →ₗ[ZMod 2] ({a // a ∈ vertsOf L} → ZMod 2) :=
    Matrix.mulVecLin (Matrix.of fun a e => if a.1 ∈ e.1 then 1 else 0)
  have hd₂ : ∀ (S : Finset V → ZMod 2) e,
      d₂ (fun t => S t.1) e = ∑ t ∈ L.filter (e.1 ⊆ ·), S t := by
    intro S e
    simp only [d₂, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_filter]
    exact Finset.sum_attach L fun t => if e.1 ⊆ t then S t else 0
  have hd₁ : ∀ (P : Finset V → ZMod 2) a, d₁ (fun e => P e.1) a = chainBoundary L P a.1 := by
    intro P a
    simp only [d₁, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, chainBoundary, Finset.sum_filter]
    exact Finset.sum_attach (edgesOf L) fun e => if a.1 ∈ e then P e else 0
  have ext₂ : ∀ S : {t // t ∈ L} → ZMod 2, ∃ S' : Finset V → ZMod 2, S = fun t => S' t.1 :=
    fun S => ⟨fun t => if h : t ∈ L then S ⟨t, h⟩ else 0, funext fun t => by simp [t.2]⟩
  -- the kernel of the boundary of triangles
  have hker : d₂.ker ≤ Submodule.span (ZMod 2) {fun _ => 1} := by
    intro S hS
    obtain ⟨S, rfl⟩ := ext₂ S
    have step : ∀ p q, p ∈ L ∧ q ∈ L ∧ (p ∩ q).card = 2 → S p = S q := by
      rintro p q ⟨hp, hq, hpq⟩
      have hne : p ≠ q := fun h => by
        rw [h, Finset.inter_self, hL.card_eq q hq] at hpq
        omega
      have he : p ∩ q ∈ edgesOf L :=
        mem_edgesOf.2 ⟨p, hp, Finset.inter_subset_left, hpq⟩
      have := congrFun (LinearMap.mem_ker.1 hS) ⟨_, he⟩
      rw [hd₂, hL.sum_filter_edge hpq hp hq hne Finset.inter_subset_left
        Finset.inter_subset_right] at this
      exact CharTwo.add_eq_zero.1 this
    rcases L.eq_empty_or_nonempty with hE | ⟨t₀, ht₀⟩
    · exact Submodule.mem_span_singleton.2 ⟨0, funext fun t => absurd t.2 (by simp [hE])⟩
    · refine Submodule.mem_span_singleton.2 ⟨S t₀, funext fun t => ?_⟩
      have : ∀ q, Relation.ReflTransGen (fun p q => p ∈ L ∧ q ∈ L ∧ (p ∩ q).card = 2) t₀ q →
          S t₀ = S q := fun q h => by
        induction h with
        | refl => rfl
        | tail _ hs ih => exact ih.trans (step _ _ hs)
      simpa using this t.1 (hL.connected t₀ ht₀ t.1 t.2)
  have hker₁ : Module.finrank (ZMod 2) d₂.ker ≤ 1 :=
    (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
  -- the image of the boundary of edges
  have hrange : (vertsOf L).card ≤ Module.finrank (ZMod 2) d₁.range + 1 := by
    rcases L.eq_empty_or_nonempty with hE | ⟨t₀, ht₀⟩
    · simp [hE, vertsOf]
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by rw [hL.card_eq t₀ ht₀]; omega : 0 < t₀.card)
    let δ : V → {a // a ∈ vertsOf L} → ZMod 2 := fun v a => if a.1 = v then 1 else 0
    let W := d₁.range ⊔ Submodule.span (ZMod 2) {δ a₀}
    have hedge : ∀ t ∈ L, ∀ a ∈ t, ∀ b ∈ t, δ a ∈ W → δ b ∈ W := by
      intro t ht a ha b hb h
      by_cases hab : a = b
      · exact hab ▸ h
      have he : ({a, b} : Finset V) ∈ edgesOf L := mem_edgesOf.2
        ⟨t, ht, by simp [Finset.insert_subset_iff, ha, hb], Finset.card_pair hab⟩
      have hval : δ a + δ b = d₁ fun e => if e.1 = {a, b} then 1 else 0 := by
        funext v
        rw [hd₁ (fun e => if e = {a, b} then 1 else 0), chainBoundary, Finset.sum_ite_eq']
        simp only [Finset.mem_filter, he, true_and, Finset.mem_insert, Finset.mem_singleton,
          Pi.add_apply, δ]
        by_cases h1 : v.1 = a
        · simp [h1, hab]
        · simp [h1]
      have := W.add_mem (Submodule.mem_sup_left (hval ▸ LinearMap.mem_range_self _ _) :
        δ a + δ b ∈ W) h
      rwa [show δ a + δ b + δ a = δ b by
        funext v
        simp only [Pi.add_apply]
        rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]] at this
    have hall : ∀ t ∈ L, ∀ a ∈ t, δ a ∈ W := by
      intro t ht
      induction hL.connected t₀ ht₀ t ht with
      | refl =>
        exact fun a ha =>
          hedge t₀ ht₀ a₀ ha₀ a ha (Submodule.mem_sup_right (Submodule.subset_span rfl))
      | @tail p q hpath hs ih =>
        obtain ⟨c, hc⟩ := Finset.card_pos.1 (by rw [hs.2.2]; omega : 0 < (p ∩ q).card)
        exact fun a ha => hedge q hs.2.1 c (Finset.mem_of_mem_inter_right hc) a ha
          (ih hs.1 c (Finset.mem_of_mem_inter_left hc))
    have htop : W = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun f => ?_
      have hf : f = ∑ a, f a • δ a.1 := by
        funext v
        simp [δ, Finset.sum_apply, Finset.sum_ite_eq]
      rw [hf]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      obtain ⟨t, ht, ha⟩ := mem_vertsOf.1 a.2
      exact hall t ht a.1 ha
    calc (vertsOf L).card = Module.finrank (ZMod 2) W := by
          rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe]
      _ ≤ Module.finrank (ZMod 2) d₁.range +
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {δ a₀}) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _
  have hle : d₂.range ≤ d₁.ker := by
    rintro _ ⟨S, rfl⟩
    obtain ⟨S, rfl⟩ := ext₂ S
    refine LinearMap.mem_ker.2 (funext fun a => ?_)
    rw [show d₂ (fun t => S t.1) = fun e => ∑ t ∈ L.filter (e.1 ⊆ ·), S t from funext (hd₂ S),
      hd₁ (fun e => ∑ t ∈ L.filter (e ⊆ ·), S t)]
    exact hL.chainBoundary_boundary S a.1
  have h₁ := d₁.finrank_range_add_finrank_ker
  have h₂ := d₂.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_coe] at h₁ h₂
  have heq : d₂.range = d₁.ker := Submodule.eq_of_le_of_finrank_le hle (by
    have := hL.euler
    omega)
  have hzk : (fun e : {e // e ∈ edgesOf L} => z e.1) ∈ d₁.ker :=
    LinearMap.mem_ker.2 (funext fun a => (hd₁ z a).trans (hz a.1))
  rw [← heq] at hzk
  obtain ⟨S, hS⟩ := hzk
  obtain ⟨S, rfl⟩ := ext₂ S
  refine ⟨S, fun e t t' he ht ht' hne h h' => ?_⟩
  have := congrFun hS ⟨e, mem_edgesOf.2 ⟨t, ht, h, he⟩⟩
  rwa [hd₂, hL.sum_filter_edge he ht ht' hne h h'] at this

/-- The triangle on the other side of an edge. -/
theorem exists_other {e t : Finset V} (he : e.card = 2) (ht : t ∈ L) (h : e ⊆ t) :
    ∃ t' ∈ L, t' ≠ t ∧ e ⊆ t' := by
  have hmem : t ∈ L.filter fun s => e ⊆ s := Finset.mem_filter.2 ⟨ht, h⟩
  obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne
    (by rw [hL.edge e (mem_edgesOf.2 ⟨t, ht, h, he⟩)]; omega) t
  exact ⟨t', (Finset.mem_filter.1 ht').1, hne, (Finset.mem_filter.1 ht').2⟩

/-- An edge between vertices of `D` that is no edge of `D` separates the other triangles. -/
theorem exists_side {D : Finset (Finset V)} (hlink : IsLinked L D)
    {x : Finset V} (hx : x ∈ edgesOf L) (hxD : x ∉ edgesOf D) (hxV : x ⊆ vertsOf D) :
    ∃ S : Finset V → ZMod 2, ∀ e t t' : Finset V, e.card = 2 → e ∉ edgesOf D → t ∈ L → t' ∈ L →
      t ≠ t' → e ⊆ t → e ⊆ t' → S t + S t' = if e = x then 1 else 0 := by
  obtain ⟨-, -, -, hcard⟩ := mem_edgesOf.1 hx
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨P, hP0, hPb⟩ := hlink a (hxV (by simp)) b (hxV (by simp))
  obtain ⟨S, hS⟩ := hL.exists_bounding (fun e => P e + if e = {a, b} then 1 else 0) fun v => by
    unfold chainBoundary
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hm : ({a, b} : Finset V) ∈ (edgesOf L).filter (v ∈ ·) ↔ v = a ∨ v = b := by
      simp [hx]
    simp only [hm]
    rw [show ∑ e ∈ (edgesOf L).filter (v ∈ ·), P e = _ from hPb v]
    by_cases h1 : v = a
    · subst h1
      simp [hab, CharTwo.add_self_eq_zero]
    · by_cases h2 : v = b
      · subst h2
        simp [h1, CharTwo.add_self_eq_zero]
      · simp [h1, h2]
  refine ⟨S, fun e t t' he heD ht ht' hne h h' => ?_⟩
  simpa [hP0 e heD] using hS e t t' he ht ht' hne h h'

/-- Unless the triangles of `D` are all, one outside has an edge of `D` and, if it has only one,
its opposite vertex outside the vertices of `D`. -/
theorem exists_extension {D : Finset (Finset V)} (hlink : IsLinked L D) (hD : D ⊆ L)
    (hne : D.Nonempty) (hlt : D ≠ L) :
    ∃ t ∈ L, t ∉ D ∧ ∃ e ⊆ t, e ∈ edgesOf D ∧
      ((∀ c ∈ t, c ∉ e → c ∉ vertsOf D) ∨ ∃ e' ⊆ t, e' ∈ edgesOf D ∧ e' ≠ e) := by
  classical
  by_contra hcon
  push Not at hcon
  have card2 : ∀ {e : Finset V}, e ∈ edgesOf D → e.card = 2 := fun h => by
    obtain ⟨-, -, -, h⟩ := mem_edgesOf.1 h
    exact h
  let Piece : Finset (Finset V) → Prop := fun S => S.Nonempty ∧ Disjoint S D ∧
    ∃ x : Finset V, ∀ t ∈ S, ∀ t' ∈ L, ∀ e : Finset V, e.card = 2 → e ∉ edgesOf D → e ≠ x →
      e ⊆ t → e ⊆ t' → t' ∈ S
  have hR : L \ D ∈ L.powerset.filter Piece := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_,
      Finset.sdiff_disjoint, ∅, fun t _ t' ht' e he heD _ _ het' => ?_⟩
    · exact Finset.sdiff_nonempty.2 fun h => hlt (hD.antisymm h)
    · exact Finset.mem_sdiff.2 ⟨ht', fun h => heD (mem_edgesOf.2 ⟨t', h, het', he⟩)⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card ⟨_, hR⟩
  obtain ⟨hSL, hSne, hSD, x, hx⟩ := Finset.mem_filter.1 hS
  rw [Finset.mem_powerset] at hSL
  by_cases htouch : ∃ t ∈ S, ∃ e ⊆ t, e ∈ edgesOf D
  · obtain ⟨t, htS, e, het, heD⟩ := htouch
    have htL := hSL htS
    obtain ⟨⟨c, hct, hce, hcV⟩, honly⟩ := hcon t htL (Finset.disjoint_left.1 hSD htS) e het heD
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (card2 heD)
    obtain ⟨s, hsD, hes, -⟩ := mem_edgesOf.1 heD
    have hac : a ≠ c := fun h => hce (by simp [h])
    have hbc : b ≠ c := fun h => hce (by simp [h])
    -- one of the two other edges is not `x`
    have chord : ∀ d ∈ ({a, b} : Finset V),
        ({d, c} : Finset V).card = 2 ∧ {d, c} ⊆ t ∧ {d, c} ∉ edgesOf D ∧
          {d, c} ⊆ vertsOf D := by
      intro d hd
      have hdc : d ≠ c := fun h => hce (h ▸ hd)
      have hs : ({d, c} : Finset V) ⊆ t := by
        simp [Finset.insert_subset_iff, het hd, hct]
      refine ⟨Finset.card_pair hdc, hs, fun h => ?_, ?_⟩
      · have := honly _ hs h
        exact hce (this ▸ (by simp : c ∈ ({d, c} : Finset V)))
      · simp [Finset.insert_subset_iff, hcV, mem_vertsOf.2 ⟨s, hsD, hes hd⟩]
    obtain ⟨y, hy, hyt, hyD, hyV, hyx⟩ : ∃ y : Finset V,
        y.card = 2 ∧ y ⊆ t ∧ y ∉ edgesOf D ∧ y ⊆ vertsOf D ∧ y ≠ x := by
      by_cases hxa : {a, c} = x
      · obtain ⟨h1, h2, h3, h4⟩ := chord b (by simp)
        refine ⟨_, h1, h2, h3, h4, fun hxb => ?_⟩
        have : a ∈ ({b, c} : Finset V) := by rw [hxb, ← hxa]; simp
        simp [hab, hac] at this
      · obtain ⟨h1, h2, h3, h4⟩ := chord a (by simp)
        exact ⟨_, h1, h2, h3, h4, hxa⟩
    obtain ⟨t', ht'L, ht'ne, hyt'⟩ := hL.exists_other hy htL hyt
    have ht'S : t' ∈ S := hx t htS t' ht'L y hy hyD hyx hyt hyt'
    obtain ⟨Y, hY⟩ := hL.exists_side hlink (mem_edgesOf.2 ⟨t, htL, hyt, hy⟩) hyD hyV
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ q ∈ L, x.card = 2 → x ∉ edgesOf D → x ⊆ q → Y q = s₀ := by
      by_cases hex : ∃ q ∈ L, x.card = 2 ∧ x ∉ edgesOf D ∧ x ⊆ q
      · obtain ⟨q, hq, hxc, hxD, hxq⟩ := hex
        refine ⟨Y q, fun q' hq' _ _ hxq' => ?_⟩
        by_cases hqq : q' = q
        · rw [hqq]
        · have := hY x q' q hxc hxD hq' hq hqq hxq' hxq
          rw [if_neg (Ne.symm hyx)] at this
          exact CharTwo.add_eq_zero.1 this
      · exact ⟨0, fun q hq h1 h2 h3 => absurd ⟨q, hq, h1, h2, h3⟩ hex⟩
    have hsum : Y t + Y t' = 1 :=
      (hY y t t' hy hyD htL ht'L ht'ne.symm hyt hyt').trans (if_pos rfl)
    have hz : ∀ u v s : ZMod 2, u + v = 1 →
        (u = s + 1 ∧ v ≠ s + 1) ∨ (v = s + 1 ∧ u ≠ s + 1) := by decide
    let T := S.filter fun q => Y q = s₀ + 1
    have hT : T.card < S.card ∧ T.Nonempty := by
      rcases hz _ _ s₀ hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t', ht'S, h2⟩),
          t, Finset.mem_filter.2 ⟨htS, h1⟩⟩
      · exact ⟨Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, htS, h2⟩),
          t', Finset.mem_filter.2 ⟨ht'S, h1⟩⟩
    refine absurd (hmin T (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      ((Finset.filter_subset _ _).trans hSL), hT.2,
      hSD.mono_left (Finset.filter_subset _ _), y, ?_⟩)) (by omega)
    intro p hp p' hp' e' he' he'D he'y hep hep'
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.1 hp
    by_cases he'x : e' = x
    · subst he'x
      have := hs₀ p (hSL hpS) he' he'D hep
      exact absurd (hpY.symm.trans this) ((by decide : ∀ s : ZMod 2, s + 1 ≠ s) s₀)
    · refine Finset.mem_filter.2 ⟨hx p hpS p' hp' e' he' he'D he'x hep hep', ?_⟩
      by_cases hpp : p = p'
      · exact hpp ▸ hpY
      · have := hY e' p p' he' he'D (hSL hpS) hp' hpp hep hep'
        rw [if_neg he'y] at this
        exact (CharTwo.add_eq_zero.1 this).symm.trans hpY
  · -- no triangle of `S` meets `D` in an edge: `S` would be all
    push Not at htouch
    let χ : Finset V → ZMod 2 := fun t => if t ∈ S then 1 else 0
    have hzero : ∀ e t t' : Finset V, e.card = 2 → t ∈ L → t' ∈ L → t ≠ t' → e ⊆ t → e ⊆ t' →
        e ≠ x → χ t = χ t' := by
      intro e t t' he ht ht' _ h h' hex
      have : t ∈ S ↔ t' ∈ S :=
        ⟨fun hs => hx t hs t' ht' e he (htouch t hs e h) hex h h',
          fun hs => hx t' hs t ht e he (htouch t' hs e h') hex h' h⟩
      simp only [χ, this]
    have hall : ∀ e t t' : Finset V, e.card = 2 → t ∈ L → t' ∈ L → t ≠ t' → e ⊆ t → e ⊆ t' →
        χ t = χ t' := by
      intro e t t' he ht ht' hne h h'
      by_cases hex : e = x
      swap
      · exact hzero e t t' he ht ht' hne h h' hex
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [he]; omega : 0 < e.card)
      have hb := hL.chainBoundary_boundary χ v
      rw [chainBoundary, Finset.sum_eq_single e ?_ ?_, hL.sum_filter_edge he ht ht' hne h h'] at hb
      · exact CharTwo.add_eq_zero.1 hb
      · intro f hf hfe
        obtain ⟨q, hq, hfq, hfc⟩ := mem_edgesOf.1 (Finset.mem_filter.1 hf).1
        obtain ⟨q', hq', hqne, hfq'⟩ := hL.exists_other hfc hq hfq
        rw [hL.sum_filter_edge hfc hq hq' hqne.symm hfq hfq',
          hzero f q q' hfc hq hq' hqne.symm hfq hfq' (hex ▸ hfe)]
        exact CharTwo.add_self_eq_zero _
      · exact fun hn => absurd (Finset.mem_filter.2 ⟨mem_edgesOf.2 ⟨t, ht, h, he⟩, hv⟩) hn
    obtain ⟨t, htS⟩ := hSne
    obtain ⟨d, hd⟩ := hne
    have : ∀ q, Relation.ReflTransGen (fun p q => p ∈ L ∧ q ∈ L ∧ (p ∩ q).card = 2) t q →
        χ t = χ q := fun q hq => by
      induction hq with
      | refl => rfl
      | @tail p q _ hs ih =>
        by_cases hpq : p = q
        · exact hpq ▸ ih
        · exact ih.trans (hall _ p q hs.2.2 hs.1 hs.2.1 hpq Finset.inter_subset_left
            Finset.inter_subset_right)
    have := this d (hL.connected t (hSL htS) d (hD hd))
    simp [χ, htS, Finset.disjoint_right.1 hSD hd] at this

omit hL in
/-- The vertices of one triangle are linked. -/
theorem isLinked_singleton {t : Finset V} (ht : t ∈ L) : IsLinked L {t} := by
  intro a ha b hb
  obtain ⟨s, hs, has⟩ := mem_vertsOf.1 ha
  rw [Finset.mem_singleton.1 hs] at has
  obtain ⟨s', hs', hbs⟩ := mem_vertsOf.1 hb
  rw [Finset.mem_singleton.1 hs'] at hbs
  by_cases hab : a = b
  · exact ⟨0, fun _ _ => rfl, fun v => by
      simp [chainBoundary, hab, CharTwo.add_self_eq_zero]⟩
  have he : ({a, b} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, has, hbs]
  refine ⟨fun e => if e = {a, b} then 1 else 0, fun e he' => if_neg fun h => he' ?_, fun v => ?_⟩
  · exact h ▸ mem_edgesOf.2 ⟨t, Finset.mem_singleton_self _, he, Finset.card_pair hab⟩
  · rw [chainBoundary, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_insert, Finset.mem_singleton]
    simp only [show ∃ s ∈ L, ({a, b} : Finset V) ⊆ s ∧ ({a, b} : Finset V).card = 2 from
      ⟨t, ht, he, Finset.card_pair hab⟩, true_and]
    by_cases h1 : v = a
    · simp [h1, hab]
    · simp [h1]

omit hL in
/-- A new triangle at an edge of `D` keeps the vertices linked. -/
theorem isLinked_insert {D : Finset (Finset V)} (hlink : IsLinked L D) {t e : Finset V}
    (ht : t ∈ L) (htc : t.card = 3) (het : e ⊆ t) (heD : e ∈ edgesOf D) :
    IsLinked L (insert t D) := by
  obtain ⟨s, hsD, hes, hec⟩ := mem_edgesOf.1 heD
  have hmono : ∀ f, f ∉ edgesOf (insert t D) → f ∉ edgesOf D := fun f h h' => by
    obtain ⟨q, hq, hfq, hfc⟩ := mem_edgesOf.1 h'
    exact h (mem_edgesOf.2 ⟨q, Finset.mem_insert_of_mem hq, hfq, hfc⟩)
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (by rw [hec]; omega : 0 < e.card)
  have key : ∀ a ∈ vertsOf (insert t D), ∃ P : Finset V → ZMod 2,
      (∀ f, f ∉ edgesOf (insert t D) → P f = 0) ∧
        ∀ v, chainBoundary L P v = (if v = a then 1 else 0) + if v = r then 1 else 0 := by
    intro a ha
    by_cases haD : a ∈ vertsOf D
    · obtain ⟨P, hP, hPb⟩ := hlink a haD r (mem_vertsOf.2 ⟨s, hsD, hes hr⟩)
      exact ⟨P, fun f hf => hP f (hmono f hf), hPb⟩
    obtain ⟨q, hq, haq⟩ := mem_vertsOf.1 ha
    rcases Finset.mem_insert.1 hq with rfl | hq
    swap
    · exact absurd (mem_vertsOf.2 ⟨q, hq, haq⟩) haD
    have har : a ≠ r := fun h => haD (h ▸ mem_vertsOf.2 ⟨s, hsD, hes hr⟩)
    have he' : ({a, r} : Finset V) ⊆ q := by simp [Finset.insert_subset_iff, haq, het hr]
    refine ⟨fun f => if f = {a, r} then 1 else 0, fun f hf => if_neg fun h => hf ?_, fun v => ?_⟩
    · exact h ▸ mem_edgesOf.2 ⟨q, Finset.mem_insert_self _ _, he', Finset.card_pair har⟩
    · rw [chainBoundary, Finset.sum_ite_eq']
      simp only [Finset.mem_filter, mem_edgesOf, Finset.mem_insert, Finset.mem_singleton]
      simp only [show ∃ s ∈ L, ({a, r} : Finset V) ⊆ s ∧ ({a, r} : Finset V).card = 2 from
        ⟨q, ht, he', Finset.card_pair har⟩, true_and]
      by_cases h1 : v = a
      · simp [h1, har]
      · simp [h1]
  intro a ha b hb
  obtain ⟨P, hP, hPb⟩ := key a ha
  obtain ⟨Q, hQ, hQb⟩ := key b hb
  refine ⟨fun f => P f + Q f, fun f hf => by simp [hP f hf, hQ f hf], fun v => ?_⟩
  have : chainBoundary L (fun f => P f + Q f) v = chainBoundary L P v + chainBoundary L Q v :=
    Finset.sum_add_distrib
  rw [this, hPb, hQb]
  exact (by decide : ∀ x y z : ZMod 2, x + z + (y + z) = x + y) _ _ _

/-- Induction along an order of the triangles in which each has an edge of the earlier ones and,
if it has only one, a new opposite vertex. -/
theorem exhaustion_induction (hne : L.Nonempty) {P : Finset (Finset V) → Prop}
    (h₁ : ∀ t ∈ L, P {t})
    (h₂ : ∀ D ⊆ L, ∀ t ∈ L, t ∉ D → ∀ e ⊆ t, e ∈ edgesOf D →
      ((∀ c ∈ t, c ∉ e → c ∉ vertsOf D) ∨ ∃ e' ⊆ t, e' ∈ edgesOf D ∧ e' ≠ e) →
      P D → P (insert t D)) : P L := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  let G : Finset (Finset V) → Prop := fun D => D.Nonempty ∧ IsLinked L D ∧ P D
  have h₀ : {t₀} ∈ L.powerset.filter G := Finset.mem_filter.2
    ⟨by simpa, by simp, isLinked_singleton ht₀, h₁ t₀ ht₀⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h₀⟩
  obtain ⟨hDL, hDne, hlink, hPD⟩ := Finset.mem_filter.1 hD
  rw [Finset.mem_powerset] at hDL
  by_cases h : D = L
  · exact h ▸ hPD
  obtain ⟨t, ht, htD, e, het, heD, hcase⟩ := hL.exists_extension hlink hDL hDne h
  have := hmax (insert t D) (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.insert_subset ht hDL), Finset.insert_nonempty _ _,
      isLinked_insert hlink ht (hL.card_eq t ht) het heD,
      h₂ D hDL t ht htD e het heD hcase hPD⟩)
  rw [Finset.card_insert_of_notMem htD] at this
  omega

end IsSphereTriangles

end Canon.Pachner
