/-
A finite boundary circle of a simply connected surface is its whole boundary.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Levels
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The boundary circle of a disc

Modulo two, a closed walk in a simply connected complex bounds finitely many triangles.  If the
walk is a finite circle of the boundary of a surface, two triangles on an inner edge are both
among them or neither is, so with the connected links every triangle of the component is, and
every boundary edge of the component lies on the circle: the component is a disc.

## Main results

* `FinePattern.exists_chain_of_periodic`: a finite boundary circle bounds modulo two.
* `FinePattern.IsSurfaceComplex.sameCycle_of_periodic`: it is the whole boundary of its component.
-/

noncomputable section

namespace FinePattern

variable {V : Type} [DecidableEq V] {X : Type*} {K : Set (Finset V)} {b : X → V}
  {σ : Equiv.Perm X}

/-- The edges of a triangle modulo two. -/
def triangleBoundary (t : Finset V) : Finset V →₀ ZMod 2 :=
  ∑ e ∈ t.powersetCard 2, Finsupp.single e 1

/-- An edge counts once in the boundary of a triangle exactly if it is one of its edges. -/
theorem triangleBoundary_apply (t e : Finset V) :
    triangleBoundary t e = if e ∈ t.powersetCard 2 then 1 else 0 := by
  simp [triangleBoundary, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The three edges of a triangle. -/
theorem triangleBoundary_triple {a c d : V} (hac : a ≠ c) (hcd : c ≠ d) (had : a ≠ d) :
    triangleBoundary {a, c, d} =
      Finsupp.single {a, c} 1 + Finsupp.single {c, d} 1 + Finsupp.single {d, a} 1 := by
  have h : ({a, c, d} : Finset V).powersetCard 2 = {{a, c}, {c, d}, {d, a}} := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, h2⟩
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 h2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs.1 with rfl | rfl | rfl <;> rcases hs.2 with rfl | rfl | rfl <;>
        first | exact absurd rfl huw | simp [Finset.pair_comm]
    · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, hac, hcd, had.symm]
  have pair : ∀ {u w y : V}, y ≠ u → y ≠ w → ({u, w} : Finset V) ≠ {w, y} := fun {u w y} hu hw e => by
    have := e.symm.subset (show y ∈ ({w, y} : Finset V) by simp)
    simp [hu, hw] at this
  have h₁ : ({a, c} : Finset V) ≠ {c, d} := pair had.symm hcd.symm
  have h₂ : ({c, d} : Finset V) ≠ {d, a} := pair hac had
  have h₃ : ({a, c} : Finset V) ≠ {d, a} := (pair hcd hac.symm).symm
  rw [triangleBoundary, h, Finset.sum_insert (by simp [h₁, h₃]),
    Finset.sum_insert (by simp [h₂]), Finset.sum_singleton, add_assoc]

/-- **A finite circle of the boundary bounds modulo two.** -/
theorem exists_chain_of_periodic (hb : IsBoundary K b σ)
    (hsc : IsSimplyConnectedComplex.{0, 0} K) {x : X} {n : ℕ} (hn : (σ^[n]) x = x) :
    ∃ A : {t // t ∈ K ∧ t.card = 3} →₀ ZMod 2,
      (A.sum fun t r => r • triangleBoundary t.1) =
        ∑ i ∈ Finset.range n, Finsupp.single {b ((σ^[i]) x), b ((σ^[i + 1]) x)} 1 := by
  set bdry := fun t : {t // t ∈ K ∧ t.card = 3} => triangleBoundary t.1
  set M := Submodule.span (ZMod 2) (Set.range bdry)
  let q : (Finset V →₀ ZMod 2) →ₗ[ZMod 2] (Finset V →₀ ZMod 2) ⧸ M := M.mkQ
  obtain ⟨f, hf⟩ := hsc (Multiplicative ((Finset V →₀ ZMod 2) ⧸ M))
    (fun a c => Multiplicative.ofAdd (q (Finsupp.single {a, c} 1)))
    (fun a c _ _ => by
      rw [← ofAdd_add, Finset.pair_comm c a, ← map_add, ← Finsupp.single_add,
        show (1 : ZMod 2) + 1 = 0 from by decide, Finsupp.single_zero, map_zero, ofAdd_zero])
    (fun a c d hac hcd had ht => by
      have h3 : ({a, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
      rw [← ofAdd_add, ← ofAdd_add, ← map_add, ← map_add, ← triangleBoundary_triple hac hcd had,
        ofAdd_eq_one]
      exact (Submodule.Quotient.mk_eq_zero M).2
        (Submodule.subset_span ⟨⟨_, ht, h3⟩, rfl⟩))
  have step : ∀ i, q (Finsupp.single {b ((σ^[i]) x), b ((σ^[i + 1]) x)} 1) =
      (f (b ((σ^[i + 1]) x))).toAdd - (f (b ((σ^[i]) x))).toAdd := fun i => by
    rw [Function.iterate_succ_apply']
    have h := congrArg Multiplicative.toAdd (hf (b ((σ^[i]) x)) (b (σ ((σ^[i]) x)))
      (fun e => hb.apply_ne _ (hb.injective e).symm) (hb.edge_mem _))
    simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv] at h
    rw [h, neg_add_eq_sub]
  have hmem : (∑ i ∈ Finset.range n,
      Finsupp.single ({b ((σ^[i]) x), b ((σ^[i + 1]) x)} : Finset V) (1 : ZMod 2)) ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero M]
    show q _ = 0
    rw [map_sum, Finset.sum_congr rfl fun i _ => step i,
      Finset.sum_range_sub fun i => (f (b ((σ^[i]) x))).toAdd, hn, Function.iterate_zero_apply,
      sub_self]
  exact Finsupp.mem_span_range_iff_exists_finsupp.1 hmem

/-- Two equal pairs of different elements. -/
private theorem pair_cases {a c u w : V} (e : ({a, c} : Finset V) = {u, w}) (h : a ≠ c) :
    (a = u ∧ c = w) ∨ (a = w ∧ c = u) := by
  have h₁ := e.subset (Finset.mem_insert_self a _)
  have h₂ := e.subset (show c ∈ _ by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  exacts [absurd rfl h, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd rfl h]

/-- Modulo two, two values with sum zero are equal. -/
private theorem eq_of_sum_two_eq_zero : ∀ a c : ZMod 2, a + c = 0 → a = c := by decide

/-- **A finite circle of the boundary is the whole boundary of its component**: every position
whose vertex is joined to it by edges is on it. -/
theorem IsSurfaceComplex.sameCycle_of_periodic (hS : IsSurfaceComplex K b σ)
    (hb : IsBoundary K b σ) (hsc : IsSimplyConnectedComplex.{0, 0} K) {x y : X}
    (hx : x ∈ Function.periodicPts σ)
    (hxy : Relation.ReflTransGen (EdgeRel K) (b x) (b y)) : σ.SameCycle x y := by
  classical
  set n := Function.minimalPeriod σ x with hn_def
  have hn0 : n ≠ 0 := (Function.minimalPeriod_pos_of_mem_periodicPts hx).ne'
  have hn : (σ^[n]) x = x := Function.iterate_minimalPeriod
  have hmin : ∀ i < n, ∀ j < n, (σ^[i]) x = (σ^[j]) x → i = j := fun i hi j hj e =>
    Function.iterate_injOn_Iio_minimalPeriod hi hj e
  obtain ⟨A, hA⟩ := exists_chain_of_periodic hb hsc hn
  -- the value of the chain at a triangle, and of the circle at an edge
  let val : Finset V → ZMod 2 := fun t => if h : t ∈ K ∧ t.card = 3 then A ⟨t, h⟩ else 0
  let circle : Finset V → ZMod 2 := fun e => (∑ i ∈ Finset.range n,
    Finsupp.single ({b ((σ^[i]) x), b ((σ^[i + 1]) x)} : Finset V) (1 : ZMod 2)) e
  have tri : ∀ {a c d}, d ∈ trianglesAt K a c → a ≠ c →
      (({a, c, d} : Finset V) ∈ K ∧ ({a, c, d} : Finset V).card = 3) := fun hd hac =>
    ⟨hd.2.2, by
      rw [Finset.card_insert_of_notMem (by simp [hac, hd.1.symm]), Finset.card_pair hd.2.1.symm]⟩
  have eval : ∀ {a c}, a ≠ c → ∀ {T : Finset V}, (↑T : Set V) = trianglesAt K a c →
      circle {a, c} = ∑ d ∈ T, val {a, c, d} := by
    intro a c hac T hT
    show _ = _
    simp only [circle]
    rw [← hA, Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, triangleBoundary_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ← Finset.sum_filter]
    have mem : ∀ {d}, d ∈ T → d ∈ trianglesAt K a c := fun h => hT.subset (Finset.mem_coe.2 h)
    refine (Finset.sum_bij_ne_zero (fun d hd _ => ⟨{a, c, d}, tri (mem hd) hac⟩) ?_ ?_ ?_ ?_).symm
    · intro d hd hne
      refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ?_, ?_⟩
      · simp only [val, dif_pos (tri (mem hd) hac)] at hne
        exact hne
      · simp [Finset.mem_powersetCard, Finset.insert_subset_iff, hac]
    · intro d hd _ d' hd' _ e
      have h : d ∈ ({a, c, d'} : Finset V) := by
        have e' : ({a, c, d} : Finset V) = {a, c, d'} := congrArg Subtype.val e
        rw [← e']
        simp
      have hd₁ := mem hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact (h.resolve_left hd₁.1).resolve_left hd₁.2.1
    · rintro ⟨t, ht⟩ hmem hne
      obtain ⟨-, hsub, -⟩ : _ ∧ ({a, c} : Finset V) ⊆ t ∧ _ := by
        simpa [Finset.mem_powersetCard] using Finset.mem_filter.1 hmem
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show ((t.erase a).erase c).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hac.symm, hsub.2⟩),
          Finset.card_erase_of_mem hsub.1, ht.2])
      have hd' : d ∈ (t.erase a).erase c := by rw [hd]; simp
      simp only [Finset.mem_erase, ne_eq] at hd'
      have he : t = {a, c, d} := by
        rw [← hd, Finset.insert_erase (Finset.mem_erase.2 ⟨hac.symm, hsub.2⟩),
          Finset.insert_erase hsub.1]
      have hdT : d ∈ T := by
        rw [← Finset.mem_coe, hT]
        exact ⟨hd'.2.1, hd'.1, he ▸ ht.1⟩
      refine ⟨d, hdT, ?_, Subtype.ext he.symm⟩
      show val {a, c, d} ≠ 0
      rw [← he]
      simp only [val, dif_pos ht]
      exact hne
    · intro d hd _
      simp [val, dif_pos (tri (mem hd) hac)]
  have edge : ∀ z i, i < n → ({b z, b (σ z)} : Finset V) = {b ((σ^[i]) x), b ((σ^[i + 1]) x)} →
      z = (σ^[i]) x := fun z i _ e => by
    rw [Function.iterate_succ_apply'] at e
    exact hb.pair_injective e
  have one : circle {b x, b (σ x)} = 1 := by
    simp only [circle, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn0))
      fun i hi hi0 => Finsupp.single_eq_of_ne fun e => hi0 (hmin i (Finset.mem_range.1 hi) 0
        (Nat.pos_of_ne_zero hn0) (edge x i (Finset.mem_range.1 hi) e).symm)]
    simp
  have off : ∀ e, (∀ i < n, e ≠ ({b ((σ^[i]) x), b ((σ^[i + 1]) x)} : Finset V)) → circle e = 0 :=
    fun e he => by
      simp only [circle, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (he i (Finset.mem_range.1 hi))
  -- two triangles on one edge have one value
  have pair : ∀ {a c d d'}, a ≠ c → d ∈ trianglesAt K a c → d' ∈ trianglesAt K a c →
      val {a, c, d} = val {a, c, d'} := by
    intro a c d d' hac hd hd'
    rcases eq_or_ne d d' with rfl | hne
    · rfl
    have hK : ({a, c} : Finset V) ∈ K := hS.closed _ hd.2.2 (tri hd hac).2 _
      (by simp [Finset.insert_subset_iff]) (Finset.card_pair hac)
    have hinner : ∀ z, ({a, c} : Finset V) ≠ {b z, b (σ z)} := by
      intro z e
      obtain ⟨d₀, hd₀⟩ := Set.encard_eq_one.1 (hS.boundary z)
      have hsame : trianglesAt K a c = trianglesAt K (b z) (b (σ z)) := by
        rcases pair_cases e hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact trianglesAt_comm K _ _
      rw [hsame, hd₀] at hd hd'
      exact hne (hd.trans hd'.symm)
    have hset : (↑({d, d'} : Finset V) : Set V) = trianglesAt K a c := by
      rw [Finset.coe_pair]
      exact Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _)
        (Set.insert_subset hd (Set.singleton_subset_iff.2 hd'))
        (by rw [hS.interior a c hac hK hinner, Set.encard_pair hne])
    have h := eval hac hset
    rw [Finset.sum_pair hne, off _ fun i _ => by
      rw [Function.iterate_succ_apply']; exact hinner _] at h
    exact eq_of_sum_two_eq_zero _ _ h.symm
  -- one value at all triangles of a vertex
  have star : ∀ a (c c' : {c // a ≠ c ∧ ({a, c} : Finset V) ∈ K}),
      (linkGraph K a).Reachable c c' → ∀ {d d'}, d ∈ trianglesAt K a c.1 →
      d' ∈ trianglesAt K a c'.1 → val {a, c.1, d} = val {a, c'.1, d'} := by
    intro a c c' h
    obtain ⟨w⟩ := h
    induction w with
    | @nil u => exact fun hd hd' => pair u.2.1 hd hd'
    | @cons u v _ huv _ ih =>
      intro d d' hd hd'
      have hv : v.1 ∈ trianglesAt K a u.1 :=
        ⟨v.2.1.symm, fun e => huv.1 (Subtype.ext e.symm), huv.2⟩
      have hu : u.1 ∈ trianglesAt K a v.1 :=
        ⟨u.2.1.symm, fun e => huv.1 (Subtype.ext e), by rw [Finset.pair_comm]; exact huv.2⟩
      rw [pair u.2.1 hd hv, show ({a, u.1, v.1} : Finset V) = {a, v.1, u.1} by
        rw [Finset.pair_comm u.1 v.1]]
      exact ih hu hd'
  -- all triangles of the component have the value at the circle
  obtain ⟨d₀, hd₀⟩ := Set.encard_eq_one.1 (hS.boundary x)
  have hxne : b x ≠ b (σ x) := fun e => hb.apply_ne x (hb.injective e).symm
  have hx1 : val {b x, b (σ x), d₀} = 1 := by
    have h := eval hxne (T := {d₀}) (by rw [Finset.coe_singleton, hd₀])
    rw [Finset.sum_singleton, one] at h
    exact h.symm
  have all : ∀ a, Relation.ReflTransGen (EdgeRel K) (b x) a →
      ∀ c, a ≠ c → ∀ d, d ∈ trianglesAt K a c → val {a, c, d} = 1 := by
    have atVertex : ∀ a c c', a ≠ c → a ≠ c' → ∀ {d d'}, d ∈ trianglesAt K a c →
        d' ∈ trianglesAt K a c' → val {a, c, d} = val {a, c', d'} := fun a c c' h h' d d' hd hd' =>
      star a ⟨c, h, hS.closed _ hd.2.2 (tri hd h).2 _ (by simp [Finset.insert_subset_iff])
          (Finset.card_pair h)⟩
        ⟨c', h', hS.closed _ hd'.2.2 (tri hd' h').2 _ (by simp [Finset.insert_subset_iff])
          (Finset.card_pair h')⟩ (hS.link a _ _) hd hd'
    intro a ha
    induction ha with
    | refl =>
      intro c hc d hd
      rw [atVertex _ c (b (σ x)) hc hxne hd (show d₀ ∈ _ by rw [hd₀]; rfl)]
      exact hx1
    | @tail u w _ huw ih =>
      intro c hc d hd
      obtain ⟨hne, hK⟩ := huw
      obtain ⟨d₁, hd₁⟩ : (trianglesAt K u w).Nonempty := by
        rw [← Set.one_le_encard_iff_nonempty]
        by_cases hz : ∃ z, ({u, w} : Finset V) = {b z, b (σ z)}
        · obtain ⟨z, hz⟩ := hz
          rcases pair_cases hz hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hS.boundary z).ge
          · rw [trianglesAt_comm]
            exact (hS.boundary z).ge
        · rw [hS.interior u w hne hK fun z e => hz ⟨z, e⟩]
          norm_num
      rw [atVertex w c u hc hne.symm hd (trianglesAt_comm K u w ▸ hd₁),
        show ({w, u, d₁} : Finset V) = {u, w, d₁} by rw [Finset.insert_comm]]
      exact ih w hne d₁ hd₁
  obtain ⟨d₁, hd₁⟩ := Set.encard_eq_one.1 (hS.boundary y)
  have hyne : b y ≠ b (σ y) := fun e => hb.apply_ne y (hb.injective e).symm
  have hy := eval hyne (T := {d₁}) (by rw [Finset.coe_singleton, hd₁])
  rw [Finset.sum_singleton, all _ hxy _ hyne d₁ (by rw [hd₁]; rfl)] at hy
  by_contra hno
  refine one_ne_zero (hy.symm.trans (off _ fun i hi e => hno ?_))
  rw [edge y i hi e, ← Equiv.Perm.coe_pow]
  exact ⟨i, by rw [zpow_natCast]⟩

end FinePattern

end
