/-
The generators of two families of circles one of whose circles meets only one circle of the other.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.Stab.Splitting
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Generators split at a circle that meets one partner

If the member `a i` of the family `a` meets no member of the family `b` other than `b j`, every
point of the two tori consists of a point of `a i ∩ b j` and a point of the tori of the two
families without these members.  With an added pair of basepoints `a i ∩ b j` has two points,
so the generators are two copies of those of the diagram without the pair.

## Main results

* `FloerAnalysis.BP.exists_mem_torus_appendPoint`: a point of a torus with one member split off.
* `FloerAnalysis.BP.existsUnique_split`: the splitting of a generator is unique.
* `FloerAnalysis.BP.appendPoint_mem_tori`: the converse.
-/

open Set SymmetricProductSpace HeegaardFloer

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- A point of the torus of `d + 1` sets is a point of one of them appended to a point of the
torus of the others. -/
theorem exists_mem_torus_appendPoint {γ : Fin (d + 1) → Set S}
    {s : SymmetricProductSpace S (d + 1)} (hs : s ∈ torus γ) (i : Fin (d + 1)) :
    ∃ x ∈ γ i, ∃ t ∈ torus (γ ∘ i.succAbove), appendPoint (t, x) = s := by
  obtain ⟨p, hp, rfl⟩ := hs
  refine ⟨p i, hp i, mk (p ∘ i.succAbove), ⟨p ∘ i.succAbove, fun k => hp _, rfl⟩, ?_⟩
  rw [appendPoint_mk]
  refine (mk_eq_mk_iff _ _).2 ⟨i.cycleRange, funext fun k => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩ <;> simp

/-- A point of one of `d + 1` sets appended to a point of the torus of the others lies in the
torus of all of them. -/
theorem appendPoint_mem_torus {γ : Fin (d + 1) → Set S} {i : Fin (d + 1)} {x : S}
    {t : SymmetricProductSpace S d} (hx : x ∈ γ i) (ht : t ∈ torus (γ ∘ i.succAbove)) :
    appendPoint (t, x) ∈ torus γ := by
  obtain ⟨p, hp, rfl⟩ := ht
  refine ⟨Fin.insertNth i x p, fun k => ?_, ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · simpa using hx
    · simpa using hp k
  · rw [appendPoint_mk]
    refine (mk_eq_mk_iff _ _).2 ⟨i.cycleRange.symm, funext fun k => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- Each entry of a point of a torus lies in one of the sets. -/
theorem mem_iUnion_of_mem_points {γ : Fin d → Set S} {s : SymmetricProductSpace S d}
    (hs : s ∈ torus γ) {x : S} (hx : x ∈ points s) : ∃ k, x ∈ γ k := by
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
  exact ⟨k, hp k⟩

variable {a b : Fin (d + 1) → Set S} {i j : Fin (d + 1)}

/-- A common point of the two tori is, in exactly one way, a point of `a i ∩ b j` appended to a
common point of the tori of the other sets, if `a i` misses all `b l` with `l ≠ j` and the
family `a` is pairwise disjoint. -/
theorem existsUnique_split (ha : Pairwise fun k l => Disjoint (a k) (a l))
    (honly : ∀ l, l ≠ j → Disjoint (a i) (b l)) {s : SymmetricProductSpace S (d + 1)}
    (hs : s ∈ torus a ∩ torus b) :
    ∃! p : SymmetricProductSpace S d × S, appendPoint p = s ∧ p.2 ∈ a i ∩ b j ∧
      p.1 ∈ torus (a ∘ i.succAbove) ∩ torus (b ∘ j.succAbove) := by
  obtain ⟨x, hx, t, ht, htx⟩ := exists_mem_torus_appendPoint hs.1 i
  obtain ⟨y, hy, u, hu, huy⟩ := exists_mem_torus_appendPoint hs.2 j
  have hpts : x ::ₘ points t = y ::ₘ points u := by
    have h := congrArg points (htx.trans huy.symm)
    rwa [points_appendPoint, points_appendPoint] at h
  have hxy : x = y := by
    rcases Multiset.mem_cons.1 (hpts ▸ Multiset.mem_cons_self x _) with h | h
    · exact h
    · obtain ⟨l, hl⟩ := mem_iUnion_of_mem_points hu h
      exact absurd hl (disjoint_left.1 (honly _ (Fin.succAbove_ne j l)) hx)
  subst hxy
  have htu : t = u := SymmetricProductSpace.ext ((Multiset.cons_inj_right x).1 hpts)
  subst htu
  refine ⟨(t, x), ⟨htx, ⟨hx, hy⟩, ht, hu⟩, ?_⟩
  rintro ⟨t', x'⟩ ⟨he, ⟨hx', -⟩, ht', -⟩
  have h := congrArg points (he.trans htx.symm)
  rw [points_appendPoint, points_appendPoint] at h
  have hxx : x' = x := by
    rcases Multiset.mem_cons.1 (h ▸ Multiset.mem_cons_self x' _) with h' | h'
    · exact h'
    · obtain ⟨l, hl⟩ := mem_iUnion_of_mem_points ht h'
      exact absurd hl (disjoint_left.1 (ha (Fin.succAbove_ne i l).symm) hx')
  subst hxx
  exact Prod.ext (SymmetricProductSpace.ext ((Multiset.cons_inj_right x').1 h)) rfl

/-- A point of `a i ∩ b j` appended to a common point of the tori of the other sets is a common
point of the two tori. -/
theorem appendPoint_mem_tori {x : S} {t : SymmetricProductSpace S d} (hx : x ∈ a i ∩ b j)
    (ht : t ∈ torus (a ∘ i.succAbove) ∩ torus (b ∘ j.succAbove)) :
    appendPoint (t, x) ∈ torus a ∩ torus b :=
  ⟨appendPoint_mem_torus hx.1 ht.1, appendPoint_mem_torus hx.2 ht.2⟩

end FloerAnalysis.BP
