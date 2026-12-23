/-
Adding a point to an unordered tuple, and the splitting of families of tuples avoiding a neck.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Mathlib.GroupTheory.Perm.Fin

/-!
# Splitting tuples of points of two disjoint open sets

For disjoint open sets `U`, `W` of a space the unordered `(d + 1)`-tuples with `d` points in `U`
and one in `W` are an open copy of `Sym^d(U) × W`.  A connected family of tuples of points of
`U ∪ W` with one point in `W` at one parameter stays there and splits continuously.  In a
stabilised diagram this is the splitting of a disk that avoids the neck.

## Main results

* `FloerAnalysis.appendPoint`: the tuple with one more point; it is continuous and open.
* `FloerAnalysis.injOn_appendPoint`: it is injective on `Sym^d(U) × W`.
* `FloerAnalysis.exists_split`: the splitting of a connected family.
-/

open Topology Set SymmetricProductSpace

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The unordered tuple with the one more point `p.2` than the tuple `p.1`. -/
noncomputable def appendPoint (p : SymmetricProductSpace S d × S) :
    SymmetricProductSpace S (d + 1) :=
  mk (Fin.cons p.2 (Function.surjInv mk_surjective p.1))

/-- The points of a tuple with one more point. -/
theorem points_appendPoint (p : SymmetricProductSpace S d × S) :
    points (appendPoint p) = p.2 ::ₘ points p.1 := by
  rw [appendPoint, points_mk, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← Multiset.cons_coe]
  rw [← points_mk, Function.surjInv_eq mk_surjective]

/-- Adding a point to the image of an ordered tuple is the image of the longer tuple. -/
theorem appendPoint_mk (p : Fin d → S) (x : S) : appendPoint (mk p, x) = mk (Fin.cons x p) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_appendPoint, points_mk, points_mk, List.ofFn_succ, ← Multiset.cons_coe]
  simp

/-- Adding a point is continuous. -/
theorem continuous_appendPoint : Continuous (appendPoint (S := S) (d := d)) := by
  refine ((isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff).1 ?_
  refine (mk.continuous.comp (continuous_snd.finCons continuous_fst)).congr fun p => ?_
  exact (appendPoint_mk p.1 p.2).symm

/-- Adding a point is an open map. -/
theorem isOpenMap_appendPoint : IsOpenMap (appendPoint (S := S) (d := d)) := by
  intro V hV
  let e : S × (Fin d → S) → (Fin (d + 1) → S) := fun p => Fin.cons p.1 p.2
  have he : IsOpenMap e := IsOpenMap.of_inverse (f' := fun q => (q 0, Fin.tail q))
    ((continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ))
    (fun q => Fin.cons_self_tail q) (fun p => by simp [e])
  have hi : appendPoint '' V = mk '' (e '' ((fun p : S × (Fin d → S) => (mk p.2, p.1)) ⁻¹' V)) := by
    ext s
    constructor
    · rintro ⟨⟨t, x⟩, h, rfl⟩
      obtain ⟨q, rfl⟩ := mk_surjective t
      exact ⟨e (x, q), ⟨(x, q), h, rfl⟩, (appendPoint_mk q x).symm⟩
    · rintro ⟨-, ⟨⟨x, q⟩, h, rfl⟩, rfl⟩
      exact ⟨(mk q, x), h, appendPoint_mk q x⟩
  rw [hi]
  exact isOpenMap_mk _ (he _ (hV.preimage ((mk.continuous.comp continuous_snd).prodMk
    continuous_fst)))

/-- On tuples of points of `U` and a point of a set `W` disjoint from `U`, adding the point is
injective. -/
theorem injOn_appendPoint {U W : Set S} (h : Disjoint U W) :
    InjOn appendPoint {p : SymmetricProductSpace S d × S | (∀ x ∈ points p.1, x ∈ U) ∧ p.2 ∈ W} := by
  classical
  rintro ⟨s, x⟩ ⟨hs, hx⟩ ⟨t, y⟩ ⟨ht, hy⟩ he
  have he' := congrArg points he
  rw [points_appendPoint, points_appendPoint] at he'
  have hxy : x = y := by
    have : x ∈ y ::ₘ points t := he' ▸ Multiset.mem_cons_self x _
    exact (Multiset.mem_cons.1 this).resolve_right fun hmem =>
      disjoint_left.1 h (ht x hmem) hx
  subst hxy
  exact Prod.ext (SymmetricProductSpace.ext ((Multiset.cons_inj_right x).1 he')) rfl

open Classical in
/-- For disjoint open sets, the number of points of a tuple in the second is locally constant on
the tuples of points of the two sets. -/
theorem isOpen_setOf_countP_eq {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (h : Disjoint U W)
    (n : ℕ) : IsOpen {s : SymmetricProductSpace S d |
      (∀ x ∈ points s, x ∈ U ∪ W) ∧ (points s).countP (· ∈ W) = n} := by
  rw [← isQuotientMap_mk.isOpen_preimage, isOpen_iff_forall_mem_open]
  intro p hp
  let N : Fin d → Set S := fun k => if p k ∈ W then W else U
  have hN : ∀ q ∈ Set.univ.pi N, ∀ k, (q k ∈ W ↔ p k ∈ W) ∧ q k ∈ U ∪ W := by
    intro q hq k
    have hk : q k ∈ N k := hq k (mem_univ k)
    by_cases hkW : p k ∈ W
    · simp only [N, hkW, if_true] at hk
      exact ⟨iff_of_true hk hkW, Or.inr hk⟩
    · simp only [N, hkW, if_false] at hk
      exact ⟨iff_of_false (disjoint_left.1 h hk) hkW, Or.inl hk⟩
  refine ⟨Set.univ.pi N, fun q hq => ⟨?_, ?_⟩,
    isOpen_set_pi finite_univ fun k _ => by dsimp only [N]; split_ifs <;> assumption, ?_⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact (hN q hq k).2
  · rw [← hp.2, points_mk, points_mk, ← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.countP_map,
      Multiset.countP_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun k _ => (hN q hq k).1)
  · intro k _
    dsimp only [N]
    split_ifs with hkW
    · exact hkW
    · exact (hp.1 _ (mem_points_mk.2 ⟨k, rfl⟩)).resolve_right hkW

/-- A tuple of points of two sets with one point in the second is a tuple of points of
the first with a point of the second added. -/
theorem exists_eq_appendPoint {U W : Set S} [DecidablePred (· ∈ W)]
    {s : SymmetricProductSpace S (d + 1)}
    (hs : ∀ x ∈ points s, x ∈ U ∪ W) (h1 : (points s).countP (· ∈ W) = 1) :
    ∃ p : SymmetricProductSpace S d × S,
      appendPoint p = s ∧ (∀ x ∈ points p.1, x ∈ U) ∧ p.2 ∈ W := by
  obtain ⟨x, hx, hxW⟩ := Multiset.countP_pos.1 (by omega : 0 < (points s).countP (· ∈ W))
  obtain ⟨q, rfl⟩ := mk_surjective s
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
  refine ⟨(mk (q ∘ k.succAbove), q k), ?_, ?_, hxW⟩
  · rw [appendPoint_mk]
    refine (mk_eq_mk_iff _ _).2 ⟨k.cycleRange, ?_⟩
    rw [Fin.cons_comp_cycleRange]
    exact (Fin.insertNth_self_removeNth k q).symm
  · intro y hy
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hy
    refine (hs _ (mem_points_mk.2 ⟨_, rfl⟩)).resolve_right fun hjW => ?_
    rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map] at h1
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h1
    have e1 : k ∈ Multiset.filter (fun i => q i ∈ W) Finset.univ.val := by simp [hxW]
    have e2 : k.succAbove j ∈ Multiset.filter (fun i => q i ∈ W) Finset.univ.val := by
      simpa using hjW
    rw [ha, Multiset.mem_singleton] at e1 e2
    exact k.succAbove_ne j (e2.trans e1.symm)

/-- A connected family of tuples of points of two disjoint open sets `U`, `W`, with exactly one
point in `W` at one parameter, splits continuously into a family of tuples of points of `U` and a
family of points of `W`. -/
theorem exists_split {U W : Set S} [DecidablePred (· ∈ W)] (hU : IsOpen U) (hW : IsOpen W)
    (h : Disjoint U W)
    {K : Type*} [TopologicalSpace K] [PreconnectedSpace K]
    (u : C(K, SymmetricProductSpace S (d + 1))) (hu : ∀ z, ∀ x ∈ points (u z), x ∈ U ∪ W)
    {z₀ : K} (hz₀ : (points (u z₀)).countP (· ∈ W) = 1) :
    ∃ (u₁ : C(K, SymmetricProductSpace S d)) (u₂ : C(K, S)),
      ∀ z, u z = appendPoint (u₁ z, u₂ z) ∧ (∀ x ∈ points (u₁ z), x ∈ U) ∧ u₂ z ∈ W := by
  classical
  have hcount : ∀ z, (points (u z)).countP (· ∈ W) = 1 := by
    have hloc : IsLocallyConstant fun z => (points (u z)).countP (· ∈ W) := by
      refine IsLocallyConstant.iff_isOpen_fiber.2 fun n => ?_
      convert (isOpen_setOf_countP_eq hU hW h n).preimage u.continuous using 1
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun e => ⟨hu z, by rw [← e]; congr 1⟩, fun e => by rw [← e.2]; congr 1⟩
    exact fun z => (hloc.apply_eq_of_preconnectedSpace z z₀).trans hz₀
  choose f hf hfU hfW using fun z => exists_eq_appendPoint (hu z) (hcount z)
  let A : Set (SymmetricProductSpace S d × S) := {p | (∀ x ∈ points p.1, x ∈ U) ∧ p.2 ∈ W}
  have hA : IsOpen A := (isOpen_setOf_forall_mem hU).prod hW
  have hcont : Continuous f := by
    refine continuous_def.2 fun V hV => ?_
    have hVA : f ⁻¹' V = u ⁻¹' (appendPoint '' (V ∩ A)) := by
      ext z
      refine ⟨fun hz => ⟨f z, ⟨hz, hfU z, hfW z⟩, hf z⟩, ?_⟩
      rintro ⟨p, ⟨hpV, hpA⟩, hp⟩
      have : p = f z := injOn_appendPoint h hpA ⟨hfU z, hfW z⟩ (hp.trans (hf z).symm)
      rw [this] at hpV
      exact hpV
    rw [hVA]
    exact (isOpenMap_appendPoint _ (hV.inter hA)).preimage u.continuous
  exact ⟨⟨fun z => (f z).1, continuous_fst.comp hcont⟩,
    ⟨fun z => (f z).2, continuous_snd.comp hcont⟩, fun z => ⟨(hf z).symm, hfU z, hfW z⟩⟩

end FloerAnalysis
