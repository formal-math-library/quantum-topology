/-
Fillings from spherical links after capping the boundary.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Filling
import Canon.Lemmas.DefectTQFT.PL.LinkChains

/-!
# Fillings from capped complexes

A complex `K` with a boundary `B` is a filling when the cone on `B` at a new vertex makes all
vertex links spheres and the links at the vertices of `B` are coneable relative to the vertices of
their boundaries.

* `DefectTQFT.RelChain.link_face`: a relative chain between the links of a face in `P`.
* `DefectTQFT.IsFilling.of_sphereLinks`: the criterion.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {P : Finset V} {K L B : Set (Finset V)} {o : V} {n : ℕ}

/-- A chain gives a chain between the links of a face in `P`. -/
theorem RelChain.link_face (h : RelChain P K L) (hK : IsFiniteComplex K) {s : Finset V}
    (hs : s ⊆ P) (hsK : s ∈ K) : RelChain P (Pachner.link K s) (Pachner.link L s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : ∀ M : Set (Finset V), Pachner.link M ∅ = M := fun M =>
      Set.ext fun t => by simp [Pachner.mem_link]
    rwa [e, e]
  | insert y s hy ih =>
    have hd : Disjoint s {y} := disjoint_singleton_right.2 hy
    rw [insert_eq, union_comm, ← link_link _ hd, ← link_link _ hd]
    refine (ih ((subset_insert y s).trans hs) (hK.mem_of_subset hsK (subset_insert y s))).link
      (hs (mem_insert_self y s)) ⟨hd, ?_⟩
    rwa [union_comm, ← insert_eq]

/-- The link in a cone of a face that avoids the apex. -/
theorem link_coneOn {d : V} {s : Finset V} (hd : d ∉ s) :
    Pachner.link (coneOn d L) s = coneOn d (Pachner.link L s) := by
  ext t
  rw [mem_coneOn, Pachner.mem_link, Pachner.mem_link, mem_coneOn,
    show (s ∪ t).erase d = s ∪ t.erase d by grind]
  exact and_congr_left' ⟨fun h => h.mono_right (erase_subset d t), fun h => disjoint_left.2
    fun x hx hxt => disjoint_left.1 h hx (mem_erase.2 ⟨fun e => hd (e ▸ hx), hxt⟩)⟩

/-- A relative chain between complexes with boundary in `P` keeps that boundary. -/
theorem RelChain.keepChain (h : RelChain P K L) (hB : ∀ t ∈ B, t ⊆ P) : KeepChain B K L := by
  refine h.lift id fun X Y hXY => ⟨hXY.1, hXY.2.imp ?_ ?_⟩
  · rintro ⟨A, Q, hAQ, hA, hQ, rfl⟩
    exact ⟨A, Q, hAQ, fun h => hA (hB _ h), fun h => hQ (hB _ h), rfl⟩
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨π, fun t ht x hx => hπ x (hB t ht hx), rfl⟩

/-- A complex is a filling of `B` when capping `B` by a cone gives spherical vertex links and the
links at the vertices of `B` are coneable with boundaries in the links in `B`. -/
theorem IsFilling.of_sphereLinks (hK : IsFiniteComplex K) (hB : IsFiniteComplex B)
    (hBK : B ⊆ K) (ho : ∀ t ∈ K, o ∉ t) (hX : Away.SphereLinks o (n + 1) (K ∪ coneOn o B))
    (hcone : ∀ v, {v} ∈ B → ∃ P : Finset V, IsConeable P (Pachner.link K {v}) ∧
      boundaryPart P (Pachner.link K {v}) = Pachner.link B {v}) :
    IsFilling n B K := by
  have hC := isFiniteComplex_coneOn hB o
  have hXfin : IsFiniteComplex (K ∪ coneOn o B) := by
    refine ⟨Or.inl hK.empty_mem, fun {s t} hs hts => hs.imp (fun h => hK.mem_of_subset h hts)
      fun h => hC.mem_of_subset h hts, ?_⟩
    obtain ⟨U, hU⟩ := hK.bounded
    obtain ⟨U', hU'⟩ := hC.bounded
    exact ⟨U ∪ U', fun t ht => ht.elim (fun h => (hU t h).trans subset_union_left)
      fun h => (hU' t h).trans subset_union_right⟩
  have hsph : ∀ t ∈ K, t.Nonempty →
      t.card ≤ n + 1 ∧ IsSphere (n + 1 - t.card) (Pachner.link (K ∪ coneOn o B) t) :=
    fun t ht hne => hX.isSphere_link hXfin n.succ_pos hne (ho t ht) (Or.inl ht)
  refine ⟨hK, hB, hBK, fun t ht => ?_, fun t ht htB => ?_, fun t ht hne => ?_, fun t ht hne => ?_⟩
  · rcases t.eq_empty_or_nonempty with rfl | hne
    exacts [Nat.zero_le _, (hsph t ht hne).1]
  · have hne : t.Nonempty := nonempty_iff_ne_empty.2 fun h => htB (h ▸ hB.empty_mem)
    have e : Pachner.link K t = Pachner.link (K ∪ coneOn o B) t := by
      ext s
      refine ⟨fun h => ⟨h.1, Or.inl h.2⟩, fun ⟨hd, h⟩ => ⟨hd, h.resolve_right fun h => htB ?_⟩⟩
      exact hB.mem_of_subset h fun x hx =>
        mem_erase.2 ⟨fun e => ho t ht (e ▸ hx), mem_union_left s hx⟩
    exact e ▸ (hsph t ht hne).2
  · obtain ⟨hcard, hs⟩ := hsph t (hBK ht) hne
    have hot := ho t (hBK ht)
    have hmem : {o} ∈ Pachner.link (K ∪ coneOn o B) t := by
      refine ⟨disjoint_singleton_right.2 hot, Or.inr ?_⟩
      rw [mem_coneOn, show (t ∪ {o}).erase o = t by grind]
      exact ht
    have e : Pachner.link (Pachner.link (K ∪ coneOn o B) t) {o} = Pachner.link B t := by
      ext s
      rw [link_link _ (disjoint_singleton_right.2 hot), Pachner.mem_link, Pachner.mem_link]
      constructor
      · rintro ⟨hd, h | h⟩
        · exact absurd (by simp) (ho _ h)
        · rw [mem_coneOn, show (t ∪ {o} ∪ s).erase o = t ∪ s by grind] at h
          exact ⟨hd.mono_left subset_union_left, h⟩
      · rintro ⟨hd, h⟩
        have hos : o ∉ t ∪ s := ho _ (hBK h)
        refine ⟨disjoint_union_left.2 ⟨hd, disjoint_singleton_left.2 fun h' =>
          hos (mem_union_right t h')⟩, Or.inr ?_⟩
        rw [mem_coneOn, show (t ∪ {o} ∪ s).erase o = t ∪ s by grind]
        exact h
    have h1 : 1 ≤ n + 1 - t.card := (card_singleton o).symm.le.trans (hs.card_le hmem)
    refine ⟨by omega, ?_⟩
    have h2 := hs.hasSphereLinks o hmem
    rwa [e, show n + 1 - t.card - 1 = n - t.card by omega] at h2
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨P, ⟨d, hd, hch⟩, hbd⟩ := hcone v (hB.mem_of_subset ht (singleton_subset_iff.2 hv))
    have hvs : Disjoint {v} (t.erase v) := disjoint_singleton_left.2 (notMem_erase v t)
    have hts : {v} ∪ t.erase v = t := by rw [← insert_eq, insert_erase hv]
    have hs : t.erase v ∈ boundaryPart P (Pachner.link K {v}) :=
      hbd ▸ ⟨hvs, hts.symm ▸ ht⟩
    have hd' : d ∉ t.erase v := fun h => hd (hs.2 h)
    have hL : ∀ s ∈ Pachner.link B t, s ⊆ P := fun s hst => by
      rw [← hts, ← link_link B hvs, ← hbd] at hst
      exact subset_union_right.trans hst.2.2
    refine ⟨d, fun s hst hds => hd (hL s hst hds), ?_⟩
    have hK' : IsFiniteComplex (Pachner.link K {v}) :=
      hK.link (hK.mem_of_subset (hBK ht) (singleton_subset_iff.2 hv))
    have hfin : IsFiniteComplex (coneOn d (boundaryPart P (Pachner.link K {v}))) :=
      isFiniteComplex_coneOn (isFiniteComplex_boundaryPart hK' P) d
    have h := (hch.link_face hfin hs.2 (by rwa [mem_coneOn, erase_eq_of_notMem hd'])).keepChain hL
    rwa [link_coneOn hd', hbd, link_link B hvs, link_link K hvs, hts] at h

end DefectTQFT
