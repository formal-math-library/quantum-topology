import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Orbifold.DualSplit
import Canon.Lemmas.DefectTQFT.Orbifold.LinkModel

/-!
# The local models of an orbifold datum

For an orbifold datum the decorated dual of an oriented filling is modelled on the defect data
at each simplex off the boundary, and so is that of an oriented closed complex of one dimension
less as an end: the comparison complexes are the whole boundary of the simplex, which the datum
asks to be modelled, and the common boundary of the sides of the move at one facet, which is the
boundary of a simplex of one dimension less.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.OrbifoldDatum.isModelledAt_natDual_zero`: the models off the boundary.
* `DefectTQFT.OrbifoldDatum.isModelledAt_natDual_one`: the models in the ends.
-/

noncomputable section

open Finset Pachner CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u w

/-- The whole boundary of the simplex, seen in `ℕ`. -/
theorem natFaces_simplexBoundaryBall_univ (n : ℕ) :
    natFaces (simplexBoundaryBall n univ) = boundary (range (n + 2)) := by
  ext t
  constructor
  · rintro ⟨s, rfl | ⟨hs, i, -, hi⟩, rfl⟩
    · simp only [mem_boundary, image_empty]
      exact ⟨empty_subset _, fun h => notMem_empty 0 (h (mem_range.2 (Nat.succ_pos _)))⟩
    · refine mem_boundary.2 ⟨fun x hx => ?_, fun h => hi ?_⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
        exact mem_range.2 j.isLt
      · obtain ⟨j, hj, e⟩ := mem_image.1 (h (mem_range.2 i.isLt))
        exact Fin.val_injective e ▸ hj
  · intro h
    obtain ⟨ht, hne⟩ := mem_boundary.1 h
    have e : ((univ : Finset (Fin (n + 2))).filter fun i : Fin (n + 2) => (i : ℕ) ∈ t).image
        Fin.val = t := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun hx => ⟨⟨x, mem_range.1 (ht hx)⟩, hx, rfl⟩⟩
    refine ⟨_, ?_, e⟩
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl (by simp)
    · obtain ⟨i, hi, hit⟩ := not_subset.1 hne
      exact Or.inr ⟨⟨⟨x, mem_range.1 (ht hx)⟩, by simpa using hx⟩, ⟨i, mem_range.1 hi⟩, mem_univ _,
        by simpa using hit⟩

/-- The common boundary of the sides of the move at the facet that omits `0`, seen in `ℕ`, is the
boundary of a simplex of one dimension less, one step up. -/
theorem natFaces_simplexBoundarySeam_zero (n : ℕ) :
    natFaces (simplexBoundarySeam n {0}) =
      Pachner.rename (· + 1) (boundary (range (n + 1))) := by
  ext t
  constructor
  · rintro ⟨s, rfl | ⟨⟨hs, j, hj, hjs⟩, -, i, hi, his⟩, rfl⟩
    · exact ⟨∅, mem_boundary.2 ⟨empty_subset _, fun h =>
        notMem_empty 0 (h (mem_range.2 (Nat.succ_pos _)))⟩, by simp⟩
    · rw [mem_singleton] at hj
      subst hj
      rw [mem_compl, mem_singleton] at hi
      have hpos : ∀ x ∈ s, 0 < (x : ℕ) := fun x hx =>
        Nat.pos_of_ne_zero fun h => hjs ((Fin.ext h : x = 0) ▸ hx)
      refine ⟨s.image fun x : Fin (n + 2) => (x : ℕ) - 1,
        mem_boundary.2 ⟨fun y hy => ?_, fun h => ?_⟩, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (by have := x.isLt; have := hpos x hx; omega)
      · have h0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        obtain ⟨x, hx, e⟩ := mem_image.1 (h (mem_range.2
          (show (i : ℕ) - 1 < n + 1 by have := i.isLt; omega)))
        exact his ((Fin.ext (show (x : ℕ) = i by have := hpos x hx; omega)) ▸ hx)
      · simp only [image_image]
        exact image_congr fun x hx => by
          have := hpos x hx
          simp only [Function.comp_apply]
          omega
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, hne⟩ := mem_boundary.1 hu
    have e : ((univ : Finset (Fin (n + 2))).filter
        fun i : Fin (n + 2) => (i : ℕ) ∈ u.image (· + 1)).image
        Fin.val = u.image (· + 1) := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨j, hj, e⟩ => e ▸ hj, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y + 1, by have := mem_range.1 (hu hy); omega⟩, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨_, ?_, e⟩
    rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl (by simp)
    · obtain ⟨i, hi, hiu⟩ := not_subset.1 hne
      have hx' := mem_range.1 (hu hx)
      have hi' := mem_range.1 hi
      have hne' : ((univ : Finset (Fin (n + 2))).filter fun i : Fin (n + 2) =>
          (i : ℕ) ∈ u.image (· + 1)).Nonempty :=
        ⟨⟨x + 1, by omega⟩, by simpa using hx⟩
      exact Or.inr ⟨⟨hne', 0, by simp, by simp⟩, hne', ⟨i + 1, by omega⟩,
        by simp [Fin.ext_iff], by simpa using hiu⟩

namespace OrbifoldDatum

variable {n : ℕ} {D : DefectData.{u} n} {k : Type w} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] (A : OrbifoldDatum Z)

/-- The decorated dual of the whole boundary of the simplex, on `ℕ`. -/
theorem sphereComplex_eq_natDual (ε : ℤˣ) :
    A.toOrbifoldLabels.sphereComplex ε =
      A.toOrbifoldLabels.natDual 0 (boundary (range (n + 2)))
        (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (natSign fun F => ε * (-1) ^ ((range (n + 2) \ F).sum id)) := by
  refine (A.toOrbifoldLabels.dualComplex_eq_natDual _ _ ?_
    (natSign fun F => ε * (-1) ^ ((range (n + 2) \ F).sum id)) fun l => ?_).trans ?_
  · rw [natFaces_simplexBoundaryBall_univ]
    exact isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _))
  · have e : range (n + 2) \ (l.map Fin.val).toFinset =
        (univ \ l.toFinset).image Fin.val := by
      ext x
      simp only [mem_sdiff, mem_range, List.mem_toFinset, List.mem_map, mem_image, mem_univ,
        true_and, not_exists, not_and]
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨x, h⟩, fun hm => h' _ hm rfl, rfl⟩,
        fun ⟨j, hj, e⟩ =>
          ⟨e ▸ j.isLt, fun a ha ha' => hj (Fin.val_injective (ha'.trans e.symm) ▸ ha)⟩⟩
    rw [natSign, inversions_map (Fin.val_strictMono.strictMonoOn _), e, listingSign,
      simplexBoundaryOrientation, sort_toFinset,
      inversions_eq_zero (Finset.pairwise_sort _ _), sum_image fun a _ b _ h => Fin.val_injective h]
    rfl
  · simp only [natFaces_simplexBoundaryBall_univ]

/-- The decorated dual of the common boundary at the facet that omits `0`, on `ℕ`. -/
theorem seamComplex_zero_eq_natDual (ε : ℤˣ) :
    Set.InjOn (barycentreMap (· + 1)) (A.toOrbifoldLabels.natDual 1 (boundary (range (n + 1)))
        (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (natSign fun F => ε * (-1) ^ ((range (n + 1) \ F).sum id))).vertices ∧
      A.toOrbifoldLabels.seamComplex {0} ε =
        (A.toOrbifoldLabels.natDual 1 (boundary (range (n + 1)))
          (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
          (natSign fun F => ε * (-1) ^ ((range (n + 1) \ F).sum id))).map
            (barycentreMap (· + 1)) := by
  classical
  have hmono : StrictMono (· + 1 : ℕ → ℕ) := fun a b h => Nat.succ_lt_succ h
  set back : ℕ → ℕ := fun x => x - 1
  obtain ⟨o, hoc⟩ : ∃ o : List ℕ → ℤˣ,
      ∀ l : List (Fin (n + 2)), o (l.map Fin.val) = listingSign (seamSign n {0} ε) l :=
    ⟨Function.extend (List.map Fin.val) (listingSign (seamSign n {0} ε)) 1,
      (List.map_injective_iff.2 Fin.val_injective).extend_apply _ _⟩
  have hnat := A.toOrbifoldLabels.dualComplex_eq_natDual (c := 1) (simplexBoundarySeam n {0})
    (seamSign n {0} ε)
    (natFaces_simplexBoundarySeam_zero n ▸ (isFiniteComplex_boundary
      (nonempty_range_iff.2 (Nat.succ_ne_zero _))).rename _) o hoc
  obtain ⟨hinj, hmap⟩ := A.toOrbifoldLabels.natDual_rename (c := 1)
    (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero n)))
    (f := (· + 1)) hmono.injective.injOn (fun t _ => hmono.strictMonoOn _)
    (o := fun l => o (l.map (· + 1))) (o' := o) fun l _ => rfl
  have hcongr : A.toOrbifoldLabels.natDual 1 (boundary (range (n + 1)))
      (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (fun l => o (l.map (· + 1))) =
      A.toOrbifoldLabels.natDual 1 (boundary (range (n + 1)))
      (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
        (natSign fun F => ε * (-1) ^ ((range (n + 1) \ F).sum id)) := by
    refine A.toOrbifoldLabels.natDual_congr _ fun g hg hm hc => ?_
    obtain ⟨hsub, -⟩ := mem_boundary.1 hm
    have hlt : ∀ x ∈ g, x + 1 < n + 2 := fun x hx => by
      have := mem_range.1 (hsub (List.mem_toFinset.2 hx))
      omega
    set L : List (Fin (n + 2)) := g.pmap (fun x h => ⟨x + 1, h⟩) hlt
    have hL : L.map Fin.val = g.map (· + 1) := by
      simp [L, List.map_pmap, List.pmap_eq_map]
    have hinv : inversions L = inversions g := by
      rw [← inversions_map (f := Fin.val) (Fin.val_strictMono.strictMonoOn _), hL,
        inversions_map (hmono.strictMonoOn _)]
    have hcard : (range (n + 1) \ g.toFinset).card = 1 := by
      rw [card_sdiff_of_subset hsub, card_range, List.toFinset_card_of_nodup hg]
      omega
    obtain ⟨i, hi⟩ := card_eq_one.1 hcard
    have hi' : i < n + 1 :=
      mem_range.1 (mem_sdiff.1 (hi.symm ▸ mem_singleton_self i)).1
    have hmem : ∀ j : Fin (n + 2), j ∈ L.toFinset ↔ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ i + 1 := fun j => by
      have hiff : ∀ x : ℕ, x < n + 1 → (x ∈ g ↔ x ≠ i) := fun x hx => by
        have := congrArg (x ∈ ·) hi
        simp only [mem_sdiff, mem_range, List.mem_toFinset, mem_singleton, eq_iff_iff] at this
        tauto
      simp only [List.mem_toFinset, L, List.mem_pmap, Fin.ext_iff]
      constructor
      · rintro ⟨x, hx, e⟩
        have := (hiff x (by have := hlt x hx; omega)).1 hx
        omega
      · rintro ⟨h0, h1⟩
        have hj : (j : ℕ) - 1 < n + 1 := by have := j.isLt; omega
        exact ⟨(j : ℕ) - 1, (hiff _ hj).2 (by omega), by omega⟩
    set iF : Fin (n + 2) := ⟨i + 1, by omega⟩
    have hcompl : ({0} : Finset (Fin (n + 2)))ᶜ \ L.toFinset = {iF} := by
      ext j
      simp only [mem_sdiff, mem_compl, mem_singleton, hmem, Fin.ext_iff, iF, Fin.val_zero]
      omega
    have htot : (univ : Finset (Fin (n + 2))) \
        (iF :: L.toFinset.sort (· ≤ ·)).toFinset = {0} := by
      ext j
      simp only [List.toFinset_cons, sort_toFinset, mem_sdiff, mem_univ, true_and, mem_insert,
        hmem, mem_singleton, Fin.ext_iff, iF, Fin.val_zero]
      omega
    have hcount : (L.toFinset.sort (· ≤ ·)).countP (fun b => decide (b < iF)) = i := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((sort_nodup _ _).filter _),
        List.toFinset_filter, sort_toFinset]
      refine Eq.trans ?_ (card_range i)
      refine card_bij' (fun j _ => (j : ℕ) - 1) (fun x hx => ⟨x + 1, by
        have := mem_range.1 hx; omega⟩) ?_ ?_ ?_ ?_
      all_goals
        intro j hj
        simp only [mem_filter, hmem, decide_eq_true_eq, mem_range, Fin.lt_def, Fin.ext_iff,
          iF] at hj ⊢
        omega
    simp only [natSign]
    rw [← hL, hoc, listingSign, hinv, hi, sum_singleton, seamSign, hcompl, sort_singleton,
      List.singleton_append, simplexBoundaryOrientation, htot, sum_singleton, inversions,
      hcount, inversions_eq_zero (Finset.pairwise_sort _ _)]
    simp
  rw [hcongr] at hinj hmap
  refine ⟨hinj, (hnat.trans ?_).trans hmap⟩
  simp only [natFaces_simplexBoundarySeam_zero]

/-- The dual of an oriented complex is modelled on the defect data at each simplex off its
boundary that has a sphere as link. -/
theorem isModelledAt_natDual_zero {K : Set (Finset ℕ)} (hK : IsFiniteComplex K)
    {σ : Finset ℕ → ℤˣ} {ω : (Fin (n + 1) → ℕ) → ℤ} {s : Finset ℕ} (hs : s ∈ K) (hne : s.Nonempty)
    (hcard : s.card ≤ n + 1) (hlink : IsSphere (n + 1 - s.card) (Pachner.link K s))
    (h : IsCycleAround n K s σ ω) :
    StratifiedComplex.IsModelledAt D.adjacency (A.toOrbifoldLabels.natDual 0 K hK (natSign σ))
      (Finset.equivBitIndices.symm s) :=
  A.toOrbifoldLabels.isModelledAt_natDual rfl
    (fun ε v hv => by
      rw [← A.sphereComplex_eq_natDual] at hv ⊢
      exact A.isModelledAt ε v hv) hK hs hne hcard hlink h

/-- The dual of an oriented complex as an end is modelled on the defect data at each simplex
with a sphere as link. -/
theorem isModelledAt_natDual_one {N : ℕ} (hN : N + 1 = n) {K : Set (Finset ℕ)}
    (hK : IsFiniteComplex K) {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ} {s : Finset ℕ}
    (hs : s ∈ K) (hne : s.Nonempty) (hcard : s.card ≤ N + 1)
    (hlink : IsSphere (N + 1 - s.card) (Pachner.link K s)) (h : IsCycleAround N K s σ ω) :
    StratifiedComplex.IsModelledAt D.adjacency (A.toOrbifoldLabels.natDual 1 K hK (natSign σ))
      (Finset.equivBitIndices.symm s) := by
  refine A.toOrbifoldLabels.isModelledAt_natDual hN (fun ε v hv => ?_) hK hs hne hcard hlink h
  subst hN
  obtain ⟨hinj, hmap⟩ := A.seamComplex_zero_eq_natDual ε
  have hne₀ : ({0} : Finset (Fin (N + 1 + 2))) ≠ univ := fun h => by
    simpa using congrArg Finset.card h
  obtain ⟨E, -, -, hE, -⟩ := A.map_move {0} (singleton_nonempty _) hne₀ ε
  have hvert : barycentreMap (· + 1) v ∈ (A.toOrbifoldLabels.seamComplex {0} ε).vertices := by
    rw [hmap, StratifiedComplex.vertices_map hinj]
    exact Set.mem_image_of_mem _ hv
  have hm := E.isModelled _ (hE.symm ▸ hvert)
  rw [hE, hmap] at hm
  have hv' := singleton_subset_iff.2 (StratifiedComplex.mem_vertexFinset.2 hv)
  have hlab := StratifiedComplex.label_map_image hinj hv'
  rw [image_singleton] at hlab
  refine hm.of_equivalent hlab.symm (fun hT => ?_) ?_
  · obtain ⟨x, hx, hxc⟩ := hT
    have := (StratifiedComplex.orient_map_image hinj
      (⟨x, hlab.symm.trans hx, by simpa using hxc⟩ :
        StratifiedComplex.IsTop _ {v})).2
    rw [image_singleton] at this
    simpa [relabelSign, filter_singleton] using this.symm
  · rw [StratifiedComplex.link_map hinj hv]
    obtain ⟨e, -⟩ := StratifiedComplex.exists_iso_map _
      (hinj.mono StratifiedComplex.vertices_link_subset)
    exact ⟨e⟩

end OrbifoldDatum

end DefectTQFT

end
