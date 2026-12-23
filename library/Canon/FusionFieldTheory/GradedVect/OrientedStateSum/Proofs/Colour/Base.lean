/-
The compactly generated product of two CW complexes.
-/
import Canon.Lemmas.CWComplex.FiniteCompact
import Canon.Lemmas.CWComplex.Prod
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The base of the coloured structures

The product of two CW complexes, with the compactly generated topology, is a CW complex; a map
into it from a compactly generated space is continuous when its two components are.

## Main definitions and results

* `FusionFieldTheory.ColourBase X B`: the product with that topology.
* `FusionFieldTheory.ColourBase.continuous_mk`: the maps into it.
* `FusionFieldTheory.ColourBase.cwComplex`: the CW structure.
-/

open Metric Set Topology

universe u

noncomputable section

namespace FusionFieldTheory

/-- The product with the compactly generated topology. -/
def ColourBase (X B : Type) : Type :=
  X × B

namespace ColourBase

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]

instance : TopologicalSpace (ColourBase X B) :=
  TopologicalSpace.compactlyGenerated.{0} (X × B)

/-- A point with the given components. -/
def mk (x : X) (b : B) : ColourBase X B :=
  (x, b)

/-- The identity to the product. -/
def toProd : C(ColourBase X B, X × B) :=
  ⟨fun p => p, @continuous_from_compactlyGenerated (X × B) (X × B) _ _ id fun _ g => g.continuous⟩

/-- The component in the base of the structures. -/
def fst : C(ColourBase X B, X) :=
  ContinuousMap.fst.comp toProd

/-- The colour. -/
def snd : C(ColourBase X B, B) :=
  ContinuousMap.snd.comp toProd

/-- A map into the compactly generated product from a compactly generated space is continuous
when its components are. -/
theorem continuous_mk {Y : Type} [TopologicalSpace Y] [CompactlyGeneratedSpace Y] {f : Y → X}
    {g : Y → B} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => mk (f y) (g y) := by
  refine continuous_from_compactlyGeneratedSpace _ fun K _ _ _ h hh => ?_
  let S : CompHaus.{0} := CompHaus.of K
  let i : (T : CompHaus.{0}) × C(T, X × B) :=
    ⟨S, ⟨fun s => (f (h s), g (h s)), (hf.comp hh).prodMk (hg.comp hh)⟩⟩
  exact @Continuous.comp K ((j : (T : CompHaus.{0}) × C(T, X × B)) × j.fst) (X × B) _ _
    (TopologicalSpace.compactlyGenerated.{0} (X × B)) (fun s => ⟨i, s⟩) (fun z => z.1.2 z.2)
    continuous_coinduced_rng
    (continuous_sigmaMk (σ := fun i : (T : CompHaus.{0}) × C(T, X × B) => i.fst) (i := i))

instance [T2Space X] [T2Space B] : T2Space (ColourBase X B) :=
  T2Space.of_injective_continuous (f := toProd) (fun _ _ h => h) toProd.continuous

end ColourBase

open Topology.CWComplex

/-- A compact subset of a CW complex lies in finitely many open cells. -/
theorem exists_finite_cells_of_isCompact {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {K : Set X} (hK : IsCompact K) :
    ∃ s : Set (Σ n, RelCWComplex.cell (univ : Set X) n), s.Finite ∧
      K ⊆ ⋃ c ∈ s, RelCWComplex.closedCell c.1 c.2 := by
  classical
  let s : Set (Σ n, RelCWComplex.cell (univ : Set X) n) :=
    {c | (RelCWComplex.openCell c.1 c.2 ∩ K).Nonempty}
  have hp : ∀ c : s, ∃ x, x ∈ RelCWComplex.openCell c.1.1 c.1.2 ∩ K := fun c => c.2
  choose p hp using hp
  have hinj : Function.Injective p := fun c d h => by
    by_contra hne
    exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne fun he => hne (Subtype.ext he))
      (hp c).1 (h ▸ (hp d).1)
  have hclosed : ∀ t : Set s, IsClosed (p '' t) := by
    intro t
    rw [CWComplex.closed (univ : Set X) _ (subset_univ _)]
    intro n j
    refine Set.Finite.isClosed ?_
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n j
    have hfin : (insert (⟨n, j⟩ : Σ m, RelCWComplex.cell (univ : Set X) m)
        (⋃ m ∈ Finset.range n, (fun i => (⟨m, i⟩ : Σ m, RelCWComplex.cell (univ : Set X) m)) ''
          (I m : Set _))).Finite :=
      ((Finset.finite_toSet _).biUnion fun m _ => (Finset.finite_toSet (I m)).image _).insert _
    refine ((hfin.preimage Subtype.val_injective.injOn).image p).subset ?_
    rintro _ ⟨⟨c, -, rfl⟩, hc⟩
    refine ⟨c, ?_, rfl⟩
    rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hc
    have huniq : ∀ (m : ℕ) (i : RelCWComplex.cell (univ : Set X) m),
        p c ∈ RelCWComplex.openCell m i → (c : Σ m, _) = ⟨m, i⟩ := fun m i hi => by
      by_contra hne
      exact disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne hne) (hp c).1 hi
    rcases hc with hc | hc
    · obtain ⟨m, hm, i, hi, hci⟩ : ∃ m, m < n ∧ ∃ i ∈ I m,
          p c ∈ RelCWComplex.openCell (C := (univ : Set X)) m i := by
        simpa only [mem_iUnion, exists_prop] using hI hc
      exact Or.inr (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, i, hi, (huniq m i hci).symm⟩)
    · exact Or.inl (huniq n j hc)
  have hrange : IsClosed (range p) := image_univ ▸ hclosed univ
  have hdisc : DiscreteTopology (range p) := by
    rw [discreteTopology_iff_forall_isClosed]
    intro t
    have h : IsClosed (Subtype.val '' t : Set X) := by
      have h' : (Subtype.val '' t : Set X) = p '' (p ⁻¹' (Subtype.val '' t)) := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2]
        rintro _ ⟨x, -, rfl⟩
        exact x.2
      rw [h']
      exact hclosed _
    rw [← preimage_image_eq t Subtype.val_injective]
    exact h.preimage continuous_subtype_val
  have hfin : (range p).Finite :=
    (hK.of_isClosed_subset hrange (range_subset_iff.2 fun c => (hp c).2)).finite ⟨hdisc⟩
  have := hfin.to_subtype
  have hs : s.Finite := Set.finite_coe_iff.1 (Finite.of_injective
    (fun c => (⟨p c, mem_range_self c⟩ : range p)) fun c d h => hinj (congrArg Subtype.val h))
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨n, j, hj⟩ : ∃ n j, x ∈ RelCWComplex.openCell (C := (univ : Set X)) n j := by
    have h : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
        RelCWComplex.openCell (C := (univ : Set X)) n j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      trivial
    simpa only [mem_iUnion] using h
  exact mem_iUnion₂.2 ⟨⟨n, j⟩, ⟨x, hj, hx⟩, RelCWComplex.openCell_subset_closedCell n j hj⟩

namespace ColourBase

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X] [T2Space B]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set B)]

/-- The characteristic maps: those of the product. -/
def cellMap (k : ℕ) (c : CellPair X B k) : PartialEquiv (Fin k → ℝ) (ColourBase X B) :=
  prodMap k c

/-- The CW structure of the compactly generated product. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (ColourBase X B)) where
  cell := CellPair X B
  map := cellMap
  source_eq := prodMap_source
  continuousOn k c := by
    have hc := prodMap_continuousOn k c
    have : CompactSpace (closedBall (0 : Fin k → ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_mk
      (continuous_fst.comp (continuousOn_iff_continuous_domRestrict.1 hc))
      (continuous_snd.comp (continuousOn_iff_continuous_domRestrict.1 hc))
  continuousOn_symm k c :=
    (prodMap_continuousOn_symm k c).comp toProd.continuous.continuousOn fun _ h => h
  pairwiseDisjoint' := prodMap_pairwiseDisjoint
  mapsTo' k c := by
    classical
    obtain ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, hk⟩ := c
    subst hk
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set X)) m i
    obtain ⟨J, hJ⟩ := CWComplex.mapsTo (C := (univ : Set B)) n j
    let s : Set ((Σ m, RelCWComplex.cell (univ : Set X) m) ×
        (Σ n, RelCWComplex.cell (univ : Set B) n)) :=
      ((⋃ m' ∈ Finset.range m, Sigma.mk m' '' (I m' : Set _)) ×ˢ {⟨n, j⟩}) ∪
        ({⟨m, i⟩} ×ˢ ⋃ n' ∈ Finset.range n, Sigma.mk n' '' (J n' : Set _))
    have hs : s.Finite :=
      (((Finset.finite_toSet _).biUnion fun m' _ => (Finset.finite_toSet (I m')).image _).prod
        (finite_singleton _)).union ((finite_singleton _).prod
          ((Finset.finite_toSet _).biUnion fun n' _ => (Finset.finite_toSet (J n')).image _))
    refine ⟨fun l => (hs.preimage (f := fun d : CellPair X B l => d.1)
      Subtype.val_injective.injOn).toFinset, fun v hv => ?_⟩
    rw [← prodSplit_preimage_sphere (⟨(⟨m, i⟩, ⟨n, j⟩), rfl⟩ : CellPair X B (m + n))] at hv
    simp only [mem_iUnion, exists_prop, Finite.mem_toFinset, mem_preimage]
    rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨m', hm', i', hi', hmem⟩ := by simpa only [mem_iUnion, exists_prop] using hI ha
      refine ⟨m' + n, by omega, ⟨(⟨m', i'⟩, ⟨n, j⟩), rfl⟩, Or.inl ⟨mem_iUnion₂.2
        ⟨m', Finset.mem_range.2 hm', i', hi', rfl⟩, rfl⟩, ?_⟩
      change _ ∈ prodMap (m' + n) _ '' closedBall 0 1
      rw [prodMap_image_closedBall]
      exact ⟨hmem, mem_image_of_mem _ hb⟩
    · obtain ⟨n', hn', j', hj', hmem⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hb
      refine ⟨m + n', by omega, ⟨(⟨m, i⟩, ⟨n', j'⟩), rfl⟩, Or.inr ⟨rfl, mem_iUnion₂.2
        ⟨n', Finset.mem_range.2 hn', j', hj', rfl⟩⟩, ?_⟩
      change _ ∈ prodMap (m + n') _ '' closedBall 0 1
      rw [prodMap_image_closedBall]
      exact ⟨mem_image_of_mem _ ha, hmem⟩
  closed' A _ h := by
    classical
    refine isClosed_coinduced.2 (isClosed_sigma_iff.2 fun i => ?_)
    obtain ⟨S, g⟩ := i
    obtain ⟨s, hs, hsub⟩ := exists_finite_cells_of_isCompact
      (isCompact_range (continuous_fst.comp g.continuous))
    obtain ⟨t, ht, htub⟩ := exists_finite_cells_of_isCompact
      (isCompact_range (continuous_snd.comp g.continuous))
    have hF : IsClosed (⋃ c ∈ s ×ˢ t,
        A ∩ cellMap _ (⟨c, rfl⟩ : CellPair X B (c.1.1 + c.2.1)) '' closedBall 0 1) :=
      (hs.prod ht).isClosed_biUnion fun c _ => h _ _
    have hg : Continuous fun x : S => mk (g x).1 (g x).2 :=
      continuous_mk (continuous_fst.comp g.continuous) (continuous_snd.comp g.continuous)
    convert hF.preimage hg using 1
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hsub ⟨x, rfl⟩)
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (htub ⟨x, rfl⟩)
      refine mem_iUnion₂.2 ⟨(c, d), ⟨hc, hd⟩, hx, ?_⟩
      change (g x) ∈ prodMap _ _ '' closedBall 0 1
      rw [prodMap_image_closedBall]
      exact ⟨hxc, hxd⟩
    · obtain ⟨c, -, hxA, -⟩ := mem_iUnion₂.1 hx
      exact hxA
  union' := prodMap_union

end ColourBase

end FusionFieldTheory
