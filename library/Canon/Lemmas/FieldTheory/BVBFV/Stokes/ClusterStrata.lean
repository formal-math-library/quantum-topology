/-
The clusters of a configuration and their nesting.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterLocus
import Mathlib.Data.Fintype.Sort

/-!
# Strata

A stratum is a set of bulk points and boundary points with at least one bulk point, to meet at
the boundary, or a set of at least two bulk points, to meet anywhere.  Every stratum has a depth;
a configuration in a stratum at which the cluster is not alone lies in a deeper one, and a
configuration given by an outer configuration of distinct points lies only in shallower ones
besides its own.

* `BVBFV.Stratum`: the strata, with `BVBFV.Stratum.depth`, `BVBFV.Stratum.locus` and
  `BVBFV.Stratum.genericLocus`.
* `BVBFV.Stratum.exists_deeper`: the nesting.
* `BVBFV.boundaryCollapse_notMem_locus`, `BVBFV.interiorCollapse_notMem_locus`: collapsed
  configurations lie in no other stratum as deep.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

/-- Bulk points, at least one, and boundary points, meeting at the boundary. -/
abbrev BoundaryStratum (k m : ℕ) : Type :=
  {T : Finset (Fin k) × Finset (Fin m) // T.1.Nonempty}

/-- At least two bulk points, meeting anywhere. -/
abbrev InteriorStratum (k : ℕ) : Type :=
  {T : Finset (Fin k) // 2 ≤ T.card}

/-- The strata. -/
abbrev Stratum (k m : ℕ) : Type :=
  BoundaryStratum k m ⊕ InteriorStratum k

/-- The bulk points of a stratum at the boundary, then the others, both increasing. -/
def BoundaryStratum.bulk (S : BoundaryStratum k m) :
    Fin (S.1.1.card - 1 + 1) ⊕ Fin (S.1.1ᶜ).card ≃ Fin k :=
  finSumEquivOfFinset (Nat.sub_add_cancel S.2.card_pos).symm rfl

/-- The boundary points of a stratum at the boundary, then the others, both increasing. -/
def BoundaryStratum.side (S : BoundaryStratum k m) :
    Fin S.1.2.card ⊕ Fin (S.1.2ᶜ).card ≃ Fin m :=
  finSumEquivOfFinset rfl rfl

/-- The points of a stratum in the interior, then the others, both increasing. -/
def InteriorStratum.points (S : InteriorStratum k) :
    Fin (S.1.card - 2 + 2) ⊕ Fin (S.1ᶜ).card ≃ Fin k :=
  finSumEquivOfFinset (Nat.sub_add_cancel S.2).symm rfl

theorem BoundaryStratum.bulk_inl_mem (S : BoundaryStratum k m) (i : Fin (S.1.1.card - 1 + 1)) :
    S.bulk (Sum.inl i) ∈ S.1.1 := by
  rw [BoundaryStratum.bulk, finSumEquivOfFinset_inl]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem BoundaryStratum.side_inl_mem (S : BoundaryStratum k m) (i : Fin S.1.2.card) :
    S.side (Sum.inl i) ∈ S.1.2 := by
  rw [BoundaryStratum.side, finSumEquivOfFinset_inl]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem InteriorStratum.points_inl_mem (S : InteriorStratum k) (i : Fin (S.1.card - 2 + 2)) :
    S.points (Sum.inl i) ∈ S.1 := by
  rw [InteriorStratum.points, finSumEquivOfFinset_inl]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem BoundaryStratum.bulk_inr_notMem (S : BoundaryStratum k m) (i : Fin (S.1.1ᶜ).card) :
    S.bulk (Sum.inr i) ∉ S.1.1 := by
  rw [BoundaryStratum.bulk, finSumEquivOfFinset_inr]
  exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem BoundaryStratum.side_inr_notMem (S : BoundaryStratum k m) (i : Fin (S.1.2ᶜ).card) :
    S.side (Sum.inr i) ∉ S.1.2 := by
  rw [BoundaryStratum.side, finSumEquivOfFinset_inr]
  exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem InteriorStratum.points_inr_notMem (S : InteriorStratum k) (i : Fin (S.1ᶜ).card) :
    S.points (Sum.inr i) ∉ S.1 := by
  rw [InteriorStratum.points, finSumEquivOfFinset_inr]
  exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem BoundaryStratum.bulk_symm (S : BoundaryStratum k m) {v : Fin k} (hv : v ∈ S.1.1) :
    ∃ i, S.bulk (Sum.inl i) = v := by
  obtain ⟨i | i, hi⟩ := S.bulk.surjective v
  · exact ⟨i, hi⟩
  · exact absurd (hi ▸ hv) (S.bulk_inr_notMem i)

theorem BoundaryStratum.side_symm (S : BoundaryStratum k m) {b : Fin m} (hb : b ∈ S.1.2) :
    ∃ i, S.side (Sum.inl i) = b := by
  obtain ⟨i | i, hi⟩ := S.side.surjective b
  · exact ⟨i, hi⟩
  · exact absurd (hi ▸ hb) (S.side_inr_notMem i)

theorem InteriorStratum.points_symm (S : InteriorStratum k) {v : Fin k} (hv : v ∈ S.1) :
    ∃ i, S.points (Sum.inl i) = v := by
  obtain ⟨i | i, hi⟩ := S.points.surjective v
  · exact ⟨i, hi⟩
  · exact absurd (hi ▸ hv) (S.points_inr_notMem i)

/-- The depth: twice the number of points, one more at the boundary. -/
def Stratum.depth : Stratum k m → ℕ
  | Sum.inl S => 2 * (S.1.1.card + S.1.2.card) + 1
  | Sum.inr S => 2 * S.1.card

variable (P : PolarisedManifold n)

/-- The configurations whose stratum meets. -/
def Stratum.locus : Stratum k m → Set ((Fin k → P.M) × (Fin m → P.N))
  | Sum.inl S => boundaryLocus P S.bulk S.side
  | Sum.inr S => interiorLocus P S.points

/-- The configurations whose stratum meets alone. -/
def Stratum.genericLocus : Stratum k m → Set ((Fin k → P.M) × (Fin m → P.N))
  | Sum.inl S => boundaryGenericLocus P S.bulk S.side
  | Sum.inr S => interiorGenericLocus P S.points

theorem Stratum.isClosed_locus (S : Stratum k m) : IsClosed (S.locus P) := by
  rcases S with S | S
  · exact isClosed_boundaryLocus P _ _
  · exact isClosed_interiorLocus P _

variable {P}

theorem mem_locus_inl_iff (S : BoundaryStratum k m) {z : (Fin k → P.M) × (Fin m → P.N)} :
    z ∈ Stratum.locus P (Sum.inl S) ↔ ∃ q, (𝓡∂ (n + 1)).IsBoundaryPoint q ∧
      (∀ v ∈ S.1.1, z.1 v = q) ∧ ∀ b ∈ S.1.2, P.incl (z.2 b) = q := by
  constructor
  · rintro ⟨hb, hv, hy⟩
    refine ⟨_, hb, fun v hvS => ?_, fun b hbS => ?_⟩
    · obtain ⟨i, rfl⟩ := S.bulk_symm hvS
      exact hv i
    · obtain ⟨i, rfl⟩ := S.side_symm hbS
      exact hy i
  · rintro ⟨q, hq, hv, hy⟩
    have h0 := hv _ (S.bulk_inl_mem 0)
    exact ⟨h0.symm ▸ hq, fun i => (hv _ (S.bulk_inl_mem i)).trans h0.symm,
      fun i => (hy _ (S.side_inl_mem i)).trans h0.symm⟩

theorem mem_locus_inr_iff (S : InteriorStratum k) {z : (Fin k → P.M) × (Fin m → P.N)} :
    z ∈ Stratum.locus P (Sum.inr S) ↔ ∀ v ∈ S.1, ∀ w ∈ S.1, z.1 v = z.1 w := by
  constructor
  · intro h v hv w hw
    obtain ⟨i, rfl⟩ := S.points_symm hv
    obtain ⟨i', rfl⟩ := S.points_symm hw
    exact (h i).trans (h i').symm
  · exact fun h i => h _ (S.points_inl_mem i) _ (S.points_inl_mem 0)

/-- **Nesting.** Where the cluster of a stratum is not alone a deeper stratum meets. -/
theorem Stratum.exists_deeper {S : Stratum k m} {z : (Fin k → P.M) × (Fin m → P.N)}
    (h : z ∈ S.locus P) (hg : z ∉ S.genericLocus P) :
    ∃ S' : Stratum k m, S.depth < S'.depth ∧ z ∈ S'.locus P := by
  classical
  rcases S with S | S
  · obtain ⟨q, hq, hv, hy⟩ := (mem_locus_inl_iff S).1 h
    have h0 := hv _ (S.bulk_inl_mem 0)
    simp only [Stratum.genericLocus, boundaryGenericLocus, mem_ofPred_eq, not_and_or, not_forall,
      not_not] at hg
    rcases hg with hg | ⟨i, hi⟩ | ⟨b, hb⟩
    · exact absurd h hg
    · refine ⟨Sum.inl ⟨(insert (S.bulk (Sum.inr i)) S.1.1, S.1.2), Finset.insert_nonempty _ _⟩,
        ?_, (mem_locus_inl_iff _).2 ⟨q, hq, Finset.forall_mem_insert _ _ _ |>.2
          ⟨hi.trans h0, hv⟩, hy⟩⟩
      simp only [Stratum.depth, Finset.card_insert_of_notMem (S.bulk_inr_notMem i)]
      omega
    · refine ⟨Sum.inl ⟨(S.1.1, insert (S.side (Sum.inr b)) S.1.2), S.2⟩, ?_,
        (mem_locus_inl_iff _).2 ⟨q, hq, hv, Finset.forall_mem_insert _ _ _ |>.2
          ⟨hb.trans h0, hy⟩⟩⟩
      simp only [Stratum.depth, Finset.card_insert_of_notMem (S.side_inr_notMem b)]
      omega
  · simp only [Stratum.genericLocus, interiorGenericLocus, mem_ofPred_eq, not_and_or, not_forall,
      not_not] at hg
    rcases hg with hg | hg | ⟨i, hi⟩
    · exact absurd h hg
    · have hq : (𝓡∂ (n + 1)).IsBoundaryPoint (z.1 (S.points (Sum.inl 0))) :=
        ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2 hg
      refine ⟨Sum.inl ⟨(S.1, ∅), (Finset.card_pos (s := S.1)).1 (by have := S.2; omega)⟩, ?_,
        (mem_locus_inl_iff _).2 ⟨_, hq, fun v hv =>
          (mem_locus_inr_iff S).1 h v hv _ (S.points_inl_mem 0), by simp⟩⟩
      simp only [Stratum.depth, Finset.card_empty]
      omega
    · refine ⟨Sum.inr ⟨insert (S.points (Sum.inr i)) S.1, S.2.trans
        (Finset.card_le_card (Finset.subset_insert _ _))⟩, ?_, (mem_locus_inr_iff _).2 ?_⟩
      · simp only [Stratum.depth, Finset.card_insert_of_notMem (S.points_inr_notMem i)]
        omega
      · have h' : ∀ v ∈ insert (S.points (Sum.inr i)) S.1,
            z.1 v = z.1 (S.points (Sum.inl 0)) := Finset.forall_mem_insert _ _ _ |>.2
          ⟨hi, fun v hv => (mem_locus_inr_iff S).1 h v hv _ (S.points_inl_mem 0)⟩
        exact fun v hv w hw => (h' v hv).trans (h' w hw).symm

/-- A configuration without a stratum has distinct bulk points off the boundary. -/
theorem injective_and_isInteriorPoint_of_notMem_locus {z : (Fin k → P.M) × (Fin m → P.N)}
    (h : ∀ S : Stratum k m, z ∉ S.locus P) :
    Injective z.1 ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (z.1 v) := by
  classical
  refine ⟨fun v w hvw => by_contra fun hne => h (Sum.inr ⟨{v, w}, by
    rw [Finset.card_pair hne]⟩) ((mem_locus_inr_iff _).2 ?_), fun v => by_contra fun hv =>
      h (Sum.inl ⟨({v}, ∅), Finset.singleton_nonempty v⟩) ((mem_locus_inl_iff _).2
        ⟨z.1 v, ((𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2 hv, by simp,
          by simp⟩)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro a (rfl | rfl) b (rfl | rfl) <;> simp [hvw]

/-- A configuration collapsed at the boundary lies in no other stratum as deep. -/
theorem boundaryCollapse_notMem_locus {S : BoundaryStratum k m}
    {x' : Fin (S.1.1ᶜ).card → P.M} {y' : Fin ((S.1.2ᶜ).card + 1) → P.N}
    (hx : Injective x') (hy : Injective y') (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x' v))
    {S' : Stratum k m} (hne : S' ≠ Sum.inl S)
    (hdepth : Stratum.depth (Sum.inl S : Stratum k m) ≤ S'.depth) :
    boundaryCollapse P S.bulk S.side x' y' ∉ S'.locus P := by
  classical
  set z := boundaryCollapse P S.bulk S.side x' y'
  have hzl : ∀ i, z.1 (S.bulk (Sum.inl i)) = P.incl (y' 0) := fun i => by
    simp [z, boundaryCollapse]
  have hzr : ∀ i, z.1 (S.bulk (Sum.inr i)) = x' i := fun i => by simp [z, boundaryCollapse]
  have hyl : ∀ i, z.2 (S.side (Sum.inl i)) = y' 0 := fun i => by simp [z, boundaryCollapse]
  have hyr : ∀ i, z.2 (S.side (Sum.inr i)) = y' i.succ := fun i => by
    simp [z, boundaryCollapse, Fin.tail]
  have hib : ∀ i y, x' i ≠ P.incl y := fun i y e =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint i)
      (e ▸ isBoundaryPoint_incl P y)
  intro hmem
  rcases S' with T | T
  · obtain ⟨q, hq, hv, hy'⟩ := (mem_locus_inl_iff T).1 hmem
    have hsub : T.1.1 ⊆ S.1.1 := fun v hvT => by
      obtain ⟨i | i, rfl⟩ := S.bulk.surjective v
      · exact S.bulk_inl_mem i
      · exact absurd ((hzr i).symm.trans (hv _ hvT) ▸ hq)
          (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint i))
    obtain ⟨v, hvT⟩ := T.2
    obtain ⟨i, rfl⟩ := S.bulk_symm (hsub hvT)
    have hq' : q = P.incl (y' 0) := (hv _ hvT).symm.trans (hzl i)
    have hsub2 : T.1.2 ⊆ S.1.2 := fun b hbT => by
      obtain ⟨b | b, rfl⟩ := S.side.surjective b
      · exact S.side_inl_mem b
      · have := hy' _ hbT
        rw [hyr, hq'] at this
        exact absurd (hy (P.isBoundary.2.1.injective this)) (Fin.succ_ne_zero b)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_card hsub2
    simp only [Stratum.depth] at hdepth
    refine hne (congrArg Sum.inl (Subtype.ext (Prod.ext ?_ ?_)))
    · exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · exact Finset.eq_of_subset_of_card_le hsub2 (by omega)
  · have hT := (mem_locus_inr_iff T).1 hmem
    have hsub : T.1 ⊆ S.1.1 := fun v hvT => by
      obtain ⟨i | i, rfl⟩ := S.bulk.surjective v
      · exact S.bulk_inl_mem i
      · exfalso
        obtain ⟨w, hwT, hne'⟩ := Finset.exists_mem_ne T.2 (S.bulk (Sum.inr i))
        obtain ⟨i' | i', rfl⟩ := S.bulk.surjective w
        · exact hib i (y' 0) ((hzr i).symm.trans ((hT _ hvT _ hwT).trans (hzl i')))
        · exact hne' (congrArg (fun a => S.bulk (Sum.inr a))
            (hx ((hzr i').symm.trans ((hT _ hwT _ hvT).trans (hzr i)))))
    have h1 := Finset.card_le_card hsub
    simp only [Stratum.depth] at hdepth
    omega

/-- A configuration collapsed in the interior lies in no other stratum as deep. -/
theorem interiorCollapse_notMem_locus {S : InteriorStratum k}
    {x' : Fin ((S.1ᶜ).card + 1) → P.M} {y : Fin m → P.N}
    (hx : Injective x') (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x' v))
    {S' : Stratum k m} (hne : S' ≠ Sum.inr S)
    (hdepth : Stratum.depth (Sum.inr S : Stratum k m) ≤ S'.depth) :
    interiorCollapse P S.points x' y ∉ S'.locus P := by
  classical
  set z := interiorCollapse P S.points x' y
  have hzl : ∀ i, z.1 (S.points (Sum.inl i)) = x' 0 := fun i => by
    simp [z, interiorCollapse]
  have hzr : ∀ i, z.1 (S.points (Sum.inr i)) = x' i.succ := fun i => by
    simp [z, interiorCollapse, Fin.tail]
  have hzi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (z.1 v) := fun v => by
    obtain ⟨i | i, rfl⟩ := S.points.surjective v
    · rw [hzl]; exact hint 0
    · rw [hzr]; exact hint _
  intro hmem
  rcases S' with T | T
  · obtain ⟨q, hq, hv, -⟩ := (mem_locus_inl_iff T).1 hmem
    obtain ⟨v, hvT⟩ := T.2
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hzi v)
      ((hv v hvT).symm ▸ hq)
  · have hT := (mem_locus_inr_iff T).1 hmem
    have hsub : T.1 ⊆ S.1 := fun v hvT => by
      obtain ⟨i | i, rfl⟩ := S.points.surjective v
      · exact S.points_inl_mem i
      · exfalso
        obtain ⟨w, hwT, hne'⟩ := Finset.exists_mem_ne T.2 (S.points (Sum.inr i))
        obtain ⟨i' | i', rfl⟩ := S.points.surjective w
        · exact Fin.succ_ne_zero i (hx ((hzr i).symm.trans ((hT _ hvT _ hwT).trans (hzl i'))))
        · exact hne' (congrArg (fun a => S.points (Sum.inr a)) (Fin.succ_injective _
            (hx ((hzr i').symm.trans ((hT _ hwT _ hvT).trans (hzr i))))))
    simp only [Stratum.depth] at hdepth
    exact hne (congrArg Sum.inr (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))))

end BVBFV
