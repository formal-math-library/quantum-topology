/-
Connected coverings of compact spaces are σ-compact.
-/
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Connected coverings of compact spaces are σ-compact

Finitely many compact sets inside evenly covered open sets cover the base.  Their lifts are
compact, their interiors cover the total space, and a compact set meets only finitely many of
them.  The lifts that a chain of meeting lifts joins to a given one form an open and closed set,
which is everything when the total space is connected.

## Main results

* `IsCoveringMap.sigmaCompactSpace`: the total space is σ-compact.
-/

open Set Topology

/-- **A connected covering space of a compact Hausdorff space is σ-compact.** -/
theorem IsCoveringMap.sigmaCompactSpace {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [PreconnectedSpace E] {p : E → X} (hp : IsCoveringMap p) :
    SigmaCompactSpace E := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · infer_instance
  choose hdisc U hxU hU hpU H hH using fun x => hp x
  choose K hK hxK hKU using fun x =>
    exists_compact_subset (hU x) (hxU x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  -- the lift of the compact set at `x` to the sheet of `a`
  let C : (Σ x : s, p ⁻¹' {(x : X)}) → Set E := fun i =>
    Subtype.val '' ((H i.1).symm '' ({u : U i.1 | (u : X) ∈ K i.1} ×ˢ {i.2}))
  have hC : ∀ i, IsCompact (C i) := by
    rintro ⟨x, a⟩
    have hu : IsCompact {u : U x | (u : X) ∈ K x} := by
      rw [Subtype.isCompact_iff]
      convert hK x using 1
      exact Subset.antisymm (image_subset_iff.2 fun u hu => hu)
        fun y hy => ⟨⟨y, hKU x hy⟩, hy, rfl⟩
    exact ((hu.prod isCompact_singleton).image (H x).symm.continuous).image continuous_subtype_val
  have hcov : ∀ e, ∃ i, e ∈ interior (C i) := by
    intro e
    obtain ⟨x, hx, hex⟩ := mem_iUnion₂.1 (hs (mem_univ (p e)))
    let e' : p ⁻¹' U x := ⟨e, hKU x (interior_subset hex)⟩
    have : DiscreteTopology (p ⁻¹' {x}) := hdisc x
    refine ⟨⟨⟨x, hx⟩, (H x e').2⟩, mem_interior.2
      ⟨Subtype.val '' ((fun z => (((H x z).1 : X), (H x z).2)) ⁻¹'
        (interior (K x) ×ˢ {(H x e').2})), ?_, ?_, ?_⟩⟩
    · rintro _ ⟨z, ⟨hz, hza⟩, rfl⟩
      exact ⟨z, ⟨((H x z).1, (H x z).2),
        ⟨show ((H x z).1 : X) ∈ K x from interior_subset hz, hza⟩, (H x).symm_apply_apply z⟩, rfl⟩
    · exact (hpU x).isOpenMap_subtype_val _
        ((isOpen_interior.prod (isOpen_discrete _)).preimage (by fun_prop))
    · exact ⟨e', ⟨by show ((H x e').1 : X) ∈ interior (K x); rwa [hH], rfl⟩, rfl⟩
  have hfin : ∀ A, IsCompact A → {i | (A ∩ C i).Nonempty}.Finite := by
    intro A hA
    suffices h : ∀ x : s, {a : p ⁻¹' {(x : X)} | (A ∩ C ⟨x, a⟩).Nonempty}.Finite from
      (finite_iUnion fun x => (h x).image (Sigma.mk x)).subset fun ⟨x, a⟩ ha =>
        mem_iUnion.2 ⟨x, a, ha, rfl⟩
    intro x
    have : DiscreteTopology (p ⁻¹' {(x : X)}) := hdisc x
    have hB : IsCompact (Subtype.val ⁻¹' (A ∩ p ⁻¹' K x) : Set (p ⁻¹' U x)) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hA.inter_right ((hK x).isClosed.preimage hp.continuous)
      · rw [Subtype.range_coe]
        exact fun e he => hKU x he.2
    refine ((hB.image (continuous_snd.comp (H x).continuous)).finite_of_discrete).subset ?_
    rintro a ⟨_, hzA, _, ⟨⟨u, b⟩, ⟨hu, hb⟩, rfl⟩, rfl⟩
    have hb' : b = a := hb
    rw [← hb']
    exact ⟨(H x).symm (u, b), ⟨hzA, by show p _ ∈ K x; rw [← hH]; simpa using hu⟩, by simp⟩
  obtain ⟨i₀, hi₀⟩ := hcov hE.some
  -- chains of meeting lifts
  let D : ℕ → Set (Σ x : s, p ⁻¹' {(x : X)}) := fun n =>
    Nat.rec {i₀} (fun _ d => ⋃ i ∈ d, {j | (C i ∩ C j).Nonempty}) n
  have hD : ∀ n, (D n).Finite := fun n => by
    induction n with
    | zero => exact finite_singleton _
    | succ n ih => exact ih.biUnion fun i _ => hfin _ (hC i)
  have hstep : ∀ {n i j}, i ∈ D n → (C i ∩ C j).Nonempty → j ∈ D (n + 1) := fun {n i j} hi h =>
    mem_biUnion hi h
  let A : Set E := ⋃ n, ⋃ i ∈ D n, C i
  have hA : A = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨hE.some, mem_iUnion.2 ⟨0,
      mem_biUnion (rfl : i₀ ∈ D 0) (interior_subset hi₀)⟩⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun e he => ?_)
      obtain ⟨j, hj⟩ := hcov e
      refine ⟨interior (C j), fun y hy hyA => he ?_, isOpen_interior, hj⟩
      simp only [A, mem_iUnion, exists_prop] at hyA
      obtain ⟨n, i, hi, hyi⟩ := hyA
      exact mem_iUnion.2 ⟨n + 1,
        mem_biUnion (hstep hi ⟨y, hyi, interior_subset hy⟩) (interior_subset hj)⟩
    · refine isOpen_iff_forall_mem_open.2 fun e he => ?_
      obtain ⟨j, hj⟩ := hcov e
      simp only [A, mem_iUnion, exists_prop] at he
      obtain ⟨n, i, hi, hei⟩ := he
      exact ⟨interior (C j), fun y hy => mem_iUnion.2 ⟨n + 1,
        mem_biUnion (hstep hi ⟨e, hei, interior_subset hj⟩) (interior_subset hy)⟩,
        isOpen_interior, hj⟩
  refine ⟨⟨fun n => ⋃ i ∈ D n, C i, fun n => (hD n).isCompact_biUnion fun i _ => hC i, hA⟩⟩
