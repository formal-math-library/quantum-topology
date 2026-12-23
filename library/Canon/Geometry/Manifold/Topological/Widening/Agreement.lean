import Canon.Geometry.Manifold.Topological
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions


namespace Topology

open Set
open scoped Topology


def printedUpperHalfSpace (n : ℕ) (hn : 1 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ⟨n - 1, by omega⟩ ≥ 0}

theorem mem_upperHalfSpace_iff_last_nonneg {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ upperHalfSpace n ↔ 0 ≤ x ⟨n - 1, by omega⟩ := by
  constructor
  · intro h
    exact h ⟨n - 1, by omega⟩ (show n - 1 + 1 = n by omega)
  · intro h i hi
    rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (show (i : ℕ) = n - 1 by omega)]
    exact h

theorem upperHalfSpace_eq_printedUpperHalfSpace {n : ℕ} (hn : 1 ≤ n) :
    upperHalfSpace n = printedUpperHalfSpace n hn := by
  ext x
  exact mem_upperHalfSpace_iff_last_nonneg hn x

theorem upperHalfSpace_zero_eq_univ : upperHalfSpace 0 = univ :=
  eq_univ_of_forall fun _ i => i.elim0


def openUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < x i}

def IsPrintedInteriorPoint (n : ℕ) {M : Type*} [TopologicalSpace M] (x : M) : Prop :=
  ∃ N ∈ 𝓝 x, ∃ V : Set (openUpperHalfSpace n), IsOpen V ∧ Nonempty (N ≃ₜ V)

theorem isOpen_openUpperHalfSpace (n : ℕ) : IsOpen (openUpperHalfSpace n) := by
  have : openUpperHalfSpace n =
      ⋂ i : Fin n, ⋂ (_ : (i : ℕ) + 1 = n), {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x
    simp [openUpperHalfSpace]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

theorem pos_of_mem_ball_ones {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) 1) (i : Fin n) :
    0 < y i := by
  have h1 := (PiLp.dist_apply_le y (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) i).trans_lt hy
  have h2 : (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) i = 1 := rfl
  rw [h2, Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).1]

noncomputable def homeomorphBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin n) ≃ₜ Metric.ball c r :=
  (Homeomorph.Set.univ _).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r).symm).trans
      ((OpenPartialHomeomorph.univBall c r).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hr))))

def homeomorphPreimageVal {X : Type*} [TopologicalSpace X] {B S : Set X} (hS : B ⊆ S) :
    B ≃ₜ ((↑) ⁻¹' B : Set S) where
  toFun z := ⟨⟨z.1, hS z.2⟩, z.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem exists_isOpen_homeomorph_of_ball_ones_subset {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Metric.ball (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) 1 ⊆ S) :
    ∃ V : Set S, IsOpen V ∧ Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ V) :=
  ⟨_, Metric.isOpen_ball.preimage continuous_subtype_val,
    ⟨(homeomorphBall _ one_pos).trans (homeomorphPreimageVal hS)⟩⟩

theorem mem_manifoldInterior_of_isOpenEmbedding {n : ℕ} {M W : Type*} [TopologicalSpace M]
    [TopologicalSpace W] {φ : W → M} (hφ : IsOpenEmbedding φ)
    {ψ : W → EuclideanSpace ℝ (Fin n)} (hψ : IsOpenEmbedding ψ) (w : W) :
    φ w ∈ manifoldInterior n M := by
  have : Nonempty W := ⟨w⟩
  set χ := (hψ.toOpenPartialHomeomorph ψ).lift_openEmbedding hφ with hχ
  have hxs : φ w ∈ χ.source := ⟨w, mem_univ _, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 χ.open_target (χ (φ w)) (χ.map_source hxs)
  set ψ' := χ.trans (OpenPartialHomeomorph.univBall (χ (φ w)) ε).symm with hψ'
  have htarget : ψ'.target = univ := by
    rw [hψ', OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.univBall_source, univ_inter]
    refine eq_univ_of_forall fun z => hball ?_
    rw [← OpenPartialHomeomorph.univBall_target (χ (φ w)) hε]
    exact (OpenPartialHomeomorph.univBall (χ (φ w)) ε).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ z)
  refine ⟨ψ'.source, ψ'.open_source, ?_, ⟨ψ'.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr htarget).trans (Homeomorph.Set.univ _))⟩⟩
  rw [hψ', OpenPartialHomeomorph.trans_source]
  refine ⟨hxs, ?_⟩
  show χ (φ w) ∈ (OpenPartialHomeomorph.univBall (χ (φ w)) ε).symm.source
  rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.univBall_target _ hε]
  exact Metric.mem_ball_self hε

theorem mem_manifoldInterior_of_mem_nhds_homeomorph {n : ℕ} {M Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y] {ι : Y → EuclideanSpace ℝ (Fin n)} (hι : IsOpenEmbedding ι) {x : M}
    {N : Set M} (hN : N ∈ 𝓝 x) (e : N ≃ₜ Y) : x ∈ manifoldInterior n M := by
  have hT : IsOpen {p : N | (p : M) ∈ interior N} :=
    isOpen_interior.preimage continuous_subtype_val
  have hφ : IsOpenEmbedding fun t : {p : N | (p : M) ∈ interior N} => ((t : N) : M) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior (s := N) using 1
    ext m
    constructor
    · rintro ⟨t, rfl⟩
      exact t.2
    · intro hm
      exact ⟨⟨⟨m, interior_subset hm⟩, hm⟩, rfl⟩
  exact mem_manifoldInterior_of_isOpenEmbedding hφ
    (hι.comp (e.isOpenEmbedding.comp hT.isOpenEmbedding_subtypeVal))
    ⟨⟨x, mem_of_mem_nhds hN⟩, mem_interior_iff_mem_nhds.2 hN⟩

theorem mem_manifoldInterior_iff_exists_nhds_homeomorph_isOpen (n : ℕ) {M : Type*}
    [TopologicalSpace M] (x : M) :
    x ∈ manifoldInterior n M ↔ ∃ N ∈ 𝓝 x, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧
      Nonempty (N ≃ₜ V) := by
  constructor
  · rintro ⟨U, hU, hxU, ⟨e⟩⟩
    exact ⟨U, hU.mem_nhds hxU, univ, isOpen_univ, ⟨e.trans (Homeomorph.Set.univ _).symm⟩⟩
  · rintro ⟨N, hN, V, hV, ⟨e⟩⟩
    exact mem_manifoldInterior_of_mem_nhds_homeomorph hV.isOpenEmbedding_subtypeVal hN e

theorem mem_manifoldInterior_iff_isPrintedInteriorPoint (n : ℕ) {M : Type*}
    [TopologicalSpace M] (x : M) :
    x ∈ manifoldInterior n M ↔ IsPrintedInteriorPoint n x := by
  constructor
  · rintro ⟨U, hU, hxU, ⟨e⟩⟩
    obtain ⟨V, hV, ⟨f⟩⟩ := exists_isOpen_homeomorph_of_ball_ones_subset
      (S := openUpperHalfSpace n) fun y hy i _ => pos_of_mem_ball_ones hy i
    exact ⟨U, hU.mem_nhds hxU, V, hV, ⟨e.trans f⟩⟩
  · rintro ⟨N, hN, V, hV, ⟨e⟩⟩
    exact mem_manifoldInterior_of_mem_nhds_homeomorph
      ((isOpen_openUpperHalfSpace n).isOpenEmbedding_subtypeVal.comp
        hV.isOpenEmbedding_subtypeVal) hN e

theorem exists_isOpen_homeomorph_iff_isPrintedInteriorPoint (n : ℕ) {M : Type*}
    [TopologicalSpace M] (x : M) :
    (∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))) ↔
      IsPrintedInteriorPoint n x :=
  mem_manifoldInterior_iff_isPrintedInteriorPoint n x


def IsPrintedClosedManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  IsSecondCountableManifoldWithBoundary n M ∧ (∀ x : M, IsPrintedInteriorPoint n x) ∧
    CompactSpace M

theorem mem_manifoldInterior_of_manifoldBoundary_eq_empty {n : ℕ} {M : Type*}
    [TopologicalSpace M] (hB : manifoldBoundary n M = ∅) (x : M) :
    x ∈ manifoldInterior n M := by
  by_contra h
  have hx : x ∈ manifoldBoundary n M := h
  rw [hB] at hx
  exact hx

theorem secondCountableTopology_of_compactSpace_of_manifoldBoundary_eq_empty {n : ℕ}
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (hB : manifoldBoundary n M = ∅) :
    SecondCountableTopology M := by
  choose U hUo hxU hU using fun x : M => mem_manifoldInterior_of_manifoldBoundary_eq_empty hB x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  have : ∀ i : t, SecondCountableTopology (U i) := fun i => (hU i).some.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun i : t => U i)
    (fun i => hUo i) ?_
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩

theorem IsClosedManifold.secondCountableTopology {n : ℕ} {M : Type*} [TopologicalSpace M]
    (h : IsClosedManifold n M) : SecondCountableTopology M :=
  have := h.compactSpace
  secondCountableTopology_of_compactSpace_of_manifoldBoundary_eq_empty h.boundary_eq_empty

theorem isClosedManifold_iff_compactSpace_secondCountable (n : ℕ) (M : Type*)
    [TopologicalSpace M] :
    IsClosedManifold n M ↔ CompactSpace M ∧ IsSecondCountableManifoldWithBoundary n M ∧
      manifoldBoundary n M = ∅ := by
  constructor
  · intro h
    refine ⟨h.compactSpace, ⟨h.isManifoldWithBoundary.t2Space, h.secondCountableTopology,
      fun x => ?_⟩, h.boundary_eq_empty⟩
    obtain ⟨U, hU, hxU, ⟨e⟩⟩ := mem_manifoldInterior_of_manifoldBoundary_eq_empty
      h.boundary_eq_empty x
    obtain ⟨V, hV, ⟨f⟩⟩ := exists_isOpen_homeomorph_of_ball_ones_subset
      (S := upperHalfSpace n) fun y hy i _ => (pos_of_mem_ball_ones hy i).le
    exact ⟨U, hU.mem_nhds hxU, V, hV, ⟨e.trans f⟩⟩
  · rintro ⟨hc, hM, hB⟩
    refine ⟨hc, ⟨hM.t2Space, hM.secondCountableTopology, fun x => ?_⟩, hB⟩
    obtain ⟨U, hU, hxU, hUe⟩ := mem_manifoldInterior_of_manifoldBoundary_eq_empty hB x
    exact ⟨U, hU, hxU, Or.inl hUe⟩

theorem isClosedManifold_iff_isPrintedClosedManifold (n : ℕ) (M : Type*) [TopologicalSpace M] :
    IsClosedManifold n M ↔ IsPrintedClosedManifold n M := by
  rw [isClosedManifold_iff_compactSpace_secondCountable]
  constructor
  · rintro ⟨hc, hM, hB⟩
    exact ⟨hM, fun x => (mem_manifoldInterior_iff_isPrintedInteriorPoint n x).1
      (mem_manifoldInterior_of_manifoldBoundary_eq_empty hB x), hc⟩
  · rintro ⟨hM, hI, hc⟩
    refine ⟨hc, hM, eq_empty_of_forall_notMem fun x hx => hx ?_⟩
    exact (mem_manifoldInterior_iff_isPrintedInteriorPoint n x).2 (hI x)

end Topology
