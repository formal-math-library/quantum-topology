/-
The rim circles of an annular surgery and the component of a new one.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Injective
import Canon.Bridge.Proofs.Manifold3.CuspComplexity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# The rim circles of an annular surgery

The rim of a surgered surface is the old rim with the ends of the two new annuli, each a circle
freely homotopic to the core. So no component is a disc when the core is injective, and a
component that is an annulus with a circle on the old rim carries the core to that circle within
the surface.

## Main definitions

* `Manifold3.AnnularSlab.newRim`

## Main results

* `Manifold3.AnnularSlab.rims_surgered`
* `Manifold3.AnnularSlab.not_isSurfaceOfType_disc`
* `Manifold3.AnnularSlab.exists_homotopic_core_rim`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Manifold ContDiff

namespace Manifold3

open NormalSurfaces.Haken.Hierarchy (rims rims_spec)

/-- A component of a union with a disjoint closed set is a component of the closed first set. -/
private theorem connectedComponentIn_union_closed {X : Type*} [TopologicalSpace X] {K E : Set X}
    (hK : IsClosed K) (hE : IsClosed E) (h : Disjoint K E) {y : X} (hy : y ∈ K) :
    connectedComponentIn (K ∪ E) y = connectedComponentIn K y := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ subset_union_left)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (.inl hy)) ?_
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (F := K ∪ E) (x := y)) K E hK hE
    (connectedComponentIn_subset _ _) (by rw [h.inter_eq, inter_empty]) with h' | h'
  · exact h'
  · exact absurd (h' (mem_connectedComponentIn (.inl hy))) (disjoint_left.1 h hy)

namespace AnnularSlab

variable {M : Type} [TopologicalSpace M] {S : Set M} (A : AnnularSlab S)

/-- A new rim circle. -/
def newRim (s : Bool) : C(Circle, M) :=
  ⟨fun u => A.annulus (s, u, 0), A.continuous_annulus.comp (by fun_prop)⟩

/-- A new rim circle lies in the surgered surface and the boundary. -/
theorem newRim_mem (s : Bool) (u : Circle) :
    A.newRim s u ∈ A.surgered ∩ Canon.manifoldBoundary 3 M :=
  A.surgered_inter_boundary.symm.subset (.inr ⟨(s, u, 0), rfl, rfl⟩)

/-- A new rim circle is connected. -/
theorem isPreconnected_range_newRim (s : Bool) : IsPreconnected (range (A.newRim s)) :=
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  isPreconnected_range (A.newRim s).continuous

/-- A new rim circle lies in the component of any of its points. -/
theorem range_newRim_subset_component (s : Bool) :
    range (A.newRim s) ⊆ connectedComponentIn A.surgered (A.newRim s 1) :=
  (A.isPreconnected_range_newRim s).subset_connectedComponentIn ⟨1, rfl⟩
    (range_subset_iff.2 fun u => (A.newRim_mem s u).1)

/-- The core is freely homotopic to each new rim circle. -/
theorem homotopic_core_newRim (s : Bool) : A.core.Homotopic (A.newRim s) := by
  have hs := A.continuous_signedHeight s
  let h : I × Circle → Ioo (-1 : ℝ) 1 := fun z =>
    ⟨(z.1 : ℝ) * (A.signedHeight s (z.2, 0) : ℝ), abs_lt.1 <| by
      rw [abs_mul, abs_of_nonneg z.1.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) z.1.2.2).trans_lt
        (abs_lt.2 (A.signedHeight s (z.2, 0)).2)⟩
  refine ⟨⟨⟨fun z => A.map (z.2, σ z.1, h z), A.isEmbedding.continuous.comp
    (continuous_snd.prodMk ((continuous_symm.comp continuous_fst).prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (hs.comp (continuous_snd.prodMk continuous_const)))) _)))⟩,
    fun u => ?_, fun u => ?_⟩⟩
  · exact congrArg A.map (Prod.ext rfl (Prod.ext (by simp) (Subtype.ext (by simp [h]))))
  · exact congrArg A.map (Prod.ext rfl (Prod.ext (by simp) (Subtype.ext (by simp [h]))))

/-- The rim of the surgered surface is the old one with the two new circles, which are different
and new. -/
theorem rims_surgered [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] (hS : IsClosed S) :
    rims A.surgered = rims S ∪ range (fun s => range (A.newRim s)) ∧
      Disjoint (rims S) (range fun s => range (A.newRim s)) ∧
      range (A.newRim true) ≠ range (A.newRim false) := by
  let E : Bool → Set M := fun s => range (A.newRim s)
  have hEcl : ∀ s, IsClosed (E s) := fun s => (isCompact_range (A.newRim s).continuous).isClosed
  have hEne : Disjoint (E true) (E false) := disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ =>
    Bool.noConfusion (congrArg Prod.fst (A.injective_annulus (hu.trans hv.symm)))
  set T := A.surgered with hTdef
  set K : Set M := S ∩ Canon.manifoldBoundary 3 M
  have hKcl : IsClosed K := hS.inter Canon.isClosed_manifoldBoundary
  have hKE : ∀ s, Disjoint K (E s) := fun s => disjoint_left.2 fun z hz ⟨u, hu⟩ =>
    zero_ne_one ((A.mem_iff _).1 (show A.map _ ∈ S from hu ▸ hz.1))
  have hTK : T ∩ Canon.manifoldBoundary 3 M = K ∪ (E true ∪ E false) := by
    rw [hTdef, A.surgered_inter_boundary]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨_ | _, u, v⟩, hv, rfl⟩ <;> change v = 0 at hv <;> subst hv
      exacts [.inr ⟨u, rfl⟩, .inl ⟨u, rfl⟩]
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      exacts [⟨(true, u, 0), rfl, rfl⟩, ⟨(false, u, 0), rfl, rfl⟩]
  have hcompE : ∀ s u,
      connectedComponentIn (T ∩ Canon.manifoldBoundary 3 M) (A.newRim s u) = E s := by
    intro s u
    have hsplit : T ∩ Canon.manifoldBoundary 3 M = E s ∪ (K ∪ E (!s)) := by
      rw [hTK]
      ext z
      cases s <;> simp only [Bool.not_false, Bool.not_true, mem_union] <;> tauto
    rw [hsplit, connectedComponentIn_union_closed (hEcl s) (hKcl.union (hEcl _))
      (disjoint_union_right.2 ⟨(hKE s).symm, by cases s; exacts [hEne.symm, hEne]⟩) ⟨u, rfl⟩]
    exact (connectedComponentIn_subset _ _).antisymm
      ((A.isPreconnected_range_newRim s).subset_connectedComponentIn ⟨u, rfl⟩ subset_rfl)
  refine ⟨?_, disjoint_left.2 fun R hR ⟨s, hs⟩ => ?_, fun h => ?_⟩
  · have hK' : ∀ y ∈ K, connectedComponentIn (T ∩ Canon.manifoldBoundary 3 M) y =
        connectedComponentIn K y := fun y hy => by
      rw [hTK]
      exact connectedComponentIn_union_closed hKcl ((hEcl _).union (hEcl _))
        (disjoint_union_right.2 ⟨hKE _, hKE _⟩) hy
    ext R
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hTK.subset hy with hyK | ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact .inl ⟨y, hyK, (hK' y hyK).symm⟩
      · exact .inr ⟨true, (hcompE true u).symm⟩
      · exact .inr ⟨false, (hcompE false u).symm⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨y, hTK.symm.subset (.inl hy), hK' y hy⟩
      · exact ⟨_, A.newRim_mem s 1, hcompE s 1⟩
  · exact disjoint_left.1 (hKE s) ((rims_spec hR).2.2 (hs ▸ ⟨1, rfl⟩)) ⟨1, rfl⟩
  · exact disjoint_left.1 hEne ⟨1, rfl⟩ (h.le (mem_range_self (1 : Circle)))

/-- The component of a new rim circle is no disc when the core is injective. -/
theorem not_isSurfaceOfType_disc (hcore : ∀ u, Injective (FundamentalGroup.map A.core u))
    (s : Bool) :
    ¬ Canon.IsSurfaceOfType 0 1 (connectedComponentIn A.surgered (A.newRim s 1)) := fun ht => by
  obtain ⟨φ⟩ := ht.nonempty_homeomorph_disc
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (connectedComponentIn A.surgered (A.newRim s 1)) :=
    φ.toHomotopyEquiv.contractibleSpace
  let rimC : C(Circle, connectedComponentIn A.surgered (A.newRim s 1)) :=
    ⟨fun u => ⟨A.newRim s u, A.range_newRim_subset_component s ⟨u, rfl⟩⟩, by fun_prop⟩
  obtain ⟨c, hc'⟩ : (A.newRim s).Nullhomotopic :=
    (Canon.nullhomotopic_of_simplyConnectedSpace rimC).comp_right
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponentIn A.surgered (A.newRim s 1)), M))
  have hmap := Canon.fundamentalGroup_map_injective_of_homotopic
    ((A.homotopic_core_newRim s).trans hc') (hcore 1)
  have hsub : ∀ q : FundamentalGroup Circle 1, q = 1 := fun q => hmap (by
    induction q using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))
  have := hsub (Circle.degreeEquiv.symm (Multiplicative.ofAdd 1))
  rw [MulEquiv.symm_apply_eq, map_one Circle.degreeEquiv]  at this
  exact one_ne_zero (Multiplicative.ofAdd.injective this)

/-- When the component of a new rim circle is an annulus, the core is freely homotopic in the
surface into each circle of that component on the old rim. -/
theorem exists_homotopic_core_rim [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (hS : IsClosed S)
    (hT : Canon.IsSmoothTwoSidedSurface A.surgered) {s : Bool}
    (ht : Canon.IsSurfaceOfType 0 2 (connectedComponentIn A.surgered (A.newRim s 1))) {r : Set M}
    (hr : r ∈ rims (connectedComponentIn A.surgered (A.newRim s 1))) (hrS : r ∈ rims S) :
    ∃ γ : C(Circle, S), (∀ u, (γ u : M) ∈ r) ∧ ContinuousMap.Homotopic
      (⟨fun u => ⟨A.core u, (A.mem_iff _).2 rfl⟩, by fun_prop⟩ : C(Circle, S)) γ := by
  set C := connectedComponentIn A.surgered (A.newRim s 1) with hCdef
  obtain ⟨φ⟩ := ht.nonempty_homeomorph_annulus
  have hbd : ∀ q : Circle × I,
      (φ q : M) ∈ Canon.manifoldBoundary 3 M ↔ q.2 = 0 ∨ q.2 = 1 := fun q => by
    rw [← (hT.component _).mem_boundary_iff, ← Canon.image_manifoldBoundary φ,
      φ.injective.mem_set_image, Canon.Annulus.mem_boundary_iff]
    simp only [Icc.coe_eq_zero, Icc.coe_eq_one]
  obtain ⟨z, hz⟩ := (rims_spec hr).1
  obtain ⟨hzC, hzb⟩ := (rims_spec hr).2.2 hz
  obtain ⟨⟨u₀, j⟩, hj⟩ := φ.surjective ⟨z, hzC⟩
  have hj' : j = 0 ∨ j = 1 := (hbd (u₀, j)).1 (by rw [hj]; exact hzb)
  have hside : ∀ u, (φ (u, j) : M) ∈ r := fun u => by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have h := (isPreconnected_range (f := fun u => (φ (u, j) : M)) (by fun_prop)
      ).subset_connectedComponentIn ⟨u₀, congrArg Subtype.val hj⟩
        (range_subset_iff.2 fun u => show (φ (u, j) : M) ∈ C ∩ Canon.manifoldBoundary 3 M from
          ⟨(φ (u, j)).2, (hbd _).2 hj'⟩) ⟨u, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hr
    rwa [connectedComponentIn_eq hz]
  obtain ⟨κ, hκ, hκE, -⟩ := A.exists_homeomorph_cut hS
  have hCT : C ⊆ A.surgered := connectedComponentIn_subset _ _
  let toS : C(↥C, S) := ⟨fun x => ⟨κ ⟨x, hCT x.2⟩, (κ ⟨x, hCT x.2⟩).2.1⟩, by fun_prop⟩
  let q : C(Circle, Circle × I) :=
    ⟨fun u => φ.symm ⟨A.newRim s u, A.range_newRim_subset_component s ⟨u, rfl⟩⟩,
      φ.symm.continuous.comp (by fun_prop)⟩
  let slide : C(I × Circle, Circle × I) := ⟨fun z => ((q z.2).1,
    ⟨(1 - (z.1 : ℝ)) * ((q z.2).2 : ℝ) + (z.1 : ℝ) * (j : ℝ), by
      constructor <;> nlinarith [(q z.2).2.2.1, (q z.2).2.2.2, z.1.2.1, z.1.2.2, j.2.1, j.2.2]⟩),
    by fun_prop⟩
  let γ : C(Circle, S) := ⟨fun u => toS (φ ((q u).1, j)), by fun_prop⟩
  refine ⟨γ, fun u => ?_, ?_⟩
  · have hmem := hside (q u).1
    have hS' := (rims_spec hrS).2.2 hmem
    show (κ ⟨φ ((q u).1, j), _⟩ : M) ∈ r
    rw [hκ _ ⟨hS'.1, fun ⟨p, hp, hpz⟩ => zero_ne_one
      (((A.mem_boundary_iff p).1 (hpz ▸ hS'.2)).symm.trans hp.1)⟩]
    exact hmem
  · let mid : C(Circle, S) := ⟨fun u => ⟨A.edge s u, (A.mem_iff _).2 rfl⟩,
      (A.isEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
    refine ContinuousMap.Homotopic.trans (g := mid) ?_ ?_
    · refine ⟨⟨⟨fun z => ⟨A.map (z.2, 1, ⟨(z.1 : ℝ) * (bif s then 3 / 8 else -(3 / 8)), ?_⟩),
        (A.mem_iff _).2 rfl⟩, ?_⟩, fun u => ?_, fun u => ?_⟩⟩
      · have h01 := z.1.2
        cases s <;> simp only [cond_true, cond_false] <;> constructor <;>
          nlinarith [h01.1, h01.2]
      · exact (A.isEmbedding.continuous.comp (by fun_prop)).subtype_mk _
      · exact Subtype.ext (congrArg A.map
          (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by simp)))))
      · exact Subtype.ext (congrArg A.map
          (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by simp)))))
    · refine ⟨⟨⟨fun z => toS (φ (slide z)), by fun_prop⟩, fun u => ?_, fun u => ?_⟩⟩
      · have h0 : φ (slide (0, u)) =
            ⟨A.newRim s u, A.range_newRim_subset_component s ⟨u, rfl⟩⟩ := by
          rw [show slide (0, u) = q u from Prod.ext rfl (Subtype.ext (by simp [slide]))]
          exact φ.apply_symm_apply _
        show toS (φ (slide (0, u))) = mid u
        rw [h0]
        exact Subtype.ext (hκE s u ⟨A.newRim s u, (A.newRim_mem s u).1⟩ rfl)
      · show toS (φ (slide (1, u))) = toS (φ ((q u).1, j))
        congr 2
        exact Prod.ext rfl (Subtype.ext (by simp [slide]))

end AnnularSlab

end Manifold3

end
