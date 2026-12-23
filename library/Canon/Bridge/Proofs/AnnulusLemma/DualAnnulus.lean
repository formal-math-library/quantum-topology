/-
The annulus through the core of a band given by a tree.
-/
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.AnnulusRim
import Canon.Manifold3.Fibration.Proofs.AnnulusOfCyclic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# The annulus through the core

The component of the dual surface of a band tree through its parallel of the core has its loops
among the powers of the core, as they keep the edge of the band. Being injective it is an annulus,
and its second rim lies in the neighbourhood of the region, as the parallel is the whole trace
outside it.

Route: the component is recognised as an annulus by
`nonempty_homeomorph_annulus_of_surjective_circle`, which needs no orientation.

## Main results

* `AnnulusLemma.parallelClass_eq`: a parallel of the core carries its class.
* `AnnulusLemma.exists_annulus_of_bandTree`: the annulus.
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (IsSmoothTwoSidedSurface IsPi1Injective manifoldBoundary Piece)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- The parallel of the core at a height. -/
def parallel (η : C(Circle × ℝ, X)) (t : ℝ) : C(Circle, X) :=
  η.comp ((ContinuousMap.id Circle).prodMk (.const Circle t))

/-- A class followed by an arc backwards and forwards is the class. -/
theorem trans_symm_cancel_right {x y z : X} (p : Quotient x y) (q : Quotient z y) :
    (p.trans q.symm).trans q = p := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Carrying a loop back along an arc, as a composite of classes of paths. -/
theorem mulEquivOfPath_symm_apply {x y : X} (a : Path x y) (l : FundamentalGroup X y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a.symm l =
      FundamentalGroup.fromPath (((qmk a).trans l.toPath).trans (qmk a).symm) := by
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  show (qmk a.symm).symm.trans ((qmk l).trans (qmk a.symm)) = _
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc]

/-- A parallel of the core, carried to the base point along the band, has the class of the
core. -/
theorem parallelClass_eq (η : C(Circle × ℝ, X)) (t : ℝ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (bandArc η t).symm
      (Canon.curveClass (parallel η t)) = coreClass η := by
  refine (mulEquivOfPath_symm_apply (bandArc η t) (Canon.curveClass (parallel η t))).trans ?_
  let arc : Path ((1 : Circle), (0 : ℝ)) (1, t) :=
    (Path.refl (1 : Circle)).prod ⟨⟨fun u => (u : ℝ) * t, by fun_prop⟩, by simp, by simp⟩
  let lp : ∀ r : ℝ, Path ((1 : Circle), r) (1, r) := fun r => Canon.circlePath.prod (Path.refl r)
  have key : ((qmk arc).trans (qmk (lp t))).trans (qmk arc).symm = qmk (lp 0) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    have hr : ∀ u : Quotient (0 : ℝ) 0, u = Quotient.refl 0 := fun u => Subsingleton.elim _ _
    rw [← Path.Homotopic.prod_projLeft_projRight (qmk ((arc.trans (lp t)).trans arc.symm)),
      ← Path.Homotopic.prod_projLeft_projRight (qmk (lp 0))]
    congr 1
    · show qmk (((arc.trans (lp t)).trans arc.symm).map continuous_fst) =
        qmk ((lp 0).map continuous_fst)
      rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans,
        show arc.map continuous_fst = Path.refl (1 : Circle) from rfl,
        show arc.symm.map continuous_fst = Path.refl (1 : Circle) from rfl,
        show (lp t).map continuous_fst = Canon.circlePath from rfl,
        show (lp 0).map continuous_fst = Canon.circlePath from rfl,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl]
    · exact Subsingleton.elim _ _
  have := congrArg (fun q => q.map η) key
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans] at this
  show ((qmk (bandArc η t)).trans (qmk ((lp t).map η.continuous))).trans
    (qmk (bandArc η t)).symm = qmk ((lp 0).map η.continuous)
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, show bandArc η t = arc.map η.continuous from rfl,
    ← Path.map_trans, show (arc.map η.continuous).symm = arc.symm.map η.continuous from
      Path.ext rfl, ← Path.map_trans]
  exact this

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The annulus through the core.** -/
theorem exists_annulus_of_bandTree (hirr : Manifold3.IsIrreducible X) (η : C(Circle × ℝ, X))
    (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X) (hcore : coreClass η ≠ 1)
    {U : Set X} {σ : X → ℝ} {φ : ℝ → ℝ} (hlev : IsBandLevel η U σ φ) {R R' D : Set X}
    (hD : D = manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0})) (hRc : IsCompact R)
    (hRR' : R ⊆ R')
    (hR'o : IsOpen (Subtype.val ⁻¹' R' : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) R') {V : Type*} [MulAction (FundamentalGroup X (η (1, 0))) V]
    {T : SimpleGraph V} {ν : Piece (η (1, 0)) D → V} {vl vr : V}
    (htree : IsBandTree η T ν vl vr) :
    ∃ (A : Set X) (t : ℝ) (E : Circle × unitInterval ≃ₜ ↥A),
      IsSmoothTwoSidedSurface A ∧ IsPi1Injective A ∧ (∀ z, (E (z, 0) : X) = η (z, t)) ∧
      (∀ q, (E q : X) ∈ manifoldBoundary 3 X ↔ q.2 = 0 ∨ q.2 = 1) ∧
      ∀ z, (E (z, 1) : X) ∈ R' := by
  classical
  obtain ⟨t, S, hS, hinj, htr, Lc, Ls, -, hedge, -, -⟩ :=
    exists_dualSurface_band hirr η hη hηB hlev hD hRc hRR' hR'o hdisj htree
  let g : C(Circle, X) := parallel η t
  have hgS : ∀ z, g z ∈ S := fun z => (htr.ge ⟨(z, t), rfl, rfl⟩).1
  have hgB : ∀ z, g z ∈ manifoldBoundary 3 X := fun z => hηB (mem_range_self _)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  set A := connectedComponentIn S (g 1)
  have hA := hS.component (g 1)
  have hAinj : IsPi1Injective A := hinj.connectedComponentIn _
  have hgA : ∀ z, g z ∈ A := fun z =>
    (isPreconnected_range g.continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 hgS) (mem_range_self z)
  let c : C(Circle, ↥A) := ⟨fun z => ⟨g z, hgA z⟩, g.continuous.subtype_mk _⟩
  have : ConnectedSpace ↥A :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, hgA 1⟩, isPreconnected_connectedComponentIn⟩
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.1.isCompact
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let arc := bandArc η t
  let conj := FundamentalGroup.fundamentalGroupMulEquivOfPath arc.symm
  have hcirc : conj (Canon.curveClass g) = coreClass η := parallelClass_eq η t
  have hclass : FundamentalGroup.map incl (c 1)
      (Canon.curveClass c) = Canon.curveClass g := by
    rfl
  -- the loops of the component are powers of the parallel
  have hsurj : Surjective (FundamentalGroup.map c 1) := by
    intro l
    obtain ⟨n, hn⟩ : conj (FundamentalGroup.map incl (c 1) l) ∈
        Subgroup.zpowers (coreClass η) := by
      induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
      set γ : Path (g 1) (g 1) := l.map continuous_subtype_val
      have hγ : ∀ u, γ u ∈ S := fun u => connectedComponentIn_subset _ _ (l u).2
      have h1 := Ls.map_path _ _ (hgS 1) (hgS 1) (qmk arc) γ hγ
      set k := conj (FundamentalGroup.fromPath (qmk γ)) with hk
      have hp : (qmk arc).trans (qmk γ) = k.toPath.trans (qmk arc) := by
        rw [hk]
        refine Eq.trans ?_ (congrArg (fun m : FundamentalGroup X (η (1, 0)) =>
          m.toPath.trans (qmk arc)) (mulEquivOfPath_symm_apply arc _).symm)
        exact (trans_symm_cancel_right _ _).symm
      have h2 := ((congrArg (Ls.toFun _ (hgS 1)) hp).trans
        (Ls.map_loop _ (hgS 1) k (qmk arc))).symm.trans h1
      have he : Ls.toFun _ (hgS 1) (qmk arc) = (vl, vr) := hedge (hgS 1)
      have h3 : k⁻¹ • (vl, vr) = (vl, vr) := (congrArg (k⁻¹ • ·) he).symm.trans (h2.trans he)
      rw [Prod.smul_mk, Prod.mk.injEq, inv_smul_eq_iff, inv_smul_eq_iff] at h3
      exact htree.mem_zpowers k h3.1.symm h3.2.symm
    refine ⟨FundamentalGroup.fromPath (qmk Canon.circlePath) ^ n, hAinj _ ?_⟩
    refine conj.injective ?_
    show conj (FundamentalGroup.map incl (c 1) (FundamentalGroup.map c 1
      (FundamentalGroup.fromPath (qmk Canon.circlePath) ^ n))) = _
    rw [map_zpow, map_zpow]
    exact (map_zpow conj (Canon.curveClass g) n).trans ((congrArg (· ^ n) hcirc).trans hn)
  have : Nontrivial (FundamentalGroup ↥A (c 1)) := by
    refine ⟨⟨Canon.curveClass c, 1, fun e => hcore ?_⟩⟩
    rw [← hcirc, ← hclass, e, map_one]
    exact map_one _
  have hA2 := hA.isTopologicalManifoldWithBoundary
  obtain ⟨e⟩ := Canon.nonempty_homeomorph_annulus_of_surjective_circle hA2 c
    (fun z => (hA.mem_boundary_iff _).2 (hgB z)) hsurj
  have hbe : ∀ q, (e q : X) ∈ manifoldBoundary 3 X ↔ q.2 = 0 ∨ q.2 = 1 := fun q => by
    rw [← hA.mem_boundary_iff, ← Canon.image_manifoldBoundary e, e.injective.mem_set_image,
      Canon.Annulus.mem_boundary_iff]
    exact or_congr Icc.coe_eq_zero Icc.coe_eq_one
  obtain ⟨E, hE0, hEb⟩ := Canon.exists_homeomorph_rim_zero
    (P := fun q : ↥A => (q : X) ∈ manifoldBoundary 3 X) e hbe c
    (fun z w h => congrArg Prod.fst (hη.injective (congrArg Subtype.val h))) hgB
  refine ⟨A, t, E, hA, hAinj, fun z => congrArg Subtype.val (hE0 z), hEb, fun z => ?_⟩
  by_contra hz
  obtain ⟨⟨w, r⟩, hw, he⟩ :=
    htr.le ⟨connectedComponentIn_subset _ _ (E (z, 1)).2, (hEb _).2 (.inr rfl), hz⟩
  obtain rfl : r = t := hw
  have heq : E (w, 0) = E (z, 1) := Subtype.ext ((congrArg Subtype.val (hE0 w)).trans he)
  exact zero_ne_one (congrArg Prod.snd (E.injective heq))

end AnnulusLemma
