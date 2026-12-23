import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Topology.IsotopyClasses

/-!
# The surface without the disc at the end of the cilium

The mapping class group `M(g,m; B)` of Alekseev and Schomerus consists of the diffeomorphisms of a
surface of genus `g` with `m` punctures, without a disc, that fix its boundary `B` pointwise.  The
disc is taken out of the plaquette in which the cilium of the standard fat graph ends, and the loops
of the graph, carried along the cilium to `B`, generate the fundamental group.

## Main definitions

* `DefectTQFT.AGS.CiliumDisc e`: a disc in the plaquette in which the cilium of `e` ends.
* `DefectTQFT.AGS.CiliumDisc.IsCiliumPath D c`: the path `c` from the vertex to the boundary of the
  disc follows the cilium, up to turns around the disc.
* `DefectTQFT.AGS.CiliumDisc.loopHom D c`: the loops of the graph, in the surface without the disc.
* `DefectTQFT.AGS.CiliumDisc.boundaryFixing D`: the diffeomorphisms of the surface without the disc
  that fix its boundary.
* `DefectTQFT.AGS.CiliumDisc.Induces D c h ρ`: `h` acts on the fundamental group by `ρ`.
-/

open Set Metric Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g m : ℕ}

/-- A disc that is taken out of the surface where the cilium of the fat graph `e` ends: the closed
unit disc of a plane smoothly embedded in the surface, lying in the plaquette in which the cilium
ends. -/
structure CiliumDisc (e : FatGraph (_root_.AGS.graphPattern g m) o) where
  /-- The plane around the disc. -/
  toFun : EuclideanSpace ℝ (Fin 2) → S
  /-- It is embedded. -/
  isOpenEmbedding : IsOpenEmbedding toFun
  /-- It is smooth, with a smooth inverse. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ toFun
  /-- The disc lies in the plaquette in which the cilium ends. -/
  subset_plaquette : ∃ x ∈ closure (e.toMap '' cilium _), toFun '' closedBall 0 1 ⊆
    connectedComponentIn (range e.toMap)ᶜ x

namespace CiliumDisc

variable {e : FatGraph (_root_.AGS.graphPattern g m) o} (D : CiliumDisc e)

/-- The surface without the disc, with its boundary. -/
abbrev Compl : Type _ := ↥(D.toFun '' ball 0 1)ᶜ

theorem toMap_mem (x) : e.toMap x ∈ (D.toFun '' ball 0 1)ᶜ := fun h => by
  obtain ⟨y, -, hy⟩ := D.subset_plaquette
  exact connectedComponentIn_subset _ _ (hy (image_mono ball_subset_closedBall h))
    (mem_range_self x)

/-- The thickened graph in the surface without the disc. -/
def graphMap : C(GluingPattern.Carrier.{0} (_root_.AGS.graphPattern g m), D.Compl) :=
  ⟨fun x => ⟨e.toMap x, D.toMap_mem x⟩, e.toMap.continuous.subtype_mk _⟩

theorem circle_mem (t : unitInterval) :
    D.toFun !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] ∈
      (D.toFun '' ball 0 1)ᶜ := by
  rintro ⟨v, hv, hvt⟩
  rw [D.isOpenEmbedding.injective hvt, mem_ball_zero_iff, EuclideanSpace.norm_eq] at hv
  simp at hv

/-- The base point, on the boundary of the disc. -/
def rimPoint : D.Compl := ⟨_, D.circle_mem 0⟩

/-- The boundary of the disc, run through once. -/
def boundaryLoop : Path D.rimPoint D.rimPoint where
  toFun t := ⟨_, D.circle_mem t⟩
  continuous_toFun := by
    have := D.isOpenEmbedding.continuous
    exact Continuous.subtype_mk (this.comp (by fun_prop)) _
  source' := rfl
  target' := Subtype.ext (by simp [rimPoint])

/-- The loops of the graph, carried along the path `c` from the vertex to the boundary of the disc,
in the fundamental group of the surface without the disc. -/
def loopHom (c : Path (D.graphMap (basePoint _)) D.rimPoint) :
    FreeGroup (Fin (2 * g + m)) →* Concat D.Compl D.rimPoint :=
  (Concat.basepointChange c).toMonoidHom.comp ((Concat.map D.graphMap rfl).comp (graphClassHom _))

/-- The path `c` from the vertex to the boundary of the disc follows the cilium, up to turns around
the disc: along it the element around the cilium becomes the boundary of the disc, run through once
in one of its directions. -/
def IsCiliumPath (c : Path (D.graphMap (basePoint _)) D.rimPoint) : Prop :=
  D.loopHom c (markedBoundaryWord g m) = Concat.mk D.boundaryLoop ∨
    D.loopHom c (markedBoundaryWord g m) = (Concat.mk D.boundaryLoop)⁻¹

/-- The diffeomorphisms of the surface without the disc that fix its boundary pointwise, extended
by the identity of the disc. -/
def boundaryFixing : Set (S ≃ₜ S) :=
  {h | EqOn h id (D.toFun '' closedBall 0 1) ∧
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ h (D.toFun '' ball 0 1)ᶜ ∧
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ h.symm (D.toFun '' ball 0 1)ᶜ}

/-- The homeomorphism `h` acts on the fundamental group of the surface without the disc by the
automorphism `ρ` of the free group on the loops. -/
def Induces (c : Path (D.graphMap (basePoint _)) D.rimPoint) (h : S ≃ₜ S)
    (ρ : MulAut (FreeGroup (Fin (2 * g + m)))) : Prop :=
  ∃ (k : C(D.Compl, D.Compl)) (hk : k D.rimPoint = D.rimPoint), (∀ x, (k x : S) = h x) ∧
    ∀ a, Concat.map k hk (D.loopHom c a) = D.loopHom c (ρ a)

end CiliumDisc

end DefectTQFT.AGS
