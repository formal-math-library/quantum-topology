import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Topology.CWComplex.Classical.TopologicalGraph


open Set Metric

universe u v

noncomputable section

namespace Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

def vertices : Set X := ⋃ v : cell C 0, closedCell 0 v

abbrev BaseVertices : Type _ := Set (vertices C)

abbrev OrientedEdge : Type _ := cell C 1 × Bool

variable {C}

def edgeEndpoint (e : cell C 1) (s : Fin 1 → ℝ) (hs : s ∈ sphere 0 1) : vertices C :=
  ⟨map 1 e s, by
    obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := C) 1 e
    obtain ⟨m, hm, j, -, hj⟩ := by simpa only [mem_iUnion] using hI hs
    obtain rfl : m = 0 := by omega
    exact mem_iUnion.2 ⟨j, hj⟩⟩

namespace OrientedEdge

def rev (ε : OrientedEdge C) : OrientedEdge C := (ε.1, !ε.2)

def src : OrientedEdge C → vertices C
  | (e, true) => edgeEndpoint e (-1) (by simp only [mem_sphere_iff_norm, sub_zero, norm_neg,
      norm_one])
  | (e, false) => edgeEndpoint e 1 (by simp only [mem_sphere_iff_norm, sub_zero, norm_one])

def tgt (ε : OrientedEdge C) : vertices C := ε.rev.src

def path : (ε : OrientedEdge C) → Path (ε.src : X) ε.tgt
  | (e, true) => edgeTraversal e
  | (e, false) => (edgeTraversal e).symm

end OrientedEdge

def Side (Δ : cell C 2) : Type _ :=
  ConnectedComponents ↥(sphere (0 : Fin 2 → ℝ) 1 \ map 2 Δ ⁻¹' vertices C)

def IsBoundaryWord (Δ : cell C 2) (w : List (OrientedEdge C)) : Prop :=
  ∃ (σ : ℝ → Fin 2 → ℝ) (p : X) (P : Edgepath C p p), Continuous σ ∧ Function.Periodic σ 1 ∧
    InjOn σ (Ico 0 1) ∧ range σ = sphere 0 1 ∧
    (∀ t : unitInterval, P.toPath t = map 2 Δ (σ t)) ∧ P.steps = w

variable (C) in
def HasRegularFaces : Prop := ∀ Δ : cell C 2, ∃ w ≠ [], IsBoundaryWord Δ w

variable (C) in
structure PiSystem (π : Type*) [Group π] where
  toFun : OrientedEdge C → π
  map_rev : ∀ ε, toFun ε.rev = (toFun ε)⁻¹
  prod_boundary : ∀ Δ w, IsBoundaryWord Δ w → (w.map toFun).prod = 1

variable {π : Type*} [Group π]


instance PiSystem.instFunLike : FunLike (PiSystem C π) (OrientedEdge C) π where
  coe := PiSystem.toFun
  coe_injective g g' h := by
    cases g
    cases g'
    congr


@[ext]
theorem PiSystem.ext {g g' : PiSystem C π} (h : ∀ ε, g ε = g' ε) : g = g' :=
  DFunLike.ext g g' h


variable (C π) in
def gaugeGroup (B : BaseVertices C) : Subgroup (vertices C → π) :=
  Subgroup.pi B fun _ ↦ ⊥

instance gaugeGroup.instMulAction (B : BaseVertices C) :
    MulAction (gaugeGroup C π B) (OrientedEdge C → π) where
  smul γ g ε := (γ : vertices C → π) ε.src * g ε * ((γ : vertices C → π) ε.tgt)⁻¹
  one_smul g := funext fun ε ↦ by
    show (1 : vertices C → π) ε.src * g ε * ((1 : vertices C → π) ε.tgt)⁻¹ = g ε
    simp only [Pi.one_apply, one_mul, inv_one, mul_one]
  mul_smul γ δ g := funext fun ε ↦ by
    show ((γ : vertices C → π) * δ) ε.src * g ε * (((γ : vertices C → π) * δ) ε.tgt)⁻¹ =
      (γ : vertices C → π) ε.src * ((δ : vertices C → π) ε.src * g ε *
        ((δ : vertices C → π) ε.tgt)⁻¹) * ((γ : vertices C → π) ε.tgt)⁻¹
    simp only [Pi.mul_apply, mul_assoc, mul_inv_rev]

def PiSystem.IsHomotopic (B : BaseVertices C) (g g' : PiSystem C π) : Prop :=
  ∃ γ : gaugeGroup C π B, γ • ⇑g = ⇑g'

variable (C) in
def Flag : Type _ := Σ Δ : cell C 2, Side Δ

def PiSystem.IsAssociatedMap {T : Type*} [TopologicalSpace T] [CWComplex (univ : Set T)]
    {Y : Type*} [TopologicalSpace Y] {y : Y} (g : PiSystem (univ : Set T) (FundamentalGroup Y y)ᵐᵒᵖ)
    (f : C(T, Y)) : Prop :=
  ∃ hv : ∀ v : vertices (univ : Set T), f v = y, ∀ ε : OrientedEdge (univ : Set T),
    g ε = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((ε.path.map f.continuous).cast (hv ε.src).symm (hv ε.tgt).symm)))

end Topology.CWComplex

namespace HQFT

open Topology Topology.CWComplex

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

structure XManifold.IsCWDecomposition (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)] :
    Prop where
  hasRegularFaces : HasRegularFaces (univ : Set W.M)
  basepoints_subset : W.basepoints ⊆ vertices (univ : Set W.M)

structure XCobordism.IsCWDecomposition (W : XCobordism.{u} X x n) [CWComplex (univ : Set W.W)] :
    Prop where
  hasRegularFaces : HasRegularFaces (univ : Set W.W)
  boundary_subcomplex : ∃ E : RelCWComplex.Subcomplex (univ : Set W.W),
    (E : Set W.W) = range W.incl₀ ∪ range W.incl₁
  basepoints_subset : W.basepoints ⊆ vertices (univ : Set W.W)

def XManifold.IsCharacteristic (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)]
    (g : PiSystem (univ : Set W.M) (FundamentalGroup X x)ᵐᵒᵖ) : Prop :=
  ∃ f : C(W.M, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints

end HQFT
end
