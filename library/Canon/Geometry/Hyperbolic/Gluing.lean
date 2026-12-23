import Canon.Geometry.Hyperbolic.Trigonometry
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Topology.Knot.LinkingNumber
import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Canon.Topology.Covering.Basic
import Canon.Topology.Knot.BranchedCover.Basic
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Skein.Surfaces
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

open Topology Filter Complex
open scoped Matrix MatrixGroups

local notation "⟪" x ", " y "⟫ₗ" => QuadraticMap.associated (SpaceForm.metricForm (-1) 2) x y

structure ConvexPolyhedron where
  K : Type
  finite_K : Finite K
  normal : K → Fin 3 → ℝ
  offset : K → ℝ
  isBounded : Bornology.IsBounded {x : Fin 3 → ℝ | ∀ k, normal k ⬝ᵥ x ≤ offset k}
  exists_interior : ∃ x : Fin 3 → ℝ, ∀ k, normal k ⬝ᵥ x < offset k
  irredundant : ∀ k, ∃ x : Fin 3 → ℝ, offset k < normal k ⬝ᵥ x ∧ ∀ l ≠ k, normal l ⬝ᵥ x ≤ offset l

namespace ConvexPolyhedron

def toSet (P : ConvexPolyhedron) : Set (Fin 3 → ℝ) := {x | ∀ k, P.normal k ⬝ᵥ x ≤ P.offset k}

def face (P : ConvexPolyhedron) (k : P.K) : Set (Fin 3 → ℝ) :=
  {x | x ∈ P.toSet ∧ P.normal k ⬝ᵥ x = P.offset k}

end ConvexPolyhedron

structure PolyhedralGluing where
  ι : Type
  finite_ι : Finite ι
  P : ι → ConvexPolyhedron
  partner : (Σ i, (P i).K) → Σ i, (P i).K
  partner_partner : ∀ f, partner (partner f) = f
  partner_ne : ∀ f, partner f ≠ f
  glue : (Σ i, (P i).K) → (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)
  glue_face : ∀ f, glue f '' (P f.1).face f.2 = (P (partner f).1).face (partner f).2
  glue_partner : ∀ f, glue (partner f) = (glue f).symm
  det_pos : ∀ f, 0 < LinearMap.det ((glue f).linear : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
  disjoint_interior : ∀ f,
    Disjoint (interior (glue f '' (P f.1).toSet)) (interior (P (partner f).1).toSet)

namespace PolyhedralGluing

variable (G : PolyhedralGluing)

abbrev Pieces : Type := Σ i, (G.P i).toSet

def rel (p q : G.Pieces) : Prop :=
  ∃ k, (p.2 : Fin 3 → ℝ) ∈ (G.P p.1).face k ∧ (G.partner ⟨p.1, k⟩).1 = q.1 ∧
    (q.2 : Fin 3 → ℝ) = G.glue ⟨p.1, k⟩ p.2

abbrev Space : Type := Quot G.rel

def removeBadVertices (ε : ℝ) : Set G.Space :=
  Quot.mk _ '' {p | ∀ v (hv : v ∈ Set.extremePoints ℝ (G.P p.1).toSet),
    IsConeSingularPoint (Quot.mk G.rel ⟨p.1, ⟨v, hv.1⟩⟩) →
      ¬∃ q ∈ (G.P p.1).toSet, ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ (p.2 : Fin 3 → ℝ) = v + t • (q - v)}

end PolyhedralGluing

def octagonGlue {X : Type*} (side : ℕ → ℝ → X → Prop) (x y : X) : Prop :=
  ∃ k < 8, k % 4 < 2 ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, side k s x ∧ side (k + 2) (1 - s) y

abbrev GenusTwoSurface : Type := Canon.Skein.ClosedSurface 2

structure HyperbolicOctagon where
  vertex : Fin 8 → Fin 3 → ℝ
  mem : ∀ k, vertex k ∈ SpaceForm.quadricSheet (-1) 2
  convex : ∀ k m, 0 ≤ (Matrix.of ![vertex k, vertex (k + 1), vertex m]).det
  strictConvex : ∀ k m, m ≠ k → m ≠ k + 1 →
    0 < (Matrix.of ![vertex k, vertex (k + 1), vertex m]).det
  side_eq : ∀ k : Fin 8, k.val % 4 < 2 →
    ⟪vertex k, vertex (k + 1)⟫ₗ = ⟪vertex (k + 3), vertex (k + 2)⟫ₗ
  angle_sum : (∑ k : Fin 8,
    let u := vertex (k - 1) + ⟪vertex (k - 1), vertex k⟫ₗ • vertex k
    let w := vertex (k + 1) + ⟪vertex (k + 1), vertex k⟫ₗ • vertex k
    Real.arccos (⟪u, w⟫ₗ / √(⟪u, u⟫ₗ * ⟪w, w⟫ₗ))) = 2 * Real.pi

namespace HyperbolicOctagon

def region (O : HyperbolicOctagon) : Set (Fin 3 → ℝ) :=
  {x | x ∈ SpaceForm.quadricSheet (-1) 2 ∧
    ∀ k, 0 ≤ (Matrix.of ![O.vertex k, O.vertex (k + 1), x]).det}

abbrev Surface (O : HyperbolicOctagon) : Type :=
  Quot (octagonGlue fun (k : ℕ) (s : ℝ) (x : O.region) => ∃ r : ℝ, 0 < r ∧
    (x : Fin 3 → ℝ) = r • ((1 - s) • O.vertex ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩ +
      s • O.vertex ⟨(k + 1) % 8, Nat.mod_lt _ (by norm_num)⟩))

end HyperbolicOctagon

def idealTriangle : Set ℂ :=
  {z | 0 < z.im ∧ 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2}

def idealTriangleSide : Fin 3 → ℝ → ℂ :=
  ![fun t => I * (Real.exp t : ℂ), fun t => 1 + I * (Real.exp t : ℂ),
    fun t => I * (Real.exp t : ℂ) / (I * (Real.exp t : ℂ) + 1)]

abbrev ThricePuncturedSphere (a : Fin 3 → ℝ) : Type :=
  Quot fun p q : Bool × idealTriangle => ∃ j t, p.1 = false ∧ q.1 = true ∧
    (p.2 : ℂ) = idealTriangleSide j t ∧ (q.2 : ℂ) = idealTriangleSide j (t + a j)

def tetrahedronDir : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

def stuntedScale : ℝ := √(8 * √3 - 13)

def stuntedSimplex : Set (Fin 3 → ℝ) :=
  {y | y ∈ convexHull ℝ (Set.range fun i => stuntedScale • tetrahedronDir i) ∧
    ∀ i, (stuntedScale • tetrahedronDir i) ⬝ᵥ y ≤ 1}

def tetrahedronPerm (σ : Equiv.Perm (Fin 4)) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 4 : ℝ) • ∑ i, (tetrahedronDir i ⬝ᵥ y) • tetrahedronDir (σ i)

abbrev StuntedManifold (g : TetrahedralGluing (Fin 2)) : Type :=
  Quot fun p q : Fin 2 × stuntedSimplex => ∃ a : Fin 4,
    tetrahedronDir a ⬝ᵥ (p.2 : Fin 3 → ℝ) = -stuntedScale ∧ (g.partner (p.1, a)).1 = q.1 ∧
      (q.2 : Fin 3 → ℝ) = tetrahedronPerm (g.vertexMap (p.1, a)) p.2

def geodesicBoundaryGluing : TetrahedralGluing (Fin 2) where
  partner f := ![![(0, 1), (0, 0), (1, 0), (1, 1)], ![(0, 2), (0, 3), (1, 3), (1, 2)]] f.1 f.2
  vertexMap f := (![![⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
      ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
      ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩],
    ![⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
      ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
      ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
      ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩]] :
      Fin 2 → Fin 4 → Equiv.Perm (Fin 4)) f.1 f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

abbrev GeodesicBoundaryManifold : Type := StuntedManifold geodesicBoundaryGluing

def idealVertexVec : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![1, 1], ![1, 0]]

def horocyclicShift (k : Fin 3) (Φ : SL(2, ℝ)) : ℝ :=
  -Real.log (((((Φ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ idealVertexVec k) ⬝ᵥ idealVertexVec k) /
    (idealVertexVec k ⬝ᵥ idealVertexVec k)) ^ 2)

structure IdealTriangleGluing where
  ι : Type
  finite_ι : Finite ι
  partner : ι × Fin 3 → ι × Fin 3
  vertexMap : ι × Fin 3 → Equiv.Perm (Fin 3)
  glue : ι × Fin 3 → SL(2, ℝ)
  partner_partner : ∀ f, partner (partner f) = f
  partner_ne : ∀ f, partner f ≠ f
  vertexMap_self : ∀ f, vertexMap f f.2 = (partner f).2
  reverses : ∀ f, vertexMap f (f.2 + 1) = (partner f).2 + 2
  glue_partner : ∀ f, glue (partner f) = (glue f)⁻¹
  glue_vertex : ∀ f k, k ≠ f.2 → ∃ c : ℝ, c ≠ 0 ∧
    (glue f : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ idealVertexVec k = c • idealVertexVec (vertexMap f k)

namespace IdealTriangleGluing

variable (G : IdealTriangleGluing)

def next (c : G.ι × Fin 3) : G.ι × Fin 3 :=
  ((G.partner (c.1, c.2 + 1)).1, G.vertexMap (c.1, c.2 + 1) c.2)

def holonomy (c : G.ι × Fin 3) : SL(2, ℝ) :=
  ((List.range (Function.minimalPeriod G.next c)).map fun i =>
    G.glue ((G.next^[i] c).1, (G.next^[i] c).2 + 1)).reverse.prod

def horocyclicInvariant (c : G.ι × Fin 3) : ℝ := horocyclicShift c.2 (G.holonomy c)

end IdealTriangleGluing
