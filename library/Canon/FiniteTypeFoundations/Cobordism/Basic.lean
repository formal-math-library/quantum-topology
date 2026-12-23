/-
Cobordisms between the standard once-bordered surfaces, and the Lagrangian ones.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.TopManifold.OrientationPreserving
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Cobordisms of once-bordered surfaces

A cobordism from `F_g` to `F_f` is a compact connected oriented 3-manifold `M` with an orientation
preserving homeomorphism of the model surface onto `∂M`; its restrictions to the two ends are the
top and bottom surfaces.  It is Lagrangian when the bottom Lagrangian and the top surface fill
`H₁(M; ℤ)` and the top Lagrangian is carried into the bottom one.

## Main definitions

* `FiniteTypeFoundations.Cobordism g f`, `Cobordism.top`, `Cobordism.bottom`.
* `FiniteTypeFoundations.Cobordism.Equivalent`, `CobordismClass g f`.
* `FiniteTypeFoundations.Cobordism.IsComposite M N P`: `P` is `M` stacked on `N`.
* `FiniteTypeFoundations.Cobordism.IsLagrangian`.
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The standard orientation of three-space. -/
abbrev spaceOrientation : Orientation ℝ Space (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- The half-open box over the patch `(-1, 1) × (1/2, 1)` of the top face of the cube, which no
handle meets. -/
def patchBox : Set Space :=
  {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc 0 1}

/-- The map `m` of the model surface to the boundary of the oriented manifold `M` **preserves
the orientation**, the model being oriented as the boundary of the cube with handles and tunnels,
outward normal first: some open embedding `ψ` of the box under a patch of the top face, equal to
`m` on the patch, carries the standard orientation of three-space to that of `M`. -/
def PreservesBoundaryOrientation {g f : ℕ} {M : Type} [TopologicalSpace M]
    (o : TopManifold.Orientation 3 M) (m : C(modelSurface g f, M)) : Prop :=
  ∃ (ψ : Space → M) (hψ : ContinuousOn ψ patchBox),
    IsOpenEmbedding (patchBox.domRestrict ψ) ∧
    (∀ (p : modelSurface g f) (q : patchBox), (q : Space) 2 = 1 → (p : Space) = q → m p = ψ q) ∧
    ∀ q ∈ patchBox, q 2 < 1 → ∃ h : ψ q ∈ TopManifold.manifoldInterior 3 M,
      HasSimplexClass hψ (ψ q) spaceOrientation
        ((homologyAlong.map ℤ (Subtype.val : TopManifold.manifoldInterior 3 M → M)
          continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom (o.toFun ⟨ψ q, h⟩).val)

/-- A representative `(M, m)` of a **cobordism** from `F_g` to `F_f`: a compact connected oriented 3-manifold `M` with an
orientation-preserving homeomorphism of the model surface onto `∂M`.  The surface `F_g` is at the
top and `F_f` at the bottom.

See more: chm-functorial-lmo-invariant p.8
See more: chm-functorial-lmo-invariant p.9
Convention: this is a couple (M, m), and a cobordism in the source is its class in CobordismClass; topological manifolds; an orientation is a local one of the interior; as the model surface is connected, preservation of orientation is asked on one patch of the top, with the outward normal first. -/
structure Cobordism (g f : ℕ) where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- It is a 3-manifold. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 carrier
  /-- It is compact. -/
  compactSpace : CompactSpace carrier
  /-- It is connected. -/
  connectedSpace : ConnectedSpace carrier
  /-- The orientation. -/
  orientation : TopManifold.Orientation 3 carrier
  /-- The parametrisation `m` of the boundary. -/
  param : C(modelSurface g f, carrier)
  /-- `m` is a homeomorphism onto its image. -/
  isEmbedding_param : IsEmbedding param
  /-- The image of `m` is the boundary. -/
  range_param : range param = TopManifold.manifoldBoundary 3 carrier
  /-- `m` preserves the orientation. -/
  preservesBoundaryOrientation : PreservesBoundaryOrientation orientation param

instance {g f : ℕ} (M : Cobordism g f) : TopologicalSpace M.carrier :=
  M.topologicalSpace

namespace Cobordism

variable {g f h : ℕ}

/-- The top surface `m₊ : F_g → M`. -/
def top (M : Cobordism g f) : C(standardSurface g, M.carrier) :=
  M.param.comp (modelTop g f)

/-- The bottom surface `m₋ : F_f → M`. -/
def bottom (M : Cobordism g f) : C(standardSurface f, M.carrier) :=
  M.param.comp (modelBottom g f)

/-- The side `∂([-1, 1]²) × [-1, 1] → M`. -/
def side (M : Cobordism g f) : C(sideFaces, M.carrier) :=
  M.param.comp (modelSide g f)

/-- Two cobordisms are **equivalent** when an orientation-preserving homeomorphism `F` between
them satisfies `F ∘ m = m'`.

See more: chm-functorial-lmo-invariant p.8 -/
def Equivalent (M N : Cobordism g f) : Prop :=
  ∃ F : M.carrier ≃ₜ N.carrier, (∀ p, F (M.param p) = N.param p) ∧
    M.orientation.PreservesOn N.orientation F univ

end Cobordism

/-- The classes of cobordisms from `F_g` to `F_f`, the morphisms from `g` to `f` of the category
of cobordisms.

See more: chm-functorial-lmo-invariant p.8 -/
def CobordismClass (g f : ℕ) : Type 1 :=
  Quot (Cobordism.Equivalent (g := g) (f := f))

/-- The class of a cobordism. -/
def CobordismClass.mk {g f : ℕ} (M : Cobordism g f) : CobordismClass g f :=
  Quot.mk _ M

namespace Cobordism

variable {g f h : ℕ}

/-- `P` is the **composite** of `M`, from `F_g` to `F_h`, and `N`, from `F_h` to `F_f`: copies
of `M` and `N` cover `P` and meet exactly in the bottom surface of `M`, identified with the top
surface of `N` by the parametrisations.  The top of `P` is that of `M`, its bottom that of `N`,
and the upper and lower halves of its side are the sides of `M` and `N`, scaled in height.

See more: chm-functorial-lmo-invariant p.9
Convention: a relation, M being on top; the side is scaled affinely in height; the orientation of P is the one fixed by its own parametrisation. -/
def IsComposite (M : Cobordism g h) (N : Cobordism h f) (P : Cobordism g f) : Prop :=
  ∃ (i : C(M.carrier, P.carrier)) (j : C(N.carrier, P.carrier)),
    IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
    (∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x) ∧
    (∀ x, P.top x = i (M.top x)) ∧ (∀ x, P.bottom x = j (N.bottom x)) ∧
    (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P.side p = i (M.side q)) ∧
    ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (N.side q)

/-- A cobordism `M` from `F_g` to `F_f` is **Lagrangian** when
`H₁(M; ℤ) = m₋(A_f) + m₊(H₁(F_g))` and `m₊(A_g) ⊆ m₋(A_f)`.

See more: chm-functorial-lmo-invariant p.9 -/
def IsLagrangian (M : Cobordism g f) : Prop :=
  (surfaceLagrangian f).map (firstHomologyMap M.bottom) ⊔
      LinearMap.range (firstHomologyMap M.top) = ⊤ ∧
    (surfaceLagrangian g).map (firstHomologyMap M.top) ≤
      (surfaceLagrangian f).map (firstHomologyMap M.bottom)

end Cobordism

/-- The classes of Lagrangian cobordisms from `F_g` to `F_f`, the morphisms from `g` to `f` of
the category of Lagrangian cobordisms.

See more: chm-functorial-lmo-invariant p.10
Convention: a class is Lagrangian when a representative is; this does not depend on the representative. -/
def LagrangianClass (g f : ℕ) : Type 1 :=
  {c : CobordismClass g f // ∃ M : Cobordism g f, Quot.mk _ M = c ∧ M.IsLagrangian}

end FiniteTypeFoundations

end
