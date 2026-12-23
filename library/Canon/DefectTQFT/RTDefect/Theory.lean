/-
Defect field theories on bordisms with anomaly data.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.RTDefect.Surface
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Defect field theories

The operations of the category of defect surfaces are relations between representatives.  Weights
count modulo a number `N`: in full for `N = 0`, and not at all for `N = 1`, where a theory is one
on the category of decorated bordisms.

## Main definitions

* `DefectTQFT.RTDefect.DefectSurface.IsEmptySurface`, `DefectTQFT.RTDefect.DefectSurface.IsSum`.
* `DefectTQFT.RTDefect.DefectCobordism.Represents`,
  `DefectTQFT.RTDefect.DefectCobordism.IsEquivalent`,
  `DefectTQFT.RTDefect.DefectCobordism.IsGluing`,
  `DefectTQFT.RTDefect.DefectCobordism.IsUnion`, `DefectTQFT.RTDefect.DefectCobordism.IsRenaming`.
* `DefectTQFT.RTDefect.DefectTheory k D N`: symmetric monoidal functors to finite-dimensional
  vector spaces on defect surfaces and defect bordisms with Lagrangian subspaces and weights
  modulo `N`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open BordismB

variable {D : DefectData.{u} 3}

namespace DefectSurface

/-- The defect surface `U` has no point: it is the unit object. -/
def IsEmptySurface (U : DefectSurface D) : Prop :=
  U.toExtendedSurface = ExtendedSurface.empty

/-- The defect surface `U` is the disjoint union of `S` and `S'`: its extended surface is their
disjoint union, its complex that of their complexes, and its triangulation restricts to theirs.

The vertices of the first summand get the even numbers and those of the second the odd ones. -/
def IsSum (S S' U : DefectSurface D) : Prop :=
  ∃ (T : TriangulationB (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier)
    (v : Fin T.numVertices → ℕ)
    (h : IsRealisation (S.shape.tensor S'.shape).complex T v
      (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation 2),
    U = { toExtendedSurface := S.toExtendedSurface.sum S'.toExtendedSurface,
          shape := S.shape.tensor S'.shape,
          triangulation := T, vertex := v, isRealisation := h } ∧
    (∀ (y : ↥(⋃ s ∈ S.triangulation.faces, AbstractSimplicialComplex.closedFace s))
      (z : ↥(⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v j = 2 * S.vertex i →
        (z : Fin T.numVertices → ℝ) j = (y : Fin S.triangulation.numVertices → ℝ) i) →
      T.toHomeomorph z = Sum.inl (S.triangulation.toHomeomorph y)) ∧
    ∀ (y : ↥(⋃ s ∈ S'.triangulation.faces, AbstractSimplicialComplex.closedFace s))
      (z : ↥(⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s)),
      (∀ i j, v j = 2 * S'.vertex i + 1 →
        (z : Fin T.numVertices → ℝ) j = (y : Fin S'.triangulation.numVertices → ℝ) i) →
      T.toHomeomorph z = Sum.inr (S'.triangulation.toHomeomorph y)

end DefectSurface

namespace DefectCobordism

variable {S S' S'' : DefectSurface D}

/-- The decorated bordism of `X` represents the class `φ` of decorated bordisms. -/
def Represents (X : DefectCobordism S S')
    (φ : Quotient (DefectBordism.setoid S.shape S'.shape)) : Prop :=
  φ.liftOn X.shape.Equivalent fun _ _ h => propext
    ⟨((DefectBordism.setoid _ _).trans' · h),
      ((DefectBordism.setoid _ _).trans' · ((DefectBordism.setoid _ _).symm' h))⟩

/-- Two defect cobordisms give one morphism, with weights counted modulo `N`: their decorated
bordisms represent one morphism and their weights are congruent. -/
def IsEquivalent (M M' : DefectCobordism S S') (N : ℕ := 0) : Prop :=
  M.Represents (Quotient.mk _ M'.shape) ∧ (M.weight : ZMod N) = M'.weight

/-- `X` is the composite of `M` followed by `M'`: a gluing of the extended bordisms, so with the
Maslov correction of the weight, whose decorated bordism represents the composite of theirs. -/
def IsGluing (M : DefectCobordism S S') (M' : DefectCobordism S' S'')
    (X : DefectCobordism S S'') : Prop :=
  (∃ j₁ j₂, M.toExtendedBordismB.IsGluing M'.toExtendedBordismB X.toExtendedBordismB j₁ j₂) ∧
    X.Represents (Quotient.mk _ (M.shape.comp M'.shape))

/-- `X` is the cylinder that renames the vertices of `S` by `f` into those of `S'`, of weight
`0`; for the identity it is the identity. -/
def IsRenaming (f : ℕ → ℕ) (X : DefectCobordism S S') : Prop :=
  X.weight = 0 ∧
    X.shape.toPrebordism.collared.IsoRelEnds
      (Prebordism.renumber S.shape S'.shape f).collared

variable {T T' U U' : DefectSurface D}

/-- `X` is the disjoint union of `M` and `M'` between disjoint unions of their ends: the union
of the decorated bordisms, with the sum of the weights. -/
def IsUnion (M : DefectCobordism S S') (M' : DefectCobordism T T') (X : DefectCobordism U U') :
    Prop :=
  X.weight = M.weight + M'.weight ∧
    X.shape.toPrebordism.collared.IsoRelEnds
      (Prebordism.mk (M := U.shape) (N := U'.shape)
        (M.shape.toPrebordism.tensor M'.shape.toPrebordism).complex
        (M.shape.toPrebordism.tensor M'.shape.toPrebordism).inMap
        (M.shape.toPrebordism.tensor M'.shape.toPrebordism).outMap).collared

end DefectCobordism

open DefectSurface DefectCobordism

universe v

/-- A **defect field theory** over the field `k` for the defect data `D`: a symmetric monoidal
functor to finite-dimensional vector spaces from the defect surfaces with Lagrangian subspaces and
the classes of weighted defect bordisms, in which the weights of composites get the Maslov
correction.  That these functors are the same as the data below is the theorem
`DefectTQFT.RTDefect.DefectTheory.bijective_ofFunctor`.

Weights count modulo `N`.  For `N = 1` a map depends on the decorated bordism alone, so that this
is a theory on the category of decorated bordisms; for `N = 0`, the default, it may have an
anomaly.

See more: cmrss-reshetikhin-turaev-tqfts p.15
See more: cmrss-reshetikhin-turaev-tqfts p.16
See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.14
Convention: sources differ: Definition 3.1 takes the plain category (here `N = 1`, blind to Lagrangians and weights), CMRSS pp. 15–16 its extension by both (Maslov correction), which an anomaly needs, taken here by default; spaces finite-dimensional; operations on all representatives; sums number first summand evenly, second oddly. -/
structure DefectTheory (k : Type v) [Field k] (D : DefectData.{u} 3) (N : ℕ := 0) where
  /-- The state space of a defect surface. -/
  obj : DefectSurface D → ModuleCat.{v} k
  /-- The map of a defect cobordism. -/
  map : ∀ {S T : DefectSurface D}, DefectCobordism S T → (obj S ⟶ obj T)
  /-- The isomorphism of a disjoint union. -/
  μ : ∀ {S T U : DefectSurface D}, IsSum S T U → (obj S ⊗ obj T ≅ obj U)
  /-- The isomorphism of an empty surface. -/
  ε : ∀ {U : DefectSurface D}, IsEmptySurface U → (𝟙_ (ModuleCat.{v} k) ≅ obj U)
  /-- Composites go to composites. -/
  map_comp : ∀ {S T U : DefectSurface D} (M : DefectCobordism S T) (M' : DefectCobordism T U)
    (X : DefectCobordism S U), DefectCobordism.IsGluing M M' X → map X = map M ≫ map M'
  /-- Equivalent cobordisms have one image. -/
  map_congr : ∀ {S T : DefectSurface D} (M M' : DefectCobordism S T),
    M.IsEquivalent M' N → map M = map M'
  /-- Identity cylinders go to identities. -/
  map_id : ∀ (S : DefectSurface D) (I : DefectCobordism S S), I.IsRenaming id → map I = 𝟙 (obj S)
  /-- `μ` is natural. -/
  μ_natural : ∀ {S S' T T' U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum S' T' U')
    (M : DefectCobordism S S') (M' : DefectCobordism T T') (X : DefectCobordism U U'),
    IsUnion M M' X → (map M ⊗ₘ map M') ≫ (μ hU').hom = (μ hU).hom ≫ map X
  /-- The associativity condition. -/
  associativity : ∀ {R S T RS ST L L' : DefectSurface D} (hRS : IsSum R S RS) (hL : IsSum RS T L)
    (hST : IsSum S T ST) (hL' : IsSum R ST L') (A : DefectCobordism L L'),
    A.IsRenaming assocRename →
      (μ hRS).hom ▷ obj T ≫ (μ hL).hom ≫ map A =
        (α_ (obj R) (obj S) (obj T)).hom ≫ obj R ◁ (μ hST).hom ≫ (μ hL').hom
  /-- The left unit condition. -/
  left_unitality : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum E S U)
    (A : DefectCobordism U S), A.IsRenaming (fun v => v / 2) →
      (λ_ (obj S)).hom = (ε hE).hom ▷ obj S ≫ (μ hU).hom ≫ map A
  /-- The right unit condition. -/
  right_unitality : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum S E U)
    (A : DefectCobordism U S), A.IsRenaming (fun v => v / 2) →
      (ρ_ (obj S)).hom = obj S ◁ (ε hE).hom ≫ (μ hU).hom ≫ map A
  /-- The symmetry condition. -/
  braided : ∀ {S T U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum T S U')
    (B : DefectCobordism U U'),
    B.IsRenaming swapRename →
      (μ hU).hom ≫ map B = (β_ (obj S) (obj T)).hom ≫ (μ hU').hom
  /-- The state spaces are finite-dimensional. -/
  finite : ∀ S, Module.Finite k (obj S)

end DefectTQFT.RTDefect

end
