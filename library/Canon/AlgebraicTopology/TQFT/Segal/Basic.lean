import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.Lemmas.Manifold.InducedBoundaryOrientation
import Canon.Lemmas.Manifold.TangentOrientationMap
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic


open Set MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u w uE uH

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A type `*` of additional structure for smooth manifolds modelled on `I`: the structures
`Str M` on each manifold, and the relation `Preserves s s' φ` which says that the diffeomorphism
`φ` carries `s` to `s'`. A diffeomorphism carries each structure to exactly one structure, the
identity carries a structure to itself only, and carrying along composes. So the
structures form a functor on manifolds and diffeomorphisms, as orientations, spin structures and
complex structures do.

See more: standard textbooks -/
structure ExtraStructure (I : ModelWithCorners ℝ E H) where
  Str : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M], Type (max u uE)
  Preserves : ∀ {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N],
    Str M → Str N → Diffeomorph I I M N ∞ → Prop
  preserves_refl : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (s : Str M), Preserves s s (Diffeomorph.refl I M ∞)
  preserves_trans : ∀ {M N P : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {s : Str M} {s' : Str N}
    {s'' : Str P} {φ : Diffeomorph I I M N ∞} {ψ : Diffeomorph I I N P ∞},
    Preserves s s' φ → Preserves s' s'' ψ → Preserves s s'' (φ.trans ψ)
  exists_preserves : ∀ {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (s : Str M)
    (φ : Diffeomorph I I M N ∞), ∃ s', Preserves s s' φ
  eq_of_preserves_refl : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {s s' : Str M}, Preserves s s' (Diffeomorph.refl I M ∞) → s = s'

/-- The inverse of a diffeomorphism carries the structures back. -/
theorem ExtraStructure.preserves_symm {I : ModelWithCorners ℝ E H} (S : ExtraStructure.{u} I)
    {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {s : S.Str M} {s' : S.Str N}
    {φ : Diffeomorph I I M N ∞} (h : S.Preserves s s' φ) : S.Preserves s' s φ.symm := by
  obtain ⟨t, ht⟩ := S.exists_preserves s' φ.symm
  have h' := S.preserves_trans h ht
  rw [Diffeomorph.self_trans_symm] at h'
  exact (S.eq_of_preserves_refl h') ▸ ht

/-- A structure is carried by a diffeomorphism to at most one structure. -/
theorem ExtraStructure.eq_of_preserves {I : ModelWithCorners ℝ E H} (S : ExtraStructure.{u} I)
    {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {s : S.Str M} {s' s'' : S.Str N}
    {φ : Diffeomorph I I M N ∞} (h : S.Preserves s s' φ) (h' : S.Preserves s s'' φ) : s' = s'' :=
  S.eq_of_preserves_refl <|
    (Diffeomorph.ext fun y => φ.apply_symm_apply y : φ.symm.trans φ = Diffeomorph.refl I N ∞) ▸
      S.preserves_trans (S.preserves_symm h) h'

/-- Orientation as a type of additional structure on manifolds of dimension `m`: a structure is a
continuous orientation of the tangent spaces, and a diffeomorphism carries one to another when its
differential respects the signs of frames.

See more: standard textbooks -/
def ExtraStructure.orientation (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E] (m : ℕ)
    (_hm : Module.finrank ℝ E = m) : ExtraStructure.{u} I where
  exists_preserves o φ := o.exists_isPreservedBy φ
  eq_of_preserves_refl := TangentOrientation.eq_of_isPreservedBy_refl
  Str M _ _ _ := TangentOrientation I M m
  Preserves o o' φ := o.IsPreservedBy o' φ
  preserves_refl := by
    intro M _ _ _ o x b b' hb
    obtain rfl : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i, Diffeomorph.coe_refl, mfderiv_id]; rfl
    exact Iff.rfl
  preserves_trans := by
    intro M N P _ _ _ _ _ _ _ _ _ o o' o'' φ ψ hφ hψ x b b'' hb
    refine (hφ x b (b.map (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv)
      fun i => by rw [Module.Basis.map_apply]; rfl).trans (hψ (φ x) _ b'' fun i => ?_)
    refine (hb i).trans ?_
    rw [Diffeomorph.coe_trans, mfderiv_comp (x := x) (ψ.mdifferentiable (by simp) _)
      (φ.mdifferentiable (by simp) x), ContinuousLinearMap.comp_apply, Module.Basis.map_apply]; rfl

variable {I : ModelWithCorners ℝ E H}

structure StarManifold (S : ExtraStructure.{u} I) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  str : S.Str carrier

attribute [instance] StarManifold.topologicalSpace StarManifold.chartedSpace
  StarManifold.isManifold

namespace StarManifold

variable {S : ExtraStructure.{u} I}

structure Iso (X Y : StarManifold S) where
  toDiffeomorph : Diffeomorph I I X.carrier Y.carrier ∞
  preserves : S.Preserves X.str Y.str toDiffeomorph

def Iso.refl (X : StarManifold S) : X.Iso X :=
  ⟨Diffeomorph.refl I X.carrier ∞, S.preserves_refl X.str⟩

def Iso.trans {X Y Z : StarManifold S} (f : X.Iso Y) (g : Y.Iso Z) : X.Iso Z :=
  ⟨f.toDiffeomorph.trans g.toDiffeomorph, S.preserves_trans f.preserves g.preserves⟩

def Equivalent (X Y : StarManifold S) : Prop := Nonempty (X.Iso Y)

end StarManifold

structure ClosedStarManifold (S : ExtraStructure.{u} I) extends StarManifold S where
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  [boundaryless : BoundarylessManifold I carrier]

structure SegalStateSpaces (S : ExtraStructure.{u} I) where
  hilbertSpace : ClosedStarManifold S → Hil.{w}
  transport : ∀ {X Y : ClosedStarManifold S}, StarManifold.Iso X.toStarManifold Y.toStarManifold →
    hilbertSpace X ≃ₗᵢ[ℂ] hilbertSpace Y
  transport_refl : ∀ X : ClosedStarManifold S,
    transport (StarManifold.Iso.refl X.toStarManifold) = LinearIsometryEquiv.refl ℂ _
  transport_trans : ∀ {X Y Z : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold)
    (g : StarManifold.Iso Y.toStarManifold Z.toStarManifold),
    transport (f.trans g) = (transport f).trans (transport g)

/-- A type of structure on manifolds of dimensions `d + 1` and `d`, and the way in which a
structure `s` of a manifold `W` with boundary determines the structure of a part of the boundary:
`Induces outgoing s ι σ` says that, when `ι : Y → W` embeds `Y` into the boundary as an incoming
(`outgoing = false`) or outgoing end, `σ` is the structure that `s` gives to `Y`. Every such end
gets a structure, and a structure-preserving diffeomorphism restricts to structure-preserving
maps of the ends; for the identity this says that the structure of an end is determined by `s`.

See more: kock-frobenius-algebras-2d-tqft-notes p.3

Convention: the passage's fixed structure * is given on manifolds of both dimensions, with its restriction to the boundary as data; the relation is only constrained on embeddings into the boundary, and incoming and outgoing ends are told apart, as for orientations. -/
structure BordismStructure (d : ℕ) where
  bulk : ExtraStructure.{u} (𝓑 d)
  slice : ExtraStructure.{u} (𝓡 d)
  Induces : Bool → ∀ {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 d) ∞ W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y], bulk.Str W → (Y → W) → slice.Str Y → Prop
  exists_induces : ∀ (outgoing : Bool) {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 d) ∞ W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] (s : bulk.Str W) {ι : Y → W},
    IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ ι → range ι ⊆ (𝓑 d).boundary W →
    ∃ σ, Induces outgoing s ι σ
  preserves_of_induces : ∀ {outgoing : Bool} {W W' Y Y' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 d) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold (𝓑 d) ∞ W'] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y']
    [IsManifold (𝓡 d) ∞ Y'] {s : bulk.Str W} {s' : bulk.Str W'} {ι : Y → W} {ι' : Y' → W'}
    {σ : slice.Str Y} {σ' : slice.Str Y'} (φ : Diffeomorph (𝓑 d) (𝓑 d) W W' ∞)
    (a : Diffeomorph (𝓡 d) (𝓡 d) Y Y' ∞),
    IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ ι → IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ ι' →
    range ι ⊆ (𝓑 d).boundary W → range ι' ⊆ (𝓑 d).boundary W' → φ ∘ ι = ι' ∘ a →
    bulk.Preserves s s' φ → Induces outgoing s ι σ → Induces outgoing s' ι' σ' →
    slice.Preserves σ σ' a

/-- Orientations as a bordism structure: an outgoing end carries the boundary orientation, outward
vector last, and an incoming end its opposite. -/
def BordismStructure.orientation (d : ℕ) : BordismStructure.{u} d where
  bulk := ExtraStructure.orientation (𝓑 d) (d + 1) (by simp)
  slice := ExtraStructure.orientation (𝓡 d) d finrank_euclideanSpace_fin
  Induces outgoing := fun o ι σ =>
    TangentOrientation.IsBoundaryOrientation o ι (bif outgoing then σ.toFun else σ.neg.toFun)
  exists_induces := by
    intro outgoing W Y _ _ _ _ _ _ s ι hι hr
    obtain ⟨σ, hσ⟩ := TangentOrientation.exists_isBoundaryOrientation s hι hr
    cases outgoing
    · refine ⟨σ.neg, ?_⟩
      show s.IsBoundaryOrientation ι fun y => - -σ.toFun y
      intro y c e hc hn
      exact (hσ y c e hc hn).trans
        ⟨fun h => h.trans (neg_neg (σ.toFun y)).symm, fun h => h.trans (neg_neg (σ.toFun y))⟩
    · exact ⟨σ, hσ⟩
  preserves_of_induces := by
    intro outgoing W W' Y Y' _ _ _ _ _ _ _ _ _ _ _ _ s s' ι ι' σ σ' φ a hι hι' hr hr' hc hφ h h'
    suffices key : ∀ (o : TangentOrientation (𝓑 d) W' (d + 1)) (τ : TangentOrientation (𝓡 d) Y' d),
        TangentOrientation.IsPreservedBy s o φ →
          o.IsBoundaryOrientation ι' (bif outgoing then τ.toFun else τ.neg.toFun) →
            TangentOrientation.IsPreservedBy σ τ a from key s' σ' hφ h'
    intro o τ hφ h' y b b' hb
    have hb' := TangentOrientation.isPreservedBy_of_isBoundaryOrientation φ a hι hι' hr hr' hc
      hφ h h' y b b' hb
    cases outgoing
    · exact not_iff_not.1 ((TangentOrientation.basis_orientation_eq_neg_iff b _).symm.trans
        (hb'.trans (TangentOrientation.basis_orientation_eq_neg_iff b' _)))
    · exact hb'

structure StarCobordism {d : ℕ} (B : BordismStructure.{u} d) (Y₀ Y₁ : ClosedStarManifold B.slice)
    where
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [isManifold : IsManifold (𝓑 d) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  str : B.bulk.Str W
  inclIn : Y₀.carrier → W
  inclOut : Y₁.carrier → W
  isSmoothEmbedding_inclIn : IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ inclIn
  isSmoothEmbedding_inclOut : IsSmoothEmbedding (𝓡 d) (𝓑 d) ∞ inclOut
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  range_union : range inclIn ∪ range inclOut = (𝓑 d).boundary W
  induces_in : B.Induces false str inclIn Y₀.str
  induces_out : B.Induces true str inclOut Y₁.str

attribute [instance] StarCobordism.topologicalSpace StarCobordism.chartedSpace
  StarCobordism.isManifold StarCobordism.compactSpace StarCobordism.t2Space

def StarCobordism.Diffeomorphic {d : ℕ} {B : BordismStructure.{u} d}
    {Y₀ Y₁ : ClosedStarManifold B.slice} (M M' : StarCobordism B Y₀ Y₁) : Prop :=
  ∃ φ : Diffeomorph (𝓑 d) (𝓑 d) M.W M'.W ∞, B.bulk.Preserves M.str M'.str φ ∧
    φ ∘ M.inclIn = M'.inclIn ∧ φ ∘ M.inclOut = M'.inclOut

def ClosedOrientedManifold.toClosedStarManifold {n : ℕ} (Y : ClosedOrientedManifold.{u} n) :
    ClosedStarManifold (BordismStructure.orientation.{u} n).slice :=
  { carrier := Y.carrier, str := Y.orientation }

def ClosedOrientedManifold.Cobordism.toStarCobordism {n : ℕ}
    {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (M : Y₀.Cobordism Y₁) :
    StarCobordism (BordismStructure.orientation.{u} n) Y₀.toClosedStarManifold
      Y₁.toClosedStarManifold where
  W := M.W
  str := M.orientation
  inclIn := M.inclIn
  inclOut := M.inclOut
  isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut
  disjoint_range := M.disjoint_range
  range_union := M.range_union
  induces_in := M.isBoundaryOrientation_in
  induces_out := M.isBoundaryOrientation_out

def StarCobordism.IsCylinder {d : ℕ} {B : BordismStructure.{u} d}
    {Y : ClosedStarManifold B.slice} (M : StarCobordism B Y Y) : Prop :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  ∃ φ : Diffeomorph (𝓑 d) (𝓑 d) (Y.carrier × Icc (0 : ℝ) 1) M.W ∞,
    (∀ y, φ (y, ⟨0, left_mem_Icc.2 zero_le_one⟩) = M.inclIn y) ∧
    (∀ y, φ (y, ⟨1, right_mem_Icc.2 zero_le_one⟩) = M.inclOut y) ∧
    ∀ h : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞,
      h ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨0, left_mem_Icc.2 zero_le_one⟩ →
      B.bulk.Preserves M.str M.str
        ((φ.symm.trans ((Diffeomorph.refl (𝓡 d) Y.carrier ∞).prodCongr h)).trans φ)

structure SegalAmplitudes {d : ℕ} (B : BordismStructure.{u} d)
    extends SegalStateSpaces.{u, w} B.slice where
  amplitude : ∀ {Y₀ Y₁ : ClosedStarManifold B.slice}, StarCobordism B Y₀ Y₁ →
    (hilbertSpace Y₀ →L[ℂ] hilbertSpace Y₁)
  amplitude_natural : ∀ {Y₀ Y₁ Z₀ Z₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁)
    (M' : StarCobordism B Z₀ Z₁) (a : StarManifold.Iso Y₀.toStarManifold Z₀.toStarManifold)
    (b : StarManifold.Iso Y₁.toStarManifold Z₁.toStarManifold)
    (φ : Diffeomorph (𝓑 d) (𝓑 d) M.W M'.W ∞), B.bulk.Preserves M.str M'.str φ →
    φ ∘ M.inclIn = M'.inclIn ∘ a.toDiffeomorph → φ ∘ M.inclOut = M'.inclOut ∘ b.toDiffeomorph →
    ∀ v, amplitude M' (transport a v) = transport b (amplitude M v)
  amplitude_cylinder : ∀ {Y : ClosedStarManifold B.slice} (M : StarCobordism B Y Y), M.IsCylinder →
    amplitude M = ContinuousLinearMap.id ℂ (hilbertSpace Y)

theorem SegalAmplitudes.amplitude_congr {d : ℕ} {B : BordismStructure.{u} d}
    (A : SegalAmplitudes.{u, w} B) {Y₀ Y₁ : ClosedStarManifold B.slice}
    {M M' : StarCobordism B Y₀ Y₁} (h : M.Diffeomorphic M') : A.amplitude M = A.amplitude M' := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  ext v
  have h' := A.amplitude_natural M M' (StarManifold.Iso.refl _) (StarManifold.Iso.refl _) φ hφ hin
    hout v
  rw [A.transport_refl, A.transport_refl] at h'
  exact h'.symm

def IsPathIntegralKernel {C C' : Type*} [MeasurableSpace C] [MeasurableSpace C']
    (μ : Measure C) (μ' : Measure C') (Φ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ') (K : C' → C → ℂ) : Prop :=
  ∀ Ψ : Lp ℂ 2 μ, Integrable Ψ μ → (∀ᵐ ψ' ∂μ', Integrable (fun ψ => K ψ' ψ * Ψ ψ) μ) ∧
    ⇑(Φ Ψ) =ᵐ[μ'] fun ψ' => ∫ ψ, K ψ' ψ * Ψ ψ ∂μ

/-- The partition function of a field theory on the Euclidean plane with fields valued in `V`,
given by its action `S` and its measure `Dφ` on all field configurations: the integral of the
weight `exp (-S φ)`, as an extended non-negative number.

See more: standard textbooks
Convention: the formal measure is part of the specification of the theory and is given as a measure on the configurations; the integral is the lower Lebesgue integral, equal to the usual one for a measurable weight, and infinite where it diverges. -/
def euclideanPathIntegral {V : Type*} [MeasurableSpace V]
    (Dφ : Measure (EuclideanSpace ℝ (Fin 2) → V)) (S : (EuclideanSpace ℝ (Fin 2) → V) → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ φ, ENNReal.ofReal (Real.exp (-S φ)) ∂Dφ
