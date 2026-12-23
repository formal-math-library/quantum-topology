import Canon.Geometry.Manifold.Bordism.Halation
import Canon.CategoryTheory.Monoidal.Free.Presentation
import Canon.CategoryTheory.Monoidal.Free.SymmetricPresentation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Diffeomorph

open Set Topology CategoryTheory MonoidalCategory Manifold Module
open scoped Manifold ContDiff

noncomputable section

/-- A vector of `ℝ^a × ℝ^b` (`a + b = 1` in use) read as a real number: its coordinate sum.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, unnumbered, before Figure 2.
Catalogue: qt-def-positively-negatively-framed-point. -/
def Bordism.coordSum {a b : ℕ} (v : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) : ℝ :=
  ∑ i, WithLp.ofLp v.1 i + ∑ i, WithLp.ofLp v.2 i

/-- A closed `1`-framed `0`-manifold: a compact smooth `0`-manifold with a `1`-framing.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
structure FramedZeroManifold where
  /-- The underlying finite set of points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 0)) carrier]
  [isManifold : IsManifold (𝓡 0) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The `1`-framing `ℝ ⊕ T_p ≅ ℝ`. -/
  framing : DFraming (𝓡 0) carrier 1

attribute [instance] FramedZeroManifold.topologicalSpace FramedZeroManifold.chartedSpace
  FramedZeroManifold.isManifold FramedZeroManifold.compactSpace FramedZeroManifold.t2Space

namespace FramedZeroManifold

/-- The value `c` of the framing `t ↦ c t` of `ℝ ⊕ T_p = ℝ` at `p`.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, unnumbered, before Figure 2.
Catalogue: qt-def-positively-negatively-framed-point. -/
def framingValue (M : FramedZeroManifold) (p : M.carrier) : ℝ :=
  Bordism.coordSum (M.framing.toFraming.toTrivialization ⟨p, (WithLp.toLp 2 fun _ => 1, 0)⟩).2

/-- The `1`-framing of the point `ℝ⁰` whose value is `g` applied to the standard one.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, unnumbered, before Figure 2.
Catalogue: qt-def-positively-negatively-framed-point. -/
def pointFraming (g : (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ×
    EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] (EuclideanSpace ℝ (Fin (1 - finrank ℝ
      (EuclideanSpace ℝ (Fin 0)))) × EuclideanSpace ℝ (Fin 0))) :
    DFraming (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 1 :=
  let e₀ := (Bundle.Trivial.trivialization (EuclideanSpace ℝ (Fin 0))
    (EuclideanSpace ℝ (Fin (1 - finrank ℝ (EuclideanSpace ℝ (Fin 0)))))).prod
      (trivializationAt (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0))
        (0 : EuclideanSpace ℝ (Fin 0)))
  ⟨by simp only [finrank_euclideanSpace, Fintype.card_eq_zero, zero_le],
    ⟨e₀.transFiberHomeomorph g.toHomeomorph,
    Subsingleton.eq_univ_of_nonempty ⟨0, trivial, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩,
    ⟨fun b hb => by
      have hl := (inferInstance : e₀.IsLinear ℝ).linear b hb
      exact ⟨fun x y => by
        simp only [Bundle.Trivialization.transFiberHomeomorph_apply, hl.map_add,
          ContinuousLinearEquiv.coe_toHomeomorph, map_add],
        fun c x => by
        simp only [Bundle.Trivialization.transFiberHomeomorph_apply, hl.map_smul,
          ContinuousLinearEquiv.coe_toHomeomorph, map_smul]⟩⟩⟩⟩

/-- The positively framed point `pt₊`: one point with the framing `1 ∈ ℝ ≃ ℝ ⊕ T_pt`.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, unnumbered, before Figure 2.
Catalogue: qt-def-positively-negatively-framed-point. -/
def posPoint : FramedZeroManifold := ⟨EuclideanSpace ℝ (Fin 0), pointFraming (.refl ℝ _)⟩

/-- The negatively framed point `pt₋`: one point with the opposite framing `-1`.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, unnumbered, before Figure 2.
Catalogue: qt-def-positively-negatively-framed-point. -/
def negPoint : FramedZeroManifold := ⟨EuclideanSpace ℝ (Fin 0), pointFraming (.neg ℝ)⟩

/-- `P` is the disjoint union `M ⊔ N`: a bijection `M ⊔ N ≃ P` carrying the framings (a bijection
of finite discrete spaces is a diffeomorphism).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
structure DisjointUnion (M N P : FramedZeroManifold) where
  /-- The identification `M ⊔ N ≃ P`. -/
  equiv : M.carrier ⊕ N.carrier ≃ P.carrier
  framingValue_equiv : ∀ p, P.framingValue (equiv p) = Sum.elim M.framingValue N.framingValue p

end FramedZeroManifold

variable {W W' X : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  [IsManifold (𝓡∂ 1) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 1) W']
  [IsManifold (𝓡∂ 1) ∞ W'] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X]

/-- The value `φ_x(v) ∈ ℝ` of a `1`-framing of a `1`-manifold on a tangent vector `v ∈ T_x W`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def Manifold.DFraming.coord (φ : DFraming (𝓡∂ 1) W 1) (x : W) (v : TangentSpace (𝓡∂ 1) x) : ℝ :=
  Bordism.coordSum (φ.toFraming.toTrivialization ⟨x, (0, v)⟩).2

/-- `f` carries the framing `φ` to `ψ` up to isotopy: `ψ ∘ df ∘ φ⁻¹` is non-negative at every
point. The body asks `0 ≤ φ_x(v) · ψ_{f x}(df_x v)` for every `x` and `v`; the strict sign is not
asked. So the clause holds at every point where `mfderiv f x = 0`, a point where the
derivative vanishes or where `f` is not differentiable, and a constant map is preserved by every
pair of framings.
The source (p. 11) states this condition in words, with no formula and no sign; the product
clause above is this library's rendering of that condition for 1-framings of 1-manifolds.
At a point where the derivative of `f` is injective, `0 ≤` and the strict sign are the
same clause for `v ≠ 0` (not proved here).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def Manifold.DFraming.IsPreservedBy (φ : DFraming (𝓡∂ 1) W 1) (ψ : DFraming (𝓡∂ 1) W' 1)
    (f : W → W') : Prop :=
  ∀ x v, 0 ≤ φ.coord x v * ψ.coord (f x) (mfderiv (𝓡∂ 1) (𝓡∂ 1) f x v)

/-- A framed `1`-bordism `M → N`: a compact `1`-framed `1`-manifold `W` with `∂W = M ⊔ N`, the
framing restricting (up to a positive scalar) to that of `M` along the inward vector (last chart
coordinate `> 0`) and to that of `N` along the outward vector.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
structure FramedOneBordism (M N : FramedZeroManifold) where
  /-- The total space. -/
  W : Type
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 1) W]
  [isManifold : IsManifold (𝓡∂ 1) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  /-- The `1`-framing of `W`. -/
  framing : DFraming (𝓡∂ 1) W 1
  /-- The incoming end. -/
  inclIn : M.carrier → W
  /-- The outgoing end. -/
  inclOut : N.carrier → W
  injective_inclIn : Function.Injective inclIn
  injective_inclOut : Function.Injective inclOut
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  range_union : range inclIn ∪ range inclOut = (𝓡∂ 1).boundary W
  framing_in : ∀ p, 0 < M.framingValue p * framing.coord (inclIn p) (EuclideanSpace.single 0 1)
  framing_out : ∀ q, 0 < N.framingValue q * framing.coord (inclOut q) (-EuclideanSpace.single 0 1)

attribute [instance] FramedOneBordism.topologicalSpace FramedOneBordism.chartedSpace
  FramedOneBordism.isManifold FramedOneBordism.compactSpace FramedOneBordism.t2Space

namespace FramedOneBordism

variable {M N P M₁ N₁ M₂ N₂ : FramedZeroManifold}

/-- `W ≈ W'`: a diffeomorphism preserving the boundary decomposition and the framings up to isotopy.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def FramedDiffeomorphic (B B' : FramedOneBordism M N) : Prop :=
  ∃ f : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) B.W B'.W ∞, f ∘ B.inclIn = B'.inclIn ∧
    f ∘ B.inclOut = B'.inclOut ∧ B.framing.IsPreservedBy B'.framing f

/-- `B` is glued from `B₁` and `B₂` along `N`: smooth closed embeddings with injective derivative
carrying the framings, covering `B`, meeting exactly in `N`, restricting to the ends.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def IsGluing (B₁ : FramedOneBordism M N) (B₂ : FramedOneBordism N P) (B : FramedOneBordism M P) :
    Prop :=
  ∃ (j₁ : B₁.W → B.W) (j₂ : B₂.W → B.W), ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j₁ ∧ IsClosedEmbedding j₁ ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j₁ x)) ∧ ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j₂ ∧
    IsClosedEmbedding j₂ ∧ (∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j₂ x)) ∧
    B₁.framing.IsPreservedBy B.framing j₁ ∧ B₂.framing.IsPreservedBy B.framing j₂ ∧
    range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = range (j₁ ∘ B₁.inclOut) ∧
    j₁ ∘ B₁.inclOut = j₂ ∘ B₂.inclIn ∧ j₁ ∘ B₁.inclIn = B.inclIn ∧ j₂ ∘ B₂.inclOut = B.inclOut

/-- `B = B₁ ⊔ B₂` over `M = M₁ ⊔ M₂`, `N = N₁ ⊔ N₂`: complementary smooth open embeddings with
injective derivative carrying the framings and the ends.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def IsDisjointUnion {M N : FramedZeroManifold} (dM : M₁.DisjointUnion M₂ M)
    (dN : N₁.DisjointUnion N₂ N) (B₁ : FramedOneBordism M₁ N₁) (B₂ : FramedOneBordism M₂ N₂)
    (B : FramedOneBordism M N) : Prop :=
  ∃ (j₁ : B₁.W → B.W) (j₂ : B₂.W → B.W), ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j₁ ∧ IsOpenEmbedding j₁ ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j₁ x)) ∧ ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ j₂ ∧
    IsOpenEmbedding j₂ ∧ (∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) j₂ x)) ∧
    B₁.framing.IsPreservedBy B.framing j₁ ∧ B₂.framing.IsPreservedBy B.framing j₂ ∧
    IsCompl (range j₁) (range j₂) ∧ j₁ ∘ B₁.inclIn = B.inclIn ∘ dM.equiv ∘ Sum.inl ∧
    j₂ ∘ B₂.inclIn = B.inclIn ∘ dM.equiv ∘ Sum.inr ∧
    j₁ ∘ B₁.inclOut = B.inclOut ∘ dN.equiv ∘ Sum.inl ∧
    j₂ ∘ B₂.inclOut = B.inclOut ∘ dN.equiv ∘ Sum.inr

/-- `B` is the cylinder on `σ : M → N`: arcs, each joining `p` to `σ p`, and no circles.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def IsCylinder (σ : M.carrier → N.carrier) (B : FramedOneBordism M N) : Prop :=
  ∀ x, ∃! p, connectedComponent x = connectedComponent (B.inclIn p) ∧
    connectedComponent x = connectedComponent (B.inclOut (σ p))

end FramedOneBordism

/-- A morphism `M ⟶ N` of `Bord^fr_1`: a class of framed `1`-bordisms under framed diffeomorphism.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def FramedOneBordismClass (M N : FramedZeroManifold) : Type 1 :=
  Quot (FramedOneBordism.FramedDiffeomorphic (M := M) (N := N))

/-- The class `[B]` of a framed bordism.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def FramedOneBordism.toClass {M N : FramedZeroManifold} (B : FramedOneBordism M N) :
    FramedOneBordismClass M N :=
  Quot.mk _ B

/-- `f` is the class of a cylinder on `σ` (the structure maps of disjoint union are these).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
def FramedOneBordismClass.IsCylinder {M N : FramedZeroManifold} (σ : M.carrier → N.carrier)
    (f : FramedOneBordismClass M N) : Prop :=
  ∃ B : FramedOneBordism M N, B.IsCylinder σ ∧ B.toClass = f

/-- The right elbow `pt₊ ⊔ pt₋ → ∅`: the class of a connected (an interval) framed bordism.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, Figure 2.
Catalogue: qt-def-elbow-bordism. -/
def FramedOneBordismClass.IsRightElbow {P E : FramedZeroManifold}
    (_ : FramedZeroManifold.posPoint.DisjointUnion .negPoint P) (_ : IsEmpty E.carrier)
    (f : FramedOneBordismClass P E) : Prop :=
  ∃ B : FramedOneBordism P E, ConnectedSpace B.W ∧ B.toClass = f

/-- The left elbow `∅ → pt₋ ⊔ pt₊`: the class of a connected (an interval) framed bordism.
See more: Pstrągowski, Dualizable objects in bicategories, §1.2, Figure 2.
Catalogue: qt-def-elbow-bordism. -/
def FramedOneBordismClass.IsLeftElbow {E P : FramedZeroManifold} (_ : IsEmpty E.carrier)
    (_ : FramedZeroManifold.negPoint.DisjointUnion .posPoint P)
    (f : FramedOneBordismClass E P) : Prop :=
  ∃ B : FramedOneBordism E P, ConnectedSpace B.W ∧ B.toClass = f

/-- Composition in `Bord^fr_1`: each composite the class of a gluing, with identities and laws.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
structure FramedBordismCategory.Composition where
  /-- The identity `1_M`. -/
  id : ∀ M, FramedOneBordismClass M M
  /-- Composition, `B₁` then `B₂`. -/
  comp : ∀ {M N P},
    FramedOneBordismClass M N → FramedOneBordismClass N P → FramedOneBordismClass M P
  exists_isGluing : ∀ {M N P} (B₁ : FramedOneBordism M N) (B₂ : FramedOneBordism N P),
    ∃ B, B₁.IsGluing B₂ B ∧ comp B₁.toClass B₂.toClass = B.toClass
  id_comp : ∀ {M N} (f : FramedOneBordismClass M N), comp (id M) f = f
  comp_id : ∀ {M N} (f : FramedOneBordismClass M N), comp f (id N) = f
  assoc : ∀ {M N P Q} (f : FramedOneBordismClass M N) (g : FramedOneBordismClass N P)
    (h : FramedOneBordismClass P Q), comp (comp f g) h = comp f (comp g h)

/-- The category on framed `0`-manifolds given by a composition.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
@[instance_reducible]
def FramedBordismCategory.Composition.toCategory (C : FramedBordismCategory.Composition) :
    Category FramedZeroManifold where
  Hom := FramedOneBordismClass
  id := C.id
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

/-- The framed bordism category `Bord^fr_1`: composition by gluing and the symmetric monoidal
structure of disjoint union (unit `∅`), structure isomorphisms the cylinders on the canonical maps.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.8.
Catalogue: qt-def-one-dimensional-framed-bordism-category. -/
structure FramedBordismCategory where
  /-- Composition by gluing. -/
  toComposition : FramedBordismCategory.Composition
  /-- The monoidal structure. -/
  monoidal : letI := toComposition.toCategory; MonoidalCategory FramedZeroManifold
  /-- The symmetry. -/
  symmetric : letI := toComposition.toCategory; SymmetricCategory FramedZeroManifold
  /-- `M ⊗ N = M ⊔ N`. -/
  tensorUnion : letI := toComposition.toCategory;
    ∀ M N : FramedZeroManifold, M.DisjointUnion N (M ⊗ N)
  isEmpty_tensorUnit : letI := toComposition.toCategory; IsEmpty (𝟙_ FramedZeroManifold).carrier
  tensorHom_eq : letI := toComposition.toCategory; ∀ {M₁ N₁ M₂ N₂} (B₁ : FramedOneBordism M₁ N₁)
    (B₂ : FramedOneBordism M₂ N₂), ∃ B, B₁.IsDisjointUnion (tensorUnion M₁ M₂) (tensorUnion N₁ N₂)
      B₂ B ∧ (B₁.toClass ⊗ₘ B₂.toClass : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) = B.toClass
  associator_eq : letI := toComposition.toCategory; ∀ M N P, FramedOneBordismClass.IsCylinder
    ((tensorUnion M (N ⊗ P)).equiv ∘ Sum.map id (tensorUnion N P).equiv ∘ Equiv.sumAssoc _ _ _ ∘
      Sum.map (tensorUnion M N).equiv.symm id ∘ (tensorUnion (M ⊗ N) P).equiv.symm) (α_ M N P).hom
  leftUnitor_eq : letI := toComposition.toCategory; ∀ M, FramedOneBordismClass.IsCylinder
    (Sum.elim (fun e => (isEmpty_tensorUnit.false e).elim) id ∘ (tensorUnion _ M).equiv.symm)
      (λ_ M).hom
  rightUnitor_eq : letI := toComposition.toCategory; ∀ M, FramedOneBordismClass.IsCylinder
    (Sum.elim id (fun e => (isEmpty_tensorUnit.false e).elim) ∘ (tensorUnion M _).equiv.symm)
      (ρ_ M).hom
  braiding_eq : letI := toComposition.toCategory; ∀ M N, FramedOneBordismClass.IsCylinder
    ((tensorUnion N M).equiv ∘ Sum.swap ∘ (tensorUnion M N).equiv.symm) (β_ M N).hom
