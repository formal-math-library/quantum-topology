import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Canon.Lemmas.FurtherNotions.AbelianVariety.Properties
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Retract

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace ComplementaryLemmas.Motive

open AlgebraicGeometry

variable (K : Type u) [Field K]

/-- The smooth proper schemes over `K`. -/
def smoothProper : ObjectProperty (Over (Spec (.of K))) :=
  fun X => Smooth X.hom ∧ IsProper X.hom

/-- Products of smooth proper schemes are smooth and proper. -/
instance : (smoothProper K).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Smooth (𝟙 _)), inferInstanceAs (IsProper (𝟙 _))⟩
  prop_tensor X Y := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    rw [smoothProper, Over.tensorObj_hom]
    exact ⟨inferInstance, inferInstance⟩

/-- The category of smooth proper schemes over `K`, with all morphisms over `K`. -/
abbrev SmoothProperScheme : Type (u + 1) := (smoothProper K).FullSubcategory

/-- An abelian variety, as a smooth proper scheme. -/
def ofAbelianVariety : AbelianVarietyCat K ⥤ SmoothProperScheme K where
  obj A := ⟨A.obj.X, have := A.property; ⟨FurtherNotions.AbelianVariety.smooth A.obj.X, inferInstance⟩⟩
  map f := ObjectProperty.homMk f.hom.hom.hom.hom

variable {K}

instance (X : SmoothProperScheme K) : Smooth X.obj.hom := X.property.1

instance (X : SmoothProperScheme K) : IsProper X.obj.hom := X.property.2

instance (X : SmoothProperScheme K) : IsNoetherian X.obj.left where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace X.obj.hom

/-- The structure morphism `X → Spec K`. -/
def toPoint (X : SmoothProperScheme K) : X ⟶ 𝟙_ (SmoothProperScheme K) :=
  ObjectProperty.homMk (toUnit X.obj)

/-- The diagonal `X → X × X`. -/
def diagonal (X : SmoothProperScheme K) : X ⟶ X ⊗ X :=
  ObjectProperty.homMk (lift (𝟙 X.obj) (𝟙 X.obj))

instance (X : SmoothProperScheme K) : IsClosedImmersion (diagonal X).hom.left :=
  inferInstanceAs (IsClosedImmersion (pullback.diagonal X.obj.hom))

/-- The product of two closed immersions is a closed immersion. -/
instance {X Y Z W : Over (Spec (.of K))} (i : Z ⟶ X) (j : W ⟶ Y) [IsClosedImmersion i.left]
    [IsClosedImmersion j.left] : IsClosedImmersion (i ⊗ₘ j).left := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    ⟨fun _ _ _ _ => inferInstance⟩
  rw [Over.tensorHom_left]
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) ‹_› ‹_› (Over.w i).symm
    (Over.w j).symm

/-- The cycle `[Z]` of a closed subscheme `i : Z → X`. -/
def subschemeCycle (X : SmoothProperScheme K) {Z : Scheme.{u}} (i : Z ⟶ X.obj.left)
    [IsClosedImmersion i] : AlgebraicCycle X.obj.left ℤ :=
  haveI : NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  i.fundamentalCycle

end ComplementaryLemmas.Motive

namespace AlgebraicGeometry

open ComplementaryLemmas.Motive

/-- A category of motives over `K`, for some adequate equivalence relation of algebraic cycles: a
`ℚ`-linear tensor category `C` in which idempotents split, with a contravariant functor `h` on the
smooth proper schemes over `K`, projective or not, which takes products to tensor products, and with
the Tate motives `ℚ(n)`. The maps `𝟙 → h(X)(r)` are the rational combinations of cycles of
codimension `r` on `X`, and `h(X)` is dual to `h(X)(d)` for `X` of dimension `d`; so the maps
`h(X) → h(Y)` are the correspondences. The pairing of `h(A)` with `h(A^∨)`
is this duality for `A`, with a polarization `A → A^∨` and a Tate twist. That a category
of motives exists is a theorem, which is not proved here.
Original citation: Milne (2008), Abelian Varieties.
See more: Stacks Project, Tag 0FG9; Kahn, Sujatha, Birational motives, I: pure birational motives,
arXiv:0902.4902, §1.
Catalogue: nt-con-motive-of-an-abelian-variety. -/
structure MotiveFunctor (K : Type u) [Field K] (C : Type*) [Category C] [Preadditive C]
    [Linear ℚ C] [IsIdempotentComplete C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℚ C] where
  /-- The functor `h`: a scheme `X` goes to its motive, a morphism `f` to the pull-back `f^*`. -/
  functor : (SmoothProperScheme K)ᵒᵖ ⥤ C
  /-- `h(X × Y) = h(X) ⊗ h(Y)`, and the motive of the point is the unit `𝟙 = ℚ`. -/
  [braided : functor.Braided]
  /-- The Tate motives `ℚ(n)`. -/
  tate : Discrete (Multiplicative ℤ) ⥤ C
  /-- `ℚ(m + n) = ℚ(m) ⊗ ℚ(n)`. -/
  [braidedTate : tate.Braided]
  /-- The class `𝟙 → h(X)(r)` of a cycle of codimension `r`, up to rational equivalence. -/
  cycleClass (X : SmoothProperScheme K) (r : ℕ) :
    X.obj.left.ChowGroup r →+ (𝟙_ C ⟶ functor.obj (op X) ⊗ tate.obj ⟨.ofAdd r⟩)
  /-- The maps `𝟙 → h(X)(r)` are the rational combinations of classes of cycles. -/
  span_cycleClass (X : SmoothProperScheme K) (r : ℕ) :
    Submodule.span ℚ (Set.range (cycleClass X r)) = ⊤
  /-- The class of the flat pull-back of a cycle is the pull-back of its class. -/
  cycleClass_flatPullback {X Y : SmoothProperScheme K} (f : X ⟶ Y) [Flat f.hom.left] {r : ℕ}
    (z : Y.obj.left.cycles r) (hz : f.hom.left.flatPullbackCycle z ∈ X.obj.left.cycles r) :
    cycleClass X r (QuotientAddGroup.mk ⟨_, hz⟩) =
      cycleClass Y r (QuotientAddGroup.mk z) ≫ functor.map f.op ▷ _
  /-- For any `f : X → Y` and a smooth closed `Z ⊆ Y` whose preimage has the same codimension as
  `Z`, the class of the preimage is the pull-back of the class of `Z`. -/
  cycleClass_preimage {X Y : SmoothProperScheme K} (f : X ⟶ Y) {Z : Scheme.{u}}
    (i : Z ⟶ Y.obj.left) [IsClosedImmersion i] [Smooth (i ≫ Y.obj.hom)] {r : ℕ}
    (hZ : subschemeCycle Y i ∈ Y.obj.left.cycles r)
    (hf : subschemeCycle X (pullback.fst f.hom.left i) ∈ X.obj.left.cycles r) :
    cycleClass X r (QuotientAddGroup.mk ⟨_, hf⟩) =
      cycleClass Y r (QuotientAddGroup.mk ⟨_, hZ⟩) ≫ functor.map f.op ▷ _
  /-- The class of `Z × W` is the tensor product of the classes of `Z` and `W`. -/
  cycleClass_tensor {X Y : SmoothProperScheme K} {Z W : Over (Spec (.of K))} (i : Z ⟶ X.obj)
    (j : W ⟶ Y.obj) [IsClosedImmersion i.left] [IsClosedImmersion j.left] {r s : ℕ}
    (hZ : subschemeCycle X i.left ∈ X.obj.left.cycles r)
    (hW : subschemeCycle Y j.left ∈ Y.obj.left.cycles s)
    (h : subschemeCycle (X ⊗ Y) (i ⊗ₘ j).left ∈ (X ⊗ Y).obj.left.cycles (r + s)) :
    cycleClass (X ⊗ Y) (r + s) (QuotientAddGroup.mk ⟨_, h⟩) =
      (λ_ (𝟙_ C)).inv ≫ (cycleClass X r (QuotientAddGroup.mk ⟨_, hZ⟩) ⊗ₘ
        cycleClass Y s (QuotientAddGroup.mk ⟨_, hW⟩)) ≫ tensorμ _ _ _ _ ≫
          (μ functor (op X) (op Y) ⊗ₘ μ tate ⟨.ofAdd (r : ℤ)⟩ ⟨.ofAdd (s : ℤ)⟩)
  /-- Poincaré duality: for `X` of dimension `d`, the motives `h(X)` and `h(X)(d)` are dual to each
  other. The duality is given by the class of the diagonal, and the value of the class of a
  zero-cycle on `1` is its degree. -/
  exists_exactPairing (X : SmoothProperScheme K) (d : ℕ) [SmoothOfRelativeDimension d X.obj.hom]
    (hX : subschemeCycle (X ⊗ X) (diagonal X).hom.left ∈ (X ⊗ X).obj.left.cycles d) :
    ∃ p : ExactPairing (functor.obj (op X)) (functor.obj (op X) ⊗ tate.obj ⟨.ofAdd d⟩),
      p.coevaluation' = cycleClass (X ⊗ X) d (QuotientAddGroup.mk ⟨_, hX⟩) ≫
        δ functor (op X) (op X) ▷ _ ≫ (α_ _ _ _).hom ∧
      ∀ z : X.obj.left.cycles d, cycleClass X d (QuotientAddGroup.mk z) ≫ (ρ_ _).inv ≫
        _ ◁ (ε functor ≫ functor.map (toPoint X).op) ≫ p.evaluation' =
          (X.obj.hom.cycleDegree z : ℚ) • 𝟙 _
  /-- Every motive is a direct summand of some `h(X)(n)`. -/
  exists_retract (M : C) : ∃ (X : SmoothProperScheme K) (n : ℤ),
    Nonempty (Retract M (functor.obj (op X) ⊗ tate.obj ⟨.ofAdd n⟩))
  /-- Abelian varieties, with their homomorphisms, are embedded in the motives. -/
  faithful : ((ofAbelianVariety K).op ⋙ functor).Faithful

/-- The motive `h(A)` of an abelian variety `A`.
Original citation: Milne (2008), Abelian Varieties.
See more: Stacks Project, Tag 0FG9; Kahn, Sujatha, Birational motives, I: pure birational motives,
arXiv:0902.4902, §1.
Catalogue: nt-con-motive-of-an-abelian-variety. -/
def MotiveFunctor.motive {K : Type u} [Field K] {C : Type*} [Category C] [Preadditive C]
    [Linear ℚ C] [IsIdempotentComplete C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℚ C] (h : MotiveFunctor K C)
    (A : AbelianVarietyCat K) : C :=
  h.functor.obj (op ((ofAbelianVariety K).obj A))

end AlgebraicGeometry
