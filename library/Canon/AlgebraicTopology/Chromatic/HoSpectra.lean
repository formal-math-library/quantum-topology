import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# The stable homotopy category with its smash product

Chromatic homotopy theory is read here in a category `C` with a shift and a tensor product.
`ComplementaryLemmas.HoSpectra C` says that `C` is the homotopy category of spectra, that the shift is the
suspension and that the tensor product is the smash product. `ComplementaryLemmas.RepresentsTheory S E`
says that the spectrum `S` represents the multiplicative cohomology theory `E`.
-/

noncomputable section

universe u

open CategoryTheory ExtendedSupercohomology Limits MonoidalCategory Opposite Pretriangulated
  SequentialSpectrum

namespace ComplementaryLemmas

/-- The tensor product of a triangulated category is exact in each variable and preserves countable
sums: tensoring a distinguished triangle with an object gives the first two maps of a distinguished
triangle, and tensoring with an object preserves countable coproducts. -/
structure IsExactTensor (B : Type*) [Category* B] [MonoidalCategory B] [Preadditive B]
    [HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] :
    Prop where
  whiskerRight {T : Triangle B} (hT : T ∈ distTriang B) (N : B) :
    ∃ h : T.obj₃ ⊗ N ⟶ (T.obj₁ ⊗ N)⟦(1 : ℤ)⟧,
      Triangle.mk (T.mor₁ ▷ N) (T.mor₂ ▷ N) h ∈ distTriang B
  whiskerLeft {T : Triangle B} (hT : T ∈ distTriang B) (N : B) :
    ∃ h : N ⊗ T.obj₃ ⟶ (N ⊗ T.obj₁)⟦(1 : ℤ)⟧,
      Triangle.mk (N ◁ T.mor₁) (N ◁ T.mor₂) h ∈ distTriang B
  tensorRight (N : B) : PreservesColimitsOfShape (Discrete ℕ) (tensorRight N)
  tensorLeft (N : B) : PreservesColimitsOfShape (Discrete ℕ) (tensorLeft N)

/-- How `C` is the stable homotopy category: an equivalence with the homotopy category of spectra
that carries the suspension to the shift, and `Σ^∞₊ (X × Y)` to `Σ^∞₊ X ⊗ Σ^∞₊ Y`. The tensor
product of `C` is exact and preserves countable sums, and this makes it the smash product: every
spectrum is the sequential homotopy colimit of shifted suspension spectra. -/
structure HoSpectra (C : Type*) [Category* C] [Preadditive C] [HasShift C ℤ]
    [MonoidalCategory C] where
  /-- The equivalence with the homotopy category of spectra. -/
  equiv : HomotopyCategory.{u} ≌ C
  /-- The shift is the suspension. -/
  shiftIso : hoSuspension ⋙ equiv.functor ≅ equiv.functor ⋙ shiftFunctor C (1 : ℤ)
  /-- `Σ^∞₊ (X × Y) ≅ Σ^∞₊ X ⊗ Σ^∞₊ Y`, with the unit `Σ^∞₊` of a point. -/
  monoidal : (suspensionPlus ⋙ equiv.functor).Monoidal
  [hasZeroObject : HasZeroObject C]
  [additive (n : ℤ) : (shiftFunctor C n).Additive]
  /-- The cofibre sequences. -/
  [pretriangulated : Pretriangulated C]
  isExactTensor : IsExactTensor C

variable (E : MultiplicativeCohomologyTheory.{u})

/-- The cohomology groups `Eⁿ(X)` of spaces, in the universe of the homotopy category of spectra. -/
def absoluteGroups (n : ℤ) : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  TopPair.incl.op ⋙ E.A n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The projection `X × S¹ ⟶ X`. -/
def circleFst : timesCircle.{u} ⟶ 𝟭 TopCat.{u} where
  app X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The product with a class `t` of the circle, `Eⁿ(X) ⟶ Eⁿ⁺¹(X × S¹)`. -/
def circleProduct
    (t : (TopPair.incl.op ⋙ E.A 1).obj (op (timesCircle.obj (TopCat.of PUnit.{u + 1})))) (n : ℤ) :
    absoluteGroups E n ⟶ timesCircle.op ⋙ absoluteGroups E (n + 1) where
  app X := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun x => ULift.up <|
      E.mul (timesCircle.obj X.unop) rfl
        (((TopPair.incl.op ⋙ E.A n).map (circleFst.app X.unop).op).hom x.down)
        (((TopPair.incl.op ⋙ E.A 1).map
          (timesCircle.map (TopCat.ofHom (.const X.unop PUnit.unit))).op).hom t))
    fun x y => ULift.ext _ _ <|
      DFunLike.congr_fun ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)) _
  naturality X Y f := by
    ext x
    refine ULift.ext _ _ ?_
    refine Eq.trans ?_ (E.map_mul (timesCircle.map f.unop) rfl _ _).symm
    have h (m : ℤ) {U V W : TopCat.{u}} (a : U ⟶ V) (b : V ⟶ W)
        (z : (TopPair.incl.op ⋙ E.A m).obj (op W)) :
        ((TopPair.incl.op ⋙ E.A m).map a.op).hom (((TopPair.incl.op ⋙ E.A m).map b.op).hom z) =
          ((TopPair.incl.op ⋙ E.A m).map (a ≫ b).op).hom z := by
      rw [op_comp, Functor.map_comp]; rfl
    rw [h, h]
    exact congrArg (fun z => E.mul _ rfl z _) (h n (circleFst.app Y.unop) f.unop x.down)

/-- The spectrum `S` represents the cohomology theory `E`: `Eⁿ(X) ≅ [Σ^∞₊ X, Σⁿ S]` for all spaces
`X` and integers `n`, naturally in `X` and compatibly with suspension, which in `E` is the product
with a class of the circle. -/
def RepresentsTheory (S : SequentialSpectrum.{u}) : Prop :=
  ∃ t, IsRepresentedBy S (absoluteGroups E) (circleProduct E t)

end ComplementaryLemmas
