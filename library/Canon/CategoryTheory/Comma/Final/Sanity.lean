import Canon.CategoryTheory.Comma.Final
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.PEmpty

namespace CategoryTheory.CostructuredArrow.Sanity

open Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]
  {C : Type u₃} [Category.{v₃} C]

/-- The canonical map restricted along the leg at `[i, f : α(i) → j]` is `X(f)`.
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
theorem ι_colimitToObj (α : I ⥤ J) (X : J ⥤ C) (j : J) [HasColimit (projComp α j ⋙ X)]
    (f : CostructuredArrow α j) :
    colimit.ι (projComp α j ⋙ X) f ≫ colimitToObj α X j = X.map f.hom :=
  colimit.ι_desc _ _

/-- Agreement with Mathlib: `coconeObj α X j` is isomorphic (identity on vertices) to the cocone
`coconeAt j` of the left extension `X` of `α ⋙ X` along `α` with unit `𝟙 (α ⋙ X)`; the legs
differ only by `𝟙 ≫ _`.
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
def coconeObjIsoCoconeAt (α : I ⥤ J) (X : J ⥤ C) (j : J) :
    coconeObj α X j ≅ (Functor.LeftExtension.mk X (𝟙 (α ⋙ X))).coconeAt j :=
  Cocone.ext (Iso.refl _) fun f ↦ by
    dsimp [coconeObj, Functor.LeftExtension.mk]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- For `α = 𝟭 J` the comma category `(𝟭 J ↓ j)` has the terminal object `(j, 𝟙 j)`, and the
canonical map `colim u_j*X ⟶ X_j` is an isomorphism.
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
theorem isIso_colimitToObj_id (X : J ⥤ C) (j : J) [HasColimit (projComp (𝟭 J) j ⋙ X)] :
    IsIso (colimitToObj (𝟭 J) X j) := by
  have ht := CostructuredArrow.mkIdTerminal (S := 𝟭 J) (Y := j)
  have hι := (colimit.isColimit (projComp (𝟭 J) j ⋙ X)).isIso_ι_app_of_isTerminal _ ht
  have h : colimit.ι (projComp (𝟭 J) j ⋙ X) (mk (𝟙 ((𝟭 J).obj j))) ≫
      colimitToObj (𝟭 J) X j = 𝟙 _ := by
    rw [ι_colimitToObj]
    exact X.map_id j
  have : IsIso (colimit.ι (projComp (𝟭 J) j ⋙ X) (mk (𝟙 ((𝟭 J).obj j)))) := hι
  rw [← IsIso.inv_eq_of_hom_inv_id h]
  exact (asIso (colimit.ι (projComp (𝟭 J) j ⋙ X) (mk (𝟙 ((𝟭 J).obj j))))).isIso_inv

/-- Non-instance: for `α` out of the empty category the comma category is empty, so the colimit
is empty, and the canonical map to the one-point set `X_j = PUnit` is not an isomorphism.
Catalogue: ht-con-forgetful-functor-u-j-and-canonical-map-colim-u-j-x-x-j. -/
theorem not_isIso_colimitToObj_empty :
    ¬ IsIso (colimitToObj (Functor.empty.{0} (Discrete PUnit.{1}))
      ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}) ⟨⟨⟩⟩) := by
  intro h
  obtain ⟨f, -, -⟩ := Types.jointly_surjective' (inv (colimitToObj (Functor.empty.{0}
    (Discrete PUnit.{1})) ((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}) ⟨⟨⟩⟩) PUnit.unit)
  exact f.left.as.elim

end CategoryTheory.CostructuredArrow.Sanity

namespace SSet.Sanity

open CategoryTheory MorphismProperty Simplicial

universe u

/-- The map out of a simplicial set with no simplices. -/
def homOfIsEmpty {Z W : SSet.{u}} (h : ∀ n, IsEmpty (Z.obj n)) : Z ⟶ W where
  app n := ↾fun x ↦ ((h n).false x).elim
  naturality n _ _ := by
    ext x
    exact ((h n).false x).elim

/-- The empty subcomplex has no simplices. -/
lemma isEmpty_bot (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((⊥ : X.Subcomplex) : SSet.{u}).obj n) :=
  ⟨fun x ↦ by simpa using x.2⟩

/-- The identity map of any simplicial set is cofinal. Catalogue: ht-def-cofinal-functor. -/
theorem cofinalMorphisms_id (X : SSet.{u}) : cofinalMorphisms (𝟙 X) :=
  ⟨_, 𝟙 _, _, MorphismProperty.llp_of_isIso _ _, MorphismProperty.rlp_of_isIso _ _,
    Category.id_comp _⟩

/-- Non-instance: the map from the empty simplicial set to `Δ[0]` is not cofinal (so the empty
simplicial set has no initial vertex in any sense, and finality is not "factors through a right
anodyne extension" alone). Catalogue: ht-def-cofinal-functor. -/
theorem not_cofinalMorphisms_bot_ι :
    ¬ cofinalMorphisms (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  rintro ⟨A', i, q, hi, hq, -⟩
  have h0 : ∀ n, IsEmpty ((∂Δ[0] : SSet.{u}).obj n) := by
    intro n
    rw [boundary_zero]
    exact isEmpty_bot _ n
  have : HasLiftingProperty (boundary.{u} 0).ι q :=
    hq _ (modelCategoryQuillen.boundary_ι_mem_I 0)
  let v : (opFunctor.obj (Δ[0] : SSet.{u})) _⦋0⦌ := opObjEquiv.symm (stdSimplex.const 0 0 _)
  have sq : CommSq (homOfIsEmpty h0) (boundary.{u} 0).ι q (const v) := ⟨by ext⟩
  let x₀ : A' _⦋0⦌ := sq.lift.app _ (stdSimplex.const 0 0 _)
  have hp : rightHornInclusions.rlp (⊥ : A'.Subcomplex).ι := by
    intro X Y g hg
    simp only [rightHornInclusions, iSup_iff] at hg
    obtain ⟨n, ⟨k⟩⟩ := hg
    exact ⟨fun {f} {_} _ ↦ ((isEmpty_bot A' _).false
      (f.app _ (horn.face k.succ 0 (Fin.succ_ne_zero k).symm))).elim⟩
  have : HasLiftingProperty i (⊥ : A'.Subcomplex).ι := hi _ hp
  have hop : ∀ n, IsEmpty ((opFunctor.obj ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).obj
      n) := fun n ↦ ⟨fun x ↦ (isEmpty_bot _ _).false (opObjEquiv x)⟩
  have sq₂ : CommSq (homOfIsEmpty hop) i (⊥ : A'.Subcomplex).ι (𝟙 A') :=
    ⟨by ext n x; exact ((hop n).false x).elim⟩
  exact ((isEmpty_bot A' _).false (sq₂.lift.app _ x₀)).elim

end SSet.Sanity
