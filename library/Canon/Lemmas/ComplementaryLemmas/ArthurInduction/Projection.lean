import Canon.Lemmas.ComplementaryLemmas.ModuleCategory
import Canon.Lemmas.PrTensor.ModuleOverBase
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The projection formula of a monoidal adjunction

Let `L : C ⥤ D` be a monoidal functor with right adjoint `R`. Then `C` acts on `D` by
`c ⊙ d = L c ⊗ d`, and `R` is lax linear by the canonical maps `c ⊗ R d ⟶ R (L c ⊗ d)`. The
projection formula says that these maps are invertible; `R` is then a functor of left module
categories over `C`.

* `ComplementaryLemmas.projectionHom`: the canonical map `c ⊗ R d ⟶ R (L c ⊗ d)`.
* `ComplementaryLemmas.leftLinearOfProjection`: the linear structure on `R` if these are invertible.
-/

open CategoryTheory MonoidalCategory Functor.LaxLeftLinear Functor.OplaxMonoidal

open scoped MonoidalLeftAction

namespace ComplementaryLemmas

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {L : C ⥤ D} [L.Monoidal] {R : D ⥤ C} (adj : L ⊣ R)

/-- The canonical map `c ⊗ R d ⟶ R (L c ⊗ d)` of a monoidal functor `L` with right adjoint `R`:
the adjunct of `L (c ⊗ R d) ≅ L c ⊗ L (R d) ⟶ L c ⊗ d`. -/
def projectionHom (c : C) (d : D) : c ⊗ R.obj d ⟶ R.obj (L.obj c ⊗ d) :=
  adj.homEquiv _ _ (δ L c (R.obj d) ≫ L.obj c ◁ adj.counit.app d)

/-- The adjunct of the canonical map `c ⊗ R d ⟶ R (L c ⊗ d)`. -/
@[reassoc]
theorem map_projectionHom_counit (c : C) (d : D) :
    L.map (projectionHom adj c d) ≫ adj.counit.app (L.obj c ⊗ d) =
      δ L c (R.obj d) ≫ L.obj c ◁ adj.counit.app d :=
  (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

/-- The canonical map `c ⊗ R d ⟶ R (L c ⊗ d)` is natural in `c`. -/
theorem projectionHom_naturality_left {c c' : C} (f : c ⟶ c') (d : D) :
    f ▷ R.obj d ≫ projectionHom adj c' d = projectionHom adj c d ≫ R.map (L.map f ▷ d) := by
  apply (adj.homEquiv _ _).symm.injective
  simp [Adjunction.homEquiv_counit, map_projectionHom_counit, map_projectionHom_counit_assoc,
    whisker_exchange]

/-- The canonical map `c ⊗ R d ⟶ R (L c ⊗ d)` is natural in `d`. -/
theorem projectionHom_naturality_right (c : C) {d d' : D} (f : d ⟶ d') :
    c ◁ R.map f ≫ projectionHom adj c d' = projectionHom adj c d ≫ R.map (L.obj c ◁ f) := by
  apply (adj.homEquiv _ _).symm.injective
  simp [Adjunction.homEquiv_counit, map_projectionHom_counit, map_projectionHom_counit_assoc,
    ← whiskerLeft_comp, ← δ_natural_right_assoc]

/-- The canonical map `c ⊗ R d ⟶ R (L c ⊗ d)` is compatible with the associators. -/
theorem projectionHom_associativity (c c' : C) (d : D) :
    projectionHom adj (c ⊗ c') d ≫ R.map (δ L c c' ▷ d ≫ (α_ _ _ _).hom) =
      (α_ c c' (R.obj d)).hom ≫ c ◁ projectionHom adj c' d ≫
        projectionHom adj c (L.obj c' ⊗ d) := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, map_projectionHom_counit,
    map_projectionHom_counit_assoc, Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    Adjunction.counit_naturality_assoc, ← δ_natural_right_assoc, ← whiskerLeft_comp]
  simp [whisker_exchange_assoc]

/-- The canonical map `𝟙 ⊗ R d ⟶ R (L 𝟙 ⊗ d)` is compatible with the unitors. -/
theorem projectionHom_unitality (d : D) :
    (λ_ (R.obj d)).hom = projectionHom adj (𝟙_ C) d ≫ R.map (η L ▷ d ≫ (λ_ d).hom) := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, map_projectionHom_counit_assoc, Functor.map_comp,
    Category.assoc, Adjunction.counit_naturality, Adjunction.counit_naturality_assoc]
  simp [whisker_exchange_assoc]

/-- The right adjoint `R` of a monoidal functor `L : C ⥤ D` is lax linear over `C`, which acts on
`D` by `c ⊙ₗ d = L c ⊗ d`. -/
@[reducible]
def laxLeftLinearOfAdjunction :
    letI := PrTensorLemmas.actionAlong L D
    R.LaxLeftLinear C :=
  letI := PrTensorLemmas.actionAlong L D
  { μₗ := fun c d => projectionHom adj c d
    μₗ_naturality_left := fun f d => projectionHom_naturality_left adj f d
    μₗ_naturality_right := fun c _ _ f => projectionHom_naturality_right adj c f
    μₗ_associativity := fun c c' d => projectionHom_associativity adj c c' d
    μₗ_unitality := fun d => projectionHom_unitality adj d }

/-- If the projection formula holds for a monoidal functor `L : C ⥤ D` with right adjoint `R`,
i.e. the canonical maps `c ⊗ R d ⟶ R (L c ⊗ d)` are invertible, then `R` is linear over `C`, which
acts on `D` by `c ⊙ₗ d = L c ⊗ d`. -/
@[reducible]
noncomputable def leftLinearOfProjection (h : ∀ c d, IsIso (projectionHom adj c d)) :
    letI := PrTensorLemmas.actionAlong L D
    R.LeftLinear C :=
  letI := PrTensorLemmas.actionAlong L D
  letI := laxLeftLinearOfAdjunction adj
  leftLinearOfIsIso R h

end ComplementaryLemmas
