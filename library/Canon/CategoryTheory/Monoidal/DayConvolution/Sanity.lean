import Canon.CategoryTheory.Monoidal.DayConvolution
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Monoidal.Discrete

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

namespace DayConvolutionSanity

/-- The shift `((m, a'), b') ↦ ((m, a' ⊗ a), b' ⊗ b)` of Definition 2.2.6, as a
bifunctor. -/
def mappingShift (M A B : Type u) [Category.{v} M] [Category.{v} A] [Category.{v} B]
    [MonoidalCategory A] [MonoidalCategory B] : (A × B) × ((M × A) × B) ⥤ (M × A) × B :=
  Functor.prod' (Functor.prod' (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.fst _ _) (Functor.prod'
      (Prod.snd _ _ ⋙ Prod.fst _ _ ⋙ Prod.snd _ _) (Prod.fst _ _ ⋙ Prod.fst _ _) ⋙ tensor A))
    (Functor.prod' (Prod.snd _ _ ⋙ Prod.snd _ _) (Prod.fst _ _ ⋙ Prod.snd _ _) ⋙ tensor B)

/-- The end diagram `(j, j') ↦ [p*X(j), Y(j' ⊗ c)]` of the powering at `c`. -/
abbrev powDiag {C R : Type u} [Category.{v} C] [Category.{v} R] [MonoidalCategory C]
    [MonoidalCategory R] {V : Type w} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
    (X : C ⥤ V) (Y : C × R ⥤ V) (c : C × R) : (C × R)ᵒᵖ ⥤ C × R ⥤ V :=
  ((dayConvolutionInternalHomDiagramFunctor (Prod.fst _ _ ⋙ X)).obj Y).obj c

/-- The end diagram `(j, j') ↦ [X(j), Y(j' ⊗ c)]` of the Day internal hom at `c`. -/
abbrev dayDiag {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : Type w} [Category.{v} V]
    [MonoidalCategory V] [MonoidalClosed V] (X Y : C ⥤ V) (c : C) : Cᵒᵖ ⥤ C ⥤ V :=
  ((dayConvolutionInternalHomDiagramFunctor X).obj Y).obj c

/-- The powering `Map(X, Y)` is an internal hom `Hom(p*X, Y)` of Day convolution in Mathlib's
sense. -/
theorem powering_isDayInternalHom {C R : Type u} [Category.{v} C] [Category.{v} R]
    [MonoidalCategory C] [MonoidalCategory R] {V : Type w} [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] [∀ F : (C × R)ᵒᵖ ⥤ C × R ⥤ V, HasEnd F] (X : C ⥤ V) (Y : C × R ⥤ V) :
    Nonempty
      (DayConvolutionInternalHom (Prod.fst _ _ ⋙ X) Y (MonoidalCategory.powering X Y)) :=
  ⟨{ π c j := end_.π (powDiag X Y c) j
     hπ c _ _ f := end_.condition (powDiag X Y c) f
     isLimitWedge c := Multifork.IsLimit.mk _
       (fun E => end_.lift (F := powDiag X Y c) (fun j => E.ι j)
         fun _ _ f => Wedge.condition E f)
       (fun _ j => end_.lift_π (F := powDiag X Y c) _ _ j)
       (fun _ _ hm => end_.hom_ext fun j =>
         (hm j).trans (end_.lift_π (F := powDiag X Y c) _ _ j).symm)
     map_comp_π f j :=
       end_.map_π (((dayConvolutionInternalHomDiagramFunctor (Prod.fst _ _ ⋙ X)).obj Y).map f)
         j }⟩

section UnitRight

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] {V : Type w} [Category.{u} V]
  [MonoidalCategory V] [MonoidalClosed V]
  [∀ F : (C × Discrete PUnit.{u + 1})ᵒᵖ ⥤ C × Discrete PUnit.{u + 1} ⥤ V, HasEnd F]
  [∀ F : Cᵒᵖ ⥤ C ⥤ V, HasEnd F]
  (X : C ⥤ V) (Y : C × Discrete PUnit.{u + 1} ⥤ V) (c : C)

/-- The end diagram of the powering at `(c, ∗)`. -/
abbrev unitRightPowDiag :=
  ((dayConvolutionInternalHomDiagramFunctor (Prod.fst _ _ ⋙ X)).obj Y).obj
    (c, (⟨⟨⟩⟩ : Discrete PUnit.{u + 1}))

/-- The end diagram of the Day internal hom `Hom(X, Y(−, ∗))` at `c`. -/
abbrev unitRightDayDiag :=
  ((dayConvolutionInternalHomDiagramFunctor X).obj
    ((𝟭 C).prod' ((Functor.const C).obj ⟨⟨⟩⟩) ⋙ Y)).obj c

/-- `R/L = ∗`: over the unit category `Discrete PUnit` the powering `Map(X, Y)` is the Day
internal hom `Hom(X, Y)` (cf. Definition 2.2.5). -/
theorem powering_unit_right :
    Nonempty ((MonoidalCategory.powering X Y).obj (c, ⟨⟨⟩⟩) ≅
      (MonoidalCategory.dayInternalHom X
        ((𝟭 C).prod' ((Functor.const C).obj ⟨⟨⟩⟩) ⋙ Y)).obj c) :=
  ⟨{ hom := end_.lift (F := unitRightDayDiag X Y c)
        (fun l => end_.π (unitRightPowDiag X Y c) (l, ⟨⟨⟩⟩)) (fun l l' f => by
          have := end_.condition (unitRightPowDiag X Y c) (i := (l, ⟨⟨⟩⟩)) (j := (l', ⟨⟨⟩⟩))
            (f, 𝟙 _)
          dsimp at this ⊢
          exact this)
     inv := end_.lift (F := unitRightPowDiag X Y c)
        (fun j => end_.π (unitRightDayDiag X Y c) j.1) (fun j j' g => by
          obtain ⟨l, ⟨⟨⟩⟩⟩ := j
          obtain ⟨l', ⟨⟨⟩⟩⟩ := j'
          obtain ⟨g₁, g₂⟩ := g
          obtain rfl : g₂ = 𝟙 _ := Subsingleton.elim _ _
          have := end_.condition (unitRightDayDiag X Y c) g₁
          dsimp at this ⊢
          exact this)
     hom_inv_id := end_.hom_ext fun j => by
       obtain ⟨l, ⟨⟨⟩⟩⟩ := j
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp]
     inv_hom_id := end_.hom_ext fun _ => by
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp] }⟩

end UnitRight

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

open MonoidalClosed in
/-- Vertices of `Map_M(X, Y)(a, b)` are maps `X(m, a') → Y(m, a' ⊗ a, b' ⊗ b)`, natural in
`(m, a', b')`. -/
theorem mappingObject_vertices {M A B : Type u} [Category.{v} M] [Category.{v} A]
    [Category.{v} B] [MonoidalCategory A] [MonoidalCategory B] {V : Type w} [Category.{v} V]
    [MonoidalCategory V] [MonoidalClosed V]
    [∀ F₁ F₂ : (M × A) × B ⥤ V, Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂]
    (X : M × A ⥤ V) (Y : (M × A) × B ⥤ V) (a : A) (b : B) :
    Nonempty ((𝟙_ V ⟶ (MonoidalCategory.mappingObject X Y).obj (a, b)) ≃
      (Prod.fst _ _ ⋙ X ⟶ (Functor.curry.obj (mappingShift M A B ⋙ Y)).obj (a, b))) :=
  ⟨(eHomEquiv V).symm⟩

section TrivialBase

open MonoidalClosed

variable {A B : Type u} [Category.{u} A] [Category.{u} B] [MonoidalCategory A]
  [MonoidalCategory B] {V : Type w} [Category.{u} V] [MonoidalCategory V] [MonoidalClosed V]
  [∀ F₁ F₂ : (Discrete PUnit.{u + 1} × A) × B ⥤ V,
    Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂]
  [∀ F : (A × B)ᵒᵖ ⥤ A × B ⥤ V, HasEnd F]
  (X : Discrete PUnit.{u + 1} × A ⥤ V) (Y : (Discrete PUnit.{u + 1} × A) × B ⥤ V)
  (a : A) (b : B)

/-- `X` restricted to `∗ × L/M`. -/
abbrev trivialBaseX :=
  ((Functor.const A).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})).prod' (𝟭 A) ⋙ X

/-- `Y` restricted to `(∗ × L/M) × R/L`. -/
abbrev trivialBaseY :=
  ((Prod.fst A B ⋙ (Functor.const A).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})).prod'
    (Prod.fst A B)).prod' (Prod.snd A B) ⋙ Y

/-- The end diagram of the powering of the restrictions at `(a, b)`. -/
abbrev trivialBasePowDiag :=
  ((dayConvolutionInternalHomDiagramFunctor (Prod.fst _ _ ⋙ trivialBaseX X)).obj
    (trivialBaseY Y)).obj (a, b)

/-- The end diagram of the mapping object at `(a, b)`. -/
abbrev trivialBaseMapDiag :=
  Enriched.FunctorCategory.diagram V (Prod.fst _ _ ⋙ X)
    ((Functor.curry.obj (mappingShift _ A B ⋙ Y)).obj (a, b))

/-- `M = ∗`: over the unit category `Discrete PUnit` the mapping object `Map_M(X, Y)` is the
powering `Map(X, Y)` of Definition 2.2.5. -/
theorem mappingObject_trivial_base :
    Nonempty ((MonoidalCategory.mappingObject X Y).obj (a, b) ≅
      (MonoidalCategory.powering (trivialBaseX X) (trivialBaseY Y)).obj (a, b)) :=
  ⟨{ hom := end_.lift (F := trivialBasePowDiag X Y a b)
        (fun j => end_.π (trivialBaseMapDiag X Y a b) ((⟨⟨⟩⟩, j.1), j.2)) (fun j j' f => by
          have := end_.condition (trivialBaseMapDiag X Y a b) (i := ((⟨⟨⟩⟩, j.1), j.2))
            (j := ((⟨⟨⟩⟩, j'.1), j'.2)) ((𝟙 _, f.1), f.2)
          dsimp [trivialBasePowDiag, trivialBaseMapDiag, mappingShift,
            Enriched.FunctorCategory.diagram] at this ⊢
          simp only [tensorHom_id, eHomFunctor_obj_map, eHomFunctor_map_app, Quiver.Hom.unop_op,
            enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
            enrichedOrdinaryCategorySelf_eHomWhiskerRight] at this ⊢
          exact this)
     inv := end_.lift (F := trivialBaseMapDiag X Y a b)
        (fun j => end_.π (trivialBasePowDiag X Y a b) (j.1.2, j.2)) (fun j j' g => by
          obtain ⟨⟨⟨⟨⟩⟩, a₁⟩, b₁⟩ := j
          obtain ⟨⟨⟨⟨⟩⟩, a₂⟩, b₂⟩ := j'
          obtain ⟨⟨g₁, g₂⟩, g₃⟩ := g
          obtain rfl : g₁ = 𝟙 _ := Subsingleton.elim _ _
          have := end_.condition (trivialBasePowDiag X Y a b) (i := (a₁, b₁)) (j := (a₂, b₂))
            (g₂, g₃)
          dsimp [trivialBasePowDiag, trivialBaseMapDiag, mappingShift,
            Enriched.FunctorCategory.diagram] at this ⊢
          simp only [tensorHom_id, eHomFunctor_obj_map, eHomFunctor_map_app, Quiver.Hom.unop_op,
            enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
            enrichedOrdinaryCategorySelf_eHomWhiskerRight] at this ⊢
          exact this)
     hom_inv_id := end_.hom_ext fun j => by
       obtain ⟨⟨⟨⟨⟩⟩, a₁⟩, b₁⟩ := j
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp]
       rfl
     inv_hom_id := end_.hom_ext fun _ => by
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp] }⟩

end TrivialBase

section EqualBase

open MonoidalClosed

variable {M : Type u} [Category.{u} M] {V : Type w} [Category.{u} V] [MonoidalCategory V]
  [MonoidalClosed V]
  [∀ F₁ F₂ : (M × Discrete PUnit.{u + 1}) × Discrete PUnit.{u + 1} ⥤ V,
    Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂]
  [∀ F₁ F₂ : M ⥤ V, Enriched.FunctorCategory.HasEnrichedHom V F₁ F₂]
  (X : M × Discrete PUnit.{u + 1} ⥤ V)
  (Y : (M × Discrete PUnit.{u + 1}) × Discrete PUnit.{u + 1} ⥤ V)

/-- `X` restricted to `M = M × ∗`. -/
abbrev equalBaseX : M ⥤ V :=
  (𝟭 M).prod' ((Functor.const M).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})) ⋙ X

/-- `Y` restricted to `M = (M × ∗) × ∗`. -/
abbrev equalBaseY : M ⥤ V :=
  ((𝟭 M).prod' ((Functor.const M).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1}))).prod'
    ((Functor.const M).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})) ⋙ Y

/-- The end diagram of the enriched hom `Map(X, Y)` over `M`. -/
abbrev equalBaseHomDiag :=
  Enriched.FunctorCategory.diagram V (equalBaseX X) (equalBaseY Y)

/-- The end diagram of the mapping object at `(∗, ∗)`. -/
abbrev equalBaseMapDiag :=
  Enriched.FunctorCategory.diagram V (Prod.fst _ _ ⋙ X)
    ((Functor.curry.obj (mappingShift M _ _ ⋙ Y)).obj (⟨⟨⟩⟩, ⟨⟨⟩⟩))

/-- `M = L = R` (`L/M = R/L = ∗`): the mapping object `Map_M(X, Y)` is the `V`-enriched hom
`Map(X, Y)` of the functors on `M` (for `V = sSet`, the roman `Map(X, Y) ∈ sSet` of
Definition 2.2.6). -/
theorem mappingObject_equal_base :
    Nonempty ((MonoidalCategory.mappingObject X Y).obj (⟨⟨⟩⟩, ⟨⟨⟩⟩) ≅
      Enriched.FunctorCategory.enrichedHom V (equalBaseX X) (equalBaseY Y)) :=
  ⟨{ hom := end_.lift (F := equalBaseHomDiag X Y)
        (fun m => end_.π (equalBaseMapDiag X Y) ((m, ⟨⟨⟩⟩), ⟨⟨⟩⟩)) (fun m m' f => by
          have := end_.condition (equalBaseMapDiag X Y) (i := ((m, ⟨⟨⟩⟩), ⟨⟨⟩⟩))
            (j := ((m', ⟨⟨⟩⟩), ⟨⟨⟩⟩)) ((f, 𝟙 _), 𝟙 _)
          dsimp [equalBaseHomDiag, equalBaseMapDiag, mappingShift,
            Enriched.FunctorCategory.diagram] at this ⊢
          simp only [tensorHom_id, eHomFunctor_obj_map, eHomFunctor_map_app, Quiver.Hom.unop_op,
            enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
            enrichedOrdinaryCategorySelf_eHomWhiskerRight] at this ⊢
          exact this)
     inv := end_.lift (F := equalBaseMapDiag X Y)
        (fun j => end_.π (equalBaseHomDiag X Y) j.1.1) (fun j j' g => by
          obtain ⟨⟨m, ⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩ := j
          obtain ⟨⟨m', ⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩ := j'
          obtain ⟨⟨g₁, g₂⟩, g₃⟩ := g
          obtain rfl : g₂ = 𝟙 _ := Subsingleton.elim _ _
          obtain rfl : g₃ = 𝟙 _ := Subsingleton.elim _ _
          have := end_.condition (equalBaseHomDiag X Y) g₁
          dsimp [equalBaseHomDiag, equalBaseMapDiag, mappingShift,
            Enriched.FunctorCategory.diagram] at this ⊢
          simp only [tensorHom_id, eHomFunctor_obj_map, eHomFunctor_map_app, Quiver.Hom.unop_op,
            enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
            enrichedOrdinaryCategorySelf_eHomWhiskerRight] at this ⊢
          exact this)
     hom_inv_id := end_.hom_ext fun j => by
       obtain ⟨⟨m, ⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩ := j
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp]
       rfl
     inv_hom_id := end_.hom_ext fun _ => by
       erw [Category.assoc, end_.lift_π, end_.lift_π, Category.id_comp] }⟩

end EqualBase

end DayConvolutionSanity

end CategoryTheory
