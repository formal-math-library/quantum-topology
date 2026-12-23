import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.GridMaps
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Limits

open CategoryTheory Limits Opposite CategoryTheory.Prod

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.GridMaps

/-- Sets with all maps vertical and horizontal and the monomorphisms (injections) admissible.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.1.1, read in `Type`. -/
def monoTriple : AdmissibleTriple (Type) where
  vert := ⊤
  horiz := ⊤
  adm := MorphismProperty.monomorphisms _
  adm_le_vert := le_top
  adm_le_horiz := le_top
  adm_isStableUnderBaseChangeAgainst_vert :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 inferInstance
  adm_isStableUnderBaseChangeAgainst_horiz :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 inferInstance
  adm_hasOfPostcompProperty := ⟨fun f g _ h => by
    have : Mono (f ≫ g) := h
    exact (mono_of_mono f g : Mono f)⟩

/-- The map `Bool → Unit` as a functor `[1] ⥤ Type`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1 (a string of length one). -/
def boolToUnit : Fin 2 ⥤ Type := ComposableArrows.mk₁ (TypeCat.ofHom fun _ : Bool => ())

/-- The reversal `[1]ᵒᵖ ⥤ [1]`, `j ↦ 1 - j`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1 (the opposite of `[1]`). -/
def reverse : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj j := Fin.rev j.unop
  map f := homOfLE (Fin.rev_le_rev.2 (leOfHom f.unop))

/-- The box product `(i, j) ↦ A i × B j` of `A : I ⥤ Type` and `B : Jᵒᵖ ⥤ Type`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1. -/
def boxProd {I J : Type*} [Category I] [Category J] (A : I ⥤ Type) (B : Jᵒᵖ ⥤ Type) :
    I × Jᵒᵖ ⥤ Type where
  obj x := A.obj x.1 × B.obj x.2
  map f := TypeCat.ofHom (Prod.map (A.map f.1) (B.map f.2))
  map_id x := by
    ext ⟨a, b⟩ <;> simp
  map_comp f g := by
    ext ⟨a, b⟩ <;> simp

/-- The action of the box product on elements. -/
@[simp]
theorem boxProd_map_apply {I J : Type*} [Category I] [Category J] (A : I ⥤ Type)
    (B : Jᵒᵖ ⥤ Type) {x y : I × Jᵒᵖ} (f : x ⟶ y) (p : A.obj x.1 × B.obj x.2) :
    (boxProd A B).map f p = (A.map f.1 p.1, B.map f.2 p.2) :=
  rfl

/-- The box product of set-valued functors is a Cartesian grid.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1. -/
theorem boxProd_isCartesianGrid {I J : Type*} [Category I] [Category J] (A : I ⥤ Type)
    (B : Jᵒᵖ ⥤ Type) : monoTriple.IsCartesianGrid (boxProd A B) where
  vert_mem _ _ := trivial
  horiz_mem := fun _ {_ _} _ => trivial
  isPullback f g := by
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp]
      simp
    · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h₁, h₂⟩
      have e₁ := congrArg Prod.fst h₁
      have e₂ := congrArg Prod.snd h₂
      simp only [boxProd_map_apply] at e₁ e₂
      exact Prod.ext (by simpa using e₁) (by simpa using e₂)
    · rintro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ h
      have e₁ := congrArg Prod.fst h
      have e₂ := congrArg Prod.snd h
      simp only [boxProd_map_apply] at e₁ e₂
      refine ⟨(a₀, b₁), Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
      · simp
      · simpa using e₂.symm
      · simpa using e₁
      · simp

/-- The product square `Bool × Bool → Bool × pt, pt × Bool → pt × pt` as a `[1] × [1]ᵒᵖ`-grid
of sets: the box product of `Bool → Unit` with itself.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1 (Cartesian grids; the square
`X ×_Z Y`, here with `Z = pt`). -/
def productGrid : Fin 2 × (Fin 2)ᵒᵖ ⥤ Type := boxProd boolToUnit (reverse ⋙ boolToUnit)

/-- The product square of sets is a Cartesian grid for `monoTriple`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.2.1 and §2.2.3 (objects of `Grid_{1,1}(Set)`). -/
theorem productGrid_isCartesianGrid :
    monoTriple.IsCartesianGrid productGrid :=
  boxProd_isCartesianGrid _ _

/-- The defect of a commutative square whose top map is a monomorphism is a monomorphism. -/
theorem mono_defect_of_mono_fst {P X Y Z : Type} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] [Mono fst] : Mono sq.defect :=
  mono_of_mono_fac (pullback.lift_fst _ _ sq.w)

/-- The defect of a commutative square whose left map is a monomorphism is a monomorphism. -/
theorem mono_defect_of_mono_snd {P X Y Z : Type} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] [Mono snd] : Mono sq.defect :=
  mono_of_mono_fac (pullback.lift_snd _ _ sq.w)

/-- The indicator `[1] × [1]ᵒᵖ ⥤ [1]` of the corner `(1, 0)`, `(i, j) ↦ min i (1 - j)`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4 (the shape of the diagonal square). -/
def corner : Fin 2 × (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj x := min x.1 (Fin.rev x.2.unop)
  map f := homOfLE (min_le_min (leOfHom f.1) (Fin.rev_le_rev.2 (leOfHom f.2.unop)))

/-- A map of `[1] ⥤ Type` between equal objects is a monomorphism (it is the identity). -/
theorem mono_map_of_eq (A : Fin 2 ⥤ Type) {a b : Fin 2} (φ : a ⟶ b) (h : a = b) :
    Mono (A.map φ) := by
  subst h
  rw [Subsingleton.elim φ (𝟙 a), A.map_id]
  exact IsIso.mono_of_iso _

/-- The diagonal square `Bool → Bool, Bool → Bool, Bool → pt, Bool → pt` as a `[1] × [1]ᵒᵖ`-grid of
sets; its defect is the diagonal `Bool → Bool × Bool`, injective but not bijective.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4 (grids with defect; the diagonal, whose
admissibility is GR's separatedness). -/
def diagonalGrid : Fin 2 × (Fin 2)ᵒᵖ ⥤ Type := corner ⋙ boolToUnit

/-- The diagonal square of sets is a grid with defect for `monoTriple` (injective defects).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4 (objects of `Maps([1] × [1]ᵒᵖ, Set)^adm`). -/
theorem diagonalGrid_isGridWithDefect : monoTriple.IsGridWithDefect diagonalGrid where
  vert_mem _ _ := trivial
  horiz_mem := fun _ {_ _} _ => trivial
  adm_defect {i₀ i₁ j₀ j₁} f g := by
    by_cases h : i₀ = 0
    · subst h
      have : Mono (diagonalGrid.map (𝟙 (0 : Fin 2) ×ₘ g.op)) :=
        mono_map_of_eq boolToUnit (corner.map (𝟙 (0 : Fin 2) ×ₘ g.op)) (by simp [corner])
      exact mono_defect_of_mono_fst _
    · have hi₀ : i₀ = 1 := by omega
      subst hi₀
      have hi₁ : i₁ = 1 := le_antisymm (Fin.le_last _) (leOfHom f)
      subst hi₁
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      have : Mono (diagonalGrid.map ((𝟙 (1 : Fin 2)) ×ₘ 𝟙 (op j₁))) :=
        mono_map_of_eq boolToUnit (corner.map (𝟙 (1 : Fin 2) ×ₘ 𝟙 (op j₁))) rfl
      exact mono_defect_of_mono_snd _

/-- The diagonal square is not Cartesian: `true` and `false` agree in `pt` but no element of the
corner `Bool` maps to both (its defect, the diagonal of `Bool`, is not surjective).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.3.4. -/
theorem diagonalGrid_not_isCartesianGrid : ¬ monoTriple.IsCartesianGrid diagonalGrid := by
  intro h
  let φ : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  obtain ⟨x, hx₁, hx₂⟩ :=
    Types.exists_of_isPullback (h.isPullback φ φ) (true : Bool) (false : Bool) rfl
  have e : ∀ (ψ : (0 : Fin 2) ⟶ 0) (y : boolToUnit.obj 0), boolToUnit.map ψ y = y := by
    intro ψ y
    rw [Subsingleton.elim ψ (𝟙 _)]
    simp
  have h₁ := (e (corner.map (𝟙 (0 : Fin 2) ×ₘ φ.op)) x).symm.trans hx₁
  have h₂ := (e (corner.map (φ ×ₘ 𝟙 (op (1 : Fin 2)))) x).symm.trans hx₂
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- The constant string `Bool` mapping to the string `Bool → pt`, by `id` and `Bool → pt`: the
components of the unique map out of `A 0` into `A`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1 (1-morphisms of `Grid^{≥n dgnl}`). -/
def fromZero (A : Fin 2 ⥤ Type) : (Functor.const (Fin 2)).obj (A.obj 0) ⟶ A where
  app x := A.map (homOfLE (Fin.zero_le x))
  naturality x y φ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, ← A.map_comp]
    rfl

/-- The map of strings `const Bool ⟶ (Bool → pt)` has vertical components and injective defects:
its naturality square along `0 ⟶ 1` is the diagonal square of `Bool`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1 (the maps with components in `vert` and
defects in `adm`). -/
theorem diagonalString_isVertAdmDefect :
    monoTriple.IsVertAdmDefect (⊤ : MorphismProperty (Fin 2)) (fromZero boolToUnit) where
  vert_mem _ := trivial
  horiz_mem _ _ := trivial
  adm_defect φ _ := by
    have : Mono (((Functor.const (Fin 2)).obj (boolToUnit.obj 0)).map φ) := by
      show Mono (𝟙 _)
      infer_instance
    exact mono_defect_of_mono_fst _

end HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.GridMaps

