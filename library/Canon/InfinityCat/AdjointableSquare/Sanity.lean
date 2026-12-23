import Canon.InfinityCat.AdjointableSquare
import Canon.InfinityCat.Adjunction.Sanity
import Canon.Lemmas.CategoryTheory.Bicategory.MateUnique
import Canon.Lemmas.InfinityCat.MonotoneNerve

/-!
# Tests for adjointable squares

The adjoints and adjunctions of the definition do not matter: if a square is left or right
adjointable, then its mate is invertible for every choice of them.

On nerves of partially ordered sets a square with Galois connections `F ⊣ G` and `F' ⊣ G'` is
left adjointable exactly when `F' ∘ V = U ∘ F`, the classical Beck–Chevalley condition, and
dually for right adjointable squares; a square is left adjointable with adjoints of the vertical
maps exactly when the transposed one is right adjointable.  Examples on `{0 < 1}` show a square
that commutes, with left adjoints, but is not left adjointable, and squares with only one of
the two properties.
-/

namespace InfinityCat.AdjointableSquareSanity

universe w v u

open CategoryTheory Bicategory InfinityCat.MonotoneNerve

variable {C D C' D' : SSet.QCat.{u}} {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}

attribute [local instance] Bicategory.homCategory

/-- A left adjointable square has an invertible mate for every choice of adjunctions. -/
theorem isIso_mate_of_isLeftAdjointable {α : G ≫ V ≅ U ≫ G'} (hα : IsLeftAdjointable α)
    {F : D ⟶ C} {F' : D' ⟶ C'} (adj : F ⊣ G) (adj' : F' ⊣ G') :
    IsIso ((mateEquiv adj adj').symm α.hom) := by
  obtain ⟨F₀, F₀', a, a', h⟩ := hα
  exact isIso_mate_of_isIso a adj a' adj' α.hom

/-- A right adjointable square has an invertible mate for every choice of adjunctions. -/
theorem isIso_mate_of_isRightAdjointable {α : G ≫ V ≅ U ≫ G'} (hα : IsRightAdjointable α)
    {H : D ⟶ C} {H' : D' ⟶ C'} (adj : G ⊣ H) (adj' : G' ⊣ H') :
    IsIso (mateEquiv adj adj' α.inv) := by
  obtain ⟨H₀, H₀', a, a', h⟩ := hα
  exact isIso_mateRight_of_isIso a adj a' adj' α.inv

section Posets

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

attribute [local instance] TwoCells.homCategoryQCat

variable {P Q P' Q' : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder P'] [PartialOrder Q']

variable {G : P →o Q} {U : P →o P'} {V : Q →o Q'} {G' : P' →o Q'}
variable (α : monotoneMap G ≫ monotoneMap V ≅ monotoneMap U ≫ monotoneMap G')

/-- With Galois connections `F ⊣ G` and `F' ⊣ G'`, a square of partially ordered sets is left
adjointable exactly when `F' ∘ V = U ∘ F`. -/
theorem isLeftAdjointable_iff {F : Q →o P} {F' : Q' →o P'} (gc : GaloisConnection F G)
    (gc' : GaloisConnection F' G') :
    IsLeftAdjointable α ↔ ∀ d, F' (V d) = U (F d) := by
  have key := isIso_iff_vertexMap ((mateEquiv (adjunctionOfGaloisConnection gc)
    (adjunctionOfGaloisConnection gc')).symm α.hom)
  simp only [vertexMap_comp, vertexMap_monotoneMap] at key
  exact ⟨fun h => key.1 (isIso_mate_of_isLeftAdjointable h _ _),
    fun h => ⟨_, _, _, _, key.2 h⟩⟩

/-- With Galois connections `G ⊣ H` and `G' ⊣ H'`, a square of partially ordered sets is right
adjointable exactly when `U ∘ H = H' ∘ V`. -/
theorem isRightAdjointable_iff {H : Q →o P} {H' : Q' →o P'} (gc : GaloisConnection G H)
    (gc' : GaloisConnection G' H') :
    IsRightAdjointable α ↔ ∀ d, U (H d) = H' (V d) := by
  have key := isIso_iff_vertexMap (mateEquiv (adjunctionOfGaloisConnection gc)
    (adjunctionOfGaloisConnection gc') α.inv)
  simp only [vertexMap_comp, vertexMap_monotoneMap] at key
  exact ⟨fun h => key.1 (isIso_mate_of_isRightAdjointable h _ _),
    fun h => ⟨_, _, _, _, key.2 h⟩⟩

/-- A square whose top map has no left adjoint is not left adjointable. -/
theorem exists_galoisConnection_of_isLeftAdjointable (h : IsLeftAdjointable α) :
    (∃ F, GaloisConnection F G) ∧ ∃ F', GaloisConnection F' G' := by
  obtain ⟨F, F', a, a', -⟩ := h
  exact ⟨⟨_, galoisConnection_of_adjunction a⟩, ⟨_, galoisConnection_of_adjunction a'⟩⟩

/-- If the vertical maps have right adjoints, a square is left adjointable exactly when the
transposed square is right adjointable. -/
theorem isLeftAdjointable_iff_transpose {F : Q →o P} {F' : Q' →o P'} {J : P' →o P} {K : Q' →o Q}
    (gc : GaloisConnection F G) (gc' : GaloisConnection F' G') (gU : GaloisConnection U J)
    (gV : GaloisConnection V K) :
    IsLeftAdjointable α ↔ IsRightAdjointable α.symm := by
  rw [isLeftAdjointable_iff α gc gc', isRightAdjointable_iff α.symm gU gV]
  have l := gV.compose gc'
  have r := gc.compose gU
  exact ⟨fun h c => (l.u_unique r h).symm, fun h d => l.l_unique r (fun c => (h c).symm)⟩

end Posets

section Natural

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

attribute [local instance] TwoCells.homCategoryQCat

/-- A square is left adjointable exactly when there are adjunctions of infinity-categories for
its horizontal functors and a natural transformation in the class of the mate all of whose
components are invertible edges. -/
theorem isLeftAdjointable_iff_natural (α : G ≫ V ≅ U ≫ G') :
    IsLeftAdjointable α ↔
      ∃ (F : D ⟶ C) (F' : D' ⟶ C') (adj : InfinityCat.Adjunction F G)
        (adj' : InfinityCat.Adjunction F' G') (h : D.obj ⊗ Δ[1] ⟶ C'.obj)
        (h₀ : ι₀ ≫ h = (V ≫ F').hom) (h₁ : ι₁ ≫ h = (F ≫ U).hom),
        TwoCells.twoCell h h₀ h₁ = (mateEquiv (AdjunctionSanity.toBicategory adj)
          (AdjunctionSanity.toBicategory adj')).symm α.hom ∧ IsInvertibleTransformation h := by
  constructor
  · rintro ⟨F, F', adj, adj', hi⟩
    obtain ⟨a, rfl⟩ := AdjunctionSanity.exists_toBicategory_eq adj
    obtain ⟨a', rfl⟩ := AdjunctionSanity.exists_toBicategory_eq adj'
    obtain ⟨h, h₀, h₁, e⟩ := TwoCells.exists_twoCell_eq ((mateEquiv
      (AdjunctionSanity.toBicategory a) (AdjunctionSanity.toBicategory a')).symm α.hom)
    have : IsIso (TwoCells.twoCell h h₀ h₁) := by rw [e]; exact hi
    exact ⟨F, F', a, a', h, h₀, h₁, e,
      TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
  · rintro ⟨F, F', a, a', h, h₀, h₁, e, hh⟩
    exact ⟨F, F', AdjunctionSanity.toBicategory a, AdjunctionSanity.toBicategory a',
      e ▸ TwoCells.isIso_twoCell h h₀ h₁ hh⟩

end Natural

section Examples

attribute [local instance] TwoCells.homCategoryQCat

/-- A square on `{0 < 1}` with left adjoints that commutes but is not left adjointable: from the
inclusion of the top element to the identity of `{0 < 1}`. -/
theorem not_isLeftAdjointable_pickTop
    (α : monotoneMap pickTop ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap pickTop ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2)) :
    ¬ IsLeftAdjointable α := fun h =>
  absurd ((isLeftAdjointable_iff α collapse_pickTop (fun _ _ => Iff.rfl :
    GaloisConnection (OrderHom.id : Fin 2 →o Fin 2) (OrderHom.id : Fin 2 →o Fin 2))).1 h 0)
    (by decide)

/-- Such a square exists. -/
theorem nonempty_pickTop_square :
    Nonempty (monotoneMap pickTop ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap pickTop ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2)) :=
  ⟨Iso.refl _⟩

/-- With the projections to the point as vertical maps, the square of the inclusion of the top
element is left adjointable. -/
theorem isLeftAdjointable_pickTop_collapse
    (α : monotoneMap pickTop ≫ monotoneMap collapse ≅
      monotoneMap (OrderHom.id : PUnit.{1} →o PUnit) ≫
        monotoneMap (OrderHom.id : PUnit.{1} →o PUnit)) :
    IsLeftAdjointable α :=
  (isLeftAdjointable_iff α collapse_pickTop (fun _ _ => Iff.rfl :
    GaloisConnection (OrderHom.id : PUnit.{1} →o PUnit) (OrderHom.id : PUnit.{1} →o PUnit))).2
    fun _ => rfl

/-- The identity square of the inclusion of the bottom element is right adjointable. -/
theorem isRightAdjointable_pickBot
    (α : monotoneMap pickBot ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap (OrderHom.id : PUnit.{1} →o PUnit) ≫ monotoneMap pickBot) :
    IsRightAdjointable α :=
  (isRightAdjointable_iff α pickBot_collapse pickBot_collapse).2 fun _ => rfl

/-- The identity square of the inclusion of the bottom element is not left adjointable: this
map has no left adjoint. -/
theorem not_isLeftAdjointable_pickBot
    (α : monotoneMap pickBot ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap (OrderHom.id : PUnit.{1} →o PUnit) ≫ monotoneMap pickBot) :
    ¬ IsLeftAdjointable α := fun h => by
  obtain ⟨⟨F, hF⟩, -⟩ := exists_galoisConnection_of_isLeftAdjointable α h
  exact absurd ((hF 1 PUnit.unit).1 le_rfl) (by decide)

/-- These two squares commute. -/
theorem nonempty_squares :
    Nonempty (monotoneMap pickTop ≫ monotoneMap collapse ≅
      monotoneMap (OrderHom.id : PUnit.{1} →o PUnit) ≫
        monotoneMap (OrderHom.id : PUnit.{1} →o PUnit)) ∧
    Nonempty (monotoneMap pickBot ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap (OrderHom.id : PUnit.{1} →o PUnit) ≫ monotoneMap pickBot) :=
  ⟨⟨eqToIso rfl⟩, ⟨eqToIso rfl⟩⟩

/-- A square on `{0 < 1}` with right adjoints that commutes but is not right adjointable: from
the inclusion of the bottom element to the identity of `{0 < 1}`. -/
theorem not_isRightAdjointable_pickBot
    (α : monotoneMap pickBot ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2) ≅
      monotoneMap pickBot ≫ monotoneMap (OrderHom.id : Fin 2 →o Fin 2)) :
    ¬ IsRightAdjointable α := fun h =>
  absurd ((isRightAdjointable_iff α (H' := (OrderHom.id : Fin 2 →o Fin 2)) pickBot_collapse
    (fun _ _ => Iff.rfl)).1 h 1)
    (by decide)

end Examples

end InfinityCat.AdjointableSquareSanity
