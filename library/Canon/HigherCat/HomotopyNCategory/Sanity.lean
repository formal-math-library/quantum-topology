import Canon.HigherCat.HomotopyNCategory
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.NCategory.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests of the homotopy n-category

* The construction for `n = 0`: the map from any space to the discrete space on its path
  components exhibits the latter as the homotopy 0-category, and every homotopy 0-category has
  these path components. The map from the nerve of a non-trivial group to a point is one,
  although it is no Dwyer–Kan equivalence, and the identity of that nerve is none.
* Between n-categories nothing is identified: a map between n-categories exhibits the target as
  the homotopy n-category of the source exactly when it is a Dwyer–Kan equivalence; the identity
  of an n-category is one, and so is a completion whose target is an n-category.
* The morphisms of top dimension are classes, not fewer: for the monoid of natural numbers, as
  a category with one object, the map to the point is surjective on objects and no homotopy
  1-category; for two points the map to one point is no homotopy n-category, and nor is the map
  from one point to two.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HomotopyNCategorySanity

open NUpleSimplicialSpace

/-! ### Dwyer–Kan equivalences -/

/-- A Dwyer–Kan equivalence is bijective on the classes of top morphisms. -/
theorem isBijectiveOnTopClasses_of_isDwyerKanEquivalence {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} (h : IsDwyerKanEquivalence f) :
    IsBijectiveOnTopClasses f := by
  induction n with
  | zero => exact IsWeakEquivalence.bijective_mapπ₀ h
  | succ n ih => exact ⟨h.1, fun x x' => ih (h.2 x x')⟩

/-- A completion into an n-category exhibits the n-category as the homotopy n-category. -/
theorem isHomotopyNCategory_of_isCompletion {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {i : X ⟶ Y} (h : IsCompletion i) (hY : IsNCategory Y) : IsHomotopyNCategory i :=
  ⟨h.1, hY, isBijectiveOnTopClasses_of_isDwyerKanEquivalence h.2.2⟩

/-- A map of homotopically discrete spaces that is bijective on path components is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_of_bijective_mapπ₀ {K L : SSet.{u}} (f : K ⟶ L)
    (hK : IsHomotopicallyDiscrete K) (hL : IsHomotopicallyDiscrete L)
    (hf : Function.Bijective (SSet.mapπ₀ f)) : IsWeakEquivalence f := by
  have hsq : f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L) =
      discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K) ≫
        discrete.map (↾(SSet.mapπ₀ f)) := by
    apply discreteHomEquiv.injective
    funext c
    induction c with | _ x => ?_
    exact (congrFun (discreteHomEquiv.right_inv (id : SSet.π₀ L → SSet.π₀ L))
      (SSet.π₀.mk (f.app _ x))).trans
      (congrArg (SSet.mapπ₀ f)
        (congrFun (discreteHomEquiv.right_inv (id : SSet.π₀ K → SSet.π₀ K)) (SSet.π₀.mk x))).symm
  have h : IsWeakEquivalence (f ≫ discreteHomEquiv.symm (id : SSet.π₀ L → SSet.π₀ L)) := by
    rw [hsq]
    exact IsWeakEquivalence.comp hK ((isWeakEquivalence_const_map_iff _).2 hf)
  exact IsWeakEquivalence.of_comp_right hL h

/-- Between n-categories a map is bijective on the classes of top morphisms, and an equivalence
below them, exactly when it is a Dwyer–Kan equivalence. -/
theorem isBijectiveOnTopClasses_iff_of_isNCategory {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (f : X ⟶ Y) (hX : IsNCategory X) (hY : IsNCategory Y) :
    IsBijectiveOnTopClasses f ↔ IsDwyerKanEquivalence f := by
  refine ⟨fun h => ?_, isBijectiveOnTopClasses_of_isDwyerKanEquivalence⟩
  induction n with
  | zero =>
    exact isWeakEquivalence_of_bijective_mapπ₀ _ ((isNCategory_zero_iff X).1 hX).2
      ((isNCategory_zero_iff Y).1 hY).2 h
  | succ n ih =>
    exact ⟨h.1, fun x x' => ih _ (hX.homSpace x x') (hY.homSpace _ _) (h.2 x x')⟩

/-- Between n-categories the homotopy n-category maps are the equivalences. -/
theorem isHomotopyNCategory_iff_of_isNCategory {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    (f : X ⟶ Y) (hX : IsNCategory X) (hY : IsNCategory Y) :
    IsHomotopyNCategory f ↔ IsDwyerKanEquivalence f :=
  ⟨fun h => (isBijectiveOnTopClasses_iff_of_isNCategory f hX hY).1 h.2.2, fun h =>
    ⟨hX.isInftyNCategory.1, hY, isBijectiveOnTopClasses_of_isDwyerKanEquivalence h⟩⟩

/-- An n-category is its own homotopy n-category. -/
theorem isHomotopyNCategory_id {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsNCategory X) :
    IsHomotopyNCategory (𝟙 X) :=
  (isHomotopyNCategory_iff_of_isNCategory _ h h).2 (isDwyerKanEquivalence_of_isIso _)

/-! ### No direction -/

/-- The discrete space on the path components of a space is its homotopy 0-category. -/
theorem isHomotopyNCategory_components (K : SSet.{u}) :
    IsHomotopyNCategory (n := 0) (X := NUpleSimplicialSpace.const 0 K)
      (Y := NUpleSimplicialSpace.const 0 (discrete.obj (SSet.π₀ K)))
      ((Functor.const _).map (discreteHomEquiv.symm id)) := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, isNCategory_const_zero_discrete _, ?_⟩
  refine (Equiv.comp_bijective (SSet.mapπ₀ (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K)))
    (π₀DiscreteEquiv _)).1 ?_
  convert Function.bijective_id using 1
  funext c
  induction c with | _ x => ?_
  exact congrFun (discreteHomEquiv.right_inv (id : SSet.π₀ K → SSet.π₀ K)) (SSet.π₀.mk x)

/-- A homotopy 0-category of a space has as many path components as the space. -/
theorem nonempty_equiv_π₀ {X Y : NUpleSimplicialSpace.{u} 0} {f : X ⟶ Y}
    (h : IsHomotopyNCategory f) :
    Nonempty (SSet.π₀ (X.obj (op (zeroIndex 0))) ≃ SSet.π₀ (Y.obj (op (zeroIndex 0)))) :=
  ⟨Equiv.ofBijective _ h.2.2⟩

/-- Isomorphic top morphisms are identified and nothing more is kept: for a non-trivial group
`G` the map from its nerve to a point exhibits the point as the homotopy 0-category, it is no
Dwyer–Kan equivalence, and the identity of the nerve exhibits no homotopy 0-category. -/
theorem isHomotopyNCategory_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    (∃ (Y : NUpleSimplicialSpace.{u} 0) (f : NUpleSimplicialSpace.const 0 (nerve (SingleObj G)) ⟶ Y),
        IsHomotopyNCategory f ∧ ¬ IsDwyerKanEquivalence f) ∧
      ¬ IsHomotopyNCategory (𝟙 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G)))) :=
  ⟨⟨_, _, isHomotopyNCategory_components _, ZeroTruncatedSanity.not_isHomotopicallyDiscrete_nerve_singleObj G⟩,
    fun h => (isInftyNCategory_and_not_isNCategory_nerve_singleObj G).2 h.2.1⟩

/-! ### Classes are not identified further -/

/-- Two points are not identified: the map from two points to one is no homotopy n-category. -/
theorem not_isHomotopyNCategory_bool_punit (n : ℕ) :
    ¬ IsHomotopyNCategory ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾(fun _ : ULift.{u} Bool => PUnit.unit.{u + 1})))) := fun h => by
  have hb := (isDwyerKanEquivalence_const_discrete_iff n _).1
    ((isHomotopyNCategory_iff_of_isNCategory _ (isNCategory_const_discrete n _)
      (isNCategory_const_discrete n _)).1 h)
  exact Bool.false_ne_true (congrArg ULift.down (hb.1 (a₁ := ⟨false⟩) (a₂ := ⟨true⟩) rfl))

/-- Nothing is added: the map from one point to two points is no homotopy n-category. -/
theorem not_isHomotopyNCategory_punit_bool (n : ℕ) :
    ¬ IsHomotopyNCategory ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾(fun _ : PUnit.{u + 1} => (⟨false⟩ : ULift.{u} Bool))))) := fun h => by
  have hb := (isDwyerKanEquivalence_const_discrete_iff n _).1
    ((isHomotopyNCategory_iff_of_isNCategory _ (isNCategory_const_discrete n _)
      (isNCategory_const_discrete n _)).1 h)
  obtain ⟨_, hx⟩ := hb.2 ⟨true⟩
  exact Bool.false_ne_true (congrArg ULift.down hx)

/-- The morphisms of positive dimension are compared: with one direction the map from two
points to one, surjective on objects, is not bijective on the classes of top morphisms. -/
theorem not_isBijectiveOnTopClasses_bool_punit_one :
    ¬ IsBijectiveOnTopClasses ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).map
      (discrete.map (↾(fun _ : Bool => PUnit.unit.{1})))) := fun h => by
  have hb := (isDwyerKanEquivalence_const_discrete_iff 1 _).1
    ((isBijectiveOnTopClasses_iff_of_isNCategory _ (isNCategory_const_discrete 1 _)
      (isNCategory_const_discrete 1 _)).1 h)
  exact Bool.false_ne_true (hb.1 (a₁ := false) (a₂ := true) rfl)

/-- One dimension up: a functor between categories without other isomorphisms than identities
exhibits the target as the homotopy 1-category exactly when it is an equivalence. -/
theorem isHomotopyNCategory_nerveMap_iff {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (hD : ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsHomotopyNCategory (discreteSpace.map (nerveMap F)) ↔ F.IsEquivalence :=
  (isHomotopyNCategory_iff_of_isNCategory _ ((isNCategory_nerve_iff C).2 hC)
    ((isNCategory_nerve_iff D).2 hD)).trans (isDwyerKanEquivalence_nerveMap_iff F)

/-- The endomorphisms are compared: the functor from the monoid of natural numbers, as a
category with one object, to the one-point category is bijective on objects and its nerve map
exhibits no homotopy 1-category. -/
theorem not_isHomotopyNCategory_nat_punit :
    ¬ IsHomotopyNCategory (discreteSpace.map
      (nerveMap (Functor.star (SingleObj ℕ) : SingleObj ℕ ⥤ Discrete PUnit.{1}))) := fun h => by
  have hb := h.2.2
  have hD := (isBijectiveOnTopClasses_iff_of_isNCategory _ isNCategory_nerve_singleObj_nat
    ((isNCategory_nerve_iff (Discrete PUnit.{1})).2 fun a b f _ =>
      ⟨Subsingleton.elim a b, Subsingleton.elim _ _⟩)).1 hb
  have := (isDwyerKanEquivalence_nerveMap_iff _).1 hD
  have h2 := (Functor.star (SingleObj ℕ) : SingleObj ℕ ⥤ Discrete PUnit.{1}).map_injective
    (X := SingleObj.star ℕ) (Y := SingleObj.star ℕ) (a₁ := (2 : ℕ)) (a₂ := (3 : ℕ))
    (Subsingleton.elim _ _)
  exact absurd h2 (show (2 : ℕ) ≠ 3 by decide)

end HomotopyNCategorySanity

end HigherCat
