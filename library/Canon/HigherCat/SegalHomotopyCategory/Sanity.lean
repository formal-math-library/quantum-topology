import Canon.HigherCat.SegalHomotopyCategory
import Canon.HigherCat.HoCat.Sanity
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Tests for the homotopy category of a Segal space

* Link. The category is the homotopy category `hoCat` of the simplicial space, with its
  objects and morphisms.
* Objects. The objects are the points of the space of objects.
* Morphisms and composition. For a Segal space the morphisms from `x` to `y` are the path
  components of the mapping space from `x` to `y`, the class of the identity arrow is the
  identity, and a class is the composite of two classes exactly when the three are the sides of
  a composition witness.
* Nerves. The homotopy category of the nerve of a category `C`, a simplicial space with
  discrete levels, is equivalent to `C`.
* Direction. In the homotopy category of the nerve of the ordered set of natural numbers there
  is an initial object and no terminal one, so arrows keep their direction and compose; the
  homotopy category of the nerve of the ordered set `Fin 2` is not a groupoid.
-/

namespace HigherCat.SegalHomotopyCategorySanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace HigherCat.HoCatSanity

/-- The homotopy category of a simplicial space is the category `hoCat` of that space. -/
theorem segalHomotopyCategory_eq (X : NUpleSimplicialSpace.{u} 1) :
    segalHomotopyCategory X = Cat.of (hoCat X) :=
  rfl

/-- The objects of the homotopy category are the points of the space of objects. -/
theorem nonempty_obj_equiv (X : NUpleSimplicialSpace.{u} 1) :
    Nonempty (X.Obj ≃ (segalHomotopyCategory X : Type u)) :=
  ⟨Equiv.ofBijective (hoCat.mk : X.Obj → hoCat X) hoCat.mk_bijective⟩

/-- For a Segal space, sending a path component of the mapping space from `x` to `y` to the
morphism of `hoCat` given by any of its arrows is a bijection, under which the class of the
identity arrow is the identity and composition is the composition relation of simplicial
spaces. -/
theorem exists_equiv_π₀_mapSpace_hoCat (X : NUpleSimplicialSpace.{u} 1)
    (h : IsSegalSpace X.zeroSlice) :
    ∃ (e : X.Obj ≃ hoCat X)
      (φ : ∀ x y : X.Obj,
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) ≃ (e x ⟶ e y)),
      (∀ x : X.Obj,
        φ x x (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) = 𝟙 (e x)) ∧
        ∀ (x y z : X.Obj) (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
          (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z)))
          (w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z))),
          φ x y u ≫ φ y z v = φ x z w ↔ IsComposite X.zeroSlice u v w := by
  let ψ : ∀ x y : X.Obj, SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) →
      (hoCat.mk x ⟶ hoCat.mk y) := fun x y =>
    SSet.π₀.lift (fun a => hoCat.homMk (x := x) (y := y) a)
      (fun a b e =>
        (hoCat.homMk_eq_iff_of_isSegalSpace X h (x := x) (y := y) a b).2 (SSet.π₀.sound e))
  have hψ : ∀ x y : X.Obj, Function.Bijective (ψ x y) := fun x y => by
    refine ⟨fun u v huv => ?_, fun f => ?_⟩
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective v
      exact (hoCat.homMk_eq_iff_of_isSegalSpace X h (x := x) (y := y) a b).1 huv
    · obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X h (x := x) (y := y) f
      exact ⟨SSet.π₀.mk a, rfl⟩
  have key : ∀ (x y z : X.Obj) (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj)
      (c : (X.homSpace x z).Obj), hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ↔
        IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
          (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) :=
    fun x y z a b c => hoCat.homMk_comp_eq_iff_isComposite X h a b c
  refine ⟨⟨hoCat.mk, fun p => p.as, fun _ => rfl, fun _ => rfl⟩,
    fun x y => Equiv.ofBijective (ψ x y) (hψ x y), fun x => ?_, fun x y z u v w => ?_⟩
  · refine Eq.trans ?_ (hoCat.homMk_idHom x)
    rw [idHom_eq_idPoint]
    rfl
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective v
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
    change hoCat.homMk (x := x) (y := y) a ≫ hoCat.homMk (x := y) (y := z) b =
      hoCat.homMk (x := x) (y := z) c ↔ _
    exact key x y z a b c

/-- The homotopy category of a Segal space is the category of the source. Its objects are the
points of the space of objects; its morphisms from `x` to `y` are the path components of the
mapping space from `x` to `y`; the class of the identity arrow of `x` is the identity of `x`;
and the composite of the classes `u` and `v` is the class `w` exactly when `w` is a composite
of `u` and `v` in the sense of the composition relation of simplicial spaces: some composition
witness has its two sides in `u` and `v` and its composite arrow in `w`. -/
theorem exists_equiv_π₀_mapSpace (X : NUpleSimplicialSpace.{u} 1)
    (h : IsSegalSpace X.zeroSlice) :
    ∃ (e : X.Obj ≃ (segalHomotopyCategory X : Type u))
      (φ : ∀ x y : X.Obj,
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) ≃ (e x ⟶ e y)),
      (∀ x : X.Obj,
        φ x x (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) = 𝟙 (e x)) ∧
        ∀ (x y z : X.Obj) (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)))
          (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z)))
          (w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z))),
          φ x y u ≫ φ y z v = φ x z w ↔ IsComposite X.zeroSlice u v w :=
  exists_equiv_π₀_mapSpace_hoCat X h

/-- The homotopy category of the nerve of a category `C`, a simplicial space with discrete
levels, is equivalent to `C`. -/
theorem nonempty_equivalence_nerve (C : Type u) [Category.{v} C] :
    Nonempty ((segalHomotopyCategory (discreteSpace.obj (nerve C)) : Type (max u v)) ≌ C) :=
  have := (hoCat.ofNerve_isEquivalence C).1
  ⟨(hoCat.ofNerve C).asEquivalence⟩

/-- The homotopy category of the nerve of the ordered set of natural numbers has an initial
object: morphisms run along the arrows and compose. -/
theorem exists_isInitial_nerve_nat :
    ∃ x : (segalHomotopyCategory (discreteSpace.obj (nerve ℕ)) : Type),
      Nonempty (Limits.IsInitial x) := by
  have := (hoCat.ofNerve_isEquivalence ℕ).1
  exact ⟨(hoCat.ofNerve ℕ).inv.obj (⊥ : ℕ),
    ⟨Limits.IsInitial.isInitialObj (hoCat.ofNerve ℕ).inv _ Limits.isInitialBot⟩⟩

/-- The homotopy category of the nerve of the ordered set of natural numbers has no terminal
object: arrows are not reversed. -/
theorem not_exists_isTerminal_nerve_nat :
    ¬ ∃ x : (segalHomotopyCategory (discreteSpace.obj (nerve ℕ)) : Type),
      Nonempty (Limits.IsTerminal x) := by
  rintro ⟨x, ⟨hx⟩⟩
  have f : hoCat.mk (nerveEquiv.symm ((hoCat.ofNerve ℕ).obj x + 1)) ⟶ x := hx.from _
  have hle : (hoCat.ofNerve ℕ).obj x + 1 ≤ (hoCat.ofNerve ℕ).obj x :=
    leOfHom ((hoCat.ofNerve ℕ).map f)
  exact absurd hle (Nat.not_succ_le_self _)

/-- The homotopy category of the nerve of the ordered set `Fin 2` is not a groupoid: it has a
morphism that is not invertible. -/
theorem exists_not_isIso_nerve_fin_two :
    ∃ (x y : (segalHomotopyCategory (discreteSpace.obj (nerve (Fin 2))) : Type)) (f : x ⟶ y),
      ¬ IsIso f := by
  obtain ⟨⟨f⟩, hempty⟩ := hoCat.nerve_fin_two
  exact ⟨_, _, f, fun hf => hempty.false (@inv _ _ _ _ f hf)⟩

end HigherCat.SegalHomotopyCategorySanity
