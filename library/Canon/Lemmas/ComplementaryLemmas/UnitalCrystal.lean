/-
A unital crystal of categories and a unital D-module whose transition maps are not invertible.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Data.Set.Finite.Basic

/-!
# A unital crystal of categories on the Ran space of a set

The test spaces are sets `S`, and the category of D-modules on `S` is that of families of vector
spaces over `S`.  The unital Ran space of a set `T` has as its `S`-points the non-empty finite sets
`y` of maps `S → T`, ordered by inclusion; the value of `y` at `s ∈ S` is a finite subset of `T`.

* For a set `G` of labels, the families over the pairs `(s, g)`, `s ∈ S` and `g` a labelling of
  `y(s)` by `G`, form a crystal of categories.  An inclusion `y ⊆ y'` acts by restriction of
  labellings.  Where `y'(s)` has one point more than `y(s)` and `G` has two elements this is
  `V ↦ (V, V)`, which is not an equivalence.
* The polynomials in the variables `y(s)` form a D-module.  Its map along an inclusion `y ⊆ y'` is
  the inclusion of the polynomial rings, which is not an isomorphism.
-/

open CategoryTheory MonoidalCategory Opposite

namespace ComplementaryLemmas.UnitalCrystal

section Fam

variable (M : Type 1) [Category.{0} M]

/-- Families of objects of `M` over sets: `S ↦ M ^ S`, restricted along maps. -/
def fam : Typeᵒᵖ ⥤ Cat.{0, 1} where
  obj S := Cat.of (S.unop → M)
  map f := (Functor.pi' fun s => Pi.eval (fun _ : _ => M) (f.unop s)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Fam

/-- The non-empty finite subsets of a type, ordered by inclusion. -/
abbrev RanPoints (X : Type) : Type := {y : Set X // y.Finite ∧ y.Nonempty}

/-- The image of non-empty finite subsets under a map. -/
def RanPoints.image {X X' : Type} (g : X → X') : RanPoints X ⥤ RanPoints X' :=
  Monotone.functor (f := fun y : RanPoints X => (⟨g '' y.1, y.2.1.image g, y.2.2.image g⟩ :
    RanPoints X')) fun _ _ h => Set.image_mono h

/-- The unital Ran space of the set `T`: over `S` the non-empty finite sets of maps `S → T`, with
their inclusions as arrows. -/
def ran (T : Type) : Typeᵒᵖ ⥤ Cat.{0, 0} where
  obj S := Cat.of (RanPoints (S.unop → T))
  map {S _} f := (RanPoints.image fun x : S.unop → T => fun s => x (f.unop s)).toCatHom
  map_id _ := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun y => Subtype.ext (Set.image_id y.1)) fun _ _ _ => rfl
  map_comp {S S' _} f g := Cat.Hom.ext <| CategoryTheory.Functor.ext
    (fun y => Subtype.ext (Set.image_comp (fun x : S'.unop → T => fun s => x (g.unop s))
      (fun x : S.unop → T => fun s => x (f.unop s)) y.1)) fun _ _ _ => rfl

variable {T : Type}

/-- The value `y(s)` at `s ∈ S` of an `S`-point `y` of the Ran space, a finite subset of `T`. -/
def value (i : Grothendieck (ran T)) (s : i.base.unop) : Set T :=
  (fun x => x s) '' i.fiber.1

/-- For `f : S' → S` and `f ^* y ⊆ y'`, the value `y(f(s'))` lies in `y'(s')`. -/
theorem value_subset {i j : Grothendieck (ran T)} (φ : i ⟶ j) (s : j.base.unop) :
    value i (φ.base.unop s) ⊆ value j s := by
  have h : (fun x : i.base.unop → T => fun s => x (φ.base.unop s)) '' i.fiber.1 ⊆ j.fiber.1 :=
    leOfHom (X := RanPoints (j.base.unop → T)) φ.fiber
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, h ⟨x, hx, rfl⟩, rfl⟩

/-- If moreover `f ^* y = y'`, then `y(f(s')) = y'(s')`. -/
theorem value_eq {i j : Grothendieck (ran T)} (φ : i ⟶ j) (hφ : IsIso φ.fiber)
    (s : j.base.unop) : value i (φ.base.unop s) = value j s := by
  refine (value_subset φ s).antisymm ?_
  have h : j.fiber.1 ⊆ (fun x : i.base.unop → T => fun s => x (φ.base.unop s)) '' i.fiber.1 :=
    leOfHom (X := RanPoints (j.base.unop → T)) (@inv _ _ _ _ φ.fiber hφ)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h hx
  exact ⟨z, hz, rfl⟩

variable (G : Type)

/-- The pairs of a point `s ∈ S` and a labelling of `y(s)` by `G`. -/
abbrev Labelling (i : Grothendieck (ran T)) : Type := Σ s : i.base.unop, value i s → G

/-- The restriction `(s', g) ↦ (f(s'), g restricted to y(f(s')))` of labellings. -/
def restrict {i j : Grothendieck (ran T)} (φ : i ⟶ j) (x : Labelling G j) : Labelling G i :=
  ⟨φ.base.unop x.1, fun t => x.2 ⟨t, value_subset φ x.1 t.2⟩⟩

/-- Along a pullback `y' = f ^* y`, a labelling over `S'` is a point `s'` with a labelling over `S`
at `f(s')`: the category over `S'` is the base change of the one over `S`. -/
theorem bijective_restrict {i j : Grothendieck (ran T)} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    Function.Bijective fun x : Labelling G j =>
      (⟨(x.1, restrict G φ x), rfl⟩ :
        {z : j.base.unop × Labelling G i // φ.base.unop z.1 = z.2.1}) := by
  refine ⟨fun ⟨s, g⟩ ⟨s', g'⟩ h => ?_, fun ⟨⟨s, x⟩, hx⟩ => ?_⟩
  · obtain rfl : s = s' := congrArg (fun z => z.1.1) h
    have h' := eq_of_heq (Sigma.mk.inj (congrArg (fun z => z.1.2) h)).2
    exact Sigma.ext rfl (heq_of_eq (funext fun t =>
      congrFun h' ⟨t, (value_eq φ hφ s).symm ▸ t.2⟩))
  · obtain ⟨r, g⟩ := x
    obtain rfl : φ.base.unop s = r := hx
    exact ⟨⟨s, fun t => g ⟨t, (value_eq φ hφ s).symm ▸ t.2⟩⟩, rfl⟩

section Arrow

/-- The point `{a}` of the Ran space of `{a, b}`. -/
def single : Grothendieck (ran (Fin 2)) :=
  ⟨op Unit, ⟨{fun _ => 0}, Set.finite_singleton _, Set.singleton_nonempty _⟩⟩

/-- The point `{a, b}` of the Ran space of `{a, b}`. -/
def pair : Grothendieck (ran (Fin 2)) :=
  ⟨op Unit, ⟨{fun _ => 0, fun _ => 1}, Set.toFinite _, Set.insert_nonempty _ _⟩⟩

/-- The inclusion `{a} ⊆ {a, b}`, an arrow of the Ran space over one test space. -/
def inclusion : single ⟶ pair :=
  ⟨𝟙 _, homOfLE (X := RanPoints (Unit → Fin 2)) (by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_insert_iff.2 (.inl hx))⟩

/-- The inclusion `{a} ⊆ {a, b}` adds a point. -/
theorem value_single_ne_value_pair :
    value single (inclusion.base.unop ()) ≠ value pair () := by
  intro h
  obtain ⟨x, hx, h⟩ := h.symm.subset ⟨fun _ => 1, .inr rfl, rfl⟩
  obtain rfl : x = fun _ => 0 := hx
  exact absurd h (by decide)

end Arrow

section Crystal

variable (M : Type 1) [Category.{0} M]

/-- The categories `C(S, y)` of families over the labellings of `y` by `G`, restricted along the
arrows of the Ran space. -/
def cat : Grothendieck (ran T) ⥤ Cat.{0, 1} where
  obj i := Cat.of (Labelling G i → M)
  map φ := (Functor.pi' fun x => Pi.eval (fun _ : _ => M) (restrict G φ x)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An arrow of the Ran space that adds a point somewhere does not act by an equivalence. -/
theorem not_isEquivalence_map [Nontrivial G] {i j : Grothendieck (ran T)} (φ : i ⟶ j)
    (s : j.base.unop) (hs : value i (φ.base.unop s) ≠ value j s) (X Y : M) (hXY : IsEmpty (X ≅ Y)) :
    ¬ ((cat G M).map φ).toFunctor.IsEquivalence := by
  classical
  intro h
  obtain ⟨t, ht, ht'⟩ := Set.exists_of_ssubset ((value_subset φ s).ssubset_of_ne hs)
  obtain ⟨g, g', hg⟩ := exists_pair_ne G
  let x : Labelling G j := ⟨s, fun _ => g⟩
  let x' : Labelling G j := ⟨s, Function.update (fun _ => g) ⟨t, ht⟩ g'⟩
  have hx : x ≠ x' := fun h => hg (by
    have := congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨t, ht⟩
    rwa [Function.update_self] at this)
  have hr : restrict G φ x = restrict G φ x' := by
    refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
    refine (Function.update_of_ne (a := (⟨u, value_subset φ s u.2⟩ : value j s)) (fun h => ht' ?_)
      g' fun _ => g).symm
    rw [← Subtype.mk.inj h]
    exact u.2
  let W : Labelling G j → M := fun z => if z = x then X else Y
  obtain ⟨V, ⟨e⟩⟩ := h.essSurj.mem_essImage W
  have e' (z : Labelling G j) : (V : Labelling G i → M) (restrict G φ z) ≅ W z :=
    (Pi.eval (fun _ : Labelling G j => M) z).mapIso e
  refine hXY.false (eqToIso (if_pos rfl).symm ≪≫ (e' x).symm ≪≫ eqToIso (by rw [hr]) ≪≫ e' x' ≪≫
    eqToIso (if_neg hx.symm))

variable [MonoidalCategory M]

/-- Families over `S` are monoidal pointwise. -/
instance (S : Typeᵒᵖ) : MonoidalCategory ((fam M).obj S) :=
  inferInstanceAs (MonoidalCategory (S.unop → M))

/-- The restriction of families along a map is monoidal. -/
instance {S S' : Typeᵒᵖ} (f : S ⟶ S') : ((fam M).map f).toFunctor.Monoidal :=
  inferInstanceAs (Functor.pi' fun s => Pi.eval (fun _ : S.unop => M) (f.unop s)).Monoidal

/-- The constant families along the labellings: `A ↦ ((s, g) ↦ A(s))`. -/
abbrev pull (i : Grothendieck (ran T)) : (i.base.unop → M) ⥤ (Labelling G i → M) :=
  Functor.pi' fun x => Pi.eval (fun _ => M) x.1

/-- The families over `S` act on those over the labellings: `(A · V)(s, g) = A(s) ⊗ V(s, g)`. -/
abbrev act (i : Grothendieck (ran T)) :
    MonoidalLeftAction (i.base.unop → M) (Labelling G i → M) :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (pull G M i ⋙
    MonoidalLeftAction.curriedActionMop (Labelling G i → M) (Labelling G i → M))

/-- The transitions are linear: `C(φ)(A · V) = f ^* A · C(φ)(V)`, naturally in `A` and `V`. -/
theorem act_map {i j : Grothendieck (ran T)} (φ : i ⟶ j) :
    let _ := act G M i
    let _ := act G M j
    Functor.prod ((fam M).map φ.base).toFunctor ((cat G M).map φ).toFunctor ⋙
        Functor.uncurry.obj (MonoidalLeftAction.curriedAction (j.base.unop → M)
          (Labelling G j → M)) =
      Functor.uncurry.obj (MonoidalLeftAction.curriedAction (i.base.unop → M)
        (Labelling G i → M)) ⋙ ((cat G M).map φ).toFunctor :=
  rfl

end Crystal

section Polynomials

/-- The D-module of polynomials in the variables `y(s)`, as a family over `s ∈ S`. -/
noncomputable def poly (i : Grothendieck (ran T)) : (fam (ModuleCat.{0} ℚ)).obj i.base :=
  fun s => ModuleCat.of ℚ (MvPolynomial (value i s) ℚ)

/-- The inclusion of the polynomials in the variables `y(f(s'))` into those in `y'(s')`. -/
noncomputable def polyMap {i j : Grothendieck (ran T)} (φ : i ⟶ j) :
    ((fam (ModuleCat.{0} ℚ)).map φ.base).toFunctor.obj (poly i) ⟶ poly j :=
  fun s => ModuleCat.ofHom (MvPolynomial.rename (Set.inclusion (value_subset φ s))).toLinearMap

/-- The transition along an identity is the identity. -/
theorem polyMap_id (i : Grothendieck (ran T)) : (polyMap (𝟙 i) : poly i ⟶ poly i) = 𝟙 (poly i) :=
  funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => MvPolynomial.rename_id_apply x)

/-- The transitions are compatible with composition. -/
theorem polyMap_comp {i j k : Grothendieck (ran T)} (φ : i ⟶ j) (ψ : j ⟶ k) :
    polyMap (φ ≫ ψ) =
      ((fam (ModuleCat.{0} ℚ)).map ψ.base).toFunctor.map (polyMap φ) ≫ polyMap ψ :=
  funext fun s => ModuleCat.hom_ext (LinearMap.ext
    fun x : MvPolynomial (value i (φ.base.unop (ψ.base.unop s))) ℚ =>
      (MvPolynomial.rename_rename (Set.inclusion (value_subset φ (ψ.base.unop s)))
        (Set.inclusion (value_subset ψ s)) x).symm)

/-- The transition along a pullback `y' = f ^* y` is invertible. -/
theorem isIso_polyMap {i j : Grothendieck (ran T)} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    IsIso (polyMap φ) := by
  refine (isIso_pi_iff _).2 fun s => ?_
  let e := MvPolynomial.renameEquiv ℚ (Equiv.setCongr (value_eq φ hφ s))
  exact e.toLinearEquiv.toModuleIso.isIso_hom

/-- The transition along an arrow that adds a point somewhere is not invertible. -/
theorem not_isIso_polyMap {i j : Grothendieck (ran T)} (φ : i ⟶ j) (s : j.base.unop)
    (hs : value i (φ.base.unop s) ≠ value j s) : ¬ IsIso (polyMap φ) := by
  intro h
  have h := (isIso_pi_iff _).1 h s
  obtain ⟨t, ht, ht'⟩ := Set.exists_of_ssubset ((value_subset φ s).ssubset_of_ne hs)
  let f := MvPolynomial.rename (R := ℚ) (Set.inclusion (value_subset φ s))
  obtain ⟨p, hp⟩ : ∃ p, f p = MvPolynomial.X ⟨t, ht⟩ :=
    (asIso (polyMap φ s)).toLinearEquiv.surjective (MvPolynomial.X (⟨t, ht⟩ : value j s))
  have hv : (⟨t, ht⟩ : value j s) ∈ (f p).vars := by
    rw [hp, MvPolynomial.vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨u, -, hu⟩ := MvPolynomial.mem_vars_rename _ _ hv
  exact ht' (Subtype.mk.inj hu ▸ u.2)

end Polynomials

end ComplementaryLemmas.UnitalCrystal
