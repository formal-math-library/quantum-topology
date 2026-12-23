import Canon.DerivedGeometry.RanFunctor
import Canon.Lemmas.LanglandsStatement.RanColimit
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the combinatorial Ran functor

* In the category of non-empty finite sets and surjections the one-element set is final, the
  invertible maps are the bijections, and there are six maps from three elements to two.
* The powers of a functor have as many values as there are tuples, and the powers of the functor
  of points of `X` are represented by the products of copies of `X`, with the diagonal embeddings.
* The cocone of the sets of entries is a colimit at every object.
-/

namespace DerivedGeometry.RanFunctorTests

universe v w u

open CategoryTheory Limits Opposite

open DerivedGeometry

/-- The index set with `n + 1` elements. -/
def idx (n : ℕ) : FiniteSurjections.{0} := ⟨Fin (n + 1)⟩

theorem isEmpty_hom_one_to_two : IsEmpty (idx 0 ⟶ idx 1) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨a, ha⟩ := g.surjective (0 : Fin 2)
  obtain ⟨b, hb⟩ := g.surjective (1 : Fin 2)
  have hab : a = b := Subsingleton.elim (α := Fin 1) _ _
  exact absurd ((ha.symm.trans (congrArg g.toFun hab)).trans hb) (show (0 : Fin 2) ≠ 1 by decide)

theorem nonempty_hom_two_to_one : Nonempty (idx 1 ⟶ idx 0) :=
  ⟨⟨fun _ => (0 : Fin 1), fun b => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩

/-- The one-element set is a final object: every non-empty finite set has exactly one surjection
to it. -/
theorem hasTerminal_finiteSurjections : HasTerminal FiniteSurjections.{u} := by
  have (I : FiniteSurjections.{u}) : Unique (I ⟶ ⟨PUnit.{u + 1}⟩) :=
    { default := ⟨fun _ => PUnit.unit, fun _ => ⟨Classical.arbitrary _, rfl⟩⟩
      uniq := fun g => FiniteSurjections.Hom.ext (funext fun _ => rfl) }
  exact hasTerminal_of_unique ⟨PUnit.{u + 1}⟩

/-- The invertible maps are the bijections. -/
theorem isIso_iff_injective {I J : FiniteSurjections.{u}} (g : I ⟶ J) :
    IsIso g ↔ Function.Injective g.toFun := by
  constructor
  · intro h a b hab
    have e := congrArg FiniteSurjections.Hom.toFun (IsIso.hom_inv_id g)
    exact (congrFun e a).symm.trans ((congrArg (inv g).toFun hab).trans (congrFun e b))
  · intro h
    let e := Equiv.ofBijective g.toFun ⟨h, g.surjective⟩
    exact ⟨⟨e.symm, e.symm.surjective⟩, FiniteSurjections.Hom.ext (funext e.symm_apply_apply),
      FiniteSurjections.Hom.ext (funext e.apply_symm_apply)⟩

/-- From three indices to two there are six surjections. -/
theorem card_hom_three_two : Nat.card (idx 2 ⟶ idx 1) = 6 := by
  let e : (idx 2 ⟶ idx 1) ≃ {f : Fin 3 → Fin 2 // Function.Surjective f} :=
    { toFun := fun g => ⟨g.toFun, g.surjective⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The constant functor at a two-point set. -/
abbrev twoPoints : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj Bool

/-- The surjection from two indices to one. -/
def fold : idx 1 ⟶ idx 0 :=
  ⟨fun _ => (0 : Fin 1), fun b => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩⟩

theorem diagonal_apply (b : Bool) (i : Fin 2) :
    (((powers twoPoints).map fold.op).app ⟨⟨⟩⟩ fun _ => b) i = b := rfl

/-- The power of a functor with finite values by `I` has the number of tuples indexed by `I`. -/
theorem card_powers {C : Type w} [Category.{v} C] (P : C ⥤ Type u) (I : FiniteSurjections.{u})
    (S : C) : Nat.card (((powers P).obj (op I)).obj S) = Nat.card (P.obj S) ^ Nat.card I.carrier :=
  Nat.card_fun

/-- The powers of the functor of points of an object `X` are the functors of points of the
products of copies of `X`, and the map along a surjection is the diagonal embedding. -/
theorem exists_powers_yoneda_iso {D : Type w} [Category.{u} D] [HasFiniteProducts D] (X : D) :
    ∃ e : ∀ I : FiniteSurjections.{u}, (powers (yoneda.obj X)).obj (op I) ≅
        yoneda.obj (∏ᶜ fun _ : I.carrier => X),
      ∀ (I J : FiniteSurjections.{u}) (g : J ⟶ I), (powers (yoneda.obj X)).map g.op ≫ (e J).hom =
        (e I).hom ≫ yoneda.map (Pi.lift fun j => Pi.π (fun _ : I.carrier => X) (g.toFun j)) := by
  refine ⟨fun I => NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun t => Pi.lift t
      invFun := fun f i => f ≫ Pi.π _ i
      left_inv := fun t => funext fun i => Pi.lift_π _ _
      right_inv := fun f => Pi.hom_ext _ _ fun i => Pi.lift_π _ _ }) fun f => ?_, fun I J g => ?_⟩
  · ext t
    refine Pi.hom_ext _ _ fun i => (Pi.lift_π _ i).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (f.unop ≫ ·) (Pi.lift_π t i))).symm
  · ext S t
    refine Pi.hom_ext _ _ fun j => (Pi.lift_π _ j).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (Pi.lift t ≫ ·) (Pi.lift_π _ j)).trans
      (Pi.lift_π t (g.toFun j)))

/-- A tuple with two different entries. -/
def twoEntries : Fin 2 → Bool := ![true, false]

theorem exists_tuple_off_diagonal :
    ∃ t : ((powers twoPoints).obj (op (idx 1))).obj ⟨⟨⟩⟩,
      ∀ s, ((powers twoPoints).map fold.op).app ⟨⟨⟩⟩ s ≠ t := by
  refine ⟨twoEntries, fun s h => ?_⟩
  have h0 : s (0 : Fin 1) = twoEntries 0 := congrFun h (0 : Fin 2)
  have h1 : s (0 : Fin 1) = twoEntries 1 := congrFun h (1 : Fin 2)
  exact absurd (h0.symm.trans h1) (show twoEntries 0 ≠ twoEntries 1 by decide)

theorem range_of_tuple :
    (((powersCocone twoPoints).ι.app (op (idx 1))).app ⟨⟨⟩⟩
      twoEntries).1 = {true, false} := by
  change Set.range twoEntries = {true, false}
  ext b
  cases b <;> simp [twoEntries, Fin.exists_fin_two]

theorem range_of_diagonal (b : Bool) :
    (((powersCocone twoPoints).ι.app (op (idx 1))).app ⟨⟨⟩⟩ fun _ => b).1 = {b} := by
  change Set.range (fun _ : Fin 2 => b) = {b}
  simp

theorem isEmpty_finiteSubsets_of_empty :
    IsEmpty ((finiteSubsets ((Functor.const (Discrete PUnit.{1})).obj Empty)).obj ⟨⟨⟩⟩) :=
  ⟨fun T => T.2.2.choose.elim⟩

theorem finiteSubsets_map_image {C : Type w} [Category.{v} C] (P : C ⥤ Type u) {S S' : C}
    (f : S ⟶ S') (T : (finiteSubsets P).obj S) :
    ((finiteSubsets P).map f T).1 = P.map f '' T.1 := rfl

/-- The forgetful functor of the category of non-empty finite sets and surjections. -/
def carrierFunctor : FiniteSurjections.{u} ⥤ Type u where
  obj I := I.carrier
  map g := ↾g.toFun

theorem finiteSurjections_models :
    CategoryTheory.FiniteSurjections carrierFunctor.{u} where
  finite I := I.finite
  nonempty I := I.nonempty
  surjective _ _ g := g.surjective
  existsUnique i j g hg := ⟨⟨g, hg⟩, rfl, fun h hh => FiniteSurjections.Hom.ext hh⟩
  essSurj T _ _ := ⟨⟨T⟩, ⟨Equiv.refl _⟩⟩

/-- Pointwise, the cocone of the sets of entries is a colimit: every non-empty finite subset is
the set of entries of a tuple, and two tuples with the same entries are identified. -/
theorem nonempty_isColimit_powersCocone {C : Type w} [Category.{v} C] (P : C ⥤ Type u) (S : C) :
    Nonempty (IsColimit (((evaluation C (Type u)).obj S).mapCocone (powersCocone P))) := by
  obtain ⟨h⟩ := finiteSurjections_models.nonempty_isColimit_rangeCocone (P.obj S)
    (fun _ => PUnit.{u + 1})
  let e : powers P ⋙ (evaluation C (Type u)).obj S ≅
      finiteSurjections_models.rangeDiagram (P.obj S) (fun _ => PUnit.{u + 1}) :=
    NatIso.ofComponents (fun I => (Equiv.sigmaUnique _ _).symm.toIso) fun {I J} g => by
      ext t
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  refine ⟨(IsColimit.precomposeHomEquiv e _).symm h |>.ofIsoColimit ?_⟩
  exact Cocone.ext (Equiv.sigmaUnique _ _).toIso fun I => by ext t; rfl

end DerivedGeometry.RanFunctorTests
