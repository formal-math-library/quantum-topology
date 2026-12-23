import Canon.Lemmas.ComplementaryLemmas.Spectral.InvertibleMaps
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeCotensor

/-!
# The spectrum of a commutative monoid

A commutative monoid `M` is a coalgebra of the opposite of the category of types. A point of its
spectrum at a type `B` is a function `B → M`, and it is invertible exactly when its values are.

## Main results

* `ComplementaryLemmas.TypeFamily.exists_partner_iff`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

namespace TypeFamily

/-- The product of a family of one type. -/
abbrev points : Functor.Fiber overFin opOne.{1} ⥤ Typeᵒᵖ :=
  Functor.Fiber.fiberInclusion ⋙ prodOver

/-- A type, as an object over `⟨1⟩`. -/
def fib (X : Type) : Functor.Fiber overFin opOne.{1} :=
  ⟨single X, rfl⟩

/-- A function, as a map over `⟨1⟩`. -/
def fibMap {X Y : Type} (k : Y → X) : fib X ⟶ fib Y :=
  ⟨ofFun k, IsHomLift.map overFin (ofFun k)⟩

variable {M : Type} [CommMonoid M] {F : AsSmall.{1} TypeFamily ⥤ Functor.Fiber overFin opOne.{1}}
  (hF : Functor.Fiber.fiberInclusion ⋙ F = 𝟭 _)
  (hF' : ∀ {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) ≃ X), IsIso (F.map (toTuple e)))

/-- A retraction onto the objects over `⟨1⟩` keeps their points. -/
def pointsIso : points ≅ Functor.Fiber.fiberInclusion ⋙ F ⋙ points :=
  eqToIso (congrArg (· ⋙ points) hF.symm)

/-- A retraction onto the objects over `⟨1⟩` keeps the points of a type. -/
def fibIso (X : Type) : points.obj (fib X) ≅ points.obj (F.obj (single X)) :=
  (pointsIso hF).app (fib X)

theorem map_fibMap {X Y : Type} (k : Y → X) : points.map (fibMap k) ≫ (fibIso hF Y).hom =
    (fibIso hF X).hom ≫ points.map (F.map (ofFun k)) :=
  (pointsIso hF).hom.naturality (fibMap k)

/-- The function to `Mⁿ` given by a map out of the `n`-th tensor power of `M`. -/
def tupleValue {n : ℕ} {B : Functor.Fiber overFin opOne.{1}}
    (g : F.obj (tuple fun _ : Fin n => M) ⟶ B) (b : (points.obj B).unop) : Fin n → M :=
  (((fibIso hF (Fin n → M)).hom ≫ points.map (F.map (toTuple id))) ≫ points.map g).unop b
    (0 : Fin 1)

/-- The function given by a map out of `M`. -/
def value {B : Functor.Fiber overFin opOne.{1}} (f : F.obj (tuple fun _ : Fin 1 => M) ⟶ B)
    (b : (points.obj B).unop) : M :=
  ((fibIso hF M).hom ≫ points.map f).unop b (0 : Fin 1)

omit [CommMonoid M] in
theorem value_ofFun {n : ℕ} (k : (Fin n → M) → M) {B : Functor.Fiber overFin opOne.{1}}
    (g : F.obj (tuple fun _ : Fin n => M) ⟶ B) (b : (points.obj B).unop) :
    value hF ((F.map (ofFun k) ≫ F.map (toTuple id)) ≫ g) b = k (tupleValue hF g b) := by
  have e : (fibIso hF M).hom ≫ points.map ((F.map (ofFun k) ≫ F.map (toTuple id)) ≫ g) =
      points.map (fibMap k) ≫
        ((fibIso hF (Fin n → M)).hom ≫ points.map (F.map (toTuple id))) ≫ points.map g := by
    rw [points.map_comp, points.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, map_fibMap hF k]
  exact congrArg (fun x : points.obj (fib M) ⟶ points.obj B => x.unop b (0 : Fin 1)) e

omit [CommMonoid M] in
theorem value_injective {B : Functor.Fiber overFin opOne.{1}}
    {f f' : F.obj (tuple fun _ : Fin 1 => M) ⟶ B} (h : value hF f = value hF f') : f = f' := by
  refine points.map_injective ((cancel_epi (fibIso hF M).hom).1 ?_)
  refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun b => funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  exact congrFun h b

omit [CommMonoid M] in
theorem value_surjective {B : Functor.Fiber overFin opOne.{1}} (k : (points.obj B).unop → M) :
    ∃ f : F.obj (tuple fun _ : Fin 1 => M) ⟶ B, value hF f = k := by
  let k' : points.obj (fib M) ⟶ points.obj B := (TypeCat.ofHom fun b _ => k b).op
  obtain ⟨f, hf⟩ := points.map_surjective ((fibIso hF M).inv ≫ k')
  have e : (fibIso hF M).hom ≫ points.map f = k' := by rw [hf, Iso.hom_inv_id_assoc]
  exact ⟨f, funext fun b =>
    congrArg (fun x : points.obj (fib M) ⟶ points.obj B => x.unop b (0 : Fin 1)) e⟩

include hF' in
omit [CommMonoid M] in
theorem tupleValue_surjective {n : ℕ} {B : Functor.Fiber overFin opOne.{1}}
    (k : (points.obj B).unop → Fin n → M) :
    ∃ g : F.obj (tuple fun _ : Fin n => M) ⟶ B, tupleValue hF g = k := by
  have : IsIso (F.map (toTuple (id : (Fin n → M) → Fin n → M))) := hF' (Equiv.refl (Fin n → M))
  let β : points.obj (fib (Fin n → M)) ⟶ points.obj (F.obj (tuple fun _ : Fin n => M)) :=
    (fibIso hF (Fin n → M)).hom ≫ points.map (F.map (toTuple id))
  have : IsIso β := by
    have : IsIso (points.map (F.map (toTuple (id : (Fin n → M) → Fin n → M)))) :=
      Functor.map_isIso points _
    infer_instance
  let k' : points.obj (fib (Fin n → M)) ⟶ points.obj B := (TypeCat.ofHom fun b _ => k b).op
  obtain ⟨g, hg⟩ := points.map_surjective (inv β ≫ k')
  have e : β ≫ points.map g = k' := by rw [hg, IsIso.hom_inv_id_assoc]
  exact ⟨g, funext fun b =>
    congrArg (fun x : points.obj (fib (Fin n → M)) ⟶ points.obj B => x.unop b (0 : Fin 1)) e⟩

include hF' in
/-- A map out of `M` has a partner exactly when its values are units. -/
theorem exists_partner_iff {B : Functor.Fiber overFin opOne.{1}}
    (f : F.obj (tuple fun _ : Fin 1 => M) ⟶ B) :
    (∃ (g : F.obj (tuple fun _ : Fin 2 => M) ⟶ B) (g₀ : F.obj (tuple fun _ : Fin 0 => M) ⟶ B),
      F.map (monoidMap M (FinBasedSet.rho 2 0)) ≫ g = f ∧
        F.map (monoidMap M (FinBasedSet.fold 2)) ≫ g =
          F.map (monoidMap M (FinBasedSet.fold 0)) ≫ g₀) ↔ ∀ b, IsUnit (value hF f b) := by
  have h1 {B : Functor.Fiber overFin opOne.{1}} (g : F.obj (tuple fun _ : Fin 2 => M) ⟶ B) (b) :
      value hF (F.map (monoidMap M (FinBasedSet.rho 2 0)) ≫ g) b = tupleValue hF g b 0 := by
    rw [map_monoidMap_rho F hF']
    exact value_ofFun hF _ g b
  have h2 {n : ℕ} {B : Functor.Fiber overFin opOne.{1}} (g : F.obj (tuple fun _ : Fin n => M) ⟶ B)
      (b) : value hF (F.map (monoidMap M (FinBasedSet.fold n)) ≫ g) b =
        ∏ i, tupleValue hF g b i := by
    rw [monoidMap_fold, F.map_comp]
    exact value_ofFun hF _ g b
  constructor
  · rintro ⟨g, g₀, rfl, h⟩ b
    have h3 := congrArg (fun x => value hF x b) h
    rw [h2, h2, Fin.prod_univ_two, Fin.prod_univ_zero] at h3
    rw [h1]
    exact IsUnit.of_mul_eq_one _ h3
  · intro h
    obtain ⟨g, hg⟩ := tupleValue_surjective hF hF' (B := B)
      fun b => ![value hF f b, ((h b).unit⁻¹ : Mˣ)]
    obtain ⟨g₀, -⟩ := tupleValue_surjective (M := M) hF hF' (B := B) (n := 0) fun _ => Fin.elim0
    refine ⟨g, g₀, value_injective hF (funext fun b => ?_), value_injective hF (funext fun b => ?_)⟩
    · rw [h1, hg]
      rfl
    · rw [h2, h2, hg, Fin.prod_univ_two, Fin.prod_univ_zero]
      exact (h b).mul_val_inv

end TypeFamily

end ComplementaryLemmas

end
