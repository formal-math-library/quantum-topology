import Canon.Lemmas.CategoryTheory.FiberedCategory.SquareMap

/-!
# Transport between the values of sections

Let `π : 𝒳 ⥤ C` have models of its fibres and let a category `S` of sections have evaluations in
them, with natural arrows between the values over the arrows of `C`.  If the arrows of an object
`x` are strongly cocartesian, the maps out of its values are transported along the arrows of `C`.
If some object is free on each value of `x`, the transport is additive; if moreover its values
have the universal property of a sum of the arrows from the generator, maps out of them are given
freely on the transports of the generator.

## Main definitions and results

* `CategoryTheory.SectionArrows`: the evaluations with their arrows.
* `CategoryTheory.SectionArrows.transportMap`: the transport.
* `CategoryTheory.SectionArrows.transportMap_add`: additivity.
* `CategoryTheory.SectionArrows.bijective_transportMap_comp`: maps out of the values of a free
  object.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {𝒳 : Type u₁} [Category.{v₁} 𝒳] {E : C → Type u₂}
  [∀ c, Category.{v₂} (E c)] {S : Type u₃} [Category.{v₃} S]

/-- Evaluations of sections in models of the fibres, with arrows between the values. -/
structure SectionArrows (π : 𝒳 ⥤ C) (κ : ∀ c, E c ⥤ 𝒳) (G : ∀ c, S ⥤ E c) where
  /-- The arrows between the values. -/
  arrow {c d : C} (θ : c ⟶ d) : G c ⋙ κ c ⟶ G d ⋙ κ d
  /-- The arrow along `θ` lies over `θ`. -/
  isHomLift {c d : C} (θ : c ⟶ d) (M : S) : π.IsHomLift θ ((arrow θ).app M)
  /-- The arrow along an identity is the identity. -/
  arrow_id (c : C) (M : S) : (arrow (𝟙 c)).app M = 𝟙 _
  /-- The arrows compose. -/
  arrow_comp {c d e : C} (θ : c ⟶ d) (θ' : d ⟶ e) (M : S) :
    (arrow θ).app M ≫ (arrow θ').app M = (arrow (θ ≫ θ')).app M

namespace SectionArrows

variable {π : 𝒳 ⥤ C} {κ : ∀ c, E c ⥤ 𝒳} {G : ∀ c, S ⥤ E c} (T : SectionArrows π κ G)
  (hκ : ∀ c, π.IsFibreModel c (κ c)) {x : S}
  (hx : ∀ {c d : C} (θ : c ⟶ d), π.IsStronglyCocartesian θ ((T.arrow θ).app x))

/-- The transport of a map out of the value of `x`. -/
def transportMap {c d : C} (θ : c ⟶ d) (M : S) (a : (G c).obj x ⟶ (G c).obj M) :
    (G d).obj x ⟶ (G d).obj M :=
  haveI := hx θ
  haveI := T.isHomLift θ M
  (hκ c).squareMap (hκ d) ((T.arrow θ).app x) ((T.arrow θ).app M) θ a

/-- The square of the transport. -/
theorem map_comp_arrow {c d : C} (θ : c ⟶ d) (M : S) (a : (G c).obj x ⟶ (G c).obj M) :
    (κ c).map a ≫ (T.arrow θ).app M =
      (T.arrow θ).app x ≫ (κ d).map (T.transportMap hκ hx θ M a) :=
  haveI := hx θ
  haveI := T.isHomLift θ M
  (hκ c).map_comp_eq (hκ d) _ _ θ a

/-- The square determines the transport. -/
theorem transportMap_eq {c d : C} {θ : c ⟶ d} {M : S} {a : (G c).obj x ⟶ (G c).obj M}
    {a' : (G d).obj x ⟶ (G d).obj M}
    (h : (κ c).map a ≫ (T.arrow θ).app M = (T.arrow θ).app x ≫ (κ d).map a') :
    T.transportMap hκ hx θ M a = a' :=
  haveI := hx θ
  haveI := T.isHomLift θ M
  (hκ c).squareMap_eq_of_square (hκ d) _ _ θ h

/-- Transport along an identity is trivial. -/
theorem transportMap_id (c : C) (M : S) (a : (G c).obj x ⟶ (G c).obj M) :
    T.transportMap hκ hx (𝟙 c) M a = a :=
  T.transportMap_eq hκ hx (by
    rw [T.arrow_id, T.arrow_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Transport along a composite. -/
theorem transportMap_comp {c d e : C} (θ : c ⟶ d) (θ' : d ⟶ e) (M : S)
    (a : (G c).obj x ⟶ (G c).obj M) :
    T.transportMap hκ hx (θ ≫ θ') M a =
      T.transportMap hκ hx θ' M (T.transportMap hκ hx θ M a) :=
  T.transportMap_eq hκ hx (by
    rw [← T.arrow_comp, ← Category.assoc, T.map_comp_arrow hκ hx θ, Category.assoc,
      T.map_comp_arrow hκ hx θ', ← Category.assoc, T.arrow_comp])

/-- Transport is natural in the target. -/
theorem transportMap_comp_map {c d : C} (θ : c ⟶ d) {M M' : S} (f : M ⟶ M')
    (a : (G c).obj x ⟶ (G c).obj M) :
    T.transportMap hκ hx θ M' (a ≫ (G c).map f) =
      T.transportMap hκ hx θ M a ≫ (G d).map f :=
  T.transportMap_eq hκ hx (by
    have hf : (κ c).map ((G c).map f) ≫ (T.arrow θ).app M' =
        (T.arrow θ).app M ≫ (κ d).map ((G d).map f) := (T.arrow θ).naturality f
    rw [Functor.map_comp, Category.assoc, hf, ← Category.assoc, T.map_comp_arrow hκ hx θ,
      Category.assoc, Functor.map_comp])

/-- The identity of `x` is transported to itself. -/
theorem transportMap_self {c d : C} (θ : c ⟶ d) :
    T.transportMap hκ hx θ x (𝟙 _) = 𝟙 _ :=
  T.transportMap_eq hκ hx (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- **Transport is additive where some object is free on the value of `x`.** -/
theorem transportMap_add [Preadditive S] [∀ c, Preadditive (E c)] [∀ c, (G c).Additive]
    {c d : C} {L : S} {η : (G c).obj x ⟶ (G c).obj L}
    (hη : ∀ M, Function.Surjective fun g : L ⟶ M => η ≫ (G c).map g) (θ : c ⟶ d) (M : S)
    (a a' : (G c).obj x ⟶ (G c).obj M) :
    T.transportMap hκ hx θ M (a + a') =
      T.transportMap hκ hx θ M a + T.transportMap hκ hx θ M a' := by
  obtain ⟨g, rfl⟩ := hη M a
  obtain ⟨g', rfl⟩ := hη M a'
  rw [← Preadditive.comp_add, ← Functor.map_add, T.transportMap_comp_map hκ hx,
    T.transportMap_comp_map hκ hx, T.transportMap_comp_map hκ hx, Functor.map_add,
    Preadditive.comp_add]

/-- **Maps out of a sum of the arrows from the generator are given on its transports.** -/
theorem bijective_transportMap_comp {c d : C} {L : S} (η : (G c).obj x ⟶ (G c).obj L)
    (hsum : ∀ (Y : E d) (k : (c ⟶ d) → ((κ c).obj ((G c).obj x) ⟶ (κ d).obj Y)),
      (∀ θ, π.IsHomLift θ (k θ)) → ∃! b : (G d).obj L ⟶ Y,
        ∀ θ, (κ c).map η ≫ (T.arrow θ).app L ≫ (κ d).map b = k θ)
    (Y : E d) :
    Function.Bijective fun (b : (G d).obj L ⟶ Y) (θ : c ⟶ d) =>
      T.transportMap hκ hx θ L η ≫ b := by
  have key : ∀ (b : (G d).obj L ⟶ Y) (θ : c ⟶ d),
      (κ c).map η ≫ (T.arrow θ).app L ≫ (κ d).map b =
        (T.arrow θ).app x ≫ (κ d).map (T.transportMap hκ hx θ L η ≫ b) := fun b θ => by
    rw [← Category.assoc, T.map_comp_arrow hκ hx θ, Category.assoc, ← Functor.map_comp]
  have lift : ∀ (φ : (c ⟶ d) → ((G d).obj x ⟶ Y)) (θ : c ⟶ d),
      π.IsHomLift θ ((T.arrow θ).app x ≫ (κ d).map (φ θ)) := fun φ θ => by
    have := T.isHomLift θ x
    have := (hκ d).isHomLift (φ θ)
    exact inferInstance
  constructor
  · intro b b' h
    refine (hsum Y _ (lift fun θ => T.transportMap hκ hx θ L η ≫ b)).unique (key b) fun θ => ?_
    rw [key b']
    exact congrArg (fun z => (T.arrow θ).app x ≫ (κ d).map z) (congrFun h θ).symm
  · intro φ
    obtain ⟨b, hb, -⟩ := hsum Y _ (lift φ)
    refine ⟨b, funext fun θ => (hκ d).map_injective ?_⟩
    have := hx θ
    have := (hκ d).isHomLift (T.transportMap hκ hx θ L η ≫ b)
    have := (hκ d).isHomLift (φ θ)
    exact Functor.IsCocartesian.ext π θ ((T.arrow θ).app x) _ _ ((key b θ).symm.trans (hb θ))

end SectionArrows

end CategoryTheory
