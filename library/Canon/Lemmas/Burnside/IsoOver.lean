/-
Bijections between the correspondences of two lax 2-functors to the Burnside category, over
bijections between their sets.
-/
import Canon.Lemmas.Burnside.LaxIso

/-!
# Bijections of correspondences over bijections of sets

Let `F` and `F'` be strictly unitary lax 2-functors from a category `C` to the Burnside
category, and let `φ` be a family of bijections `F x ≃ F' x`, one for every object of `C`. For
a morphism `f` of `C`, a bijection over `φ` is a bijection `F f ≃ F' f` of the correspondences
that commutes with the source maps and the target maps up to `φ`. Bijections over `φ` for two
composable morphisms compose, through the structure 2-morphisms of `F` and of `F'`, to a
bijection over `φ` for the composite morphism. This composition is associative and has units,
and a family of bijections over `φ` for all morphisms that respects it is an isomorphism from
`F` to `F'`.

The first part of the file states the laws of the structure 2-morphisms of a lax 2-functor
to the Burnside category on elements.

## Main definitions

* `Burnside.Correspondence.compMk`: a pair of composable elements, as an element of the
  composite of two correspondences.
* `Burnside.IsoOver F F' φ f`: the bijections over `φ` for the morphism `f`.
* `Burnside.IsoOver.id`, `Burnside.IsoOver.comp`: the bijection of an identity morphism, and
  the composite of two bijections over `φ`.
* `Burnside.LaxIso.ofIsoOver`: the isomorphism of a family that respects the composition.

## Main results

* `Burnside.compHom_assoc_apply`, `Burnside.compHom_id_left_apply`,
  `Burnside.compHom_id_right_apply`: associativity and the unit laws of a lax 2-functor, on
  elements.
* `Burnside.IsoOver.comp_assoc`, `Burnside.IsoOver.id_comp`, `Burnside.IsoOver.comp_id`:
  the composition of bijections over `φ` is associative and unital.
* `Burnside.IsoOver.comp_eq_comp`: a criterion on elements for two composites to be equal.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory

namespace Burnside

/-- The pair `(b, a)` of composable elements of two correspondences, as an element of the
composite correspondence. -/
def Correspondence.compMk {X Y Z : FiniteSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z} (b : B.carrier)
    (a : A.carrier) (h : A.target a = B.source b) : (A ≫ B).carrier :=
  (⟨(b, a), h⟩ : {p : B.carrier × A.carrier // A.target p.2 = B.source p.1})

variable {C : Type u₁} [Category.{v₁} C]
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})

variable {x y z w : C}

/-- The source of the composite of a pair of elements is the source of the first element. -/
theorem source_compHom (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg)
    (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier) :
    (F.map fg.toLoc).source ((compHom F f g fg h).toEquiv p) = (F.map f.toLoc).source p.1.2 :=
  (compHom F f g fg h).source_comm p

/-- The target of the composite of a pair of elements is the target of the second element. -/
theorem target_compHom (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z) (h : f ≫ g = fg)
    (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier) :
    (F.map fg.toLoc).target ((compHom F f g fg h).toEquiv p) = (F.map g.toLoc).target p.1.1 :=
  (compHom F f g fg h).target_comm p

/-- The associativity of the structure 2-morphisms of a lax 2-functor, on elements: the two
ways to compose three composable elements `a`, `b` and `c` agree. -/
theorem compHom_assoc_apply (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) {fg : w ⟶ y} {gh : x ⟶ z}
    {fgh : w ⟶ z} (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = fgh)
    (h₄ : f ≫ gh = fgh) (a : (F.map f.toLoc).carrier) (b : (F.map g.toLoc).carrier)
    (c : (F.map h.toLoc).carrier) (hab : (F.map f.toLoc).target a = (F.map g.toLoc).source b)
    (hbc : (F.map g.toLoc).target b = (F.map h.toLoc).source c)
    (h₅ : (F.map fg.toLoc).target
        ((compHom F f g fg h₁).toEquiv (Correspondence.compMk b a hab)) =
      (F.map h.toLoc).source c)
    (h₆ : (F.map f.toLoc).target a =
      (F.map gh.toLoc).source ((compHom F g h gh h₂).toEquiv (Correspondence.compMk c b hbc))) :
    (compHom F fg h fgh h₃).toEquiv
        (Correspondence.compMk c ((compHom F f g fg h₁).toEquiv (Correspondence.compMk b a hab))
          h₅) =
      (compHom F f gh fgh h₄).toEquiv
        (Correspondence.compMk ((compHom F g h gh h₂).toEquiv (Correspondence.compMk c b hbc)) a
          h₆) :=
  congrArg (fun t => Correspondence.Hom.toEquiv t
      (Correspondence.compMk c (Correspondence.compMk b a hab) hbc))
    (compHom_assoc F f g h h₁ h₂ h₃ h₄)

/-- An element of the correspondence of an identity morphism is the image of its target under
the unit 2-morphism. -/
theorem mapId_target (x : C) (i : (F.map (𝟙 x : x ⟶ x).toLoc).carrier) :
    (F.mapId ⟨x⟩).toEquiv ((F.map (𝟙 x : x ⟶ x).toLoc).target i) = i := by
  obtain ⟨j, rfl⟩ := (F.mapId ⟨x⟩).toEquiv.surjective i
  exact congrArg (F.mapId ⟨x⟩).toEquiv ((F.mapId ⟨x⟩).target_comm j)

/-- An element of the correspondence of an identity morphism is the image of its source under
the unit 2-morphism. -/
theorem mapId_source (x : C) (i : (F.map (𝟙 x : x ⟶ x).toLoc).carrier) :
    (F.mapId ⟨x⟩).toEquiv ((F.map (𝟙 x : x ⟶ x).toLoc).source i) = i := by
  obtain ⟨j, rfl⟩ := (F.mapId ⟨x⟩).toEquiv.surjective i
  exact congrArg (F.mapId ⟨x⟩).toEquiv ((F.mapId ⟨x⟩).source_comm j)

/-- The left unit law of a lax 2-functor, on elements: the composite of an element of the
correspondence of an identity morphism and an element `t` is `t`. -/
theorem compHom_id_left_apply (f : x ⟶ y) (t : (F.map f.toLoc).carrier)
    (i : (F.map (𝟙 x : x ⟶ x).toLoc).carrier)
    (h : (F.map (𝟙 x : x ⟶ x).toLoc).target i = (F.map f.toLoc).source t) :
    (compHom F (𝟙 x) f f (Category.id_comp f)).toEquiv (Correspondence.compMk t i h) = t := by
  have e : f.toLoc = 𝟙 _ ≫ f.toLoc := (Category.id_comp f.toLoc).symm
  have h1 : (λ_ f.toLoc).inv = eqToHom e := Subsingleton.elim _ _
  have key := F.map₂_leftUnitor f.toLoc
  rw [h1, PrelaxFunctor.map₂_eqToHom] at key
  have key2 : eqToHom (congrArg F.map e) ≫ castHom F (Category.id_comp f) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  rw [key] at key2
  have key3 := congrArg (fun η => Correspondence.Hom.toEquiv η t) key2
  have hi : i = (F.mapId ⟨x⟩).toEquiv ((F.map f.toLoc).source t) := by
    rw [← h, mapId_target]
  subst hi
  exact key3

/-- The right unit law of a lax 2-functor, on elements: the composite of an element `t` and
an element of the correspondence of an identity morphism is `t`. -/
theorem compHom_id_right_apply (f : x ⟶ y) (t : (F.map f.toLoc).carrier)
    (i : (F.map (𝟙 y : y ⟶ y).toLoc).carrier)
    (h : (F.map f.toLoc).target t = (F.map (𝟙 y : y ⟶ y).toLoc).source i) :
    (compHom F f (𝟙 y) f (Category.comp_id f)).toEquiv (Correspondence.compMk i t h) = t := by
  have e : f.toLoc = f.toLoc ≫ 𝟙 _ := (Category.comp_id f.toLoc).symm
  have h1 : (ρ_ f.toLoc).inv = eqToHom e := Subsingleton.elim _ _
  have key := F.map₂_rightUnitor f.toLoc
  rw [h1, PrelaxFunctor.map₂_eqToHom] at key
  have key2 : eqToHom (congrArg F.map e) ≫ castHom F (Category.comp_id f) = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  rw [key] at key2
  have key3 := congrArg (fun η => Correspondence.Hom.toEquiv η t) key2
  have hi : i = (F.mapId ⟨y⟩).toEquiv ((F.map f.toLoc).target t) := by
    rw [h, mapId_source]
  subst hi
  exact key3

variable {F} {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- A bijection between the correspondences that two lax 2-functors `F` and `F'` from a
category to the Burnside category give to a morphism `f`, which lies over given bijections `φ`
between the sets that the functors give to the objects: it commutes with the source maps and
with the target maps up to `φ`. -/
structure IsoOver (F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})
    (φ : ∀ c : C, (F.obj ⟨c⟩).carrier ≃ (F'.obj ⟨c⟩).carrier) {x y : C} (f : x ⟶ y) where
  /-- The underlying bijection. -/
  toEquiv : (F.map f.toLoc).carrier ≃ (F'.map f.toLoc).carrier
  /-- It commutes with the source maps. -/
  source_comm : ∀ t, (F'.map f.toLoc).source (toEquiv t) = φ x ((F.map f.toLoc).source t)
  /-- It commutes with the target maps. -/
  target_comm : ∀ t, (F'.map f.toLoc).target (toEquiv t) = φ y ((F.map f.toLoc).target t)

namespace IsoOver

variable {φ : ∀ c : C, (F.obj ⟨c⟩).carrier ≃ (F'.obj ⟨c⟩).carrier}

/-- Two bijections over `φ` with the same values are equal. -/
theorem ext {f : x ⟶ y} {α β : IsoOver F F' φ f} (h : ∀ t, α.toEquiv t = β.toEquiv t) :
    α = β := by
  obtain ⟨a, _, _⟩ := α
  obtain ⟨b, _, _⟩ := β
  have : a = b := Equiv.ext h
  subst this
  rfl

/-- The bijection over `φ` between the correspondences of an identity morphism: it
corresponds to `φ` under the unit 2-morphisms of the two functors. -/
def id (φ : ∀ c : C, (F.obj ⟨c⟩).carrier ≃ (F'.obj ⟨c⟩).carrier) (x : C) :
    IsoOver F F' φ (𝟙 x) where
  toEquiv := (F.mapId ⟨x⟩).toEquiv.symm.trans ((φ x).trans (F'.mapId ⟨x⟩).toEquiv)
  source_comm t := by
    have h1 := (F'.mapId ⟨x⟩).source_comm (φ x ((F.mapId ⟨x⟩).toEquiv.symm t))
    have h2 := (F.mapId ⟨x⟩).source_comm ((F.mapId ⟨x⟩).toEquiv.symm t)
    have h3 := congrArg (F.map (𝟙 x : x ⟶ x).toLoc).source
      ((F.mapId ⟨x⟩).toEquiv.apply_symm_apply t)
    exact h1.trans (congrArg (φ x) (h2.symm.trans h3))
  target_comm t := by
    have h1 := (F'.mapId ⟨x⟩).target_comm (φ x ((F.mapId ⟨x⟩).toEquiv.symm t))
    have h2 := (F.mapId ⟨x⟩).target_comm ((F.mapId ⟨x⟩).toEquiv.symm t)
    have h3 := congrArg (F.map (𝟙 x : x ⟶ x).toLoc).target
      ((F.mapId ⟨x⟩).toEquiv.apply_symm_apply t)
    exact h1.trans (congrArg (φ x) (h2.symm.trans h3))

/-- The bijection between the sets of composable pairs that two bijections over `φ` induce:
`(b, a) ↦ (β b, α a)`. -/
def prod {f : x ⟶ y} {g : y ⟶ z} (α : IsoOver F F' φ f) (β : IsoOver F F' φ g) :
    (F.map f.toLoc ≫ F.map g.toLoc).carrier ≃ (F'.map f.toLoc ≫ F'.map g.toLoc).carrier where
  toFun p := Correspondence.compMk (β.toEquiv p.1.1) (α.toEquiv p.1.2)
    (by rw [α.target_comm, β.source_comm, p.2])
  invFun p := Correspondence.compMk (β.toEquiv.symm p.1.1) (α.toEquiv.symm p.1.2) (by
    apply (φ y).injective
    rw [← α.target_comm, ← β.source_comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact p.2)
  left_inv p :=
    Subtype.ext (Prod.ext (β.toEquiv.symm_apply_apply _) (α.toEquiv.symm_apply_apply _))
  right_inv p :=
    Subtype.ext (Prod.ext (β.toEquiv.apply_symm_apply _) (α.toEquiv.apply_symm_apply _))

/-- The composite of bijections over `φ` for two composable morphisms `f` and `g`: the
bijection for a morphism `fg = f ≫ g` that corresponds to `(b, a) ↦ (β b, α a)` under the
structure bijections of the two functors. -/
def comp {f : x ⟶ y} {g : y ⟶ z} {fg : x ⟶ z} (α : IsoOver F F' φ f) (β : IsoOver F F' φ g)
    (h : f ≫ g = fg) : IsoOver F F' φ fg where
  toEquiv := (compHom F f g fg h).toEquiv.symm.trans
    ((α.prod β).trans (compHom F' f g fg h).toEquiv)
  source_comm t := by
    obtain ⟨p, rfl⟩ := (compHom F f g fg h).toEquiv.surjective t
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, source_compHom,
      source_compHom]
    exact α.source_comm _
  target_comm t := by
    obtain ⟨p, rfl⟩ := (compHom F f g fg h).toEquiv.surjective t
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, target_compHom,
      target_compHom]
    exact β.target_comm _

/-- The composite of two bijections over `φ`, on the composite of a pair of elements. -/
theorem comp_apply {f : x ⟶ y} {g : y ⟶ z} {fg : x ⟶ z} (α : IsoOver F F' φ f)
    (β : IsoOver F F' φ g) (h : f ≫ g = fg) (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier) :
    (α.comp β h).toEquiv ((compHom F f g fg h).toEquiv p) =
      (compHom F' f g fg h).toEquiv (α.prod β p) := by
  change (compHom F' f g fg h).toEquiv (α.prod β ((compHom F f g fg h).toEquiv.symm
    ((compHom F f g fg h).toEquiv p))) = _
  rw [Equiv.symm_apply_apply]

/-- The composition of bijections over `φ` is associative. -/
theorem comp_assoc {f : w ⟶ x} {g : x ⟶ y} {h : y ⟶ z} {fg : w ⟶ y} {gh : x ⟶ z}
    {fgh : w ⟶ z} (α : IsoOver F F' φ f) (β : IsoOver F F' φ g) (γ : IsoOver F F' φ h)
    (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh) (h₃ : fg ≫ h = fgh) (h₄ : f ≫ gh = fgh) :
    (α.comp β h₁).comp γ h₃ = α.comp (β.comp γ h₂) h₄ := by
  apply ext
  intro t
  obtain ⟨p, rfl⟩ := (compHom F fg h fgh h₃).toEquiv.surjective t
  obtain ⟨⟨c, ab⟩, hp⟩ := p
  obtain ⟨q, rfl⟩ := (compHom F f g fg h₁).toEquiv.surjective ab
  obtain ⟨⟨b, a⟩, hab⟩ := q
  have hbc : (F.map g.toLoc).target b = (F.map h.toLoc).source c :=
    (target_compHom F f g fg h₁ _).symm.trans hp
  have h₆ : (F.map f.toLoc).target a = (F.map gh.toLoc).source
      ((compHom F g h gh h₂).toEquiv (Correspondence.compMk c b hbc)) :=
    (hab : (F.map f.toLoc).target a = (F.map g.toLoc).source b).trans
      (source_compHom F g h gh h₂ (Correspondence.compMk c b hbc)).symm
  have e1 := compHom_assoc_apply F f g h h₁ h₂ h₃ h₄ a b c hab hbc hp h₆
  have lhs := comp_apply (α.comp β h₁) γ h₃
    (Correspondence.compMk c ((compHom F f g fg h₁).toEquiv (Correspondence.compMk b a hab)) hp)
  have rhs := comp_apply α (β.comp γ h₂) h₄
    (Correspondence.compMk ((compHom F g h gh h₂).toEquiv (Correspondence.compMk c b hbc)) a h₆)
  rw [← e1] at rhs
  refine lhs.trans (Eq.trans ?_ rhs.symm)
  have i1 := comp_apply α β h₁ (Correspondence.compMk b a hab)
  have i2 := comp_apply β γ h₂ (Correspondence.compMk c b hbc)
  have hab' : (F'.map f.toLoc).target (α.toEquiv a) = (F'.map g.toLoc).source (β.toEquiv b) := by
    rw [α.target_comm, β.source_comm, hab]
  have hbc' : (F'.map g.toLoc).target (β.toEquiv b) = (F'.map h.toLoc).source (γ.toEquiv c) := by
    rw [β.target_comm, γ.source_comm, hbc]
  have h₅' : (F'.map fg.toLoc).target ((compHom F' f g fg h₁).toEquiv
      (Correspondence.compMk (β.toEquiv b) (α.toEquiv a) hab')) =
      (F'.map h.toLoc).source (γ.toEquiv c) := (target_compHom F' f g fg h₁ _).trans hbc'
  have h₆' : (F'.map f.toLoc).target (α.toEquiv a) = (F'.map gh.toLoc).source
      ((compHom F' g h gh h₂).toEquiv
        (Correspondence.compMk (γ.toEquiv c) (β.toEquiv b) hbc')) :=
    hab'.trans (source_compHom F' g h gh h₂
      (Correspondence.compMk (γ.toEquiv c) (β.toEquiv b) hbc')).symm
  have e2 := compHom_assoc_apply F' f g h h₁ h₂ h₃ h₄ (α.toEquiv a) (β.toEquiv b) (γ.toEquiv c)
    hab' hbc' h₅' h₆'
  refine Eq.trans ?_ (e2.trans ?_)
  · exact congrArg (compHom F' fg h fgh h₃).toEquiv (Subtype.ext (Prod.ext rfl i1))
  · exact congrArg (compHom F' f gh fgh h₄).toEquiv (Subtype.ext (Prod.ext i2.symm rfl))

/-- The bijection of an identity morphism is a left unit for the composition of bijections
over `φ`. -/
theorem id_comp {f : x ⟶ y} (α : IsoOver F F' φ f) :
    (id φ x).comp α (Category.id_comp f) = α := by
  apply ext
  intro t
  have h : (F.map (𝟙 x : x ⟶ x).toLoc).target
      ((F.mapId ⟨x⟩).toEquiv ((F.map f.toLoc).source t)) = (F.map f.toLoc).source t :=
    (F.mapId ⟨x⟩).target_comm _
  have e1 := compHom_id_left_apply F f t _ h
  have e2 := comp_apply (id φ x) α (Category.id_comp f) (Correspondence.compMk t _ h)
  rw [e1] at e2
  exact e2.trans (compHom_id_left_apply F' f (α.toEquiv t) _ _)

/-- The bijection of an identity morphism is a right unit for the composition of bijections
over `φ`. -/
theorem comp_id {f : x ⟶ y} (α : IsoOver F F' φ f) :
    α.comp (id φ y) (Category.comp_id f) = α := by
  apply ext
  intro t
  have h : (F.map f.toLoc).target t = (F.map (𝟙 y : y ⟶ y).toLoc).source
      ((F.mapId ⟨y⟩).toEquiv ((F.map f.toLoc).target t)) := ((F.mapId ⟨y⟩).source_comm _).symm
  have e1 := compHom_id_right_apply F f t _ h
  have e2 := comp_apply α (id φ y) (Category.comp_id f) (Correspondence.compMk _ t h)
  rw [e1] at e2
  exact e2.trans (compHom_id_right_apply F' f (α.toEquiv t) _ _)

/-- Two composites of bijections over `φ` around a square of morphisms are equal if
composable pairs with the same composite for the first functor are sent to pairs with the same
composite for the second. -/
theorem comp_eq_comp {y' : C} {f₁ : x ⟶ y} {f₂ : y ⟶ z} {g₁ : x ⟶ y'} {g₂ : y' ⟶ z}
    {d : x ⟶ z} (α₁ : IsoOver F F' φ f₁) (α₂ : IsoOver F F' φ f₂) (β₁ : IsoOver F F' φ g₁)
    (β₂ : IsoOver F F' φ g₂) (hf : f₁ ≫ f₂ = d) (hg : g₁ ≫ g₂ = d)
    (H : ∀ (p : (F.map f₁.toLoc ≫ F.map f₂.toLoc).carrier)
      (q : (F.map g₁.toLoc ≫ F.map g₂.toLoc).carrier),
      (compHom F f₁ f₂ d hf).toEquiv p = (compHom F g₁ g₂ d hg).toEquiv q →
      (compHom F' f₁ f₂ d hf).toEquiv (α₁.prod α₂ p) =
        (compHom F' g₁ g₂ d hg).toEquiv (β₁.prod β₂ q)) :
    α₁.comp α₂ hf = β₁.comp β₂ hg := by
  apply ext
  intro t
  obtain ⟨p, rfl⟩ := (compHom F f₁ f₂ d hf).toEquiv.surjective t
  obtain ⟨q, hq⟩ := (compHom F g₁ g₂ d hg).toEquiv.surjective ((compHom F f₁ f₂ d hf).toEquiv p)
  rw [comp_apply, ← hq, comp_apply]
  exact H p q hq.symm

end IsoOver

/-- The isomorphism of diagrams in the Burnside category that consists of bijections `φ` of the
sets of the objects and of a family `Ψ` of bijections over `φ` of the correspondences of the
morphisms, when `Ψ` is compatible with the composition of morphisms. -/
def LaxIso.ofIsoOver (φ : ∀ c : C, (F.obj ⟨c⟩).carrier ≃ (F'.obj ⟨c⟩).carrier)
    (Ψ : ∀ ⦃x y : C⦄ (f : x ⟶ y), IsoOver F F' φ f)
    (h : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z), Ψ (f ≫ g) = (Ψ f).comp (Ψ g) rfl) :
    LaxIso F F' where
  obj := φ
  map f := (Ψ f).toEquiv
  source_map f a := (Ψ f).source_comm a
  target_map f a := (Ψ f).target_comm a
  map_comp f g p := by
    rw [h f g]
    exact IsoOver.comp_apply (Ψ f) (Ψ g) rfl p

end Burnside
