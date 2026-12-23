import Canon.Lemmas.HigherCat.DiscreteWeightedLimit

/-!
# Lifting functors against maps of Segal precategories

A functor `F : C ⥤ D` of small categories gives a map `discreteNerveMap F` of levelwise discrete
nerves.  These are Segal precategories: their spaces of objects are discrete.

* `hasLiftingProperty_of_fullyFaithful`: if `F` is fully faithful and surjective on objects, then
  this map has the right lifting property against every map of Segal precategories that is
  injective on objects.  No condition of injectivity on morphisms is needed, because a functor to
  `D` lifts along `F` as soon as it lifts on objects.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.DiscreteBisimplicial

namespace ComplementaryLemmas.SegalPrecategory

section FullyFaithful

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {D : Type u₃}
  [Category.{v₃} D] (F : C ⥤ D)

/-- A functor `y` to the target of a fully faithful functor `F`, with objects `c j` over its
values, lifts to the source of `F`. -/
noncomputable def liftFunctor [F.Full] [F.Faithful] (y : J ⥤ D) (c : J → C)
    (h : ∀ j, F.obj (c j) = y.obj j) : J ⥤ C where
  obj := c
  map f := F.preimage (eqToHom (h _) ≫ y.map f ≫ eqToHom (h _).symm)
  map_id j := F.map_injective (by simp)
  map_comp f g := F.map_injective (by simp)

/-- The lift of a functor `y` maps to `y`. -/
theorem liftFunctor_comp [F.Full] [F.Faithful] (y : J ⥤ D) (c : J → C)
    (h : ∀ j, F.obj (c j) = y.obj j) : liftFunctor F y c h ⋙ F = y :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ by simp [liftFunctor]

variable {F} in
/-- Two functors to the source of a faithful functor agree if they agree on objects and after this
functor. -/
theorem functor_ext_of_comp_eq [F.Faithful] {G G' : J ⥤ C} (h : G ⋙ F = G' ⋙ F)
    (hobj : ∀ j, G.obj j = G'.obj j) : G = G' :=
  CategoryTheory.Functor.ext hobj fun _ _ f ↦ F.map_injective (by
    have := Functor.congr_hom h f
    simpa [eqToHom_map] using this)

end FullyFaithful

section Vertex

variable {X : SimplicialObject SSet.{0}} {S : Type}
  (e : X.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj S)

/-- The vertices of a simplex of a simplicial space whose space of objects is discrete. -/
def vertex {m l : SimplexCategoryᵒᵖ} (x : (X.obj m).obj l) (j : Fin (m.unop.len + 1)) : S :=
  e.hom.app l ((X.map (SimplexCategory.const ⦋0⦌ m.unop j).op).app l x)

/-- The vertices of a simplex do not change along the operators of the space that it lies in. -/
theorem vertex_space {m l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l') (x : (X.obj m).obj l)
    (j : Fin (m.unop.len + 1)) : vertex e ((X.obj m).map g x) j = vertex e x j := by
  unfold vertex
  rw [NatTrans.naturality_apply]
  exact NatTrans.naturality_apply e.hom g _

/-- The vertices of a face or degeneracy of a simplex are those that the operator names. -/
theorem vertex_map {m m' l : SimplexCategoryᵒᵖ} (f : m ⟶ m') (x : (X.obj m).obj l)
    (j : Fin (m'.unop.len + 1)) :
    vertex e ((X.map f).app l x) j = vertex e x (f.unop.toOrderHom j) := by
  unfold vertex
  have h : f ≫ (SimplexCategory.const ⦋0⦌ m'.unop j).op =
      (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom j)).op :=
    Quiver.Hom.unop_inj (by ext; rfl)
  rw [← h, X.map_comp]
  rfl

theorem inv_hom (l : SimplexCategoryᵒᵖ) (s : S) : e.hom.app l (e.inv.app l s) = s :=
  congrArg (fun φ ↦ φ.app l s) e.inv_hom_id

theorem hom_inv {l : SimplexCategoryᵒᵖ} (x : (X.obj (op ⦋0⦌)).obj l) :
    e.inv.app l (e.hom.app l x) = x :=
  congrArg (fun φ ↦ φ.app l x) e.hom_inv_id

theorem vertex_inv (s : S) : vertex e (e.inv.app (op ⦋0⦌) s) 0 = s := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine (congrArg (fun φ ↦ e.hom.app (op ⦋0⦌) (φ.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) s)))
    ((congrArg X.map h).trans (X.map_id _))).trans (inv_hom e _ s)

end Vertex

section Lifting

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The map of levelwise discrete nerves given by a functor. -/
abbrev discreteNerveMap (F : C ⥤ D) :
    discreteSimplicial (nerve C) ⟶ discreteSimplicial (nerve D) :=
  Functor.whiskerRight (nerveMap F) (Functor.const SimplexCategoryᵒᵖ)

variable {X : SimplicialObject SSet.{0}} {S : Type}
  (e : X.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj S)

/-- The function on objects of a map to the levelwise discrete nerve of a category. -/
def onObjects (f : X ⟶ discreteSimplicial (nerve C)) (s : S) : C :=
  ((f.app (op ⦋0⦌)).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) s)).obj 0

/-- The objects of the value of a map at a simplex are the values at its vertices. -/
theorem obj_eq_onObjects (f : X ⟶ discreteSimplicial (nerve C)) {m l : SimplexCategoryᵒᵖ}
    (x : (X.obj m).obj l) (j : Fin (m.unop.len + 1)) :
    ((f.app m).app l x).obj j = onObjects e f (vertex e x j) := by
  let κ : m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m.unop j).op
  let g : l ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ l.unop 0).op
  have h1 : (f.app (op ⦋0⦌)).app l ((X.map κ).app l x) =
      (nerve C).map κ ((f.app m).app l x) :=
    congrArg (fun φ ↦ φ.app l x) (f.naturality κ)
  have h2 : (f.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.obj (op ⦋0⦌)).map g ((X.map κ).app l x)) =
      (f.app (op ⦋0⦌)).app l ((X.map κ).app l x) :=
    NatTrans.naturality_apply (f.app (op ⦋0⦌)) g _
  have h3 : e.inv.app (op ⦋0⦌) (vertex e x j) =
      (X.obj (op ⦋0⦌)).map g ((X.map κ).app l x) := by
    rw [← vertex_space e g x j]
    unfold vertex
    rw [← NatTrans.comp_app_apply, e.hom_inv_id]
    exact NatTrans.naturality_apply (X.map κ) g x
  unfold onObjects
  rw [h3, h2, h1]
  rfl

/-- Two maps to the levelwise discrete nerve of the source of a faithful functor agree if they
agree on objects and after this functor. -/
theorem hom_ext_of_faithful (F : C ⥤ D) [F.Faithful] {f g : X ⟶ discreteSimplicial (nerve C)}
    (h : f ≫ discreteNerveMap F = g ≫ discreteNerveMap F)
    (hobj : ∀ s, onObjects e f s = onObjects e g s) : f = g := by
  refine NatTrans.ext (funext fun m ↦ SSet.hom_ext fun l ↦ ?_)
  ext x
  refine functor_ext_of_comp_eq (F := F) (congrArg (fun φ ↦ (φ.app m).app l x) h) fun j ↦ ?_
  exact (obj_eq_onObjects e f x j).trans ((hobj _).trans (obj_eq_onObjects e g x j).symm)

/-- A map to the levelwise discrete nerve of the target of a fully faithful functor lifts to that
of its source as soon as it lifts on objects. -/
noncomputable def liftMap (F : C ⥤ D) [F.Full] [F.Faithful] (b : X ⟶ discreteSimplicial (nerve D))
    (σ : S → C) (hσ : ∀ s, F.obj (σ s) = onObjects e b s) : X ⟶ discreteSimplicial (nerve C) where
  app m :=
    { app l := TypeCat.ofHom fun x ↦ liftFunctor F ((b.app m).app l x) (fun j ↦ σ (vertex e x j))
        fun j ↦ (hσ _).trans (obj_eq_onObjects e b x j).symm
      naturality l l' g := by
        ext x
        refine functor_ext_of_comp_eq (F := F) ?_ fun j ↦ congrArg σ (vertex_space e g x j)
        refine (liftFunctor_comp F _ _ _).trans (Eq.trans ?_ (liftFunctor_comp F _ _ _).symm)
        exact NatTrans.naturality_apply (b.app m) g x }
  naturality m m' f := by
    refine SSet.hom_ext fun l ↦ ?_
    ext x
    refine functor_ext_of_comp_eq (F := F) ?_ fun j ↦ congrArg σ (vertex_map e f x j)
    refine (liftFunctor_comp F _ _ _).trans ?_
    refine (congrArg (fun φ ↦ φ.app l x) (b.naturality f)).trans ?_
    exact congrArg ((nerve D).map f) (liftFunctor_comp F ((b.app m).app l x)
      (fun j ↦ σ (vertex e x j)) fun j ↦ (hσ _).trans (obj_eq_onObjects e b x j).symm).symm

/-- The lift of a map `b` maps to `b`. -/
theorem liftMap_comp (F : C ⥤ D) [F.Full] [F.Faithful] (b : X ⟶ discreteSimplicial (nerve D))
    (σ : S → C) (hσ : ∀ s, F.obj (σ s) = onObjects e b s) :
    liftMap e F b σ hσ ≫ discreteNerveMap F = b := by
  refine NatTrans.ext (funext fun m ↦ SSet.hom_ext fun l ↦ ?_)
  ext x
  exact liftFunctor_comp F _ _ _

/-- On objects, the lift of a map is the given lift. -/
theorem onObjects_liftMap (F : C ⥤ D) [F.Full] [F.Faithful]
    (b : X ⟶ discreteSimplicial (nerve D)) (σ : S → C) (hσ : ∀ s, F.obj (σ s) = onObjects e b s)
    (s : S) : onObjects e (liftMap e F b σ hσ) s = σ s :=
  congrArg σ (vertex_inv e s)

/-- The function on objects of a map of simplicial spaces whose spaces of objects are discrete. -/
def mapObjects {A B : SimplicialObject SSet.{0}} {SA SB : Type}
    (eA : A.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SA)
    (eB : B.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SB) (i : A ⟶ B) (a : SA) : SB :=
  eB.hom.app (op ⦋0⦌) ((i.app (op ⦋0⦌)).app (op ⦋0⦌) (eA.inv.app (op ⦋0⦌) a))

variable {A B : SimplicialObject SSet.{0}} {SA SB : Type}
    (eA : A.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SA)
    (eB : B.obj (op ⦋0⦌) ≅ (SimplicialObject.const Type).obj SB)

theorem onObjects_comp (i : A ⟶ B) (b : B ⟶ discreteSimplicial (nerve C)) (a : SA) :
    onObjects eA (i ≫ b) a = onObjects eB b (mapObjects eA eB i a) :=
  congrArg (fun x ↦ ((b.app (op ⦋0⦌)).app (op ⦋0⦌) x).obj 0) (hom_inv eB _).symm

theorem onObjects_map (b : A ⟶ discreteSimplicial (nerve C)) (F : C ⥤ D) (a : SA) :
    onObjects eA (b ≫ discreteNerveMap F) a = F.obj (onObjects eA b a) :=
  rfl

/-- A map of Segal precategories that is injective on vertices of the space of objects is injective
on objects. -/
theorem mapObjects_injective (i : A ⟶ B)
    (hi : Function.Injective ((i.app (op ⦋0⦌)).app (op ⦋0⦌))) :
    Function.Injective (mapObjects eA eB i) := by
  intro a a' h
  have h1 := hi (((hom_inv eB _).symm.trans (congrArg (eB.inv.app (op ⦋0⦌)) h)).trans
    (hom_inv eB _))
  rw [← inv_hom eA (op ⦋0⦌) a, h1, inv_hom]

include eA eB in
/-- A map of simplicial spaces whose spaces of objects are discrete, injective on objects, has the
left lifting property against the levelwise discrete nerve of every fully faithful functor that is
surjective on objects. -/
theorem hasLiftingProperty_of_fullyFaithful (i : A ⟶ B)
    (hi : Function.Injective ((i.app (op ⦋0⦌)).app (op ⦋0⦌))) (F : C ⥤ D) [F.Full] [F.Faithful]
    (hF : Function.Surjective F.obj) : HasLiftingProperty i (discreteNerveMap F) := by
  classical
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hinj := mapObjects_injective eA eB i hi
  let σ : SB → C := fun s ↦ if h : ∃ a, mapObjects eA eB i a = s then onObjects eA t h.choose else
    Function.surjInv hF (onObjects eB b s)
  have hσ : ∀ s, F.obj (σ s) = onObjects eB b s := by
    intro s
    by_cases h : ∃ a, mapObjects eA eB i a = s
    · simp only [σ, dif_pos h]
      rw [← onObjects_map, sq.w, onObjects_comp eA eB, h.choose_spec]
    · simp only [σ, dif_neg h]
      exact Function.surjInv_eq hF _
  refine ⟨⟨{ l := liftMap eB F b σ hσ, fac_left := ?_, fac_right := liftMap_comp eB F b σ hσ }⟩⟩
  refine hom_ext_of_faithful eA F ?_ fun a ↦ ?_
  · rw [Category.assoc, liftMap_comp, sq.w]
  · rw [onObjects_comp eA eB, onObjects_liftMap]
    have h : ∃ a', mapObjects eA eB i a' = mapObjects eA eB i a := ⟨a, rfl⟩
    simp only [σ, dif_pos h]
    rw [hinj h.choose_spec]

end Lifting

end ComplementaryLemmas.SegalPrecategory
