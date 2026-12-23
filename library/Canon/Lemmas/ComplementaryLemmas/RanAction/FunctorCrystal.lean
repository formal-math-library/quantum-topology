import Canon.AlgebraicGeometry.RanSpace.Unital.Action
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Unital monoidal crystals of functor categories

For a symmetric monoidal category `V` and categories `T(S, y)` over `T₀(S)`, depending on a test
space `S` and a point `y` of `Y(S)`, the categories of functors `T(S, y) ⥤ V` form a unital monoidal
crystal over `Y`, linear over the categories of functors `T₀(S) ⥤ V`. Sections `T₀(S) ⥤ T(S, y)` of
the projections make it act on the functors `T₀(S) ⥤ V`.
-/

namespace ComplementaryLemmas.RanAction

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory AlgebraicGeometry

/-- The morphism `f` is an identity, up to an equality of its source and its target. -/
def IsEqToHom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ h : X = Y, f = eqToHom h

namespace IsEqToHom

variable {C : Type u} [Category.{v} C] {X Y Z : C} {f f' : X ⟶ Y} {g : Y ⟶ Z}

theorem eq (h : IsEqToHom f) (h' : IsEqToHom f') : f = f' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem comp (h : IsEqToHom f) (h' : IsEqToHom g) : IsEqToHom (f ≫ g) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  exact ⟨_, eqToHom_trans _ _⟩

theorem map {C' : Type u₁} [Category.{v₁} C'] (F : C ⥤ C') (h : IsEqToHom f) :
    IsEqToHom (F.map f) := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨_, eqToHom_map F _⟩

theorem app {C' : Type u₁} [Category.{v₁} C'] {F F' : C ⥤ C'} (h : F = F') (X : C) :
    IsEqToHom ((eqToIso h).hom.app X) :=
  ⟨Functor.congr_obj h X, eqToHom_app h X⟩

theorem tensor [MonoidalCategory C] {X' Y' : C} {g : X' ⟶ Y'} (h : IsEqToHom f)
    (h' : IsEqToHom g) : IsEqToHom (f ⊗ₘ g) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, id_tensorHom_id _ _⟩

end IsEqToHom

noncomputable section Restricted

variable {C : Type u} [Category.{v} C] {C' : Type u₁} [Category.{v₁} C'] {V : Type u₂}
  [Category.{v₂} V] [MonoidalCategory V]

variable (V) in
/-- Functors on `C'` act on functors on `C` by restriction along `q : C ⥤ C'`. -/
@[instance_reducible]
def restrictedAction (q : C ⥤ C') : MonoidalLeftAction (C' ⥤ V) (C ⥤ V) where
  actionObj a m := (q ⋙ a) ⊗ m
  actionHomLeft f m := Functor.whiskerLeft q f ▷ m
  actionHomRight a _ _ g := (q ⋙ a) ◁ g
  actionHom f g := Functor.whiskerLeft q f ⊗ₘ g
  actionAssocIso a b m := α_ (q ⋙ a) (q ⋙ b) m
  actionUnitIso m := λ_ m
  actionHom_def _ _ := MonoidalCategory.tensorHom_def _ _
  actionHomRight_id _ _ := whiskerLeft_id _ _
  id_actionHomLeft _ _ := id_whiskerRight _ _
  actionHom_comp f f' g g' :=
    (tensorHom_comp_tensorHom (Functor.whiskerLeft q f) g (Functor.whiskerLeft q f') g').symm
  actionAssocIso_hom_naturality f g h :=
    associator_naturality (Functor.whiskerLeft q f) (Functor.whiskerLeft q g) h
  actionUnitIso_hom_naturality _ := (leftUnitor_naturality _).symm
  whiskerLeft_actionHomLeft a _ _ f m := whisker_assoc (q ⋙ a) (Functor.whiskerLeft q f) m
  whiskerRight_actionHomLeft b f m :=
    whiskerRight_tensor_symm (Functor.whiskerLeft q f) (q ⋙ b) m
  associator_actionHom a b c m := pentagon (q ⋙ a) (q ⋙ b) (q ⋙ c) m
  leftUnitor_actionHom _ _ := leftUnitor_whiskerRight _ _
  rightUnitor_actionHom a m := (triangle (q ⋙ a) m).symm

variable {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] {q : C ⥤ C'}
  {q' : B ⥤ B'} {r : B ⥤ C} {s : B' ⥤ C'}

variable (V) in
/-- A transformation `r ⋙ q ⟶ q' ⋙ s` gives maps `r^*(q^* a ⊗ m) ⟶ q'^* s^* a ⊗ r^* m`. -/
def restrictedMap (τ : r ⋙ q ⟶ q' ⋙ s) :
    leftActionFunctor (restrictedAction V q) ⋙ (Functor.whiskeringLeft _ _ V).obj r ⟶
      ((Functor.whiskeringLeft _ _ V).obj s).prod ((Functor.whiskeringLeft _ _ V).obj r) ⋙
        leftActionFunctor (restrictedAction V q') where
  app x := (Functor.whiskerRight τ x.1 ▷ (r ⋙ x.2) :)
  naturality _ _ f := NatTrans.ext (funext fun t => by
    have key {a a' b b' m m' : V} {f : a ⟶ b} {f' : a' ⟶ b'} {h : a ⟶ a'} {h' : b ⟶ b'}
        (g : m ⟶ m') (e : h ≫ f' = f ≫ h') :
        (h ▷ m ≫ a' ◁ g) ≫ f' ▷ m' = f ▷ m ≫ h' ▷ m ≫ b' ◁ g := by
      rw [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc]
    exact key _ (f.1.naturality (τ.app t)).symm)

/-- These maps are compatible with the associators and the unitors of the actions. -/
theorem isActionMap_restrictedMap (τ : r ⋙ q ⟶ q' ⋙ s) :
    ComplementaryLemmas.IsActionMap ((Functor.whiskeringLeft _ _ V).obj s) (restrictedAction V q)
      (restrictedAction V q') ((Functor.whiskeringLeft _ _ V).obj r) (restrictedMap V τ) where
  assoc a b m := NatTrans.ext (funext fun t => by
    have key {a a' b b' : V} (f : a ⟶ a') (g : b ⟶ b') (m : V) :
        (f ⊗ₘ g) ▷ m ≫ 𝟙 (a' ⊗ b') ▷ m ≫ (α_ a' b' m).hom =
          (α_ a b m).hom ≫ f ▷ (b ⊗ m) ≫ a' ◁ g ▷ m := by
      simp [MonoidalCategory.tensorHom_def]
    exact key _ _ _)
  unit m := NatTrans.ext (funext fun t => by
    have key (m : V) : (λ_ m).inv = (λ_ m).inv ≫ 𝟙 _ ▷ m ≫ 𝟙 _ ▷ m := by simp
    exact key _)

theorem isEqToHom_restrictedMap {τ : r ⋙ q ⟶ q' ⋙ s} {x : (C' ⥤ V) × (C ⥤ V)}
    (h : IsEqToHom (Functor.whiskerRight τ x.1)) : IsEqToHom ((restrictedMap V τ).app x) :=
  .map (tensorRight (r ⋙ x.2)) h

/-- These maps are invertible when the transformation is. -/
theorem isIso_restrictedMap {τ : r ⋙ q ⟶ q' ⋙ s} (h : IsIso τ) : IsIso (restrictedMap V τ) :=
  have : ∀ x, IsIso ((restrictedMap V τ).app x) := fun x =>
    inferInstanceAs (IsIso (Functor.whiskerRight τ x.1 ▷ (r ⋙ x.2)))
  NatIso.isIso_of_isIso_app _

variable (V) in
/-- If `q' ⋙ s` is the identity, then `a ⊗ m ≅ q'^* s^* a ⊗ m`. -/
def restrictedUnitIso {s : B' ⥤ B} (h : q' ⋙ s = 𝟭 _) :
    leftActionFunctor (restrictedAction V (𝟭 B)) ⋙ 𝟭 (B ⥤ V) ≅
      ((Functor.whiskeringLeft _ _ V).obj s).prod (𝟭 (B ⥤ V)) ⋙
        leftActionFunctor (restrictedAction V q') :=
  have := isIso_restrictedMap (V := V) (q := 𝟭 B) (r := 𝟭 B) (eqToIso h.symm).isIso_hom
  asIso (restrictedMap V (q := 𝟭 B) (r := 𝟭 B) (eqToIso h.symm).hom)

theorem isEqToHom_restrictedUnitIso {s : B' ⥤ B} (h : q' ⋙ s = 𝟭 _) (x : (B ⥤ V) × (B ⥤ V)) :
    IsEqToHom ((restrictedUnitIso V h).hom.app x) :=
  isEqToHom_restrictedMap (q := 𝟭 B) (r := 𝟭 B) (τ := (eqToIso h.symm).hom)
    (.map ((Functor.whiskeringRight _ _ V).obj x.1) ⟨h.symm, rfl⟩)

/-- The map of a composite transformation is the composite of the maps. -/
theorem restrictedMap_comp {B₀ : Type u₃} [Category.{v₃} B₀] {B₀' : Type u₄} [Category.{v₄} B₀']
    {q₀ : B₀ ⥤ B₀'} {r₀ : B₀ ⥤ B} {s₀ : B₀' ⥤ B'} {r' : B₀ ⥤ C} {s' : B₀' ⥤ C'}
    (hr : r' = r₀ ⋙ r) (hs : s₀ ⋙ s = s') {τ : r ⋙ q ⟶ q' ⋙ s} {τ₀ : r₀ ⋙ q' ⟶ q₀ ⋙ s₀}
    {τ' : r' ⋙ q ⟶ q₀ ⋙ s'} {e e'}
    (h : τ' = eqToHom e ≫ (Functor.whiskerLeft r₀ τ ≫ Functor.whiskerRight τ₀ s) ≫ eqToHom e')
    (x : (C' ⥤ V) × (C ⥤ V)) :
    ∃ e e', (restrictedMap V τ').app x = eqToHom e ≫
      ((Functor.whiskeringLeft _ _ V).obj r₀).map ((restrictedMap V τ).app x) ≫
        (restrictedMap V τ₀).app (s ⋙ x.1, r ⋙ x.2) ≫ eqToHom e' := by
  subst hr hs
  refine ⟨rfl, rfl, ?_⟩
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact NatTrans.ext (funext fun t =>
    (congrArg (· ▷ _) (x.1.map_comp _ _)).trans (comp_whiskerRight _ _ _))

end Restricted

noncomputable section Family

variable {J : Type u} [Category.{v} J] (T : Jᵒᵖ ⥤ Cat.{v₁, u₁}) (V : Type u₂) [Category.{v₂} V]

/-- The categories of functors `T(j) ⥤ V`, with the restriction functors. -/
def functors : J ⥤ Cat.{max u₁ v₂, max v₁ v₂ u₁ u₂} where
  obj j := Cat.of (T.obj (.op j) ⥤ V)
  map φ := ((Functor.whiskeringLeft _ _ V).obj (T.map φ.op).toFunctor).toCatHom
  map_id j := Cat.ext <| by
    change (Functor.whiskeringLeft _ _ V).obj (T.map (𝟙 (.op j))).toFunctor = 𝟭 _
    rw [T.map_id]
    rfl
  map_comp φ ψ := Cat.ext <| by
    change (Functor.whiskeringLeft _ _ V).obj (T.map (ψ.op ≫ φ.op)).toFunctor = _
    rw [T.map_comp]
    rfl

instance [Preadditive V] (j : J) : Preadditive ((functors T V).obj j) :=
  inferInstanceAs (Preadditive (T.obj (.op j) ⥤ V))

instance (k : Type w) [Field k] [Preadditive V] [Linear k V] (j : J) :
    Linear k ((functors T V).obj j) :=
  inferInstanceAs (Linear k (T.obj (.op j) ⥤ V))

variable [MonoidalCategory V] [SymmetricCategory V]

instance (j : J) : MonoidalCategory ((functors T V).obj j) :=
  inferInstanceAs (MonoidalCategory (T.obj (.op j) ⥤ V))

instance (j : J) : SymmetricCategory ((functors T V).obj j) :=
  inferInstanceAs (SymmetricCategory (T.obj (.op j) ⥤ V))

instance {i j : J} (φ : i ⟶ j) : ((functors T V).map φ).toFunctor.Monoidal :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ V).obj (T.map φ.op).toFunctor).Monoidal

end Family

section Crystal

variable {𝒜 : Type u} [Category.{v} 𝒜] {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (T₀ : 𝒜ᵒᵖᵒᵖ ⥤ Cat.{w, w})
  (T : (Grothendieck Y)ᵒᵖ ⥤ Cat.{w, w}) (p : T ⟶ (Grothendieck.forget Y).op ⋙ T₀)
  (V : Type u₂) [Category.{v₂} V] [MonoidalCategory V] [SymmetricCategory V]

/-- Restriction along the projection `p`, from functors on `T₀(S)` to functors on `T(S, y)`. -/
def pull (i : Grothendieck Y) : (functors T₀ V).obj i.base ⥤ (functors T V).obj i :=
  (Functor.whiskeringLeft _ _ V).obj (p.app (.op i)).toFunctor

noncomputable instance (i : Grothendieck Y) : (pull T₀ T p V i).Braided where
  toMonoidal :=
    inferInstanceAs ((Functor.whiskeringLeft _ _ V).obj (p.app (.op i)).toFunctor).Monoidal
  braided _ _ := NatTrans.ext (funext fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The categories of functors `T(S, y) ⥤ V` as a unital monoidal crystal, linear over the functors
`T₀(S) ⥤ V` by restriction along the projection `p`. -/
noncomputable def functorCrystal : UnitalMonoidalCrystal (functors T₀ V) Y where
  cat := functors T V
  monoidal := inferInstance
  monoidalMap := inferInstance
  monoidalMap_comp _ _ :=
    ⟨IsEqToHom.eq ⟨rfl, rfl⟩ (.comp ⟨_, rfl⟩ (.comp (.map _ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩)),
      fun _ _ => IsEqToHom.eq ⟨rfl, rfl⟩
        (.comp ⟨_, rfl⟩ (.comp (.map _ ⟨rfl, rfl⟩) (.comp ⟨rfl, rfl⟩ ⟨_, rfl⟩)))⟩
  central i := pull T₀ T p V i ⋙ Center.ofBraided ((functors T V).obj i)
  centralBraided i :=
    letI : (Center.ofBraided ((functors T V).obj i)).Braided :=
      { braided _ _ := Center.ext _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) }
    inferInstance
  centralMap φ := eqToIso (congrArg (Functor.whiskeringLeft _ _ V).obj
    (congrArg Cat.Hom.toFunctor (p.naturality φ.op)))
  centralMap_isMonoidal {_ j} φ :=
    { unit := IsEqToHom.eq
        (.comp (.comp (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
          (.map ((functors T V).map φ).toFunctor (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))) (.app _ _))
        (.comp (.comp ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
          (.map (pull T₀ T p V j) ⟨rfl, rfl⟩))
      tensor _ _ := IsEqToHom.eq
        (.comp (.comp (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
          (.map ((functors T V).map φ).toFunctor (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))) (.app _ _))
        (.comp (.tensor (.app _ _) (.app _ _))
          (.comp (.comp ⟨rfl, rfl⟩ (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
            (.map (pull T₀ T p V j) ⟨rfl, rfl⟩))) }
  centralMap_β _ _ _ := (Category.id_comp _).trans
    ((BraidedCategory.braiding_naturality_left _ _).trans
      (congrArg (fun f => _ ≫ f) (Category.id_comp _).symm))
  centralMap_id _ _ := IsEqToHom.eq (.app _ _) ⟨_, rfl⟩
  centralMap_comp _ _ _ := IsEqToHom.eq (.app _ _)
    (.comp ⟨_, rfl⟩ (.comp (.map _ (.app _ _)) (.comp (.app _ _) ⟨_, rfl⟩)))

variable (q : ∀ i : Grothendieck Y, T₀.obj (.op i.base) ⥤ T.obj (.op i))
  (θ : ∀ {i j : Grothendieck Y} (φ : i ⟶ j),
    (T₀.map φ.base.op).toFunctor ⋙ q i ⟶ q j ⋙ (T.map φ.op).toFunctor)

attribute [local instance] UnitalMonoidalCrystal.monoidalMap UnitalMonoidalCrystal.centralBraided

/-- Functors on `T(S, y)` act on functors on `T₀(S)` by restriction along a lax section
`q` of `p`. -/
noncomputable def functorAction (hq : ∀ i, q i ⋙ (p.app (.op i)).toFunctor = 𝟭 _)
    (hθ_id : ∀ i, IsEqToHom (θ (𝟙 i)))
    (hθ_comp : ∀ {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k),
      ∃ e e', θ (φ ≫ ψ) = eqToHom e ≫ (Functor.whiskerLeft (T₀.map ψ.base.op).toFunctor (θ φ) ≫
        Functor.whiskerRight (θ ψ) (T.map φ.op).toFunctor) ≫ eqToHom e')
    (hθ_p : ∀ {i j : Grothendieck Y} (φ : i ⟶ j),
      IsEqToHom (Functor.whiskerRight (θ φ) (p.app (.op i)).toFunctor))
    (hθ_iso : ∀ {i j : Grothendieck Y} (φ : i ⟶ j), IsIso φ.fiber → IsIso (θ φ)) :
    (functorCrystal T₀ T p V).LaxAction (.unit (functors T₀ V) (Y := Y)) where
  act i := restrictedAction V (q i)
  laxMap φ := restrictedMap V (θ φ)
  laxMap_id i x := IsEqToHom.eq (isEqToHom_restrictedMap
    (.map ((Functor.whiskeringRight _ _ V).obj x.1) (hθ_id i))) ⟨_, rfl⟩
  laxMap_comp φ ψ x := by
    obtain ⟨e, e', h⟩ := hθ_comp φ ψ
    obtain ⟨_, _, h'⟩ := restrictedMap_comp (V := V)
      (congrArg Cat.Hom.toFunctor (T₀.map_comp ψ.base.op φ.base.op))
      (congrArg Cat.Hom.toFunctor (T.map_comp ψ.op φ.op)).symm h x
    exact h'
  isActionMap_laxMap φ := isActionMap_restrictedMap (θ φ)
  isIso_laxMap φ h := isIso_restrictedMap (hθ_iso φ h)
  linear i := restrictedUnitIso V (hq i)
  isActionMap_linear i := by
    obtain ⟨h₁, h₂⟩ := isActionMap_restrictedMap (V := V) (q := 𝟭 _) (r := 𝟭 _)
      (eqToIso (hq i).symm).hom
    constructor
    · intro N N' m
      have hδ : Functor.OplaxMonoidal.δ
          (UnitalMonoidalCrystal.ComplementaryLemmas.baseFunctor (functorCrystal T₀ T p V) i) N N' = 𝟙 _ :=
        IsEqToHom.eq (.comp (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      rw [hδ]
      exact h₁ N N' m
    · intro m
      have hη : Functor.OplaxMonoidal.η
          (UnitalMonoidalCrystal.ComplementaryLemmas.baseFunctor (functorCrystal T₀ T p V) i) = 𝟙 _ :=
        IsEqToHom.eq (.comp (.comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
      rw [hη]
      exact h₂ m
  laxMap_linear {i j} φ N m := IsEqToHom.eq
    (.comp (.map ((functors T₀ V).map φ.base).toFunctor (isEqToHom_restrictedUnitIso (hq i) (N, m)))
      (.comp (isEqToHom_restrictedMap (.map ((Functor.whiskeringRight _ _ V).obj N) (hθ_p φ)))
        (.map (tensorRight (C := T₀.obj (.op j.base) ⥤ V) _)
          (.map ((Functor.whiskeringLeft _ _ V).obj (q j)) (.app _ _)))))
    (.comp ⟨rfl, rfl⟩ (isEqToHom_restrictedUnitIso (hq j) (_, _)))

omit q θ in
/-- Functors on `T(S, y)` act on functors on `T₀(S)` by restriction along a section `q`
of `p`. -/
noncomputable def functorStrictAction (q : (Grothendieck.forget Y).op ⋙ T₀ ⟶ T)
    (hq : q ≫ p = 𝟙 _) : (functorCrystal T₀ T p V).Action (.unit (functors T₀ V) (Y := Y)) where
  toLaxAction := functorAction T₀ T p V (fun i => (q.app (.op i)).toFunctor)
    (fun φ => eqToHom (congrArg Cat.Hom.toFunctor (q.naturality φ.op)))
    (fun i => congrArg Cat.Hom.toFunctor (congrArg (fun t => t.app (.op i)) hq))
    (fun _ => ⟨_, rfl⟩)
    (fun {i _ k} φ ψ =>
      ⟨congrArg (· ⋙ (q.app (.op i)).toFunctor)
        (congrArg Cat.Hom.toFunctor (T₀.map_comp ψ.base.op φ.base.op)),
        congrArg ((q.app (.op k)).toFunctor ⋙ ·)
          (congrArg Cat.Hom.toFunctor (T.map_comp ψ.op φ.op).symm),
        IsEqToHom.eq ⟨_, rfl⟩ (.comp ⟨_, rfl⟩ (.comp (.comp
          (.map ((Functor.whiskeringLeft _ _ _).obj _) ⟨_, rfl⟩)
          (.map ((Functor.whiskeringRight _ _ _).obj _) ⟨_, rfl⟩)) ⟨_, rfl⟩))⟩)
    (fun _ => .map ((Functor.whiskeringRight _ _ _).obj _) ⟨_, rfl⟩)
    (fun _ _ => inferInstance)
  isStrict _ _ φ := isIso_restrictedMap
    (eqToIso (congrArg Cat.Hom.toFunctor (q.naturality φ.op))).isIso_hom

end Crystal

end ComplementaryLemmas.RanAction
