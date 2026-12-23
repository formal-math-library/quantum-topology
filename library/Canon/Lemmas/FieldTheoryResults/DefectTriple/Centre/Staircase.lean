/-
The staircase over a chain in the base of a fibred category.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The staircase over a chain

Let `P : J ⥤ B` be fibred and `σ` a chain in `B`.  A step is an object of `J` over a place
(its level) of `σ`; the steps form the pullback of `J` along `σ`.  The stairs are the pairs of a
step and a place up to its level.  A stair is pulled back to its place by a chosen cartesian
arrow, the identity at the level.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Step`, with `Step.ofChain`.
* `FieldTheoryResults.DefectTriple.Stair`, with `Stair.pullback` and `Stair.pullbackMap`.
* `FieldTheoryResults.DefectTriple.Stair.diagonal_comp_pullback`.
-/

universe u

open CategoryTheory

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {J B : Type u} [Category.{0} J] [Category.{0} B] (P : J ⥤ B) {n : ℕ}
  (σ : ComposableArrows B n)

/-- The arrow of a chain between two places. -/
abbrev chainArrow {a b : Fin (n + 1)} (h : a ≤ b) : σ.obj a ⟶ σ.obj b :=
  σ.map (homOfLE h)

theorem chainArrow_comp {a b c : Fin (n + 1)} (h : a ≤ b) (h' : b ≤ c) :
    chainArrow σ h ≫ chainArrow σ h' = chainArrow σ (h.trans h') :=
  (σ.map_comp _ _).symm

theorem chainArrow_refl (a : Fin (n + 1)) : chainArrow σ (le_refl a) = 𝟙 _ :=
  σ.map_id _

/-- An object of `J` over a place of the chain. -/
structure Step : Type u where
  /-- The object. -/
  obj : J
  /-- The place. -/
  level : Fin (n + 1)
  /-- It lies over the place. -/
  over_ : P.obj obj = σ.obj level

namespace Step

variable {P σ}

instance category : Category.{0} (Step P σ) where
  Hom x y :=
    {f : x.obj ⟶ y.obj // ∃ h : x.level ≤ y.level, P.IsHomLift (chainArrow σ h) f}
  id x := ⟨𝟙 _, le_rfl, by rw [chainArrow_refl]; exact IsHomLift.id x.over_⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, by
    obtain ⟨h, hf⟩ := f.2
    obtain ⟨h', hg⟩ := g.2
    exact ⟨h.trans h', chainArrow_comp σ h h' ▸ inferInstance⟩⟩

theorem hom_ext {x y : Step P σ} {f g : x ⟶ y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

theorem level_le {x y : Step P σ} (f : x ⟶ y) : x.level ≤ y.level :=
  f.2.elim fun h _ => h

theorem isHomLift {x y : Step P σ} (f : x ⟶ y) :
    P.IsHomLift (chainArrow σ (level_le f)) f.1 :=
  f.2.elim fun _ h => h

variable (P σ)

/-- The object of a step. -/
def toJ : Step P σ ⥤ J where
  obj x := x.obj
  map f := f.1

instance : (toJ P σ).Faithful where
  map_injective h := hom_ext h

/-- The level of a step. -/
def toLevel : Step P σ ⥤ Fin (n + 1) where
  obj x := x.level
  map f := homOfLE (level_le f)

/-- Steps lie over their levels. -/
theorem toJ_comp : toJ P σ ⋙ P = toLevel P σ ⋙ σ :=
  CategoryTheory.Functor.ext (fun x => x.over_) fun x y f => by
    have := isHomLift f
    exact (IsHomLift.fac' P (chainArrow σ (level_le f)) f.1).trans (by simp; rfl)

variable {P σ} {C : Type*} [Category C]

/-- A functor to `J` over a path in the chain, as one to the steps. -/
def ofChain (x : C ⥤ J) (θ : C ⥤ Fin (n + 1)) (h : x ⋙ P = θ ⋙ σ) : C ⥤ Step P σ where
  obj c := ⟨x.obj c, θ.obj c, Functor.congr_obj h c⟩
  map {c c'} f := ⟨x.map f, leOfHom (θ.map f), IsHomLift.of_fac' P _ _ (Functor.congr_obj h c)
    (Functor.congr_obj h c') ((Functor.congr_hom h f).trans (by simp; rfl))⟩
  map_id c := hom_ext (x.map_id c)
  map_comp f g := hom_ext (x.map_comp f g)

/-- Functors to the steps are determined by the objects and the levels. -/
theorem functor_ext {F G : C ⥤ Step P σ} (hJ : F ⋙ toJ P σ = G ⋙ toJ P σ)
    (hl : F ⋙ toLevel P σ = G ⋙ toLevel P σ) : F = G := by
  have hobj : ∀ c, F.obj c = G.obj c := fun c => by
    have h₁ := Functor.congr_obj hJ c
    have h₂ := Functor.congr_obj hl c
    change (F.obj c).obj = (G.obj c).obj at h₁
    change (F.obj c).level = (G.obj c).level at h₂
    rcases hF : F.obj c with ⟨a, l, ha⟩
    rcases hG : G.obj c with ⟨b, m, hb⟩
    rw [hF, hG] at h₁ h₂
    obtain rfl : a = b := h₁
    obtain rfl : l = m := h₂
    rfl
  refine CategoryTheory.Functor.ext hobj fun c c' f => (toJ P σ).map_injective ?_
  refine (Functor.congr_hom hJ f).trans ?_
  simp [eqToHom_map]

end Step

/-- A step with a place up to its level. -/
abbrev Stair : Type u :=
  ObjectProperty.FullSubcategory fun p : Step P σ × Fin (n + 1) => p.2 ≤ p.1.level

namespace Stair

variable {P σ}

/-- The step of a stair. -/
abbrev step (s : Stair P σ) : Step P σ :=
  s.obj.1

/-- The place of a stair. -/
abbrev place (s : Stair P σ) : Fin (n + 1) :=
  s.obj.2

variable [P.IsFibered]

theorem exists_pullback (s : Stair P σ) : ∃ (c : J) (φ : c ⟶ s.step.obj),
    P.IsStronglyCartesian (chainArrow σ s.property) φ ∧
      (s.place = s.step.level → ∃ e : c = s.step.obj, φ = eqToHom e) := by
  obtain ⟨⟨y, i⟩, hi : i ≤ y.level⟩ := s
  by_cases h : i = y.level
  · subst h
    have : P.IsHomLift (chainArrow σ hi) (𝟙 y.obj) := by
      rw [chainArrow_refl]; exact IsHomLift.id y.over_
    exact ⟨y.obj, 𝟙 _, inferInstance, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨_, Functor.IsPreFibered.pullbackMap y.over_ (chainArrow σ hi), inferInstance,
      fun h' => absurd h' h⟩

/-- The chosen pullback of a stair to its place. -/
def pullbackObj (s : Stair P σ) : J :=
  (exists_pullback s).choose

/-- The chosen cartesian arrow from the pullback of a stair. -/
def pullbackArrow (s : Stair P σ) : pullbackObj s ⟶ s.step.obj :=
  (exists_pullback s).choose_spec.choose

instance isStronglyCartesian_pullbackArrow (s : Stair P σ) :
    P.IsStronglyCartesian (chainArrow σ s.property) (pullbackArrow s) :=
  (exists_pullback s).choose_spec.choose_spec.1

/-- The pullback of a stair lies over its place. -/
theorem pullbackObj_over (s : Stair P σ) : P.obj (pullbackObj s) = σ.obj s.place :=
  IsHomLift.domain_eq P (chainArrow σ s.property) (pullbackArrow s)

/-- At the level nothing is pulled back. -/
theorem pullbackArrow_eq (s : Stair P σ) (h : s.place = s.step.level) :
    ∃ e : pullbackObj s = s.step.obj, pullbackArrow s = eqToHom e :=
  (exists_pullback s).choose_spec.choose_spec.2 h

omit [P.IsFibered] in
theorem place_le {s t : Stair P σ} (g : s ⟶ t) : s.place ≤ t.place :=
  leOfHom g.hom.2

instance isHomLift_comp_arrow {s t : Stair P σ} (g : s ⟶ t) :
    P.IsHomLift (chainArrow σ ((place_le g).trans t.property))
      (pullbackArrow s ≫ g.hom.1.1) := by
  have := Step.isHomLift g.hom.1
  rw [← chainArrow_comp σ s.property (Step.level_le g.hom.1)]
  infer_instance

/-- The arrow of the pullbacks over an arrow of stairs. -/
def pullbackHom {s t : Stair P σ} (g : s ⟶ t) : pullbackObj s ⟶ pullbackObj t :=
  Functor.IsStronglyCartesian.map P (chainArrow σ t.property) (pullbackArrow t)
    (chainArrow_comp σ (place_le g) t.property).symm (pullbackArrow s ≫ g.hom.1.1)

instance isHomLift_pullbackHom {s t : Stair P σ} (g : s ⟶ t) :
    P.IsHomLift (chainArrow σ (place_le g)) (pullbackHom g) :=
  Functor.IsStronglyCartesian.map_isHomLift P _ _ _ _

theorem pullbackHom_comp_arrow {s t : Stair P σ} (g : s ⟶ t) :
    pullbackHom g ≫ pullbackArrow t = pullbackArrow s ≫ g.hom.1.1 :=
  Functor.IsStronglyCartesian.fac P _ _ _ _

theorem pullbackHom_unique {s t : Stair P σ} (g : s ⟶ t) (φ : pullbackObj s ⟶ pullbackObj t)
    [P.IsHomLift (chainArrow σ (place_le g)) φ]
    (h : φ ≫ pullbackArrow t = pullbackArrow s ≫ g.hom.1.1) : φ = pullbackHom g :=
  Functor.IsStronglyCartesian.map_uniq P _ _ _ _ φ h

variable (P σ)

/-- The pullbacks of the stairs to their places. -/
def pullback : Stair P σ ⥤ J where
  obj := pullbackObj
  map := pullbackHom
  map_id s := by
    have : P.IsHomLift (chainArrow σ (place_le (𝟙 s))) (𝟙 (pullbackObj s)) := by
      rw [chainArrow_refl]
      exact IsHomLift.id (pullbackObj_over s)
    exact (pullbackHom_unique _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)).symm
  map_comp {r s t} f g := by
    have : P.IsHomLift (chainArrow σ (place_le (f ≫ g))) (pullbackHom f ≫ pullbackHom g) := by
      rw [← chainArrow_comp σ (place_le f) (place_le g)]
      infer_instance
    refine (pullbackHom_unique _ _ ?_).symm
    rw [Category.assoc, pullbackHom_comp_arrow, ← Category.assoc, pullbackHom_comp_arrow,
      Category.assoc]
    rfl

/-- The step of a stair, as a functor. -/
abbrev toStep : Stair P σ ⥤ Step P σ :=
  ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst _ _

/-- The place of a stair, as a functor. -/
abbrev toPlace : Stair P σ ⥤ Fin (n + 1) :=
  ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd _ _

/-- The chosen cartesian arrows, as a natural transformation. -/
def pullbackMap : pullback P σ ⟶ toStep P σ ⋙ Step.toJ P σ where
  app := pullbackArrow
  naturality _ _ g := pullbackHom_comp_arrow g

/-- The pullbacks lie over the places. -/
theorem pullback_comp : pullback P σ ⋙ P = toPlace P σ ⋙ σ :=
  CategoryTheory.Functor.ext
    pullbackObj_over fun s t g =>
    (IsHomLift.fac' P (chainArrow σ (place_le g)) (pullbackHom g)).trans (by simp; rfl)

/-- A step at its level. -/
def diagonal : Step P σ ⥤ Stair P σ :=
  ObjectProperty.lift _ ((𝟭 _).prod' (Step.toLevel P σ)) fun _ => le_rfl

/-- At the level nothing is pulled back. -/
theorem diagonal_comp_pullback : diagonal P σ ⋙ pullback P σ = Step.toJ P σ :=
  CategoryTheory.Functor.ext
    (fun y => (pullbackArrow_eq ((diagonal P σ).obj y) rfl).choose) fun x y f => by
    have h := pullbackHom_comp_arrow ((diagonal P σ).map f)
    obtain ⟨hy, ey⟩ := pullbackArrow_eq ((diagonal P σ).obj y) rfl
    obtain ⟨hx, ex⟩ := pullbackArrow_eq ((diagonal P σ).obj x) rfl
    rw [ey, ex] at h
    change pullbackHom ((diagonal P σ).map f) = eqToHom hx ≫ f.1 ≫ eqToHom hy.symm
    exact ((comp_eqToHom_iff hy _ _).1 h).trans (Category.assoc _ _ _)

end Stair

end FieldTheoryResults.DefectTriple

end
