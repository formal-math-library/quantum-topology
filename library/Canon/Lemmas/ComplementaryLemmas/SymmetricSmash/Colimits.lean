import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Exists
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Colimits of symmetric spectra of simplicial sets

The category of symmetric spectra of simplicial sets has all small colimits. They are computed in
every level: a simplex of the colimit is the base point or comes from a simplex of the diagram.
Filtered colimits are the filtered colimits of the levels.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.levelFunctor`: the functor that takes a level of a symmetric
  spectrum, as a simplicial set.

## Main results

* `ComplementaryLemmas.SymmetricSmash.hasColimits`: small colimits exist.
* `ComplementaryLemmas.SymmetricSmash.preservesFilteredColimits_levelFunctor`: levels preserve filtered
  colimits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-- The action of the inverse undoes the action of a permutation. -/
theorem act_inv_app (Z : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (Z.X n).obj k) :
    (Z.act n γ⁻¹).hom.app k ((Z.act n γ).hom.app k x) = x := by
  refine (act_mul_app Z n _ _ k x).symm.trans ?_
  rw [inv_mul_cancel]
  exact act_one_app Z n k x

namespace Colimit

variable {J : Type u} [Category.{u} J] (D : J ⥤ SSet.SymmetricSpectrum.{u})

/-- The simplices that generate a level of the colimit: the base point and those of the diagram. -/
inductive Cell (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u
  /-- The base point. -/
  | pt : Cell n k
  /-- A simplex of the diagram. -/
  | el (j : J) (x : ((D.obj j).X n).obj k) : Cell n k

/-- The identifications in the colimit: along the maps of the diagram, and of all base points. -/
inductive Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) : Cell D n k → Cell D n k → Prop
  /-- A simplex is identified with its images. -/
  | map {i j : J} (f : i ⟶ j) (x : ((D.obj i).X n).obj k) :
      Rel n k (.el i x) (.el j (((D.map f).app n).app k x))
  /-- The base points are identified. -/
  | base (j : J) : Rel n k (.el j (((D.obj j).base n).app k PUnit.unit)) .pt

variable {D}

/-- An operation on the simplices of all members of the diagram, extended to the generators. -/
def Cell.lift {n m : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (φ : ∀ j, ((D.obj j).X n).obj k → ((D.obj j).X m).obj k') (t : Cell D n k) : Cell D m k' :=
  match t with
  | .pt => .pt
  | .el j x => .el j (φ j x)

/-- A natural operation that keeps the base points respects the identifications. -/
theorem sound {n m : ℕ} {k k' : SimplexCategoryᵒᵖ}
    {φ : ∀ j, ((D.obj j).X n).obj k → ((D.obj j).X m).obj k'}
    (hφ : ∀ ⦃i j⦄ (f : i ⟶ j) x, φ j (((D.map f).app n).app k x) = ((D.map f).app m).app k' (φ i x))
    (h₀ : ∀ j, φ j (((D.obj j).base n).app k PUnit.unit) = ((D.obj j).base m).app k' PUnit.unit)
    {s t : Cell D n k} (h : Rel D n k s t) :
    (Quot.mk (Rel D m k') (s.lift φ)) = Quot.mk _ (t.lift φ) := by
  induction h with
  | map f x =>
    change Quot.mk (Rel D m k') (.el _ _) = Quot.mk _ (.el _ _)
    rw [hφ]
    exact Quot.sound (Rel.map f _)
  | base j =>
    change Quot.mk (Rel D m k') (.el _ _) = Quot.mk _ .pt
    rw [h₀]
    exact Quot.sound (Rel.base j)

/-- A natural operation that keeps the base points, on the simplices of the colimit. -/
def op {n m : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (φ : ∀ j, ((D.obj j).X n).obj k → ((D.obj j).X m).obj k')
    (hφ : ∀ ⦃i j⦄ (f : i ⟶ j) x, φ j (((D.map f).app n).app k x) = ((D.map f).app m).app k' (φ i x))
    (h₀ : ∀ j, φ j (((D.obj j).base n).app k PUnit.unit) = ((D.obj j).base m).app k' PUnit.unit) :
    Quot (Rel D n k) → Quot (Rel D m k') :=
  Quot.lift (fun t => Quot.mk _ (t.lift φ)) fun _ _ h => sound hφ h₀ h

variable (D) in
/-- Level `n` of the colimit. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel D n k)
  map {k k'} θ := TypeCat.ofHom (op (fun j x => ((D.obj j).X n).map θ x)
    (fun _ _ f x => (map_app ((D.map f).app n) θ x).symm ▸ rfl)
    (fun j => map_app ((D.obj j).base n) θ _))
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => rfl
    | el j x => exact congrArg (fun y => Quot.mk (Rel D n k) (.el j y)) (by simp)
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => rfl
    | el j x => exact congrArg (fun y => Quot.mk (Rel D n k'') (.el j y)) (by simp)

/-- Maps out of a level of the colimit are determined on the generators. -/
theorem level_hom_ext {n : ℕ} {Z : SSet.{u}} {f g : level D n ⟶ Z}
    (h : ∀ k (t : Cell D n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The action of a permutation on level `n`. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : level D n ⟶ level D n where
  app k := TypeCat.ofHom (op (fun j => ((D.obj j).act n γ).hom.app k)
    (fun _ _ f x => (app_eq ((D.map f).act n γ) k x).symm)
    fun j => app_eq ((D.obj j).act_base n γ) k _)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => rfl
    | el j x => exact congrArg (fun y => Quot.mk (Rel D n k') (.el j y)) (map_app _ θ x).symm

/-- The action of the permutations of `n` letters on level `n`. -/
def action (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level D n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, level_hom_ext fun k t => by
      cases t with
      | pt => rfl
      | el j x =>
        exact congrArg (fun y => Quot.mk (Rel D n k) (.el j y)) (act_inv_app _ n γ k x),
    level_hom_ext fun k t => by
      cases t with
      | pt => rfl
      | el j x =>
        refine congrArg (fun y => Quot.mk (Rel D n k) (.el j y)) ?_
        have h := act_inv_app (D.obj j) n γ⁻¹ k x
        rwa [inv_inv] at h⟩
  map_one' := Iso.ext (level_hom_ext fun k t => by
    cases t with
    | pt => rfl
    | el j x => exact congrArg (fun y => Quot.mk (Rel D n k) (.el j y)) (act_one_app _ _ _ _))
  map_mul' γ δ := Iso.ext (level_hom_ext fun k t => by
    cases t with
    | pt => rfl
    | el j x =>
      exact congrArg (fun y => Quot.mk (Rel D n k) (.el j y)) (act_mul_app _ _ _ _ _ _))

/-- The structure maps of the colimit. -/
def structureMap (n : ℕ) : level D n ⊗ Δ[1] ⟶ level D (n + 1) where
  app k := TypeCat.ofHom fun xs => op (fun j x => ((D.obj j).σ n).app k ⟨x, xs.2⟩)
    (fun _ _ f x => (app_eq ((D.map f).σ n) k ⟨x, xs.2⟩).symm)
    (fun j => app_eq ((D.obj j).σ_base n) k ⟨PUnit.unit, xs.2⟩) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => rfl
    | el j x =>
      exact congrArg (fun y => Quot.mk (Rel D (n + 1) k') (.el j y))
        (map_app ((D.obj j).σ n) θ ⟨x, s⟩).symm

/-- The iterated structure maps keep the base point. -/
theorem iterStructureMap_pt (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    iterStructureMap (structureMap (D := D)) n k m (Quot.mk _ .pt) v = Quot.mk _ .pt := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro v
    exact congrArg (fun y => (structureMap (D := D) (n + m)).app k ⟨y, v (Fin.last m)⟩)
      (ih (Fin.init v))

/-- The iterated structure maps on a simplex of the diagram. -/
theorem iterStructureMap_el (n : ℕ) (k : SimplexCategoryᵒᵖ) (j : J) : ∀ (m : ℕ)
    (x : ((D.obj j).X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    iterStructureMap (structureMap (D := D)) n k m (Quot.mk _ (.el j x)) v =
      Quot.mk _ (.el j (iterStructureMap (D.obj j).σ n k m x v)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    exact congrArg (fun y => (structureMap (D := D) (n + m)).app k ⟨y, v (Fin.last m)⟩)
      (ih x (Fin.init v))

variable (D) in
/-- The colimit of a diagram of symmetric spectra. -/
def spectrum : SSet.SymmetricSpectrum.{u} where
  X := level D
  base n :=
    { app _ := TypeCat.ofHom fun _ => Quot.mk _ .pt
      naturality _ _ _ := rfl }
  act := action
  act_base _ _ := rfl
  σ := structureMap
  σ_base _ := rfl
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => rfl
    | el j x =>
      refine (congrArg (fun y => Quot.mk (Rel D (n + 1) k) (.el j y))
        (app_eq ((D.obj j).σ_boundary n) k ⟨x, s⟩)).trans ?_
      exact Quot.sound (Rel.base j))
  equivariant n m γ τ k x v := by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt =>
      refine (iterStructureMap_pt n k m _).trans ?_
      exact (congrArg (fun y => (actMap (D := D) (n + m) _).app k y)
        (iterStructureMap_pt n k m v)).symm
    | el j x =>
      refine (iterStructureMap_el n k j m _ _).trans ?_
      refine (congrArg (fun y => Quot.mk (Rel D (n + m) k) (.el j y))
        ((D.obj j).equivariant n m γ τ k x v)).trans ?_
      exact (congrArg (fun y => (actMap (D := D) (n + m) _).app k y)
        (iterStructureMap_el n k j m x v)).symm

variable (D) in
/-- The map of a member of the diagram to the colimit. -/
def ι (j : J) : D.obj j ⟶ spectrum D where
  app _ :=
    { app _ := TypeCat.ofHom fun x => Quot.mk _ (.el j x)
      naturality _ _ _ := rfl }
  base _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Quot.sound (Rel.base j))
  act _ _ := rfl
  σ _ := rfl

variable (D) in
/-- The colimit cocone. -/
def cocone : Cocone D where
  pt := spectrum D
  ι :=
    { app := ι D
      naturality i j f := by
        refine Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
          ConcreteCategory.hom_ext _ _ fun x => ?_))
        exact (Quot.sound (Rel.map f x)).symm }

/-- The map out of a level of the colimit given by a cocone. -/
def descLevel (c : Cocone D) (n : ℕ) : level D n ⟶ c.pt.X n where
  app k := TypeCat.ofHom (Quot.lift (fun t : Cell D n k => match t with
      | .pt => (c.pt.base n).app k PUnit.unit
      | .el j x => ((c.ι.app j).app n).app k x) fun s t h => by
    induction h with
    | map f x =>
      exact (congrArg (fun φ : D.obj _ ⟶ c.pt => (φ.app n).app k x) (c.w f)).symm
    | base j => exact app_eq ((c.ι.app j).base n) k _)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => exact (map_app (c.pt.base n) θ _).symm
    | el j x => exact (map_app ((c.ι.app j).app n) θ x).symm

/-- The map out of the colimit given by a cocone. -/
def desc (c : Cocone D) : spectrum D ⟶ c.pt where
  app := descLevel c
  base _ := rfl
  act n γ := level_hom_ext fun k t => by
    cases t with
    | pt => exact (app_eq (c.pt.act_base n γ) k _).symm
    | el j x => exact app_eq ((c.ι.app j).act n γ) k x
  σ _ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    cases t with
    | pt => exact (app_eq (c.pt.σ_base _) k ⟨PUnit.unit, s⟩).symm
    | el j x => exact app_eq ((c.ι.app j).σ _) k ⟨x, s⟩)

variable (D) in
/-- The colimit cocone is a colimit. -/
def isColimit : IsColimit (cocone D) where
  desc := desc
  fac _ _ := rfl
  uniq c m hm := by
    refine Hom.ext (funext fun n => level_hom_ext fun k t => ?_)
    cases t with
    | pt => exact app_eq (m.base n) k _
    | el j x => exact congrArg (fun φ : D.obj j ⟶ c.pt => (φ.app n).app k x) (hm j)

end Colimit

/-- The category of symmetric spectra of simplicial sets has all small colimits. -/
instance hasColimits : HasColimits SSet.SymmetricSpectrum.{u} where
  has_colimits_of_shape _ _ := ⟨fun D => ⟨⟨⟨Colimit.cocone D, Colimit.isColimit D⟩⟩⟩⟩

/-- The functor that takes level `n` of a symmetric spectrum, as a simplicial set. -/
def levelFunctor (n : ℕ) : SSet.SymmetricSpectrum.{u} ⥤ SSet.{u} where
  obj X := X.X n
  map f := f.app n

namespace Colimit

variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ SSet.SymmetricSpectrum.{u})

/-- The simplices of a level of a diagram, in a fixed dimension. -/
abbrev simplices (n : ℕ) (k : SimplexCategoryᵒᵖ) : J ⥤ Type u :=
  D ⋙ levelFunctor n ⋙ (evaluation _ _).obj k

/-- The class of a generator in the colimit of the sets of simplices. -/
def toColimit (n : ℕ) (k : SimplexCategoryᵒᵖ) (t : Cell D n k) : colimit (simplices D n k) :=
  match t with
  | .pt => colimit.ι (simplices D n k) IsFiltered.nonempty.some
      (((D.obj IsFiltered.nonempty.some).base n).app k PUnit.unit)
  | .el j x => colimit.ι (simplices D n k) j x

/-- Identified generators have the same class. -/
theorem toColimit_eq {n : ℕ} {k : SimplexCategoryᵒᵖ} {s t : Cell D n k} (h : Rel D n k s t) :
    toColimit D n k s = toColimit D n k t := by
  induction h with
  | map f x => exact (ConcreteCategory.congr_hom (colimit.w (simplices D n k) f) x).symm
  | base j =>
    obtain ⟨l, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs j IsFiltered.nonempty.some
    refine (Types.FilteredColimit.colimit_eq_iff (simplices D n k)).2 ⟨l, f, g, ?_⟩
    exact (app_eq ((D.map f).base n) k _).trans (app_eq ((D.map g).base n) k _).symm

/-- Filtered colimits of symmetric spectra are filtered colimits of their levels. -/
def isColimitLevel (n : ℕ) : IsColimit ((levelFunctor n).mapCocone (cocone D)) :=
  evaluationJointlyReflectsColimits _ fun k => Types.FilteredColimit.isColimitOf _ _
    (fun x => by
      induction x using Quot.ind with | mk t =>
      cases t with
      | pt => exact ⟨IsFiltered.nonempty.some, _, (Quot.sound (Rel.base _)).symm⟩
      | el j x => exact ⟨j, x, rfl⟩)
    fun i j x y h => (Types.FilteredColimit.colimit_eq_iff (simplices D n k)).1
      (congrArg (Quot.lift (toColimit D n k) fun _ _ h => toColimit_eq D h) h)

end Colimit

/-- The levels of symmetric spectra preserve filtered colimits. -/
instance preservesFilteredColimits_levelFunctor (n : ℕ) :
    PreservesFilteredColimits (levelFunctor.{u} n) where
  preserves_filtered_colimits _ _ _ := ⟨fun {D} =>
    preservesColimit_of_preserves_colimit_cocone (Colimit.isColimit D)
      (Colimit.isColimitLevel D n)⟩

end ComplementaryLemmas.SymmetricSmash
