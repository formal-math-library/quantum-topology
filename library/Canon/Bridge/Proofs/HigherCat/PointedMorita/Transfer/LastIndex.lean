import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Delooping
import Canon.HigherCat.Truncation

/-!
# The underlying fold Segal space and a discarded last direction

Discarding the last direction commutes with the underlying fold Segal space up to a natural
levelwise weak homotopy equivalence: both restrict the objects of a direction by the same
homotopy fibre products, since the lowest levels agree.  So the truncation of an uple space
decides the adjoints of the cells of low degree of its underlying fold Segal space.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_lastIndexMap`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_dropLast_iff`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_truncation_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Appending `⦋0⦌` to a multi-index, one entry after another. -/
def zeroLast : (n : ℕ) → (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory)
  | 0 => (Functor.const _).obj (zeroIndex 1)
  | n + 1 => unconsFunctor n ⋙ (𝟭 _).prod (zeroLast n) ⋙ consFunctor (n + 1)

/-- The levels with last index `0`. -/
abbrev dropLast (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj (zeroLast n).op

/-- The levels with last index `0` of every level of a simplicial object. -/
abbrev dropLastEach (n : ℕ) : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)) ⥤
    SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringRight _ _ _).obj (dropLast n)

/-- The zero multi-index is a zero multi-index with a `⦋0⦌` appended. -/
theorem zeroLast_obj_zeroIndex : ∀ n, (zeroLast n).obj (zeroIndex n) = zeroIndex (n + 1)
  | 0 => rfl
  | n + 1 => funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (zeroLast_obj_zeroIndex n) i

/-- Splitting off the first index commutes with discarding the last direction. -/
def splitFirstDropLast (n : ℕ) :
    splitFirst.{u} (n + 1) ⋙ dropLastEach n ≅ dropLast (n + 1) ⋙ splitFirst n :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_))
      induction i using Fin.cases <;> rfl)
    fun {a a'} f => by
      ext k : 2
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_))
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun ((zeroLast n).map_id k.unop).symm i)
    fun {X X'} f => by
      ext a k : 4
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The step along a map of multi-indices, as a map of homotopy fibre products. -/
theorem restrictObjects_obj_map_eq {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (a : SimplexCategoryᵒᵖ) {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    ∃ hf hg, (((restrictObjects n).obj S).obj a).map f =
      hoPullback.map (f := (((vertexMaps n).app S).app a).app k)
        (g := (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        (f' := (((vertexMaps n).app S).app a).app k')
        (g' := (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k'.unop).op))
        ((S.obj a).map f) (𝟙 _) ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map f)) hf hg := by
  refine ⟨((((vertexMaps n).app S).app a).naturality f).symm, ?_,
    Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (𝟙 (S, a)) f)).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (𝟙 (S, a)) f)).symm)
      rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)⟩
  · refine (((vertexPower.obj a).map_comp _ _).symm.trans (congrArg (vertexPower.obj a).map
      (((S.obj (op ⦋0⦌)).map_comp _ _).symm.trans (congrArg (S.obj (op ⦋0⦌)).map
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))))).trans (Category.id_comp _).symm
  all_goals
    simp
    try rfl

/-- The step along a simplicial operator, as a map of homotopy fibre products. -/
theorem restrictObjects_obj_map_app_eq {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} n))
    {a a' : SimplexCategoryᵒᵖ} (α : a ⟶ a') (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ hf hg, (((restrictObjects n).obj S).map α).app k =
      hoPullback.map (f := (((vertexMaps n).app S).app a).app k)
        (g := (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        (f' := (((vertexMaps n).app S).app a').app k)
        (g' := (vertexPower.obj a').map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))
        ((S.map α).app k) ((vertexPower.map α).app _) ((vertexPower.map α).app _) hf hg := by
  refine ⟨(congrArg (fun t => t.app k) (((vertexMaps n).app S).naturality α)).symm,
    (vertexPower.map α).naturality _,
    Eq.trans (b := hoPullback.map _ _ _
      ((Functor.uncurry.map (Functor.uncurry.map (vertexMaps n))).naturality
        (Prod.mkHom (Prod.mkHom (𝟙 S) α) (𝟙 k))).symm
      ((Functor.uncurry.map (Functor.uncurry.map (Functor.whiskerLeft
        ((evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{u} n)).obj (op ⦋0⦌))
        (Functor.whiskerRight (zeroDegeneracies n) (vertexPowers n))))).naturality
        (Prod.mkHom (Prod.mkHom (𝟙 S) α) (𝟙 k))).symm)
      rfl (hoPullback.map_congr _ _ ?_ ?_ ?_)⟩
  all_goals
    simp
    try rfl

/-- A square of maps of homotopy fibre products commutes when its three parts do. -/
theorem hoPullback_map_square {A B C A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : SSet.{u}} {f : A ⟶ C}
    {g : B ⟶ C} {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂} {f₃ : A₃ ⟶ C₃}
    {g₃ : B₃ ⟶ C₃} {u : hoPullback f g ⟶ hoPullback f₁ g₁}
    {v : hoPullback f₂ g₂ ⟶ hoPullback f₃ g₃} {x : A ⟶ A₁} {y : B ⟶ B₁} {z : C ⟶ C₁}
    {x' : A₂ ⟶ A₃} {y' : B₂ ⟶ B₃} {z' : C₂ ⟶ C₃} {p : A₁ ⟶ A₃} {p₁ : B₁ ⟶ B₃} {p₂ : C₁ ⟶ C₃}
    {r : A ⟶ A₂} {r₁ : B ⟶ B₂} {r₂ : C ⟶ C₂} {hx hy hx' hy'}
    (hu : u = hoPullback.map x y z hx hy) (hv : v = hoPullback.map x' y' z' hx' hy')
    (hp : f₁ ≫ p₂ = p ≫ f₃) (hp₁ : g₁ ≫ p₂ = p₁ ≫ g₃)
    (hr : f ≫ r₂ = r ≫ f₂) (hr₁ : g ≫ r₂ = r₁ ≫ g₂)
    (e : x ≫ p = r ≫ x') (e₁ : y ≫ p₁ = r₁ ≫ y') (e₂ : z ≫ p₂ = r₂ ≫ z') :
    u ≫ hoPullback.map p p₁ p₂ hp hp₁ = hoPullback.map r r₁ r₂ hr hr₁ ≫ v := by
  rw [hu, hv, hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ e e₁ e₂

/-- At a level, the map that identifies the lowest levels. -/
noncomputable def restrictObjectsDropLastLevel {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects (n + 1)).obj S).obj a).obj ((zeroLast n).op.obj k) ⟶
      (((restrictObjects n).obj ((dropLastEach n).obj S)).obj a).obj k :=
  hoPullback.map (f := (((vertexMaps (n + 1)).app S).app a).app ((zeroLast n).op.obj k))
    (g := (vertexPower.obj a).map
      ((S.obj (op ⦋0⦌)).map (toZero ((zeroLast n).obj k.unop)).op))
    (f' := (((vertexMaps n).app ((dropLastEach n).obj S)).app a).app k)
    (g' := (vertexPower.obj a).map
      (((dropLastEach n).obj S).obj (op ⦋0⦌) |>.map (toZero k.unop).op))
    (𝟙 _) ((vertexPower.obj a).map
      ((S.obj (op ⦋0⦌)).map (toZero ((zeroLast n).obj (zeroIndex n))).op)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by
      refine (Category.comp_id _).trans ?_
      show (vertexPower.obj a).map _ = (vertexPower.obj a).map _ ≫ (vertexPower.obj a).map
        ((S.obj (op ⦋0⦌)).map ((zeroLast n).map (toZero k.unop)).op)
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun t : (zeroLast n).obj k.unop ⟶ zeroIndex (n + 1) =>
          (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map t.op))
        (hom_zeroIndex_ext _ _))

/-- The map that identifies the lowest levels is natural in the multi-index. -/
theorem restrictObjectsDropLastLevel_naturality {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) (a : SimplexCategoryᵒᵖ)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    (((restrictObjects (n + 1)).obj S).obj a).map ((zeroLast n).op.map f) ≫
        restrictObjectsDropLastLevel S a k' =
      restrictObjectsDropLastLevel S a k ≫
        (((restrictObjects n).obj ((dropLastEach n).obj S)).obj a).map f := by
  obtain ⟨_, _, h⟩ := restrictObjects_obj_map_eq S a ((zeroLast n).op.map f)
  obtain ⟨_, _, h'⟩ := restrictObjects_obj_map_eq ((dropLastEach n).obj S) a f
  exact hoPullback_map_square h h' _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map that identifies the lowest levels is natural in the simplicial index. -/
theorem restrictObjectsDropLastLevel_operator {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) {a a' : SimplexCategoryᵒᵖ}
    (α : a ⟶ a') (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects (n + 1)).obj S).map α).app ((zeroLast n).op.obj k) ≫
        restrictObjectsDropLastLevel S a' k =
      restrictObjectsDropLastLevel S a k ≫
        (((restrictObjects n).obj ((dropLastEach n).obj S)).map α).app k := by
  obtain ⟨_, _, h⟩ := restrictObjects_obj_map_app_eq S α ((zeroLast n).op.obj k)
  obtain ⟨_, _, h'⟩ := restrictObjects_obj_map_app_eq ((dropLastEach n).obj S) α k
  exact hoPullback_map_square h h' _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((vertexPower.map α).naturality _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map that identifies the lowest levels is natural in the simplicial object. -/
theorem restrictObjectsDropLastLevel_map {n : ℕ}
    {S S' : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))} (σ : S ⟶ S')
    (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects (n + 1)).map σ).app a).app ((zeroLast n).op.obj k) ≫
        restrictObjectsDropLastLevel S' a k =
      restrictObjectsDropLastLevel S a k ≫
        (((restrictObjects n).map ((dropLastEach n).map σ)).app a).app k := by
  obtain ⟨_, _, h⟩ := restrictObjects_map_app_app S' σ a ((zeroLast n).op.obj k)
  obtain ⟨_, _, h'⟩ :=
    restrictObjects_map_app_app ((dropLastEach n).obj S') ((dropLastEach n).map σ) a k
  exact hoPullback_map_square h h' _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (((vertexPower.obj a).map_comp _ _).symm.trans ((congrArg (vertexPower.obj a).map
      ((σ.app (op ⦋0⦌)).naturality _).symm).trans ((vertexPower.obj a).map_comp _ _)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Discarding the last direction and restricting the objects of the first one: the map that
identifies the lowest levels. -/
noncomputable def restrictObjectsDropLast (n : ℕ) :
    restrictObjects.{u} (n + 1) ⋙ dropLastEach n ⟶ dropLastEach n ⋙ restrictObjects n where
  app S :=
    { app := fun a =>
        { app := restrictObjectsDropLastLevel S a
          naturality := fun _ _ f => restrictObjectsDropLastLevel_naturality S a f }
      naturality := fun _ _ α => NatTrans.ext (funext fun k =>
        restrictObjectsDropLastLevel_operator S α k) }
  naturality _ _ σ := NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
    restrictObjectsDropLastLevel_map σ a k))

/-- Putting the simplicial index in front commutes with discarding the last direction. -/
noncomputable def joinFirstDropLast (n : ℕ) :
    joinFirst.{u} (n + 1) ⋙ dropLast (n + 1) ⟶ dropLastEach n ⋙ joinFirst n :=
  𝟙 (joinFirst.{u} (n + 1) ⋙ dropLast (n + 1))

/-- Putting the simplicial index in front and discarding the last direction: the comparison is
a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_joinFirstDropLast {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((joinFirstDropLast n).app S).app k) :=
  isWeakEquivalence_id _

section Step

variable {A A' B B' : Type*} [Category A] [Category A'] [Category B] [Category B']
  {T : B ⥤ B'} {T₁ : A ⥤ A'} {U : B ⥤ B} {U' : B' ⥤ B'} {S : A ⥤ SimplicialObject B}
  {S' : A' ⥤ SimplicialObject B'} {R : SimplicialObject B ⥤ SimplicialObject B}
  {R' : SimplicialObject B' ⥤ SimplicialObject B'} {J : SimplicialObject B ⥤ A}
  {J' : SimplicialObject B' ⥤ A'}

/-- The step of an induction on the number of directions, for abstract constructions: a map
commuting a construction past a functor gives one for the construction of the next stage. -/
def commutationStep (τ : U ⋙ T ⟶ T ⋙ U')
    (ρ : R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶
      (Functor.whiskeringRight _ _ _).obj T ⋙ R')
    (σ : S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶ T₁ ⋙ S')
    (ζ : J ⋙ T₁ ⟶ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⋙ J') :
    (S ⋙ R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U ⋙ J) ⋙ T₁ ⟶
      T₁ ⋙ S' ⋙ R' ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U' ⋙ J' where
  app X := ζ.app _ ≫ J'.map (Functor.whiskerLeft (R.obj (S.obj X)) τ ≫
    Functor.whiskerRight (ρ.app (S.obj X)) U' ≫ Functor.whiskerRight (R'.map (σ.app X)) U')
  naturality X X' f := by
    let W := (Functor.whiskeringRight SimplexCategoryᵒᵖ B B').obj T
    let g := R.map (S.map f)
    have hζ := ζ.naturality (Functor.whiskerRight g U)
    have h : Functor.whiskerRight (Functor.whiskerRight g U) T ≫
          Functor.whiskerLeft (R.obj (S.obj X')) τ ≫
          Functor.whiskerRight (ρ.app (S.obj X')) U' ≫
          Functor.whiskerRight (R'.map (σ.app X')) U' =
        (Functor.whiskerLeft (R.obj (S.obj X)) τ ≫
          Functor.whiskerRight (ρ.app (S.obj X)) U' ≫
          Functor.whiskerRight (R'.map (σ.app X)) U') ≫
          Functor.whiskerRight (R'.map (S'.map (T₁.map f))) U' := by
      ext a
      have h₁ := τ.naturality (g.app a)
      have h₂ := congrArg (fun t => t.app a) (ρ.naturality (S.map f))
      have h₃ := congrArg (fun t => (R'.map t).app a) (σ.naturality f)
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_map, Category.assoc, R'.map_comp] at h₁ h₂ h₃ ⊢
      rw [reassoc_of% h₁, ← U'.map_comp_assoc]
      erw [h₂]
      rw [U'.map_comp_assoc, ← U'.map_comp, ← U'.map_comp]
      erw [h₃]
      rw [U'.map_comp, U'.map_comp]
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.whiskeringRight_obj_map,
      Functor.whiskeringRight_obj_obj] at hζ h ⊢
    rw [reassoc_of% hζ, Category.assoc, ← J'.map_comp, ← J'.map_comp, h]

/-- The step at an object. -/
theorem commutationStep_app (τ : U ⋙ T ⟶ T ⋙ U')
    (ρ : R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶
      (Functor.whiskeringRight _ _ _).obj T ⋙ R')
    (σ : S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶ T₁ ⋙ S')
    (ζ : J ⋙ T₁ ⟶ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⋙ J') (X : A) :
    (commutationStep τ ρ σ ζ).app X =
      ζ.app (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U).obj (R.obj (S.obj X))) ≫
        J'.map (Functor.whiskerLeft (R.obj (S.obj X)) τ ≫
          Functor.whiskerRight (ρ.app (S.obj X)) U' ≫ Functor.whiskerRight (R'.map (σ.app X)) U') :=
  rfl

end Step

/-- The natural map from the levels with last index `0` of the underlying fold Segal space to
the underlying fold Segal space of these levels. -/
noncomputable def lastIndexMap :
    (n : ℕ) → (underlyingSegal.{u} (n + 2) ⋙ dropLast (n + 1) ⟶
      dropLast (n + 1) ⋙ underlyingSegal (n + 1))
  | 0 => Functor.whiskerRight (underlyingSegalCounit 2) (dropLast 1)
  | n + 1 => commutationStep (lastIndexMap n) (restrictObjectsDropLast (n + 1))
      (splitFirstDropLast (n + 1)).hom (joinFirstDropLast (n + 1))

/-- The natural map at the first stage is the counit restricted. -/
theorem lastIndexMap_zero :
    lastIndexMap.{u} 0 = Functor.whiskerRight (underlyingSegalCounit 2) (dropLast 1) :=
  rfl

/-- The natural map one stage up is the step. -/
theorem lastIndexMap_succ (n : ℕ) :
    lastIndexMap.{u} (n + 1) = commutationStep (lastIndexMap n) (restrictObjectsDropLast (n + 1))
      (splitFirstDropLast (n + 1)).hom (joinFirstDropLast (n + 1)) :=
  rfl

/-- Putting the simplicial index in front turns a composite of three maps that are weak
homotopy equivalences at a level into one. -/
theorem isWeakEquivalence_joinFirst_map_comp {n : ℕ}
    {S S₁ S₂ S₃ : SimplicialObject (NUpleSimplicialSpace.{u} n)} (f : S ⟶ S₁) (g : S₁ ⟶ S₂)
    (h : S₂ ⟶ S₃) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (hf : IsWeakEquivalence ((f.app (op (k.unop 0))).app (op fun j => k.unop j.succ)))
    (hg : IsWeakEquivalence ((g.app (op (k.unop 0))).app (op fun j => k.unop j.succ)))
    (hh : IsWeakEquivalence ((h.app (op (k.unop 0))).app (op fun j => k.unop j.succ))) :
    IsWeakEquivalence (((joinFirst n).map (f ≫ g ≫ h)).app k) :=
  hf.comp (hg.comp hh)

/-- The step is a levelwise weak homotopy equivalence when its parts are. -/
theorem isWeakEquivalence_commutationStep {n : ℕ} {A B : Type*} [Category A] [Category B]
    {T : B ⥤ NUpleSimplicialSpace.{u} n} {T₁ : A ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {U : B ⥤ B} {U' : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n}
    {S : A ⥤ SimplicialObject B}
    {S' : NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)}
    {R : SimplicialObject B ⥤ SimplicialObject B}
    {R' : SimplicialObject (NUpleSimplicialSpace.{u} n) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} n)}
    {J : SimplicialObject B ⥤ A} (τ : U ⋙ T ⟶ T ⋙ U')
    (ρ : R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶
      (Functor.whiskeringRight _ _ _).obj T ⋙ R')
    (σ : S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶ T₁ ⋙ S')
    (ζ : J ⋙ T₁ ⟶ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⋙ joinFirst n) (X : A)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (hζ : IsWeakEquivalence ((ζ.app
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U).obj (R.obj (S.obj X)))).app k))
    (hτ : IsWeakEquivalence ((τ.app ((R.obj (S.obj X)).obj (op (k.unop 0)))).app
      (op fun j => k.unop j.succ)))
    (hρ : IsWeakEquivalence ((U'.map ((ρ.app (S.obj X)).app (op (k.unop 0)))).app
      (op fun j => k.unop j.succ)))
    (hσ : IsWeakEquivalence ((U'.map ((R'.map (σ.app X)).app (op (k.unop 0)))).app
      (op fun j => k.unop j.succ))) :
    IsWeakEquivalence (((commutationStep τ ρ σ ζ).app X).app k) := by
  rw [commutationStep_app, NatTrans.comp_app]
  exact IsWeakEquivalence.comp hζ (isWeakEquivalence_joinFirst_map_comp _ _ _ k hτ hρ hσ)

/-- The map that identifies the lowest levels is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_restrictObjectsDropLast {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)))
    (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((((restrictObjectsDropLast n).app S).app a).app k) := by
  have e : ∀ z, z = zeroIndex (n + 1) → IsIso (toZero z) := fun z hz => by
    subst hz
    rw [hom_zeroIndex_ext (toZero (zeroIndex (n + 1))) (𝟙 _)]
    infer_instance
  have := e _ (zeroLast_obj_zeroIndex n)
  show IsWeakEquivalence (restrictObjectsDropLastLevel S a k)
  unfold restrictObjectsDropLastLevel
  have k₀ : ∀ k', SSet.KanComplex
      ((vertexPower.obj a).obj ((((dropLastEach n).obj S).obj (op ⦋0⦌)).obj k')) := fun k' =>
    @kanComplex_vertexPower a _ (hS _ _)
  have k₁ : ∀ k', SSet.KanComplex ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k')) :=
    fun k' => @kanComplex_vertexPower a _ (hS _ _)
  exact @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso _) (isWeakEquivalence_id _) _ _
    (hS a _) (k₁ _) (k₁ _) (hS a _) (k₀ _) (k₀ _)

/-- The step, for a map given up to the names of its ends. -/
theorem isWeakEquivalence_of_eq_commutationStep {n : ℕ} {A B : Type*} [Category A] [Category B]
    {T : B ⥤ NUpleSimplicialSpace.{u} n} {T₁ : A ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {U : B ⥤ B} {U' : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n}
    {S : A ⥤ SimplicialObject B}
    {S' : NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)}
    {R : SimplicialObject B ⥤ SimplicialObject B}
    {R' : SimplicialObject (NUpleSimplicialSpace.{u} n) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} n)}
    {J : SimplicialObject B ⥤ A} (τ : U ⋙ T ⟶ T ⋙ U')
    (ρ : R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶
      (Functor.whiskeringRight _ _ _).obj T ⋙ R')
    (σ : S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⟶ T₁ ⋙ S')
    (ζ : J ⋙ T₁ ⟶ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj T ⋙ joinFirst n) (X : A)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    {F₁ : A ⥤ A} {F₂ : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {L : F₁ ⋙ T₁ ⟶ T₁ ⋙ F₂}
    (hF₁ : F₁ = S ⋙ R ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U ⋙ J)
    (hF₂ : F₂ = S' ⋙ R' ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U' ⋙ joinFirst n)
    (hL : L ≍ commutationStep τ ρ σ ζ)
    (hζ : IsWeakEquivalence ((ζ.app
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj U).obj (R.obj (S.obj X)))).app k))
    (hτ : IsWeakEquivalence ((τ.app ((R.obj (S.obj X)).obj (op (k.unop 0)))).app
      (op fun j => k.unop j.succ)))
    (hρ : IsWeakEquivalence ((U'.map ((ρ.app (S.obj X)).app (op (k.unop 0)))).app
      (op fun j => k.unop j.succ)))
    (hσ : IsWeakEquivalence ((U'.map ((R'.map (σ.app X)).app (op (k.unop 0)))).app
      (op fun j => k.unop j.succ))) :
    IsWeakEquivalence ((L.app X).app k) := by
  subst hF₁ hF₂
  cases hL
  exact isWeakEquivalence_commutationStep τ ρ σ ζ X k hζ hτ hρ hσ

/-- The levels of the split diagram are levels of the diagram. -/
theorem kanComplex_splitFirst_obj {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (a : SimplexCategoryᵒᵖ)
    (κ : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((splitFirst n).obj X).obj a).obj κ) :=
  hX (op ((consFunctor n).obj (a.unop, κ.unop)))

/-- One stage up from levelwise weak homotopy equivalences. -/
theorem isWeakEquivalence_lastIndexMap_succ (n : ℕ)
    (ih : ∀ (Z : NUpleSimplicialSpace.{u} (n + 1 + 1)), (∀ k, SSet.KanComplex (Z.obj k)) →
      ∀ k, IsWeakEquivalence (((lastIndexMap n).app Z).app k))
    (X : NUpleSimplicialSpace.{u} (n + 1 + 1 + 1)) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (k : (Fin (n + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((lastIndexMap (n + 1)).app X).app k) := by
  have hS : ∀ a κ, SSet.KanComplex ((((splitFirst (n + 1 + 1)).obj X).obj a).obj κ) :=
    kanComplex_splitFirst_obj X hX
  have h₂ := isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _
    (((restrictObjectsDropLast (n + 1)).app ((splitFirst (n + 1 + 1)).obj X)).app (op (k.unop 0)))
    (fun _ => kanComplex_restrictObjects_obj_obj _ hS _ _)
    (kanComplex_restrictObjects_obj_obj
      ((dropLastEach (n + 1)).obj ((splitFirst (n + 1 + 1)).obj X)) (fun a κ => hS a _) _)
    (isWeakEquivalence_restrictObjectsDropLast _ hS _) (op fun j => k.unop j.succ)
  have key := fun p q r e₁ e₂ e₃ e₄ => isWeakEquivalence_of_eq_commutationStep (lastIndexMap n)
    (restrictObjectsDropLast (n + 1)) (splitFirstDropLast (n + 1)).hom
    (joinFirstDropLast (n + 1)) X k (L := lastIndexMap (n + 1)) p q r e₁ e₂ e₃ e₄
  exact key (by rw [underlyingSegal]) (by rw [underlyingSegal]) (heq_of_eq (lastIndexMap_succ n))
    (isWeakEquivalence_joinFirstDropLast _ _)
    (by refine ih _ ?_ _; exact kanComplex_restrictObjects_obj_obj _ hS (op (k.unop 0)))
    h₂ (isWeakEquivalence_of_isIso _)

/-- The natural map to the underlying fold Segal space of the levels with last index `0` is a
levelwise weak homotopy equivalence when the levels are Kan complexes. -/
theorem isWeakEquivalence_lastIndexMap : ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 2)),
    (∀ k, SSet.KanComplex (X.obj k)) → ∀ k, IsWeakEquivalence (((lastIndexMap n).app X).app k) := by
  intro n
  induction n with
  | zero =>
    intro X hX k
    rw [lastIndexMap_zero]
    refine isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero X hX _ fun j => ?_
    fin_cases j
    rfl
  | succ n ih => exact fun X hX k => isWeakEquivalence_lastIndexMap_succ n ih X hX k

/-- Appending `⦋0⦌` one entry after another is appending `⦋0⦌`. -/
theorem zeroLast_eq : ∀ n, zeroLast n = appendZeroFunctor n 1
  | 0 => Functor.pi_ext _ _ fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [appendZeroFunctor_comp_eval_last]
      rfl
    | cast l => exact l.elim0
  | n + 1 => Functor.pi_ext _ _ fun i => by
    induction i using Fin.cases with
    | zero =>
      exact (appendZeroFunctor_comp_eval_castSucc (n + 1) 0).symm
    | succ i =>
      have h : Functor.pi' (fun l : Fin n =>
            Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) l.succ) ⋙ zeroLast n ⋙
          Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i =
          appendZeroFunctor (n + 1) 1 ⋙
            Pi.eval (fun _ : Fin (n + 2) => SimplexCategory) i.succ := by
        rw [zeroLast_eq n]
        induction i using Fin.lastCases with
        | last =>
          rw [appendZeroFunctor_comp_eval_last, Fin.succ_last, appendZeroFunctor_comp_eval_last]
          rfl
        | cast l =>
          rw [appendZeroFunctor_comp_eval_castSucc, Fin.succ_castSucc,
            appendZeroFunctor_comp_eval_castSucc]
          rfl
      exact h

/-- The cells of low degree do not see the last direction. -/
theorem cellIndexFunctor_comp_zeroLast {j n : ℕ} (hj : j < n) :
    cellIndexFunctor j n ⋙ zeroLast n = cellIndexFunctor j (n + 1) := by
  rw [zeroLast_eq]
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_last]
    simp only [cellIndexFunctor, Functor.pi'_eval, Fin.val_last]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rfl
  | cast i =>
    rw [Functor.assoc, appendZeroFunctor_comp_eval_castSucc]
    simp only [cellIndexFunctor, Functor.pi'_eval, Fin.val_castSucc]

/-- The cells of low degree of an uple space are those of its levels with last index `0`. -/
theorem cells_dropLast {j n : ℕ} (hj : j < n) (X : NUpleSimplicialSpace.{u} (n + 1)) :
    ((dropLast n).obj X).cells j = X.cells j :=
  congrArg (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) =>
      Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
    (cellIndexFunctor_comp_zeroLast hj)

/-- One discarded direction does not change the adjoints of the cells of low degree of the
underlying fold Segal space. -/
theorem admitsAdjointCells_underlyingSegal_dropLast_iff {N j : ℕ} (hj : j ≤ N)
    (X : NUpleSimplicialSpace.{u} (N + 2)) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    AdmitsAdjointCells (((underlyingSegal (N + 2)).obj X).cells j) ↔
      AdmitsAdjointCells (((underlyingSegal (N + 1)).obj ((dropLast (N + 1)).obj X)).cells j) := by
  rw [← cells_dropLast (Nat.lt_succ_of_le hj)]
  exact admitsAdjointCells_cells_iff j ((lastIndexMap N).app X)
    (fun _ => kanComplex_underlyingSegal_obj (N + 2) X hX _)
    (kanComplex_underlyingSegal_obj (N + 1) _ fun _ => hX _)
    (isWeakEquivalence_lastIndexMap N X hX)

/-- The truncation discarding no direction does nothing. -/
theorem truncation_zero (n : ℕ) :
    NUpleSimplicialSpace.truncation.{u} (n + 1) 0 = 𝟭 (NUpleSimplicialSpace.{u} (n + 1)) := by
  have e : appendZeroFunctor (n + 1) 0 = 𝟭 _ := Functor.pi_ext _ _ fun i =>
    appendZeroFunctor_comp_eval_castAdd (n + 1) 0 i
  exact (congrArg (fun F : (Fin (n + 1) → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) =>
    (Functor.whiskeringLeft _ _ SSet.{u}).obj F.op) e).trans rfl

/-- A truncation discarding one more direction discards the last one first. -/
theorem truncation_succ (n m : ℕ) :
    NUpleSimplicialSpace.truncation.{u} (n + 1) (m + 1) =
      dropLast (n + 1 + m) ⋙ NUpleSimplicialSpace.truncation (n + 1) m := by
  have e : appendZeroFunctor (n + 1) m ⋙ zeroLast (n + 1 + m) =
      appendZeroFunctor (n + 1) (m + 1) := by
    rw [zeroLast_eq]
    refine Functor.pi_ext _ _
      (Fin.addCases (m := n + 1) (n := m + 1) (fun i => ?_) fun i => ?_)
    · refine Eq.trans ?_ (appendZeroFunctor_comp_eval_castAdd (n + 1) (m + 1) i).symm
      have h₁ := appendZeroFunctor_comp_eval_castSucc (n + 1 + m) (Fin.castAdd m i)
      exact (Functor.assoc _ _ _).trans ((congrArg (appendZeroFunctor (n + 1) m ⋙ ·) h₁).trans
        (appendZeroFunctor_comp_eval_castAdd (n + 1) m i))
    · refine Eq.trans ?_ (appendZeroFunctor_comp_eval_natAdd (n + 1) (m + 1) i).symm
      induction i using Fin.lastCases with
      | last =>
        exact (Functor.assoc _ _ _).trans ((congrArg (appendZeroFunctor (n + 1) m ⋙ ·)
          (appendZeroFunctor_comp_eval_last (n + 1 + m))).trans rfl)
      | cast i =>
        exact (Functor.assoc _ _ _).trans ((congrArg (appendZeroFunctor (n + 1) m ⋙ ·)
          (appendZeroFunctor_comp_eval_castSucc (n + 1 + m) (Fin.natAdd (n + 1) i))).trans
            (appendZeroFunctor_comp_eval_natAdd (n + 1) m i))
  exact congrArg
    (fun F : (Fin (n + 1) → SimplexCategory) ⥤ (Fin (n + 1 + m + 1) → SimplexCategory) =>
      (Functor.whiskeringLeft _ _ SSet.{u}).obj F.op) e.symm

/-- The truncation decides the adjoints of the cells of low degree of the underlying fold Segal
space. -/
theorem admitsAdjointCells_underlyingSegal_truncation_iff {n j : ℕ} (hj : j ≤ n) :
    ∀ (m : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1 + m)), (∀ k, SSet.KanComplex (X.obj k)) →
      (AdmitsAdjointCells (((underlyingSegal (n + 1 + m)).obj X).cells j) ↔
        AdmitsAdjointCells
          (((underlyingSegal (n + 1)).obj
            ((NUpleSimplicialSpace.truncation (n + 1) m).obj X)).cells j))
  | 0, X, _ => by
    rw [truncation_zero]
    rfl
  | m + 1, X, hX => by
    rw [truncation_succ, Functor.comp_obj,
      ← admitsAdjointCells_underlyingSegal_truncation_iff hj m _ fun _ => hX _]
    have step : ∀ {p : ℕ}, 1 ≤ p → j + 1 ≤ p → ∀ (Z : NUpleSimplicialSpace.{u} (p + 1)),
        (∀ k, SSet.KanComplex (Z.obj k)) →
        (AdmitsAdjointCells (((underlyingSegal (p + 1)).obj Z).cells j) ↔
          AdmitsAdjointCells (((underlyingSegal p).obj ((dropLast p).obj Z)).cells j)) := by
      intro p hp hjp Z hZ
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hp
      exact admitsAdjointCells_underlyingSegal_dropLast_iff (Nat.le_of_succ_le_succ hjp) Z hZ
    exact step (p := n + 1 + m) (Nat.le_add_left 1 n |>.trans (Nat.le_add_right _ m))
      ((Nat.succ_le_succ hj).trans (Nat.le_add_right _ m)) X hX

end HigherCat.Bridge
