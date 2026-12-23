import Canon.HigherCat.MonoidalFunAction
import Mathlib.CategoryTheory.ShrinkYoneda
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Theories with values in a target of any universe

A small source `A`, such as the framed bordisms, has theories with values in a target `C` of any
universe: the functors out of the lift of `A`. This file shows that they all come from theories
with values in small targets: a map `j` from the lift of a small target `B` to `C` turns a theory
`Y` with values in `B` into the theory `theory j Y` with values in `C`, and every theory with
values in `C` is of this form (`exists_theory_eq`). If a simplicial group acts on `A`, then
`theory j (g • Y)` depends on `theory j Y` and `g` alone (`theory_smulApp_congr`).
-/

universe w

open CategoryTheory Simplicial MonoidalCategory Opposite

noncomputable section

namespace HigherCat.SmallTarget

variable {n : ℕ}

/-- A small `Γ`-object in the universe `w`, by Mathlib's lifting functor, level by level. -/
abbrev lift (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}

/-- The diagram `(⟨m⟩, l) ↦ A⟨m⟩_l × Θ(k)_l` out of which the cells of multi-index `k` of the
functors on `A` are the coherent transformations. -/
abbrev source (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
  Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{w} n).obj k.unop)

/-- A simplex of a standard simplex, moved between universes. -/
def simplexEquiv {a : SimplexCategory} {q : SimplexCategoryᵒᵖ} :
    (SSet.stdSimplex.obj a : SSet.{w}).obj q ≃ (SSet.stdSimplex.obj a : SSet.{0}).obj q :=
  SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The arguments of a theory on the lift of `A` are those of a theory on `A`. -/
def argEquiv {k : (Fin n → SimplexCategory)ᵒᵖ} {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ} :
    ((source (lift.{w} A) k).obj d ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b).obj q ≃
      ((source A k).obj d ⊗ SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b).obj q where
  toFun z := ((ULift.down.{w, 0} z.1.1, ULift.up.{0, 0} z.1.2.down), simplexEquiv z.2.1,
    simplexEquiv z.2.2)
  invFun z := ((ULift.up.{w, 0} z.1.1, ULift.up.{w, 0} z.1.2.down), simplexEquiv.symm z.2.1,
    simplexEquiv.symm z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The image of a simplex of a small target `B` under a map `j` from the lift of `B`. -/
def image (j : lift.{w} B ⟶ C) {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {q : SimplexCategoryᵒᵖ} (x : ((Functor.uncurry.obj B).obj d).obj q) :
    ((Functor.uncurry.obj C).obj d).obj q :=
  ((j.app d.1).app d.2).app q (ULift.up x)

theorem image_map (j : lift.{w} B ⟶ C) {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {q q' : SimplexCategoryᵒᵖ} (f : q ⟶ q') (x : ((Functor.uncurry.obj B).obj d).obj q) :
    image j (((Functor.uncurry.obj B).obj d).map f x) =
      ((Functor.uncurry.obj C).obj d).map f (image j x) :=
  NatTrans.naturality_apply ((j.app d.1).app d.2) f (ULift.up.{w, 0} x)

theorem image_map_app (j : lift.{w} B ⟶ C) {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    (f : d ⟶ d') {q : SimplexCategoryᵒᵖ} (x : ((Functor.uncurry.obj B).obj d).obj q) :
    image j (((Functor.uncurry.obj B).map f).app q x) =
      ((Functor.uncurry.obj C).map f).app q (image j x) :=
  ConcreteCategory.congr_hom (congr_app ((Functor.uncurry.map j).naturality f) q)
    (ULift.up.{w, 0} x)

variable {k : (Fin n → SimplexCategory)ᵒᵖ} {c : SimplexCategoryᵒᵖ}

/-- The theory on the lift of `A` with values in `C` that a theory `Y` with values in a small
target `B` and a map `j` from the lift of `B` to `C` give: the theory `z ↦ j (Y z)`. -/
def theory (j : lift.{w} B ⟶ C) (Y : ((symmMonoidalFun A B).obj k).obj c) :
    ((symmMonoidalFun (lift.{w} A) C).obj k).obj c :=
  ⟨fun m σ =>
    { app := fun q => ↾fun z => image j ((Y.1 m σ).app q (argEquiv z))
      naturality := fun q q' f => by
        ext z
        exact (congrArg (image j) (NatTrans.naturality_apply (Y.1 m σ) f (argEquiv z))).trans
          (image_map j f _) },
    fun l m θ σ => by
      ext q z
      exact (image_map_app j _ _).symm.trans (congrArg (image j)
        (ConcreteCategory.congr_hom (congr_app (Y.2 l m θ σ) q) (argEquiv z)))⟩

section Generated

variable (Z : ((symmMonoidalFun (lift.{w} A) C).obj k).obj c)

/-- The values of a theory and their images under the structure maps of the target. -/
def values : Subfunctor (Functor.uncurry.obj (Functor.uncurry.obj C)) where
  obj d := Set.range fun p : Σ (m : ℕ)
      (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m) (q : SimplexCategoryᵒᵖ)
      (_ : ((source A k).obj σ.left ⊗ Δ[m] ⊗ SSet.stdSimplex.obj c.unop).obj q), (σ.right, q) ⟶ d =>
    (Functor.uncurry.obj (Functor.uncurry.obj C)).map p.2.2.2.2
      ((Z.1 p.1 p.2.1).app p.2.2.1 (argEquiv.symm p.2.2.2.1))
  map := by
    rintro d e g _ ⟨⟨m, σ, q, a, f⟩, rfl⟩
    exact ⟨⟨m, σ, q, a, f ≫ g⟩, Functor.map_comp_apply _ f g _⟩

instance : FunctorToTypes.Small.{0} (values Z).toFunctor := fun _ => small_range _

/-- The small target of the values of a theory. -/
def target : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  Functor.curry.obj (Functor.curry.obj (FunctorToTypes.shrink.{0} (values Z).toFunctor))

/-- The inclusion of the values of a theory. -/
def inclusion :
    FunctorToTypes.shrink.{0} (values Z).toFunctor ⋙ uliftFunctor.{w, 0} ⟶
      Functor.uncurry.obj (Functor.uncurry.obj C) where
  app d := ↾fun y => ((equivShrink.{0} ((values Z).toFunctor.obj d)).symm y.down).1
  naturality _ e _ := by
    ext y
    exact congrArg Subtype.val ((equivShrink.{0} ((values Z).toFunctor.obj e)).symm_apply_apply _)

/-- The map from the lift of the small target of the values to the target. -/
def targetMap : lift.{w} (target Z) ⟶ C where
  app m :=
    { app := fun K =>
        { app := fun q => (inclusion Z).app ((m, K), q)
          naturality := fun q q' f => by
            refine ((inclusion Z).naturality (((𝟙 (m, K) : (m, K) ⟶ (m, K)), f) :
              ((m, K), q) ⟶ ((m, K), q'))).trans (congrArg ((inclusion Z).app ((m, K), q) ≫ ·) ?_)
            exact (congrArg (fun t => t.app q ≫ ((C.obj m).obj K).map f)
              ((Functor.uncurry.obj C).map_id (m, K))).trans (Category.id_comp _) }
      naturality := fun K K' g => by
        ext1 q
        refine ((inclusion Z).naturality ((((𝟙 m, g) : (m, K) ⟶ (m, K')), 𝟙 q) :
          ((m, K), q) ⟶ ((m, K'), q))).trans (congrArg ((inclusion Z).app ((m, K), q) ≫ ·) ?_)
        exact (congrArg (fun t => ((C.map (𝟙 m)).app K ≫ (C.obj m).map g).app q ≫ t)
          (((C.obj m).obj K').map_id q)).trans ((Category.comp_id _).trans
            (congrArg (fun t => (t.app K ≫ (C.obj m).map g).app q) (C.map_id m))) }
  naturality m m' h := by
    ext K : 2
    ext1 q
    refine ((inclusion Z).naturality ((((h, 𝟙 K) : (m, K) ⟶ (m', K)), 𝟙 q) :
      ((m, K), q) ⟶ ((m', K), q))).trans (congrArg ((inclusion Z).app ((m, K), q) ≫ ·) ?_)
    exact (congrArg (fun t => ((C.map h).app K ≫ (C.obj m').map (𝟙 K)).app q ≫ t)
      (((C.obj m').obj K).map_id q)).trans ((Category.comp_id _).trans
        (congrArg (fun t => ((C.map h).app K ≫ t).app q) ((C.obj m').map_id K)))

/-- The inclusion of the values is injective. -/
theorem image_injective {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {q : SimplexCategoryᵒᵖ}
    {x y : ((Functor.uncurry.obj (target Z)).obj d).obj q}
    (h : image (targetMap Z) x = image (targetMap Z) y) : x = y :=
  (equivShrink.{0} ((values Z).toFunctor.obj (d, q))).symm.injective (Subtype.ext h)

/-- The value of a theory at one argument, in the small target of its values. -/
def value {m : ℕ} (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m)
    {q : SimplexCategoryᵒᵖ}
    (a : ((source A k).obj σ.left ⊗ Δ[m] ⊗ SSet.stdSimplex.obj c.unop).obj q) :
    ((Functor.uncurry.obj (target Z)).obj σ.right).obj q :=
  equivShrink.{0} ((values Z).toFunctor.obj (σ.right, q))
    ⟨(Z.1 m σ).app q (argEquiv.symm a), ⟨m, σ, q, a, 𝟙 _⟩, Functor.map_id_apply _ _ _⟩

/-- The value in the small target goes to the value of the theory. -/
theorem image_value {m : ℕ} (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m)
    {q : SimplexCategoryᵒᵖ}
    (a : ((source A k).obj σ.left ⊗ Δ[m] ⊗ SSet.stdSimplex.obj c.unop).obj q) :
    image (targetMap Z) (value Z σ a) = (Z.1 m σ).app q (argEquiv.symm a) :=
  congrArg Subtype.val ((equivShrink.{0} ((values Z).toFunctor.obj (σ.right, q))).symm_apply_apply _)

/-- The theory with values in the small target of its values. -/
def smallTheory : ((symmMonoidalFun A (target Z)).obj k).obj c :=
  ⟨fun m σ =>
    { app := fun q => ↾value Z σ
      naturality := fun q q' f => by
        ext a
        refine image_injective Z ((image_value Z σ _).trans ?_)
        refine (NatTrans.naturality_apply (Z.1 m σ) f (argEquiv.symm a)).trans ?_
        exact (congrArg (((Functor.uncurry.obj C).obj σ.right).map f)
          (image_value Z σ a).symm).trans (image_map _ f _).symm },
    fun l m θ σ => by
      ext q a
      refine image_injective Z ((image_map_app (targetMap Z) _ (value Z _ _)).trans ?_)
      refine (congrArg (((Functor.uncurry.obj C).map
        (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l)))))).app q)
          (image_value Z _ _)).trans ?_
      exact (ConcreteCategory.congr_hom (congr_app (Z.2 l m θ σ) q) (argEquiv.symm a)).trans
        (image_value Z σ (a.1, SSet.stdSimplex.map θ |>.app q a.2.1, a.2.2)).symm⟩

/-- Every theory with values in a target of any universe comes from one with values in a small
target. -/
theorem exists_theory_eq :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : lift.{w} B ⟶ C)
      (Y : ((symmMonoidalFun A B).obj k).obj c), theory j Y = Z := by
  refine ⟨target Z, targetMap Z, smallTheory Z, Subtype.ext ?_⟩
  funext m σ
  ext q z
  exact image_value Z σ (argEquiv z)

end Generated

/-- A simplicial group that acts on `A` moves theories with values in small targets that give the
same theory with values in `C` to such theories again. -/
theorem theory_smulApp_congr (G : SSet.{0}) [GrpObj G]
    [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
    [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G ((A.obj m).map g)]
    [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G ((A.map f).app k)]
    {B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {j : lift.{w} B ⟶ C} {j' : lift.{w} B' ⟶ C}
    {Y : ((symmMonoidalFun A B).obj k).obj c} {Y' : ((symmMonoidalFun A B').obj k).obj c}
    (h : theory j Y = theory j' Y') (g : G.obj c) :
    theory j (smulApp G _ g Y) = theory j' (smulApp G _ g Y') := by
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext q z
  let _ : ModObj G ((source A k).obj σ.left) :=
    tensorLeftModObj G ((A.obj σ.left.1).obj σ.left.2) _
  exact congrArg (fun T => (T.1 m σ).app q (argEquiv.symm ((actionTwist G
    ((source A k).obj σ.left) Δ[m] (SSet.yonedaEquiv.symm g)).app q (argEquiv z)))) h

/-- The value of a theory at an object goes to the value of its image at the lifted object. -/
theorem evalObj_theory (j : lift.{w} B ⟶ C) (p : (A.obj (1 : ℕ)).Obj)
    (Y : (symmMonoidalFun A B).core.obj c) :
    (symmMonoidalFun.evalObj C (A := lift.{w} A) (ULift.up p)).app c (theory j Y) =
      ((j.app (1 : ℕ)).app (op (zeroIndex n))).app c
        (ULift.up ((symmMonoidalFun.evalObj B p).app c Y)) :=
  rfl

end HigherCat.SmallTarget
