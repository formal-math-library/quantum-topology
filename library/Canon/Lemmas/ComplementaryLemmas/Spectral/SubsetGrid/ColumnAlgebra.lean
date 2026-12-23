import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.Presentation
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Commutative algebras in a category over pairs of finite pointed sets

Let `D` be a category over the finite pointed sets in two directions. A commutative algebra in the
column `n` is a functor from the finite pointed sets to `D` over `{n}` that sends inert maps to
coCartesian ones. These algebras are the objects of a category over the finite pointed sets, and
its nerve is `commAlgebraFamily`.

## Main definitions

* `ComplementaryLemmas.ColumnAlgebra`: the category of these algebras.
* `ComplementaryLemmas.ColumnAlgebra.toFamily`: the isomorphism from its nerve to `commAlgebraFamily`.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits MonoidalClosed
open CartesianMonoidalCategory InfinityCat.FunctorNerve
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

variable {D : Type 1} [Category.{0} D] (R : D ⥤ FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ)

/-- A commutative algebra of `D` in one column. -/
structure ColumnAlgebra where
  /-- The column. -/
  n : FinBasedSet.Skel
  /-- The functor. -/
  toFunctor : FinBasedSet.Skel ⥤ D
  isHomLift {l m : FinBasedSet.Skel} (f : l ⟶ m) : R.IsHomLift (f ×ₘ 𝟙 (op n)) (toFunctor.map f)
  isCocartesianEdge {l m : FinBasedSet.Skel} (f : l ⟶ m) (hf : FinBasedSet.IsInert f) :
    IsCocartesianEdge (overPairs R) (ComposableArrows.mk₁ (toFunctor.map f))

namespace ColumnAlgebra

variable {R}

/-- A map of commutative algebras over a based map of columns. -/
@[ext]
structure Hom (S T : ColumnAlgebra R) where
  /-- The map of columns. -/
  base : T.n ⟶ S.n
  /-- The natural transformation. -/
  nat : S.toFunctor ⟶ T.toFunctor
  isHomLift (m : FinBasedSet.Skel) : R.IsHomLift (𝟙 m ×ₘ base.op) (nat.app m)

instance : Category (ColumnAlgebra R) where
  Hom := Hom
  id S := ⟨𝟙 _, 𝟙 _, fun m => by
    have := S.isHomLift (𝟙 m)
    rwa [CategoryTheory.Functor.map_id] at this⟩
  comp f g := ⟨g.base ≫ f.base, f.nat ≫ g.nat, fun m => by
    have := f.isHomLift m
    have := g.isHomLift m
    have h := IsHomLift.comp R (𝟙 m ×ₘ f.base.op) (𝟙 m ×ₘ g.base.op) (f.nat.app m) (g.nat.app m)
    simpa using h⟩
  id_comp f := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

variable (R)

/-- The column of an algebra. -/
def proj : ColumnAlgebra R ⥤ FinBasedSet.Skelᵒᵖ where
  obj S := op S.n
  map f := f.base.op

/-- The functor of an algebra. -/
def incl : ColumnAlgebra R ⥤ FinBasedSet.Skel ⥤ D where
  obj S := S.toFunctor
  map f := f.nat

variable {R}

/-- A functor whose maps lie over those of `G` lies over `G`. -/
theorem comp_eq_of_isHomLift {J B : Type*} [Category* J] [Category* B] {P : D ⥤ B} (F : J ⥤ D)
    (G : J ⥤ B) (h : ∀ {i j : J} (f : i ⟶ j), P.IsHomLift (G.map f) (F.map f)) : F ⋙ P = G :=
  CategoryTheory.Functor.ext (fun i => have := h (𝟙 i)
    IsHomLift.domain_eq P (G.map (𝟙 i)) (F.map (𝟙 i))) fun _ _ f => have := h f
    IsHomLift.fac' P (G.map f) (F.map f)

/-- The values of a chain of algebras at a chain of finite pointed sets lie over the two chains. -/
theorem eval_comp {J : Type*} [Category* J] (a : J ⥤ FinBasedSet.Skel) (x : J ⥤ ColumnAlgebra R) :
    ((x ⋙ incl R).prod' a ⋙ Functor.uncurry.obj (𝟭 _)) ⋙ R = a.prod' (x ⋙ proj R) :=
  comp_eq_of_isHomLift _ _ fun {i j} f => by
    have h := @IsHomLift.comp _ _ _ _ R _ _ _ _ _ _ _ _ _ _ ((x.map f).isHomLift (a.obj i))
      ((x.obj j).isHomLift (a.map f))
    have e : (𝟙 (a.obj i) ×ₘ (x.map f).base.op) ≫ (a.map f ×ₘ 𝟙 (op (x.obj j).n)) =
      a.map f ×ₘ (x.map f).base.op := Prod.ext (Category.id_comp _) (Category.comp_id _)
    rwa [e] at h

variable (R)

/-- The chains of algebras, as simplices of sections. -/
def toSections : nerve (AsSmall.{1} (ColumnAlgebra R)) ⟶ sectionFamily (overPairs R) :=
  pullback.lift ({ app _ := ↾fun x => x ⋙ AsSmall.down ⋙ incl R } ≫
    ofFunctorNerve FinBasedSet.Skel D)
    (nerveMap (AsSmall.down ⋙ proj R ⋙ AsSmall.up.op)) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
        ofFunctorNerve, uncurry_curry, Category.comp_id]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
      obtain ⟨a, x⟩ := p
      exact congrArg (fun H : ComposableArrows (FinBasedSet.Skel × FinBasedSet.Skelᵒᵖ) _ =>
        ((H ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up : ComposableArrows (AsSmall.{1} _) _),
          H ⋙ CategoryTheory.Prod.snd _ _ ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} FinBasedSet.Skel).op))
        (eval_comp (a ⋙ AsSmall.down) (x ⋙ AsSmall.down)))

/-- The functors of the sections. -/
def functors : sectionFamily (overPairs R) ⟶ nerve (FinBasedSet.Skel ⥤ D) :=
  pullback.fst _ _ ≫ toFunctorNerve FinBasedSet.Skel D

/-- The columns of the sections. -/
def columns : sectionFamily (overPairs R) ⟶ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ :=
  pullback.snd _ _

/-- A section is the map of nerves of its functor. -/
theorem functors_ofFunctorNerve : functors R ≫
    ofFunctorNerve FinBasedSet.Skel D = pullback.fst _ _ := by
  rw [functors, Category.assoc, toFunctorNerve_ofFunctorNerve,
    Category.comp_id]

/-- The values of sections lie over their columns. -/
theorem functors_eval : (nerve (AsSmall.{1} FinBasedSet.Skel) ◁ functors R) ≫
    evalNerve FinBasedSet.Skel D ≫ overPairs R = _ ◁ columns R := by
  have h := congrArg uncurry (pullback.condition (f := (ihom (nerve (AsSmall.{1}
    FinBasedSet.Skel))).map (overPairs R)) (g := curry (𝟙 (nerve (AsSmall.{1}
    FinBasedSet.Skel) ⊗ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ))))
  rwa [uncurry_natural_right, uncurry_natural_left, uncurry_curry, Category.comp_id,
    ← functors_ofFunctorNerve, uncurry_natural_left, ofFunctorNerve,
    uncurry_curry, Category.assoc] at h

/-- A map of a functor over `G` lies over that of `G`. -/
theorem isHomLift_of_comp_eq {J B : Type*} [Category* J] [Category* B] {P : D ⥤ B} {F : J ⥤ D}
    {G : J ⥤ B} (h : F ⋙ P = G) {i j : J} (f : i ⟶ j) : P.IsHomLift (G.map f) (F.map f) := by
  subst h
  exact .map _

/-- The functors of a chain of sections. -/
abbrev functorChain {n : ℕ} (x : (sectionFamily (overPairs R)) _⦋n⦌) :
    Fin (n + 1) ⥤ FinBasedSet.Skel ⥤ D :=
  (functors R).app _ x

/-- The columns of a chain of sections. -/
abbrev columnChain {n : ℕ} (x : (sectionFamily (overPairs R)) _⦋n⦌) :
    Fin (n + 1) ⥤ FinBasedSet.Skelᵒᵖ :=
  show ComposableArrows _ n from (columns R).app _ x ⋙ AsSmall.down.op

/-- The values of a chain of sections lie over its columns. -/
theorem isHomLift_functorChain {n : ℕ} (x : (sectionFamily (overPairs R)) _⦋n⦌)
    {i j : Fin (n + 1)} (h : i ⟶ j) {l m : FinBasedSet.Skel} (f : l ⟶ m) :
    R.IsHomLift (f ×ₘ (columnChain R x).map h)
      (((functorChain R x).map h).app l ≫ ((functorChain R x).obj j).map f) := by
  let θ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i j (leOfHom h)
  let a : (nerve (AsSmall.{1} FinBasedSet.Skel)) _⦋1⦌ :=
    ComposableArrows.mk₁ (AsSmall.up.map f : AsSmall.up.obj l ⟶ AsSmall.up.obj m)
  have h1 : (overPairs R).app (op ⦋1⦌) ((evalNerve
      FinBasedSet.Skel D).app (op ⦋1⦌) (show (_ ⊗ _ : SSet) _⦋1⦌ from
        (a, (nerve (FinBasedSet.Skel ⥤ D)).map θ.op ((functors R).app _ x)))) =
      (a, (nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ).map θ.op ((columns R).app _ x)) := by
    have h := congrArg (fun g : nerve (AsSmall.{1} FinBasedSet.Skel) ⊗
      sectionFamily (overPairs R) ⟶ _ => g.app (op ⦋1⦌)
        (show (_ ⊗ _ : SSet) _⦋1⦌ from (a, (sectionFamily (overPairs R)).map θ.op x)))
          (functors_eval R)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h
  have h2 := congrArg (fun p : ComposableArrows (AsSmall.{1} FinBasedSet.Skel) 1 ×
    ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ 1 =>
      (p.1 ⋙ AsSmall.down).prod' (p.2 ⋙ AsSmall.down.op)) h1
  exact isHomLift_of_comp_eq (P := R) (F := ((evalNerve
    FinBasedSet.Skel D).app (op ⦋1⦌) (show (_ ⊗ _ : SSet) _⦋1⦌ from
      (a, (nerve (FinBasedSet.Skel ⥤ D)).map θ.op ((functors R).app _ x))) :
        ComposableArrows D 1)) h2 (homOfLE (Fin.zero_le 1))

/-- The map of simplicial sets that a functor gives, as a vertex of the maps. -/
theorem homOfVertex_ofFunctorNerve (y : (nerve (FinBasedSet.Skel ⥤ D)) _⦋0⦌) :
    homOfVertex ((ofFunctorNerve FinBasedSet.Skel D).app _ y) =
      mapOfFunctor (nerveEquiv y) := by
  refine (congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (simplexMap_ofFunctorNerve y)).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
  · rfl
  · refine heq_of_eq (Eq.trans ?_ (Category.id_comp _))
    exact congrArg (· ≫ _) (congrArg (fun g => NatTrans.app g _) (y.map_id 0))

/-- The value of a section at the edge of a based map. -/
theorem homOfVertex_app (v : (sectionFamily (overPairs R)) _⦋0⦌) {l m : FinBasedSet.Skel}
    (f : l ⟶ m) : (homOfVertex ((pullback.fst ((ihom _).map (overPairs R)) (curry (𝟙 _))).app _
      v)).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f : AsSmall.up.obj l ⟶
        AsSmall.up.obj m)) = ComposableArrows.mk₁ (((functorChain R v).obj 0).map f) := by
  rw [← functors_ofFunctorNerve, NatTrans.comp_app, comp_apply, homOfVertex_ofFunctorNerve]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chain of algebras of a chain of sections. -/
def ofSimplex {n : ℕ} (x : (sectionFamily (overPairs R)) _⦋n⦌)
    (hx : x ∈ (commAlgebraFamily (overPairs R)).obj (op ⦋n⦌)) : Fin (n + 1) ⥤ ColumnAlgebra R where
  obj i := ⟨((columnChain R x).obj i).unop, (functorChain R x).obj i, fun f => by
      have h := isHomLift_functorChain R x (𝟙 i) f
      rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at h, fun f hf => by
      have h := hx (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (ComposableArrows.mk₁ (AsSmall.up.map f)) hf
      rw [homOfVertex_app, functorChain, NatTrans.naturality_apply] at h
      exact h⟩
  map h := ⟨((columnChain R x).map h).unop, (functorChain R x).map h, fun m => by
      have h := isHomLift_functorChain R x h (𝟙 m)
      rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h⟩
  map_id i := Hom.ext (congrArg Quiver.Hom.unop ((columnChain R x).map_id i))
    ((functorChain R x).map_id i)
  map_comp f g := Hom.ext (congrArg Quiver.Hom.unop ((columnChain R x).map_comp f g))
    ((functorChain R x).map_comp f g)

/-- A simplex of sections is determined by its functors and columns. -/
theorem ext_of_functors {n : ℕ} {x y : (sectionFamily (overPairs R)) _⦋n⦌}
    (h : functorChain R x = functorChain R y) (h' : (columns R).app _ x = (columns R).app _ y) :
    x = y := by
  have key (z : (sectionFamily (overPairs R)) _⦋n⦌) := congrArg
    (fun g : sectionFamily (overPairs R) ⟶ _ => g.app _ z) (functors_ofFunctorNerve R)
  exact Types.ext_of_isPullback ((IsPullback.of_hasPullback ((ihom _).map (overPairs R))
    (curry (𝟙 _))).map ((evaluation _ (Type 1)).obj (op ⦋n⦌))) ((key x).symm.trans ((congrArg
      (fun z => (ofFunctorNerve FinBasedSet.Skel D).app _ z) h).trans
        (key y))) h'

/-- The functors of a chain of algebras. -/
theorem functorChain_toSections {n : ℕ} (x : (nerve (AsSmall.{1} (ColumnAlgebra R))) _⦋n⦌) :
    functorChain R ((toSections R).app _ x) = x ⋙ AsSmall.down ⋙ incl R := by
  have h : toSections R ≫ functors R = { app _ := ↾fun x => x ⋙ AsSmall.down ⋙ incl R } := by
    rw [toSections, functors, pullback.lift_fst_assoc, Category.assoc,
      ofFunctorNerve_toFunctorNerve, Category.comp_id]
  exact congrArg (fun g : nerve (AsSmall.{1} (ColumnAlgebra R)) ⟶ _ => g.app _ x) h

/-- The columns of a chain of algebras. -/
theorem columns_toSections {n : ℕ} (x : (nerve (AsSmall.{1} (ColumnAlgebra R))) _⦋n⦌) :
    (columns R).app _ ((toSections R).app _ x) = x ⋙ AsSmall.down ⋙ proj R ⋙ AsSmall.up.op :=
  congrArg (fun g : nerve (AsSmall.{1} (ColumnAlgebra R)) ⟶ _ => g.app _ x)
    (pullback.lift_snd _ _ _)

/-- The algebras send inert maps to coCartesian ones. -/
theorem range_toSections : Subcomplex.range (toSections R) ≤ commAlgebraFamily (overPairs R) := by
  rintro ⟨n⟩ _ ⟨x, rfl⟩ f e he
  obtain ⟨l, m, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := homOfVertex_app R ((toSections R).app _ ((nerve _).map f.op x)) (AsSmall.down.map g)
  rw [functorChain_toSections] at h
  rw [← NatTrans.naturality_apply]
  refine h.symm ▸ ?_
  exact ColumnAlgebra.isCocartesianEdge _ _ he

/-- The chains of algebras are the simplices of `commAlgebraFamily`. -/
def toFamily : nerve (AsSmall.{1} (ColumnAlgebra R)) ⟶ (commAlgebraFamily (overPairs R) : SSet) :=
  Subcomplex.lift (toSections R) (range_toSections R)

/-- An algebra is determined by its functor and its column. -/
theorem injective_obj : Function.Injective ((incl R).prod' (proj R)).obj := by
  rintro ⟨n, s, hs, hs'⟩ ⟨n', s', ht, ht'⟩ h
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain rfl : n = n' := congrArg (fun p => p.2.unop) h
  rfl

instance : ((incl R).prod' (proj R)).Faithful where
  map_injective h := Hom.ext (congrArg (fun p => p.2.unop) h) (congrArg Prod.fst h)

/-- A chain of algebras is determined by its sections. -/
theorem toSections_injective {n : ℕ} {x y : (nerve (AsSmall.{1} (ColumnAlgebra R))) _⦋n⦌}
    (h : (toSections R).app _ x = (toSections R).app _ y) : x = y := by
  have h1 : x ⋙ AsSmall.down ⋙ incl R = y ⋙ AsSmall.down ⋙ incl R := by
    rw [← functorChain_toSections, ← functorChain_toSections, h]
  have h2 : x ⋙ AsSmall.down ⋙ proj R ⋙ AsSmall.up.op =
      y ⋙ AsSmall.down ⋙ proj R ⋙ AsSmall.up.op := by
    rw [← columns_toSections, ← columns_toSections, h]
  have h3 : x ⋙ AsSmall.down ⋙ proj R = y ⋙ AsSmall.down ⋙ proj R :=
    congrArg (fun g : ComposableArrows (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ n => g ⋙ AsSmall.down.op) h2
  have h4 : (x ⋙ AsSmall.down) ⋙ (incl R).prod' (proj R) =
      (y ⋙ AsSmall.down) ⋙ (incl R).prod' (proj R) :=
    congrArg₂ Functor.prod' h1 h3
  have h5 : x ⋙ AsSmall.down = y ⋙ AsSmall.down :=
    InfinityCat.comp_injective_of_faithful _ (injective_obj R) h4
  exact congrArg (fun F : ComposableArrows (ColumnAlgebra R) n => F ⋙ AsSmall.up) h5

instance : IsIso (toFamily R) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((toFamily R).app d) := by
    induction d using Opposite.rec with | _ d => ?_
    induction d using SimplexCategory.rec with | _ n => ?_
    rw [isIso_iff_bijective]
    constructor
    · intro x y h
      exact toSections_injective R (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      exact ⟨ofSimplex R x hx ⋙ AsSmall.up, Subtype.ext (ext_of_functors R
        (functorChain_toSections R _) (columns_toSections R _))⟩
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism lies over the columns. -/
theorem toFamily_proj : toFamily R ≫ commAlgebraFamilyProj (overPairs R) =
    nerveMap (AsSmall.down ⋙ proj R ⋙ AsSmall.up.op) := by
  rw [toFamily, commAlgebraFamilyProj, ← Category.assoc, Subcomplex.lift_ι, toSections,
    pullback.lift_snd]

end ColumnAlgebra

end ComplementaryLemmas

end
