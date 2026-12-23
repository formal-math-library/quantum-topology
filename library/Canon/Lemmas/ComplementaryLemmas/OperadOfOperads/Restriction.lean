import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.Lemmas.Checks.InfinityCat.NaturalMarking
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration

/-!
# Multilinear maps of ∞-operads on underlying ∞-categories

A multilinear map from the ∞-operads `X i` to the ∞-operad `Y` lies over a smash product functor,
which sends the pointed sets `⟨1⟩` to `⟨1⟩`.  So it restricts to a functor from the product of the
underlying ∞-categories of the `X i` to that of `Y`.

## Main definitions

* `ComplementaryLemmas.UnderlyingCategory.category O`: the underlying ∞-category of an ∞-operad.
* `ComplementaryLemmas.UnderlyingCategory.restriction X Y`: the map from the space of multilinear maps to
  the space of functors out of the product of the underlying ∞-categories.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory Simplicial Opposite SSet InfinityCat
open SSet.InfinityOperad SSet.InfinityOperad.Aux FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas.UnderlyingCategory

attribute [local instance 2000] Classical.decEq

/-! ### Smash product functors at the pointed set `⟨1⟩` -/

/-- A pointed set isomorphic to `⟨1⟩` is `⟨1⟩`. -/
theorem eq_one_of_iso {a : FinPointed} (e : a ≅ FinPointed.of 1) : a = FinPointed.of 1 := by
  have h := Fintype.card_congr (α := Option (Fin a)) (β := Option (Fin 1))
    { toFun := e.hom.hom.toFun
      invFun := e.inv.hom.toFun
      left_inv := fun x => congrArg (fun f : a ⟶ a => f.hom.toFun x) e.hom_inv_id
      right_inv := fun x => congrArg
        (fun f : FinPointed.of 1 ⟶ FinPointed.of 1 => f.hom.toFun x) e.inv_hom_id }
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.succ_injective h

/-- Between pointed sets that are `⟨1⟩` there is only one isomorphism. -/
theorem hom_eq_of_one {a b : FinPointed} (ha : a = FinPointed.of 1) (hb : b = FinPointed.of 1)
    (f g : a ⟶ b) [IsIso f] [IsIso g] : f = g := by
  subst ha hb
  have key : ∀ (f : FinPointed.of 1 ⟶ FinPointed.of 1) [IsIso f],
      f.hom.toFun (some (0 : Fin 1)) = some (0 : Fin 1) := by
    intro f _
    obtain ⟨x, hx, -⟩ := FinPointed.inert_of_isIso f (0 : Fin 1)
    rcases x with _ | i
    · exact absurd (f.hom.map_point.symm.trans hx) (by simp)
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      exact hx
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  rcases x with _ | i
  · exact f.hom.map_point.trans g.hom.map_point.symm
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact (key f).trans (key g).symm

/-- Smash product functors take the family of pointed sets `⟨1⟩` to `⟨1⟩`. -/
theorem smashEvaluation_one {C : Type*} [Category C] {I : Type}
    (F : C ⥤ FinPointed.SmashProductFunctors I) :
    F.prod' (Functor.pi' fun _ : I => (Functor.const C).obj (FinPointed.of 1)) ⋙
        FinPointed.smashEvaluation =
      (Functor.const C).obj (FinPointed.of 1) := by
  have h : ∀ c, (F.prod' (Functor.pi' fun _ : I => (Functor.const C).obj (FinPointed.of 1)) ⋙
      FinPointed.smashEvaluation).obj c = FinPointed.of 1 := fun c =>
    eq_one_of_iso (F.obj c).of.property.1.some
  refine CategoryTheory.Functor.ext h fun a b f => ?_
  have h₁ : IsIso ((F.prod' (Functor.pi' fun _ : I =>
      (Functor.const C).obj (FinPointed.of 1))).map f) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (F.map f)), inferInstanceAs (IsIso (𝟙 _))⟩
  have h₂ : IsIso (((Functor.const C).obj (FinPointed.of 1)).map f) :=
    inferInstanceAs (IsIso (𝟙 _))
  rw [Functor.comp_map]
  exact hom_eq_of_one (h a) (h b) _ _

/-! ### Restriction to the underlying ∞-categories -/

/-- The underlying ∞-category of an ∞-operad, its fibre over `⟨1⟩`. -/
def category (O : InfinityOperad.{u}) : CatObj.{u} :=
  (⟨underlyingCategory O.proj,
    quasicategory_underlying_of_innerFibrations O.isInfinityOperad.1⟩ : QCat.{u})

variable {I : Type}

/-- The product of the underlying ∞-categories of a family of ∞-operads. -/
abbrev categories (X : I → InfinityOperad.{u}) : SSet.{u} :=
  piSSet fun i => (category (X i)).carrier

/-- The inclusion of the product of the underlying ∞-categories in the product of the
∞-operads. -/
def inclusion (X : I → InfinityOperad.{u}) : categories X ⟶ ∏ᶜ fun i => (X i).toSSet :=
  Pi.lift fun i => piSSetProj (X := fun i => (category (X i)).carrier) i ≫ underlyingι (X i).proj

/-- The members of a family of objects of the underlying ∞-categories. -/
theorem π_app_inclusion (X : I → InfinityOperad.{u}) (i : I) {c : SimplexCategoryᵒᵖ}
    (x : (categories X).obj c) :
    (Pi.π (fun i => (X i).toSSet) i).app c ((inclusion X).app c x) =
      (underlyingι (X i).proj).app c (x i) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun i =>
    piSSetProj (X := fun i => (category (X i)).carrier) i ≫ underlyingι (X i).proj) i) c) x

/-- A multilinear map sends families of objects of the underlying ∞-categories to objects over
`⟨1⟩`. -/
theorem inclusion_hom_proj {X : I → InfinityOperad.{u}} {Y : InfinityOperad.{u}}
    {m : SimplexCategory} (d : MulSimplex X Y m) :
    ((inclusion X ▷ SSet.stdSimplex.obj m) ≫ d.hom) ≫ Y.proj = const (finStarVertex 1) := by
  ext c ⟨x, α⟩
  refine (d.comm_app ((inclusion X).app c x) α).trans (ULift.ext _ _ ?_)
  refine Eq.trans ?_ (smashEvaluation_one
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙ d.fn))
  refine congrArg (fun P => (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙
    d.fn).prod' (Functor.pi' P)) ⋙ FinPointed.smashEvaluation) (funext fun i => ?_)
  rw [π_app_inclusion]
  exact congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app (underlyingι_comp_eq (X i).proj) c) (x i))

variable {X : I → InfinityOperad.{u}} {Y : InfinityOperad.{u}} {m : SimplexCategory}

/-- A family of multilinear maps, restricted to the underlying ∞-categories. -/
def functorsOf (d : MulSimplex X Y m) :
    categories X ⊗ SSet.stdSimplex.obj m ⟶ (category Y).carrier :=
  pullback.lift ((inclusion X ▷ SSet.stdSimplex.obj m) ≫ d.hom)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [inclusion_hom_proj, comp_const])

/-- The values of a restricted family of multilinear maps. -/
theorem underlyingι_app_functorsOf (d : MulSimplex X Y m) {c : SimplexCategoryᵒᵖ}
    (x : (categories X).obj c) (α : (SSet.stdSimplex.obj m : SSet.{u}).obj c) :
    (underlyingι Y.proj).app c ((functorsOf d).app c (x, α)) =
      d.hom.app c ((inclusion X).app c x, α) := by
  have h : functorsOf d ≫ underlyingι Y.proj = (inclusion X ▷ SSet.stdSimplex.obj m) ≫ d.hom :=
    pullback.lift_fst _ _ _
  exact congrArg (fun φ : categories X ⊗ SSet.stdSimplex.obj m ⟶ Y.toSSet =>
    φ.app c (show (categories X ⊗ SSet.stdSimplex.obj m : SSet.{u}).obj c from (x, α))) h

/-- An invertible edge of the underlying ∞-category is an inert edge of the ∞-operad. -/
theorem isInertOver_of_isInvertibleEdge (O : InfinityOperad.{u}) {x y : (category O).carrier _⦋0⦌}
    {e : Edge x y} (he : InfinityCat.IsInvertibleEdge e) :
    IsInertOver O.proj ((underlyingι O.proj).app _ e.edge) := by
  have : Quasicategory finPointedNerve.{u} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (innerFibrations.id_mem _)
  have : Quasicategory O.toSSet :=
    quasicategory_of_innerFibrations_finPointedNerve O.proj O.isInfinityOperad.1
  refine ⟨?_, (LocalizationFibre.isCocartesianEdge_iff _ _).2
    (isCoCartesianEdge_of_isInvertibleEdge ⟨O.isInfinityOperad.1⟩
      (e.map (underlyingι O.proj)) ((isInvertibleEdge_iff_edge _).1 (he.map _)))⟩
  refine (congrArg (fun g : finPointedNerve.{u} _⦋1⦌ => FinPointed.inert g.down.hom)
    (LocalizationFibre.app_underlyingι O.proj e.edge)).mpr ?_
  exact fun j => ⟨some j, rfl, fun _ h => h⟩

/-- A restricted family of multilinear maps consists of equivalent functors. -/
theorem simplexEquiv_functorsOf_mem_core (d : MulSimplex X Y m) :
    Checks.NaturalMarking.simplexEquiv m (functorsOf d) ∈
      (core (sHom (categories X) (category Y).carrier)).obj (op m) := by
  refine (Checks.NaturalMarking.simplexEquiv_mem_core_iff _).2 fun e he => ?_
  have : Quasicategory (underlyingCategory Y.proj) :=
    quasicategory_underlying_of_innerFibrations Y.isInfinityOperad.1
  refine (isInvertibleEdge_iff_edge _).2
    (LocalizationFibre.isInvertibleEdge_of_isCocartesianEdge_underlyingι Y.isInfinityOperad.1 ?_)
  refine (congrArg (IsCocartesianEdge Y.proj) (underlyingι_app_functorsOf d e.1 e.2)).mpr
    (d.inert _ _ fun i => ?_).2
  rw [π_app_inclusion]
  exact isInertOver_of_isInvertibleEdge (X i)
    (he.map (piSSetProj (X := fun i => (category (X i)).carrier) i))

/-- Restriction of a family of multilinear maps along a map of simplices. -/
theorem functorsOf_pull (d : MulSimplex X Y m) {k : SimplexCategory} (f : k ⟶ m) :
    functorsOf (d.pull f) = categories X ◁ SSet.stdSimplex.map f ≫ functorsOf d := by
  ext ⟨⟨n⟩⟩ ⟨x, α⟩
  exact underlyingι_app_injective (p := Y.proj) ((underlyingι_app_functorsOf (d.pull f) x α).trans
    (underlyingι_app_functorsOf d x ((SSet.stdSimplex.map f).app _ α)).symm)

variable (X Y) in
/-- The map from the space of multilinear maps of ∞-operads to the space of functors out of the
product of the underlying ∞-categories. -/
def restriction : (multimorphismSpace X Y : SSet.{u}) ⟶
    (core (sHom (categories X) (category Y).carrier) : SSet.{u}) where
  app c := ↾fun s => ⟨Checks.NaturalMarking.simplexEquiv c.unop
    (functorsOf (MulSimplex.ofSimplex (m := c.unop) s)), simplexEquiv_functorsOf_mem_core _⟩
  naturality c c' f := by
    ext s
    refine Subtype.ext ?_
    refine Eq.trans ?_ (Checks.NaturalMarking.map_simplexEquiv f.unop _).symm
    refine congrArg (Checks.NaturalMarking.simplexEquiv c'.unop) (Eq.trans ?_ (functorsOf_pull _ _))
    exact congrArg functorsOf (MulSimplex.ofSimplex_map s f)

/-- The values of the functors that a family of multilinear maps restricts to. -/
theorem underlyingι_app_evalSimplex {d c : SimplexCategoryᵒᵖ}
    (s : (multimorphismSpace X Y : SSet.{u}).obj d) (f : d ⟶ c) (x : (categories X).obj c) :
    (underlyingι Y.proj).app c (CatFamily.evalSimplex ((restriction X Y).app d s).1 c f x) =
      (MulSimplex.ofSimplex (m := d.unop) s).hom.app c
        ((inclusion X).app c x, SSet.stdSimplex.objEquiv.symm f.unop) := by
  refine Eq.trans (congrArg _ ?_) (underlyingι_app_functorsOf _ _ _)
  exact congrArg (fun α => (functorsOf (MulSimplex.ofSimplex (m := d.unop) s)).app c
    (show (categories X ⊗ SSet.stdSimplex.obj d.unop : SSet.{u}).obj c from (x, α)))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id f.unop))

end ComplementaryLemmas.UnderlyingCategory
