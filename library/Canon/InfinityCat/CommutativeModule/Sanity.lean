import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.LeftTensored.Sanity
import Canon.InfinityCat.PresentableTensor.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.Checks.InfinityCat.SelfModuleActions
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.ElementsModule
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.LaxModule
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.TrivialAction
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Tests for modules over a symmetric monoidal infinity-category

Every symmetric monoidal infinity-category is a module over itself, whose objects over `{1, …, n}`
are the families of `n + 1` objects and which acts by the tensor product.  Two objects act on an
object of a module in either order.  Over a presentable one the modules in presentable
infinity-categories are those whose action is an operation of the operad of presentable
infinity-categories.

A commutative monoid `G`, seen as a discrete symmetric monoidal infinity-category, is a module
over itself: an object over `{1, …, n}` is a family of `n + 1` elements, a point sent to the
marked one multiplies the last element.  An ordered commutative monoid, seen as a monoidal
poset, is a module over itself too; it is one in presentable infinity-categories when all least
upper bounds exist and the product preserves them, as for the extended natural numbers with
multiplication, while a monoid with two elements that is only discrete is not, nor are two truth
values with the trivial action of the one point.
-/

namespace InfinityCat

namespace CommutativeModuleSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions SymmetricMonoidalSanity

variable (G : Type u) [CommMonoid G]

/-- The functor of the module: a set with a marked point goes to the families indexed by its
points and the marked one. -/
abbrev actionFunctor : MarkedFin.{u} Unit ⥤ Type u :=
  MarkedFin.withMarked ⋙ monoidFunctor G

/-- The symmetric monoidal infinity-category of the monoid. -/
abbrev monoidProj : nerve (monoidFunctor G).Elements ⟶ NFin.{u} :=
  nerveMap (CategoryOfElements.π (monoidFunctor G))

/-- The map to the sets with a marked point. -/
abbrev actionBase : nerve (actionFunctor G).Elements ⟶ NMarked.{u} Unit :=
  nerveMap (CategoryOfElements.π (actionFunctor G))

/-- Forgetting the marked element, natural in the set. -/
abbrev forgetMap : actionFunctor G ⟶ MarkedFin.collapse ⋙ monoidFunctor G :=
  Functor.whiskerRight MarkedFin.forgetMarked (monoidFunctor G)

/-- Forget the marked element. -/
abbrev forgetLast : (actionFunctor G).Elements ⥤ (monoidFunctor G).Elements :=
  ElementsModule.toElements (forgetMap G)

/-- The map to the monoid: forget the marked element. -/
abbrev actionAlgebra :
    nerve (actionFunctor G).Elements ⟶ nerve (monoidFunctor G).Elements :=
  nerveMap (forgetLast G)

/-- The two maps lie over the same pointed sets. -/
theorem actionAlgebra_comp :
    actionAlgebra G ≫ monoidProj G = actionBase G ≫ NMarked.collapse :=
  rfl

/-- The value of forgetting the last element of a family. -/
theorem map_forgetMarked (n : ℕ) (a : Fin (n + 1) → G) (j : Fin n) :
    (monoidFunctor G).map (MarkedFin.forgetMarked.app (MarkedFin.of.{u} n)) a j =
      a j.castSucc := by
  change ∏ i with MarkedPos.forgetKept n i = some j, a i = a j.castSucc
  refine Finset.prod_eq_single_of_mem (j.castSucc : Fin (n + 1)) (Finset.mem_filter.2
    ⟨Finset.mem_univ _, Fin.lastCases_castSucc (motive := fun _ => Option (Fin n)) j⟩) ?_
  intro i hi hne
  have hi' := (Finset.mem_filter.1 hi).2
  induction i using Fin.lastCases with
  | last =>
    exact absurd ((Fin.lastCases_last (motive := fun _ => Option (Fin n))).symm.trans hi')
      (Option.some_ne_none j).symm
  | cast i =>
    exact absurd (congrArg Fin.castSucc (Option.some.inj
      ((Fin.lastCases_castSucc (motive := fun _ => Option (Fin n)) i).symm.trans hi'))) hne

/-- The value of forgetting all elements but the last. -/
theorem map_keepLast (n : ℕ) (a : Fin (n + 1) → G) :
    (actionFunctor G).map
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) a
      (0 : Fin 1) = a (Fin.last n) := by
  change ∏ i with MarkedPos.keepMap (fun _ : Fin n => (MarkedPos.base : MarkedPos Unit 0)) i =
    some (0 : Fin 1), a i = a (Fin.last n)
  rw [Finset.prod_eq_single_of_mem (Fin.last n)]
  · simp [MarkedPos.keepMap]
  · intro i hi hne
    induction i using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast i => simp [MarkedPos.keepMap, MarkedPos.keep] at hi

/-- A family of `n + 1` elements is a family of `n` and one more element. -/
theorem split_bijective (n : ℕ) : Function.Bijective
    fun a : (actionFunctor G).obj (MarkedFin.of n) =>
      ((monoidFunctor G).map (MarkedFin.forgetMarked.app (MarkedFin.of n)) a,
        (actionFunctor G).map
          (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) a) := by
  constructor
  · intro a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    funext i
    induction i using Fin.lastCases with
    | last =>
      exact (map_keepLast G n a).symm.trans
        ((congrFun h₂ (0 : Fin 1)).trans (map_keepLast G n b))
    | cast i =>
      exact (map_forgetMarked G n a i).symm.trans
        ((congrFun h₁ i).trans (map_forgetMarked G n b i))
  · rintro ⟨c, m⟩
    refine ⟨Fin.lastCases (m (0 : Fin 1)) c, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · exact (map_forgetMarked G n _ i).trans (Fin.lastCases_castSucc (motive := fun _ => G) i)
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (map_keepLast G n _).trans (Fin.lastCases_last (motive := fun _ => G))

/-- A commutative monoid is a module over itself. -/
theorem isCommutativeModule_monoid :
    IsCommutativeModule (monoidProj G) (actionBase G) (actionAlgebra G) where
  isSymmetricMonoidal := isSymmetricMonoidal_monoid G
  comp_eq := actionAlgebra_comp G
  isIsofibration := ElementsModule.isIsofibration_lift_toElements (forgetMap G)
  isCoCartesianFibration := isCoCartesianFibration_nerveMap_π (actionFunctor G)
  isCoCartesianEdge_map _ _ := isCoCartesianEdge_nerveMap_π (monoidFunctor G) _
  segal n :=
    ⟨_, isAssociatedFunctor_fibreElementsMap (actionFunctor G)
      (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0),
      @isEquivalence_of_isIso _ _ _ (ElementsModule.isIso_lift_fibres (forgetMap G) n _
        (Subcomplex.lift_ι _ _)
        (split_bijective G n))
        (@quasicategory_fibre _ _ (actionBase G)
          (isCoCartesianFibration_nerveMap_π (actionFunctor G)).1 _)⟩

/-! ### A monoid as a module over itself -/

/-- A module over itself lies over the same pointed sets through its two maps. -/
theorem selfModule_comp {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    selfModule.toAlgebra q ≫ q = selfModule.toBase q ≫ NMarked.collapse := by
  have h : NMarked.forgetMarkedArrow.{u} ≫ arrowEnd _ 1 = NMarked.collapse := by
    rw [NMarked.forgetMarkedArrow, curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    exact ι₁_nerveHomotopy MarkedFin.forgetMarked.{u}
  simp only [selfModule.toAlgebra, selfModule.arrow, selfModule.toBase, Category.assoc]
  rw [← map_arrowEnd, ← Category.assoc (coCartesianArrows q).ι, pullback.condition_assoc, h]

/-- The source of the edge of an object of a module over itself lies over the set with the
marked point kept. -/
theorem selfModule_source_comp {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    selfModule.arrow q ≫ arrowEnd V 0 ≫ q =
      selfModule.toBase q ≫ nerveMap MarkedFin.withMarked := by
  have h : NMarked.forgetMarkedArrow.{u} ≫ arrowEnd _ 0 = nerveMap MarkedFin.withMarked := by
    rw [NMarked.forgetMarkedArrow, curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    exact ι₀_nerveHomotopy MarkedFin.forgetMarked.{u}
  simp only [selfModule.arrow, selfModule.toBase, Category.assoc]
  rw [← map_arrowEnd, ← Category.assoc (coCartesianArrows q).ι, pullback.condition_assoc, h]
  rfl

/-- The family with the marked element last. -/
def keepAll : (actionFunctor G).Elements ⥤ (monoidFunctor G).Elements where
  obj x := ⟨MarkedFin.withMarked.obj x.1, x.2⟩
  map f := ⟨MarkedFin.withMarked.map f.1, f.2⟩
  map_id x := Subtype.ext (MarkedFin.withMarked.map_id x.1)
  map_comp f g := Subtype.ext (MarkedFin.withMarked.map_comp f.1 g.1)

/-- From the family to the family without the marked element. -/
def dropLast : keepAll G ⟶ forgetLast G where
  app x := ⟨MarkedFin.forgetMarked.app x.1, rfl⟩
  naturality _ _ f := Subtype.ext (MarkedFin.forgetMarked.naturality f.1)

/-- A simplex of the module of the monoid gives a simplex of edges of the monoid. -/
noncomputable abbrev dropLastArrow :
    nerve (actionFunctor G).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj
      (nerve (monoidFunctor G).Elements) :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy (dropLast G))

/-- Forgetting the marked element lies over forgetting the marked point. -/
theorem transformationFunctor_dropLast :
    transformationFunctor (dropLast G) ⋙ CategoryOfElements.π (monoidFunctor G) =
      (𝟭 (Fin 2)).prod (CategoryOfElements.π (actionFunctor G)) ⋙
        transformationFunctor MarkedFin.forgetMarked := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The edges of forgetting the marked element lie over the edges of forgetting the marked
point. -/
theorem dropLastArrow_map :
    dropLastArrow G ≫ (ihom (Δ[1] : SSet.{u})).map (monoidProj G) =
      actionBase G ≫ NMarked.forgetMarkedArrow := by
  refine ((MonoidalClosed.curry_natural_right _ _).symm.trans ?_).trans
    (MonoidalClosed.curry_natural_left _ _)
  refine congrArg MonoidalClosed.curry ?_
  ext n ⟨t, σ⟩
  exact congrArg (fun T => ((SimplexCategory.toCat.map
    (stdSimplex.objEquiv t)).toFunctor.prod' σ) ⋙ T) (transformationFunctor_dropLast G)

/-- The monoid's module, as the monoid over itself. -/
noncomputable abbrev toSelfModule :
    nerve (actionFunctor G).Elements ⟶ selfModule (monoidProj G) :=
  pullback.lift (Subcomplex.lift (dropLastArrow G)
      (range_le_fullSubcomplex _ fun _ => isCoCartesianEdge_nerveMap_π (monoidFunctor G) _))
    (actionBase G) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (dropLastArrow_map G)))

/-- The map to the monoid over itself lies over the sets with a marked point. -/
theorem toSelfModule_toBase :
    toSelfModule G ≫ selfModule.toBase (monoidProj G) = actionBase G :=
  pullback.lift_snd _ _ _

/-- The edge of an object is that of forgetting the marked element. -/
theorem toSelfModule_arrow :
    toSelfModule G ≫ selfModule.arrow (monoidProj G) = dropLastArrow G := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact Subcomplex.lift_ι _ _

/-- The source of the edge is the family with the marked element last. -/
theorem toSelfModule_source :
    toSelfModule G ≫ selfModule.arrow (monoidProj G) ≫ arrowEnd _ 0 = nerveMap (keepAll G) := by
  rw [reassoc_of% toSelfModule_arrow G, dropLastArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy (dropLast G)

/-- The target of the edge is the family without the marked element. -/
theorem toSelfModule_toAlgebra :
    toSelfModule G ≫ selfModule.toAlgebra (monoidProj G) = actionAlgebra G := by
  rw [selfModule.toAlgebra, reassoc_of% toSelfModule_arrow G, dropLastArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₁_nerveHomotopy (dropLast G)

/-- Two maps to a nerve of elements with the same image in the base that agree on the sources
of edges to all vertices are equal. -/
theorem hom_ext_elements {B : Type u} [Category.{0} B] (F : B ⥤ Type u) {K : SSet.{u}}
    {f g : K ⟶ nerve F.Elements}
    (h : f ≫ nerveMap (CategoryOfElements.π F) = g ≫ nerveMap (CategoryOfElements.π F))
    (h0 : ∀ k : K _⦋0⦌, ∃ e : K _⦋1⦌, K.δ 0 e = k ∧
      f.app _ (K.δ 1 e) = g.app _ (K.δ 1 e)) : f = g := by
  have hπ : ∀ {Δ} (x : K.obj Δ), (f.app Δ x : ComposableArrows F.Elements _) ⋙
      CategoryOfElements.π F = (g.app Δ x : ComposableArrows F.Elements _) ⋙
      CategoryOfElements.π F := fun {Δ} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x
  have hv : ∀ k : K _⦋0⦌, f.app _ k = g.app _ k := fun k => by
    obtain ⟨e, rfl, he⟩ := h0 k
    rw [δ_naturality_apply, δ_naturality_apply] at he
    refine (δ_naturality_apply f 0 e).trans ?_
    rw [elements_simplex_ext F (f.app _ e) (g.app _ e) (hπ e)
      (congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) he)]
    exact (δ_naturality_apply g 0 e).symm
  ext ⟨Δ⟩ x
  refine elements_simplex_ext F _ _ (hπ x) ?_
  have := hv (K.map (SimplexCategory.const ⦋0⦌ Δ 0).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  exact congrArg (fun s : ComposableArrows F.Elements 0 => s.obj 0) this

/-- A map to the edges of a nerve of elements is determined by its sources and its image in the
edges of the base. -/
theorem arrow_ext {B : Type u} [Category.{0} B] (F : B ⥤ Type u) {Y : SSet.{u}}
    {a b : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve F.Elements)}
    (h : a ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap (CategoryOfElements.π F)) =
      b ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap (CategoryOfElements.π F)))
    (h0 : a ≫ arrowEnd _ 0 = b ≫ arrowEnd _ 0) : a = b := by
  refine MonoidalClosed.uncurry_injective (hom_ext_elements F ?_ fun k => ?_)
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h]
  · obtain ⟨t, y⟩ := k
    refine ⟨(stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 2)
      (stdSimplex.obj₀Equiv t) (Fin.zero_le _)), Y.σ 0 y), Prod.ext ?_ ?_, ?_⟩
    · refine stdSimplex.obj₀Equiv.injective ?_
      rfl
    · exact Y.δ_comp_σ_self_apply (0 : Fin 1) y
    · rw [← lift_const_uncurry, ← lift_const_uncurry] at h0
      have := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) y
      have hk : ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), y) :
          (Δ[1] ⊗ Y : SSet.{u}) _⦋0⦌) = (Δ[1] ⊗ Y : SSet.{u}).δ 1
            (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 2)
              (stdSimplex.obj₀Equiv t) (Fin.zero_le _)), Y.σ 0 y) :=
        Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (Y.δ_comp_σ_succ_apply (0 : Fin 1) y).symm
      rw [← hk]
      exact this

/-- The module of the monoid is the monoid as a module over itself. -/
theorem isIso_toSelfModule : IsIso (toSelfModule G) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  rw [isIso_iff_bijective]
  have hb : ∀ x, (selfModule.toBase (monoidProj G)).app Δ ((toSelfModule G).app Δ x) =
      (actionBase G).app Δ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSelfModule_toBase G) Δ) x
  have hs : ∀ x, (selfModule.arrow (monoidProj G) ≫ arrowEnd _ 0).app Δ
      ((toSelfModule G).app Δ x) = (nerveMap (keepAll G)).app Δ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSelfModule_source G) Δ) x
  refine ⟨fun x x' h => ?_, fun z => ?_⟩
  · have h₁ : (actionBase G).app Δ x = (actionBase G).app Δ x' :=
      (hb x).symm.trans ((congrArg _ h).trans (hb x'))
    have h₂ := congrArg (fun s : ComposableArrows (monoidFunctor G).Elements _ => s.obj 0)
      ((hs x).symm.trans ((congrArg _ h).trans (hs x')))
    refine elements_simplex_ext _ _ _ h₁ (Sigma.ext ?_ (Sigma.mk.inj h₂).2)
    exact congrArg (fun s : ComposableArrows (MarkedFin.{u} Unit) _ => s.obj 0) h₁
  · let τ : ComposableArrows (MarkedFin.{u} Unit) Δ.unop.len :=
      (selfModule.toBase (monoidProj G)).app Δ z
    let v : ComposableArrows (monoidFunctor G).Elements Δ.unop.len :=
      (selfModule.arrow (monoidProj G) ≫ arrowEnd _ 0).app Δ z
    have hτ : v ⋙ CategoryOfElements.π _ = τ ⋙ MarkedFin.withMarked :=
      (ElementsModule.app_eq_of_comp (a := selfModule.arrow (monoidProj G) ≫ arrowEnd _ 0)
        (b := monoidProj G)
        (c := selfModule.toBase (monoidProj G)) (d := nerveMap MarkedFin.withMarked)
        ((Category.assoc _ _ _).trans (selfModule_source_comp (monoidProj G))) z :)
    obtain ⟨a, ha⟩ : ∃ a : (actionFunctor G).obj (τ.obj 0),
        (⟨MarkedFin.withMarked.obj (τ.obj 0), a⟩ : (monoidFunctor G).Elements) = v.obj 0 := by
      have e : (v.obj 0).1 = MarkedFin.withMarked.obj (τ.obj 0) := Functor.congr_obj hτ 0
      generalize v.obj 0 = w at e
      obtain ⟨c, b⟩ := w
      subst e
      exact ⟨b, rfl⟩
    let x : (nerve (actionFunctor G).Elements).obj Δ := liftElements (actionFunctor G) τ a
    refine ⟨x, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) (hb x)⟩
    have hmap : selfModule.arrow (monoidProj G) ≫ (ihom (Δ[1] : SSet.{u})).map (monoidProj G) =
        selfModule.toBase (monoidProj G) ≫ NMarked.forgetMarkedArrow :=
      (Category.assoc _ _ _).trans pullback.condition
    change (selfModule.arrow (monoidProj G)).app Δ ((toSelfModule G).app Δ x) =
      (selfModule.arrow (monoidProj G)).app Δ z
    refine yonedaEquiv.symm.injective (arrow_ext (monoidFunctor G) ?_ ?_)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      exact congrArg _ ((ElementsModule.app_eq_of_comp hmap _).trans
        ((congrArg _ (hb x)).trans (ElementsModule.app_eq_of_comp hmap z).symm))
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      refine congrArg _ ((hs x).trans (elements_simplex_ext _ _ _ hτ.symm ?_))
      refine Eq.trans ?_ ha
      refine congrArg (Sigma.mk (MarkedFin.withMarked.obj (τ.obj 0))) ?_
      change (actionFunctor G).map (τ.map _) a = a
      rw [show homOfLE (Fin.zero_le (0 : Fin (Δ.unop.len + 1))) = 𝟙 _ from rfl, τ.map_id,
        Functor.map_id_apply]

/-! ### Symmetric monoidal infinity-categories as modules over themselves -/

/-- **A symmetric monoidal infinity-category is a module over itself.** -/
theorem isCommutativeModule_selfModule {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) :
    IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q) :=
  FurtherNotions.isCommutativeModule_selfModule hq

/-- The objects over `{1, …, n}` are, by the source of the edge, the families of `n + 1` objects; in
particular those over the empty set are the objects of the underlying infinity-category. -/
theorem exists_isEquivalence_selfModule_sources {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) (n : ℕ) :
    ∃ S : (fibre (selfModule.toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt (n + 1)),
      IsEquivalence S ∧ S ≫ (fibre q (NFin.pt (n + 1))).ι =
        (fibre (selfModule.toBase q) (NMarked.pt n)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0 :=
  FurtherNotions.exists_isEquivalence_sources hq n

/-- A point sent to the marked one acts by the tensor product: `D` lets it act, `F` forgets it, `P`
is the acting object and `S` reads an object over the empty set as one of the underlying
infinity-category. -/
theorem areNaturallyEquivalent_selfModule_tensor (C : SymmetricMonoidalInfinityCategory.{u})
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T)
    {S : (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}) ⟶ underlying C.proj}
    (hS : S ≫ (underlying C.proj).ι =
      (fibre (selfModule.toBase C.proj) (NMarked.pt 0)).ι ≫ selfModule.arrow C.proj ≫
        arrowEnd C.total 0)
    {P : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj}
    (hP : P ≫ (underlying C.proj).ι =
      (fibre (selfModule.toBase C.proj) (NMarked.pt 1)).ι ≫ selfModule.toAlgebra C.proj)
    {F D : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
      fibre (selfModule.toBase C.proj) (NMarked.pt 0)}
    (hF : IsAssociatedFunctor (selfModule.toBase C.proj) (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor (selfModule.toBase C.proj) (nerve.edgeMk
      (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D) :
    AreNaturallyEquivalent (D ≫ S) (lift P (F ≫ S) ≫ T) :=
  FurtherNotions.areNaturallyEquivalent_tensor hT hS hP hF hD

/-- `T` is the *action* of a module: letting the one point of `{1}` act is, up to natural
equivalence, `T` of the acting object and of the object of the module. -/
def IsAction {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
      fibre s (NMarked.pt 0)) : Prop :=
  ∃ (P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q)
    (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)),
    P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r ∧
      IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F ∧
      IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D ∧
      AreNaturallyEquivalent D (lift P F ≫ T)

/-- **Every module has an action**: a functor of an object of the algebra and one of the module. -/
theorem exists_isAction {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
    {r : M ⟶ V} (h : IsCommutativeModule q s r) : ∃ T, IsAction q s r T := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  obtain ⟨F, hF, hE⟩ := h.segal 1
  obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
      IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hs _
  obtain ⟨-, -, K, hK, -⟩ := hE
  refine ⟨K ≫ D, fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt 1), F, D,
    Subcomplex.lift_ι _ _, hF, hD, ?_⟩
  have e := hK.comp_right D
  rwa [Category.id_comp, Category.assoc] at e

/-- `S` *reads* the objects of `q`, as a module over itself, as those of the underlying
infinity-category: an object is the source of its edge. -/
def IsReading {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (S : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q) : Prop :=
  S ≫ (underlying q).ι =
    (fibre (selfModule.toBase q) (NMarked.pt 0)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0

/-- **The action of a symmetric monoidal infinity-category on itself is its tensor product.** -/
theorem areNaturallyEquivalent_action_tensor (C : SymmetricMonoidalInfinityCategory.{u}) {T}
    (hT : C.IsTensorProduct T) {S} (hS : IsReading C.proj S) {A}
    (hA : IsAction C.proj (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj) A) :
    AreNaturallyEquivalent (A ≫ S) (_ ◁ S ≫ T) := by
  obtain ⟨P, F, D, hP, hF, hD, h⟩ := hA
  have hm := isCommutativeModule_selfModule C.isSymmetricMonoidal
  have : Quasicategory (underlying C.proj : SSet.{u}) := inferInstance
  obtain ⟨F', hF', -, hX, K, -, hK⟩ := hm.segal 1
  have : Quasicategory ((underlying C.proj : SSet.{u}) ⊗
    (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u})) := hX
  have hP' : P = fibreMapOver NMarked.collapse _ hm.comp_eq (NMarked.pt 1) :=
    (cancel_mono (underlying C.proj).ι).1 (hP.trans (Subcomplex.lift_ι _ _).symm)
  have e : AreNaturallyEquivalent (K ≫ lift P F) (𝟙 _) := by
    refine AreNaturallyEquivalent.trans (AreNaturallyEquivalent.comp_left ?_ K) hK
    rw [hP']
    exact .prod_lift (areNaturallyEquivalent_refl _)
      (IsAssociatedFunctor.areNaturallyEquivalent hm.isCoCartesianFibration rfl hF hF')
  have h₁ := ((h.comp_right S).symm.trans
    (areNaturallyEquivalent_selfModule_tensor C hT hS hP hF hD)).comp_left K
  have h₂ := e.comp_right (A ≫ S)
  have h₃ := e.comp_right (_ ◁ S ≫ T)
  simp only [Category.assoc, lift_whiskerLeft_assoc] at h₁ h₂ h₃
  exact h₂.symm.trans (h₁.trans h₃)

/-- Restricted along the cut functor it is the action of the underlying monoidal infinity-category
on itself from the left, with the same edges. -/
theorem exists_iso_selfTensored_selfModule {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) :
    ∃ e : (selfTensored (associativeMonoidal q) : SSet.{u}) ≅
        commutativeModuleRestriction (selfModule.toBase q),
      e.hom ≫ pullback.snd _ _ = selfTensored.toBase (associativeMonoidal q) ∧
        e.hom ≫ pullback.fst _ _ ≫ selfModule.arrow q =
          (selfTensored _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst q (NDelta.cut 1)) :=
  Checks.SelfModuleActions.exists_iso_selfTensored hq

/-- Restricted along the cut functor, the map to the algebra is the one of the action of a monoidal
infinity-category on itself from the left, which forgets the marked entry. -/
theorem exists_iso_selfTensored_toAlgebra {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) :
    ∃ e : (selfTensored (associativeMonoidal q) : SSet.{u}) ≅
        commutativeModuleRestriction (selfModule.toBase q),
      e.hom ≫ commutativeModuleRestrictionToMonoidal q (selfModule.toBase q)
          (selfModule.toAlgebra q) (selfModule_comp q) =
        selfTensored.toOperad (associativeMonoidal q) := by
  obtain ⟨e, he, he'⟩ := exists_iso_selfTensored_selfModule hq
  refine ⟨e, pullback.hom_ext ?_ ?_⟩
  · rw [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst,
      selfModule.toAlgebra, reassoc_of% he', map_arrowEnd, selfTensored.toOperad, Category.assoc]
  · rw [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd, he]
    rfl

/-- **Back to the source's fibre product.**  Taking the source of the edge is a trivial fibration
from `q`, as a module over itself, to the fibre product of `q` with the sets with a marked point,
in which the marked entry is kept. -/
theorem rlp_selfModule_toFibreProduct {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (selfModule.arrow q ≫ arrowEnd V 0) (selfModule.toBase q)
        ((Category.assoc _ _ _).trans (selfModule_source_comp q)) :
        selfModule q ⟶ pullback q (nerveMap MarkedFin.withMarked)) :=
  TransformationArrows.rlp_start (α := MarkedFin.forgetMarked) hq

/-- The start of the edge lies over the set with the marked point kept. -/
theorem selfModule_toAlgebra_zero_comp {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    selfModule.toAlgebra q 0 ≫ q = selfModule.toBase q ≫ nerveMap MarkedFin.withMarked :=
  (Category.assoc _ _ _).trans (selfModule_source_comp q)

/-- **The projection of the source's fibre product** is the start of the edge: with it, `q` as a
module over itself is, up to a trivial fibration, the fibre product of `q` with the sets with a
marked point. -/
theorem rlp_selfModule_toAlgebra_zero {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (selfModule.toAlgebra q 0) (selfModule.toBase q)
        (selfModule_toAlgebra_zero_comp q) :
        selfModule q ⟶ pullback q (nerveMap MarkedFin.withMarked)) :=
  rlp_selfModule_toFibreProduct hq

/-- Over the base change along the source of a natural transformation, a choice of coCartesian
edges over its components is a homotopy that starts at the projection. -/
theorem exists_section_homotopy {C D : Type u} [Category.{0} C] [Category.{0} D] {F F' : C ⥤ D}
    (α : F ⟶ F') {X : SSet.{u}} {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) :
    ∃ (σ : pullback p (nerveMap F) ⟶ TransformationArrows p α)
      (h : pullback p (nerveMap F) ⊗ Δ[1] ⟶ X),
      σ ≫ TransformationArrows.start p α = 𝟙 _ ∧ ι₀ ≫ h = pullback.fst _ _ ∧
      ι₁ ≫ h = σ ≫ TransformationArrows.arrow p α ≫ arrowEnd X 1 ∧
      h ≫ p = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy α ∧
      ∀ x, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations
    (TransformationArrows.rlp_start (α := α) hp)
  refine ⟨σ, σ ▷ Δ[1] ≫ TransformationArrows.homotopy p α, hσ, ?_, ?_, ?_, fun x => ?_⟩
  · have h := congrArg (· ≫ pullback.fst _ _) hσ
    rw [ι₀_comp_assoc, TransformationArrows.ι₀_homotopy]
    simpa only [Category.assoc, TransformationArrows.start, pullback.lift_fst,
      Category.id_comp] using h
  · rw [ι₁_comp_assoc, TransformationArrows.ι₁_homotopy]
  · have h := congrArg (· ≫ pullback.snd _ _) hσ
    simp only [Category.assoc, TransformationArrows.start, pullback.lift_snd,
      Category.id_comp] at h
    rw [Category.assoc, TransformationArrows.homotopy_comp, ← comp_whiskerRight_assoc, h]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact TransformationArrows.isCoCartesianEdge_homotopy p α _

/-- On the source's fibre product, the map to the algebra is what remains of the projection, which
keeps the marked entry, when that entry is forgotten: a natural family of coCartesian edges leads
from the one to the other. -/
theorem exists_fibreProduct_homotopy {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) :
    ∃ (σ : pullback q (nerveMap MarkedFin.withMarked.{u}) ⟶ selfModule q)
      (h : pullback q (nerveMap MarkedFin.withMarked.{u}) ⊗ Δ[1] ⟶ V),
      σ ≫ pullback.lift (selfModule.arrow q ≫ arrowEnd V 0) (selfModule.toBase q)
        ((Category.assoc _ _ _).trans (selfModule_source_comp q)) = 𝟙 _ ∧
      ι₀ ≫ h = pullback.fst _ _ ∧ ι₁ ≫ h = σ ≫ selfModule.toAlgebra q ∧
      h ≫ q = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) :=
  exists_section_homotopy MarkedFin.forgetMarked hq

/-! ### A pair of maps that is not a module -/

/-- The unit elements. -/
def unitFamily : MarkedFin.{u} Unit ⥤ (monoidFunctor G).Elements where
  obj x := ⟨MarkedFin.collapse.obj x, fun _ => (1 : G)⟩
  map f := ⟨MarkedFin.collapse.map f, funext fun j => by
    change ∏ i with MarkedFin.collapse.map f i = some j, (1 : G) = 1
    exact Finset.prod_const_one⟩
  map_id x := Subtype.ext (MarkedFin.collapse.map_id x)
  map_comp f g := Subtype.ext (MarkedFin.collapse.map_comp f g)

/-- If a monoid is not trivial, the units alone over the sets with a marked point are not a
module: an object over `{1}` is not determined by an element of the monoid and an object of
the module. -/
theorem not_isCommutativeModule_unitFamily [Nontrivial G] :
    ¬ IsCommutativeModule (monoidProj G) (𝟙 (NMarked.{u} Unit)) (nerveMap (unitFamily G)) := by
  intro h
  obtain ⟨F, -, -, -, K, -, hK⟩ := h.segal 1
  obtain ⟨v₀, hv₀⟩ :
      ∃ v : (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
      v.1 = NMarked.pt 0 :=
    ⟨⟨NMarked.pt 0, Subcomplex.mem_ofSimplex_obj _⟩, rfl⟩
  have key : ∀ c : (fibre (monoidProj G) (NFin.pt 1) : SSet.{u}) _⦋0⦌, c =
      (fibreMapOver NMarked.collapse (nerveMap (unitFamily G)) h.comp_eq (NMarked.pt 1)).app _
        (K.app _ (c, v₀)) := fun c =>
    ((hK.comp_right (fst _ _)).app_eq
      (δ_one_eq_δ_zero_fibre_nerveMap_π (monoidFunctor G) (FinPtd.of 1)) (c, v₀)).symm
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
  have one : ∀ z z' : (fibre (𝟙 (NMarked.{u} Unit)) (NMarked.pt 1) : SSet.{u}) _⦋0⦌,
      z = z' := by
    intro z z'
    obtain ⟨a, ha⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2
    obtain ⟨b, hb⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z'.2
    obtain rfl : a = b := Subsingleton.elim _ _
    exact Subtype.ext (ha.symm.trans hb)
  let e := (fibreElementsEquiv (monoidFunctor G) (FinPtd.of.{u} 1) (op ⦋0⦌)).symm
  have : e (fun _ => g₁) = e (fun _ => g₂) :=
    (key _).trans ((congrArg _ (one _ _)).trans (key _).symm)
  exact hne (congrFun (e.injective this) (0 : Fin 1))

/-- The base of a module is symmetric monoidal: pointed maps out of `{*, 1}`, whose squares do
not decompose, carry no module, not even the one with a single object. -/
theorem not_isCommutativeModule_points :
    ¬ IsCommutativeModule (nerveMap (CategoryOfElements.π ElementsModule.pointMaps.{u}))
      (nerveMap (CategoryOfElements.π (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u})))
      (nerveMap (ElementsModule.toElements
        (𝟙 (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u})))) :=
  fun h => isCoCartesianFibration_and_not_isSymmetricMonoidal_points.2 h.isSymmetricMonoidal

/-- The Segal condition is part of the notion: over the trivial monoid, the pointed maps out of
`{*, 1}` are no module, as there are two of them over `{1}` and one over the empty set. -/
theorem not_isCommutativeModule_pointMapsOverPoint :
    ¬ IsCommutativeModule
      (nerveMap (CategoryOfElements.π ((Functor.const FinPtd.{u}).obj PUnit.{u + 1})))
      (nerveMap (CategoryOfElements.π (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u})))
      (nerveMap (ElementsModule.toElements
        (ElementsModule.toPoint (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u})))) := by
  intro h
  let A : MarkedFin.{u} Unit ⥤ Type u := MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u}
  let F₀ : FinPtd.{u} ⥤ Type u := (Functor.const FinPtd.{u}).obj PUnit.{u + 1}
  obtain ⟨F, -, -, -, K, hK, -⟩ := h.segal 1
  have hA : Subsingleton (A.obj (MarkedFin.of.{u} (ι := Unit) 0)) :=
    inferInstanceAs (Subsingleton (ULift.{u} (Fin 1 → Option (Fin 0))))
  have hsub : Subsingleton ((fibre (nerveMap (CategoryOfElements.π A)) (NMarked.pt 0) :
      SSet.{u}) _⦋0⦌) :=
    (fibreElementsEquiv A (MarkedFin.of 0) (op ⦋0⦌)).subsingleton
  have hpt : Subsingleton ((fibre (nerveMap (CategoryOfElements.π F₀)) (NFin.pt 1) :
      SSet.{u}) _⦋0⦌) :=
    @Equiv.subsingleton _ _ (fibreElementsEquiv F₀ (FinPtd.of 1) (op ⦋0⦌))
      (inferInstanceAs (Subsingleton PUnit.{u + 1}))
  let e := (fibreElementsEquiv A (MarkedFin.of 1) (op ⦋0⦌)).symm
  have key : ∀ a b, e a = e b := fun a b => by
    refine (hK.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π A (MarkedFin.of 1)) (e a)).trans
      (Eq.trans ?_ (hK.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π A (MarkedFin.of 1)) (e b)).symm)
    exact congrArg (K.app _) (Prod.ext (hpt.elim _ _) (hsub.elim _ _))
  have := congrArg (fun g : ULift.{u} (Fin 1 → Option (Fin 1)) => g.down 0)
    (e.injective (key (ULift.up fun _ => none) (ULift.up fun _ => some (0 : Fin 1))))
  simp at this

/-- A module is not lax: with addition for the families of the module and maximum for those of the
algebra, the identity of the natural numbers does not preserve coCartesian edges. -/
theorem not_isCommutativeModule_lax :
    ¬ IsCommutativeModule (nerveMap (OrderedElements.π LaxModule.maxima))
      (nerveMap (OrderedElements.π LaxModule.families)) (nerveMap LaxModule.toMaxima) := fun h => by
  obtain ⟨e, he, hn⟩ := LaxModule.not_isCoCartesianEdge_map
  exact hn (h.isCoCartesianEdge_map e he)

/-! ### Modules in presentable infinity-categories -/

/-- A morphism of families with the edge of one whose operations preserve small colimits separately
is one. -/
theorem isMultilinear_of_edge_eq {X Y X' Y' : CatFamily.{u}} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (h : CartesianOperadSanity.edge g = CartesianOperadSanity.edge g')
    (hg : PresentableFamily.IsMultilinear.{w} g) : PresentableFamily.IsMultilinear.{w} g' :=
  (congrArg (fun F : ComposableArrows CatFamily.{u} 1 =>
    PresentableFamily.IsMultilinear.{w} (F.map' 0 1))
      (CoherentNerve.ofNerve_app_injective _ _ h)).mp hg

/-- A functor of two variables that, after the two projections of the product of a family with two
members, preserves small colimits separately in each variable preserves them in each variable. -/
theorem preservesColimitsInEachVariable_of_lift_pair {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}}
    {T : SSet.{u}} (a b : ι) (hab : a ≠ b) (hcases : ∀ i, i = a ∨ i = b) (P : X a ⊗ X b ⟶ T)
    (h : PreservesColimitsSeparately.{w}
      (lift (piSSetProj (X := X) a) (piSSetProj (X := X) b) ≫ P)) :
    PreservesColimitsInEachVariable.{w} P := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h' := h a fun i hi => ((hcases i).resolve_left hi).symm ▸ y
    rw [← Category.assoc, comp_lift, piSSetInsert_proj_self,
      piSSetInsert_proj_of_ne _ _ hab.symm] at h'
    exact h'
  · have h' := h b fun i hi => ((hcases i).resolve_right hi).symm ▸ x
    rw [← Category.assoc, comp_lift, piSSetInsert_proj_self,
      piSSetInsert_proj_of_ne _ _ hab] at h'
    exact h'

/-- A functor of two variables between presentable infinity-categories is an operation of the
operad of presentable infinity-categories exactly when it preserves small colimits in each
variable. -/
theorem exists_inclusion_eq_iff_preservesColimitsInEachVariable {A M : SSet.{u}}
    [Quasicategory A] [Quasicategory M] (hA : IsPresentable.{w} A) (hM : IsPresentable.{w} M)
    (T : A ⊗ M ⟶ M) :
    (∃ e : PrLTensor.{w, u} _⦋1⦌, PrLTensor.inclusion.app _ e =
      CartesianOperadSanity.edge (CatFamily.homMk
        (PrLTensorSanity.toFamily ![PrLTensor.member hA, PrLTensor.member hM])
        (PrLTensorSanity.toFamily fun _ : Fin 1 => PrLTensor.member hM) (fun _ => some (0 : Fin 1))
        (PrLTensor.bilinearOperation hA hM T))) ↔ PreservesColimitsInEachVariable.{w} T := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨m, n, C, D, α, f, hf, rfl⟩ := PrLTensorSanity.exists_eq_edge e
    have hg : PresentableFamily.IsMultilinear.{w}
        (CatFamily.homMk (PrLTensorSanity.toFamily C) (PrLTensorSanity.toFamily D) α f) := fun j =>
      (congrArg PreservesColimitsSeparately.{w} (CatFamily.operation_homMk
        (X := PrLTensorSanity.toFamily C) (Y := PrLTensorSanity.toFamily D) α f j)).mpr (hf j)
    have h := isMultilinear_of_edge_eq ((PrLTensorSanity.inclusion_edge C D α f hf).1.symm.trans he)
      hg
    have h' := (congrArg PreservesColimitsSeparately.{w} (CatFamily.operation_homMk
      (X := PrLTensorSanity.toFamily ![PrLTensor.member hA, PrLTensor.member hM])
      (Y := PrLTensorSanity.toFamily fun _ : Fin 1 => PrLTensor.member hM)
      (fun _ => some (0 : Fin 1)) (PrLTensor.bilinearOperation hA hM T) (0 : Fin 1))).mp
        (h (0 : Fin 1))
    exact preservesColimitsInEachVariable_of_lift_pair
      (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some 0} =>
        (![PrLTensor.member hA, PrLTensor.member hM] i.1).carrier)
      ⟨0, rfl⟩ ⟨1, rfl⟩ (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
      (fun i => by
        obtain ⟨i, hi⟩ := i
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl) T h'
  · exact fun h => ⟨PrLTensor.edge ![PrLTensor.member hA, PrLTensor.member hM]
      (fun _ : Fin 1 => PrLTensor.member hM) (fun _ => some (0 : Fin 1))
      (PrLTensor.bilinearOperation hA hM T) fun j =>
        PrLTensor.preservesColimitsSeparately_bilinearOperation hA hM h j,
      (PrLTensorSanity.inclusion_edge _ _ _ _ _).1⟩

/-- **Back to modules among presentable infinity-categories.**  If the underlying infinity-category
of `q` is presentable, a module over `q` is one in presentable infinity-categories exactly when its
infinity-category is presentable and its action functors are operations of the operad of presentable
infinity-categories. -/
theorem isPresentableCommutativeModule_iff_exists_inclusion_eq {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r)
    [Quasicategory (underlying q : SSet.{u})]
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u})]
    (hq : IsPresentable.{w} (underlying q : SSet.{u}))
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r) :
    IsPresentableCommutativeModule.{w} q s r ↔
      ∃ hM : IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u}),
        ∀ (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
          (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
            fibre s (NMarked.pt 0)),
          IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F →
          IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
            MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D →
          AreNaturallyEquivalent D (lift P F ≫ T) →
          ∃ e : PrLTensor.{w, u} _⦋1⦌, PrLTensor.inclusion.app _ e =
            CartesianOperadSanity.edge (CatFamily.homMk
              (PrLTensorSanity.toFamily ![PrLTensor.member hq, PrLTensor.member hM])
              (PrLTensorSanity.toFamily fun _ : Fin 1 => PrLTensor.member hM)
              (fun _ => some (0 : Fin 1)) (PrLTensor.bilinearOperation hq hM T)) := by
  rw [FurtherNotions.isPresentableCommutativeModule_iff h hP]
  constructor
  · rintro ⟨⟨_, hM⟩, hT⟩
    exact ⟨hM, fun F D T hF hD hDT =>
      (exists_inclusion_eq_iff_preservesColimitsInEachVariable hq hM T).2 (hT F D T hF hD hDT)⟩
  · rintro ⟨hM, hT⟩
    exact ⟨⟨inferInstance, hM⟩, fun F D T hF hD hDT =>
      (exists_inclusion_eq_iff_preservesColimitsInEachVariable hq hM T).1 (hT F D T hF hD hDT)⟩

/-- In short: the modules in presentable infinity-categories are those whose infinity-category is
presentable and whose action is an operation of the operad of presentable infinity-categories. -/
theorem isPresentableCommutativeModule_iff_isAction {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r)
    [Quasicategory (underlying q : SSet.{u})]
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u})]
    (hq : IsPresentable.{w} (underlying q : SSet.{u})) :
    IsPresentableCommutativeModule.{w} q s r ↔
      ∃ hM : IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u}), ∀ T, IsAction q s r T →
          ∃ e : PrLTensor.{w, u} _⦋1⦌, PrLTensor.inclusion.app _ e =
            CartesianOperadSanity.edge (CatFamily.homMk
              (PrLTensorSanity.toFamily ![PrLTensor.member hq, PrLTensor.member hM])
              (PrLTensorSanity.toFamily fun _ : Fin 1 => PrLTensor.member hM)
              (fun _ => some (0 : Fin 1)) (PrLTensor.bilinearOperation hq hM T)) := by
  obtain ⟨P₀, hP₀⟩ : ∃ P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q,
      P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r :=
    ⟨fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt 1), Subcomplex.lift_ι _ _⟩
  rw [isPresentableCommutativeModule_iff_exists_inclusion_eq h hq hP₀]
  refine exists_congr fun hM => ⟨fun hT T ⟨P, F, D, hP, hF, hD, hDT⟩ => hT F D T hF hD ?_,
    fun hT F D T hF hD hDT => hT T ⟨P₀, F, D, hP₀, hF, hD, hDT⟩⟩
  rwa [(cancel_mono (underlying q).ι).1 (hP₀.trans hP.symm)]

/-- **A symmetric monoidal infinity-category is a module over itself in presentable
infinity-categories exactly when it is a commutative algebra among them**, that is presentably
symmetric monoidal. -/
theorem isPresentableCommutativeModule_selfModule_iff (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsPresentableCommutativeModule.{w} C.proj (selfModule.toBase C.proj)
      (selfModule.toAlgebra C.proj) ↔ C.IsPresentablySymmetricMonoidal.{w} :=
  FurtherNotions.isPresentableCommutativeModule_selfModule_iff C

omit [CommMonoid G] in
/-- A module in categories of elements whose underlying set has more than one element is not a
module in presentable infinity-categories: a discrete infinity-category with two objects has no
initial object. -/
theorem not_isPresentableCommutativeModule_elements {F : FinPtd.{u} ⥤ Type u}
    {A : MarkedFin.{u} Unit ⥤ Type u} (α : A ⟶ MarkedFin.collapse ⋙ F)
    [Nontrivial (A.obj (MarkedFin.of 0))] :
    ¬ IsPresentableCommutativeModule.{w} (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π A)) (nerveMap (ElementsModule.toElements α)) := by
  rintro ⟨h, hL, ⟨hq, hP⟩, -⟩
  have sq : IsPullback (pullback.fst (nerveMap (CategoryOfElements.π A)) NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal _ _ _ h.comp_eq ≫
        associativeMonoidal (nerveMap (CategoryOfElements.π F)))
      (nerveMap (CategoryOfElements.π A)) NMarked.cut := by
    erw [pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨e₀, -⟩ := exists_fibre_iso_of_isPullback sq (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨x, hx⟩ := PresentableCategorySanity.IsPresentable.exists_isHomInitial hP
  have key : ∀ y, e₀.hom.app (op ⦋0⦌) y = e₀.hom.app _ x := fun y => by
    obtain ⟨f⟩ := IsHomInitial.nonempty_edge hx y
    have hf := δ_one_eq_δ_zero_fibre_nerveMap_π A (MarkedFin.of 0)
      (f.map e₀.hom).edge
    exact ((f.map e₀.hom).src_eq.symm.trans (hf.trans (f.map e₀.hom).tgt_eq)).symm
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne (A.obj (MarkedFin.of.{u} 0))
  let el := (fibreElementsEquiv A (MarkedFin.of.{u} 0) (op ⦋0⦌)).symm
  obtain ⟨y₁, h₁⟩ : ∃ y, e₀.hom.app (op ⦋0⦌) y = el g₁ :=
    ⟨_, e₀.inv_hom_id_app_apply (op ⦋0⦌) _⟩
  obtain ⟨y₂, h₂⟩ : ∃ y, e₀.hom.app (op ⦋0⦌) y = el g₂ :=
    ⟨_, e₀.inv_hom_id_app_apply (op ⦋0⦌) _⟩
  exact hne (el.injective (h₁.symm.trans ((key y₁).trans ((key y₂).symm.trans h₂))))

/-- A monoid with more than one element, as a module over itself, is not a module in presentable
infinity-categories. -/
theorem not_isPresentableCommutativeModule_monoid [Nontrivial G] :
    ¬ IsPresentableCommutativeModule.{w} (monoidProj G) (actionBase G) (actionAlgebra G) := by
  have : Nontrivial ((actionFunctor G).obj (MarkedFin.of.{u} 0)) :=
    inferInstanceAs (Nontrivial (Fin 1 → G))
  exact not_isPresentableCommutativeModule_elements (forgetMap G)

/-- The trivial action of the trivial monoid on two points is not a module in presentable
infinity-categories. -/
theorem not_isPresentableCommutativeModule_const :
    ¬ IsPresentableCommutativeModule.{w}
      (nerveMap (CategoryOfElements.π ((Functor.const FinPtd.{u}).obj PUnit.{u + 1})))
      (nerveMap (CategoryOfElements.π
        ((Functor.const (MarkedFin.{u} Unit)).obj (ULift.{u} Bool))))
      (nerveMap (ElementsModule.toElements
        (ElementsModule.toPoint ((Functor.const (MarkedFin.{u} Unit)).obj (ULift.{u} Bool))))) := by
  have : Nontrivial (((Functor.const (MarkedFin.{u} Unit)).obj (ULift.{u} Bool)).obj
      (MarkedFin.of.{u} 0)) := inferInstanceAs (Nontrivial (ULift.{u} Bool))
  exact not_isPresentableCommutativeModule_elements _

/-- The one point acts trivially on every partial order. -/
theorem isCommutativeModule_trivialAction (L : Type u) [PartialOrder L] :
    IsCommutativeModule (nerveMap (OrderedElements.π TrivialAction.points.{u}))
      (nerveMap (OrderedElements.π (TrivialAction.families L)))
      (nerveMap (OrderedElementsModule.toOrdered (TrivialAction.toPoints L))) where
  isSymmetricMonoidal := TrivialAction.isSymmetricMonoidal_points
  comp_eq := OrderedElementsModule.nerveMap_toOrdered_comp _
  isIsofibration := OrderedElementsModule.isIsofibration_lift _
  isCoCartesianFibration := OrderedElements.isCoCartesianFibration_nerveMap_π _
  isCoCartesianEdge_map _ _ := TrivialAction.isCoCartesianEdge_points _
  segal n := ⟨_, OrderedElements.isAssociatedFunctor_pushMap (TrivialAction.families L)
    (OrderedElementsModule.forgetAll.{u} n), @isEquivalence_of_isIso _ _ _
      (TrivialAction.isIso_lift_fibres L n _ (Subcomplex.lift_ι _ _))
      (@quasicategory_fibre _ _ _ (OrderedElements.isCoCartesianFibration_nerveMap_π _).1 _)⟩

/-- The trivial action on the two truth values is no module in presentable infinity-categories,
though all objects act by functors that preserve colimits: an initial object has to act by the
constant functor at an initial object. -/
theorem not_isPresentableCommutativeModule_trivialAction :
    ¬ IsPresentableCommutativeModule.{w}
      (nerveMap (OrderedElements.π TrivialAction.points.{u}))
      (nerveMap (OrderedElements.π (TrivialAction.families (ULift.{u} Bool))))
      (nerveMap (OrderedElementsModule.toOrdered
        (TrivialAction.toPoints (ULift.{u} Bool)))) := by
  intro h
  let A := TrivialAction.families (ULift.{u} Bool)
  have hm := isCommutativeModule_trivialAction (ULift.{u} Bool)
  obtain ⟨⟨_, -⟩, hT⟩ := (FurtherNotions.isPresentableCommutativeModule_iff hm
    (P := fibreMapOver NMarked.collapse _ hm.comp_eq (NMarked.pt 1)) (Subcomplex.lift_ι _ _)).1 h
  have hS := (hT _ _ (snd _ _) (OrderedElements.isAssociatedFunctor_pushMap A
      (OrderedElementsModule.forgetAll.{u} 1))
    (OrderedElements.isAssociatedFunctor_pushMap A
      (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
    ((congrArg (AreNaturallyEquivalent _) (lift_snd _ _)).mpr (areNaturallyEquivalent_refl _))).1
  obtain ⟨z, hz⟩ : ∃ z, IsHomInitial
      (underlying (nerveMap (OrderedElements.π TrivialAction.points.{u}))) z := by
    let u₀ : (underlying (nerveMap (OrderedElements.π TrivialAction.points.{u})) :
      SSet.{u}) _⦋0⦌ := OrderedAction.fibrePt TrivialAction.points (FinPtd.of 1) PUnit.unit
    let e : (underlying (nerveMap (OrderedElements.π TrivialAction.points.{u})) :
        SSet.{u}) ≅ Δ[0] :=
      ⟨stdSimplex.isTerminalObj₀.from _, SSet.const u₀,
        TrivialAction.hom_fibre_points_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have : Quasicategory (underlying (nerveMap (OrderedElements.π
      TrivialAction.points.{u})) : SSet.{u}) := quasicategory_of_iso e.symm
    exact PresentableCategorySanity.IsPresentable.exists_isHomInitial.{w}
      ((@isEquivalence_of_isIso _ _ e.hom e.isIso_hom _).isPresentable_iff.2
        PresentableCategorySanity.isPresentable_stdSimplex_zero)
  have hall : ∀ m,
      IsHomInitial (fibre (nerveMap (OrderedElements.π A)) (NMarked.pt 0) : SSet.{u}) m :=
    fun m => isHomInitial_app_of_preservesSmallColimits (hS m) hz
  obtain ⟨e⟩ := IsHomInitial.nonempty_edge
    (hall (OrderedAction.fibrePt A (MarkedFin.of 0) (ULift.up true)))
    (OrderedAction.fibrePt A (MarkedFin.of 0) (ULift.up false))
  have hle := TrivialAction.fibreVal_le (b := MarkedFin.of 0) e
  rw [OrderedAction.fibreVal_fibrePt, OrderedAction.fibreVal_fibrePt] at hle
  exact absurd (show true ≤ false from hle) (by decide)

/-- An ordered commutative monoid, as a monoidal poset, is a module over itself. -/
theorem isCommutativeModule_ordered [PartialOrder G] [MulLeftMono G] :
    IsCommutativeModule (OrderedMonoidModule.proj G) (OrderedMonoidModule.toBase G)
      (OrderedMonoidModule.toAlgebra G) :=
  OrderedMonoidModule.isCommutativeModule G

/-- Example: the extended natural numbers with multiplication are a module over themselves in
presentable infinity-categories, relative to the second universe. -/
theorem isPresentableCommutativeModule_enat :
    IsPresentableCommutativeModule.{1} (OrderedMonoidModule.proj ℕ∞)
      (OrderedMonoidModule.toBase ℕ∞) (OrderedMonoidModule.toAlgebra ℕ∞) :=
  OrderedMonoidModule.isPresentableCommutativeModule ℕ∞
    ((PresentableCategorySanity.isPresentable_succ_nerve_iff ℕ∞).2
      fun S => ⟨sSup S, isLUB_sSup S⟩)
    fun g _ _ h => LeftTensoredSanity.isLUB_mul_left g h

/-- Example in every universe: the two truth values with conjunction are a module over themselves
in presentable infinity-categories. -/
theorem isPresentableCommutativeModule_truthValues :
    ∃ (V M : SSet.{u}) (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V),
      IsPresentableCommutativeModule.{w} q s r :=
  ⟨_, _, _, _, _, OrderedMonoidModule.isPresentableCommutativeModule_truthValues⟩

/-- Of two points let one act on the object of the module and keep the other. -/
def letAct (i : Fin 2) : MarkedFin.of.{u} (ι := Unit) 2 ⟶ MarkedFin.of 1 :=
  fun j => if j = i then .marked () else .elem 0

/-- **The action is commutative**: two objects of the algebra act on an object of the module in
either order, with naturally equivalent results. -/
theorem exists_actions_comm {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
    {r : M ⟶ V} (h : IsCommutativeModule q s r) :
    ∃ (A : Fin 2 → ((fibre s (NMarked.pt 2) : SSet.{u}) ⟶ fibre s (NMarked.pt 1)))
      (D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)),
      (∀ i, IsAssociatedFunctor s (nerve.edgeMk (letAct i)) (A i)) ∧
        IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
          MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D ∧
        AreNaturallyEquivalent (A 0 ≫ D) (A 1 ≫ D) := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  have hq0 : (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u}).Quasicategory :=
    quasicategory_fibre s _
  choose A hA using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hs
    (nerve.edgeMk (letAct.{u} i))
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hs
    (nerve.edgeMk (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  obtain ⟨E, hE⟩ : ∃ E : (fibre s (NMarked.pt 2) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
      IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 2 ⟶ MarkedFin.of 0)) E :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hs _
  have e (i : Fin 2) : letAct.{u} i ≫ (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0) = fun _ => MarkedPos.marked () := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨A, D, hA, hD, AreNaturallyEquivalent.trans (X := (fibre s (NMarked.pt 0) : SSet.{u}))
    ((hA 0).areNaturallyEquivalent_comp hs (e 0) hD hE)
    (AreNaturallyEquivalent.symm (X := (fibre s (NMarked.pt 0) : SSet.{u}))
      ((hA 1).areNaturallyEquivalent_comp hs (e 1) hD hE))⟩

/-- A module, restricted along the cut functor, is left tensored over the underlying monoidal
infinity-category. -/
theorem isLeftTensored_restriction {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r) :
    IsLeftTensored (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) :=
  h.isLeftTensored

end CommutativeModuleSanity

end InfinityCat
