import Canon.InfinityCat.AugmentedCechNerve
import Canon.InfinityCat.CechNerve.Sanity
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.Unique
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.AugmentedReverse
import Canon.Lemmas.InfinityCat.CechConerveUnique
import Canon.Lemmas.InfinityCat.NervePowerFunctor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Tests for augmented Čech nerves

* In the nerve of a category an augmented Čech nerve of `f` is the augmented simplicial object
  underlying a power of `f` in the objects over the target
  (`isAugmentedCechNerve_iff_exists_power`).
* Its restriction to the simplex category is a Čech nerve in the sense of `IsCechNerve`
  (`isCechNerve_restrict`).
* The map from two points to one has the augmented Čech nerve with `2 ^ n` points at a set of `n`
  elements (`isAugmentedCechNerve_twoPointPowers`).
* The identity of `c` has the constant augmented simplicial object at `c` as augmented Čech nerve
  (`isAugmentedCechNerve_id_const`).
* The value at the initial object is the target (`isAugmentedCechNerve_degree_empty`), so for the
  map from two points to one the constant object at two points is none
  (`not_isAugmentedCechNerve_const`), and neither is the constant object at one point
  (`not_isAugmentedCechNerve_const_target`).
* In the nerve of a category it is the same as a right Kan extension from the empty set and the
  point, as terms that are iterated fibre products, and as a groupoid object with a fibre product
  at `[1]`, with augmentation `f` (`isAugmentedCechNerve_nerveMap_iff_rightKanExtension`,
  `isAugmentedCechNerve_nerveMap_iff_existsUnique`, `hasFibreProductTerms_iff_groupoidSquares`).
* So for a morphism with iterated fibre products it is Mathlib's `Arrow.augmentedCechNerve`, and for
  one with iterated pushouts the conerve is Mathlib's `Arrow.augmentedCechConerve`
  (`isAugmentedCechNerve_nerveMap_iff_nonempty_iso`,
  `isAugmentedCechConerve_nerveMap_iff_nonempty_iso`).
* In every quasicategory `f` determines it up to natural equivalence, so up to isomorphism in
  the homotopy category and in the nerve of a category, and likewise the conerve
  (`isAugmentedCechNerve_unique_up_to_equivalence`, `isAugmentedCechNerve_unique`,
  `isAugmentedCechNerve_unique_nerve`, `isAugmentedCechConerve_unique_up_to_equivalence`).
* A conerve in the nerve of a category has iterated pushouts as terms
  (`isAugmentedCechConerve_nerveMap_iff_existsUnique`): the finite ordinals are that of the map
  from no point to one, and the first of two points has `n + 2` points at `[n]`
  (`isAugmentedCechConerve_augmentedSimplexToFin`, `isAugmentedCechConerve_addPoint`).
-/

namespace InfinityCat

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

universe u

open FintypeCat HigherCat

variable {D : Type u} [SmallCategory D]

/-- The inclusion of simplicial objects' indices into augmented ones. -/
abbrev dropAugmentation : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AsSmall.{u} AugmentedSimplexCategoryᵒᵖ :=
  AsSmall.down ⋙ AugmentedSimplexCategory.inclusion.op ⋙ AsSmall.up

/-- Away from the initial object the augmented simplex category goes to finite sets as the simplex
category does. -/
theorem inclusion_comp_augmentedSimplexToFin :
    AugmentedSimplexCategory.inclusion ⋙ augmentedSimplexToFin.{u} = simplexToFin :=
  rfl

/-- The restriction of an augmented Čech nerve is a Čech nerve. -/
theorem isCechNerve_restrict {C : SSet.{u}} {c d : C _⦋0⦌} {f : Edge c d}
    {X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C} (hX : IsAugmentedCechNerve f X) :
    IsCechNerve f (nerveMap dropAugmentation ≫ X) := by
  obtain ⟨F, hF, h, h₀, h₁, hh⟩ := hX
  refine ⟨F, hF, nerveMap dropAugmentation ▷ Δ[1] ≫ h, ?_, ?_, fun k ↦ ?_⟩
  · rw [ι₀_comp_assoc, h₀]
    rfl
  · rw [ι₁_comp_assoc, h₁]
  · have := hh ((nerveMap dropAugmentation).app _ k)
    rw [← const_comp] at this
    convert this using 3 <;> simp

/-- In the nerve of a category, an augmented Čech nerve of `f` is an augmented simplicial object
isomorphic to the one underlying a power of `f` in the category of objects over the target. -/
theorem isAugmentedCechNerve_iff_exists_power {c d : D} (f : c ⟶ d)
    (X : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ ⥤ D) :
    IsAugmentedCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap X) ↔
      ∃ G : Skeleton.{u}ᵒᵖ ⥤ Over d, IsPowerFunctor (nerveEquiv.symm (Over.mk f)) (nerveMap G) ∧
        Nonempty (AsSmall.down ⋙ augmentedSimplexToFin.op ⋙ G ⋙ Over.forget d ≅ X) := by
  have := isIso_overToSlice d
  constructor
  · rintro ⟨F, hF, hX⟩
    have h := isPowerFunctor_comp_iso (inv (overToSlice d)) hF
    have hv : (inv (overToSlice d)).app (op ⦋0⦌)
        (altSliceOver.coneVertex _ (nerve.edgeMk f).edge (nerve.edgeMk f).tgt_eq) =
        nerveEquiv.symm (Over.mk f) := by
      rw [← overToSlice_app_mk d f]
      exact congrArg (fun φ : nerve (Over d) ⟶ nerve (Over d) ↦ φ.app _ _)
        (IsIso.hom_inv_id (overToSlice d))
    rw [hv, ← nerveMap_functorOfNerveMap (F ≫ inv (overToSlice d))] at h
    have hF' : F = nerveMap (functorOfNerveMap (F ≫ inv (overToSlice d))) ≫ overToSlice d := by
      rw [nerveMap_functorOfNerveMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hF', augmentedSimplicialPower, Category.assoc, Category.assoc,
      overToSlice_comp_forget] at hX
    exact ⟨_, h, nonempty_iso_of_areNaturallyEquivalent_nerveMap hX⟩
  · rintro ⟨G, hG, ⟨j⟩⟩
    have hF' := isPowerFunctor_comp_iso (overToSlice d) hG
    rw [overToSlice_app_mk] at hF'
    refine ⟨_, hF', nerveHomotopy j.hom, ?_, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ ↦ inferInstance⟩
    rw [ι₀_nerveHomotopy, augmentedSimplicialPower, Category.assoc, Category.assoc,
      overToSlice_comp_forget]
    rfl

/-- The initial object of the augmented simplex category, as an index. -/
abbrev emptyIndex : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ :=
  AsSmall.up.obj (op WithInitial.star)

/-- The value of an augmented Čech nerve of `f` at the initial object is the target of `f`. -/
theorem isAugmentedCechNerve_degree_empty {c d : D} {f : c ⟶ d}
    {X : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ ⥤ D}
    (hX : IsAugmentedCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap X)) :
    Nonempty (X.obj emptyIndex ≅ d) := by
  obtain ⟨G, hG, ⟨j⟩⟩ := (isAugmentedCechNerve_iff_exists_power f X).1 hX
  obtain ⟨hl⟩ := ((isPowerFunctor_nerveMap_iff _ G).1 hG).2 0
  let P := G.obj (op (Skeleton.mk 0))
  have ht : IsTerminal P := IsTerminal.ofUniqueHom
    (fun Y ↦ Fan.IsLimit.lift hl (fun i ↦ i.down.elim0))
    (fun Y m ↦ Fan.IsLimit.hom_ext hl _ _ fun i ↦ i.down.elim0)
  exact ⟨(j.app emptyIndex).symm ≪≫ (Over.forget d).mapIso (ht.uniqueUpToIso Over.mkIdTerminal)⟩

/-- The augmented Čech nerve of the identity of `c` is constant at `c`. -/
theorem isAugmentedCechNerve_id_const (c : D) :
    IsAugmentedCechNerve (D := nerve D) (nerve.edgeMk (𝟙 c))
      (nerveMap ((Functor.const (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)).obj c)) := by
  refine (isAugmentedCechNerve_iff_exists_power _ _).2 ⟨(Functor.const _).obj (Over.mk (𝟙 c)),
    (isPowerFunctor_nerveMap_iff _ _).2 ⟨⟨Iso.refl _⟩, fun n ↦ ⟨?_⟩⟩, ⟨Iso.refl _⟩⟩
  exact Fan.IsLimit.mk _ (fun s ↦ Over.mkIdTerminal.from s.pt)
    (fun s i ↦ Over.mkIdTerminal.hom_ext _ _) fun s m _ ↦ Over.mkIdTerminal.hom_ext _ _

/-- The powers of two points over one point: a finite set goes to the set of its maps to two
points. -/
def twoPointPowers : Skeleton.{0}ᵒᵖ ⥤ Over (Skeleton.mk 1) where
  obj S := Over.mk (show Skeleton.mk (2 ^ S.unop.len) ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩)
  map {S T} g := Over.homMk (fun x ↦ ⟨finFunctionFinEquiv fun j : Fin T.unop.len ↦
    finFunctionFinEquiv.symm (x.down : Fin (2 ^ S.unop.len)) (g.unop ⟨j⟩).down⟩) rfl
  map_id S := Over.OverMorphism.ext (funext fun x ↦ ULift.ext _ _
    (finFunctionFinEquiv.apply_symm_apply (x.down : Fin (2 ^ S.unop.len))))
  map_comp {S T _} g h := Over.OverMorphism.ext (funext fun x ↦ ULift.ext _ _
    (congrArg finFunctionFinEquiv (funext fun j ↦ (congrFun
      (finFunctionFinEquiv.symm_apply_apply fun j : Fin T.unop.len ↦
        finFunctionFinEquiv.symm (x.down : Fin (2 ^ S.unop.len)) (g.unop ⟨j⟩).down)
      (h.unop ⟨j⟩).down).symm)))

/-- The map from two points to one has an augmented Čech nerve with `2 ^ n` points at a set of
`n` elements: one point at the initial object and four in degree one, the fibre product of two
points with themselves. -/
theorem isAugmentedCechNerve_twoPointPowers :
    IsAugmentedCechNerve (D := nerve Skeleton.{0})
      (nerve.edgeMk (show Skeleton.mk 2 ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩))
      (nerveMap (AsSmall.down ⋙ augmentedSimplexToFin.op ⋙ twoPointPowers ⋙
        Over.forget (Skeleton.mk.{0} 1))) ∧
      (AsSmall.down ⋙ augmentedSimplexToFin.op ⋙ twoPointPowers ⋙ Over.forget _).obj
          emptyIndex = Skeleton.mk 1 ∧
      (AsSmall.down ⋙ augmentedSimplexToFin.op ⋙ twoPointPowers ⋙ Over.forget _).obj
          (AsSmall.up.obj (op (WithInitial.of ⦋1⦌))) = Skeleton.mk 4 := by
  refine ⟨(isAugmentedCechNerve_iff_exists_power _ _).2 ⟨twoPointPowers,
    (isPowerFunctor_nerveMap_iff _ _).2 ⟨⟨Iso.refl _⟩, fun n ↦ ⟨?_⟩⟩, ⟨Iso.refl _⟩⟩, rfl, rfl⟩
  refine Fan.IsLimit.mk _ (fun s ↦ Over.homMk (fun y ↦ ⟨finFunctionFinEquiv fun j : Fin n ↦
      finFunctionFinEquiv.symm (((s.proj ⟨j⟩).left y).down : Fin (2 ^ 1)) (0 : Fin 1)⟩)
      (funext fun _ ↦ ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)))
    (fun s i ↦ Over.OverMorphism.ext (funext fun y ↦ ULift.ext _ _ ?_))
    fun s m hm ↦ Over.OverMorphism.ext (funext fun y ↦ ULift.ext _ _ ?_)
  · change finFunctionFinEquiv (fun _ : Fin 1 ↦ finFunctionFinEquiv.symm
      (finFunctionFinEquiv fun j : Fin n ↦ finFunctionFinEquiv.symm
        (((s.proj ⟨j⟩).left y).down : Fin (2 ^ 1)) (0 : Fin 1)) i.down) = ((s.proj i).left y).down
    rw [finFunctionFinEquiv.symm_apply_apply]
    exact (congrArg finFunctionFinEquiv (funext fun j : Fin 1 ↦
      congrArg _ (Subsingleton.elim (0 : Fin 1) j))).trans
        (finFunctionFinEquiv.apply_symm_apply (((s.proj i).left y).down : Fin (2 ^ 1)))
  · refine finFunctionFinEquiv.eq_symm_apply.mp (funext fun j ↦ ?_) |>.symm
    rw [← hm ⟨j⟩]
    exact congrFun (finFunctionFinEquiv.symm_apply_apply fun _ : Fin 1 ↦
      finFunctionFinEquiv.symm ((m.left y).down : Fin (2 ^ n)) j) 0

/-- For the map from two points to one, the constant object at two points is no augmented Čech
nerve. -/
theorem not_isAugmentedCechNerve_const :
    ¬ IsAugmentedCechNerve (D := nerve Skeleton.{0})
      (nerve.edgeMk (show Skeleton.mk 2 ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩))
      (nerveMap ((Functor.const (AsSmall.{0} AugmentedSimplexCategoryᵒᵖ)).obj
        (Skeleton.mk 2))) := by
  intro h
  exact not_isCechNerve_const (isCechNerve_restrict h)

/-- For the map from two points to one, the constant object at one point is no augmented Čech
nerve either: its degree zero is not two points. -/
theorem not_isAugmentedCechNerve_const_target :
    ¬ IsAugmentedCechNerve (D := nerve Skeleton.{0})
      (nerve.edgeMk (show Skeleton.mk 2 ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩))
      (nerveMap ((Functor.const (AsSmall.{0} AugmentedSimplexCategoryᵒᵖ)).obj
        (Skeleton.mk 1))) := by
  intro h
  obtain ⟨z, e, e', he, he'⟩ := isCechNerve_degree_zero (isCechNerve_restrict h)
  obtain ⟨_, l, -, ⟨hl⟩⟩ := he
  let g : nerveEquiv z ⟶ Skeleton.mk 2 := nerve.homEquiv e
  let g' : nerveEquiv z ⟶ Skeleton.mk 1 := nerve.homEquiv e'
  let k : Skeleton.mk 2 ⟶ nerveEquiv z := nerve.homEquiv l
  obtain ⟨m, _, ⟨hm⟩, -⟩ := he'
  have h₁ : k ≫ g = 𝟙 _ := (nerve.homEquiv_comp hl).trans (nerve.homEquiv_id _)
  have h₂ : g' ≫ nerve.homEquiv m = 𝟙 _ := (nerve.homEquiv_comp hm).trans (nerve.homEquiv_id _)
  have : Function.Injective (k ≫ g') := by
    intro a b hab
    have e₁ := congrArg (nerve.homEquiv m) hab
    have e₂ : k a = k b := (congrFun h₂ (k a)).symm.trans (e₁.trans (congrFun h₂ (k b)))
    exact (congrFun h₁ a).symm.trans ((congrArg g e₂).trans (congrFun h₁ b))
  exact absurd (@this ⟨(0 : Fin 2)⟩ ⟨(1 : Fin 2)⟩ (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)))
    (by decide)

section Conerve

variable {C C' : SSet.{u}}

/-- The map of slices given by a map of simplicial sets. -/
noncomputable def sliceMap {Y : SSet.{u}} (e : C ⟶ C') {t : Y ⟶ C} {t' : Y ⟶ C'} (h : t ≫ e = t') :
    altSliceOver t ⟶ altSliceOver t' where
  app n := ↾fun s ↦ ⟨(s.1.1 ≫ e, s.1.2 ≫ e), by
    constructor
    · rw [← Category.assoc, s.2.1, Category.assoc]
    · rw [← Category.assoc, s.2.2, Category.assoc, h]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Prod.ext ?_ ?_) <;>
      exact Category.assoc _ _ _

theorem isIso_sliceMap {Y : SSet.{u}} (e : C ⟶ C') [IsIso e] {t : Y ⟶ C} {t' : Y ⟶ C'}
    (h : t ≫ e = t') : IsIso (sliceMap e h) :=
  ⟨sliceMap (inv e) (by rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]), by
    constructor <;>
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        Subtype.ext (Prod.ext ?_ ?_))
    · change (s.1.1 ≫ e) ≫ inv e = s.1.1
      simp
    · change (s.1.2 ≫ e) ≫ inv e = s.1.2
      simp
    · change (s.1.1 ≫ inv e) ≫ e = s.1.1
      simp
    · change (s.1.2 ≫ inv e) ≫ e = s.1.2
      simp⟩

theorem yonedaEquiv_symm_comp_map (e : C ⟶ C') {n : ℕ} (x : C _⦋n⦌) :
    (yonedaEquiv.symm x : Δ[n] ⟶ C) ≫ e = yonedaEquiv.symm (e.app _ x) :=
  yonedaEquiv.injective (by simp [SSet.yonedaEquiv_comp])

/-- An isomorphism of simplicial sets carries augmented Čech nerves to augmented Čech nerves. -/
theorem isAugmentedCechNerve_comp_iso (e : C ⟶ C') [IsIso e] {c d : C _⦋0⦌} {f : Edge c d}
    {X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C} (hX : IsAugmentedCechNerve f X) :
    IsAugmentedCechNerve (f.map e) (X ≫ e) := by
  obtain ⟨F, hF, hn⟩ := hX
  have := isIso_sliceMap e (yonedaEquiv_symm_comp_map e d)
  refine ⟨F ≫ sliceMap e (yonedaEquiv_symm_comp_map e d), ?_, ?_⟩
  · have hv : (sliceMap e (yonedaEquiv_symm_comp_map e d)).app _
        (altSliceOver.coneVertex d f.edge f.tgt_eq) =
        altSliceOver.coneVertex (e.app _ d) (f.map e).edge (f.map e).tgt_eq := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change (snd _ _ ≫ yonedaEquiv.symm f.edge) ≫ e = snd _ _ ≫ yonedaEquiv.symm (f.map e).edge
        rw [Category.assoc, yonedaEquiv_symm_comp_map]
        rfl
      · change yonedaEquiv.symm (C.δ 1 f.edge) ≫ e = yonedaEquiv.symm (C'.δ 1 (f.map e).edge)
        rw [yonedaEquiv_symm_comp_map]
        exact congrArg _ (δ_naturality_apply e 1 f.edge)
    have := isPowerFunctor_comp_iso (sliceMap e (yonedaEquiv_symm_comp_map e d)) hF
    rwa [hv] at this
  · obtain ⟨h, h₀, h₁, hh⟩ := hn
    refine ⟨h ≫ e, ?_, by rw [← h₁, Category.assoc], fun k ↦ ?_⟩
    · rw [← Category.assoc, h₀]
      rfl
    · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map e)
        ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ (Category.assoc _ _ _))) ((hh k).map e)

/-- In the nerve of a category, the constant augmented cosimplicial object at `c` is an augmented
Čech conerve of the identity of `c`. -/
theorem isAugmentedCechConerve_id_const (c : D) :
    IsAugmentedCechConerve (D := nerve D) (nerve.edgeMk (𝟙 c))
      (nerveMap ((Functor.const (AsSmall.{u} AugmentedSimplexCategory)).obj c)) := by
  have h := isAugmentedCechNerve_comp_iso (nerveOppositeIso D).hom
    (isAugmentedCechNerve_id_const (op c))
  unfold IsAugmentedCechConerve
  have hm : nerveMap ((Functor.const (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)).obj (op c)) ≫
      (nerveOppositeIso D).hom = oppositeAugmentedObject
        (nerveMap ((Functor.const (AsSmall.{u} AugmentedSimplexCategory)).obj c)) := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    exact opObjEquiv.injective (Functor.hext (fun i ↦ rfl) fun i j g ↦ HEq.rfl)
  rw [hm] at h
  obtain ⟨F, hF, hn⟩ := h
  have he : ((nerve.edgeMk (𝟙 (op c))).map (nerveOppositeIso D).hom).edge =
      (opEdge (nerve.edgeMk (𝟙 c))).edge :=
    opObjEquiv.injective (ComposableArrows.ext₁ rfl rfl
      ((show _ = 𝟙 c from rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine ⟨F, ?_, hn⟩
  have key : ∀ x (E₁ E₂ : (nerve D).op _⦋1⦌) (_ : E₁ = E₂) (h₁ : (nerve D).op.δ 0 E₁ = x)
      (h₂ : (nerve D).op.δ 0 E₂ = x) (G : _),
      IsPowerFunctor (altSliceOver.coneVertex x E₁ h₁) G →
        IsPowerFunctor (altSliceOver.coneVertex x E₂ h₂) G := by
    rintro x E₁ _ rfl h₁ h₂ G hG
    exact hG
  exact key _ _ _ he _ _ F hF

/-- For the morphism `0 ≤ 1` of the nerve of the two truth values, the constant object at the
source is no augmented Čech conerve: its degree zero is not the target. -/
theorem not_isAugmentedCechConerve_const_source :
    ¬ IsAugmentedCechConerve (D := nerve Bool)
      (nerve.edgeMk (homOfLE (Bool.le_true false) : (false : Bool) ⟶ true))
      (nerveMap ((Functor.const (AsSmall.{0} AugmentedSimplexCategory)).obj (false : Bool))) := by
  intro h
  obtain ⟨z, e, e', he, he'⟩ := isCechNerve_degree_zero (isCechNerve_restrict h)
  obtain ⟨_, l, -, -⟩ := he'
  let g : Edge _ (opObjEquiv z) := Edge.mk (opObjEquiv e.edge)
    ((δ_opObjEquiv _ 1 e.edge).trans (congrArg opObjEquiv e.tgt_eq))
    ((δ_opObjEquiv _ 0 e.edge).trans (congrArg opObjEquiv e.src_eq))
  let g' : Edge (opObjEquiv z) _ := Edge.mk (opObjEquiv l.edge)
    ((δ_opObjEquiv _ 1 l.edge).trans (congrArg opObjEquiv l.tgt_eq))
    ((δ_opObjEquiv _ 0 l.edge).trans (congrArg opObjEquiv l.src_eq))
  have hle : (true : Bool) ≤ false :=
    le_trans (α := Bool) (leOfHom (nerve.homEquiv g)) (leOfHom (nerve.homEquiv g'))
  exact absurd hle (by decide)

end Conerve

section Characterisation

open CategoryTheory.Limits

variable {E : Type u} [SmallCategory E]

/-- The empty set in the augmented simplex category. -/
abbrev emptySimplex : AugmentedSimplexCategory := WithInitial.star

/-- The point in the augmented simplex category. -/
abbrev pointSimplex : AugmentedSimplexCategory := WithInitial.of ⦋0⦌

/-- The augmentation of an augmented simplicial object. -/
abbrev augmentation (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    Ψ.obj (op pointSimplex) ⟶ Ψ.obj (op emptySimplex) :=
  Ψ.map (WithInitial.starInitial.to pointSimplex).op

/-- The projection of the term `[n]` to the term `[0]` at a vertex. -/
abbrev vertexProjection (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) (n : ℕ) (i : Fin (n + 1)) :
    Ψ.obj (op (WithInitial.of ⦋n⦌)) ⟶ Ψ.obj (op pointSimplex) :=
  Ψ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op

/-- The terms are fibre products of copies of the term `[0]` over the term at the empty set. -/
def HasFibreProductTerms (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) : Prop :=
  ∀ (n : ℕ) (T : E) (g : Fin (n + 1) → (T ⟶ Ψ.obj (op pointSimplex))),
    (∀ i j, g i ≫ augmentation Ψ = g j ≫ augmentation Ψ) →
      ∃! h : T ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)), ∀ i, h ≫ vertexProjection Ψ n i = g i

/-- An augmented Čech nerve in the nerve of a category has fibre products as its terms, and its
augmentation is the given morphism. -/
theorem nonempty_arrowIso_augmentation {c d : E} {f : c ⟶ d}
    {Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E}
    (h : IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f)
      (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ))) :
    Nonempty (Arrow.mk (augmentation Ψ) ≅ Arrow.mk f) := by
  obtain ⟨G, hG, ⟨j⟩⟩ := (isAugmentedCechNerve_iff_exists_power f _).1 h
  obtain ⟨⟨h₁⟩, hl⟩ := (isPowerFunctor_nerveMap_iff _ G).1 hG
  obtain ⟨hl⟩ := hl 0
  let z : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ := AsSmall.up.obj (op pointSimplex)
  let s : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ := AsSmall.up.obj (op emptySimplex)
  let P := G.obj (op (FintypeCat.Skeleton.mk 0))
  have ht : IsTerminal P := IsTerminal.ofUniqueHom
    (fun Y ↦ Fan.IsLimit.lift hl (fun i ↦ i.down.elim0))
    (fun Y m ↦ Fan.IsLimit.hom_ext hl _ _ fun i ↦ i.down.elim0)
  let t : P ≅ Over.mk (𝟙 d) := ht.uniqueUpToIso Over.mkIdTerminal
  refine ⟨Arrow.isoMk ((j.app z).symm ≪≫ (Over.forget d).mapIso h₁)
    ((j.app s).symm ≪≫ (Over.forget d).mapIso t) ?_⟩
  let α : z ⟶ s := AsSmall.up.map (WithInitial.starInitial.to pointSimplex).op
  have hn : (j.app z).inv ≫ (G.map (augmentedSimplexToFin.map
      (WithInitial.starInitial.to pointSimplex)).op).left =
        augmentation Ψ ≫ (j.app s).inv :=
    ((j.inv.naturality α).symm :)
  have ht' : ∀ Y : Over d, ∀ m : Y ⟶ P, m.left ≫ t.hom.left = Y.hom := fun Y m =>
    (congrArg CommaMorphism.left (Over.mkIdTerminal.hom_ext (m ≫ t.hom)
      (Over.homMk Y.hom (Category.comp_id _)))).trans rfl
  change ((j.app z).inv ≫ h₁.hom.left) ≫ f = augmentation Ψ ≫ (j.app s).inv ≫ t.hom.left
  exact (Category.assoc _ _ _).trans
    ((congrArg ((j.app z).inv ≫ ·) ((Over.w h₁.hom).trans (ht' _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom.left) hn).trans
        (Category.assoc _ _ _))))

/-- An augmented simplicial object whose terms are fibre products is an augmented Čech nerve, in
the nerve of the category, of every morphism isomorphic to its augmentation. -/
theorem isAugmentedCechNerve_of_hasFibreProductTerms {c d : E} {f : c ⟶ d}
    {Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E} (hΨ : HasFibreProductTerms Ψ)
    (e : Arrow.mk (augmentation Ψ) ≅ Arrow.mk f) :
    IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f)
      (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ)) := by
  let Φ : AugmentedSimplexCategory ⥤ Eᵒᵖ := Ψ.rightOp
  have hΦ : ∀ (n : ℕ) (T : Eᵒᵖ) (g : Fin (n + 1) → (Φ.obj (WithInitial.of ⦋0⦌) ⟶ T)),
      (∀ i j, Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g i =
        Φ.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌)) ≫ g j) →
      ∃! h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T,
        ∀ i, Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i := by
    intro n T g hg
    obtain ⟨k, hk, hu⟩ := hΨ n T.unop (fun i => (g i).unop)
      fun i j => congrArg Quiver.Hom.unop (hg i j)
    exact ⟨k.op, fun i => congrArg Quiver.Hom.op (hk i), fun k' hk' =>
      congrArg Quiver.Hom.op (hu k'.unop fun i => congrArg Quiver.Hom.unop (hk' i))⟩
  let U : Eᵒᵖᵒᵖ ⥤ E := unopUnop E
  let r : Ψ.obj (op emptySimplex) ≅ d := Arrow.rightFunc.mapIso e
  let R : Over (op (Φ.obj WithInitial.star)) ⥤ Over d := Over.post U ⋙ Over.map r.hom
  have : U.IsEquivalence := (opOpEquivalence E).isEquivalence_functor
  have : (Over.map r.hom).IsEquivalence := (Over.mapIso r).isEquivalence_functor
  let Q : FintypeCat.Skeleton.{u}ᵒᵖ ⥤ Over d := conervePowers hΦ ⋙ R
  refine (isAugmentedCechNerve_iff_exists_power f _).2
    ⟨Q, (isPowerFunctor_nerveMap_iff _ Q).2 ⟨⟨?_⟩, fun n => ?_⟩, ?_⟩
  · exact Over.isoMk (Arrow.leftFunc.mapIso e) (e.hom.w)
  · obtain ⟨L⟩ := nonempty_isColimit_conervePowers hΦ n
    let H : IsLimit (Fan.mk ((conervePowers hΦ).obj (op (FintypeCat.Skeleton.mk n)))
        fun i : ULift.{u} (Fin n) => (conervePowers hΦ).map (point n i).op) :=
      Fan.IsLimit.mk _ (fun s => (L.desc ⟨op s.pt, Discrete.natTrans fun k =>
          (s.proj k.as).op⟩).unop)
        (fun s i => Quiver.Hom.op_inj (L.fac ⟨op s.pt, Discrete.natTrans fun k =>
          (s.proj k.as).op⟩ ⟨i⟩))
        fun s m hm => Quiver.Hom.op_inj (L.uniq ⟨op s.pt, Discrete.natTrans fun k =>
          (s.proj k.as).op⟩ m.op fun k => Quiver.Hom.unop_inj (hm k.as))
    exact ⟨isLimitFanMkObjOfIsLimit R _ _ H⟩
  · obtain ⟨κ⟩ := nonempty_iso_conervePowers hΦ
    exact ⟨Functor.isoWhiskerRight κ U⟩

/-- **Augmented Čech nerves in the nerve of a category**: the augmentation is the morphism and
the terms are the iterated fibre products. -/
theorem isAugmentedCechNerve_nerveMap_iff_existsUnique {c d : E} (f : c ⟶ d)
    (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ)) ↔
      HasFibreProductTerms Ψ ∧ Nonempty (Arrow.mk (augmentation Ψ) ≅ Arrow.mk f) :=
  ⟨fun h => ⟨fun n _ g hg => h.existsUnique_lift_nerve n g hg,
      nonempty_arrowIso_augmentation h⟩,
    fun ⟨hΨ, ⟨e⟩⟩ => isAugmentedCechNerve_of_hasFibreProductTerms hΨ e⟩

/-- The empty set and the point among the augmented simplices. -/
abbrev IsLowSimplex (x : AugmentedSimplexCategoryᵒᵖ) : Prop :=
  x = op emptySimplex ∨ x = op pointSimplex

/-- An augmented simplicial object extends its restriction to the empty set and the point. -/
abbrev lowExtension (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    (ObjectProperty.ι IsLowSimplex).RightExtension (ObjectProperty.ι IsLowSimplex ⋙ Ψ) :=
  Functor.RightExtension.mk Ψ (𝟙 _)

/-- A map from the point to `[n]` is the inclusion of a vertex. -/
theorem exists_eq_const (n : ℕ) (φ : pointSimplex ⟶ (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)) :
    ∃ i, φ = WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) :=
  ⟨(show ⦋0⦌ ⟶ ⦋n⦌ from φ).toOrderHom 0,
    WithInitial.incl.congr_map (SimplexCategory.eq_const_of_zero (show ⦋0⦌ ⟶ ⦋n⦌ from φ))⟩

/-- **The terms are iterated fibre products exactly when the augmented simplicial object is a
right Kan extension of its restriction to the empty set and the point.** -/
theorem hasFibreProductTerms_iff_isPointwiseRightKanExtension
    (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    HasFibreProductTerms Ψ ↔ Nonempty (lowExtension Ψ).IsPointwiseRightKanExtension := by
  let L := ObjectProperty.ι IsLowSimplex
  constructor
  · intro hΨ
    refine ⟨fun Y => ?_⟩
    obtain ⟨X⟩ := Y
    let atEmpty : StructuredArrow (op X) L :=
      StructuredArrow.mk (Y := (⟨op emptySimplex, Or.inl rfl⟩ :
        ObjectProperty.FullSubcategory IsLowSimplex)) (WithInitial.starInitial.to X).op
    rcases X with m | _
    swap
    · refine { lift := fun s => s.π.app atEmpty, fac := fun s A => ?_, uniq := fun s m hm => ?_ }
      · obtain ⟨⟨⟨⟩⟩, ⟨⟨a⟩, ha⟩, φ⟩ := A
        rcases ha with ha | ha
        · obtain rfl : a = emptySimplex := Opposite.op_injective ha
          obtain rfl : φ = (WithInitial.starInitial.to _).op :=
            Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
          refine (congrArg (s.π.app atEmpty ≫ ·) ?_).trans (Category.comp_id _)
          exact (Category.comp_id _).trans ((congrArg Ψ.map (Quiver.Hom.unop_inj
            (WithInitial.starInitial.hom_ext _ _))).trans (Ψ.map_id _))
        · obtain rfl : a = pointSimplex := Opposite.op_injective ha
          exact φ.unop.elim
      · refine Eq.trans ?_ (hm atEmpty)
        refine ((congrArg (m ≫ ·) ?_).trans (Category.comp_id m)).symm
        exact (Category.comp_id _).trans ((congrArg Ψ.map (Quiver.Hom.unop_inj
            (WithInitial.starInitial.hom_ext _ _))).trans (Ψ.map_id _))
    obtain ⟨n⟩ := m
    let atVertex (i : Fin (n + 1)) : StructuredArrow (op (WithInitial.of ⦋n⦌)) L :=
      StructuredArrow.mk (Y := (⟨op pointSimplex, Or.inr rfl⟩ :
        ObjectProperty.FullSubcategory IsLowSimplex))
        (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op
    let toEmpty (i : Fin (n + 1)) : atVertex i ⟶ atEmpty :=
      StructuredArrow.homMk (ObjectProperty.homMk (WithInitial.starInitial.to pointSimplex).op)
        (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))
    have compat : ∀ (s : Cone (StructuredArrow.proj (op (WithInitial.of ⦋n⦌)) L ⋙ L ⋙ Ψ)) i,
        s.π.app (atVertex i) ≫ augmentation Ψ = s.π.app atEmpty := fun s i =>
      s.w (toEmpty i)
    have key : ∀ s : Cone (StructuredArrow.proj (op (WithInitial.of ⦋n⦌)) L ⋙ L ⋙ Ψ),
        ∃! h : s.pt ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)),
          ∀ i, h ≫ vertexProjection Ψ n i = s.π.app (atVertex i) := fun s =>
      hΨ n s.pt _ fun i j => (compat s i).trans (compat s j).symm
    refine { lift := fun s => (key s).choose, fac := fun s A => ?_, uniq := fun s m hm => ?_ }
    · obtain ⟨⟨⟨⟩⟩, ⟨⟨a⟩, ha⟩, φ⟩ := A
      rcases ha with ha | ha
      · obtain rfl : a = emptySimplex := Opposite.op_injective ha
        obtain rfl : φ = (WithInitial.starInitial.to _).op :=
          Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)
        refine (congrArg ((key s).choose ≫ ·) (?_ : _ = vertexProjection Ψ n 0 ≫
          augmentation Ψ)).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ augmentation Ψ) ((key s).choose_spec.1 0)).trans (compat s 0)))
        exact (Category.comp_id _).trans ((congrArg Ψ.map (Quiver.Hom.unop_inj
          (WithInitial.starInitial.hom_ext _ _))).trans (Ψ.map_comp _ _))
      · obtain rfl : a = pointSimplex := Opposite.op_injective ha
        obtain ⟨i, hi⟩ := exists_eq_const n φ.unop
        obtain rfl : φ = (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op :=
          Quiver.Hom.unop_inj hi
        exact (congrArg ((key s).choose ≫ ·) (Category.comp_id _)).trans
          ((key s).choose_spec.1 i)
    · exact (key s).choose_spec.2 m fun i =>
        (congrArg (m ≫ ·) (Category.comp_id _)).symm.trans (hm (atVertex i))
  · rintro ⟨hK⟩ n T g hg
    let H := hK (op (WithInitial.of ⦋n⦌))
    let val : ∀ (a : AugmentedSimplexCategory) (_ : IsLowSimplex (op a))
        (_ : op (WithInitial.of ⦋n⦌) ⟶ op a), (T ⟶ Ψ.obj (op a)) := fun a ha φ =>
      match a, ha, φ with
      | WithInitial.star, _, _ => g 0 ≫ augmentation Ψ
      | WithInitial.of m, ha, φ => g ((show m ⟶ ⦋n⦌ from φ.unop).toOrderHom 0) ≫
          eqToHom (congrArg Ψ.obj (ha.resolve_left nofun).symm)
    have hval : ∀ (i : Fin (n + 1)) (h : IsLowSimplex (op pointSimplex)),
        val pointSimplex h (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op = g i :=
      fun i h => Category.comp_id _
    let c : Cone (StructuredArrow.proj (op (WithInitial.of ⦋n⦌)) L ⋙ L ⋙ Ψ) :=
      { pt := T
        π :=
          { app := fun A => val A.right.obj.unop A.right.property A.hom
            naturality := fun A B u => by
              obtain ⟨⟨⟨⟩⟩, ⟨⟨a⟩, ha⟩, φ⟩ := A
              obtain ⟨⟨⟨⟩⟩, ⟨⟨b⟩, hb⟩, ψ⟩ := B
              have hu : φ ≫ L.map u.right = ψ := StructuredArrow.w u
              change 𝟙 T ≫ val b hb ψ = val a ha φ ≫ Ψ.map u.right.hom
              rw [Category.id_comp]
              rcases ha with ha' | ha' <;> rcases hb with hb' | hb'
              · obtain rfl : a = emptySimplex := Opposite.op_injective ha'
                obtain rfl : b = emptySimplex := Opposite.op_injective hb'
                rw [show u.right.hom = 𝟙 _ from
                  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _), Ψ.map_id]
                exact (Category.comp_id _).symm
              · obtain rfl : a = emptySimplex := Opposite.op_injective ha'
                obtain rfl : b = pointSimplex := Opposite.op_injective hb'
                exact u.right.hom.unop.elim
              · obtain rfl : a = pointSimplex := Opposite.op_injective ha'
                obtain rfl : b = emptySimplex := Opposite.op_injective hb'
                obtain ⟨i, hi⟩ := exists_eq_const n φ.unop
                obtain rfl : φ = (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op :=
                  Quiver.Hom.unop_inj hi
                rw [show u.right.hom = (WithInitial.starInitial.to pointSimplex).op from
                  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _), hval i (Or.inr rfl)]
                exact hg 0 i
              · obtain rfl : a = pointSimplex := Opposite.op_injective ha'
                obtain rfl : b = pointSimplex := Opposite.op_injective hb'
                obtain ⟨i, hi⟩ := exists_eq_const n φ.unop
                obtain rfl : φ = (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op :=
                  Quiver.Hom.unop_inj hi
                have e : u.right.hom = 𝟙 _ := by
                  obtain ⟨k, hk⟩ := exists_eq_const 0 u.right.hom.unop
                  exact Quiver.Hom.unop_inj (hk.trans ((congrArg WithInitial.incl.map
                    (Subsingleton.elim _ (𝟙 _))).trans (WithInitial.incl.map_id _)))
                obtain rfl : ψ = _ := hu.symm.trans ((congrArg (_ ≫ ·) e).trans (Category.comp_id _))
                rw [e, Ψ.map_id, hval i (Or.inr rfl)]
                exact (Category.comp_id _).symm } }
    refine ⟨H.lift c, fun i => ?_, fun h hh => ?_⟩
    · refine (congrArg (H.lift c ≫ ·) (Category.comp_id _).symm).trans ?_
      exact (H.fac c (StructuredArrow.mk (Y := (⟨op pointSimplex, Or.inr rfl⟩ :
        ObjectProperty.FullSubcategory IsLowSimplex))
        (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op)).trans (hval i (Or.inr rfl))
    · refine H.uniq c h fun A => ?_
      obtain ⟨⟨⟨⟩⟩, ⟨⟨a⟩, ha⟩, φ⟩ := A
      refine (congrArg (h ≫ ·) (Category.comp_id _)).trans ?_
      rcases ha with ha' | ha'
      · obtain rfl : a = emptySimplex := Opposite.op_injective ha'
        refine (congrArg (fun p => h ≫ Ψ.map p) (show φ =
          (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op ≫
            (WithInitial.starInitial.to pointSimplex).op from
              Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))).trans
          ((congrArg (h ≫ ·) (Ψ.map_comp _ _)).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ augmentation Ψ) (hh 0))
      · obtain rfl : a = pointSimplex := Opposite.op_injective ha'
        obtain ⟨i, hi⟩ := exists_eq_const n φ.unop
        obtain rfl : φ = (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op :=
          Quiver.Hom.unop_inj hi
        exact (hh i).trans (hval i (Or.inr rfl)).symm

/-- The map of the terms given by a map of simplices. -/
abbrev augmentedFaceMap (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) {k n : ℕ} (a : ⦋k⦌ ⟶ ⦋n⦌) :
    Ψ.obj (op (WithInitial.of ⦋n⦌)) ⟶ Ψ.obj (op (WithInitial.of ⦋k⦌)) :=
  Ψ.map (WithInitial.incl.map a).op

/-- The vertices of a face are vertices of the simplex. -/
theorem augmentedFaceMap_vertexProjection (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) {k n : ℕ}
    (a : ⦋k⦌ ⟶ ⦋n⦌) (i : Fin (k + 1)) :
    augmentedFaceMap Ψ a ≫ vertexProjection Ψ k i = vertexProjection Ψ n (a.toOrderHom i) := by
  exact (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (Quiver.Hom.unop_inj
    ((WithInitial.incl.map_comp _ _).symm.trans
      (congrArg WithInitial.incl.map (SimplexCategory.const_comp _ _ _)))))

/-- All vertices of a term lie over one map to the term at the empty set. -/
theorem vertexProjection_augmentation (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) (n : ℕ)
    (i j : Fin (n + 1)) :
    vertexProjection Ψ n i ≫ augmentation Ψ = vertexProjection Ψ n j ≫ augmentation Ψ :=
  (Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map (Quiver.Hom.unop_inj
    (WithInitial.starInitial.hom_ext _ _))).trans (Ψ.map_comp _ _))

/-- **The terms are iterated fibre products exactly when the square at `[1]` is a fibre product
and the underlying simplicial object is a groupoid object.** -/
theorem hasFibreProductTerms_iff_groupoidSquares (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    HasFibreProductTerms Ψ ↔
      IsPullback (vertexProjection Ψ 1 0) (vertexProjection Ψ 1 1) (augmentation Ψ)
          (augmentation Ψ) ∧
        ∀ ⦃n k l : ℕ⦄ (a : ⦋k⦌ ⟶ ⦋n⦌) (b : ⦋l⦌ ⟶ ⦋n⦌) (i : Fin (k + 1)) (j : Fin (l + 1)),
          Mono a → Mono b → Set.range a.toOrderHom ∪ Set.range b.toOrderHom = Set.univ →
          Set.range a.toOrderHom ∩ Set.range b.toOrderHom = {a.toOrderHom i} →
          a.toOrderHom i = b.toOrderHom j →
          IsPullback (augmentedFaceMap Ψ a) (augmentedFaceMap Ψ b) (vertexProjection Ψ k i)
            (vertexProjection Ψ l j) := by
  constructor
  · intro hΨ
    have hext : ∀ {n : ℕ} {T : E} (h h' : T ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌))),
        (∀ m, h ≫ vertexProjection Ψ n m = h' ≫ vertexProjection Ψ n m) → h = h' :=
      fun {n T} h h' e => (hΨ n T (fun m => h ≫ vertexProjection Ψ n m) fun p q => by
        rw [Category.assoc, Category.assoc, vertexProjection_augmentation]).unique
          (fun _ => rfl) fun m => (e m).symm
    constructor
    · have hs : ∀ s : PullbackCone (augmentation Ψ) (augmentation Ψ), ∀ p q : Fin 2,
          ![s.fst, s.snd] p ≫ augmentation Ψ = ![s.fst, s.snd] q ≫ augmentation Ψ := fun s p q => by
        fin_cases p <;> fin_cases q <;> first
          | rfl
          | (exact s.condition)
          | (exact s.condition.symm)
      exact ⟨⟨vertexProjection_augmentation Ψ 1 0 1⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s => (hΨ 1 s.pt ![s.fst, s.snd] (hs s)).choose)
        (fun s => (hΨ 1 s.pt ![s.fst, s.snd] (hs s)).choose_spec.1 0)
        (fun s => (hΨ 1 s.pt ![s.fst, s.snd] (hs s)).choose_spec.1 1)
        fun s m hm₀ hm₁ => (hΨ 1 s.pt ![s.fst, s.snd] (hs s)).choose_spec.2 m
          (Fin.forall_fin_two.2 ⟨hm₀, hm₁⟩)⟩⟩
    intro n k l a b i j ha hb hu hi hij
    have hinja : Function.Injective a.toOrderHom := SimplexCategory.mono_iff_injective.1 ha
    have hinjb : Function.Injective b.toOrderHom := SimplexCategory.mono_iff_injective.1 hb
    have w : augmentedFaceMap Ψ a ≫ vertexProjection Ψ k i = augmentedFaceMap Ψ b ≫ vertexProjection Ψ l j := by
      rw [augmentedFaceMap_vertexProjection, augmentedFaceMap_vertexProjection, hij]
    have key : ∀ s : PullbackCone (vertexProjection Ψ k i) (vertexProjection Ψ l j),
        ∃ h : s.pt ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)),
          h ≫ augmentedFaceMap Ψ a = s.fst ∧ h ≫ augmentedFaceMap Ψ b = s.snd := fun s => by
      classical
      have hmem : ∀ m : Fin (n + 1), (¬ ∃ p, a.toOrderHom p = m) → ∃ q, b.toOrderHom q = m :=
        fun m hm => ((Set.mem_union m _ _).1 (hu.symm ▸ Set.mem_univ m)).resolve_left hm
      let g : Fin (n + 1) → (s.pt ⟶ Ψ.obj (op pointSimplex)) := fun m =>
        if hp : ∃ p, a.toOrderHom p = m then s.fst ≫ vertexProjection Ψ k hp.choose
        else s.snd ≫ vertexProjection Ψ l (hmem m hp).choose
      have hga : ∀ p, g (a.toOrderHom p) = s.fst ≫ vertexProjection Ψ k p := fun p => by
        have hp : ∃ p', a.toOrderHom p' = a.toOrderHom p := ⟨p, rfl⟩
        simp only [g, dif_pos hp, hinja hp.choose_spec]
      have hgb : ∀ q, g (b.toOrderHom q) = s.snd ≫ vertexProjection Ψ l q := fun q => by
        by_cases hp : ∃ p, a.toOrderHom p = b.toOrderHom q
        · obtain ⟨p, hp⟩ := hp
          have hm : b.toOrderHom q = a.toOrderHom i :=
            Set.mem_singleton_iff.1 (hi ▸ ⟨⟨p, hp⟩, ⟨q, rfl⟩⟩)
          rw [hm, hga, show q = j from hinjb (hm.trans hij)]
          exact s.condition
        · simp only [g, dif_neg hp, hinjb (hmem _ hp).choose_spec]
      have hg : ∀ p q, g p ≫ augmentation Ψ = g q ≫ augmentation Ψ := by
        have h₁ : ∀ m, g m ≫ augmentation Ψ =
            (s.fst ≫ vertexProjection Ψ k i) ≫ augmentation Ψ := fun m => by
          rcases (Set.mem_union m _ _).1 (hu.symm ▸ Set.mem_univ m) with ⟨p, rfl⟩ | ⟨q, rfl⟩
          · rw [hga, Category.assoc, Category.assoc, vertexProjection_augmentation]
          · rw [hgb, s.condition, Category.assoc, Category.assoc,
              vertexProjection_augmentation Ψ l q j]
        exact fun p q => (h₁ p).trans (h₁ q).symm
      obtain ⟨h, hh, -⟩ := hΨ n _ g hg
      refine ⟨h, hext _ _ fun p => ?_, hext _ _ fun q => ?_⟩
      · rw [Category.assoc, augmentedFaceMap_vertexProjection]
        exact (hh _).trans (hga p)
      · rw [Category.assoc, augmentedFaceMap_vertexProjection]
        exact (hh _).trans (hgb q)
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (key s).choose)
      (fun s => (key s).choose_spec.1) (fun s => (key s).choose_spec.2) fun s m hm₀ hm₁ =>
        hext _ _ fun p => ?_⟩⟩
    rcases (Set.mem_union p _ _).1 (hu.symm ▸ Set.mem_univ p) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [← augmentedFaceMap_vertexProjection Ψ a, ← Category.assoc, ← Category.assoc, hm₀,
        (key s).choose_spec.1]
    · rw [← augmentedFaceMap_vertexProjection Ψ b, ← Category.assoc, ← Category.assoc, hm₁,
        (key s).choose_spec.2]
  · rintro ⟨hsq, hgr⟩ n
    induction n with
    | zero =>
      intro T g _
      have hid : vertexProjection Ψ 0 0 = 𝟙 _ := (congrArg Ψ.map (congrArg Quiver.Hom.op
        ((congrArg WithInitial.incl.map (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))
          ).trans (WithInitial.incl.map_id _)))).trans (Ψ.map_id _)
      refine ⟨g 0, fun p => ?_, fun h hh => ?_⟩
      · obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (g 0 ≫ ·) hid).trans (Category.comp_id _)
      · exact ((congrArg (h ≫ ·) hid).trans (Category.comp_id _)).symm.trans (hh 0)
    | succ n ih =>
      intro T g hg
      let a : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
      let b : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk
        ⟨![(Fin.last n).castSucc, Fin.last (n + 1)], Fin.monotone_iff_le_succ.2 fun p => by
          fin_cases p; exact Fin.le_last _⟩
      have hm : ∀ {k : ℕ} (c : ⦋k⦌ ⟶ ⦋n + 1⦌), StrictMono c.toOrderHom → Mono c := fun c hc =>
        SimplexCategory.mono_iff_injective.2 hc.injective
      have hb₀ : b.toOrderHom 0 = (Fin.last n).castSucc := rfl
      have hb₁ : b.toOrderHom 1 = Fin.last (n + 1) := rfl
      have hp := hgr a b (Fin.last n) 0 (hm a Fin.strictMono_castSucc)
        (hm b (Fin.strictMono_iff_lt_succ.2 fun p => by
          fin_cases p; exact Fin.castSucc_lt_last _))
        (by
          ext m
          simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
          induction m using Fin.lastCases with
          | last => exact Or.inr ⟨1, rfl⟩
          | cast m => exact Or.inl ⟨m, rfl⟩)
        (by
          ext m
          constructor
          · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
            change p.castSucc = (Fin.last n).castSucc
            fin_cases q
            · exact hq.symm.trans rfl
            · exact absurd hq.symm (Fin.castSucc_lt_last p).ne
          · rintro rfl
            exact ⟨⟨_, rfl⟩, ⟨0, rfl⟩⟩) rfl
      obtain ⟨u, hu, hu'⟩ := ih T (fun p => g p.castSucc) fun p q => hg _ _
      let v := hsq.lift (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) (hg _ _)
      have hv₀ : v ≫ vertexProjection Ψ 1 0 = g (Fin.last n).castSucc := hsq.lift_fst _ _ _
      have hv₁ : v ≫ vertexProjection Ψ 1 1 = g (Fin.last (n + 1)) := hsq.lift_snd _ _ _
      let h := hp.lift u v ((hu (Fin.last n)).trans hv₀.symm)
      refine ⟨h, fun p => ?_, fun h' hh' => hp.hom_ext ?_ ?_⟩
      · induction p using Fin.lastCases with
        | last =>
          rw [← hb₁, ← augmentedFaceMap_vertexProjection Ψ b, ← Category.assoc, hp.lift_snd]
          exact hv₁
        | cast p =>
          change h ≫ vertexProjection Ψ (n + 1) (a.toOrderHom p) = _
          rw [← augmentedFaceMap_vertexProjection Ψ a, ← Category.assoc, hp.lift_fst]
          exact hu p
      · rw [hp.lift_fst]
        refine hu' _ fun p => ?_
        rw [Category.assoc, augmentedFaceMap_vertexProjection]
        exact hh' _
      · rw [hp.lift_snd]
        refine hsq.hom_ext ?_ ?_
        · rw [Category.assoc, augmentedFaceMap_vertexProjection, hv₀]
          exact hh' _
        · rw [Category.assoc, augmentedFaceMap_vertexProjection, hv₁]
          exact hh' _

/-- In particular the term at `[1]` is the fibre product of the term at `[0]` with itself over
the term at the empty set. -/
theorem isPullback_of_isAugmentedCechNerve {c d : E} {f : c ⟶ d}
    {Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E}
    (h : IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f)
      (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ))) :
    IsPullback (vertexProjection Ψ 1 0) (vertexProjection Ψ 1 1) (augmentation Ψ)
      (augmentation Ψ) :=
  ((hasFibreProductTerms_iff_groupoidSquares Ψ).1
    ((isAugmentedCechNerve_nerveMap_iff_existsUnique f Ψ).1 h).1).1

/-- An augmented simplicial object of the nerve of a category is an augmented Čech nerve of `f`
exactly when it is a right Kan extension of its restriction to the empty set and the point and
its augmentation is `f`. -/
theorem isAugmentedCechNerve_nerveMap_iff_rightKanExtension {c d : E} (f : c ⟶ d)
    (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ)) ↔
      Nonempty (lowExtension Ψ).IsPointwiseRightKanExtension ∧
        Nonempty (Arrow.mk (augmentation Ψ) ≅ Arrow.mk f) := by
  rw [isAugmentedCechNerve_nerveMap_iff_existsUnique,
    hasFibreProductTerms_iff_isPointwiseRightKanExtension]

/-- The terms are iterated pushouts of copies of the term at `[0]` under the term at the empty
set. -/
def HasPushoutTerms (Φ : AugmentedSimplexCategory ⥤ E) : Prop :=
  ∀ (n : ℕ) (T : E) (g : Fin (n + 1) → (Φ.obj pointSimplex ⟶ T)),
    (∀ i j, Φ.map (WithInitial.starInitial.to pointSimplex) ≫ g i =
      Φ.map (WithInitial.starInitial.to pointSimplex) ≫ g j) →
      ∃! h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T,
        ∀ i, Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ h = g i

/-- An augmented Čech nerve depends on the edge only through its simplex. -/
theorem isAugmentedCechNerve_of_edge_eq {C : SSet.{u}} {c d c' d' : C _⦋0⦌} {f : Edge c d}
    {f' : Edge c' d'} (h : f.edge = f'.edge)
    {X : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C} (hX : IsAugmentedCechNerve f X) :
    IsAugmentedCechNerve f' X := by
  obtain rfl : c = c' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : d = d' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  rwa [SSet.Edge.ext h.symm]

/-- In the nerve of a category an augmented Čech conerve of `φ` is an augmented Čech nerve of
`φ.op` in the nerve of the opposite category. -/
theorem isAugmentedCechConerve_iff_op {a b : E} (φ : a ⟶ b) (Φ : AugmentedSimplexCategory ⥤ E) :
    IsAugmentedCechConerve (D := nerve E) (nerve.edgeMk φ)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) ↔
      IsAugmentedCechNerve (D := nerve Eᵒᵖ) (nerve.edgeMk φ.op)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ.op)) := by
  let I := nerveOppositeIso E
  have hI : nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ.op) ≫ I.hom =
      oppositeAugmentedObject (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) := rfl
  have he : ((nerve.edgeMk φ.op).map I.hom).edge = (opEdge (nerve.edgeMk φ)).edge :=
    congrArg opObjEquiv.symm (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  constructor
  · intro h
    have h' := IsAugmentedCechNerve.map_iso I.symm h
    rw [Iso.symm_hom, ← hI, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    refine isAugmentedCechNerve_of_edge_eq ?_ h'
    exact ((congrArg (I.inv.app (op ⦋1⦌)) he).symm.trans
      (congrArg (fun ψ : nerve Eᵒᵖ ⟶ nerve Eᵒᵖ => ψ.app (op ⦋1⦌) (nerve.edgeMk φ.op).edge)
        I.hom_inv_id))
  · intro h
    have h' := isAugmentedCechNerve_of_edge_eq he (IsAugmentedCechNerve.map_iso I h)
    rw [hI] at h'
    exact h'

/-- **Augmented Čech conerves in the nerve of a category**: the augmentation is the morphism and
the terms are the iterated pushouts. -/
theorem isAugmentedCechConerve_nerveMap_iff_existsUnique {a b : E} (φ : a ⟶ b)
    (Φ : AugmentedSimplexCategory ⥤ E) :
    IsAugmentedCechConerve (D := nerve E) (nerve.edgeMk φ)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) ↔
      HasPushoutTerms Φ ∧
        Nonempty (Arrow.mk φ ≅ Arrow.mk (Φ.map (WithInitial.starInitial.to pointSimplex))) := by
  refine ⟨fun h => ⟨fun n _ g hg => h.existsUnique_desc_nerve n g hg, h.nonempty_arrowIso_nerve⟩,
    fun ⟨hΦ, ⟨e⟩⟩ => (isAugmentedCechConerve_iff_op φ Φ).2 ?_⟩
  refine (isAugmentedCechNerve_nerveMap_iff_existsUnique φ.op Φ.op).2 ⟨fun n T g hg => ?_, ?_⟩
  · obtain ⟨k, hk, hu⟩ := hΦ n T.unop (fun i => (g i).unop)
      fun i j => congrArg Quiver.Hom.unop (hg i j)
    exact ⟨k.op, fun i => congrArg Quiver.Hom.op (hk i), fun k' hk' =>
      congrArg Quiver.Hom.op (hu k'.unop fun i => congrArg Quiver.Hom.unop (hk' i))⟩
  · exact ⟨Arrow.isoMk (Arrow.rightFunc.mapIso e).op (Arrow.leftFunc.mapIso e).op
      (congrArg Quiver.Hom.op e.hom.w.symm)⟩

/-- In particular the term at `[1]` of an augmented Čech conerve is the pushout of the term at
`[0]` with itself under the term at the empty set. -/
theorem isPushout_of_isAugmentedCechConerve {a b : E} {φ : a ⟶ b}
    {Φ : AugmentedSimplexCategory ⥤ E}
    (h : IsAugmentedCechConerve (D := nerve E) (nerve.edgeMk φ)
      (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ))) :
    IsPushout (Φ.map (WithInitial.starInitial.to pointSimplex))
      (Φ.map (WithInitial.starInitial.to pointSimplex))
      (Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
      (Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) :=
  (isPullback_of_isAugmentedCechNerve ((isAugmentedCechConerve_iff_op φ Φ).1 h)).unop

end Characterisation

section Uniqueness

variable {C : SSet.{u}}

/-- An augmented simplicial object naturally equivalent to an augmented Čech nerve is one. -/
theorem isAugmentedCechNerve_of_areNaturallyEquivalent [Quasicategory C] {c d : C _⦋0⦌}
    {f : Edge c d} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (h : AreNaturallyEquivalent X Y) :
    IsAugmentedCechNerve f Y := by
  obtain ⟨F, hF, hFX⟩ := hX
  exact ⟨F, hF, hFX.trans h⟩

/-- **An augmented Čech nerve is determined by its morphism**: in every quasicategory two of one
morphism induce isomorphic functors to the homotopy category. -/
theorem isAugmentedCechNerve_unique [Quasicategory C] {c d : C _⦋0⦌} {f : Edge c d}
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (hY : IsAugmentedCechNerve f Y) :
    Nonempty ((SSet.hoFunctor.map X).toFunctor ≅ (SSet.hoFunctor.map Y).toFunctor) :=
  hX.nonempty_iso_hoFunctor hY

/-- So their values are equivalent at every finite ordinal. -/
theorem isAugmentedCechNerve_values_equivalent [Quasicategory C] {c d : C _⦋0⦌} {f : Edge c d}
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (hY : IsAugmentedCechNerve f Y)
    (x : (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)) _⦋0⦌) :
    ∃ e : Edge (X.app _ x) (Y.app _ x), IsInvertibleEdge e := by
  obtain ⟨θ⟩ := isAugmentedCechNerve_unique hX hY
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (θ.app (hoObj x)).hom
  exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ (θ.app (hoObj x)).isIso_hom)⟩

/-- In the nerve of a category any two augmented Čech nerves of one morphism are isomorphic. -/
theorem isAugmentedCechNerve_unique_nerve {c d : D} {f : c ⟶ d}
    {X Y : AsSmall.{u} AugmentedSimplexCategoryᵒᵖ ⥤ D}
    (hX : IsAugmentedCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap X))
    (hY : IsAugmentedCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap Y)) :
    Nonempty (X ≅ Y) := by
  obtain ⟨G, hG, ⟨i⟩⟩ := (isAugmentedCechNerve_iff_exists_power f X).1 hX
  obtain ⟨G', hG', ⟨i'⟩⟩ := (isAugmentedCechNerve_iff_exists_power f Y).1 hY
  obtain ⟨j⟩ := isPowerFunctor_unique hG hG'
  exact ⟨i.symm ≪≫ Functor.isoWhiskerLeft AsSmall.down (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight j _)) ≪≫ i'⟩

/-- Reading in the opposite ∞-category is undone by reading backwards again: natural equivalence
of the opposites is natural equivalence of the augmented cosimplicial objects. -/
theorem areNaturallyEquivalent_of_oppositeAugmentedObject [Quasicategory C]
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (h : AreNaturallyEquivalent (oppositeAugmentedObject Y) (oppositeAugmentedObject X)) :
    AreNaturallyEquivalent X Y := by
  have h' := (h.op.comp_left augmentedReverse).comp_right (opFunctorCompOpFunctorIso.hom.app C)
  simpa only [Category.assoc, augmentedReverse_oppositeAugmentedObject] using! h'

/-- **An augmented Čech conerve is determined by its morphism**: in every quasicategory two of
one morphism induce isomorphic functors to the homotopy category. -/
theorem isAugmentedCechConerve_unique [Quasicategory C] {a b : C _⦋0⦌} {f : Edge a b}
    {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) (hY : IsAugmentedCechConerve f Y) :
    Nonempty ((SSet.hoFunctor.map X).toFunctor ≅ (SSet.hoFunctor.map Y).toFunctor) :=
  hX.nonempty_iso_hoFunctor hY

/-- Two augmented Čech nerves of one morphism of a quasicategory are naturally equivalent, so
with `isAugmentedCechNerve_of_areNaturallyEquivalent` they form one class of equivalence. -/
theorem isAugmentedCechNerve_unique_up_to_equivalence [Quasicategory C] {c d : C _⦋0⦌}
    {f : Edge c d} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ) ⟶ C}
    (hX : IsAugmentedCechNerve f X) (hY : IsAugmentedCechNerve f Y) :
    AreNaturallyEquivalent X Y :=
  FurtherTheory.AugmentedCechNerve.areNaturallyEquivalent_of_isAugmentedCechNerve hX hY

/-- Two augmented Čech conerves of one morphism of a quasicategory are naturally equivalent. -/
theorem isAugmentedCechConerve_unique_up_to_equivalence [Quasicategory C] {a b : C _⦋0⦌}
    {f : Edge a b} {X Y : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}
    (hX : IsAugmentedCechConerve f X) (hY : IsAugmentedCechConerve f Y) :
    AreNaturallyEquivalent X Y :=
  FurtherTheory.AugmentedCechNerve.areNaturallyEquivalent_of_isAugmentedCechConerve hX hY

/-- An augmented cosimplicial object read in the opposite has the same value at every finite
ordinal and reverses every arrow. -/
theorem oppositeAugmentedObject_values (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C)
    {x y : AugmentedSimplexCategory} (g : x ⟶ y) :
    (oppositeAugmentedObject X).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op x))) =
        opObjEquiv.symm (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))) ∧
      ((nerve.edgeMk (AsSmall.up.map g.op)).map (oppositeAugmentedObject X)).edge =
        (opEdge ((nerve.edgeMk (AsSmall.up.map g)).map X)).edge :=
  ⟨oppositeAugmentedObject_app_vertex X x, edge_oppositeAugmentedObject X g⟩

/-- In every quasicategory an augmented Čech conerve of `f : a → b` has values equivalent to `a`
at the empty set and to `b` at the point, and the class of its augmentation is that of `f`. -/
theorem isAugmentedCechConerve_augmentation [Quasicategory C] {a b : C _⦋0⦌} {f : Edge a b}
    {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C} (hX : IsAugmentedCechConerve f X) :
    ∃ (p : Edge a (X.app _ (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))))
      (q : Edge b (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))))),
      IsInvertibleEdge p ∧ IsInvertibleEdge q ∧
        Truncated.HomotopyCategory.homMk p.toTruncated ≫
            Truncated.HomotopyCategory.homMk (augmentationEdge.map X).toTruncated =
          Truncated.HomotopyCategory.homMk f.toTruncated ≫
            Truncated.HomotopyCategory.homMk q.toTruncated :=
  hX.exists_homMk_augmentation

end Uniqueness

section Comparison

variable {E : Type u} [SmallCategory E]

/-- Mathlib's augmented Čech nerve of a morphism with iterated fibre products, as a functor on the
augmented simplex category, is an augmented Čech nerve in the nerve of the category. -/
theorem isAugmentedCechNerve_augmentedCechNerve (f : Arrow E)
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom] :
    IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f.hom) (nerveMap (AsSmall.down.{0, 0, u} ⋙
      AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj
        f.augmentedCechNerve)) := by
  let Ψ := AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj f.augmentedCechNerve
  let p (n : ℕ) (i : Fin (n + 1)) : Ψ.obj (op (WithInitial.of ⦋n⦌)) ⟶ f.left :=
    WidePullback.π (fun _ : Fin (n + 1) => f.hom) i
  let b (n : ℕ) : Ψ.obj (op (WithInitial.of ⦋n⦌)) ⟶ f.right :=
    WidePullback.base (fun _ : Fin (n + 1) => f.hom)
  have hb : augmentation Ψ = b 0 := rfl
  have hv (n : ℕ) (i : Fin (n + 1)) : vertexProjection Ψ n i ≫ p 0 0 = p n i :=
    WidePullback.lift_π _ _ _ _ _
  have hvb (n : ℕ) (i : Fin (n + 1)) : vertexProjection Ψ n i ≫ b 0 = b n :=
    WidePullback.lift_base _ _ _ _
  have hp (n : ℕ) (i : Fin (n + 1)) : p n i ≫ f.hom = b n := WidePullback.π_arrow _ _
  have ext (n : ℕ) {T : E} (g h : T ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)))
      (h₁ : ∀ i, g ≫ p n i = h ≫ p n i) (h₂ : g ≫ b n = h ≫ b n) : g = h :=
    WidePullback.hom_ext _ _ _ h₁ h₂
  refine (isAugmentedCechNerve_nerveMap_iff_existsUnique f.hom Ψ).2 ⟨fun n T g hg => ?_, ⟨?_⟩⟩
  · rw [hb] at hg
    let h : T ⟶ Ψ.obj (op (WithInitial.of ⦋n⦌)) :=
      WidePullback.lift (g 0 ≫ b 0) (fun i => g i ≫ p 0 0) fun i =>
        (Category.assoc _ _ _).trans ((congrArg (g i ≫ ·) (hp 0 0)).trans (hg i 0))
    have h₁ (i : Fin (n + 1)) : h ≫ p n i = g i ≫ p 0 0 := WidePullback.lift_π _ _ _ _ _
    have h₂ : h ≫ b n = g 0 ≫ b 0 := WidePullback.lift_base _ _ _ _
    refine ⟨h, fun i => ext 0 _ _ (fun j => ?_) ?_, fun k hk => ext n _ _ (fun i => ?_) ?_⟩
    · rw [Subsingleton.elim (α := Fin 1) j 0, Category.assoc, hv, h₁]
    · exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (hvb n i)).trans (h₂.trans (hg 0 i)))
    · rw [h₁, ← hk, Category.assoc, hv]
    · rw [h₂, ← hk 0, Category.assoc, hvb]
  · let s : f.left ⟶ Ψ.obj (op pointSimplex) :=
      WidePullback.lift f.hom (fun _ : Fin 1 => 𝟙 _) fun _ => Category.id_comp _
    have hs : s ≫ p 0 0 = 𝟙 _ := WidePullback.lift_π _ _ _ _ _
    refine Arrow.isoMk ⟨p 0 0, s, ext 0 _ _ (fun j => ?_) ?_, hs⟩ (Iso.refl _) ?_
    · rw [Subsingleton.elim (α := Fin 1) j 0, Category.assoc, hs]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, ← hp 0 0, ← Category.assoc s, hs, Category.id_comp, Category.id_comp]
    · exact (hp 0 0).trans (Category.comp_id _).symm

/-- **Augmented Čech nerves in the nerve of a category are Mathlib's**: for a morphism with iterated
fibre products they are the augmented simplicial objects isomorphic to its augmented Čech nerve. -/
theorem isAugmentedCechNerve_nerveMap_iff_nonempty_iso (f : Arrow E)
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]
    (Ψ : AugmentedSimplexCategoryᵒᵖ ⥤ E) :
    IsAugmentedCechNerve (D := nerve E) (nerve.edgeMk f.hom)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Ψ)) ↔
      Nonempty (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj Ψ ≅
        f.augmentedCechNerve) := by
  let e := AugmentedSimplexCategory.equivAugmentedSimplicialObject (C := E)
  have h₀ := isAugmentedCechNerve_augmentedCechNerve f
  refine ⟨fun h => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨i⟩ := isAugmentedCechNerve_unique_nerve h h₀
    exact ⟨e.functor.mapIso (Functor.isoWhiskerLeft AsSmall.up i) ≪≫ e.counitIso.app _⟩
  · obtain ⟨G, hG, ⟨j⟩⟩ := (isAugmentedCechNerve_iff_exists_power f.hom _).1 h₀
    exact (isAugmentedCechNerve_iff_exists_power f.hom _).2 ⟨G, hG, ⟨j ≪≫
      Functor.isoWhiskerLeft AsSmall.down ((e.unitIso.app Ψ ≪≫ e.inverse.mapIso i).symm)⟩⟩

/-- Mathlib's augmented Čech conerve of a morphism with iterated pushouts, as a functor on the
augmented simplex category, is an augmented Čech conerve in the nerve of the category. -/
theorem isAugmentedCechConerve_augmentedCechConerve (f : Arrow E)
    [∀ n : ℕ, HasWidePushout.{0} f.left (fun _ : Fin (n + 1) => f.right) fun _ => f.hom] :
    IsAugmentedCechConerve (D := nerve E) (nerve.edgeMk f.hom) (nerveMap (AsSmall.down.{0, 0, u} ⋙
      AugmentedSimplexCategory.equivAugmentedCosimplicialObject.inverse.obj
        f.augmentedCechConerve)) := by
  let Φ := AugmentedSimplexCategory.equivAugmentedCosimplicialObject.inverse.obj
    f.augmentedCechConerve
  let p (n : ℕ) (i : Fin (n + 1)) : f.right ⟶ Φ.obj (WithInitial.of ⦋n⦌) :=
    WidePushout.ι (fun _ : Fin (n + 1) => f.hom) i
  let b (n : ℕ) : f.left ⟶ Φ.obj (WithInitial.of ⦋n⦌) :=
    WidePushout.head (fun _ : Fin (n + 1) => f.hom)
  let v (n : ℕ) (i : Fin (n + 1)) : Φ.obj pointSimplex ⟶ Φ.obj (WithInitial.of ⦋n⦌) :=
    Φ.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
  have hv (n : ℕ) (i : Fin (n + 1)) : p 0 0 ≫ v n i = p n i := WidePushout.ι_desc _ _ _ _ _
  have hvb (n : ℕ) (i : Fin (n + 1)) : b 0 ≫ v n i = b n := WidePushout.head_desc _ _ _ _
  have hp (n : ℕ) (i : Fin (n + 1)) : f.hom ≫ p n i = b n :=
    WidePushout.arrow_ι (fun _ : Fin (n + 1) => f.hom) i
  have ext (n : ℕ) {T : E} (g h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T)
      (h₁ : ∀ i, p n i ≫ g = p n i ≫ h) (h₂ : b n ≫ g = b n ≫ h) : g = h :=
    WidePushout.hom_ext _ _ _ h₁ h₂
  refine (isAugmentedCechConerve_nerveMap_iff_existsUnique f.hom Φ).2 ⟨fun n T g hg => ?_, ⟨?_⟩⟩
  · replace hg (i j : Fin (n + 1)) : b 0 ≫ g i = b 0 ≫ g j := hg i j
    let h : Φ.obj (WithInitial.of ⦋n⦌) ⟶ T :=
      WidePushout.desc (b 0 ≫ g 0) (fun i => p 0 0 ≫ g i) fun i =>
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g i) (hp 0 0)).trans (hg i 0))
    have h₁ (i : Fin (n + 1)) : p n i ≫ h = p 0 0 ≫ g i := WidePushout.ι_desc _ _ _ _ _
    have h₂ : b n ≫ h = b 0 ≫ g 0 := WidePushout.head_desc _ _ _ _
    refine ⟨h, fun i => ext 0 _ _ (fun j => ?_) ?_, fun k hk => ext n _ _ (fun i => ?_) ?_⟩
    · rw [Subsingleton.elim (α := Fin 1) j 0]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (hv n i)).trans (h₁ i))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h) (hvb n i)).trans (h₂.trans (hg 0 i)))
    · rw [h₁, ← hk, ← hv, Category.assoc]
      rfl
    · rw [h₂, ← hk 0, ← hvb n 0, Category.assoc]
      rfl
  · let s : Φ.obj pointSimplex ⟶ f.right :=
      WidePushout.desc f.hom (fun _ : Fin 1 => 𝟙 _) fun _ => Category.comp_id _
    have hs : p 0 0 ≫ s = 𝟙 _ := WidePushout.ι_desc _ _ _ _ _
    refine Arrow.isoMk (Iso.refl _) ⟨p 0 0, s, hs, ext 0 _ _ (fun j => ?_) ?_⟩ ?_
    · rw [Subsingleton.elim (α := Fin 1) j 0, ← Category.assoc, hs]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · rw [← hp 0 0, Category.assoc, ← Category.assoc (p 0 0), hs, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (hp 0 0).symm

/-- **Augmented Čech conerves in the nerve of a category are Mathlib's**: for a morphism with
iterated pushouts they are the augmented cosimplicial objects isomorphic to its augmented Čech
conerve. -/
theorem isAugmentedCechConerve_nerveMap_iff_nonempty_iso (f : Arrow E)
    [∀ n : ℕ, HasWidePushout.{0} f.left (fun _ : Fin (n + 1) => f.right) fun _ => f.hom]
    (Φ : AugmentedSimplexCategory ⥤ E) :
    IsAugmentedCechConerve (D := nerve E) (nerve.edgeMk f.hom)
        (nerveMap (AsSmall.down.{0, 0, u} ⋙ Φ)) ↔
      Nonempty (AugmentedSimplexCategory.equivAugmentedCosimplicialObject.functor.obj Φ ≅
        f.augmentedCechConerve) := by
  let e := AugmentedSimplexCategory.equivAugmentedCosimplicialObject (C := E)
  have h₀ := (isAugmentedCechConerve_iff_op _ _).1 (isAugmentedCechConerve_augmentedCechConerve f)
  rw [isAugmentedCechConerve_iff_op]
  refine ⟨fun h => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨i⟩ := isAugmentedCechNerve_unique_nerve h₀ h
    exact ⟨e.functor.mapIso (NatIso.removeOp (Functor.isoWhiskerLeft AsSmall.up i)) ≪≫
      e.counitIso.app _⟩
  · obtain ⟨G, hG, ⟨j⟩⟩ := (isAugmentedCechNerve_iff_exists_power f.hom.op _).1 h₀
    exact (isAugmentedCechNerve_iff_exists_power f.hom.op _).2 ⟨G, hG, ⟨j ≪≫
      Functor.isoWhiskerLeft AsSmall.down (NatIso.op (e.unitIso.app Φ ≪≫ e.inverse.mapIso i))⟩⟩

end Comparison

section Examples

/-- A map of finite sets with one point more, sent to the first point. -/
def addPoint : Skeleton.{0} ⥤ Skeleton.{0} where
  obj S := Skeleton.mk (S.len + 1)
  map {S T} g := fun x ↦ ⟨(Fin.cases (motive := fun _ ↦ Fin (T.len + 1)) 0
    (fun i ↦ ((g ⟨i⟩).down : Fin T.len).succ) (x.down : Fin (S.len + 1)) : Fin (T.len + 1))⟩
  map_id S := funext fun x ↦ by
    obtain ⟨x⟩ := x
    induction x using Fin.cases <;> rfl
  map_comp g h := funext fun x ↦ by
    obtain ⟨x⟩ := x
    induction x using Fin.cases <;> rfl

/-- The map from the empty set to the point has the finite ordinals as augmented Čech conerve:
`[n]` is the coproduct of `n + 1` points. -/
theorem isAugmentedCechConerve_augmentedSimplexToFin :
    IsAugmentedCechConerve (D := nerve Skeleton.{0})
        (nerve.edgeMk (show Skeleton.mk 0 ⟶ Skeleton.mk 1 from fun i ↦ i.down.elim0))
        (nerveMap (AsSmall.down.{0, 0, 0} ⋙ augmentedSimplexToFin.{0})) ∧
      augmentedSimplexToFin.{0}.obj WithInitial.star = Skeleton.mk 0 ∧
      ∀ n, augmentedSimplexToFin.{0}.obj (WithInitial.of ⦋n⦌) = Skeleton.mk (n + 1) := by
  refine ⟨(isAugmentedCechConerve_nerveMap_iff_existsUnique _ _).2 ⟨fun n T g _ ↦ ?_,
    ⟨Arrow.isoMk (Iso.refl _) (Iso.refl _) (funext fun i ↦ i.down.elim0)⟩⟩, rfl, fun _ ↦ rfl⟩
  refine ⟨fun x ↦ g x.down ⟨(0 : Fin 1)⟩, fun i ↦ funext fun x ↦ ?_, fun h hh ↦ funext fun x ↦ ?_⟩
  · obtain rfl : x = ⟨(0 : Fin 1)⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    rfl
  · exact congrFun (hh x.down) ⟨(0 : Fin 1)⟩

/-- The inclusion of the first of two points has an augmented Čech conerve with `n + 2` points
at `[n]`, the copies of two points glued at the first one: one point at the empty set, two at
`[0]` and three at `[1]`, so not the four of the coproduct. -/
theorem isAugmentedCechConerve_addPoint :
    IsAugmentedCechConerve (D := nerve Skeleton.{0})
        (nerve.edgeMk (show Skeleton.mk 1 ⟶ Skeleton.mk 2 from fun _ ↦ ⟨(0 : Fin 2)⟩))
        (nerveMap (AsSmall.down.{0, 0, 0} ⋙ augmentedSimplexToFin.{0} ⋙ addPoint)) ∧
      (augmentedSimplexToFin.{0} ⋙ addPoint).obj WithInitial.star = Skeleton.mk 1 ∧
      (augmentedSimplexToFin.{0} ⋙ addPoint).obj (WithInitial.of ⦋0⦌) = Skeleton.mk 2 ∧
      (augmentedSimplexToFin.{0} ⋙ addPoint).obj (WithInitial.of ⦋1⦌) = Skeleton.mk 3 := by
  refine ⟨(isAugmentedCechConerve_nerveMap_iff_existsUnique _ _).2 ⟨fun n T g hg ↦ ?_,
    ⟨Arrow.isoMk (Iso.refl _) (Iso.refl _) (funext fun x ↦ ?_)⟩⟩, rfl, rfl, rfl⟩
  · have h₀ : ∀ i, g i ⟨(0 : Fin 2)⟩ = g 0 ⟨(0 : Fin 2)⟩ := fun i ↦
      congrFun (hg i 0) ⟨(0 : Fin 1)⟩
    refine ⟨fun x ↦ Fin.cases (g 0 ⟨(0 : Fin 2)⟩) (fun i ↦ g i ⟨(1 : Fin 2)⟩) x.down,
      fun i ↦ funext ?_, fun h hh ↦ funext ?_⟩
    · rintro ⟨x⟩
      match x with
      | ⟨0, _⟩ => exact (h₀ i).symm
      | ⟨1, _⟩ => rfl
    · rintro ⟨x⟩
      induction x using Fin.cases with
      | zero => exact congrFun (hh 0) ⟨(0 : Fin 2)⟩
      | succ i => exact congrFun (hh i) ⟨(1 : Fin 2)⟩
  · obtain rfl : x = ⟨(0 : Fin 1)⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    rfl

/-- With the right augmentation but one point at every `[n]`: the empty set, then the point. -/
def collapsedConerve : AugmentedSimplexCategory ⥤ Skeleton.{0} :=
  WithInitial.lift ((Functor.const _).obj (Skeleton.mk 1)) (Z := Skeleton.mk 0)
    (fun _ i ↦ i.down.elim0) fun _ _ _ ↦ funext fun i ↦ i.down.elim0

/-- For the map from the empty set to the point, that object is no augmented Čech conerve: at
`[1]` two maps out of the point are not one. -/
theorem not_isAugmentedCechConerve_collapsed :
    ¬ IsAugmentedCechConerve (D := nerve Skeleton.{0})
      (nerve.edgeMk (show Skeleton.mk 0 ⟶ Skeleton.mk 1 from fun i ↦ i.down.elim0))
      (nerveMap (AsSmall.down.{0, 0, 0} ⋙ collapsedConerve)) := fun h ↦ by
  obtain ⟨k, hk, -⟩ := h.existsUnique_desc_nerve 1 (T := Skeleton.mk 2) ![fun _ ↦ ⟨(0 : Fin 2)⟩, fun _ ↦ ⟨(1 : Fin 2)⟩]
    fun i j ↦ funext fun x ↦ x.down.elim0
  exact absurd (congrArg ULift.down ((congrFun (hk 0) ⟨(0 : Fin 1)⟩).symm.trans
    (congrFun (hk 1) ⟨(0 : Fin 1)⟩))) (show ¬ ((0 : Fin 2) = 1) by decide)

/-- The augmentation counts: the conerve of the identity of the greater of two comparable points
is constant at it, and with the lesser point at the empty set it is one no longer. -/
theorem not_isAugmentedCechConerve_lesser_start :
    ¬ IsAugmentedCechConerve (D := nerve Bool) (nerve.edgeMk (𝟙 (true : Bool)))
      (nerveMap (AsSmall.down.{0, 0, 0} ⋙ WithInitial.lift
        ((Functor.const SimplexCategory).obj (true : Bool)) (Z := (false : Bool))
        (fun _ ↦ homOfLE (Bool.false_le true)) fun _ _ _ ↦ Subsingleton.elim _ _)) := fun h ↦ by
  obtain ⟨e⟩ := ((isAugmentedCechConerve_nerveMap_iff_existsUnique _ _).1 h).2
  exact absurd (leOfHom e.hom.left) (by decide : ¬ (true : Bool) ≤ false)

end Examples

end InfinityCat
