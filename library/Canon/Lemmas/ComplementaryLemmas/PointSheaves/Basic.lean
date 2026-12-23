/-
Vector spaces on the points of stacks, as a sheaf theory on a site with a point.
-/
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.BaseChange
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Discrete
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Vector spaces on the points of stacks

A sheaf on a stack `X` is here a family of vector spaces over the isomorphism classes of the points of
`X` over a fixed object `pt` of the site. The inverse image is the obvious one, the direct image with
compact supports is the direct sum over the fibres, and the direct image is the product over them.
-/

universe w u v

open CategoryTheory Limits Opposite MonoidalCategory
open AlgebraicGeometry.Perfectoid ComplementaryLemmas.FunctorSheaves

noncomputable section

namespace ComplementaryLemmas.PointSheaves

section Fibres

variable {C : Type u} [Category.{v} C] {U : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}}

/-- The first component of a point of the fibre of `f`. -/
def fiberFst (f : U ⟶ Y ⋙ Cat.objects) {pt : C} (t : Y.obj (op pt)) : Y.fiber f t ⟶ U :=
  pullback.snd Y.isosEnds (prod.map f (yonedaEquiv.symm t)) ≫ prod.fst

/-- A point `w` of `U` with `f w ≅ t` is a point of the fibre over `t`. -/
theorem exists_fiber (f : U ⟶ Y ⋙ Cat.objects) {pt : C} (t : Y.obj (op pt)) (w : U.obj (op pt))
    (α : (show Y.obj (op pt) from f.app _ w) ≅ t) :
    ∃ z : (pullback (Y.fiberProj f t) (𝟙 _)).obj (op pt),
      (fiberFst f t).app (op pt) ((pullback.fst (Y.fiberProj f t) (𝟙 _)).app (op pt) z) = w := by
  let s : Y.isos.obj (op pt) := ⟨_, _, α⟩
  let e : yoneda.obj pt ⟶ Y.isos := yonedaEquiv.symm s
  have he : yonedaEquiv e = s := Equiv.apply_symm_apply _ _
  let k : yoneda.obj pt ⟶ U ⨯ yoneda.obj pt := prod.lift (yonedaEquiv.symm w) (𝟙 _)
  have h : e ≫ Y.isosEnds = k ≫ prod.map f (yonedaEquiv.symm t) := by
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst_assoc, Functor.isosEnds,
        prod.lift_fst]
      refine yonedaEquiv.injective ?_
      refine (yonedaEquiv_comp _ _).trans (Eq.trans ?_ (yonedaEquiv_comp _ _).symm)
      exact (congrArg Sigma.fst he).trans (congrArg (f.app _) (Equiv.apply_symm_apply _ w).symm)
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd_assoc, Functor.isosEnds,
        prod.lift_snd, Category.id_comp]
      refine yonedaEquiv.injective ?_
      refine (yonedaEquiv_comp _ _).trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
      exact congrArg (fun x : Y.isos.obj (op pt) => x.2.1) he
  let z : yoneda.obj pt ⟶ Y.fiber f t := pullback.lift e k h
  have hz : z ≫ Y.fiberProj f t = 𝟙 _ ≫ 𝟙 _ := by
    rw [Functor.fiberProj, Category.comp_id]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_snd _ _)
  refine ⟨yonedaEquiv (pullback.lift z (𝟙 _) hz), ?_⟩
  rw [← yonedaEquiv_comp, pullback.lift_fst, ← yonedaEquiv_comp]
  have hk : z ≫ fiberFst f t = yonedaEquiv.symm w :=
    (pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _)
  rw [hk, Equiv.apply_symm_apply]

end Fibres

variable {C : Type u} [Category.{0} C]

/-- The isomorphism classes of the points of a stack over `pt`. -/
def classes (pt : C) : (Cᵒᵖ ⥤ Cat.{0, 0}) ⥤ (Discrete PUnit.{1} ⥤ Type) :=
  (evaluation _ _).obj (op pt) ⋙ isomorphismClasses ⋙ Functor.const _

/-- A point of the site: quasicompact, and quasicompact sheaves have finitely many values at it. -/
structure IsPoint (P : PerfdData.{u, 0, w} C) (pt : C) : Prop where
  isQuasiCompact : P.IsQuasiCompact (yoneda.obj pt)
  finite (F : Cᵒᵖ ⥤ Type) : P.IsQuasiCompact F → Finite (F.obj (op pt))

/-- A proper map from a v-sheaf has finite fibres. -/
theorem IsPoint.finite_fiber {P : PerfdData.{u, 0, w} C} {pt : C} (h : IsPoint P pt)
    {W : Cᵒᵖ ⥤ Type} {Y : Cᵒᵖ ⥤ Cat.{0, 0}} (p : W ⋙ typeToCat ⟶ Y)
    (hp : ∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t))
    (y : ((classes pt).obj Y).Elements) : Finite (Fiber ((classes pt).map p) y) := by
  obtain ⟨⟨⟨⟩⟩, y⟩ := y
  obtain ⟨t, rfl⟩ := Quotient.exists_rep y
  have := h.finite _ ((hp pt t).quasiCompact pt (𝟙 _) h.isQuasiCompact)
  have key (x : Fiber ((classes pt).map p) ⟨⟨⟨⟩⟩, Quotient.mk _ t⟩) :
      ∃ (w : (W ⋙ typeToCat).obj (op pt)) (z : (pullback (Y.fiberProj
        (Functor.whiskerRight p Cat.objects) t) (𝟙 _)).obj (op pt)),
        Quotient.mk (isIsomorphicSetoid _) w = x.1 ∧
        (fiberFst (Functor.whiskerRight p Cat.objects) t).app (op pt) ((pullback.fst (Y.fiberProj
          (Functor.whiskerRight p Cat.objects) t) (𝟙 _)).app (op pt) z) = w := by
    obtain ⟨w, hw⟩ := Quotient.exists_rep x.1
    have hx := x.2
    rw [← hw] at hx
    obtain ⟨α⟩ := Quotient.exact hx
    obtain ⟨z, hz⟩ := exists_fiber (Functor.whiskerRight p Cat.objects) t w α
    exact ⟨w, z, hw, hz⟩
  choose w z hw hz using key
  refine Finite.of_injective z fun x x' e => Subtype.ext ?_
  rw [← hw, ← hw, ← hz x, ← hz x', e]

/-- Vector spaces. -/
abbrev Vec : Type 1 := ModuleCat.{0} ℚ

/-- Families of vector spaces over the isomorphism classes of points. -/
abbrev Sh (pt : C) (X : Cᵒᵖ ⥤ Cat.{0, 0}) : Type 1 := ((classes pt).obj X).Elements ⥤ Vec

/-- The direct products over the fibres, right adjoint to the inverse image. -/
def star {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y) : (X.Elements ⥤ Vec) ⥤ (Y.Elements ⥤ Vec) :=
  (CategoryOfElements.map f).ran

/-- The direct products are right adjoint to the inverse image. -/
def starAdj {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y) : pull Vec f ⊣ star f :=
  (CategoryOfElements.map f).ranAdjunction Vec

/-- For finite fibres the direct sums are the direct products. -/
theorem nonempty_push_iso_star {X Y : Discrete PUnit.{1} ⥤ Type} (f : X ⟶ Y)
    (h : ∀ y, Finite (Fiber f y)) : Nonempty (push Vec f ≅ star f) :=
  have (y : Y.Elements) : Fintype (Fiber f y) := Fintype.ofFinite _
  ⟨(finAdj f).rightAdjointUniq (starAdj f)⟩

variable (P : PerfdData.{u, 0, w} C) (sm : PerfdData.CohomologicalSmoothness C) {pt : C}

theorem classes_map_homOfLe {F : Cᵒᵖ ⥤ Type} {U U' : Subfunctor F} (h : U ≤ U') :
    (classes pt).map (Functor.whiskerRight (Subfunctor.homOfLe h) typeToCat) ≫
      (classes pt).map (Functor.whiskerRight U'.ι typeToCat) =
        (classes pt).map (Functor.whiskerRight U.ι typeToCat) := by
  rw [← Functor.map_comp, ← Functor.whiskerRight_comp, Subfunctor.homOfLe_ι]

theorem classes_map_homOfLe_trans {F : Cᵒᵖ ⥤ Type} {U U' U'' : Subfunctor F} (h : U ≤ U')
    (h' : U' ≤ U'') :
    (classes pt).map (Functor.whiskerRight (Subfunctor.homOfLe h) typeToCat) ≫
      (classes pt).map (Functor.whiskerRight (Subfunctor.homOfLe h') typeToCat) =
        (classes pt).map (Functor.whiskerRight (Subfunctor.homOfLe (h.trans h')) typeToCat) := by
  rw [← Functor.map_comp, ← Functor.whiskerRight_comp]
  rfl

theorem classes_map_homOfLe_refl {F : Cᵒᵖ ⥤ Type} {U : Subfunctor F} (h : U ≤ U) :
    (classes pt).map (Functor.whiskerRight (Subfunctor.homOfLe h) typeToCat) = 𝟙 _ :=
  (classes pt).map_id _

/-- Vector spaces on the isomorphism classes of points. -/
def theory (h : IsPoint P pt) : P.SheafTheory sm (Sh pt) where
  pullback f := pull Vec ((classes pt).map f)
  pullbackId X := eqToIso (by rw [(classes pt).map_id]; rfl)
  pullbackComp f g := eqToIso (by rw [(classes pt).map_comp]; rfl)
  pushforward f := star ((classes pt).map f)
  adj f := starAdj _
  extZero U _ := push Vec ((classes pt).map (Functor.whiskerRight U.ι typeToCat))
  extZeroAdj U _ := pushAdj Vec _
  supported F :=
    { obj U := pull Vec ((classes pt).map (Functor.whiskerRight U.obj.ι typeToCat)) ⋙
        push Vec ((classes pt).map (Functor.whiskerRight U.obj.ι typeToCat))
      map h := overMap _ (classes_map_homOfLe (leOfHom h.hom))
      map_id U := overMap_id _ _ (classes_map_homOfLe_refl (leOfHom (𝟙 U : U ⟶ U).hom)) _
      map_comp {U U' U''} h h' := overMap_comp _ (classes_map_homOfLe (leOfHom h.hom)) _
        (classes_map_homOfLe (leOfHom h'.hom)) _
        (classes_map_homOfLe_trans (leOfHom h.hom) (leOfHom h'.hom)) _ }
  supportedIso _ := Iso.refl _
  supported_map h := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.id_comp]
    exact overMap_counit _ _
  shriek g _ := pull Vec ((classes pt).map g)
  shriekComp h g g'' e _ _ _ := eqToIso (by subst e; rw [Functor.map_comp]; rfl)
  nonempty_adj_shriek p O hO hg hp := by
    obtain ⟨e⟩ := nonempty_push_iso_star ((classes pt).map p) (h.finite_fiber p hp)
    exact ⟨(((pushAdj Vec _).comp (pushAdj Vec _)).ofNatIsoLeft
      (Functor.isoWhiskerLeft _ e)).ofNatIsoRight (eqToIso (by rw [(classes pt).map_comp]; rfl))⟩

section Values

variable {F G : Cᵒᵖ ⥤ Type}

/-- The isomorphism classes of the points of a sheaf of sets are its points. -/
def pointEquiv (pt : C) (F : Cᵒᵖ ⥤ Type) :
    ((classes pt).obj (F ⋙ typeToCat)).obj ⟨⟨⟩⟩ ≃ F.obj (op pt) where
  toFun := Quotient.lift (fun x : Discrete (F.obj (op pt)) => x.as)
    fun _ _ ⟨e⟩ => Discrete.eq_of_hom e.hom
  invFun x := Quotient.mk _ (⟨x⟩ : Discrete (F.obj (op pt)))
  left_inv x := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    rfl
  right_inv _ := rfl

/-- The family with given values on the points of a sheaf of sets. -/
def family (V : F.obj (op pt) → Vec) : Sh pt (F ⋙ typeToCat) where
  obj x := V (pointEquiv pt F x.2)
  map φ := eqToHom (by obtain ⟨rfl, _⟩ := Elements.hom_cases φ; rfl)

/-- The value of a family at a point of a sheaf of sets. -/
def value (M : Sh pt (F ⋙ typeToCat)) (x : F.obj (op pt)) : Vec :=
  M.obj ⟨⟨⟨⟩⟩, (pointEquiv pt F).symm x⟩

theorem value_family (V : F.obj (op pt) → Vec) (x : F.obj (op pt)) : value (family V) x = V x :=
  rfl

/-- The direct image is the direct sum over the fibres. -/
theorem nonempty_value_push (f : F ⟶ G) (M : Sh pt (F ⋙ typeToCat)) (y : G.obj (op pt)) :
    Nonempty (value ((push Vec ((classes pt).map (Functor.whiskerRight f typeToCat))).obj M) y ≅
      ∐ fun x : {x : F.obj (op pt) // f.app _ x = y} => value M x) := by
  have h (x : ((classes pt).obj (F ⋙ typeToCat)).obj ⟨⟨⟩⟩) :
      ((classes pt).map (Functor.whiskerRight f typeToCat)).app ⟨⟨⟩⟩ x = (pointEquiv pt G).symm y ↔
        f.app _ (pointEquiv pt F x) = y := by
    obtain ⟨x, rfl⟩ := (pointEquiv pt F).symm.surjective x
    exact (pointEquiv pt G).eq_symm_apply
  exact ⟨Sigma.whiskerEquiv ((pointEquiv pt F).subtypeEquiv h) fun x =>
    eqToIso (congrArg (fun q => M.obj ⟨⟨⟨⟩⟩, q⟩) ((pointEquiv pt F).symm_apply_apply x.1))⟩

end Values

/-- The constant stack of a set. -/
abbrev disc (C : Type u) [Category.{0} C] (I : Type) : Cᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj I ⋙ typeToCat

/-- The structure map of a set to the point. -/
abbrev toPoint (C : Type u) [Category.{0} C] (I : Type) : disc C I ⟶ disc C PUnit.{1} :=
  Functor.whiskerRight ((Functor.const _).map (TypeCat.ofHom fun _ => ⟨⟩)) typeToCat

/-- The isomorphism classes of the points of a set are its elements. -/
abbrev discEquiv (pt : C) (I : Type) : ((classes pt).obj (disc C I)).obj ⟨⟨⟩⟩ ≃ I :=
  pointEquiv pt ((Functor.const _).obj I)

open TensorProduct in
/-- A tensor with a vector of finite support has finitely many coordinates. -/
theorem finite_lapply_ne_zero {I W : Type} [AddCommGroup W] [Module ℚ W] (t : W ⊗[ℚ] (I →₀ ℚ)) :
    {i | (Finsupp.lapply i : (I →₀ ℚ) →ₗ[ℚ] ℚ).lTensor W t ≠ 0}.Finite := by
  induction t with
  | zero => simp
  | tmul w v =>
    refine v.support.finite_toSet.subset fun i hi => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    rintro h
    exact hi (by rw [LinearMap.lTensor_tmul, Finsupp.lapply_apply, h, tmul_zero])
  | add t t' h h' =>
    refine (h.union h').subset fun i hi => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    exact hi (by rw [map_add, not_not.1 H.1, not_not.1 H.2, add_zero])

/-- The constant family on the point. -/
abbrev constFamily (pt : C) : Vec ⥤ Sh pt (disc C PUnit.{1}) := Functor.const _

/-- Products over an infinite set are not given by a tensor product. -/
theorem isEmpty_iso_tensorLeft (pt : C) (I : Type) [Infinite I] (W : Sh pt (disc C PUnit.{1})) :
    IsEmpty (pull Vec ((classes pt).map (toPoint C I)) ⋙ star ((classes pt).map (toPoint C I)) ≅
      tensorLeft W) := by
  refine ⟨fun β => ?_⟩
  let E : Vec := ModuleCat.of ℚ (I →₀ ℚ)
  let p (i : I) : E ⟶ ModuleCat.of ℚ ℚ := ModuleCat.ofHom (Finsupp.lapply i)
  let y : ((classes pt).obj (disc C PUnit.{1})).Elements := ⟨⟨⟨⟩⟩, (discEquiv pt _).symm ⟨⟩⟩
  let σ : (pull Vec ((classes pt).map (toPoint C I))).obj ((constFamily pt).obj (ModuleCat.of ℚ ℚ)) ⟶
      (pull Vec ((classes pt).map (toPoint C I))).obj ((constFamily pt).obj E) :=
    natTransOfApp fun x => ModuleCat.ofHom (Finsupp.lsingle (discEquiv pt I x.2))
  let s := (starAdj _).homEquiv _ _ σ ≫ β.hom.app _
  let t : (W.obj y ⊗ E : Vec) := s.app y (1 : ℚ)
  obtain ⟨i, hi⟩ := (finite_lapply_ne_zero t).exists_notMem
  have hi' : (W.obj y ◁ p i) t = 0 := not_not.1 hi
  have key : s ≫ W ◁ (constFamily pt).map (p i) = s ≫ W ◁ (constFamily pt).map 0 := by
    ext y' : 2
    obtain rfl : y' = y := by
      obtain ⟨⟨⟨⟩⟩, q⟩ := y'
      exact congrArg (Sigma.mk _) ((discEquiv pt PUnit.{1}).injective rfl)
    refine ModuleCat.hom_ext (LinearMap.ext_ring (hi'.trans (Eq.symm ?_)))
    change (W.obj y ◁ (0 : E ⟶ ModuleCat.of ℚ ℚ)) t = 0
    rw [MonoidalPreadditive.whiskerLeft_zero]
    rfl
  have key' : σ ≫ (pull Vec ((classes pt).map (toPoint C I))).map ((constFamily pt).map (p i)) =
      σ ≫ (pull Vec ((classes pt).map (toPoint C I))).map ((constFamily pt).map 0) := by
    refine ((starAdj _).homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      ← cancel_mono (β.hom.app _), Category.assoc, Category.assoc]
    refine (congrArg _ (β.hom.naturality _)).trans (Eq.trans ?_
      (congrArg _ (β.hom.naturality _)).symm)
    exact (Category.assoc _ _ _).symm.trans (key.trans (Category.assoc _ _ _))
  have h := congrArg (fun k => (k.app ⟨⟨⟨⟩⟩, (discEquiv pt I).symm i⟩).hom (1 : ℚ)) key'
  have h₁ : (Finsupp.lsingle (R := ℚ) (discEquiv pt I ((discEquiv pt I).symm i)) (1 : ℚ)) i = 0 := h
  rw [Equiv.apply_symm_apply, Finsupp.lsingle_apply, Finsupp.single_eq_same] at h₁
  exact one_ne_zero h₁

end ComplementaryLemmas.PointSheaves
