import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section

/-!
# Sections from lifts to the simplices with slice sections

A map from a simplicial set over the nerve of Segal's category into the simplices with slice
sections of a symmetric monoidal infinity-category gives a section of its straightened diagram:
the component at the last vertex.

## Main definitions

* `InfinityCat.Rectification.segalNerve`: the comparison of the nerves of the two skeleta.
* `InfinityCat.Rectification.sectionOfLift`: the section of a lift.

## Main results

* `InfinityCat.Rectification.exists_liftTotal`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (SegalGamma NerveSection)

namespace Canon.RelativeNerve

variable {C : Type u} [Category.{0} C] {F : C ⥤ SSet.{u}} {m : ℕ}

/-- The component of a simplex at its last vertex, moved to a given object. -/
def valueAtLast (s : Simplex F m) {c : C} (h : s.base.obj (Fin.last m) = c) :
    (F.obj c).obj (op ⦋m⦌) :=
  (F.map (eqToHom h)).app _ (s.fibre (Fin.last m))

theorem valueAtLast_congr {s t : Simplex F m} (e : s = t) {c : C} (h : s.base.obj (Fin.last m) = c)
    (h' : t.base.obj (Fin.last m) = c) : valueAtLast s h = valueAtLast t h' := by
  subst e
  rfl

/-- The last component of a restriction, pushed forward, is the restricted last component. -/
theorem valueAtLast_pull {a b : SimplexCategory} (g : a ⟶ b) (s : Simplex F b.len) {c c' : C}
    (h : (s.pull g).base.obj (Fin.last a.len) = c') (h' : s.base.obj (Fin.last b.len) = c)
    (φ : c' ⟶ c)
    (hφ : eqToHom h ≫ φ =
      s.base.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last a.len)))) ≫ eqToHom h') :
    (F.map φ).app (op a) (valueAtLast (s.pull g) h) =
      (F.obj c).map g.op (valueAtLast s h') := by
  obtain rfl := h
  obtain rfl := h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ
  subst hφ
  simp only [valueAtLast, eqToHom_refl, CategoryTheory.Functor.map_id]
  show (F.map _).app (op a) ((F.obj _).map (initialRestrict g (Fin.last a.len)).op
      (s.fibre (g.toOrderHom (Fin.last a.len)))) = (F.obj _).map g.op (s.fibre (Fin.last b.len))
  refine (NatTrans.naturality_apply (F.map _) _ _).trans ?_
  refine (congrArg _ (s.compat _ _ (Fin.le_last _))).trans ?_
  exact ((F.obj (s.base.obj (Fin.last b.len))).map_comp_apply
    (initialIncl (Fin.le_last (g.toOrderHom (Fin.last a.len)))).op
    (initialRestrict g (Fin.last a.len)).op (s.fibre (Fin.last b.len))).symm.trans
      (congrArg (fun k ↦ (F.obj _).map (Quiver.Hom.op k) (s.fibre (Fin.last b.len)))
        (show initialRestrict g (Fin.last a.len) ≫ initialIncl (Fin.le_last _) = g from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

end Canon.RelativeNerve

namespace InfinityCat.Rectification

noncomputable section

variable {X X' : SSet.{0}} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The nerve of Segal's category in the universe of `q`, as the nerve of finite pointed sets. -/
def segalNerve : SSet.uliftFunctor.{u, 0}.obj (nerve SegalGamma) ⟶ NFin.{u} where
  app _ := ↾fun x ↦ x.down ⋙ FinPtd.ofSegal

/-- A simplex in the higher universe. -/
abbrev upSimplex {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    (SSet.uliftFunctor.{u, 0}.obj X).obj m :=
  ULift.up x

/-- The simplices under a lift are the chains of the base. -/
theorem base_obj {b : X ⟶ nerve SegalGamma} {g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) :
    (g.app m (upSimplex x)).base = NerveSection.chain b x ⋙ FinPtd.ofSegal :=
  congrArg (fun k ↦ k.app m (upSimplex x)) hg

/-- The section of the straightened diagram given by a lift to the simplices with slice
sections: its components at the last vertices. -/
def sectionOfLift (b : X ⟶ nerve SegalGamma) (g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q)
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve) :
    NerveSection b (FinPtd.ofSegal.{u} ⋙ straighten q) where
  app {m} x := Canon.RelativeNerve.valueAtLast
    ((g ≫ elementsToRelativeNerve q).app m (upSimplex x))
    (congrArg (fun c : ComposableArrows FinPtd.{u} m.unop.len ↦ c.right) (base_obj hg x))
  compat {m m'} f x := by
    refine Eq.trans (congrArg (((FinPtd.ofSegal.{u} ⋙ straighten q).map _).app m')
      (Canon.RelativeNerve.valueAtLast_congr
        (NatTrans.naturality_apply (g ≫ elementsToRelativeNerve q) f (upSimplex x)) _
        ((congrArg (fun c : ComposableArrows FinPtd.{u} m'.unop.len ↦ c.right)
          (congrArg Canon.RelativeNerve.Simplex.base
            (NatTrans.naturality_apply (g ≫ elementsToRelativeNerve q) f (upSimplex x)))).symm.trans
          (congrArg (fun c : ComposableArrows FinPtd.{u} m'.unop.len ↦ c.right)
            (base_obj hg (X.map f x)))))) ?_
    refine Canon.RelativeNerve.valueAtLast_pull (F := straighten q) f.unop _ _ _ _ ?_
    have e : ((g ≫ elementsToRelativeNerve q).app m (upSimplex x)).base =
        NerveSection.chain b x ⋙ FinPtd.ofSegal.{u} := base_obj hg x
    have h := CategoryTheory.Functor.congr_hom e
      (homOfLE (Fin.le_last (f.unop.toOrderHom (Fin.last m'.unop.len))))
    refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp h rfl).symm
    have key : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : FinPtd.{u}} (φ : A₃ ⟶ B₁) (a : A₁ = A₂) (b : A₂ = A₃)
        (c : A₁ = A₃) (d : B₁ = B₂) (d' : B₂ = B₃) (d'' : B₁ = B₃),
        eqToHom a ≫ eqToHom b ≫ φ ≫ eqToHom d'' =
          eqToHom c ≫ φ ≫ eqToHom d ≫ eqToHom d' := by
      rintro _ _ _ _ _ _ φ rfl rfl _ rfl rfl _
      simp
    simp only [NerveSection.lastHom, Functor.map_comp, eqToHom_map, Functor.comp_map,
      Category.assoc]
    exact (congrArg (fun k ↦ _ ≫ _ ≫ k) (Category.comp_id _).symm).trans
      (key _ _ _ _ _ _ rfl)

/-- A map into a symmetric monoidal infinity-category lifts to the simplices with slice
sections. -/
theorem exists_liftTotal (hq : IsSymmetricMonoidal q) {Y : SSet.{u}} (F : Y ⟶ V) :
    ∃ l : Y ⟶ elements q, l ≫ elementsToTotal q = F := by
  have h := rlp_elementsToTotal hq.isCoCartesianFibration
  have : Mono (Limits.initial.to Y) := inferInstance
  obtain ⟨⟨l, -, hl⟩⟩ :=
    (h (Limits.initial.to Y) ‹_›).sq_hasLift
      (f := Limits.initial.to (elements q)) (g := F) ⟨Limits.initial.hom_ext _ _⟩
  exact ⟨l, hl⟩

/-- A lift lies over the nerve of finite pointed sets as the map does. -/
theorem lift_elementsBase {Y : SSet.{u}} {F : Y ⟶ V} {l : Y ⟶ elements q}
    (hl : l ≫ elementsToTotal q = F) : l ≫ elementsBase q = F ≫ q := by
  subst hl
  exact (congrArg (l ≫ ·) (elementsToTotal_comp (p := q)).symm).trans (Category.assoc _ _ _).symm

end

end InfinityCat.Rectification
