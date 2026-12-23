/-
The maps into the relative nerve given by sections, and lifts of sections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftsOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionTransfer
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge

/-!
# Sections and maps into a symmetric monoidal infinity-category

A section of a diagram on finite pointed sets over a map to the nerve of Segal's category is a map
to its relative nerve over that nerve, and equivalent sections are naturally equivalent maps.
For the straightened diagram of a symmetric monoidal infinity-category every section is
equivalent to that of a lift, and the sections of two lifts are equivalent exactly when the lifts
give maps into the infinity-category that are naturally equivalent over the base.

## Main definitions

* `InfinityCat.Rectification.sectionMap`

## Main results

* `InfinityCat.Rectification.sectionMap_sectionOfLift`
* `InfinityCat.Rectification.isEquivalentTo_iff_areNaturallyEquivalentOver`
* `InfinityCat.Rectification.exists_lift_isEquivalentTo`
* `InfinityCat.Rectification.isEquivalentTo_sectionOfLift_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (SegalGamma NerveSection)
open Canon.RelativeNerve (sectionEquiv)

namespace InfinityCat.Rectification

noncomputable section

variable {X X' : SSet.{0}} {p : X ⟶ nerve SegalGamma} {G : FinPtd.{u} ⥤ SSet.{u}}

/-- The map into the relative nerve given by a section. -/
def sectionMap (s : NerveSection p (FinPtd.ofSegal.{u} ⋙ G)) :
    SSet.uliftFunctor.{u, 0}.obj X ⟶ Canon.relativeNerve G :=
  (sectionEquiv s).1 ≫ (segalReindexIso G).hom

/-- The map of a section lies over the chains of its base. -/
theorem sectionMap_base (s : NerveSection p (FinPtd.ofSegal.{u} ⋙ G)) :
    sectionMap s ≫ relativeNerveBase G = SSet.uliftFunctor.map p ≫ segalNerve :=
  rfl

/-- The map of a restricted section is the composite with the restriction. -/
theorem sectionMap_pullback (s : NerveSection p (FinPtd.ofSegal.{u} ⋙ G)) (φ : X' ⟶ X) :
    SSet.uliftFunctor.{u, 0}.map φ ≫ sectionMap s = sectionMap (s.pullback φ) := by
  rw [sectionMap, ← Category.assoc, Canon.RelativeNerve.uliftMap_sectionEquiv]
  rfl

theorem sectionMap_injective :
    Function.Injective (sectionMap (p := p) (G := G)) := fun _ _ h =>
  sectionEquiv.injective (Subtype.ext ((cancel_mono (segalReindexIso G).hom).1 h))

/-- Every map over the chains of the base comes from a section. -/
theorem exists_sectionMap_eq (g : SSet.uliftFunctor.{u, 0}.obj X ⟶ Canon.relativeNerve G)
    (hg : g ≫ relativeNerveBase G = SSet.uliftFunctor.map p ≫ segalNerve) :
    ∃ s : NerveSection p (FinPtd.ofSegal.{u} ⋙ G), sectionMap s = g := by
  refine ⟨sectionEquiv.symm ⟨g ≫ (segalReindexIso G).inv, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun c : ComposableArrows FinPtd.{u} m.unop.len => c ⋙ FinPtd.toSegal)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) x)
  · rw [sectionMap, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (X) in
/-- The cylinder on a simplicial set in two universes. -/
def uliftCylinderIso : SSet.uliftFunctor.{u, 0}.obj X ⊗ Δ[1] ≅
    SSet.uliftFunctor.{u, 0}.obj (X ⊗ (Δ[1] : SSet.{0})) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => ⟨(z.1.down, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))⟩
      invFun := fun z => (⟨z.down.1⟩,
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.down.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The inclusion of an end of the cylinder. -/
def endIncl (i : Fin 2) : X ⟶ X ⊗ (Δ[1] : SSet.{0}) where
  app m := ↾fun x => (x, SSet.stdSimplex.const 1 i m)

theorem uliftMap_endIncl_zero : SSet.uliftFunctor.{u, 0}.map (endIncl (X := X) 0) =
    SSet.ι₀ ≫ (uliftCylinderIso X).hom :=
  rfl

theorem uliftMap_endIncl_one : SSet.uliftFunctor.{u, 0}.map (endIncl (X := X) 1) =
    SSet.ι₁ ≫ (uliftCylinderIso X).hom :=
  rfl

variable [hG : ∀ i, SSet.Quasicategory (G.obj i)]

include hG in
/-- The value of a section of a cylinder along an edge in time is an equivalence exactly when the
edge of its map is one. -/
theorem isEquivalenceEdge_sectionMap_iff
    (H : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) (FinPtd.ofSegal.{u} ⋙ G)) (x : X _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (((uliftCylinderIso X).hom ≫ sectionMap H).app _
        ((SSet.uliftFunctor.{u, 0}.obj X).σ 0 ⟨x⟩, SSet.stdSimplex.objMk₁ 1))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  have := quasicategory_relativeNerve_finPtd G hG
  let w : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
    (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hw : (uliftCylinderIso X).hom.app (op ⦋1⦌)
      ((SSet.uliftFunctor.{u, 0}.obj X).σ 0 ⟨x⟩, SSet.stdSimplex.objMk₁ 1) = ⟨w⟩ := by
    refine congrArg ULift.up (Prod.ext ?_ ?_)
    · exact congrArg (fun k => X.map k x)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · exact SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl
  have hb : NerveSection.chain (fst X (Δ[1] : SSet.{0}) ≫ p) w =
      (Functor.const _).obj ((NerveSection.chain p x).obj 0) := by
    refine Eq.trans (NatTrans.naturality_apply p (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq ((NerveSection.chain p x).map_id 0)
  have key := Canon.RelativeNerve.isEquivalenceEdge_iff_isCocartesianEdge
    (Canon.RelativeNerve.ofSectionApp H (m := op ⦋1⦌) w :
      (Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ G)) _⦋1⦌) hb
  refine Iff.trans ?_ (key.trans (isCocartesianEdge_ofSectionApp_iff H w))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_mk'_app h (segalReindexIso G).inv)
    exact congrArg (fun z => (segalReindexIso G).inv.app _ ((sectionMap H).app _ z)) hw
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_mk'_app h (segalReindexIso G).hom)
    exact (congrArg (fun z => (sectionMap H).app _ z) hw).symm

include hG in
/-- Sections are equivalent exactly when their maps are naturally equivalent over the nerve. -/
theorem isEquivalentTo_iff_areNaturallyEquivalentOver
    (s t : NerveSection p (FinPtd.ofSegal.{u} ⋙ G)) :
    s.IsEquivalentTo t.app ↔
      AreNaturallyEquivalentOver (relativeNerveBase G) (sectionMap s) (sectionMap t) := by
  have := quasicategory_relativeNerve_finPtd G hG
  have := innerFibration_of_quasicategory_nerve (relativeNerveBase G)
  constructor
  · rintro ⟨H, h₀, h₁, hH⟩
    refine areNaturallyEquivalentOver_of_transformation
      ((uliftCylinderIso X).hom ≫ sectionMap H) ?_ ?_ ?_
      ((isInvertibleTransformation_iff_edges _).2 fun b =>
        (isEquivalenceEdge_sectionMap_iff H b.down).2 (hH b.down))
    · rw [← Category.assoc, ← uliftMap_endIncl_zero, sectionMap_pullback]
      exact congrArg sectionMap (NerveSection.ext (funext fun _ => funext fun x => h₀ x))
    · rw [← Category.assoc, ← uliftMap_endIncl_one, sectionMap_pullback]
      exact congrArg sectionMap (NerveSection.ext (funext fun _ => funext fun x => h₁ x))
    · rw [Category.assoc, sectionMap_base, sectionMap_base]
      rfl
  · intro hst
    obtain ⟨h, h₀, h₁, hb, hh⟩ := hst.exists_invertibleTransformation
    obtain ⟨H, hH⟩ := exists_sectionMap_eq (p := fst X (Δ[1] : SSet.{0}) ≫ p)
      ((uliftCylinderIso X).inv ≫ h) (by
        rw [Category.assoc, hb, sectionMap_base]
        rfl)
    have hH' : (uliftCylinderIso X).hom ≫ sectionMap H = h := by
      rw [hH, Iso.hom_inv_id_assoc]
    have e₀ : H.pullback (endIncl 0) = s := sectionMap_injective (by
      rw [← sectionMap_pullback, uliftMap_endIncl_zero, Category.assoc, hH', h₀]
      rfl)
    have e₁ : H.pullback (endIncl 1) = t := sectionMap_injective (by
      rw [← sectionMap_pullback, uliftMap_endIncl_one, Category.assoc, hH', h₁]
      rfl)
    refine ⟨H, fun x => congrArg (fun r : NerveSection p _ => r.app x) e₀,
      fun x => congrArg (fun r : NerveSection p _ => r.app x) e₁, fun x => ?_⟩
    refine (isEquivalenceEdge_sectionMap_iff H x).1 ?_
    rw [hH']
    exact (isInvertibleTransformation_iff_edges _).1 hh ⟨x⟩

omit hG

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The value of a section read from its map to the relative nerve. -/
theorem app_eq_lastValue {I : Type} [SmallCategory I] {Y : SSet.{0}} {r : Y ⟶ nerve I}
    {F : I ⥤ SSet.{u}} (s : NerveSection r F) {m : SimplexCategoryᵒᵖ} (x : Y.obj m) :
    s.app x = Canon.RelativeNerve.lastValue ((sectionEquiv s).1.app m ⟨x⟩)
      (Functor.congr_obj ((sectionEquiv s).2 m ⟨x⟩) _) :=
  (congrArg (fun s' : NerveSection r F => s'.app x) (sectionEquiv.symm_apply_apply s)).symm

/-- The value at the last vertex read in Segal's category. -/
theorem lastValue_eq {m : ℕ} (t : Canon.RelativeNerve.Simplex (FinPtd.ofSegal.{u} ⋙ G) m)
    (t' : Canon.RelativeNerve.Simplex G m)
    (e : (segalReindexIso G).hom.app (op ⦋m⦌) t = t') {c : SegalGamma}
    (h : t.base.obj (Fin.last m) = c)
    (h' : t'.base.obj (Fin.last m) = FinPtd.ofSegal.{u}.obj c) :
    Canon.RelativeNerve.lastValue t h = Canon.RelativeNerve.valueAtLast t' h' := by
  subst e
  exact congrArg (fun k => (G.map k).app (op ⦋m⦌) (t.fibre (Fin.last m)))
    (eqToHom_map FinPtd.ofSegal.{u} h)

/-- The values of a section at the last vertices of its map. -/
theorem app_eq_valueAtLast (s : NerveSection p (FinPtd.ofSegal.{u} ⋙ G))
    {g : SSet.uliftFunctor.{u, 0}.obj X ⟶ Canon.relativeNerve G} (hs : sectionMap s = g)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m)
    (h : (g.app m ⟨x⟩).base.obj (Fin.last m.unop.len) =
      FinPtd.ofSegal.{u}.obj (NerveSection.chain p x).right) :
    s.app x = Canon.RelativeNerve.valueAtLast (g.app m ⟨x⟩) h := by
  subst hs
  exact (app_eq_lastValue s x).trans
    (lastValue_eq (G := G) ((sectionEquiv s).1.app m ⟨x⟩) _ rfl _ h)

/-- The map of the section of a lift is the image of the lift. -/
theorem sectionMap_sectionOfLift (b : X ⟶ nerve SegalGamma)
    (g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q)
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve) :
    sectionMap (sectionOfLift b g hg) = g ≫ elementsToRelativeNerve q := by
  obtain ⟨t, ht⟩ := exists_sectionMap_eq (p := b) (G := straighten q)
    (g ≫ elementsToRelativeNerve q)
    ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) elementsToRelativeNerve_base).trans hg))
  refine Eq.trans (congrArg sectionMap (NerveSection.ext (funext fun m => funext fun x => ?_))) ht
  exact (app_eq_valueAtLast t ht x _).symm

/-- Every section of the straightened diagram is equivalent to the section of a lift. -/
theorem exists_lift_isEquivalentTo (hq : IsSymmetricMonoidal q) (b : X ⟶ nerve SegalGamma)
    (s : NerveSection b (FinPtd.ofSegal.{u} ⋙ straighten q)) :
    ∃ (g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q)
      (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve),
      (sectionOfLift b g hg).IsEquivalentTo s.app := by
  have hc := hq.isCoCartesianFibration
  have hG : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := quasicategory_elements (I := FinPtd.{u}) hc
  obtain ⟨g, h⟩ := (hasVerticalLifts_elementsToRelativeNerve (I := FinPtd.{u}) hc).exists_lift
    (sectionMap s)
  have hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve := by
    obtain ⟨-, K, h₀, h₁, hK, -⟩ := h
    rw [← sectionMap_base s, ← h₁, Category.assoc, hK, SSet.ι₁_fst_assoc, Category.assoc]
    exact congrArg (g ≫ ·) (elementsToRelativeNerve_base (p := q)).symm
  refine ⟨g, hg, (isEquivalentTo_iff_areNaturallyEquivalentOver _ _).2 ?_⟩
  rw [sectionMap_sectionOfLift]
  exact h

/-- The sections of two lifts are equivalent exactly when the lifts give naturally equivalent
maps over the base. -/
theorem isEquivalentTo_sectionOfLift_iff (hq : IsSymmetricMonoidal q)
    {b : X ⟶ nerve SegalGamma} {g g' : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve)
    (hg' : g' ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve) :
    (sectionOfLift b g hg).IsEquivalentTo (sectionOfLift b g' hg').app ↔
      AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) (g' ≫ elementsToTotal q) := by
  have hc := hq.isCoCartesianFibration
  have hG : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hc _
  rw [isEquivalentTo_iff_areNaturallyEquivalentOver, sectionMap_sectionOfLift,
    sectionMap_sectionOfLift]
  refine ⟨areNaturallyEquivalentOver_of_lifts hq, fun h => ?_⟩
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
  refine AreNaturallyEquivalentOver.postcomp_of_quasicategory (elementsToRelativeNerve q) ?_
    (h.of_comp_rlp (rlp_elementsToTotal (I := FinPtd.{u}) hc))
  exact (elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)).trans
    (elementsToTotal_comp (I := FinPtd.{u})).symm

end

end InfinityCat.Rectification
