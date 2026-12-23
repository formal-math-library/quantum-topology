import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.AlgebraicGeometry.DoubledLine
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Canon.Lemmas.ClassicalLanglands.KFlatEmpty
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.LeftDerived
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.Restriction
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.QuasicoherentLocalization
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.RetractionLocalization
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Tests for the family of derived categories of quasi-coherent sheaves

Families exist over all schemes.  A map of tuples that is a componentwise quasi-isomorphism need
not be invertible, the zero map from the structure sheaf is no quasi-isomorphism, the identity of
the category of tuples is no family, and a family has the universal property of a localisation,
derived transport and quasicategories as fibres, and over affine schemes it does not invert the
zero map.  On a quasi-compact separated scheme the objects of its fibre are those of the derived
category of quasi-coherent sheaves, up to equivalence on both sides.  The affine line with a doubled
origin is quasi-compact and not separated over its field.

A family is unique, its part over fewer schemes is a family, and over each scheme it satisfies
Segal's conditions.  Over quasi-compact separated schemes its fibres are the derived categories of
quasi-coherent sheaves, and transport is derived inverse image and derived tensor product.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.QuasiCoherentFamilySanity

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat HomologicalComplex
open scoped ZeroObject
open KFlatEmpty

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

section Values

/-- The values of a morphism of tuples on sections in degree zero. -/
def values {A B : KFlatTuple P} (f : A ⟶ B) (U : A.base.obj.left.Opens)
    (s : ∀ i, Γ((A.complex i).obj.X 0, U)) (j : Fin B.arity) :
    Γ((B.complex j).obj.X 0, f.base.left ⁻¹ᵁ U) :=
  (f.map j).app U (fun i => ⟨0, s i.1⟩) 0

/-- Values in degree zero compose. -/
theorem values_comp {A B C : KFlatTuple P} (f : A ⟶ B) (g : B ⟶ C) (U : A.base.obj.left.Opens)
    (s : ∀ i, Γ((A.complex i).obj.X 0, U)) :
    values (f ≫ g) U s = values g (f.base.left ⁻¹ᵁ U) (values f U s) := by
  funext k
  refine Eq.trans (congrArg₂ (fun t y => t • y)
    (congrArg Int.negOnePow (?_ : ComplexMultilinearMap.koszulExponent _ _ = 0)) ?_)
    ((congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans (one_smul _ _))
  · simp [ComplexMultilinearMap.koszulExponent]
  · refine congrArg (fun t => (g.map k).app _ t 0) (funext fun j => ?_)
    exact ComplexMultilinearMap.out_eq (f.map j.1) U _ (by simp)

/-- The identity has identity values. -/
theorem values_id (A : KFlatTuple P) (U : A.base.obj.left.Opens)
    (s : ∀ i, Γ((A.complex i).obj.X 0, U)) : values (𝟙 A) U s = s := by
  funext j
  exact GradedSection.component_self (⟨0, s j⟩ : GradedSection (A.complex j).obj U)

/-- The value of a morphism at zero in a non-empty block vanishes. -/
theorem values_zero {A B : KFlatTuple P} (f : A ⟶ B) (U : A.base.obj.left.Opens)
    (s : ∀ i, Γ((A.complex i).obj.X 0, U)) (j : Fin B.arity) (i : Fin A.arity)
    (hi : f.index i = some j) (hs : s i = 0) : values f U s j = 0 := by
  let x : ∀ a : {a // f.index a = some j}, GradedSection (A.complex a.1).obj U :=
    fun a => ⟨0, s a.1⟩
  change (f.map j).app U x 0 = 0
  have hx : Function.update x ⟨i, hi⟩ ⟨0, (0 : Γ(A.base.obj.left, U)) • s i⟩ = x := by
    refine Function.update_eq_self_iff.2 ?_
    exact congrArg (Sigma.mk (β := fun n : ℤ => Γ((A.complex i).obj.X n, U)) 0)
      ((zero_smul _ _).trans hs.symm)
  have h := (f.map j).map_smul U x ⟨i, hi⟩ 0 0 (s i) 0
  exact ((congrArg (fun t => (f.map j).app U t 0) hx).symm.trans h).trans
    ((congrArg (· • (f.map j).app U _ 0) (map_zero (f.base.left.app U).hom)).trans (zero_smul _ _))

/-- Every point of the target of an isomorphism of tuples is the image of a point. -/
theorem exists_index_eq {A B : KFlatTuple P} (e : A ≅ B) (j : Fin B.arity) :
    ∃ i, e.hom.index i = some j := by
  have h : (e.inv.index j).bind e.hom.index = some j :=
    congrFun (congrArg KFlatTuple.Hom.index e.inv_hom_id) j
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨i, hi⟩

end Values

variable (X : P.FullSubcategory)

/-- The section one of the structure sheaf in degree zero. -/
def oneSection (U : X.obj.left.Opens) : Γ((unitComplex X.obj.left).X 0, U) :=
  Modules.Hom.app (singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules)).inv U
      (1 : Γ(X.obj.left, U))

/-- One restricts to one. -/
theorem res_oneSection {U V : X.obj.left.Opens} (h : V ⟶ U) :
    ((unitComplex X.obj.left).X 0).presheaf.map h.op (oneSection X U) = oneSection X V := by
  refine (NatTrans.naturality_apply (Modules.Hom.mapPresheaf (singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules)).inv) h.op _).symm.trans ?_
  exact congrArg _ (map_one (X.obj.left.presheaf.map h.op).hom)

/-- One does not vanish on a non-empty open. -/
theorem oneSection_ne_zero (U : X.obj.left.Opens) [Nonempty U] : oneSection X U ≠ 0 := by
  intro h
  refine one_ne_zero (α := Γ(X.obj.left, U)) ?_
  have h' := congrArg (Modules.Hom.app (singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules)).hom U) h
  refine Eq.trans ?_ (h'.trans (map_zero _))
  exact (congrArg (fun φ : (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules) ⟶
    (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules) =>
      Modules.Hom.app φ U (1 : Γ(X.obj.left, U))) (Iso.inv_hom_id
    (singleObjXSelf (ComplexShape.up ℤ) 0
      (SheafOfModules.unit X.obj.left.ringCatSheaf : X.obj.left.Modules)))).symm


/-- The tuple of one structure sheaf. -/
def unitTuple : KFlatTuple P :=
  ⟨X, 1, fun _ => ⟨unitComplex X.obj.left, isKFlatQuasicoherent_single_unit _⟩⟩

/-- The contractible complex given by the cone of the identity of the structure sheaf. -/
def coneFlat : (isKFlatQuasicoherent X.obj.left).FullSubcategory :=
  ⟨CochainComplex.mappingCone (𝟙 (unitComplex X.obj.left)),
    isKFlatQuasicoherent_cone_id _ (isKFlatQuasicoherent_single_unit _)⟩

/-- The map of tuples from zero to the contractible complex. -/
def toCone : (⟨X, 1, fun _ => zeroFlat X⟩ : KFlatTuple P) ⟶ ⟨X, 1, fun _ => coneFlat X⟩ :=
  KFlatTuple.ofHoms fun _ => ObjectProperty.homMk 0

/-- The zero map out of the structure sheaf. -/
def unitToZero : unitTuple X ⟶ ⟨X, 1, fun _ => zeroFlat X⟩ :=
  KFlatTuple.ofHoms (K := fun _ => (⟨unitComplex X.obj.left, isKFlatQuasicoherent_single_unit _⟩ :
    (isKFlatQuasicoherent X.obj.left).FullSubcategory)) fun _ => ObjectProperty.homMk 0

/-- Componentwise quasi-isomorphisms over the identity belong to the class that is inverted. -/
theorem quasiIso_ofHoms {n : ℕ} {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) (h : ∀ i, QuasiIso (φ i).hom) :
    KFlatTuple.quasiIso P (KFlatTuple.ofHoms φ) :=
  ⟨X, n, K, L, φ, h, ⟨Iso.refl _⟩⟩

/-- The map from zero to a contractible complex is inverted. -/
theorem quasiIso_toCone : KFlatTuple.quasiIso P (toCone X) := by
  refine quasiIso_ofHoms X _ fun i => ⟨fun n => (quasiIsoAt_iff_exactAt _ _ ?_).2 ?_⟩
  · exact ShortComplex.exact_of_isZero_X₂ _
      ((eval _ _ n).map_isZero (Limits.isZero_zero (CochainComplex X.obj.left.Modules ℤ)))
  · exact (CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 inferInstance n

/-- A tuple isomorphic to that of the zero complex has no sections in degree zero. -/
theorem eq_zero_of_iso {B : KFlatTuple P}
    (e : (⟨X, 1, fun _ => zeroFlat X⟩ : KFlatTuple P) ≅ B) (U : B.base.obj.left.Opens)
    (s : ∀ i, Γ((B.complex i).obj.X 0, U)) : s = 0 := by
  suffices key : ∀ f : B ⟶ B, f = e.inv ≫ e.hom → values f U s = 0 from
    (values_id B U s).symm.trans (key (𝟙 B) e.inv_hom_id.symm)
  rintro f rfl
  funext j
  obtain ⟨i, hi⟩ := exists_index_eq e j
  rw [values_comp]
  refine values_zero e.hom _ _ j i hi ?_
  exact eq_zero_of_isZero
    ((eval _ _ 0).map_isZero (Limits.isZero_zero (CochainComplex X.obj.left.Modules ℤ))) _

/-- The map from zero to a contractible complex has no inverse, on a non-empty scheme. -/
theorem not_isIso_toCone [Nonempty X.obj.left] : ¬ IsIso (toCone X) := by
  intro h
  have key : Modules.Hom.app ((CochainComplex.mappingCone.inr (𝟙 (unitComplex X.obj.left))).f 0) ⊤
      (oneSection X ⊤) = 0 :=
    congrFun (eq_zero_of_iso X (asIso (toCone X)) ⊤ fun _ =>
      Modules.Hom.app ((CochainComplex.mappingCone.inr (𝟙 (unitComplex X.obj.left))).f 0) ⊤
        (oneSection X ⊤)) ⟨0, Nat.one_pos⟩
  have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  refine oneSection_ne_zero X ⊤ ?_
  have key' := congrArg (Modules.Hom.app
    ((CochainComplex.mappingCone.snd (𝟙 (unitComplex X.obj.left))).v 0 0 (add_zero 0)) ⊤) key
  rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app,
    CochainComplex.mappingCone.inr_f_snd_v, map_zero] at key'
  exact key'

/-- Some inverted map is not an isomorphism. -/
theorem exists_quasiIso_not_isIso [Nonempty X.obj.left] :
    ∃ (A B : KFlatTuple P) (f : A ⟶ B), KFlatTuple.quasiIso P f ∧ ¬ IsIso f :=
  ⟨_, _, toCone X, quasiIso_toCone X, not_isIso_toCone X⟩

/-- The class of inverted maps is closed under isomorphisms of arrows. -/
theorem quasiIso_respectsIso :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)}, (KFlatTuple.quasiIso P).RespectsIso :=
  fun {_ _} => MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e
    ⟨X, n, K, L, φ, h, ⟨e'⟩⟩ => ⟨X, n, K, L, φ, h, ⟨e.symm ≪≫ e'⟩⟩

/-- Inverted maps lie over isomorphisms of schemes and of pointed sets. -/
theorem isIso_proj_map_of_quasiIso {A B : KFlatTuple P} {f : A ⟶ B}
    (hf : KFlatTuple.quasiIso P f) : IsIso (KFlatTuple.proj.{u}.map f) := by
  obtain ⟨Y, n, K, L, φ, -, ⟨e⟩⟩ := hf
  have : IsIso (KFlatTuple.proj.{u}.map (KFlatTuple.ofHoms φ)) :=
    inferInstanceAs (IsIso (𝟙 ((op Y, FinPtd.of n) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (KFlatTuple.proj.{u}.mapArrow.mapIso e)).2 this

/-- The zero map out of the structure sheaf of a non-empty scheme is not inverted. -/
theorem not_quasiIso_unitToZero [Nonempty X.obj.left] :
    ¬ KFlatTuple.quasiIso P (unitToZero X) := by
  rintro ⟨Y, n, K, L, φ, hφ, ⟨e⟩⟩
  let a : unitTuple X ≅ (⟨Y, n, K⟩ : KFlatTuple P) := Arrow.leftFunc.mapIso e
  let c : (⟨X, 1, fun _ => zeroFlat X⟩ : KFlatTuple P) ≅ ⟨Y, n, L⟩ := Arrow.rightFunc.mapIso e
  have hL : ∀ j, (L j).obj.ExactAt 0 := fun j => by
    refine ShortComplex.exact_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2 ?_)
    ext U t
    exact (Function.update_self j t (0 : ∀ i, Γ((L i).obj.X 0, U))).symm.trans
      (congrFun (eq_zero_of_iso X c U (Function.update 0 j t)) j)
  have hK : ∀ j, (K j).obj.ExactAt 0 := fun j => by
    have := hφ j
    exact (exactAt_iff_of_quasiIsoAt (φ j).hom 0).2 (hL j)
  let one : ∀ i, Γ(((unitTuple X).complex i).obj.X 0, ⊤) := fun _ => oneSection X ⊤
  let y := values a.hom ⊤ one
  have hy : ∀ j, ((K j).obj.d 0 1).app _ (y j) = 0 := fun j => by
    refine ((a.hom.map j).leibniz ⊤ (fun i => ⟨0, one i.1⟩) 0).trans
      (Finset.sum_eq_zero fun i _ => ?_)
    have hd : (GradedSection.differential (⟨0, one i.1⟩ :
        GradedSection (unitComplex X.obj.left) ⊤)) = ⟨1, (0 : Γ(X.obj.left, ⊤)) • 0⟩ := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [zero_smul]
      exact eq_zero_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _
        (by norm_num : (1 : ℤ) ≠ 0)) _
    refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
    refine (congrArg (fun t => (a.hom.map j).app ⊤ (Function.update _ i t) _) hd).trans ?_
    exact ((a.hom.map j).map_smul ⊤ _ i 1 0 0 _).trans
      ((congrArg (· • _) (map_zero (a.hom.base.left.app ⊤).hom)).trans (zero_smul _ _))
  obtain ⟨x⟩ := (inferInstance : Nonempty X.obj.left)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y.obj.left)
    (x := a.inv.base.left.base x) (U := ⊤) trivial
  have hres : ∀ j, ∃ z, ((K j).obj.d (-1) 0).app W z =
      ((K j).obj.X 0).presheaf.map (homOfLE le_top).op (y j) := fun j => by
    have := (K j).property.1
    let T := (K j).obj.sc' (-1) 0 1
    have h₁ : T.X₁.IsQuasicoherent := this (-1)
    have h₂ : T.X₂.IsQuasicoherent := this 0
    have h₃ : T.X₃.IsQuasicoherent := this 1
    refine Modules.exists_app_eq_of_exact_of_isAffineOpen hW
      ((exactAt_iff' _ (-1) 0 1 (by simp) (by simp)).1 (hK j)) _ ?_
    refine (NatTrans.naturality_apply ((K j).obj.d 0 1).mapPresheaf _ _).trans ?_
    exact (congrArg _ (hy j)).trans (map_zero _)
  let j₁ : Fin (unitTuple X).arity := ⟨0, Nat.one_pos⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, a.inv.index j = some j₁ :=
    exists_index_eq a.symm _
  obtain ⟨z, hz⟩ := hres j₀
  let w : ∀ b : {b // a.inv.index b = some j₁},
      GradedSection (K b.1).obj W :=
    fun b => ⟨0, ((K b.1).obj.X 0).presheaf.map (homOfLE le_top).op (y b.1)⟩
  have hw : (a.inv.map j₁).app W w 0 = 0 := by
    let w' := Function.update w ⟨j₀, hj₀⟩ ⟨-1, z⟩
    have hdeg : (a.inv.map j₁).app W w' (-1) = 0 :=
      eq_zero_of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _
        (by norm_num : (-1 : ℤ) ≠ 0)) _
    have hl := (a.inv.map j₁).leibniz W w' (-1)
    rw [hdeg, map_zero, Finset.sum_eq_single ⟨j₀, hj₀⟩] at hl
    · have e₁ : Function.update w' ⟨j₀, hj₀⟩ (w' ⟨j₀, hj₀⟩).differential = w := by
        simp only [w', Function.update_self, Function.update_idem]
        exact Function.update_eq_self_iff.2 (Sigma.ext (show (-1 : ℤ) + 1 = 0 by norm_num)
          (heq_of_eq hz))
      have hl' : (0 : Γ((unitComplex X.obj.left).X (-1 + 1), a.inv.base.left ⁻¹ᵁ W)) = _ :=
        hl.trans (congrArg (fun t => _ • (a.inv.map j₁).app W t (-1 + 1)) e₁)
      exact (smul_eq_zero_iff_eq _).1 hl'.symm
    · intro b _ hb
      have hd : Function.update w' b (w' b).differential =
          Function.update w' b ⟨1, (0 : Γ(Y.obj.left, W)) • 0⟩ := by
        simp only [w', Function.update_of_ne hb]
        refine congrArg (Function.update _ b) (Sigma.ext rfl (heq_of_eq ?_))
        rw [zero_smul]
        exact (NatTrans.naturality_apply ((K b.1).obj.d 0 1).mapPresheaf _ _).trans
          ((congrArg _ (hy b.1)).trans (map_zero _))
      refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
      refine (congrArg (fun t => (a.inv.map j₁).app W t _) hd).trans ?_
      exact ((a.inv.map j₁).map_smul W _ b 1 0 0 _).trans
        ((congrArg (· • _) (map_zero (a.inv.base.left.app W).hom)).trans (zero_smul _ _))
    · exact fun h => absurd (Finset.mem_univ _) h
  have hone := congrFun (values_comp a.hom a.inv ⊤ one) j₁
  have key : ∀ f : unitTuple X ⟶ unitTuple X, f = a.hom ≫ a.inv → ∀ V : X.obj.left.Opens,
      V ≤ a.inv.base.left ⁻¹ᵁ W → (h : V ≤ f.base.left ⁻¹ᵁ ⊤) →
      ((unitComplex X.obj.left).X 0).presheaf.map (homOfLE h).op
        (values f ⊤ one j₁) = 0 := by
    rintro f rfl V hV h
    rw [hone]
    have hn := (a.inv.map j₁).naturality (homOfLE (le_top : W ≤ ⊤))
      (fun b => ⟨0, y b.1⟩) 0
    have hn' : ((unitComplex X.obj.left).X 0).presheaf.map
        ((TopologicalSpace.Opens.map a.inv.base.left.base).map (homOfLE (le_top : W ≤ ⊤))).op
        ((a.inv.map j₁).app ⊤ (fun b => ⟨0, y b.1⟩) 0) = 0 := hn.trans hw
    exact ((ConcreteCategory.congr_hom (((unitComplex X.obj.left).X 0).presheaf.map_comp
      ((TopologicalSpace.Opens.map a.inv.base.left.base).map (homOfLE (le_top : W ≤ ⊤))).op
      (homOfLE hV).op) _).trans (congrArg _ (show values a.inv _ y j₁ = _ from rfl))).trans
        ((congrArg (((unitComplex X.obj.left).X 0).presheaf.map (homOfLE hV).op) hn').trans
          (map_zero (((unitComplex X.obj.left).X 0).presheaf.map (homOfLE hV).op).hom))
  have h0 := key _ a.hom_inv_id.symm (a.inv.base.left ⁻¹ᵁ W) le_rfl le_top
  rw [values_id] at h0
  have : Nonempty (a.inv.base.left ⁻¹ᵁ W : X.obj.left.Opens) := ⟨⟨x, hxW⟩⟩
  exact oneSection_ne_zero X _ ((res_oneSection X _).symm.trans h0)

/-- On a non-empty scheme some componentwise map is not inverted. -/
theorem exists_not_quasiIso :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory),
      Nonempty X.obj.left →
      ∃ (n : ℕ) (K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory)
        (φ : ∀ i, K i ⟶ L i), ¬ KFlatTuple.quasiIso P (KFlatTuple.ofHoms φ) :=
  fun X hX => haveI := hX
    ⟨1, fun _ => ⟨unitComplex X.obj.left, isKFlatQuasicoherent_single_unit _⟩,
      fun _ => zeroFlat X, fun _ => ObjectProperty.homMk 0, not_quasiIso_unitToZero X⟩

/-- The empty tuple of maps is inverted. -/
theorem quasiIso_empty :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory)
      (K L : Fin 0 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) (φ : ∀ i, K i ⟶ L i),
      KFlatTuple.quasiIso P (KFlatTuple.ofHoms φ) :=
  fun X _ _ φ => quasiIso_ofHoms X φ fun i => i.elim0

section Family

/-- The category of tuples, not localised, is no family when `X` is non-empty. -/
theorem not_isDerivedQCohFamily_id [Nonempty X.obj.left] :
    ¬ IsDerivedQCohFamily P (𝟙 (nerve (KFlatTuple P))) (nerveMap (KFlatTuple.proj.{u} (P := P))) :=
  fun h => not_isIso_toCone X (SSet.isIso_of_isInvertibleEdge_nerve_mk₁ (toCone X)
    ((InfinityCat.isLocalizationAt_mem_of_isLocalization h.isLocalization).1
      (ComposableArrows.mk₁ (toCone X)) (quasiIso_toCone X)))

variable {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E}
  {q : E ⟶ nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})}

/-- The total space of a family is a localisation in the sense of homotopy categories. -/
theorem isLocalizationAt (hq : IsDerivedQCohFamily P L q) :
    SSet.IsLocalizationAt (fun e => KFlatTuple.quasiIso P (e : ComposableArrows _ 1).hom) L :=
  have := hq.isLocalization.1
  InfinityCat.isLocalizationAt_mem_of_isLocalization hq.isLocalization

/-- A family sends componentwise quasi-isomorphisms to invertible edges. -/
theorem isInvertibleEdge_image (hq : IsDerivedQCohFamily P L q) {n : ℕ}
    {K M : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : ∀ i, K i ⟶ M i)
    (h : ∀ i, QuasiIso (φ i).hom) :
    E.IsInvertibleEdge (L.app _ (ComposableArrows.mk₁ (KFlatTuple.ofHoms φ))) :=
  (isLocalizationAt hq).1 _ (quasiIso_ofHoms X φ h)

/-- A functor to a category that inverts quasi-isomorphisms extends to the family. -/
theorem exists_extension (hq : IsDerivedQCohFamily P L q) {D : Type (u + 1)}
    [Category.{u + 1} D] (G : KFlatTuple P ⥤ D) (hG : (KFlatTuple.quasiIso P).IsInvertedBy G) :
    ∃ F : E ⟶ nerve D, Nonempty (InfinityCat.functorOfMap (L ≫ F) ≅ G) :=
  InfinityCat.exists_extension_of_isLocalizationAt (isLocalizationAt hq) G hG

/-- A tuple goes to an object over its scheme and its length. -/
theorem app_proj (hq : IsDerivedQCohFamily P L q) (A : KFlatTuple P) :
    q.app (op ⦋0⦌) (L.app (op ⦋0⦌) (nerveEquiv.symm A)) =
      nerveEquiv.symm (KFlatTuple.proj.{u}.obj A) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (nerveEquiv.symm A)) hq.comp_proj).trans
    (ComposableArrows.ext₀ rfl)

/-- The fibres of a family are quasicategories. -/
theorem quasicategory_fibre (hq : IsDerivedQCohFamily P L q)
    (s : (nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) _⦋0⦌) :
    SSet.Quasicategory (InfinityCat.fibre q s : SSet.{u + 1}) :=
  have := hq.isLocalization.1
  @InfinityCat.quasicategory_fibre _ _ q (InfinityCat.innerFibration_of_quasicategory_nerve q) s

/-- Families exist, and where `X` is non-empty they invert a morphism of tuples that is not
invertible. -/
theorem exists_family_inverting [Nonempty X.obj.left] :
    ∃ (E : SSet.{u + 1}) (L : nerve (KFlatTuple P) ⟶ E)
      (q : E ⟶ nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})), IsDerivedQCohFamily P L q ∧
      IsCoCartesianFibration q ∧ ¬ IsIso (toCone X) ∧
      E.IsInvertibleEdge (L.app _ (ComposableArrows.mk₁ (toCone X))) := by
  obtain ⟨E, L, q, h, hq⟩ := exists_isDerivedQCohFamily P
  exact ⟨E, L, q, h, hq, not_isIso_toCone X, (isLocalizationAt h).1 _ (quasiIso_toCone X)⟩

/-- Every object over a scheme is joined by an invertible edge to a K-flat complex. -/
theorem exists_edge_kFlat (hq : IsDerivedQCohFamily P L q) (x) :
    ∃ K, ∃ a : SSet.Edge x ((hq.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)),
      InfinityCat.IsInvertibleEdge a := by
  obtain ⟨K, hK⟩ := hq.exists_isRepresentedBy x
  exact ⟨K, (hq.isRepresentedBy_iff x K).1 hK⟩

/-- On a quasi-compact separated scheme two K-flat complexes are joined by an invertible edge of a
family if and only if they are isomorphic in the derived category. -/
theorem exists_edge_iff_nonempty_iso (hq : IsDerivedQCohFamily P L q) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left]
    [HasDerivedCategory.{u + 1} (Modules.qcProp X.obj.left).FullSubcategory] (K M) :
    (∃ a : SSet.Edge ((hq.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K))
        ((hq.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm M)),
        InfinityCat.IsInvertibleEdge a) ↔
      Nonempty ((Modules.kFlatToDerived X.obj.left).obj K ≅
        (Modules.kFlatToDerived X.obj.left).obj M) := by
  have := Modules.isLocalization_kFlatToDerived (X := X.obj.left)
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨F, ⟨θ⟩⟩ := InfinityCat.exists_extension_of_isLocalizationAt
      (hq.isLocalizationAt_modelLocalization X) (Modules.kFlatToDerived X.obj.left)
      (Localization.inverts _ (kFlatQuasiIso X.obj.left))
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (ha.map F)
    exact ⟨(θ.app K).symm ≪≫ @asIso _ _ _ _ (nerve.homEquiv (a.map F)) this ≪≫ θ.app M⟩
  · rintro ⟨e⟩
    exact hq.exists_edge_of_iso_kFlatToDerived e

end Family

section Cohomology

/-!
Classes of global cocycles in degree zero are a functor of tuples that inverts componentwise
quasi-isomorphisms over affine schemes.  So a family over affine schemes keeps the structure sheaf
of a non-empty scheme apart from zero.
-/

/-- Global cocycles in degree zero. -/
abbrev Cocycle {Z : Scheme.{u}} (K : CochainComplex Z.Modules ℤ) : Type u :=
  {s : Γ(K.X 0, ⊤) // (K.d 0 1).app ⊤ s = 0}

/-- Global cocycles that differ by a global coboundary. -/
def coboundarySetoid {Z : Scheme.{u}} (K : CochainComplex Z.Modules ℤ) : Setoid (Cocycle K) where
  r s t := ∃ w : Γ(K.X (-1), ⊤), s.1 = t.1 + (K.d (-1) 0).app ⊤ w
  iseqv := by
    refine ⟨fun s => ⟨0, by rw [map_zero, add_zero]⟩, fun {s t} ⟨w, h⟩ => ⟨-w, ?_⟩,
      fun {s t r} ⟨w, h⟩ ⟨v, h'⟩ => ⟨v + w, ?_⟩⟩
    · rw [h, map_neg]; abel
    · rw [h, h', map_add]; abel

/-- Global cohomology in degree zero. -/
abbrev GlobalH0 {Z : Scheme.{u}} (K : CochainComplex Z.Modules ℤ) : Type u :=
  Quotient (coboundarySetoid K)

section Multilinear

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}
  (φ : ComplexMultilinearMap f K L)

/-- A multilinear map vanishes when one variable is zero. -/
theorem app_update_zero (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι) (m n : ℤ) :
    φ.app U (Function.update x a ⟨m, 0⟩) n = 0 := by
  refine (congrArg (fun t => φ.app U (Function.update x a ⟨m, t⟩) n)
    (zero_smul Γ(X, U) (0 : Γ((K a).X m, U))).symm).trans ?_
  exact (φ.map_smul U x a m 0 0 n).trans
    ((congrArg (· • _) (map_zero (f.app U).hom)).trans (zero_smul _ _))

/-- Values at cocycles of degree zero are cocycles. -/
theorem d_app_cocycle (s : ∀ a, Cocycle (K a)) :
    (L.d 0 1).app ⊤ (φ.app ⊤ (fun a => ⟨0, (s a).1⟩) 0) = 0 := by
  refine (φ.leibniz ⊤ (fun a => ⟨0, (s a).1⟩) 0).trans (Finset.sum_eq_zero fun a _ => ?_)
  have hd : GradedSection.differential (⟨0, (s a).1⟩ : GradedSection (K a) ⊤) = ⟨1, 0⟩ :=
    Sigma.ext rfl (heq_of_eq (s a).2)
  refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
  exact (congrArg (fun t => φ.app ⊤ (Function.update _ a t) _) hd).trans
    (app_update_zero φ _ _ _ _ _)

/-- A coboundary in one variable goes to a coboundary. -/
theorem exists_app_update_coboundary (s : ∀ a, Cocycle (K a)) (a : ι)
    (w : Γ((K a).X (-1), ⊤)) :
    ∃ v : Γ(L.X (-1), f ⁻¹ᵁ ⊤), φ.app ⊤ (Function.update (fun b => ⟨0, (s b).1⟩) a
      ⟨0, ((K a).d (-1) 0).app ⊤ w⟩) 0 = (L.d (-1) 0).app _ v := by
  let x : ∀ b, GradedSection (K b) ⊤ := Function.update (fun b => ⟨0, (s b).1⟩) a ⟨-1, w⟩
  refine ⟨φ.app ⊤ x (-1), ?_⟩
  refine ((φ.leibniz ⊤ x (-1)).trans ?_).symm
  rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h)]
  · have hsum : (∑ b ∈ Finset.univ.filter (· < a), (x b).1) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        simp only [x, Function.update_of_ne (Finset.mem_filter.1 hb).2.ne]
    rw [hsum, Int.negOnePow_zero, one_smul]
    simp only [x, Function.update_self, Function.update_idem]
    rfl
  · have hd : (x b).differential = ⟨1, 0⟩ := by
      simp only [x, Function.update_of_ne hb]
      exact Sigma.ext rfl (heq_of_eq (s b).2)
    refine (congrArg (fun t => _ • t) ?_).trans (smul_zero _)
    exact (congrArg (fun t => φ.app ⊤ (Function.update _ b t) _) hd).trans
      (app_update_zero φ _ _ _ _ _)

/-- Values at cohomologous cocycles differ by a coboundary. -/
theorem exists_app_eq_add_coboundary (s t : ∀ a, Cocycle (K a))
    (h : ∀ a, (coboundarySetoid (K a)).r (s a) (t a)) (A : Finset ι) :
    ∀ y : ∀ a, Cocycle (K a), (∀ a ∈ A, y a = s a) → (∀ a ∉ A, y a = t a) →
      ∃ v : Γ(L.X (-1), f ⁻¹ᵁ ⊤), φ.app ⊤ (fun a => ⟨0, (y a).1⟩) 0 =
        φ.app ⊤ (fun a => ⟨0, (t a).1⟩) 0 + (L.d (-1) 0).app _ v := by
  induction A using Finset.induction with
  | empty =>
    intro y _ hy
    obtain rfl : y = t := funext fun a => hy a (Finset.notMem_empty a)
    exact ⟨0, by rw [map_zero, add_zero]⟩
  | @insert a A ha ih =>
    intro y hs ht
    obtain ⟨v, hv⟩ := ih (Function.update y a (t a))
      (fun b hb => (Function.update_of_ne (ne_of_mem_of_not_mem hb ha) _ _).trans
        (hs b (Finset.mem_insert_of_mem hb)))
      (fun b hb => by
        by_cases hba : b = a
        · subst hba; rw [Function.update_self]
        · rw [Function.update_of_ne hba]
          exact ht b (fun h' => (Finset.mem_insert.1 h').elim hba hb))
    obtain ⟨w, hw⟩ := h a
    obtain ⟨v', hv'⟩ := exists_app_update_coboundary φ (Function.update y a (t a)) a w
    refine ⟨v + v', ?_⟩
    have hy : (fun b => (⟨0, (y b).1⟩ : GradedSection (K b) ⊤)) =
        Function.update (fun b => ⟨0, ((Function.update y a (t a)) b).1⟩) a
          ⟨0, (t a).1 + ((K a).d (-1) 0).app ⊤ w⟩ := by
      funext b
      by_cases hba : b = a
      · subst hba; rw [Function.update_self, hs b (Finset.mem_insert_self b A), hw]
      · rw [Function.update_of_ne hba, Function.update_of_ne hba]
    have ht' : Function.update (fun b => (⟨0, ((Function.update y a (t a)) b).1⟩ :
        GradedSection (K b) ⊤)) a ⟨0, (t a).1⟩ =
        fun b => ⟨0, ((Function.update y a (t a)) b).1⟩ := by
      refine Function.update_eq_self_iff.2 ?_
      rw [Function.update_self]
    rw [hy, φ.map_add, ht', hv, hv', map_add]
    abel

/-- Values at cohomologous cocycles are cohomologous. -/
theorem rel_app (s t : ∀ a, Cocycle (K a)) (h : ∀ a, (coboundarySetoid (K a)).r (s a) (t a)) :
    (coboundarySetoid L).r ⟨_, d_app_cocycle φ s⟩ ⟨_, d_app_cocycle φ t⟩ :=
  exists_app_eq_add_coboundary φ s t h Finset.univ s (fun _ _ => rfl)
    (fun a ha => absurd (Finset.mem_univ a) ha)

end Multilinear

variable {A B C : KFlatTuple P}

/-- The image of cocycles under a morphism of tuples. -/
def cocycleMap (f : A ⟶ B) (s : ∀ i, Cocycle (A.complex i).obj) (j : Fin B.arity) :
    Cocycle (B.complex j).obj :=
  ⟨values f ⊤ (fun i => (s i).1) j, d_app_cocycle (f.map j) fun a => s a.1⟩

/-- The identity fixes cocycles. -/
theorem cocycleMap_id (s : ∀ i, Cocycle (A.complex i).obj) : cocycleMap (𝟙 A) s = s :=
  funext fun j => Subtype.ext (congrFun (values_id A ⊤ fun i => (s i).1) j)

/-- The images of cocycles compose. -/
theorem cocycleMap_comp (f : A ⟶ B) (g : B ⟶ C) (s : ∀ i, Cocycle (A.complex i).obj) :
    cocycleMap (f ≫ g) s = cocycleMap g (cocycleMap f s) :=
  funext fun j => Subtype.ext (congrFun (values_comp f g ⊤ fun i => (s i).1) j)

variable (P) in
/-- Tuples of classes of global cocycles in degree zero, as a functor of tuples. -/
def globalH0Functor : KFlatTuple P ⥤ Type u where
  obj A := ∀ i, GlobalH0 (A.complex i).obj
  map f := ↾fun q => fun j => ⟦cocycleMap f (fun i => (q i).out) j⟧
  map_id A := by
    ext q j
    show ⟦cocycleMap (𝟙 A) _ j⟧ = q j
    rw [cocycleMap_id]
    exact Quotient.out_eq _
  map_comp {A B C} f g := by
    ext q k
    refine Quotient.sound ?_
    rw [cocycleMap_comp]
    exact rel_app (g.map k) _ _ fun j =>
      (coboundarySetoid _).symm (Quotient.exact (Quotient.out_eq (s := coboundarySetoid _) _))

/-- The cone of a map of K-flat complexes of quasi-coherent sheaves has quasi-coherent terms. -/
theorem isQuasicoherent_mappingCone {Z : Scheme.{u}} {K L : CochainComplex Z.Modules ℤ}
    (φ : K ⟶ L) (hK : ∀ n, (K.X n).IsQuasicoherent) (hL : ∀ n, (L.X n).IsQuasicoherent) (n : ℤ) :
    ((CochainComplex.mappingCone φ).X n).IsQuasicoherent :=
  (Modules.qcProp Z).prop_of_iso (homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
    ((Modules.qcProp Z).prop_of_iso (biprod.isoProd _ _).symm
      (ObjectProperty.prop_prod (Modules.qcProp Z) _ _ (hK (n + 1)) (hL n)))

open CochainComplex.mappingCone in
/-- On an affine scheme a quasi-isomorphism is bijective on classes of global cocycles. -/
theorem bijective_h0 {Z : Scheme.{u}} [IsAffine Z] {K L : CochainComplex Z.Modules ℤ}
    (φ : K ⟶ L) (hK : ∀ n, (K.X n).IsQuasicoherent) (hL : ∀ n, (L.X n).IsQuasicoherent)
    [QuasiIso φ] :
    (∀ t : Cocycle L, ∃ s : Cocycle K, ∃ v, t.1 = (φ.f 0).app ⊤ s.1 + (L.d (-1) 0).app ⊤ v) ∧
      ∀ (s : Cocycle K) (v : Γ(L.X (-1), ⊤)), (φ.f 0).app ⊤ s.1 = (L.d (-1) 0).app ⊤ v →
        ∃ u, s.1 = (K.d (-1) 0).app ⊤ u := by
  let M := CochainComplex.mappingCone φ
  have hM : ∀ n, (M.X n).IsQuasicoherent := isQuasicoherent_mappingCone φ hK hL
  have hac := (CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 inferInstance
  have hex : ∀ i j k : ℤ, i + 1 = j → j + 1 = k → ∀ c : Γ(M.X j, ⊤),
      (M.d j k).app ⊤ c = 0 → ∃ e, (M.d i j).app ⊤ e = c := by
    rintro i j k rfl rfl c hc
    have : (M.sc' i (i + 1) (i + 1 + 1)).X₁.IsQuasicoherent := hM i
    have : (M.sc' i (i + 1) (i + 1 + 1)).X₂.IsQuasicoherent := hM (i + 1)
    have : (M.sc' i (i + 1) (i + 1 + 1)).X₃.IsQuasicoherent := hM (i + 1 + 1)
    exact Modules.exists_app_eq_of_exact_of_isAffineOpen (isAffineOpen_top Z)
      ((exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp)).1 (hac (i + 1))) c hc
  have hneg : ∀ {M N : Z.Modules} (f : M ⟶ N) (x : Γ(M, ⊤)),
      Modules.Hom.app (-f) ⊤ x = -Modules.Hom.app f ⊤ x := fun _ _ => rfl
  refine ⟨fun t => ?_, fun s v h => ?_⟩
  · obtain ⟨e, he⟩ := hex (-1) 0 1 rfl rfl (((inr φ).f 0).app ⊤ t.1) (by
      have := congrArg (fun f => Modules.Hom.app f ⊤ t.1) (inr_f_d φ 0 1)
      simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, t.2, map_zero] at this
      exact this)
    let s := ((fst φ).1.v (-1) 0 rfl).app ⊤ e
    have h₁ := congrArg (fun f => Modules.Hom.app f ⊤ e)
      (d_fst_v φ (-1) 0 1 rfl rfl)
    have h₂ := congrArg (fun f => Modules.Hom.app f ⊤ e) (d_snd_v φ (-1) 0 rfl)
    have h₃ := congrArg (fun f => Modules.Hom.app f ⊤ t.1) (inr_f_fst_v φ 0 1 rfl)
    have h₄ := congrArg (fun f => Modules.Hom.app f ⊤ t.1) (inr_f_snd_v φ 0)
    dsimp only [M] at he
    simp only [hneg, Modules.Hom.comp_app, Modules.Hom.add_app,
      ConcreteCategory.comp_apply] at h₁ h₂ h₃ h₄
    rw [he] at h₁ h₂
    refine ⟨⟨s, ?_⟩, ((snd φ).v (-1) (-1) (add_zero _)).app ⊤ e, ?_⟩
    · rw [h₃] at h₁
      simpa using h₁.symm
    · rw [h₄] at h₂
      simpa using h₂
  · let c : Γ(M.X (-1), ⊤) := ((inl φ).v 0 (-1) rfl).app ⊤ s.1 - ((inr φ).f (-1)).app ⊤ v
    have hc : (M.d (-1) 0).app ⊤ c = 0 := by
      have h₁ := congrArg (fun f => Modules.Hom.app f ⊤ s.1) (inl_v_d φ 0 (-1) 1 rfl rfl)
      have h₂ := congrArg (fun f => Modules.Hom.app f ⊤ v) (inr_f_d φ (-1) 0)
      simp only [Modules.Hom.comp_app, Modules.Hom.sub_app, ConcreteCategory.comp_apply,
        AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply, s.2, map_zero, sub_zero, h] at h₁
      simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h₂
      rw [map_sub, h₁, h₂, sub_self]
    obtain ⟨e, he⟩ := hex (-2) (-1) 0 rfl rfl c hc
    refine ⟨-((fst φ).1.v (-2) (-1) rfl).app ⊤ e, ?_⟩
    have h₁ := congrArg (fun f => Modules.Hom.app f ⊤ e) (d_fst_v φ (-2) (-1) 0 rfl rfl)
    have h₂ := congrArg (fun f => Modules.Hom.app f ⊤ s.1) (inl_v_fst_v φ 0 (-1) rfl)
    have h₃ := congrArg (fun f => Modules.Hom.app f ⊤ v) (inr_f_fst_v φ (-1) 0 rfl)
    dsimp only [M] at he
    simp only [hneg, Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h₁ h₂ h₃
    rw [he] at h₁
    simp only [c, map_sub] at h₁
    rw [h₂, h₃] at h₁
    simpa using h₁

/-- On affine schemes the classes invert componentwise quasi-isomorphisms. -/
theorem isInvertedBy_globalH0Functor (hP : ∀ Y, P Y → IsAffine Y.left) :
    (KFlatTuple.quasiIso P).IsInvertedBy (globalH0Functor P) := by
  rintro A B f ⟨X, n, K, L, φ, hφ, ⟨e⟩⟩
  have := hP X.obj X.property
  suffices IsIso ((globalH0Functor P).map (KFlatTuple.ofHoms φ)) from
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      ((globalH0Functor P).mapArrow.mapIso e)).2 this
  have hv : ∀ (s : ∀ i, Cocycle (K i).obj) (j : Fin n),
      (cocycleMap (KFlatTuple.ofHoms φ) s j).1 = ((φ j).hom.f 0).app ⊤ (s j).1 := fun s j =>
    congrArg (((φ j).hom.f 0).app ⊤)
      (GradedSection.component_self (⟨0, (s j).1⟩ : GradedSection (K j).obj ⊤))
  refine (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun q => ?_⟩
  · refine funext fun j => ?_
    obtain ⟨w, hw⟩ := Quotient.exact (congrFun h j)
    rw [hv, hv] at hw
    have := hφ j
    obtain ⟨v, hv'⟩ := (bijective_h0 (φ j).hom (K j).property.1 (L j).property.1).2
      ⟨(p j).out.1 - (q j).out.1, by
        rw [map_sub, (p j).out.2, (q j).out.2, sub_zero]⟩ w
      (by rw [map_sub, hw, add_sub_cancel_left])
    rw [← Quotient.out_eq (p j), ← Quotient.out_eq (q j)]
    exact Quotient.sound ⟨v, sub_eq_iff_eq_add'.1 hv'⟩
  · have := fun j => have := hφ j
      (bijective_h0 (φ j).hom (K j).property.1 (L j).property.1).1 (q j).out
    choose s v hsv using this
    refine ⟨fun i => ⟦s i⟧, funext fun j => ?_⟩
    refine Eq.trans ?_ (Quotient.out_eq (q j))
    refine (Quotient.sound ?_).trans
      (Quotient.sound ?_ : (⟦cocycleMap (KFlatTuple.ofHoms φ) s j⟧ : GlobalH0 _) = _)
    · exact rel_app ((KFlatTuple.ofHoms φ).map j) _ _ fun a =>
        Quotient.exact (Quotient.out_eq (s := coboundarySetoid _) _)
    · refine ⟨-v j, ?_⟩
      rw [hv, hsv j, map_neg]
      abel

variable {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E}
  {q : E ⟶ nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})} (X : P.FullSubcategory)

/-- A family over affine schemes does not invert the zero map out of the structure sheaf. -/
theorem not_isInvertibleEdge_unitToZero (hP : ∀ Y, P Y → IsAffine Y.left)
    (hq : IsDerivedQCohFamily P L q) [Nonempty X.obj.left] :
    ¬ E.IsInvertibleEdge (L.app _ (ComposableArrows.mk₁ (unitToZero X))) := fun h => by
  let G : KFlatTuple P ⥤ AsSmall.{u + 1} (Type u) := globalH0Functor P ⋙ AsSmall.up
  obtain ⟨F, ⟨e⟩⟩ := exists_extension hq G fun _ _ f hf =>
    have : IsIso ((globalH0Functor P).map f) := isInvertedBy_globalH0Functor hP f hf
    inferInstanceAs (IsIso (AsSmall.up.map ((globalH0Functor P).map f)))
  have hF : IsIso ((InfinityCat.functorOfMap (L ≫ F)).map (unitToZero X)) := by
    obtain ⟨I⟩ := h
    let J : SSet.Edge.InvStruct ((nerve.edgeMk (unitToZero X)).map (L ≫ F)) :=
      (I.map F).ofEq rfl
    have h₁ := nerve.homEquiv_comp J.homInvId
    have h₂ := nerve.homEquiv_comp J.invHomId
    exact ⟨nerve.homEquiv J.inv, h₁.trans (nerve.homEquiv_id _), h₂.trans (nerve.homEquiv_id _)⟩
  have hG : IsIso (G.map (unitToZero X)) := (NatIso.isIso_map_iff e _).1 hF
  have := Functor.map_isIso AsSmall.down (G.map (unitToZero X))
  have hinj := ((isIso_iff_bijective _).1
    (show IsIso ((globalH0Functor P).map (unitToZero X)) from this)).1
  have hz : ∀ s : Cocycle (zeroFlat X).obj, s.1 = 0 := fun s => eq_zero_of_isZero
    ((eval _ _ 0).map_isZero (Limits.isZero_zero (CochainComplex X.obj.left.Modules ℤ))) _
  have hd : ∀ s : Γ((unitComplex X.obj.left).X 0, ⊤),
      ((unitComplex X.obj.left).d 0 1).app ⊤ s = 0 := fun s => eq_zero_of_isZero
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ (by norm_num : (1 : ℤ) ≠ 0)) _
  have h01 := hinj (a₁ := fun _ => ⟦⟨oneSection X ⊤, hd _⟩⟧) (a₂ := fun _ => ⟦⟨0, hd _⟩⟧)
    (funext fun j => congrArg Quotient.mk'' (Subtype.ext ((hz _).trans (hz _).symm)))
  obtain ⟨w, hw⟩ := Quotient.exact (congrFun h01 ⟨0, Nat.one_pos⟩)
  have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  refine oneSection_ne_zero X ⊤ (hw.trans ((zero_add _).trans ?_))
  have hw0 : w = 0 := eq_zero_of_isZero
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ (by norm_num : (-1 : ℤ) ≠ 0)) w
  rw [hw0, map_zero]
  rfl

end Cohomology

section EmptySchemes

/-- Over empty schemes the base itself is the family: the derived category of an empty scheme is
a point. -/
theorem isDerivedQCohFamily_empty (hP : ∀ Y, P Y → IsEmpty Y.left) :
    IsDerivedQCohFamily P (nerveMap (KFlatTuple.proj.{u} (P := P))) (𝟙 _) where
  comp_proj := Category.comp_id _
  isLocalization := InfinityCat.isLocalization_of_isLocalizationAt_mem
    (KFlatEmpty.isLocalizationAt_proj hP (KFlatTuple.quasiIso P)
    (fun _ hf => isIso_proj_map_of_quasiIso hf) fun A => by
      have := hP A.base.obj A.base.property
      have e : fromZero A = KFlatTuple.ofHoms (K := fun _ => zeroFlat A.base)
          fun _ => ObjectProperty.homMk 0 := by
        refine KFlatTuple.Hom.ext' rfl rfl fun j V x n => heq_of_eq ?_
        exact (eq_zero_of_isEmpty _ _).trans (eq_zero_of_isEmpty _ _).symm
      rw [e]
      refine quasiIso_ofHoms A.base _ fun i => ⟨fun n => (quasiIsoAt_iff_exactAt _ _ ?_).2 ?_⟩
      · exact ShortComplex.exact_of_isZero_X₂ _
          ((eval _ _ n).map_isZero (Limits.isZero_zero (CochainComplex A.base.obj.left.Modules ℤ)))
      · refine ShortComplex.exact_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2 ?_)
        ext U t
        exact eq_zero_of_isEmpty _ _ |>.trans (eq_zero_of_isEmpty _ _).symm)

/-- Every class of schemes has a family, and it is a coCartesian fibration. -/
theorem exists_family (S : Scheme.{u}) (P : ObjectProperty (Over S)) :
    ∃ (E : SSet.{u + 1}) (L : nerve (KFlatTuple P) ⟶ E)
      (q : E ⟶ nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})),
      IsDerivedQCohFamily P L q ∧ IsCoCartesianFibration q :=
  exists_isDerivedQCohFamily P

/-- In a family, forgetting the second of two complexes lies over the inert map that keeps the
first point. -/
theorem app_forget {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E}
    {q : E ⟶ nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})} (hq : IsDerivedQCohFamily P L q)
    (Y : P.FullSubcategory) :
    q.app (op ⦋1⦌) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ (forgetSecond Y))) =
    ComposableArrows.mk₁
      (X₀ := ((op Y, FinPtd.of 2) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}))
      (X₁ := ((op Y, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}))
      (𝟙 (op Y), ![some 0, none]) :=
  ((congrArg (fun t => t.app (op ⦋1⦌) (ComposableArrows.mk₁ (forgetSecond Y))) hq.comp_proj).trans
    (nerveMap_proj_mk₁ (forgetSecond Y))).trans rfl

end EmptySchemes

section Schemes

/-- An affine scheme over an affine base is quasi-compact and separated over it. -/
theorem quasicompactSeparated_specMap {R A : CommRingCat.{u}} (f : R ⟶ A) :
    quasicompactSeparated (Spec R) (Over.mk (Spec.map f)) :=
  ⟨inferInstanceAs (QuasiCompact (Spec.map f)), inferInstanceAs (IsSeparated (Spec.map f))⟩

/-- The plane without the origin is quasi-compact and separated over its field, and not affine. -/
theorem exists_quasicompactSeparated_not_isAffine (k : Type u) [Field k] :
    ∃ X, quasicompactSeparated (Spec (CommRingCat.of k)) X ∧ ¬ IsAffine X.left := by
  let f := (PlaneMinusOrigin.punctured k).ι ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))
  have : IsLocallyNoetherian (Spec (PlaneMinusOrigin.R k)) := inferInstance
  exact ⟨Over.mk f, ⟨inferInstanceAs (QuasiCompact f), inferInstanceAs (IsSeparated f)⟩,
    PlaneMinusOrigin.not_isAffine_punctured k⟩

/-- An infinite disjoint union of points is not quasi-compact over a point. -/
theorem not_quasicompactSeparated_sigma {R : CommRingCat.{u}} [Nontrivial R] :
    ¬ quasicompactSeparated (Spec R)
      (Over.mk (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec R))) := fun h => by
  have : QuasiCompact (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec R)) := h.1
  have : CompactSpace (∐ fun _ : ULift.{u} ℕ => Spec R : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec R))
  have hc := (sigmaMk fun _ : ULift.{u} ℕ => Spec R).symm.compactSpace
  have hfin : (Set.univ : Set (ULift.{u} ℕ)).Finite := by
    let : TopologicalSpace (ULift.{u} ℕ) := ⊥
    have : DiscreteTopology (ULift.{u} ℕ) := ⟨rfl⟩
    have hsurj : Function.Surjective
        (Sigma.fst : (Σ _ : ULift.{u} ℕ, (Spec R : Scheme.{u})) → ULift.{u} ℕ) :=
      fun n => ⟨⟨n, Classical.arbitrary _⟩, rfl⟩
    have hcont : Continuous
        (Sigma.fst : (Σ _ : ULift.{u} ℕ, (Spec R : Scheme.{u})) → ULift.{u} ℕ) :=
      continuous_sigma fun n => continuous_const
    exact (hsurj.range_eq ▸ isCompact_range hcont).finite_of_discrete
  exact Set.infinite_univ hfin

/-- Every scheme, quasi-compact or not, is quasi-compact and separated over itself. -/
theorem quasicompactSeparated_id :
    ∀ S : Scheme.{u}, quasicompactSeparated S (Over.mk (𝟙 S)) :=
  fun S => ⟨inferInstanceAs (QuasiCompact (𝟙 S)), inferInstanceAs (IsSeparated (𝟙 S))⟩

/-- The affine line with a doubled origin is quasi-compact over its field and not separated, so
it is not quasi-compact and separated. -/
theorem not_quasicompactSeparated_doubledLine :
    ∀ (k : Type u) [Field k], QuasiCompact (AlgebraicGeometry.DoubledLine.toSpec k) ∧
      ¬ quasicompactSeparated (Spec (CommRingCat.of k))
        (Over.mk (AlgebraicGeometry.DoubledLine.toSpec k)) := fun k _ =>
  ⟨(quasiCompact_iff_compactSpace _).2 (AlgebraicGeometry.DoubledLine.compactSpace_doubledLine k),
    fun h => AlgebraicGeometry.DoubledLine.not_isSeparated_toSpec k h.2⟩

end Schemes

section Base

/-- The base has no vertex if no scheme has the property. -/
theorem isEmpty_operatorBase :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)}, (∀ Y, ¬ P Y) →
      IsEmpty ((operatorBase P) _⦋0⦌) :=
  fun h => ⟨fun v => h _ (nerveEquiv v).1.unop.property⟩

/-- Over one scheme the base has a vertex for each number of points. -/
theorem infinite_operatorBase :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)} (_ : P.FullSubcategory),
      Infinite ((operatorBase P) _⦋0⦌) := fun {_ P} X =>
  Infinite.of_injective (fun n : ℕ =>
    nerveEquiv.symm ((op X, FinPtd.of n) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}))
    fun _ _ h => congrArg (fun a : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1} => a.2.down)
      (nerveEquiv.symm.injective h)

/-- The vertex of the base given by a scheme and the pointed set with `n` points besides its base
point. -/
def vertex {S : Scheme.{u}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory) (n : ℕ) :
    (operatorBase P) _⦋0⦌ :=
  nerveEquiv.symm ((op X, FinPtd.of n) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})

/-- The maps from `{*, 1, …, m}` to `{*, 1, …, n}` that preserve the base point `*`. -/
abbrev PointedMap (m n : ℕ) : Type :=
  {f : Option (Fin m) → Option (Fin n) // f none = none}

/-- The pointed maps are the morphisms of the category of pointed finite sets. -/
def pointedMapEquiv (m n : ℕ) : (FinPtd.of.{u + 1} m ⟶ FinPtd.of n) ≃ PointedMap m n where
  toFun f := ⟨fun x => x.bind f, rfl⟩
  invFun f := fun i => f.1 (some i)
  left_inv _ := rfl
  right_inv f := by
    refine Subtype.ext (funext fun x => ?_)
    cases x
    · exact f.2.symm
    · rfl

/-- The edges of the base as pairs. -/
def edgeEquiv (X Y : P.FullSubcategory) (m n : ℕ) :
    SSet.Edge (vertex X m) (vertex Y n) ≃ (Y ⟶ X) × PointedMap m n :=
  nerve.homEquiv.trans (Equiv.prodCongr (opEquiv _ _) (pointedMapEquiv.{u} m n))

/-- The base is the nerve of the following category: a morphism from `(X, m)` to `(Y, n)` is a
morphism from `Y` to `X` over `S` with a map of sets from `{*, 1, …, m}` to `{*, 1, …, n}` that
preserves the base point, and both are composed as usual. -/
theorem exists_edge_equiv :
    ∀ {S : Scheme.{u}} {P : ObjectProperty (Over S)},
      ∃ φ : ∀ (X Y : P.FullSubcategory) (m n : ℕ),
          SSet.Edge (vertex X m) (vertex Y n) ≃ (Y ⟶ X) × PointedMap m n,
        (∀ X m, φ X X m m (SSet.Edge.id _) = (𝟙 X, ⟨id, rfl⟩)) ∧
        ∀ (X Y Z : P.FullSubcategory) (l m n : ℕ) (a : SSet.Edge (vertex X l) (vertex Y m))
          (b : SSet.Edge (vertex Y m) (vertex Z n)) (c : SSet.Edge (vertex X l) (vertex Z n)),
          Nonempty (SSet.Edge.CompStruct a b c) ↔
            (φ X Z l n c).1 = (φ Y Z m n b).1 ≫ (φ X Y l m a).1 ∧
              (φ X Z l n c).2.1 = (φ Y Z m n b).2.1 ∘ (φ X Y l m a).2.1 := by
  refine ⟨edgeEquiv, fun X m => ?_, fun X Y Z l m n a b c => ?_⟩
  · refine (congrArg (Equiv.prodCongr (opEquiv _ _) (pointedMapEquiv.{u} m m))
      (nerve.homEquiv_id (vertex X m))).trans (Prod.ext rfl (Subtype.ext (funext fun x => ?_)))
    cases x <;> rfl
  · have key : Nonempty (SSet.Edge.CompStruct a b c) ↔
        nerve.homEquiv a ≫ nerve.homEquiv b = nerve.homEquiv c := by
      refine ⟨fun ⟨h⟩ => nerve.homEquiv_comp h, ?_⟩
      obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective a
      obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective b
      obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective c
      intro hfg
      refine (nerve.nonempty_compStruct_iff f g h).2 ?_
      rw [← nerve.homEquiv_edgeMk f, ← nerve.homEquiv_edgeMk g, ← nerve.homEquiv_edgeMk h]
      exact hfg
    rw [key]
    constructor
    · intro h
      refine ⟨congrArg (fun t => t.1.unop) h.symm, funext fun x => ?_⟩
      refine (congrArg (fun t => (pointedMapEquiv.{u} l n t.2).1 x) h.symm).trans ?_
      cases x <;> rfl
    · rintro ⟨h₁, h₂⟩
      refine Prod.ext (Quiver.Hom.unop_inj h₁.symm) (funext fun i => ?_)
      exact (congrFun h₂ (some i)).symm

/-- Over each morphism of schemes there are `(n + 1) ^ m` edges, one for each pointed map: so one
edge leads from the pointed set `{*, 1}` to `{*}`, although no map leads from `{1}` to the empty
set. -/
theorem card_edge (X Y : P.FullSubcategory) (m n : ℕ) :
    Nat.card (SSet.Edge (vertex X m) (vertex Y n)) = Nat.card (Y ⟶ X) * (n + 1) ^ m := by
  have h : Nat.card (PointedMap m n) = (n + 1) ^ m := by
    rw [← Nat.card_congr (pointedMapEquiv.{u} m n)]
    change Nat.card (Fin m → Option (Fin n)) = (n + 1) ^ m
    simp
  rw [Nat.card_congr (edgeEquiv X Y m n), Nat.card_prod, h]

/-- Over the scheme `S` alone the base has a vertex with exactly one edge to every vertex and
exactly one from it: the set that consists of the base point. -/
theorem exists_card_edge_eq_one :
    ∀ S : Scheme.{u}, ∃ v : (operatorBase fun Y : Over S => Y = Over.mk (𝟙 S)) _⦋0⦌,
      ∀ w, Nat.card (SSet.Edge v w) = 1 ∧ Nat.card (SSet.Edge w v) = 1 := by
  intro S
  let P : ObjectProperty (Over S) := fun Y => Y = Over.mk (𝟙 S)
  have hP : ∀ Y Z : P.FullSubcategory, Nat.card (Y ⟶ Z) = 1 := by
    rintro ⟨_, rfl⟩ ⟨_, rfl⟩
    exact Nat.card_eq_one_iff_unique.2
      ⟨⟨fun f g => ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext f.hom g.hom)⟩, ⟨𝟙 _⟩⟩
  refine ⟨vertex (P := P) ⟨Over.mk (𝟙 S), rfl⟩ 0, fun w => ?_⟩
  obtain ⟨⟨⟨Y⟩, ⟨n⟩⟩, rfl⟩ := nerveEquiv.symm.surjective w
  exact ⟨(card_edge _ Y 0 n).trans (by rw [hP, pow_zero, one_mul]),
    (card_edge Y _ n 0).trans (by rw [hP, zero_add, one_pow, one_mul])⟩

end Base

section Transport

open Modules MonoidalCategory MainEquivalence.DerivedTransport

variable {Q : ObjectProperty (Over S)} {E E' : SSet.{u + 1}}

/-- **Segal's conditions.**  The simplices of a family over a scheme form a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
    (hq : IsDerivedQCohFamily P L q) (X : P.FullSubcategory) :
    IsSymmetricMonoidal (schemeFibreProj q X) :=
  hq.isSymmetricMonoidal_schemeFibreProj X

/-- A family is unique up to equivalence over the base, compatibly with the complexes. -/
theorem exists_equivalence {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
    {L' : nerve (KFlatTuple P) ⟶ E'} {q' : E' ⟶ operatorBase P}
    (hq : IsDerivedQCohFamily P L q) (hq' : IsDerivedQCohFamily P L' q') :
    ∃ T : E ⟶ E', IsEquivalence T ∧ T ≫ q' = q ∧ AreNaturallyEquivalentOver q' (L ≫ T) L' :=
  have := hq.isLocalization.1
  have := hq'.isLocalization.1
  exists_equivalence_over_of_isLocalizationAt hq'.isCoCartesianFibration (isLocalizationAt hq)
    (isLocalizationAt hq') (hq.comp_proj.trans hq'.comp_proj.symm)

/-- The part of a family over the schemes with a stronger property, for example over the
quasi-compact separated ones, is the family over these schemes. -/
theorem exists_restriction (h : P ≤ Q) {L : nerve (KFlatTuple Q) ⟶ E} {q : E ⟶ operatorBase Q}
    (hq : IsDerivedQCohFamily Q L q) :
    ∃ L' : nerve (KFlatTuple P) ⟶
        pullback q (nerveMap ((ObjectProperty.ιOfLE h).op.prod (𝟭 FinPtd.{u + 1}))),
      L' ≫ pullback.fst _ _ = nerveMap (KFlatTuple.ofLE h) ≫ L ∧
        IsDerivedQCohFamily P L' (pullback.snd _ _) :=
  ⟨pullback.lift _ (nerveMap KFlatTuple.proj) (by rw [Category.assoc, hq.comp_proj]; rfl),
    pullback.lift_fst _ _ _, isDerivedQCohFamily_restrict h hq (IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)⟩

variable {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
  {L : nerve (KFlatTuple (quasicompactSeparated B)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated B)}

instance isSeparated_obj (X : (quasicompactSeparated B).FullSubcategory) :
    X.obj.left.IsSeparated :=
  have := X.property.2
  isSeparated_left X.obj

instance compactSpace_obj (X : (quasicompactSeparated B).FullSubcategory) :
    CompactSpace X.obj.left :=
  have := X.property.1
  QuasiCompact.compactSpace_of_compactSpace X.obj.hom

/-- In a family over quasi-compact separated schemes the fibre over a scheme is the localisation of
all complexes of quasi-coherent sheaves at the quasi-isomorphisms. -/
theorem exists_isLocalization_complexes
    (hq : IsDerivedQCohFamily (quasicompactSeparated B) L q)
    (X : (quasicompactSeparated B).FullSubcategory) :
    ∃ j : nerve (isQuasicoherentComplex X.obj.left).FullSubcategory ⟶
        (underlying (schemeFibreProj q X) : SSet.{u + 1}),
      InfinityCat.IsLocalization j {e | QuasiIso (e : ComposableArrows _ 1).hom.hom} ∧
      AreNaturallyEquivalentOver q
        (nerveMap (ObjectProperty.ιOfLE (isKFlatQuasicoherent_le X.obj.left)) ≫ j ≫
          (underlying (schemeFibreProj q X)).ι ≫ (schemeFibre q X).ι)
        (nerveMap (KFlatTuple.single X) ≫ L) :=
  hq.exists_isLocalization_quasicoherentComplexes X

variable [∀ X : (quasicompactSeparated B).FullSubcategory,
  HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]

/-- Equivalences of the homotopy categories of the fibres with the derived categories of
quasi-coherent sheaves that send a K-flat complex to itself, and under which transport along a
morphism of schemes is the left derived functor of the inverse image and transport along the map
that joins two points is the left derived functor of the tensor product. -/
structure IsDerivedTransport (hq : IsDerivedQCohFamily (quasicompactSeparated B) L q)
    (e : ∀ X : (quasicompactSeparated B).FullSubcategory,
      SSet.hoFunctor.obj (familyValue q X : SSet.{u + 1}) ≌
        DerivedCategory (qcProp X.obj.left).FullSubcategory) : Prop where
  kFlat X : Nonempty (hq.kFlatToHo X ⋙ (e X).functor ≅ kFlatToDerived X.obj.left)
  exists_pullback {X Y : (quasicompactSeparated B).FullSubcategory} (f : Y ⟶ X) :
    ∃ F, IsFamilyPullback q f F
  pullback {X Y : (quasicompactSeparated B).FullSubcategory} (f : Y ⟶ X) F :
    IsFamilyPullback q f F →
      ∃ α : DerivedCategory.Q ⋙ (e X).inverse ⋙ (SSet.hoFunctor.map F).toFunctor ⋙ (e Y).functor ⟶
          (qcPullback f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q,
        Functor.IsLeftDerivedFunctor _ α (quasiIso _ (.up ℤ))
  exists_tensor X : ∃ T, IsFamilyTensor q X T
  tensor X T : IsFamilyTensor q X T →
    ∃ α : DerivedCategory.Q.prod DerivedCategory.Q ⋙ (e X).inverse.prod (e X).inverse ⋙
        (Functor.LaxMonoidal.μ SSet.hoFunctor (familyValue q X : SSet.{u + 1})
          (familyValue q X : SSet.{u + 1})).toFunctor ⋙
          (SSet.hoFunctor.map T).toFunctor ⋙ (e X).functor ⟶
        qcTensor X.obj.left ⋙ DerivedCategory.Q,
      Functor.IsLeftDerivedFunctor _ α ((quasiIso _ (.up ℤ)).prod (quasiIso _ (.up ℤ)))

/-- **The fibres of a family over quasi-compact separated schemes are the derived categories of
quasi-coherent sheaves, with derived inverse image and derived tensor product.** -/
theorem exists_isDerivedTransport (hq : IsDerivedQCohFamily (quasicompactSeparated B) L q) :
    ∃ e, IsDerivedTransport hq e := by
  obtain ⟨T, hT, hT'⟩ := hq.exists_kernelFunctors
  exact ⟨fun X => hq.homotopyEquivalence X,
    { kFlat := fun X => hq.nonempty_kFlatToHo_comp_homotopyEquivalence X
      exists_pullback := fun f => ⟨T.pull f, (hT f).1⟩
      pullback := fun _ _ hF =>
        exists_isLeftDerivedFunctor_pullback hq hF
      exists_tensor := fun X => ⟨T.tensor X, (hT' X).1⟩
      tensor := fun _ _ hT =>
        exists_isLeftDerivedFunctor_tensor hq hT }⟩

end Transport

end AlgebraicGeometry.Scheme.QuasiCoherentFamilySanity

end
