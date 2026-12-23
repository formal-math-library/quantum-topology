import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Maps out of the free module of rank one in a localisation of chain complexes

For any localisation of chain complexes of modules at quasi-isomorphisms, the morphisms out of
the ring placed in one degree are the classes of maps of complexes, and two maps have one class
exactly when their values at one differ by a boundary. Restriction of scalars therefore keeps
these morphisms, and detects zero objects.

## Main results

* `ModuleCat.exists_freeSingle_map_eq`;
* `ModuleCat.freeSingle_map_eq_iff`;
* `ModuleCat.bijective_freeSingle_restrict`;
* `ModuleCat.isZero_of_isZero_restrict`;
* `ModuleCat.bijective_map_single_map`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite ZeroObject

namespace ModuleCat

variable {R : Type u} [Ring R] {n : ℤ}

/-- The ring placed in one degree of a chain complex. -/
abbrev freeSingle (R : Type u) [Ring R] (n : ℤ) : ChainComplex (ModuleCat.{u} R) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.down ℤ) n).obj (ModuleCat.of R R)

/-- One, in the ring placed in one degree. -/
abbrev freeSingleOne (R : Type u) [Ring R] (n : ℤ) : (freeSingle R n).X n :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n (ModuleCat.of R R)).inv.hom (1 : R)

variable {C C' : ChainComplex (ModuleCat.{u} R) ℤ}

/-- A map out of the ring in one degree takes one to a cycle. -/
theorem d_freeSingle_hom (φ : freeSingle R n ⟶ C) :
    C.d n (n - 1) (φ.f n (freeSingleOne R n)) = 0 := by
  have h := ConcreteCategory.congr_hom (φ.comm n (n - 1)) (freeSingleOne R n)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    HomologicalComplex.single_obj_d] at h
  exact h.trans (map_zero _)

/-- Every cycle is the value at one of a map out of the ring. -/
theorem exists_freeSingle_hom (c : C.X n) (hc : C.d n (n - 1) c = 0) :
    ∃ φ : freeSingle R n ⟶ C, φ.f n (freeSingleOne R n) = c := by
  have h : ∀ i, (ComplexShape.down ℤ).Rel n i →
      ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X n) c) ≫ C.d n i = 0 := by
    intro i (hi : i + 1 = n)
    obtain rfl : i = n - 1 := by omega
    ext
    exact (congrArg (C.d n (n - 1)).hom (one_smul R c)).trans hc
  refine ⟨HomologicalComplex.mkHomFromSingle _ h, ?_⟩
  rw [HomologicalComplex.mkHomFromSingle_f, ConcreteCategory.comp_apply]
  refine (congrArg _ (ConcreteCategory.congr_hom (HomologicalComplex.singleObjXSelf
    (ComplexShape.down ℤ) n (ModuleCat.of R R)).inv_hom_id (1 : R))).trans ?_
  exact one_smul R c

/-- Maps out of the ring are homotopic exactly when their values at one differ by a boundary. -/
theorem quotient_map_eq_iff_exists_d_eq (φ ψ : freeSingle R n ⟶ C) :
    (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ ↔
      ∃ b : C.X (n + 1),
        C.d (n + 1) n b = φ.f n (freeSingleOne R n) - ψ.f n (freeSingleOne R n) := by
  constructor
  · intro h
    let H := HomotopyCategory.homotopyOfEq _ _ h
    refine ⟨H.hom n (n + 1) (freeSingleOne R n), ?_⟩
    have hc := ConcreteCategory.congr_hom (H.comm n) (freeSingleOne R n)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
      HomologicalComplex.single_obj_d, zero_comp, zero_add] at hc
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply] at hc
    exact eq_sub_of_add_eq hc.symm
  · rintro ⟨b, hb⟩
    refine HomotopyCategory.eq_of_homotopy _ _ (Homotopy.equivSubZero.symm ?_)
    let t : ∀ a a', (ComplexShape.down ℤ).Rel a' a → ((freeSingle R n).X a ⟶ C.X a') :=
      fun a a' h => if ha : a = n then
        (HomologicalComplex.singleObjXIsoOfEq _ n _ a ha).hom ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X (n + 1)) b) ≫
            (C.XIsoOfEq (show n + 1 = a' by
              have : a + 1 = a' := h
              omega)).hom
      else 0
    refine (Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' t)
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)
      (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
      HomologicalComplex.single_obj_d, zero_comp, zero_add, HomologicalComplex.sub_f_apply]
    simp only [t, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n _).inv]
    ext
    refine hb.symm.trans ?_
    simp [HomologicalComplex.singleObjXSelf]

/-- Maps up to homotopy out of the ring in one degree do not see quasi-isomorphisms. -/
theorem isInvertedBy_freeSingle :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ)).IsInvertedBy
      (HomotopyCategory.quotient _ _ ⋙
        coyoneda.obj (op ((HomotopyCategory.quotient _ _).obj (freeSingle R n)))) := by
  intro K L w (hw : QuasiIso w)
  obtain ⟨hs, hi⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff w (n + 1) n (n - 1) (by simp)
    (by simp)).1 inferInstance
  rw [isIso_iff_bijective]
  refine ⟨fun a a' h => ?_, fun g => ?_⟩
  · obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective a
    obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective a'
    have h' : (HomotopyCategory.quotient _ _).map (φ ≫ w) =
        (HomotopyCategory.quotient _ _).map (ψ ≫ w) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact h
    obtain ⟨b, hb⟩ := (quotient_map_eq_iff_exists_d_eq _ _).1 h'
    obtain ⟨y, hy⟩ := hi (φ.f n (freeSingleOne R n) - ψ.f n (freeSingleOne R n)) b
      (by rw [map_sub, d_freeSingle_hom, d_freeSingle_hom, sub_zero])
      ((map_sub _ _ _).trans hb.symm)
    exact (quotient_map_eq_iff_exists_d_eq _ _).2 ⟨y, hy.symm⟩
  · obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    obtain ⟨x, b, hx, hb⟩ := hs _ (d_freeSingle_hom ψ)
    obtain ⟨φ, rfl⟩ := exists_freeSingle_hom x hx
    refine ⟨(HomotopyCategory.quotient _ _).map φ, ?_⟩
    refine ((HomotopyCategory.quotient _ _).map_comp φ w).symm.trans ?_
    refine ((quotient_map_eq_iff_exists_d_eq _ _).2 ⟨-b, ?_⟩)
    rw [map_neg, HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hb]
    exact (sub_add_cancel_left _ _).symm

section Localisation

variable {D : Type w} [Category.{v} D] (G : ChainComplex (ModuleCat.{u} R) ℤ ⥤ D)
  [hG : G.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ))]

include hG

/-- In a localisation, homotopic maps of complexes of modules are equal. -/
theorem map_eq_of_homotopy {φ ψ : C ⟶ C'} (h : Homotopy φ ψ) : G.map φ = G.map ψ :=
  (areEqualizedByLocalization_iff G
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ)) φ ψ).1
    (ComplexShape.QFactorsThroughHomotopy.areEqualizedByLocalization h)

/-- In a localisation, maps out of the ring have one class exactly when their values at one
differ by a boundary. -/
theorem freeSingle_map_eq_iff (φ ψ : freeSingle R n ⟶ C) :
    G.map φ = G.map ψ ↔ ∃ b : C.X (n + 1),
      C.d (n + 1) n b = φ.f n (freeSingleOne R n) - ψ.f n (freeSingleOne R n) := by
  refine ⟨fun h => (quotient_map_eq_iff_exists_d_eq _ _).1 ?_, fun h =>
    map_eq_of_homotopy G (HomotopyCategory.homotopyOfEq _ _
      ((quotient_map_eq_iff_exists_d_eq _ _).2 h))⟩
  let F := HomotopyCategory.quotient _ _ ⋙
    coyoneda.obj (op ((HomotopyCategory.quotient _ _).obj (freeSingle R n)))
  have hF := isInvertedBy_freeSingle (R := R) (n := n)
  let e := Localization.fac F hF G
  have h' : F.map φ = F.map ψ := by
    rw [← cancel_epi (e.hom.app _), ← e.hom.naturality, ← e.hom.naturality]
    simp only [Functor.comp_map, h]
  have h'' := types_congr_hom h' (𝟙 _)
  exact ((Category.id_comp _).symm.trans h'').trans (Category.id_comp _)

end Localisation

section Surjective

variable {D : Type w} [Category.{v} D] (G : ChainComplex (ModuleCat.{u} R) ℤ ⥤ D)
  [hG : G.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ))]

include hG

/-- In a localisation, every morphism out of the ring in one degree is the class of a map of
complexes. -/
theorem exists_freeSingle_map_eq (g : G.obj (freeSingle R n) ⟶ G.obj C) :
    ∃ φ : freeSingle R n ⟶ C, G.map φ = g := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ)
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℤ)
  let F := Q ⋙ coyoneda.obj (op (Q.obj (freeSingle R n))) ⋙ uliftFunctor.{v}
  have hF : W.IsInvertedBy F := fun K L w hw => by
    have := isInvertedBy_freeSingle (R := R) (n := n) w hw
    exact Functor.map_isIso uliftFunctor.{v}
      ((Q ⋙ coyoneda.obj (op (Q.obj (freeSingle R n)))).map w)
  let G' : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℤ) ⥤ D :=
    CategoryTheory.Quotient.lift _ G (by rintro _ _ _ _ ⟨h⟩; exact map_eq_of_homotopy G h)
  let H : D ⥤ Type max u v := coyoneda.obj (op (G.obj (freeSingle R n))) ⋙ uliftFunctor.{u}
  let τ : F ⟶ G ⋙ H :=
    { app := fun M => ↾fun a => ⟨G'.map a.down⟩
      naturality := fun M N f => by
        ext a
        exact congrArg ULift.up (G'.map_comp a.down (Q.map f)) }
  let F' := Localization.lift F hF G
  let : Localization.Lifting G W (G ⋙ H) H := ⟨Iso.refl _⟩
  let τ' : F' ⟶ H := Localization.liftNatTrans G W F (G ⋙ H) _ _ τ
  let e := Localization.fac F hF G
  have hτ : ∀ M (a : F'.obj (G.obj M)),
      τ'.app (G.obj M) a = ⟨G'.map (e.hom.app M a).down⟩ := fun M a =>
    types_congr_hom (Localization.liftNatTrans_app G W F _ _ _ τ M) a
  let x : F'.obj (G.obj (freeSingle R n)) := e.inv.app _ ⟨𝟙 (Q.obj (freeSingle R n))⟩
  have hx : τ'.app _ x = ⟨𝟙 (G.obj (freeSingle R n))⟩ := by
    rw [hτ]
    refine (congrArg (fun a : F.obj (freeSingle R n) => (⟨G'.map a.down⟩ : ULift _))
      (types_congr_hom (e.inv_hom_id_app (freeSingle R n))
        ⟨𝟙 (Q.obj (freeSingle R n))⟩)).trans ?_
    exact congrArg ULift.up (G'.map_id _)
  obtain ⟨φ, hφ⟩ := Q.map_surjective (e.hom.app C (F'.map g x)).down
  refine ⟨φ, (congrArg (fun a => G'.map a) hφ).trans ?_⟩
  refine ((congrArg ULift.down (hτ C (F'.map g x))).symm.trans
    (congrArg ULift.down (types_congr_hom (τ'.naturality g) x))).trans ?_
  exact (congrArg (fun a => a.down ≫ g) hx).trans (Category.id_comp g)

end Surjective

section Restriction

variable {A S : Type u} [Ring A] [Ring S] (f : A →+* S)

/-- A map of the ring placed in one degree into its restriction takes one to one. -/
theorem exists_freeSingle_restrict (n : ℤ) :
    ∃ u : freeSingle A n ⟶
        ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _).obj (freeSingle S n),
      u.f n (freeSingleOne A n) = freeSingleOne S n :=
  exists_freeSingle_hom
    (C := ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _).obj (freeSingle S n))
    (freeSingleOne S n)
    (show (freeSingle S n).d n (n - 1) (freeSingleOne S n) = 0 by
      rw [HomologicalComplex.single_obj_d]; rfl)

variable {DS : Type w} [Category.{v} DS] (GS : ChainComplex (ModuleCat.{u} S) ℤ ⥤ DS)
  [hS : GS.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.down ℤ))]
  {DA : Type w} [Category.{v} DA] (GA : ChainComplex (ModuleCat.{u} A) ℤ ⥤ DA)
  [hA : GA.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.down ℤ))]
  {F : DS ⥤ DA} (θ : GS ⋙ F ≅ (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _ ⋙ GA)
  {n : ℤ}

include hS hA

/-- The morphisms out of the free module over the larger ring are those out of the free module
over the smaller one into restrictions. -/
theorem bijective_freeSingle_restrict (u : freeSingle A n ⟶
      ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _).obj (freeSingle S n))
    (hu : u.f n (freeSingleOne A n) = freeSingleOne S n) (Y : DS) :
    Function.Bijective fun g : GS.obj (freeSingle S n) ⟶ Y =>
      (GA.map u ≫ θ.inv.app (freeSingle S n)) ≫ F.map g := by
  have := Localization.essSurj GS
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.down ℤ))
  let r := (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (ComplexShape.down ℤ)
  have key : ∀ M, Function.Bijective fun g : GS.obj (freeSingle S n) ⟶ GS.obj M =>
      (GA.map u ≫ θ.inv.app (freeSingle S n)) ≫ F.map g := by
    intro M
    have hval : ∀ φ : freeSingle S n ⟶ M,
        (GA.map u ≫ θ.inv.app (freeSingle S n)) ≫ F.map (GS.map φ) =
          GA.map (u ≫ r.map φ) ≫ θ.inv.app M := fun φ => by
      rw [GA.map_comp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (GA.map u ≫ ·) (θ.inv.naturality φ).symm).trans (Category.assoc _ _ _).symm)
    have hone : ∀ φ : freeSingle S n ⟶ M,
        (u ≫ r.map φ).f n (freeSingleOne A n) = φ.f n (freeSingleOne S n) := fun φ => by
      rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hu]
      rfl
    refine ⟨fun g g' h => ?_, fun a => ?_⟩
    · obtain ⟨φ, rfl⟩ := exists_freeSingle_map_eq GS g
      obtain ⟨ψ, rfl⟩ := exists_freeSingle_map_eq GS g'
      simp only [hval, cancel_mono] at h
      obtain ⟨b, hb⟩ := (freeSingle_map_eq_iff GA (u ≫ r.map φ) (u ≫ r.map ψ)).1 h
      rw [hone, hone] at hb
      exact (freeSingle_map_eq_iff GS φ ψ).2 ⟨b, hb⟩
    · obtain ⟨ψ, hψ⟩ := exists_freeSingle_map_eq GA (a ≫ θ.hom.app M)
      obtain ⟨φ, hφ⟩ :=
        exists_freeSingle_hom (C := M) (ψ.f n (freeSingleOne A n)) (d_freeSingle_hom ψ)
      refine ⟨GS.map φ, (hval φ).trans ((cancel_mono (θ.hom.app M)).1 ?_)⟩
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (θ.inv_hom_id_app M)).trans
        ((Category.comp_id _).trans (Eq.trans ?_ hψ)))
      refine (freeSingle_map_eq_iff GA _ ψ).2 ⟨0, ?_⟩
      rw [map_zero, hone, hφ, sub_self]
  let e := GS.objObjPreimageIso Y
  refine ⟨fun g g' h => ?_, fun a => ?_⟩
  · refine (cancel_mono e.inv).1 ((key _).1 ?_)
    simp only [F.map_comp, ← Category.assoc]
    exact congrArg (· ≫ F.map e.inv) h
  · obtain ⟨g, hg⟩ := (key _).2 (a ≫ F.map e.inv)
    refine ⟨g ≫ e.hom, (cancel_mono (F.map e.inv)).1 ?_⟩
    simpa using hg

end Restriction

section Zero

variable {D : Type w} [Category.{v} D] (G : ChainComplex (ModuleCat.{u} R) ℤ ⥤ D)
  [hG : G.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ))]

include hG

/-- Objects that receive just one morphism from the ring in each degree are isomorphic. -/
theorem nonempty_iso_of_subsingleton_freeSingle {X X' : D}
    (hX : ∀ n, Subsingleton (G.obj (freeSingle R n) ⟶ X))
    (hX' : ∀ n, Subsingleton (G.obj (freeSingle R n) ⟶ X')) : Nonempty (X ≅ X') := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ)
  have := Localization.essSurj G W
  have key : ∀ Y, (∀ n, Subsingleton (G.obj (freeSingle R n) ⟶ Y)) →
      Nonempty (G.obj (0 : ChainComplex (ModuleCat.{u} R) ℤ) ≅ Y) := by
    intro Y hY
    let M := G.objPreimage Y
    have hM : ∀ m, M.ExactAt m := by
      intro m
      rw [HomologicalComplex.exactAt_iff' M (m + 1) m (m - 1) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro c hc
      obtain ⟨φ, rfl⟩ := exists_freeSingle_hom c hc
      have h : G.map φ = G.map (0 : freeSingle R m ⟶ M) :=
        (cancel_mono (G.objObjPreimageIso Y).hom).1 (@Subsingleton.elim _ (hY m) _ _)
      obtain ⟨b, hb⟩ := (freeSingle_map_eq_iff G φ 0).1 h
      exact ⟨b, hb.trans (sub_zero _)⟩
    have : QuasiIso (0 : (0 : ChainComplex (ModuleCat.{u} R) ℤ) ⟶ M) :=
      ⟨fun m => (quasiIsoAt_iff_exactAt _ m (ShortComplex.exact_of_isZero_X₂ _
        (Functor.map_isZero (HomologicalComplex.eval _ _ m) (isZero_zero _)))).2 (hM m)⟩
    have : IsIso (G.map (0 : (0 : ChainComplex (ModuleCat.{u} R) ℤ) ⟶ M)) :=
      Localization.inverts G W _ this
    exact ⟨asIso (G.map (0 : (0 : ChainComplex (ModuleCat.{u} R) ℤ) ⟶ M)) ≪≫
      G.objObjPreimageIso Y⟩
  exact (key X hX).elim fun a => (key X' hX').map fun b => a.symm ≪≫ b

/-- The endomorphisms of the ring in one degree are those of the ring. -/
theorem bijective_map_single_map (n : ℤ) :
    Function.Bijective fun a : R →ₗ[R] R =>
      G.map ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).map
        (ModuleCat.ofHom a)) := by
  refine ⟨fun a a' h => ?_, fun g => ?_⟩
  · obtain ⟨b, hb⟩ := (freeSingle_map_eq_iff G _ _).1 h
    rw [HomologicalComplex.single_obj_d] at hb
    have h₂ := sub_eq_zero.1 (hb.symm.trans (LinearMap.zero_apply b))
    rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self] at h₂
    simp only [ConcreteCategory.comp_apply] at h₂
    have h₃ := congrArg
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) n (ModuleCat.of R R)).hom h₂
    simp only [← ConcreteCategory.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h₃
    exact LinearMap.ext_ring h₃
  · obtain ⟨φ, rfl⟩ := exists_freeSingle_map_eq G g
    obtain ⟨a, rfl⟩ :=
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) n).map_surjective φ
    exact ⟨a.hom, rfl⟩

end Zero

section Reflection

variable {A S : Type u} [Ring A] [Ring S] (f : A →+* S)
  {DS : Type w} [Category.{v} DS] (GS : ChainComplex (ModuleCat.{u} S) ℤ ⥤ DS)
  [hS : GS.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.down ℤ))]
  {DA : Type w} [Category.{v} DA] (GA : ChainComplex (ModuleCat.{u} A) ℤ ⥤ DA)
  [hA : GA.IsLocalization (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.down ℤ))]
  {F : DS ⥤ DA} (θ : GS ⋙ F ≅ (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex _ ⋙ GA)

include θ hS hA

/-- Restriction of scalars detects zero objects. -/
theorem isZero_of_isZero_restrict [HasZeroObject DS] {X : DS} (hX : IsZero (F.obj X)) :
    IsZero X := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := DS)
  obtain ⟨e⟩ := nonempty_iso_of_subsingleton_freeSingle GS (X := X) (X' := Z)
    (fun n => ⟨fun g g' => by
      obtain ⟨u, hu⟩ := exists_freeSingle_restrict f n
      exact (bijective_freeSingle_restrict f GS GA θ u hu X).1 (hX.eq_of_tgt _ _)⟩)
    (fun n => ⟨fun g g' => hZ.eq_of_tgt g g'⟩)
  exact hZ.of_iso e

end Reflection

end ModuleCat

end
