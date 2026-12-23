import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.FurtherNotions.CentralEnd.Delooping
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarLines
import Canon.HigherFusion.FusionTwo.Classification.GrayCat.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Parity.Sanity
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.ShortProofs.HigherFusion.CentralCatHom
import Canon.Lemmas.ShortProofs.HigherFusion.CentralFunctorLaws
import Canon.Lemmas.ShortProofs.HigherFusion.DegreeZero
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for central endomorphisms

* In the delooping of a braided fusion category the central endomorphisms are exactly the
  transparent words: the half-braiding past the unit is the identity and morphisms are all
  morphisms of words, so that `eval` is an equivalence with the Müger centre.
* In every linear Gray category `eval` is a braided functor from a symmetric monoidal category with
  values in the Müger centre.
* The delooping of the Drinfeld centre of super vector spaces has a word that is no central
  endomorphism, so `eval` is not essentially surjective.
* Central functors are the braided linear functors to the central endomorphisms, a braided category
  by composition and interchange.  For a delooping they are the braided linear functors with
  transparent values, by which the braided category is one over `E`.
* In every linear Gray category the values of a central functor are transparent, so that the
  functor is braided for the interchange braiding and for its reverse alike.
* The delooping of super vector spaces has a central functor from `sVect`; its twist by parity is
  `-1` on the odd line.
* Lines over the objects `ℤ/2` with trivial interchange: central endomorphisms are the elements with
  a character of `ℤ/2`, different characters admit only the zero morphism and central
  functors with different characters are incompatible, so that lifting need not be essentially
  surjective; functors need not be injective on objects, and a morphism leads from the trivial
  character to the sign and none back.  The morphisms from lines to themselves along the identity
  functor are the nonzero rational numbers `r`, with the component `r ^ n` at degree `n`.
-/

namespace HigherFusion.CentreSanity

open CategoryTheory MonoidalCategory TensorCat DouglasReutter

universe w u

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [BraidedCategory C]

theorem mugerCenter_eval (z : (Delooping.grayCat k C).CentralEnd) :
    mugerCenter (SignedWord C) ((LinearGrayCat.CentralEnd.eval 0).obj z) :=
  Delooping.mugerCenter_app z

/-- In every linear Gray category the central endomorphisms form a symmetric monoidal category on
which `eval` is braided with values in the Müger centre: the functor `Ω Z(D) ⟶ Z₂(Ω D)`. -/
theorem exists_symmetric_eval_braided {ι : Type} (D : LinearGrayCat.{w, u} k ι) :
    ∃ (_ : MonoidalCategory D.CentralEnd) (_ : SymmetricCategory D.CentralEnd), ∀ i : ι,
      Nonempty (LinearGrayCat.CentralEnd.eval (D := D) i).Braided ∧
        ∀ z : D.CentralEnd, mugerCenter (D.EndUnit i) ((LinearGrayCat.CentralEnd.eval i).obj z) :=
  ⟨inferInstance, inferInstance, fun i => ⟨⟨inferInstance⟩, fun z => z.mugerCenter_app i⟩⟩

theorem halfBraiding_unit (z : (Delooping.grayCat k C).CentralEnd) :
    (z.halfBraiding ((Delooping.grayCat k C).unit (0 : Fin 1))).hom =
      𝟙 (z.app 0 : SignedWord C) := by
  let x₀ : (Delooping.grayCat k C).hom 0 0 := (Delooping.grayCat k C).unit 0
  have h : ∀ (w : SignedWord C) (e : w ≅ w),
      e.hom = 𝟙 w ≫ e.hom ≫ 𝟙 w ≫ e.hom ≫ 𝟙 w → e.hom = 𝟙 w := fun w e he => by
    simp only [Category.id_comp, Category.comp_id] at he
    exact ((cancel_epi e.hom).1 ((Category.comp_id _).trans he)).symm
  exact h (z.app 0) (z.halfBraiding x₀) (z.tensor x₀ x₀)

theorem eval_obj_centralEnd (z : SignedWord C) (hz : mugerCenter (SignedWord C) z) :
    (LinearGrayCat.CentralEnd.eval 0).obj (Delooping.centralEnd (k := k) z hz) = z := rfl

theorem eval_map_bijective (z z' : (Delooping.grayCat k C).CentralEnd) :
    Function.Bijective ((LinearGrayCat.CentralEnd.eval (0 : Fin 1)).map : (z ⟶ z') → _) := by
  constructor
  · intro f g h
    refine LinearGrayCat.CentralEnd.Hom.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h
  · intro a
    refine ⟨⟨fun i => (Fin.fin_one_eq_zero i) ▸ a, @fun i j x => ?_⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h1 : (z'.halfBraiding x).hom = 𝟙 (z'.app 0 : SignedWord C) := halfBraiding_unit z'
    have h2 : (z.halfBraiding x).hom = 𝟙 (z.app 0 : SignedWord C) := halfBraiding_unit z
    change (a : (z.app 0 : SignedWord C) ⟶ z'.app 0) ≫ (z'.halfBraiding x).hom =
      (z.halfBraiding x).hom ≫ a
    rw [h1, h2]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem centralFunctor_transparent {E : Type*} [Category E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] (J : (Delooping.grayCat k C).CentralFunctor E)
    (e : E) : mugerCenter (SignedWord C) ((J.fn 0).obj e) :=
  Delooping.mugerCenter_app (J.obj e)

theorem centralFunctor_braided_reverse {ι : Type} {D : LinearGrayCat.{w, u} k ι} {E : Type*}
    [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    (J : D.CentralFunctor E) (i : ι) (e e' : E) :
    (β_ ((J.fn i).obj e) ((J.fn i).obj e')).hom = (β_ ((J.fn i).obj e') ((J.fn i).obj e)).inv :=
  (Iso.comp_hom_eq_id _).1 (LinearGrayCat.CentralEnd.mugerCenter_app (J.obj e) i _ trivial)

section Braided

variable {E : Type*} [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- **Central functors are the braided linear functors to the central endomorphisms**: `J ↦ J.lift`
is a bijection onto the functors with a braided structure that are linear. -/
theorem bijective_lift {ι : Type} {D : LinearGrayCat.{w, u} k ι} :
    Function.Bijective fun J : D.CentralFunctor E =>
      (⟨⟨J.lift, inferInstance⟩, inferInstance, inferInstance⟩ :
        {F : (F : E ⥤ D.CentralEnd) × F.Braided // F.1.Additive ∧ F.1.Linear k}) :=
  (FurtherNotions.CentralEnd.equivBraided D E).bijective

/-- The unit of the source has the half-braiding of the identity. -/
theorem halfBraiding_tensorUnit {ι : Type} {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E)
    {i j : ι} (x : D.hom i j) :
    (D.actRight x).map (Functor.LaxMonoidal.ε (J.fn i)) ≫ (J.halfBraiding (𝟙_ E) x).hom =
      ((𝟙_ D.CentralEnd).halfBraiding x).hom ≫
        (D.actLeft x).map (Functor.LaxMonoidal.ε (J.fn j)) :=
  FurtherNotions.CentralEnd.comm_ε J x

/-- **Braided categories over `E`**, Definition 4.16 of Drinfeld, Gelaki, Nikshych and Ostrik: a
central functor from `E` to the delooping of a braided fusion category is a braided linear functor
from `E` to its Müger centre. -/
theorem bijective_fn_delooping :
    Function.Bijective fun J : (Delooping.grayCat k C).CentralFunctor E =>
      (⟨⟨J.fn 0 ⋙ FurtherNotions.CentralEnd.ofEndUnit k C, inferInstance⟩, ⟨(J.linear 0).1.map_add⟩,
        ⟨fun f r => (J.linear 0).2.map_smul f r⟩, centralFunctor_transparent J⟩ :
        {F : (F : E ⥤ SignedWord C) × F.Braided //
          F.1.Additive ∧ F.1.Linear k ∧ ∀ e, mugerCenter (SignedWord C) (F.1.obj e)}) :=
  (FurtherNotions.CentralEnd.equivDelooping k C E).bijective

end Braided

theorem centralEndHom_app_bijective (z z' : (Delooping.grayCat k C).CentralEnd) :
    Function.Bijective fun f : LinearGrayCat.CentralEnd.Hom z z' => f.app 0 :=
  eval_map_bijective z z'

/-- The field of complex numbers in the universe of super vector spaces. -/
abbrev K : Type 1 := ULift.{1, 0} ℂ

theorem isAlgClosed_K : IsAlgClosed K := IsAlgClosed.of_exists_root K fun p _ hi => by
  let e : K ≃+* ℂ := ULift.ringEquiv
  have hd : (p.map (e : K →+* ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact hi.degree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨e.symm x, e.injective ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
  have h1 := Polynomial.eval₂_at_apply (p := p) (e : K →+* ℂ) (e.symm x)
  simp only [RingHom.coe_coe, RingEquiv.apply_symm_apply] at h1
  rw [map_zero, ← h1]
  exact hx

theorem charZero_K : CharZero K := (ULift.ringEquiv : K ≃+* ℂ).toRingHom.charZero

theorem isFusion_centre : IsFusion K (DrinfeldCenter (SuperVec K).1) :=
  haveI := charZero_K
  haveI := isAlgClosed_K
  DrinfeldCenter.isFusion_of_isFusion_of_charZero K

theorem exists_word_not_central :
    letI := ((isFusion_centre).rigid).some.toRightRigidCategory
    haveI := isFusion_centre
    ¬ (LinearGrayCat.CentralEnd.eval
      (D := Delooping.grayCat K (DrinfeldCenter (SuperVec K).1)) 0).EssSurj := by
  let _ := ((isFusion_centre).rigid).some.toRightRigidCategory
  have := isFusion_centre
  have := charZero_K
  intro h
  let G := SignedWord.forget (DrinfeldCenter (SuperVec K).1)
  let L := (DrinfeldCenter.ofBraided (SuperVec K).1).obj (SuperVec.fermionLine K)
  obtain ⟨z, ⟨e⟩⟩ := h.mem_essImage (G.asEquivalence.inverse.obj L)
  have hz := Delooping.mugerCenter_app z
  refine SuperVec.not_mugerCenter_ofBraided_fermionLine K two_ne_zero fun y _ => ?_
  have hc : Centralize (G.obj (z.app 0)) (G.obj (G.asEquivalence.inverse.obj y)) :=
    (hz (G.asEquivalence.inverse.obj y) trivial).map G
  exact (hc.of_iso_left (G.mapIso e ≪≫ G.asEquivalence.counitIso.app L)).of_iso_right
    (G.asEquivalence.counitIso.app y)

variable (F : Type 1) [Field F]

theorem lift_eval :
    (Delooping.superCentralCat F).central.lift ⋙ LinearGrayCat.CentralEnd.eval 0 =
      (Delooping.superCentralCat F).central.fn 0 := rfl

theorem twist_ne (h2 : (2 : F) ≠ 0) :
    (CentralCat.Hom.twist (parity F) (Delooping.superCentralCat F)) ≠
      𝟙 (Delooping.superCentralCat F) := by
  intro h
  refine ParitySanity.parity_ne_id F h2 ((Delooping.superWord F).map_injective ?_)
  rw [CategoryTheory.Functor.map_id]
  refine (CentralCat.Hom.twist_app (parity F) (Delooping.superCentralCat F) 0
    (ParitySanity.line F (Multiplicative.ofAdd 1))).symm.trans ?_
  exact eq_of_heq (congr_arg_heq
    (fun f : Delooping.superCentralCat F ⟶ Delooping.superCentralCat F =>
    (f.compat.iso 0).hom.app (ParitySanity.line F (Multiplicative.ofAdd 1))) h)

theorem twist_app_ne (h2 : (2 : F) ≠ 0) :
    (CentralCat.twist (parity F)).app (Delooping.superCentralCat F) ≠
      𝟙 (Delooping.superCentralCat F) :=
  twist_ne F h2

theorem exists_compat_ne (h2 : (2 : F) ≠ 0) :
    ∃ c c' : LinearGrayCat.CentralFunctor.Compat (𝟙 (Delooping.superCentralCat F).toGrayCat)
      (Delooping.superCentralCat F).central (Delooping.superCentralCat F).central, c ≠ c' := by
  refine ⟨(CentralCat.Hom.twist (parity F) (Delooping.superCentralCat F)).compat,
    (CentralCat.Hom.id (Delooping.superCentralCat F)).compat, fun h => ?_⟩
  exact twist_ne F h2 (CentralCat.Hom.ext' rfl fun i e => heq_of_eq
    (congrArg (fun c : LinearGrayCat.CentralFunctor.Compat _ _ _ => (c.iso i).hom.app e) h))

section Lines

open ScalarTwoCat

theorem app_transparent {D : LinearGrayCat.{0, 0} ℚ (Fin 1)} (z : D.CentralEnd) (i : Fin 1)
    (w : D.EndUnit i) : (β_ (z.app i) w).hom ≫ (β_ w (z.app i)).hom = 𝟙 _ :=
  LinearGrayCat.CentralEnd.mugerCenter_app z i w trivial

theorem value_transparent {D : LinearGrayCat.{0, 0} ℚ (Fin 1)} {E : Type} [Category.{0} E]
    [Preadditive E] [Linear ℚ E] [MonoidalCategory E] [BraidedCategory E]
    (J : D.CentralFunctor E) (e : E) (i : Fin 1) (w : D.EndUnit i) :
    (β_ ((J.fn i).obj e) w).hom ≫ (β_ w ((J.fn i).obj e)).hom = 𝟙 _ :=
  LinearGrayCat.CentralEnd.mugerCenter_app (J.obj e) i w trivial

theorem halfBraiding_unit_val (z : (lines 1).CentralEnd) :
    Cell.val (z.halfBraiding ((lines 1).unit (0 : Fin 1))).hom = 1 := by
  let u : (lines 1).hom (0 : Fin 1) 0 := (lines 1).unit 0
  have h : Cell.val (z.halfBraiding u).hom =
      Cell.val (z.halfBraiding u).hom * Cell.val (z.halfBraiding u).hom :=
    (congrArg Cell.val (z.tensor u u)).trans (eqToHom_comp₃_val _ _ _ _ _)
  exact (mul_eq_left₀ ((isUnit_iff_ne_zero).1 ⟨⟨Cell.val (z.halfBraiding u).hom,
    Cell.val (z.halfBraiding u).inv, congrArg Cell.val (z.halfBraiding u).hom_inv_id,
    congrArg Cell.val (z.halfBraiding u).inv_hom_id⟩, rfl⟩)).1 h.symm

/-- The scalar of an isomorphism of lines is not zero. -/
theorem iso_val_ne_zero {O A : Type} [AddCommMonoid A] {a b : ScalarTwoCat ℚ O A} {f g : a ⟶ b}
    (e : f ≅ g) : Cell.val e.hom ≠ 0 := fun h => by
  have h' : Cell.val e.hom * Cell.val e.inv = (1 : ℚ) := congrArg Cell.val e.hom_inv_id
  rw [h, zero_mul] at h'
  exact zero_ne_one h'

theorem hom_app_eq_zero {z z' : (lines 1).CentralEnd} (x : (lines 1).hom (0 : Fin 1) 0)
    (h : Cell.val (z.halfBraiding x).hom ≠ Cell.val (z'.halfBraiding x).hom)
    (f : LinearGrayCat.CentralEnd.Hom z z') : Cell.val (f.app 0) = 0 := by
  have hc : Cell.val (((lines 1).actRight x).map (f.app 0)) * Cell.val (z'.halfBraiding x).hom =
      Cell.val (z.halfBraiding x).hom * Cell.val (((lines 1).actLeft x).map (f.app 0)) :=
    congrArg Cell.val (f.comm x)
  rw [actRight_map_val, actLeft_map_val] at hc
  by_contra hf
  exact h (mul_left_cancel₀ hf (hc.trans (mul_comm _ _))).symm

/-- An element with a character of `ℤ/2`, as a central endomorphism of lines. -/
def lineEnd (n : ℕ) (χ : Pt →* ℚˣ) : (lines 1).CentralEnd where
  app _ := ⟨n, rfl⟩
  halfBraiding x := isoOfUnit _ _ (χ x.pt) (act_eq _ _ rfl)
  natural {_ _ x y} f := cell_ext (by
    obtain rfl : x = y := Arrow.eq f
    erw [comp_val, comp_val, swapLeft_val, swapRight_val]
    simp only [one_pow, inv_one, Units.val_one, mul_one, one_mul]
    rfl)
  tensor x y := cell_ext (by
    refine (Eq.trans (eqToHom_comp₃_val _ _ _ _ _) ?_).symm
    exact ((congrArg Units.val (map_mul χ x.pt y.pt)).trans (Units.val_mul _ _)).symm)

theorem exists_hom_eq_zero : ∃ z z' : (lines 1).CentralEnd, z.app = z'.app ∧
    ∀ f : LinearGrayCat.CentralEnd.Hom z z', Cell.val (f.app 0) = 0 := by
  refine ⟨lineEnd 1 1, lineEnd 1 sgn, rfl, hom_app_eq_zero ⟨Multiplicative.ofAdd 1⟩ ?_⟩
  change ((1 : ℚˣ) : ℚ) ≠ ((sgn (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)
  rw [sgn_ofAdd_one]
  norm_num

theorem exists_eval_ne :
    ∃ z : (lines 1).CentralEnd, Arrow.val ((LinearGrayCat.CentralEnd.eval 0).obj z) ≠ 0 :=
  ⟨lineEnd 1 1, Nat.one_ne_zero⟩

/-- The central functor on all lines whose half-braiding at `n` is the `n`-th power of `χ`. -/
def lineFunctor (χ : Pt →* ℚˣ) : (lines 1).CentralFunctor ((lines 1).EndUnit 0) where
  fn _ := 𝟭 ((lines 1).EndUnit 0)
  braided _ := (inferInstance : (𝟭 ((lines 1).EndUnit 0)).Braided)
  linear _ := ⟨inferInstanceAs (𝟭 ((lines 1).EndUnit 0)).Additive,
    inferInstanceAs ((𝟭 ((lines 1).EndUnit 0)).Linear ℚ)⟩
  halfBraiding e {_ _} x := isoOfUnit _ _ (χ x.pt ^ Arrow.val e) (act_eq _ _ rfl)
  natural e {_ _ _ _} f := ((lineEnd (Arrow.val e) (χ ^ Arrow.val e)).natural f :)
  tensor e {_ _ _} x y := ((lineEnd (Arrow.val e) (χ ^ Arrow.val e)).tensor x y :)
  natural_hom {e e'} a {_ _} x := cell_ext (by
    refine ((congrArg (· * _) (actRight_map_val x a)).trans ?_).trans
      (congrArg (_ * ·) (actLeft_map_val x a)).symm
    by_cases h : e = e'
    · subst h; exact mul_comm _ _
    · change Cell.val a * _ = _ * Cell.val a
      rw [Cell.eq_zero a h]; simp)
  monoidal e e' {_ _} x := cell_ext (by
    refine Eq.trans ?_ (eqToHom_comp₂_val _ _ _ _ _).symm
    refine (congrArg (· * _) (actRight_map_val x _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ * ·) (actLeft_map_val x _)).symm
    change (1 : ℚ) * ((χ x.pt ^ (Arrow.val e + Arrow.val e') : ℚˣ) : ℚ) =
      ((χ x.pt ^ Arrow.val e : ℚˣ) : ℚ) * ((χ x.pt ^ Arrow.val e' : ℚˣ) : ℚ) * 1
    rw [pow_add, Units.val_mul, one_mul, mul_one])

theorem compat_halfBraiding {J J' : (lines 1).CentralFunctor ((lines 1).EndUnit 0)}
    (c : LinearGrayCat.CentralFunctor.Compat (𝟙 (lines 1)) J J') (e : (lines 1).EndUnit 0)
    (x : (lines 1).hom (0 : Fin 1) 0) :
    Cell.val (J.halfBraiding e x).hom = Cell.val (J'.halfBraiding e x).hom := by
  have h := ((comp_eqToHom_comp_val _ _ _).symm.trans
    (congrArg Cell.val (c.halfBraiding e x))).trans (eqToHom_comp_val _ _ _)
  have h' : Cell.val ((c.iso 0).hom.app e) * Cell.val (J.halfBraiding e x).hom =
      Cell.val ((c.iso 0).hom.app e) * Cell.val (J'.halfBraiding e x).hom :=
    ((mul_comm _ _).trans (congrArg (_ * ·) (actLeft_map_val x _)).symm).trans
      (h.trans (congrArg (· * _) (actRight_map_val x _)))
  exact mul_left_cancel₀ (iso_val_ne_zero ((c.iso 0).app e)) h'

theorem exists_not_essSurj_lift :
    ∃ X : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0), ¬ X.central.lift.EssSurj := by
  refine ⟨⟨lines 1, lineFunctor 1⟩, fun h => ?_⟩
  obtain ⟨e, ⟨a⟩⟩ := h.mem_essImage (lineEnd 1 sgn)
  let b : (lineFunctor 1).obj e ⟶ lineEnd 1 sgn := a.hom
  have h0 : Cell.val (b.app 0) = 0 := hom_app_eq_zero ⟨Multiplicative.ofAdd 1⟩ (by
    change (((1 : Pt →* ℚˣ) _ ^ Arrow.val e : ℚˣ) : ℚ) ≠ ((sgn _ : ℚˣ) : ℚ)
    rw [sgn_ofAdd_one, MonoidHom.one_apply, one_pow]
    norm_num) b
  exact iso_val_ne_zero ((LinearGrayCat.CentralEnd.eval (0 : Fin 1)).mapIso a) h0

section Laws

variable {E : Type} [Category.{0} E] [Preadditive E] [Linear ℚ E] [MonoidalCategory E]
  [BraidedCategory E] (J : (lines 1).CentralFunctor E)

/-- The half-braiding of a tensor product of the source is the product of the two. -/
theorem centralFunctor_halfBraiding_tensor (e e' : E) {i j : Fin 1} (x : (lines 1).hom i j) :
    Cell.val (J.halfBraiding (e ⊗ e') x).hom =
      Cell.val (J.halfBraiding e x).hom * Cell.val (J.halfBraiding e' x).hom :=
  ShortProofs.HigherFusion.CentralFunctorLaws.halfBraiding_tensor_val J e e' x

/-- A central functor sends every double braiding of the source to an identity, as braided
functors with transparent values do. -/
theorem centralFunctor_map_doubleBraiding (i : Fin 1) (e e' : E) :
    (J.fn i).map ((β_ e e').hom ≫ (β_ e' e).hom) = 𝟙 ((J.fn i).obj (e ⊗ e')) :=
  ShortProofs.HigherFusion.CentralFunctorLaws.map_doubleBraiding J i e e'

/-- A central functor keeps scalars. -/
theorem centralFunctor_map_smul_id (i : Fin 1) (e : E) (r : ℚ) :
    Cell.val ((J.fn i).map (r • 𝟙 e)) = r :=
  ShortProofs.HigherFusion.CentralFunctorLaws.map_smul_id_val J i e r

/-- A compatibility is normalised at the unit of the source. -/
theorem compat_app_unit (c : LinearGrayCat.CentralFunctor.Compat (𝟙 (lines 1)) J J) (i : Fin 1) :
    Cell.val ((c.iso i).hom.app (𝟙_ E)) = (1 : ℚ) :=
  ShortProofs.HigherFusion.CentralFunctorLaws.compat_unit_val J c i

/-- A compatibility multiplies along the tensor product of the source. -/
theorem compat_app_tensor (c : LinearGrayCat.CentralFunctor.Compat (𝟙 (lines 1)) J J)
    (i : Fin 1) (e e' : E) :
    Cell.val ((c.iso i).hom.app (e ⊗ e')) =
      Cell.val ((c.iso i).hom.app e) * Cell.val ((c.iso i).hom.app e') := by
  have := c.isMonoidal i
  have h := congrArg Cell.val (NatTrans.IsMonoidal.tensor (τ := (c.iso i).hom) e e')
  have hμ : Cell.val (Functor.LaxMonoidal.μ (J.fn i) e e') ≠ 0 :=
    iso_val_ne_zero (Functor.Monoidal.μIso (J.fn i) e e')
  refine mul_left_cancel₀ hμ ?_
  refine (Eq.trans ?_ (h.trans (comp_val _ _))).trans (mul_comm _ _)
  refine Eq.symm ((comp_val _ _).trans (congrArg (· * _) ((comp_val _ _).trans ?_)))
  exact (congrArg₂ (· * ·)
    (eqToHom_val (LinearGrayCat.Functor.endMap_comp (𝟙 (lines 1)) i _ _).symm) rfl).trans
    (one_mul _)

end Laws

/-- A category over `E` need not have a full functor, so none fully faithful. -/
theorem exists_not_full :
    ∃ X : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0), ¬ (X.central.fn 0).Full :=
  ShortProofs.HigherFusion.DegreeZero.exists_centralCat_not_full

/-- Fully faithful categories over `E` are among the categories over `E`: the lines with their
identity functor are one. -/
theorem exists_fullyFaithful :
    ∃ X : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0),
      (X.central.fn 0).Full ∧ (X.central.fn 0).Faithful :=
  ⟨⟨lines 1, lineFunctor 1⟩, inferInstanceAs (𝟭 ((lines 1).EndUnit 0)).Full,
    inferInstanceAs (𝟭 ((lines 1).EndUnit 0)).Faithful⟩

/-- On lines the unit of `E` has the trivial half-braiding. -/
theorem centralFunctor_halfBraiding_tensorUnit {E : Type} [Category.{0} E] [Preadditive E]
    [Linear ℚ E] [MonoidalCategory E] [BraidedCategory E] (J : (lines 1).CentralFunctor E)
    (x : (lines 1).hom (0 : Fin 1) 0) : Cell.val (J.halfBraiding (𝟙_ E) x).hom = 1 :=
  ShortProofs.HigherFusion.DegreeZero.halfBraiding_tensorUnit_val J x

/-- The functor of lines that sends every object to the unit. -/
abbrev collapse : lines 1 ⟶ lines 1 := GrayCatSanity.collapse ℚ Pt ℕ _ _ _

theorem endMap_collapse_obj (i : Fin 1) (e : (lines 1).EndUnit i) :
    (LinearGrayCat.Functor.endMap collapse i).obj e = e :=
  Arrow.ext (castEnd_obj_val (collapse.obj_unit i) _)

theorem endMap_collapse_map (i : Fin 1) {e e' : (lines 1).EndUnit i} (a : e ⟶ e') :
    Cell.val ((LinearGrayCat.Functor.endMap collapse i).map a) = Cell.val a :=
  castEnd_map_val (collapse.obj_unit i) _

/-- The collapse is a morphism from lines with the trivial central functor to lines with any. -/
def collapseHom (χ : Pt →* ℚˣ) : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor 1⟩ :
    CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩ where
  functor := collapse
  compat :=
    { iso := fun i => NatIso.ofComponents
        (fun e => isoOfUnit _ _ 1 (endMap_collapse_obj i e)) fun {e e'} a => cell_ext (by
          refine ((congrArg (· * _) (endMap_collapse_map i a)).trans ?_)
          exact mul_comm _ _)
      isMonoidal := fun i => ⟨cell_ext (by
          refine (mul_one _).trans ((comp_val _ _).trans ?_)
          exact (congrArg₂ (· * ·) (eqToHom_val (LinearGrayCat.Functor.endMap_id collapse i).symm)
            (endMap_collapse_map i _)).trans (one_mul _)),
        fun e e' => cell_ext (by
          refine (mul_one _).trans ((comp_val _ _).trans ?_)
          refine (congrArg₂ (· * ·)
            (eqToHom_val (LinearGrayCat.Functor.endMap_comp collapse i e e').symm)
            (endMap_collapse_map i _)).trans ?_
          change (1 : ℚ) * 1 = ((1 : ℚˣ) : ℚ) * ((1 : ℚˣ) : ℚ) * 1
          simp)⟩
      halfBraiding := fun e {_ _} x => cell_ext (by
        refine (comp_eqToHom_comp_val _ _ _).trans (Eq.trans ?_ (eqToHom_comp_val _ _ _).symm)
        refine (congrArg (_ * ·) (actLeft_map_val _ _)).trans
          (Eq.trans ?_ (congrArg (· * _) (actRight_map_val _ _)).symm)
        change ((1 ^ Arrow.val e : ℚˣ) : ℚ) * 1 = 1 * ((χ 1 ^ Arrow.val e : ℚˣ) : ℚ)
        rw [map_one]
        exact mul_comm _ _) }

/-- Morphisms are directed: lines with the trivial central functor map to lines with the sign, and
there is none back, along whatever functor. -/
theorem nonempty_hom_and_isEmpty_hom :
    Nonempty (CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor 1⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor sgn⟩) ∧
    IsEmpty (CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor sgn⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor 1⟩) :=
  ⟨⟨collapseHom sgn⟩, ShortProofs.HigherFusion.CentralCatHom.isEmpty ⟨1, rfl⟩
    ⟨Multiplicative.ofAdd 1⟩ (by
      change (((sgn (Multiplicative.ofAdd 1)) ^ 1 : ℚˣ) : ℚ) ≠ 1
      rw [sgn_ofAdd_one]
      norm_num) fun y => by
      change ((((1 : Pt →* ℚˣ) y.pt) ^ 1 : ℚˣ) : ℚ) = 1
      simp⟩

theorem exists_not_injective : ∃ (X Y : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0))
    (f : X ⟶ Y), ¬ Function.Injective (f.functor.obj 0 0) :=
  ⟨_, _, collapseHom 1, fun h => by
    have h' : (⟨Multiplicative.ofAdd 1⟩ : ScalarTwoCat ℚ Pt ℕ) = ⟨1⟩ := h rfl
    exact absurd (congrArg (fun x => Multiplicative.toAdd x.pt) h') (by decide)⟩

/-- A morphism over `E`, along whatever strict functor, carries the character at an object to the
character at its image. -/
theorem hom_halfBraiding_val (χ χ' : Pt →* ℚˣ)
    (f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ'⟩)
    (x : (lines 1).hom (0 : Fin 1) 0) :
    χ x.pt = χ' (f.functor.obj 0 0 x).pt := by
  have h := ShortProofs.HigherFusion.CentralCatHom.halfBraiding_val f
    (⟨1, rfl⟩ : (lines 1).EndUnit 0) x
  change ((χ x.pt ^ 1 : ℚˣ) : ℚ) = ((χ' (f.functor.obj 0 0 x).pt ^ 1 : ℚˣ) : ℚ) at h
  rw [pow_one, pow_one] at h
  exact Units.ext h

/-- A morphism over `E`, along whatever strict functor, multiplies along the tensor product of the
source. -/
theorem hom_app_tensor (χ χ' : Pt →* ℚˣ)
    (f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ'⟩)
    (e e' : (lines 1).EndUnit 0) :
    Cell.val ((f.compat.iso 0).hom.app (e ⊗ e')) =
      Cell.val ((f.compat.iso 0).hom.app e) * Cell.val ((f.compat.iso 0).hom.app e') := by
  have := f.compat.isMonoidal 0
  have h := congrArg Cell.val (NatTrans.IsMonoidal.tensor (τ := (f.compat.iso 0).hom) e e')
  have hμ : Cell.val (Functor.LaxMonoidal.μ
      ((lineFunctor χ).fn 0 ⋙ LinearGrayCat.Functor.endMap f.functor 0) e e') = (1 : ℚ) := by
    refine (comp_val _ _).trans ((congrArg₂ (· * ·)
      (eqToHom_val (LinearGrayCat.Functor.endMap_comp f.functor 0 _ _).symm)
      (congrArg Cell.val ((LinearGrayCat.Functor.endMap f.functor 0).map_id _))).trans (one_mul _))
  refine (((congrArg (· * _) hμ).trans (one_mul _)).symm.trans
    ((comp_val _ _).symm.trans h)).trans ?_
  refine (comp_val _ _).trans ((mul_one _).trans ?_)
  exact comp_val _ _

/-- The morphism over `E` from lines to themselves along the identity functor with the component
`r ^ n` at degree `n`. -/
def scaleHom (χ : Pt →* ℚˣ) (r : ℚˣ) : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
    CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩ where
  functor := 𝟙 (lines 1)
  compat :=
    { iso := fun _ => NatIso.ofComponents (fun e => isoOfUnit _ _ (r ^ Arrow.val e) rfl)
        fun {e e'} a => cell_ext (by
          by_cases h : e = e'
          · subst h; exact mul_comm _ _
          · change Cell.val a * _ = _ * Cell.val a
            rw [Cell.eq_zero a h]; simp)
      isMonoidal := fun i => ⟨cell_ext (by
          refine (comp_val _ _).trans ((congrArg₂ (· * ·) ((comp_val _ _).trans (congrArg (· * _)
            (eqToHom_val (LinearGrayCat.Functor.endMap_id (𝟙 (lines 1)) i).symm))) rfl).trans ?_)
          change (1 : ℚ) * 1 * ((r ^ 0 : ℚˣ) : ℚ) = 1
          simp), fun e e' => cell_ext (by
          refine (comp_val _ _).trans ((congrArg₂ (· * ·) ((comp_val _ _).trans (congrArg (· * _)
            (eqToHom_val (LinearGrayCat.Functor.endMap_comp (𝟙 (lines 1)) i e e').symm)))
              rfl).trans ?_)
          change (1 : ℚ) * 1 * ((r ^ (Arrow.val e + Arrow.val e') : ℚˣ) : ℚ) =
            ((r ^ Arrow.val e : ℚˣ) : ℚ) * ((r ^ Arrow.val e' : ℚˣ) : ℚ) * 1
          rw [pow_add, Units.val_mul, one_mul, one_mul, mul_one])⟩
      halfBraiding := fun e {_ _} x => cell_ext (by
        refine (comp_eqToHom_comp_val _ _ _).trans (Eq.trans ?_ (eqToHom_comp_val _ _ _).symm)
        refine (congrArg (_ * ·) (actLeft_map_val _ _)).trans
          (Eq.trans ?_ (congrArg (· * _) (actRight_map_val _ _)).symm)
        exact mul_comm _ _) }

/-- The morphisms over `E` from lines to themselves along the identity functor are the nonzero
rational numbers, by their component at degree one. -/
theorem existsUnique_hom (χ : Pt →* ℚˣ) (r : ℚˣ) :
    ∃! f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
        CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩,
      f.functor = 𝟙 (lines 1) ∧ Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) = (r : ℚ) := by
  have key (f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩) (n : ℕ) :
      Cell.val ((f.compat.iso 0).hom.app ⟨n, rfl⟩) =
        Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) ^ n := by
    have h0 := hom_app_tensor χ χ f ⟨0, rfl⟩ ⟨0, rfl⟩
    induction n with
    | zero =>
      exact ((mul_eq_left₀ (iso_val_ne_zero ((f.compat.iso 0).app _))).1 h0.symm).trans
        (pow_zero _).symm
    | succ n ih =>
      exact (hom_app_tensor χ χ f ⟨n, rfl⟩ ⟨1, rfl⟩).trans
        ((congrArg (· * _) ih).trans (pow_succ _ n).symm)
  refine ⟨scaleHom χ r, ⟨rfl, congrArg Units.val (pow_one r)⟩, fun f ⟨hf, hr⟩ => ?_⟩
  obtain ⟨Φ, c⟩ := f
  obtain rfl : Φ = 𝟙 (lines 1) := hf
  refine CentralCat.Hom.ext' rfl fun i e => heq_of_eq (cell_ext ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (key ⟨_, c⟩ (Arrow.val e)).trans ?_
  rw [hr]
  exact (Units.val_pow_eq_pow_val r _).symm

/-- Lines have a single morphism over `E` that lies over the identity functor and is an involution
but not the identity. -/
theorem existsUnique_involution (χ : Pt →* ℚˣ) :
    ∃! f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
        CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩,
      f.functor = 𝟙 (lines 1) ∧ f ≠ CentralCat.Hom.id _ ∧
        CentralCat.Hom.comp f f = CentralCat.Hom.id _ := by
  have hc (f : CentralCat.Hom.{0, 0} (⟨lines 1, lineFunctor χ⟩ :
      CentralCat ℚ (Fin 1) ((lines 1).EndUnit 0)) ⟨lines 1, lineFunctor χ⟩)
      (hf : f.functor = 𝟙 (lines 1)) :
      Cell.val (((CentralCat.Hom.comp f f).compat.iso 0).hom.app ⟨1, rfl⟩) =
        Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) *
          Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) := by
    obtain ⟨Φ, c⟩ := f
    obtain rfl : Φ = 𝟙 (lines 1) := hf
    refine (congrArg Cell.val (CentralCat.comp_app _ _ 0 _)).trans ?_
    exact eqToHom_comp_val _ _ _
  refine ⟨scaleHom χ (-1), ⟨rfl, fun h => ?_, ?_⟩, fun f ⟨hf, h1, h2⟩ => ?_⟩
  · have h' : (((-1 : ℚˣ) ^ 1 : ℚˣ) : ℚ) = 1 := congrArg (fun f : CentralCat.Hom _ _ =>
      Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩)) h
    norm_num at h'
  · refine (existsUnique_hom χ 1).unique ⟨Category.id_comp _, (hc _ rfl).trans ?_⟩ ⟨rfl, rfl⟩
    change (((-1 : ℚˣ) ^ 1 : ℚˣ) : ℚ) * (((-1 : ℚˣ) ^ 1 : ℚˣ) : ℚ) = _
    norm_num
  · have h3 : Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) *
        Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩) = (1 : ℚ) := (hc f hf).symm.trans
      (congrArg (fun f : CentralCat.Hom _ _ =>
        Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩)) h2)
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact absurd ((existsUnique_hom χ 1).unique ⟨hf, h⟩ ⟨rfl, rfl⟩) h1
    · refine (existsUnique_hom χ (-1)).unique ⟨hf, h.trans (by norm_num)⟩ ⟨rfl, ?_⟩
      exact congrArg Units.val (pow_one (-1 : ℚˣ))

/-- The sign `(-1)^n` on the lines of degree `n`. -/
def lineSign : MonoidalInvolution ((lines 1).EndUnit 0) where
  toIdInvolution :=
    { app := fun e => ⟨(-1) ^ Arrow.val e, fun h => absurd rfl h⟩
      naturality := fun {e e'} a => cell_ext (by
        by_cases h : e = e'
        · subst h; exact mul_comm _ _
        · change Cell.val a * _ = _ * Cell.val a
          rw [Cell.eq_zero a h]; simp)
      square := fun e => cell_ext (by
        change ((-1 : ℚ) ^ Arrow.val e) * (-1) ^ Arrow.val e = 1
        rw [← mul_pow]; norm_num) }
  tensor X Y := cell_ext (by
    change ((-1 : ℚ) ^ (Arrow.val X + Arrow.val Y)) = _ * _
    rw [pow_add]; rfl)
  unit := cell_ext (pow_zero _)

theorem exists_twist_app_ne :
    ∃ (θ : MonoidalInvolution ((lines 1).EndUnit 0))
      (X : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0)),
        (CentralCat.twist θ).app X ≠ 𝟙 X := by
  refine ⟨lineSign, ⟨lines 1, lineFunctor 1⟩, fun h => ?_⟩
  have h' : ((-1 : ℚ) ^ 1) = 1 := (congrArg Cell.val (CentralCat.Hom.twist_app lineSign
    ⟨lines 1, lineFunctor 1⟩ 0 ⟨1, rfl⟩)).symm.trans (congrArg
      (fun f : CentralCat.Hom _ _ => Cell.val ((f.compat.iso 0).hom.app ⟨1, rfl⟩)) h)
  norm_num at h'

end Lines

end HigherFusion.CentreSanity

namespace Supplements.CentreTests

open CategoryTheory DouglasReutter HigherFusion HigherFusion.CentreSanity ScalarTwoCat TensorCat

universe w u

/-- The delooping of a braided fusion category `C` has one object, and the 2-category of its
endomorphisms has one object again.  The endomorphisms of that are the objects of `C`, written as
words, with the morphisms of `C`; composition and tensor product are both the tensor product of `C`
and the interchange is its braiding. -/
noncomputable abbrev delooping (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [BraidedCategory C] :
    LinearGrayCat.{w, u} k (Fin 1) :=
  Delooping.grayCat k C

/-- **The central endomorphisms of a delooping** are the transparent objects. -/
theorem exists_centralEnd_iff {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [BraidedCategory C]
    (X : SignedWord C) :
    (∃ z : (delooping k C).CentralEnd, (LinearGrayCat.CentralEnd.eval 0).obj z = X) ↔
      mugerCenter (SignedWord C) X :=
  ⟨fun ⟨z, h⟩ => h ▸ mugerCenter_eval z, fun h => ⟨_, eval_obj_centralEnd X h⟩⟩

/-- Not every endomorphism of the unit is central: the delooping of the Drinfeld centre of super
vector spaces has words that are not transparent. -/
theorem exists_not_essSurj_eval :
    ∃ D : LinearGrayCat.{1, 1} K (Fin 1),
      ¬ (LinearGrayCat.CentralEnd.eval (D := D) 0).EssSurj :=
  ⟨_, exists_word_not_central⟩

/-- The lines over `ℤ/2` have one object, and the 2-category of its endomorphisms has the objects
`0` and `1`, whose tensor product is the sum.  There are no morphisms between the two.  The
endomorphisms of each are the natural numbers, and their composition and tensor product the sum.
The 2-endomorphisms of a number are the rational numbers, there are none but zero between different
numbers, and the interchange is trivial. -/
abbrev trivialLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  lines 1

/-- **The central endomorphisms of lines** are the numbers with a character of `ℤ/2`. -/
theorem exists_iso_lineEnd (z : trivialLines.CentralEnd) :
    ∃ (n : ℕ) (χ : Pt →* ℚˣ), Nonempty (z ≅ lineEnd n χ) := by
  have hne (x : (lines 1).hom (0 : Fin 1) 0) : Cell.val (z.halfBraiding x).hom ≠ 0 := fun h => by
    have h' : Cell.val (z.halfBraiding x).hom * Cell.val (z.halfBraiding x).inv = 1 :=
      congrArg Cell.val (z.halfBraiding x).hom_inv_id
    rw [h, zero_mul] at h'
    exact zero_ne_one h'
  let c (p : Pt) : ℚˣ := Units.mk0 _ (hne ⟨p⟩)
  let χ : Pt →* ℚˣ :=
    { toFun := c
      map_one' := Units.ext (halfBraiding_unit_val z)
      map_mul' := fun p q => Units.ext ((congrArg Cell.val (z.tensor
        (⟨p⟩ : (lines 1).hom (0 : Fin 1) 0) (⟨q⟩ : (lines 1).hom (0 : Fin 1) 0))).trans
          (eqToHom_comp₃_val _ _ _ _ _)) }
  have happ (i : Fin 1) : z.app i = (lineEnd (Arrow.val (z.app 0)) χ).app i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  refine ⟨Arrow.val (z.app 0), χ, ⟨⟨⟨fun i => eqToHom (happ i), fun {i j} x => ?_⟩,
    ⟨fun i => eqToHom (happ i).symm, fun {i j} x => ?_⟩, ?_, ?_⟩⟩⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine cell_ext ((congrArg (· * _) ((actRight_map_val x _).trans (eqToHom_val _))).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) ((actLeft_map_val x _).trans (eqToHom_val _))).symm
    exact mul_comm _ _
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine cell_ext ((congrArg (· * _) ((actRight_map_val x _).trans (eqToHom_val _))).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) ((actLeft_map_val x _).trans (eqToHom_val _))).symm
    exact mul_comm _ _
  · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i =>
      eqToHom_trans (happ i) (happ i).symm)
  · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i =>
      eqToHom_trans (happ i).symm (happ i))

/-- The delooping of super vector spaces as a category over them: the central functor takes each to
itself. -/
noncomputable abbrev superDelooping (F : Type 1) [Field F] :
    CentralCat.{1, 1} F (Fin 1) (SuperVec F).1 :=
  Delooping.superCentralCat F

/-- **The twist by parity is `-1` on the odd line.** -/
theorem twist_parity_odd (F : Type 1) [Field F] :
    (((CentralCat.twist (parity F)).app (superDelooping F)).compat.iso 0).hom.app
        (ParitySanity.line F (Multiplicative.ofAdd 1)) =
      ((superDelooping F).central.fn 0).map
        (-𝟙 (ParitySanity.line F (Multiplicative.ofAdd 1))) :=
  (CentralCat.Hom.twist_app (parity F) (Delooping.superCentralCat F) 0 _).trans
    (congrArg _ (ParitySanity.parity_odd F))

/-- On lines of degree `n` the twist by the sign is `(-1) ^ n`. -/
theorem twist_lineSign_val (n : ℕ) :
    Cell.val ((((CentralCat.twist lineSign).app
      (⟨lines 1, lineFunctor 1⟩ : CentralCat.{0, 0} ℚ (Fin 1) ((lines 1).EndUnit 0))).compat.iso
        0).hom.app ⟨n, rfl⟩) = (-1) ^ n :=
  congrArg Cell.val (CentralCat.Hom.twist_app lineSign ⟨lines 1, lineFunctor 1⟩ 0 ⟨n, rfl⟩)

end Supplements.CentreTests
