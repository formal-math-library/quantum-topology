import Canon.Lemmas.DerivedGeometry.Laft.StageForms

/-!
# Square-zero squares are functorial in maps into forms

Let `I ⊆ J` and `I' ⊆ J'` be square-zero ideals of `A` and `B`. A map `ψ : A ⟶ B ⊗ Ω(Δᵐ)` over a
field that carries `I` into `I' ⊗ Ω` and `J` to zero in `(B ⧸ J') ⊗ Ω` extends to `A[e]` by
`e ↦ e ⊗ 1`, and so gives maps into forms on the cover and on the base of the square.

## Main definitions

* `DerivedGeometry.adjoinOddLift`: a map out of an algebra with an odd element adjoined.
* `DerivedGeometry.extensionForms`: the map into forms on `A[e]`.
* `DerivedGeometry.SquareZeroIdeals.IsCarried`: the condition on the ideals.
* `DerivedGeometry.SquareZeroIdeals.coverForms`, `baseForms`: the maps on cover and base.
-/

universe u

open CategoryTheory DirectSum Opposite CommDGAlgCat TensorProduct

noncomputable section

namespace DerivedGeometry

open OddExtension Twist

section Lifts

variable {k : Type u} [CommRing k] {R T W X Y : CommDGAlgCat.{u} k} {f : R.obj.carrier}
  {hf : f ∈ R.obj.deg 0} {hdf : R.obj.d f = 0}

/-- An element of degree one moves past the image of an element by the sign of its degree. -/
theorem map_mul_odd (g : R ⟶ T) {b : T.obj.carrier} (hb : b ∈ T.obj.deg 1) (a : R.obj.carrier) :
    g.hom.toAlgHom a * b = b * g.hom.toAlgHom (twist R.obj a) := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | @homogeneous m x =>
    rw [twist_apply x.2, map_zsmul, mul_smul_comm, T.property (g.hom.map_mem x.2) hb, mul_one]

/-- The map out of `R[e]` given by a map out of `R` and a value of `e`. -/
def adjoinOddLift (g : R ⟶ T) (b : T.obj.carrier) (hb : b ∈ T.obj.deg 1) (hbb : b * b = 0)
    (hdb : T.obj.d b = g.hom.toAlgHom f) : adjoinOdd R f hf hdf ⟶ T :=
  let φ : OddExtension R.obj →ₗ[k] T.obj.carrier :=
    (g.hom.toAlgHom.toLinearMap.coprod (LinearMap.mulLeft k b ∘ₗ g.hom.toAlgHom.toLinearMap)) ∘ₗ
      prodEquiv.toLinearMap
  have hφ : ∀ x : OddExtension R.obj,
      φ x = g.hom.toAlgHom x.fst + b * g.hom.toAlgHom x.snd := fun _ => rfl
  have hone : φ 1 = 1 := by simp [hφ]
  have hmul : ∀ x y : OddExtension R.obj, φ (x * y) = φ x * φ y := fun x y => by
    have h₁ : g.hom.toAlgHom x.fst * (b * g.hom.toAlgHom y.snd) =
        b * g.hom.toAlgHom (twist R.obj x.fst * y.snd) := by
      rw [← mul_assoc, map_mul_odd g hb, mul_assoc, map_mul]
    have h₂ : b * g.hom.toAlgHom x.snd * (b * g.hom.toAlgHom y.snd) = 0 := by
      rw [← mul_assoc, mul_assoc b, map_mul_odd g hb, ← mul_assoc b, hbb, zero_mul, zero_mul]
    rw [hφ, hφ, hφ, DerivedGeometry.OddExtension.mul_fst, DerivedGeometry.OddExtension.mul_snd,
      mul_add, add_mul, add_mul, h₁, h₂, map_mul, map_add,
      mul_add, map_mul, map_mul, mul_assoc, add_zero, add_assoc]
  have hd : ∀ x : OddExtension R.obj, φ (OddExtension.d R.obj f x) = T.obj.d (φ x) := fun x => by
    rw [hφ, hφ, OddExtension.d_fst, OddExtension.d_snd, map_add (T.obj.d), T.obj.d_mul _ hb,
      hdb, ← g.hom.map_d, ← g.hom.map_d, map_add, map_mul, map_neg, Int.negOnePow_one,
      Units.val_neg, Units.val_one, neg_one_zsmul, mul_neg]
    abel
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap φ hone hmul
      map_mem := fun {n x} hx => by
        show φ x ∈ T.obj.deg n
        refine add_mem (g.hom.map_mem hx.1) ?_
        have h := SetLike.mul_mem_graded hb (g.hom.map_mem hx.2)
        rwa [add_sub_cancel] at h
      map_d := hd }

/-- The lift on `R`. -/
@[reassoc]
theorem adjoinOddIncl_adjoinOddLift (g : R ⟶ T) (b : T.obj.carrier) (hb : b ∈ T.obj.deg 1)
    (hbb : b * b = 0) (hdb : T.obj.d b = g.hom.toAlgHom f) :
    adjoinOddIncl R f hf hdf ≫ adjoinOddLift g b hb hbb hdb = g :=
  hom_ext_apply fun a => by
    show g.hom.toAlgHom a + b * g.hom.toAlgHom 0 = g.hom.toAlgHom a
    rw [map_zero, mul_zero, add_zero]

/-- The lift on `e`. -/
theorem adjoinOddLift_odd (g : R ⟶ T) (b : T.obj.carrier) (hb : b ∈ T.obj.deg 1)
    (hbb : b * b = 0) (hdb : T.obj.d b = g.hom.toAlgHom f) :
    (adjoinOddLift (hf := hf) (hdf := hdf) g b hb hbb hdb).hom.toAlgHom (OddExtension.mk' 0 1) =
      b := by
  show g.hom.toAlgHom 0 + b * g.hom.toAlgHom 1 = b
  rw [map_zero, map_one, mul_one, zero_add]

/-- An element of `R[e]` from its two coefficients. -/
theorem adjoinOdd_eq_add (x : OddExtension R.obj) :
    OddExtension.mk' x.fst 0 + OddExtension.mk' 0 1 * OddExtension.mk' x.snd 0 = x :=
  OddExtension.ext (by simp) (by simp)

/-- Maps out of `R[e]` are determined on `R` and on `e`. -/
theorem adjoinOdd_hom_ext {g g' : adjoinOdd R f hf hdf ⟶ T}
    (h : adjoinOddIncl R f hf hdf ≫ g = adjoinOddIncl R f hf hdf ≫ g')
    (he : g.hom.toAlgHom (OddExtension.mk' 0 1) = g'.hom.toAlgHom (OddExtension.mk' 0 1)) :
    g = g' :=
  hom_ext_apply fun x => by
    rw [← adjoinOdd_eq_add (show OddExtension R.obj from x)]
    exact (map_add g.hom.toAlgHom _ _).trans (((congrArg₂ (· + ·) (apply_eq_of_eq h _)
      ((map_mul g.hom.toAlgHom _ _).trans ((congrArg₂ (· * ·) he (apply_eq_of_eq h _)).trans
        (map_mul g'.hom.toAlgHom _ _).symm)))).trans (map_add g'.hom.toAlgHom _ _).symm)

/-- A map whose values lie in the image of an injective map, lifted along it. -/
def liftInjective (j : X ⟶ Y) (hj : Function.Injective j.hom.toAlgHom) (g : W ⟶ Y)
    (hg : ∀ w, ∃ x, j.hom.toAlgHom x = g.hom.toAlgHom w) : W ⟶ X :=
  let a : W.obj.carrier → X.obj.carrier := fun w => (hg w).choose
  have ha : ∀ w, j.hom.toAlgHom (a w) = g.hom.toAlgHom w := fun w => (hg w).choose_spec
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap
        { toFun := a
          map_add' := fun x y => hj (by rw [map_add, ha, ha, ha, map_add])
          map_smul' := fun r x => hj (by rw [RingHom.id_apply, map_smul, ha, ha, map_smul]) }
        (hj ((ha 1).trans ((map_one _).trans (map_one _).symm)))
        fun x y => hj ((ha (x * y)).trans ((map_mul _ x y).trans
          ((congrArg₂ (· * ·) (ha x) (ha y)).symm.trans (map_mul _ _ _).symm)))
      map_mem := fun {n w} hw => by
        classical
        have e : (decompose X.obj.deg (a w) n : X.obj.carrier) = a w :=
          hj (by rw [CommDGAlgCat.map_decompose, ha, decompose_of_mem_same _ (g.hom.map_mem hw)])
        show a w ∈ X.obj.deg n
        exact e ▸ (decompose X.obj.deg (a w) n).2
      map_d := fun w => hj ((ha _).trans ((g.hom.map_d w).trans
        ((congrArg _ (ha w)).symm.trans (j.hom.map_d _).symm))) }

/-- The lift followed by the injective map. -/
@[reassoc]
theorem liftInjective_comp (j : X ⟶ Y) (hj : Function.Injective j.hom.toAlgHom) (g : W ⟶ Y)
    (hg : ∀ w, ∃ x, j.hom.toAlgHom x = g.hom.toAlgHom w) : liftInjective j hj g hg ≫ j = g :=
  hom_ext_apply fun w => (hg w).choose_spec

/-- Maps followed by an injective map are equal when their composites are. -/
theorem eq_of_comp_injective {g g' : W ⟶ X} (j : X ⟶ Y) (hj : Function.Injective j.hom.toAlgHom)
    (h : g ≫ j = g' ≫ j) : g = g' :=
  hom_ext_apply fun w => hj (apply_eq_of_eq h w)

/-- A simple tensor as the product of a constant and a form. -/
theorem tm_mul_one_one {A B : CommDGAlgCat.{u} k} (a : A.obj.carrier) (b : B.obj.carrier) :
    tm a (1 : B.obj.carrier) * tm (1 : A.obj.carrier) b = tm a b := by
  rw [tm_mul a b (SetLike.one_mem_graded B.obj.deg) (SetLike.one_mem_graded A.obj.deg), mul_zero,
    Int.negOnePow_zero, Units.val_one, one_smul, mul_one, one_mul]

end Lifts

section Extension

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}

variable (A) in
/-- The inclusion of `A` in `A[e]`. -/
abbrev extensionIncl : A ⟶ contractibleExtension A :=
  adjoinOddIncl A 1 (SetLike.one_mem_graded A.obj.deg) (d_one_eq_zero A.obj)

variable (A) in
/-- The element `e` of `A[e]`. -/
def oddElement : (contractibleExtension A).obj.carrier :=
  OddExtension.mk' 0 1

variable (A) in
/-- The element `e` squares to zero. -/
theorem oddElement_mul_self : oddElement A * oddElement A = 0 :=
  OddExtension.ext
    (show (0 : A.obj.carrier) * 0 = 0 from mul_zero 0)
    (show (1 : A.obj.carrier) * 0 + twist A.obj 0 * 1 = 0 by simp)

variable (A) in
/-- The differential of `e` is one. -/
theorem d_oddElement : (contractibleExtension A).obj.d (oddElement A) = 1 :=
  OddExtension.ext
    (show A.obj.d 0 + 1 * 1 = (1 : A.obj.carrier) by simp)
    (show -A.obj.d 1 = (0 : A.obj.carrier) by rw [d_one_eq_zero, neg_zero])

/-- The element `e ⊗ 1`. -/
def oddConstant (B : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) :
    ((tensorForms (contractibleExtension B)).obj d).obj.carrier :=
  (constants (contractibleExtension B) d).hom.toAlgHom (oddElement B)

/-- The map `A[e] ⟶ B[e] ⊗ Ω` that extends a map `A ⟶ B ⊗ Ω` by `e ↦ e ⊗ 1`. -/
def extensionForms (ψ : A ⟶ (tensorForms B).obj d) :
    contractibleExtension A ⟶ (tensorForms (contractibleExtension B)).obj d :=
  adjoinOddLift (ψ ≫ (tensorFormsHom (extensionIncl B)).app d) (oddConstant B d)
    ((constants (contractibleExtension B) d).hom.map_mem
      (show oddElement B ∈ (contractibleExtension B).obj.deg 1 from
        ⟨zero_mem _, SetLike.one_mem_graded B.obj.deg⟩))
    (((map_mul _ _ _).symm.trans (congrArg _ (oddElement_mul_self B))).trans (map_zero _))
    (((constants (contractibleExtension B) d).hom.map_d _).symm.trans
      ((congrArg _ (d_oddElement B)).trans ((map_one _).trans (map_one _).symm)))

/-- The extension on `A`. -/
@[reassoc]
theorem extensionIncl_extensionForms (ψ : A ⟶ (tensorForms B).obj d) :
    extensionIncl A ≫ extensionForms ψ = ψ ≫ (tensorFormsHom (extensionIncl B)).app d :=
  adjoinOddIncl_adjoinOddLift _ _ _ _ _

/-- The extension on `e`. -/
theorem extensionForms_odd (ψ : A ⟶ (tensorForms B).obj d) :
    (extensionForms ψ).hom.toAlgHom (oddElement A) = oddConstant B d :=
  adjoinOddLift_odd _ _ _ _ _

/-- The extensions are natural in the simplices. -/
theorem extensionForms_map (ψ : A ⟶ (tensorForms B).obj d) {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    extensionForms (ψ ≫ (tensorForms B).map θ) =
      extensionForms ψ ≫ (tensorForms _).map θ :=
  adjoinOdd_hom_ext ((extensionIncl_extensionForms _).trans
    (formsSquare_map θ (extensionIncl_extensionForms ψ)).symm)
    ((extensionForms_odd _).trans ((apply_eq_of_eq (constants_map θ) _).symm.trans
      (congrArg ((tensorForms (contractibleExtension B)).map θ).hom.toAlgHom
        (extensionForms_odd ψ)).symm))

/-- The extension of constants is that of constants. -/
theorem extensionForms_constants (A : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) :
    extensionForms (constants A d) = constants (contractibleExtension A) d :=
  adjoinOdd_hom_ext ((extensionIncl_extensionForms _).trans (formsSquare_constants _ d).symm)
    (extensionForms_odd _)

/-- The extensions compose. -/
theorem extensionForms_comp (ψ : A ⟶ (tensorForms B).obj d) (φ : B ⟶ (tensorForms C).obj d) :
    extensionForms (ψ ≫ descForms φ ((formsIncl C).app d)) =
      extensionForms ψ ≫ descForms (extensionForms φ) ((formsIncl _).app d) :=
  adjoinOdd_hom_ext ((extensionIncl_extensionForms _).trans
    (formsSquare_comp (extensionIncl_extensionForms ψ) (extensionIncl_extensionForms φ)).symm)
    ((extensionForms_odd _).trans ((extensionForms_odd φ).symm.trans
      ((apply_eq_of_eq (constants_descForms (extensionForms φ) ((formsIncl _).app d)) _).symm.trans
        (congrArg (descForms (extensionForms φ) ((formsIncl _).app d)).hom.toAlgHom
          (extensionForms_odd ψ)).symm)))

end Extension

namespace SquareZeroIdeals

variable {k : Type u} [Field k] {A B C : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}
  {S : SquareZeroIdeals A} {S' : SquareZeroIdeals B} {S'' : SquareZeroIdeals C}

variable (S) in
/-- The inclusion of the cover in `A[e]`. -/
def coverExtension : S.cover ⟶ contractibleExtension A :=
  CommDGAlgCat.ofSubalgebraIncl _ _

variable (S) in
/-- The inclusion of `A` in the cover, seen in `A[e]`. -/
theorem incl_coverExtension : S.incl ≫ S.coverExtension = extensionIncl A :=
  hom_ext_apply fun _ => rfl

variable (S) in
/-- Over a field the cover stays inside `A[e]` after tensoring with forms. -/
theorem tensorFormsHom_coverExtension_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((tensorFormsHom S.coverExtension).app d).hom.toAlgHom := by
  obtain ⟨⟨m⟩⟩ := d
  intro x y h
  apply (formsCoefficients S.cover m).injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := PolynomialForm k m)
    S.coverExtension.hom.toAlgHom.toLinearMap Subtype.val_injective
  rw [← formsCoefficients_tensorFormsHom, ← formsCoefficients_tensorFormsHom, h]

/-- A map into forms carries one pair of square-zero ideals into another. -/
structure IsCarried (S : SquareZeroIdeals A) (S' : SquareZeroIdeals B)
    (ψ : A ⟶ (tensorForms B).obj d) : Prop where
  map_ker : ∀ x ∈ S.ker, ψ.hom.toAlgHom x ∈
    Submodule.span k {z | ∃ (i : B.obj.carrier) (ω : _), i ∈ S'.ker ∧ tm i ω = z}
  map_ann : ∀ x ∈ S.ann,
    (ψ ≫ (tensorFormsHom (DGQuotient.commQuotientMap S'.isDGIdeal_ann)).app d).hom.toAlgHom x = 0

variable {ψ : A ⟶ (tensorForms B).obj d} (hψ : IsCarried S S' ψ)

include hψ in
/-- On the cover the extension takes its values in forms with coefficients in the cover. -/
theorem exists_coverExtension_eq (c : S.cover.obj.carrier) :
    ∃ z, ((tensorFormsHom S'.coverExtension).app d).hom.toAlgHom z =
      (S.coverExtension ≫ extensionForms ψ).hom.toAlgHom c := by
  let j := (tensorFormsHom S'.coverExtension).app d
  let E := (extensionForms ψ).hom.toAlgHom
  have h₁ : E (OddExtension.mk' (S.coverVal c).fst 0) ∈ j.hom.toAlgHom.toLinearMap.range := by
    refine ⟨((tensorFormsHom S'.incl).app d).hom.toAlgHom (ψ.hom.toAlgHom (S.coverVal c).fst), ?_⟩
    refine Eq.trans ?_ (apply_eq_of_eq (extensionIncl_extensionForms ψ) _).symm
    rw [← S'.incl_coverExtension, tensorFormsHom_comp]
    rfl
  have h₂ : E (oddElement A) * E (OddExtension.mk' (S.coverVal c).snd 0) ∈
      j.hom.toAlgHom.toLinearMap.range := by
    have hz := hψ.map_ker _ (S.coverVal_snd_mem c)
    rw [show E (oddElement A) = oddConstant B d from extensionForms_odd ψ,
      show E (OddExtension.mk' (S.coverVal c).snd 0) =
        ((tensorFormsHom (extensionIncl B)).app d).hom.toAlgHom
          (ψ.hom.toAlgHom (S.coverVal c).snd) from
        apply_eq_of_eq (extensionIncl_extensionForms ψ) _]
    generalize ψ.hom.toAlgHom (S.coverVal c).snd = w at hz ⊢
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨i, ω, hi, rfl⟩ := hx
      refine ⟨tm (S'.coverMk 0 i hi) ω, ?_⟩
      let E' := contractibleExtension B
      let l : E'.obj.carrier →ₐ[k] TensorCarrier E' ((polynomialForms k).obj d) :=
        (constants E' d).hom.toAlgHom
      let a : E'.obj.carrier := (extensionIncl B).hom.toAlgHom i
      show tm (A := E') (S'.coverExtension.hom.toAlgHom (S'.coverMk 0 i hi)) ω =
        l (oddElement B) * tm (A := E') a ω
      have h : S'.coverExtension.hom.toAlgHom (S'.coverMk 0 i hi) = oddElement B * a :=
        OddExtension.ext (show (0 : B.obj.carrier) = 0 * i from (zero_mul i).symm)
          (show i = 1 * i + twist B.obj 0 * 0 by simp)
      rw [h, ← tm_mul_one_one (A := E') (oddElement B * a) ω, ← tm_mul_one_one (A := E') a ω]
      exact (congrArg (· * _) (map_mul l (oddElement B) a)).trans (mul_assoc _ _ _)
  obtain ⟨z, hz⟩ := add_mem h₁ h₂
  exact ⟨z, hz.trans (((map_add E _ _).trans (congrArg (_ + ·) (map_mul E _ _))).symm.trans
    (congrArg E (adjoinOdd_eq_add (S.coverVal c))))⟩

/-- The map into forms on covers. -/
def coverForms : S.cover ⟶ (tensorForms S'.cover).obj d :=
  liftInjective ((tensorFormsHom S'.coverExtension).app d)
    (S'.tensorFormsHom_coverExtension_injective d) (S.coverExtension ≫ extensionForms ψ)
    (exists_coverExtension_eq hψ)

/-- The map on covers is the extension. -/
@[reassoc]
theorem coverForms_coverExtension :
    coverForms hψ ≫ (tensorFormsHom S'.coverExtension).app d =
      S.coverExtension ≫ extensionForms ψ :=
  liftInjective_comp _ _ _ _

/-- The maps on covers commute with the inclusions. -/
@[reassoc]
theorem incl_coverForms :
    S.incl ≫ coverForms hψ = ψ ≫ (tensorFormsHom S'.incl).app d :=
  eq_of_comp_injective _ (S'.tensorFormsHom_coverExtension_injective d) (by
    rw [Category.assoc, coverForms_coverExtension, ← Category.assoc, incl_coverExtension,
      extensionIncl_extensionForms, Category.assoc, ← NatTrans.comp_app, ← tensorFormsHom_comp,
      incl_coverExtension])

/-- The maps on covers are natural in the simplices. -/
theorem coverForms_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hθ : IsCarried S S' (ψ ≫ (tensorForms B).map θ)) :
    coverForms hθ = coverForms hψ ≫ (tensorForms S'.cover).map θ :=
  eq_of_comp_injective _ (S'.tensorFormsHom_coverExtension_injective d') (by
    rw [coverForms_coverExtension, extensionForms_map]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (coverForms_coverExtension hψ).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (coverForms hψ ≫ ·) ((tensorFormsHom S'.coverExtension).naturality θ).symm).trans
          (Category.assoc _ _ _).symm))))

/-- The map on covers of constants is that of constants. -/
theorem coverForms_constants (hc : IsCarried S S (constants A d)) :
    coverForms hc = constants S.cover d :=
  eq_of_comp_injective _ (S.tensorFormsHom_coverExtension_injective d) (by
    rw [coverForms_coverExtension, extensionForms_constants, constants_tensorFormsHom])

/-- The maps on covers compose. -/
theorem coverForms_comp {φ : B ⟶ (tensorForms C).obj d} (hφ : IsCarried S' S'' φ)
    (h : IsCarried S S'' (ψ ≫ descForms φ ((formsIncl C).app d))) :
    coverForms h = coverForms hψ ≫ descForms (coverForms hφ) ((formsIncl _).app d) :=
  eq_of_comp_injective _ (S''.tensorFormsHom_coverExtension_injective d) (by
    rw [coverForms_coverExtension, extensionForms_comp, Category.assoc,
      ← tensorFormsHom_descForms (coverForms_coverExtension hφ).symm,
      ← Category.assoc, ← Category.assoc, coverForms_coverExtension])

/-- The maps on covers followed by the maps to the bases kill the ideal of the cover. -/
theorem tensorFormsHom_toBase_eq_zero :
    ∀ c ∈ S.coverAnn,
      (coverForms hψ ≫ (tensorFormsHom S'.toBase).app d).hom.toAlgHom c = 0 := fun c hc => by
  obtain ⟨h₁, h₂⟩ := S.mem_coverAnn.1 hc
  rw [show c = S.incl.hom.toAlgHom (S.coverVal c).fst from S.cover_ext rfl h₂]
  have e : S.incl ≫ coverForms hψ ≫ (tensorFormsHom S'.toBase).app d =
      (ψ ≫ (tensorFormsHom (DGQuotient.commQuotientMap S'.isDGIdeal_ann)).app d) ≫
        (tensorFormsHom S'.bottom).app d := by
    rw [incl_coverForms_assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← tensorFormsHom_comp, ← tensorFormsHom_comp, incl_toBase]
  exact (apply_eq_of_eq e (S.coverVal c).fst).trans
    ((congrArg _ (hψ.map_ann _ h₁)).trans (map_zero _))

/-- The map into forms on bases. -/
def baseForms : S.base ⟶ (tensorForms S'.base).obj d :=
  quotientForms S.isDGIdeal_coverAnn S'.isDGIdeal_coverAnn (coverForms hψ)
    (tensorFormsHom_toBase_eq_zero hψ)

/-- The maps on bases commute with the maps from the covers. -/
@[reassoc]
theorem toBase_baseForms :
    S.toBase ≫ baseForms hψ = coverForms hψ ≫ (tensorFormsHom S'.toBase).app d :=
  commQuotientMap_quotientForms _ _ _ _

/-- The maps on bases commute with the zero sections. -/
theorem bottom_baseForms :
    S.bottom ≫ baseForms hψ =
      quotientForms S.isDGIdeal_ann S'.isDGIdeal_ann ψ hψ.map_ann ≫
        (tensorFormsHom S'.bottom).app d :=
  DGQuotient.hom_ext (by
    rw [← Category.assoc, ← S.incl_toBase, Category.assoc, toBase_baseForms,
      incl_coverForms_assoc, commQuotientMap_quotientForms_assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← tensorFormsHom_comp, ← tensorFormsHom_comp, incl_toBase])

/-- The maps on bases are natural in the simplices. -/
theorem baseForms_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hθ : IsCarried S S' (ψ ≫ (tensorForms B).map θ)) :
    baseForms hθ = baseForms hψ ≫ (tensorForms S'.base).map θ :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    ((congrArg (· ≫ _) (coverForms_map hψ θ hθ)).trans
      (formsSquare_map θ (toBase_baseForms hψ)).symm))

/-- The map on bases of constants is that of constants. -/
theorem baseForms_constants (hc : IsCarried S S (constants A d)) :
    baseForms hc = constants S.base d :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    ((congrArg (· ≫ _) (coverForms_constants hc)).trans (formsSquare_constants _ d).symm))

/-- The maps on bases compose. -/
theorem baseForms_comp {φ : B ⟶ (tensorForms C).obj d} (hφ : IsCarried S' S'' φ)
    (h : IsCarried S S'' (ψ ≫ descForms φ ((formsIncl C).app d))) :
    baseForms h = baseForms hψ ≫ descForms (baseForms hφ) ((formsIncl _).app d) :=
  DGQuotient.hom_ext ((commQuotientMap_quotientForms _ _ _ _).trans
    ((congrArg (· ≫ _) (coverForms_comp hψ hφ h)).trans
      (formsSquare_comp (toBase_baseForms hψ) (toBase_baseForms hφ)).symm))

end SquareZeroIdeals

end DerivedGeometry

end
