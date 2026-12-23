import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExtendedResolution
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DiagonalPairs
import Canon.Lemmas.ClassicalLanglands.LocalFrame.DiagonalIdeal
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkLocalizationCriterion
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExternalStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairs
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationModules

/-!
# The tensor product of holonomic modules on a chart

On an affine chart with coordinates `x₁, …, xₙ` the cohomology of the derived tensor product of two
holonomic modules is computed at every point by the Koszul complex of the differences
`xₗ ⊗ 1 - 1 ⊗ xₗ` on the tensor product of their sections, over the ring of diagonal pairs of
operators. The image of the comparison is a module over the operators on the chart whose
characteristic variety is small, and which localises to the stalks.

## Main results

* `ClassicalLanglands.exists_isStalkLocalization_pairHomology`
* `ClassicalLanglands.subsingleton_stalk_pairHomology`
-/

noncomputable section

universe v u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

/-- The iterated cone of `n` endomorphisms of a complex vanishes `n` degrees below it. -/
theorem CochainComplex.isZero_iteratedCone_X {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] : ∀ (n : ℕ) (L : CochainComplex C ℤ) (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (b : ℤ), (∀ p, p < b → IsZero (L.X p)) →
      ∀ p, p < b - n → IsZero ((CochainComplex.iteratedCone n L f h).X p)
  | 0, _, _, _, b, hL, p, hp => hL p (by simpa using hp)
  | n + 1, L, f, _, b, hL, p, hp =>
    isZero_iteratedCone_X n _ _ _ (b - 1) (fun q hq =>
      ((IsZero.iff_id_eq_zero _).2 ((mappingCone.ext_to_iff (f 0) q (q + 1) rfl _ _).2
        ⟨(hL (q + 1) (by omega)).eq_of_tgt _ _, (hL q (by omega)).eq_of_tgt _ _⟩)))
      p (by push_cast at hp ⊢; omega)

/-- The image of an equation between functions under two ring homomorphisms. -/
theorem RingHom.map_map_mul_sub_eq_sum {A B C : Type u} [CommRing A] [Ring B] [Ring C]
    (φ : A →+* B) (σ : B →+* C) {ι : Type*} [Fintype ι] (d z : ι → A) (a : ι → B)
    (ha : ∀ l, a l = φ (d l)) {e m : A} {t : C} (ht : σ (φ m) = t)
    (h : ∑ l, z l * d l = e * m - m) :
    σ (φ e) * t - t = ∑ l, σ (a l) * σ (φ (z l)) := by
  simp only [← ht, ha, ← map_mul, ← map_sub, ← map_sum, ← h]
  exact congrArg (σ ∘ φ) (Finset.sum_congr rfl fun l _ => mul_comm _ _)

namespace ClassicalLanglands

open DerivedTensor (stalkObj moduleStalk moduleGerm ringGerm)

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens}

/-- The operators act on the sections as a vector space. -/
instance moduleLinearSections :
    Module (differentialOperatorsOn X U) ((linearSections X U).obj M) :=
  inferInstanceAs (Module ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)))

instance isScalarTower_linearSections :
    IsScalarTower k (differentialOperatorsOn X U) ((linearSections X U).obj M) :=
  ⟨fun r P (z : M.val.obj (op U)) =>
    (congrArg (fun t : (differentialOperatorSheaf X).obj.obj (op U) => t • z)
      (Algebra.smul_def r P)).trans
      (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) _ _ z)⟩

/-- A module as a complex in degree zero. -/
abbrev singleComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (single _ (ComplexShape.up ℤ) 0).obj M

/-- The tensor product of the sections as a module over the pairs of operators. -/
@[reducible]
def sectionsPairModule (U : X.left.Opens) :
    Module (BiOperators X U) (sectionsPair (singleComplex M) (singleComplex N) U) :=
  DifferentialFrame.externalModule k (differentialOperatorsOn X U) (differentialOperatorsOn X U)
    ((linearSections X U).obj ((singleComplex M).X 0))
    ((linearSections X U).obj ((singleComplex N).X 0))

/-- Pairs act on the summand of degree zero as on the tensor product of sections. -/
theorem externalAction_pairSummand (E : BiOperators X U)
    (z : sectionsPair (singleComplex M) (singleComplex N) U) :
    externalAction (singleComplex M) (singleComplex N) U 0 E
        (pairSummand (singleComplex M) (singleComplex N) U z) =
      pairSummand (singleComplex M) (singleComplex N) U
        (letI := sectionsPairModule M N U; E • z) := by
  let _ := sectionsPairModule M N U
  induction E using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | add E E' h h' => simp only [map_add, LinearMap.add_apply, add_smul, h, h']
  | tmul P Q =>
    refine (pairSummand_pairOperator (singleComplex M) (singleComplex N) P Q z).symm.trans ?_
    refine congrArg (pairSummand (singleComplex M) (singleComplex N) U) ?_
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul a b =>
      exact (DifferentialFrame.externalModule_tmul_smul k (differentialOperatorsOn X U)
        (differentialOperatorsOn X U) ((linearSections X U).obj ((singleComplex M).X 0))
        ((linearSections X U).obj ((singleComplex N).X 0)) P Q a b).symm

variable {Z : Type u} [Ring Z] (σ : Z →+* BiOperators X U)

/-- The tensor product of the sections over a ring mapping to the pairs of operators. -/
def pairSource : ModuleCat.{u} Z :=
  letI := sectionsPairModule M N U
  letI : Module Z (sectionsPair (singleComplex M) (singleComplex N) U) := Module.compHom _ σ
  ModuleCat.of Z (sectionsPair (singleComplex M) (singleComplex N) U)

/-- The tensor product of the sections into the sections of the module of pairs. -/
def pairSourceMap :
    pairSource M N σ ⟶ (pairSectionsFunctor U σ).obj (externalModuleOfPair M N).val :=
  ModuleCat.ofHom (X := pairSource M N σ)
    (Y := (pairSectionsFunctor U σ).obj (externalModuleOfPair M N).val)
    { toFun := fun z => externalPairSection (singleComplex M) (singleComplex N) U z
      map_add' := map_add (externalPairSection (singleComplex M) (singleComplex N) U)
      map_smul' := fun e z => externalPairSection_action (singleComplex M) (singleComplex N) (σ e) z
        _ (externalAction_pairSummand M N (σ e) z) }

section Denominators

variable (φ : Γ(X.left, U) ⊗[k] Γ(X.left, U) →+* Z)

/-- The scalars `f ⊗ f` for `f` invertible at a point. -/
def denominatorsAt {x : X.left} (hx : x ∈ U) : Submonoid Z where
  carrier := {z | ∃ f : Γ(X.left, U), x ∈ X.left.basicOpen f ∧ φ (f ⊗ₜ f) = z}
  one_mem' := ⟨1, by rw [X.left.basicOpen_of_isUnit isUnit_one]; exact hx,
    (congrArg φ Algebra.TensorProduct.one_def.symm).trans (map_one φ)⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, by rw [X.left.basicOpen_mul]; exact ⟨hf, hg⟩,
      by rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]⟩

variable [CharZero k] [Smooth X.hom]
  (hσφ : ∀ f g : Γ(X.left, U), σ (φ (f ⊗ₜ g)) = mulOn X U f ⊗ₜ[k] mulOn X U g)
include hσφ

/-- Up to the scalars the tensor product of sections gives the stalks of the module of pairs. -/
theorem bijectiveUpTo_pairSourceMap (hU : IsAffineOpen U) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) {x : X.left} (hx : x ∈ U) :
    CochainComplex.BijectiveUpTo (denominatorsAt φ hx)
      (pairSourceMap M N σ ≫ (pairGermTrans hx σ).app (externalModuleOfPair M N).val) := by
  have hK : ∀ p : ℤ, p ≠ 0 → IsZero ((singleComplex M).X p) := fun p hp =>
    isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp
  have hqM : isQuasicoherentDModule X ((singleComplex M).X 0) :=
    ((IsHolonomicDModule (X := X)).prop_of_iso (singleObjXSelf _ 0 M).symm hM).1.1
  have hqN : isQuasicoherentDModule X ((singleComplex N).X 0) :=
    ((IsHolonomicDModule (X := X)).prop_of_iso (singleObjXSelf _ 0 N).symm hN).1.1
  refine ⟨fun y => ?_, fun z hz => ?_⟩
  · obtain ⟨f, z, hf, h⟩ := exists_externalPairSection_eq (singleComplex M) (singleComplex N) hK
      hx hU hqM hqN y
    refine ⟨_, ⟨f, hf, rfl⟩, z, h.trans ?_⟩
    exact congrArg (fun e : BiOperators X U =>
      (show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from biGerm x U hx e) •
      (show stalkObj (externalModuleOfPair M N).val x from y)) (hσφ f f).symm
  · obtain ⟨f, hf, h⟩ := exists_pow_map_eq_zero_of_externalPairSection (singleComplex M)
      (singleComplex N) hK hx hU hqM hqN z hz
    refine ⟨_, ⟨f, hf, rfl⟩, Eq.trans ?_ h⟩
    let _ := sectionsPairModule M N U
    change σ (φ (f ⊗ₜ f)) • (show sectionsPair (singleComplex M) (singleComplex N) U from z) = _
    rw [hσφ]
    induction (show sectionsPair (singleComplex M) (singleComplex N) U from z)
      using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | tmul a b =>
      exact DifferentialFrame.externalModule_tmul_smul k (differentialOperatorsOn X U)
        (differentialOperatorsOn X U) ((linearSections X U).obj ((singleComplex M).X 0))
        ((linearSections X U).obj ((singleComplex N).X 0)) (mulOn X U f) (mulOn X U f) a b

end Denominators

/-- The cohomology of the derived tensor product of the two modules. -/
abbrev pairHomology (i : ℤ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  ((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
    (externalModuleOfPair M N)).homology i

variable [CharZero k] [Smooth X.hom] {n : ℕ} (τ : Z →+* differentialOperatorsOn X U)
  (hστ : ∀ z, mulPrecomp U (σ z) = bidifferentialPostcomp (τ z) (bidifferentialMul X U))
  (a : Fin n → Subring.center Z) (ha : ∀ l, τ (a l : Z) = 0)

/-- The cohomology of the Koszul complex of the scalars on the tensor product of sections. -/
abbrev pairCone (i : ℤ) : ModuleCat.{u} Z :=
  (CochainComplex.scalarCone a
    ((single _ (ComplexShape.up ℤ) 0).obj (pairSource M N σ))).homology i

/-- The comparison of the Koszul complex with the cohomology on the chart. -/
def pairConeComparison (i : ℤ) :
    pairCone M N σ a i ⟶ (operatorSectionsFunctor U τ).obj (pairHomology M N i) :=
  haveI := (inducedResolution (biConstantsHom X)).quasiIso_extendAugmentation_app
    (externalModuleOfPair M N).val
  pairingComparison σ τ hστ a ha
    ((inducedResolution (biConstantsHom X)).extendAugmentation.app (externalModuleOfPair M N).val)
    (pairSourceMap M N σ) i

variable (φ : Γ(X.left, U) ⊗[k] Γ(X.left, U) →+* Z)
  (hσφ : ∀ f g : Γ(X.left, U), σ (φ (f ⊗ₜ g)) = mulOn X U f ⊗ₜ[k] mulOn X U g)
  (hτφ : ∀ b, τ (φ b) = mulOn X U (Algebra.TensorProduct.lmul' k b))
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (haφ : ∀ l, (a l : Z) = φ (c.diagonalDifference l))

include hσφ hτφ haφ in
/-- At every point of the chart the comparison is surjective up to the scalars, and a scalar whose
image among the operators is zero fixes its kernel. -/
theorem pairConeComparison_germ (hU : IsAffineOpen U) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (i : ℤ) {x : X.left} (hx : x ∈ U) :
    ∃ η : Z, τ η = 0 ∧
    (∀ y, ∃ s ∈ denominatorsAt φ hx, ∃ v, (operatorGermTrans hx τ).app _
        (pairConeComparison M N σ τ hστ a ha i v) = s • y) ∧
      ∀ v, (operatorGermTrans hx τ).app _ (pairConeComparison M N σ τ hστ a ha i v) = 0 →
        ∃ s ∈ denominatorsAt φ hx, s • η • v = s • v := by
  have : Algebra.FiniteType k Γ(X.left, U) := finiteType_sections hU
  have := (inducedResolution (biConstantsHom X)).quasiIso_extendAugmentation_app
    (externalModuleOfPair M N).val
  have : ∀ p, Projective ((moduleStalk (biOperatorSheaf X).obj x).obj
      ((((inducedResolution (biConstantsHom X)).chainComplexFunctor ⋙
        ComplexShape.embeddingDownNat.extendFunctor _).obj
          (externalModuleOfPair M N).val).X p)) :=
    fun p => DerivedTensor.projective_moduleStalk_extendResolution _ _ x p
  obtain ⟨e, he, hidem, hspan⟩ := c.exists_diagonal_idempotent
  let J : Ideal (Γ(X.left, U) ⊗[k] Γ(X.left, U)) := Ideal.span (Set.range c.diagonalDifference)
  have he0 : τ (φ e) = 0 := by
    rw [hτφ]
    exact (congrArg _ (RingHom.mem_ker.1 he)).trans (map_zero _)
  have hσd : ∀ f : Γ(X.left, U), σ (φ (f ⊗ₜ 1 - 1 ⊗ₜ f)) =
      mulOn X U f ⊗ₜ[k] 1 - 1 ⊗ₜ[k] mulOn X U f := fun f => by
    simp only [map_sub, hσφ, map_one]
  refine ⟨φ e, he0, pairingComparison_germ hx σ τ hστ a ha
    ((inducedResolution (biConstantsHom X)).extendAugmentation.app (externalModuleOfPair M N).val)
    (pairSourceMap M N σ) hU c (φ e) (denominatorsAt φ hx)
    ?_ (bijectiveUpTo_pairSourceMap M N σ φ hσφ hU hM hN hx) ?_ he0 ?_ i⟩
  · rintro _ ⟨f, -, rfl⟩ _ ⟨g, -, rfl⟩
    exact (Commute.all _ _).map φ
  · intro j r
    simp only [haφ, CoordinateSystem.diagonalDifference, hσd]
    exact mem_of_coordDifference_mul_mem hU c hx j r
  · intro f
    let m : Γ(X.left, U) ⊗[k] Γ(X.left, U) := f ⊗ₜ 1 - 1 ⊗ₜ f
    have hm : m ∈ KaehlerDifferential.ideal k Γ(X.left, U) := by
      simp [m, RingHom.mem_ker]
    have hmem : e * m - m ∈ J := by
      obtain ⟨q, hq, r, hr, hqr⟩ := Submodule.mem_sup.1 (hspan hm)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [← hqr, show e * (q + b * e) - (q + b * e) = (e - 1) * q + b * (e * e - e) by ring]
      exact add_mem (J.mul_mem_left _ hq) (J.mul_mem_left _ hidem)
    obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    refine ⟨fun l => φ (z l), ?_⟩
    exact RingHom.map_map_mul_sub_eq_sum φ σ c.diagonalDifference z (fun l => (a l : Z)) haφ
      (hσd f) hz

omit [CharZero k] [Smooth X.hom] in
/-- A function invertible at a point acts invertibly on the stalks there. -/
theorem isUnit_ringGerm_mulOn {f : Γ(X.left, U)} {x : X.left} (hx : x ∈ U)
    (hf : x ∈ X.left.basicOpen f) :
    IsUnit (ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U f)) := by
  refine (congrArg IsUnit (DerivedTensor.ringGerm_res (R := (differentialOperatorSheaf X).obj)
    (X.left.basicOpen_le f) hf (mulOn X U f))).mp ?_
  refine IsUnit.map _ ?_
  exact (congrArg IsUnit (restrictOperators_mulOn (X.left.basicOpen_le f) f)).mpr
    ((X.left.toRingedSpace.isUnit_res_basicOpen f).map (mulOn X _))

omit [CharZero k] [Smooth X.hom] in
/-- The germ of a section equal to a scalar times a germ. -/
theorem moduleGerm_eq_of_germ_eq_smul (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    {x : X.left} (hx : x ∈ U) {s : Z} {g : Γ(X.left, U)} (e : τ s = mulOn X U g)
    (t : (operatorSectionsFunctor U τ).obj P) (y : (operatorStalkFunctor hx τ).obj P)
    (h : (operatorGermTrans hx τ).app P t = s • y) :
    moduleGerm P.val U x hx (show sectionsModule X P U from t) =
      ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U g) •
        (show stalkObj P.val x from y) :=
  h.trans (congrArg (fun Q : (differentialOperatorSheaf X).obj.obj (op U) =>
    ringGerm (differentialOperatorSheaf X).obj x U hx Q • (show stalkObj P.val x from y)) e)

omit [CharZero k] [Smooth X.hom] in
/-- A scalar fixed up to another one killed among the operators kills the image. -/
theorem mulOn_smul_eq_zero_of_smul_eq (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    {W : Type u} [AddCommGroup W] [Module Z W] (ψ : W →ₗ[Z] (operatorSectionsFunctor U τ).obj P)
    {s η : Z} {v : W} {g : Γ(X.left, U)} (e : τ s = mulOn X U g) (hη : τ η = 0)
    (hsv : s • η • v = s • v) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U g) •
      (show P.val.obj (op U) from ψ v) = 0 := by
  let t : P.val.obj (op U) := ψ v
  refine (congrArg (fun Q : (differentialOperatorSheaf X).obj.obj (op U) => Q • t)
    e).symm.trans ?_
  refine ((ψ.map_smul s v).symm.trans
    ((congrArg ψ hsv.symm).trans (ψ.map_smul s (η • v)))).trans ?_
  refine (congrArg (s • ·) ((ψ.map_smul η v).trans ?_)).trans (smul_zero _)
  exact (congrArg (fun Q : (differentialOperatorSheaf X).obj.obj (op U) => Q • t) hη).trans
    (zero_smul _ t)

omit [CharZero k] [Smooth X.hom] in
include hτφ in
/-- The image among the operators of a scalar. -/
theorem exists_eq_mulOn_of_mem_denominatorsAt {x : X.left} {hx : x ∈ U} {s : Z}
    (hs : s ∈ denominatorsAt φ hx) :
    ∃ g : Γ(X.left, U), x ∈ X.left.basicOpen g ∧ τ s = mulOn X U g := by
  obtain ⟨f, hf, rfl⟩ := hs
  refine ⟨f * f, by rw [X.left.basicOpen_mul]; exact ⟨hf, hf⟩, ?_⟩
  rw [hτφ, Algebra.TensorProduct.lmul'_apply_tmul]

include hστ ha hσφ hτφ haφ in
/-- Below minus the number of coordinates the cohomology vanishes on the chart. -/
theorem subsingleton_stalk_pairHomology (hU : IsAffineOpen U) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) {i : ℤ} (hi : i < -(n : ℤ)) {x : X.left}
    (hx : x ∈ U) : Subsingleton (stalkObj (pairHomology M N i).val x) := by
  have hz : IsZero ((CochainComplex.scalarCone a
      ((single _ (ComplexShape.up ℤ) 0).obj (pairSource M N σ))).X i) :=
    CochainComplex.isZero_iteratedCone_X n _ _ _ 0
      (fun p hp => isZero_single_obj_X (ComplexShape.up ℤ) 0 _ p hp.ne) i (by omega)
  have hv : IsZero (pairCone M N σ a i) :=
    (exactAt_iff_isZero_homology _ _).1 (ExactAt.of_isZero hz)
  obtain ⟨η, -, hsurj, -⟩ :=
    pairConeComparison_germ M N σ τ hστ a ha φ hσφ hτφ c haφ hU hM hN i hx
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨s, hs, v, hv'⟩ := hsurj y
  obtain ⟨g, hg, e⟩ := exists_eq_mulOn_of_mem_denominatorsAt τ φ hτφ hs
  have hv0 : v = 0 := (ModuleCat.subsingleton_of_isZero hv).elim _ _
  rw [hv0, map_zero, map_zero] at hv'
  have h0 : ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U g) • y = 0 :=
    (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) =>
      ringGerm (differentialOperatorSheaf X).obj x U hx P • y) e).symm.trans hv'.symm
  exact (isUnit_ringGerm_mulOn hx hg).smul_eq_zero.1 h0

omit [CharZero k] [Smooth X.hom] in
/-- The image of a linear map is a localisation to the stalks if the map is one up to its
kernel. -/
theorem isStalkLocalization_range_subtype {P : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {S : Type u} [AddCommGroup S] [Module (differentialOperatorsOn X U) S]
    (Ψ : S →ₗ[differentialOperatorsOn X U] sectionsModule X P U)
    (surj : ∀ (x : X.left) (hx : x ∈ U) (y : stalkObj P.val x), ∃ (v : S) (g : Γ(X.left, U)),
      x ∈ X.left.basicOpen g ∧ moduleGerm P.val U x hx (Ψ v) =
        ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U g) • y)
    (inj : ∀ (x : X.left) (hx : x ∈ U) (v : S), moduleGerm P.val U x hx (Ψ v) = 0 →
      ∃ g : Γ(X.left, U), x ∈ X.left.basicOpen g ∧
        (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U g) •
          (show P.val.obj (op U) from Ψ v) = 0) :
    IsStalkLocalization Ψ.range.subtype where
  surj x hx y :=
    let ⟨v, g, hg, e⟩ := surj x hx y
    ⟨⟨Ψ v, v, rfl⟩, g, hg, e⟩
  inj x hx w hw := by
    obtain ⟨_, v, rfl⟩ := w
    exact (inj x hx v hw).imp fun g hg => ⟨hg.1, Subtype.ext hg.2⟩

omit [CharZero k] [Smooth X.hom] in
include hτφ in
/-- Surjectivity up to the scalars, as surjectivity up to functions. -/
theorem exists_germ_eq_smul (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    {W : Type u} [AddCommGroup W] [Module Z W] (ψ : W →ₗ[Z] (operatorSectionsFunctor U τ).obj P)
    (hgerm : ∀ (x : X.left) (hx : x ∈ U), ∃ η : Z, τ η = 0 ∧
      (∀ y, ∃ s ∈ denominatorsAt φ hx, ∃ v, (operatorGermTrans hx τ).app P (ψ v) = s • y) ∧
        ∀ v, (operatorGermTrans hx τ).app P (ψ v) = 0 →
          ∃ s ∈ denominatorsAt φ hx, s • η • v = s • v)
    (x : X.left) (hx : x ∈ U) (y : stalkObj P.val x) :
    ∃ (v : W) (g : Γ(X.left, U)), x ∈ X.left.basicOpen g ∧
      moduleGerm P.val U x hx (show sectionsModule X P U from ψ v) =
        ringGerm (differentialOperatorSheaf X).obj x U hx (mulOn X U g) • y := by
  obtain ⟨η, -, hsurj, -⟩ := hgerm x hx
  obtain ⟨s, hs, v, hv⟩ := hsurj y
  obtain ⟨g, hg, e⟩ := exists_eq_mulOn_of_mem_denominatorsAt τ φ hτφ hs
  exact ⟨v, g, hg, moduleGerm_eq_of_germ_eq_smul τ P hx e (ψ v) y hv⟩

omit [CharZero k] [Smooth X.hom] in
include hτφ in
/-- A fixed kernel, as a kernel killed by functions after the map. -/
theorem exists_smul_eq_zero_of_germ_eq_zero (P : SheafOfModules.{u} (differentialOperatorSheaf X))
    {W : Type u} [AddCommGroup W] [Module Z W] (ψ : W →ₗ[Z] (operatorSectionsFunctor U τ).obj P)
    (hgerm : ∀ (x : X.left) (hx : x ∈ U), ∃ η : Z, τ η = 0 ∧
      (∀ y, ∃ s ∈ denominatorsAt φ hx, ∃ v, (operatorGermTrans hx τ).app P (ψ v) = s • y) ∧
        ∀ v, (operatorGermTrans hx τ).app P (ψ v) = 0 →
          ∃ s ∈ denominatorsAt φ hx, s • η • v = s • v)
    (x : X.left) (hx : x ∈ U) (v : W)
    (hv : moduleGerm P.val U x hx (show sectionsModule X P U from ψ v) = 0) :
    ∃ g : Γ(X.left, U), x ∈ X.left.basicOpen g ∧
      (show (differentialOperatorSheaf X).obj.obj (op U) from mulOn X U g) •
        (show P.val.obj (op U) from ψ v) = 0 := by
  obtain ⟨η, hη, -, hker⟩ := hgerm x hx
  obtain ⟨s, hs, hsv⟩ := hker v hv
  obtain ⟨g, hg, e⟩ := exists_eq_mulOn_of_mem_denominatorsAt τ φ hτφ hs
  exact ⟨g, hg, mulOn_smul_eq_zero_of_smul_eq τ P ψ e hη hsv⟩

omit [Smooth X.hom] in
include hτφ in
/-- A map from a module of small characteristic variety that on germs is surjective up to the
scalars, with kernel fixed by a scalar killed among the operators, gives a localisation to the
stalks by its image. -/
theorem exists_isStalkLocalization_of_linearMap
    (P : SheafOfModules.{u} (differentialOperatorSheaf X)) (W : ModuleCat.{u} Z)
    (ψ : W →ₗ[Z] (operatorSectionsFunctor U τ).obj P)
    (δ : differentialOperatorsOn X U →+* Z) (hδ : ∀ Q, τ (δ Q) = Q) (hU : IsAffineOpen U)
    (hdim : (differentialFrameOn X hU c).HasCharDimLE
      ((ModuleCat.restrictScalars δ).obj W) n)
    (hgerm : ∀ (x : X.left) (hx : x ∈ U), ∃ η : Z, τ η = 0 ∧
      (∀ y, ∃ s ∈ denominatorsAt φ hx, ∃ v, (operatorGermTrans hx τ).app P (ψ v) = s • y) ∧
        ∀ v, (operatorGermTrans hx τ).app P (ψ v) = 0 →
          ∃ s ∈ denominatorsAt φ hx, s • η • v = s • v) :
    ∃ (W' : ModuleCat.{u} (differentialOperatorsOn X U))
      (Λ : W' →ₗ[differentialOperatorsOn X U] sectionsModule X P U),
      (differentialFrameOn X hU c).HasCharDimLE W' n ∧ IsStalkLocalization Λ := by
  let D := differentialOperatorsOn X U
  let Ψ : (ModuleCat.restrictScalars δ).obj W →ₗ[D] sectionsModule X P U :=
    { toFun := fun v => ψ v
      map_add' := fun v w => map_add ψ v w
      map_smul' := fun Q v => (ψ.map_smul (δ Q) v).trans
        (congrArg (fun R : (differentialOperatorSheaf X).obj.obj (op U) =>
          R • (show sectionsModule X P U from ψ v)) (hδ Q)) }
  refine ⟨ModuleCat.of D Ψ.range, Ψ.range.subtype,
    hdim.of_surjective Ψ.rangeRestrict Ψ.surjective_rangeRestrict,
    isStalkLocalization_range_subtype Ψ (exists_germ_eq_smul τ φ hτφ P ψ hgerm)
      (exists_smul_eq_zero_of_germ_eq_zero τ φ hτφ P ψ hgerm)⟩

include hστ ha hσφ hτφ haφ in
/-- On a chart the cohomology is given by the image of the comparison, over a section `δ` of
`τ`. -/
theorem exists_isStalkLocalization_pairHomology (hU : IsAffineOpen U)
    (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) (i : ℤ)
    (δ : differentialOperatorsOn X U →+* Z) (hδ : ∀ P, τ (δ P) = P)
    (hdim : (differentialFrameOn X hU c).HasCharDimLE
      ((ModuleCat.restrictScalars δ).obj (pairCone M N σ a i)) n) :
    ∃ (W : ModuleCat.{u} (differentialOperatorsOn X U))
      (Λ : W →ₗ[differentialOperatorsOn X U] sectionsModule X (pairHomology M N i) U),
      (differentialFrameOn X hU c).HasCharDimLE W n ∧ IsStalkLocalization Λ :=
  exists_isStalkLocalization_of_linearMap τ φ hτφ c (pairHomology M N i) (pairCone M N σ a i)
    (pairConeComparison M N σ τ hστ a ha i).hom δ hδ hU hdim
    fun _ hx => pairConeComparison_germ M N σ τ hστ a ha φ hσφ hτφ c haφ hU hM hN i hx

end ClassicalLanglands
