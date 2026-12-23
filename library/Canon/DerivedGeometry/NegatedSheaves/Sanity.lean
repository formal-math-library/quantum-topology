import Canon.DerivedGeometry.NegatedSheaves
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleFamily.Sanity
import Canon.DerivedGeometry.DG.PolynomialForms.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.DerivedGeometry.DGModule.NegationHomotopy
import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.Colimits
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.DirectSum
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.TensorSigns
import Canon.Lemmas.DerivedGeometry.RanContractible.BaseChangeSection
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy

/-!
# Tests of negation

Negation of a tuple squares to the identity and its edge is homotopic to itself.  On the ground
ring as a module over itself it is not homotopic to the identity once `2 ≠ 0`: a homotopy would
give a closed function on the interval with the values `-1` and `1` at the ends.  A chain map is
homotopic to negation when it is chain homotopic to minus the identity: over the functions on the
line `x - 1` acts in this way on the skyscraper at the origin.

On the de Rham prestack of the classifying prestack of the signs every complex gives a twisted
sheaf, one that the loops of sign `-1` negate.  Tensor products of an odd number of negated sheaves
are negated, and so are shifts and direct sums; on products of an even number the loops act by the
identity.
-/

noncomputable section

namespace DerivedGeometry.NegatedSheavesSanity

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SemifreeTuple

variable {k : Type u} [CommRing k]

/-- Negation is an involution. -/
theorem negHom_comp_negHom (X : SemifreeTuple k) :
    X.negHom ≫ X.negHom = 𝟙 (show (moduleTuples k).Obj from X) := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun a x => ?_
  change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • -(-(x a).val) = (x a).val
  rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, neg_neg]
  rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
  obtain rfl : b = i := Option.some_injective _ hi
  obtain rfl : c = i' := Option.some_injective _ hi'
  exact lt_asymm hbc h

/-- The ground ring as a tuple of one module over itself. -/
def unitTuple (k : Type u) [CommRing k] : SemifreeTuple k where
  alg := ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
  index := InfinityCat.FinPtd.of 1
  obj _ := SemifreeModule.unit _

/-- The linear map `a ⊗ w ↦ a • w` on forms with ground coefficients. -/
def untensor (n : SimplexCategoryᵒᵖ) :
    CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj n) →ₗ[k]
      ((polynomialForms k).obj n).obj.carrier :=
  TensorProduct.lift (LinearMap.lsmul k _) ∘ₗ
    (GradedTensorProduct.of k (groundAlgebra k).obj.deg
      ((polynomialForms k).obj n).obj.deg).symm.toLinearMap

theorem untensor_tm (n : SimplexCategoryᵒᵖ) (a : k)
    (w : ((polynomialForms k).obj n).obj.carrier) :
    untensor n (CommDGAlgCat.tm (A := groundAlgebra k) (B := (polynomialForms k).obj n) a w) =
      a • w := by
  rw [untensor, LinearMap.comp_apply, CommDGAlgCat.tm, GradedTensorProduct.tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

theorem tensorRight_untensor (n : SimplexCategoryᵒᵖ)
    (c : CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj n)) :
    ((formsIncl (groundAlgebra k)).app n).hom.toAlgHom (untensor n c) = c := by
  induction c using CommDGAlgCat.tensor_induction with
  | h0 => rw [map_zero]; exact map_zero _
  | hadd x y hx hy => rw [map_add]; exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | h i j a b _ _ =>
    rw [untensor_tm]
    change CommDGAlgCat.tm (1 : k) ((a : k) • b) = CommDGAlgCat.tm a b
    rw [CommDGAlgCat.tm_smul, ← CommDGAlgCat.smul_tm]
    exact congrArg (fun z : k => CommDGAlgCat.tm (A := groundAlgebra k) z b) (mul_one (a : k))

theorem untensor_algebraMap (n : SimplexCategoryᵒᵖ) (a : k) :
    untensor n
      (algebraMap k (CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj n)) a) =
      algebraMap k _ a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  change a • untensor n (CommDGAlgCat.tm (1 : k) 1) = _
  rw [untensor_tm, one_smul, Algebra.algebraMap_eq_smul_one]

theorem untensor_d (n : SimplexCategoryᵒᵖ)
    (c : CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj n)) :
    untensor n (((tensorForms (groundAlgebra k)).obj n).obj.d c) =
      ((polynomialForms k).obj n).obj.d (untensor n c) := by
  conv_lhs => rw [← tensorRight_untensor n c, ← ((formsIncl (groundAlgebra k)).app n).hom.map_d]
  change untensor n (CommDGAlgCat.tm (1 : k) _) = _
  rw [untensor_tm, one_smul]

theorem untensor_mem (n : SimplexCategoryᵒᵖ) {m : ℤ}
    {c : CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj n)}
    (hc : c ∈ ((tensorForms (groundAlgebra k)).obj n).obj.deg m) :
    untensor n c ∈ ((polynomialForms k).obj n).obj.deg m := by
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [untensor_tm]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]; exact Submodule.smul_mem _ a hb
    · rw [eq_zero_of_mem_groundDeg k hi ha, zero_smul]; exact zero_mem _

/-- A closed element of degree zero over the interval is constant. -/
theorem eq_algebraMap_of_closed [Algebra ℚ k]
    {c : ((tensorForms (groundAlgebra k)).obj (op ⦋1⦌)).obj.carrier}
    (hc : c ∈ ((tensorForms (groundAlgebra k)).obj (op ⦋1⦌)).obj.deg 0)
    (hd : ((tensorForms (groundAlgebra k)).obj (op ⦋1⦌)).obj.d c = 0) :
    ∃ a : k, c = algebraMap k _ a := by
  rcases PolynomialForm.mem_deg_iff.1 (untensor_mem _ hc) with h | ⟨i, hi, h⟩
  · exact ⟨0, (tensorRight_untensor _ c).symm.trans ((congrArg _ h).trans
      ((map_zero _).trans (map_zero _).symm))⟩
  obtain rfl : i = 0 := by omega
  obtain ⟨p, hp⟩ : ∃ p, algebraMap _ (PolynomialForm k 1) p = untensor (op ⦋1⦌) c := by
    have h' : untensor (op ⦋1⦌) c ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0 := h
    rw [pow_zero] at h'
    exact Submodule.mem_one.1 h'
  have hd' : PolynomialFormsSanity.deRham k (algebraMap _ (PolynomialForm k 1) p) = 0 := by
    rw [hp]
    exact (untensor_d (op ⦋1⦌) c).symm.trans ((congrArg _ hd).trans (map_zero _))
  obtain ⟨a, rfl⟩ := PolynomialFormsSanity.closed_function_constant k p hd'
  refine ⟨a, ?_⟩
  rw [← tensorRight_untensor _ c, ← hp, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  exact AlgHom.commutes _ a

/-- With one position there are no crossings. -/
theorem crossing_fin_one {p : ℕ} (hp : p ≤ 1) {q : ℕ} (α : Fin p → Option (Fin q))
    (S : Finset (Fin p)) (d : Fin p → ℤ) : Koszul.crossing α S d = 0 :=
  Koszul.crossing_eq_zero d (by
    rintro b - c - ⟨hbc, -⟩
    have := b.2; have := c.2
    exact absurd hbc (by simp only [Fin.lt_def]; omega))

/-- With one position the Koszul sign is trivial. -/
theorem sign_smul_fin_one {p : ℕ} (hp : p ≤ 1) {q : ℕ} (α : Fin p → Option (Fin q))
    (S : Finset (Fin p)) (d : Fin p → ℤ) {M : Type*} [AddCommGroup M] (w : M) :
    ((Koszul.crossing α S d).negOnePow : ℤ) • w = w := by
  rw [crossing_fin_one hp, Int.negOnePow_zero, Units.val_one, one_smul]

/-- In a module free on one generator of degree zero the differential is that of the algebra. -/
theorem unit_baseChange_d {A B : DGAlgCat.{u} k} (φ : A ⟶ B)
    (z : PUnit.{u + 1} →₀ B.carrier) :
    (show PUnit.{u + 1} →₀ B.carrier from
      ((SemifreeModule.unit A).baseChange φ).toDGModule.d z) PUnit.unit = B.d (z PUnit.unit) := by
  rw [Finsupp.unique_single z]
  change (SemifreeModule.extendD B
    (fun _ : PUnit.{u + 1} => (0 : PUnit.{u + 1} →₀ A.carrier).mapRange φ.toAlgHom (map_zero _))
    (Finsupp.single PUnit.unit (z default))) PUnit.unit = _
  rw [SemifreeModule.extendD_single]
  simp

/-- Its elements of degree `n` have coefficients of degree `n`. -/
theorem unit_baseChange_mem {A B : DGAlgCat.{u} k} (φ : A ⟶ B) {n : ℤ}
    {z : PUnit.{u + 1} →₀ B.carrier}
    (hz : z ∈ ((SemifreeModule.unit A).baseChange φ).toDGModule.deg n) :
    z PUnit.unit ∈ B.deg n := by
  have h : z PUnit.unit ∈ B.deg (n - 0) := hz PUnit.unit
  rwa [sub_zero] at h

/-- On the ground ring negation is not homotopic to the identity. -/
theorem not_exists_homotopy_negEdge_id [Algebra ℚ k] [Nontrivial k] :
    ¬ ∃ σ : (SimplicialNerve (moduleTuples k).Obj) _⦋2⦌,
      (SimplicialNerve (moduleTuples k).Obj).δ 0 σ =
          (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from unitTuple k))) ∧
        (SimplicialNerve (moduleTuples k).Obj).δ 1 σ = (unitTuple k).negEdge ∧
        (SimplicialNerve (moduleTuples k).Obj).δ 2 σ =
          (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from unitTuple k))) := by
  intro h
  obtain ⟨e, h1, h0⟩ := (CoherentNerve.exists_two_simplex_iff _ _).1 h
  let φ : (unitTuple k).level (op ⦋1⦌) ⟶ (unitTuple k).level (op ⦋1⦌) :=
    e.1.app (op ⦋1⦌) (𝟙 _)
  let x : ∀ n : SimplexCategoryᵒᵖ, ∀ b, (((unitTuple k).level n).obj b).Homog := fun n b =>
    (((unitTuple k).obj b).baseChange ((constIncl (unitTuple k).alg.1).app n).hom).gen PUnit.unit
  let i₀ : Fin 1 := 0
  let z := (φ.maps i₀).toFun (x (op ⦋1⦌))
  let c : CommDGAlgCat.TensorCarrier (groundAlgebra k) ((polynomialForms k).obj (op ⦋1⦌)) :=
    (show PUnit.{u + 1} →₀ _ from z) PUnit.unit
  have hz : z ∈ (((unitTuple k).level (op ⦋1⦌)).obj i₀).deg 0 := by
    have h' := (φ.maps i₀).mem' (x (op ⦋1⦌))
    rwa [Finset.sum_eq_zero fun b _ => (show (x (op ⦋1⦌) b).degree = 0 from rfl)] at h'
  have hdz : (((unitTuple k).level (op ⦋1⦌)).obj i₀).d z = 0 := by
    refine ((φ.maps i₀).d_apply' _).trans (Finset.sum_eq_zero fun b hb => ?_)
    refine smul_eq_zero_of_right _ ?_
    have hb0 : (x (op ⦋1⦌) b).boundary.val = 0 :=
      (Finsupp.unique_ext (α := PUnit.{u + 1})
        ((unit_baseChange_d ((constIncl (groundAlgebra k)).app (op ⦋1⦌)).hom
        (Finsupp.single PUnit.unit 1)).trans
          ((congrArg _ Finsupp.single_eq_same).trans (DGAlgCat.d_unit _))))
    rw [show (x (op ⦋1⦌) b).boundary =
      ⟨(x (op ⦋1⦌) b).boundary.degree, 0, zero_mem _⟩ from DGModule.Homog.ext rfl hb0]
    exact ((φ.maps i₀).inSlot hb (x (op ⦋1⦌)) _).map_zero
  have hc : c ∈ ((tensorForms (groundAlgebra k)).obj (op ⦋1⦌)).obj.deg 0 :=
    unit_baseChange_mem ((constIncl (groundAlgebra k)).app (op ⦋1⦌)).hom hz
  have hdc : ((tensorForms (groundAlgebra k)).obj (op ⦋1⦌)).obj.d c = 0 :=
    (unit_baseChange_d ((constIncl (groundAlgebra k)).app (op ⦋1⦌)).hom z).symm.trans
      (congrArg (fun w : PUnit.{u + 1} →₀ _ => w PUnit.unit) hdz)
  obtain ⟨a, ha⟩ := eq_algebraMap_of_closed hc hdc
  have hn := fun j => congrArg
    (fun F : (unitTuple k).level (op ⦋1⦌) ⟶ (unitTuple k).level (op ⦋0⦌) =>
      (F.maps i₀).toFun (x (op ⦋1⦌)))
    (e.1.naturality (SimplexCategory.δ (j : Fin 2)).op (𝟙 _))
  have he1 : e.1.app (op ⦋0⦌) (𝟙 _ ≫ (SimplexCategory.δ (1 : Fin 2)).op) =
      (unitTuple k).negForms.app (op ⦋0⦌) :=
    congrArg (fun F => (Subtype.val F).app (op ⦋0⦌) (𝟙 _)) h1
  have he0 : e.1.app (op ⦋0⦌) (𝟙 _ ≫ (SimplexCategory.δ (0 : Fin 2)).op) =
      (show (unitTuple k).level (op ⦋0⦌) ⟶ (unitTuple k).level (op ⦋0⦌) from 𝟙 _) :=
    congrArg (fun F => (Subtype.val F).app (op ⦋0⦌) (𝟙 _)) h0
  let χ := fun j : Fin 2 =>
    ((tensorForms (groundAlgebra k)).map (SimplexCategory.δ j).op).hom.toAlgHom
  have hv1 : χ 1 c = -1 := by
    have h' := (congrArg (fun F : (unitTuple k).level (op ⦋0⦌) ⟶ (unitTuple k).level (op ⦋0⦌) =>
      (((unitTuple k).forms.map (SimplexCategory.δ (1 : Fin 2)).op ≫ F).maps i₀).toFun
        (x (op ⦋1⦌))) he1.symm).trans (hn 1)
    change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • -_ =
      (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ at h'
    replace h' := (sign_smul_fin_one le_rfl _ _ _ _).symm.trans
      (h'.trans (sign_smul_fin_one le_rfl _ _ _ _))
    have h'' := congrArg (fun w : PUnit.{u + 1} →₀ _ => w PUnit.unit) h'
    refine h''.symm.trans ((congrArg Neg.neg ?_))
    exact (congrArg (χ 1) Finsupp.single_eq_same).trans (map_one (χ 1))
  have hv0 : χ 0 c = 1 := by
    have h' := (congrArg (fun F : (unitTuple k).level (op ⦋0⦌) ⟶ (unitTuple k).level (op ⦋0⦌) =>
      (((unitTuple k).forms.map (SimplexCategory.δ (0 : Fin 2)).op ≫ F).maps i₀).toFun
        (x (op ⦋1⦌))) he0.symm).trans (hn 0)
    change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
      (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ at h'
    replace h' := (sign_smul_fin_one le_rfl _ _ _ _).symm.trans
      (h'.trans (sign_smul_fin_one le_rfl _ _ _ _))
    have h'' := congrArg (fun w : PUnit.{u + 1} →₀ _ => w PUnit.unit) h'
    exact h''.symm.trans ((congrArg (χ 0) Finsupp.single_eq_same).trans (map_one (χ 0)))
  have hχ : ∀ j, χ j c = algebraMap k _ a := fun j => by rw [ha]; exact AlgHom.commutes (χ j) a
  rw [hχ] at hv0 hv1
  have h2 : algebraMap k (CommDGAlgCat.TensorCarrier (groundAlgebra k)
      ((polynomialForms k).obj (op ⦋0⦌))) (2 : k) = 0 := by
    have h3 : algebraMap k (CommDGAlgCat.TensorCarrier (groundAlgebra k)
      ((polynomialForms k).obj (op ⦋0⦌))) a = -1 := hv1
    have h5 : algebraMap k (CommDGAlgCat.TensorCarrier (groundAlgebra k)
      ((polynomialForms k).obj (op ⦋0⦌))) a = 1 := hv0
    rw [map_ofNat, ← one_add_one_eq_two]
    rw [h5] at h3
    nth_rewrite 2 [h3]
    exact add_neg_cancel _
  have h3 : algebraMap k (PolynomialForm k 0) (2 : k) = algebraMap k (PolynomialForm k 0) 0 :=
    (untensor_algebraMap (op ⦋0⦌) 2).symm.trans
      ((congrArg (untensor (op ⦋0⦌)) h2).trans ((map_zero _).trans (map_zero _).symm))
  have h4 : algebraMap ℚ k 2 = algebraMap ℚ k 0 := by
    rw [map_ofNat, map_zero]
    exact (PolynomialFormsSanity.forms_zero_bijective k).1 h3
  exact two_ne_zero ((algebraMap ℚ k).injective h4)

/-- An edge is homotopic to itself, so negation is homotopic to negation. -/
theorem negEdge_homotopic_self (X : SemifreeTuple k) :
    ∃ σ : (moduleFamily k) _⦋2⦌,
      (moduleFamily k).δ 2 σ = X.negEdge ∧ (moduleFamily k).δ 1 σ = X.negEdge ∧
        (moduleFamily k).δ 0 σ = (moduleFamily k).σ 0 ((moduleFamily k).δ 0 X.negEdge) := by
  refine ⟨(moduleFamily k).σ 1 X.negEdge, ?_, ?_, ?_⟩
  · exact SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) X.negEdge
  · exact SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) X.negEdge
  · exact SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) X.negEdge

/-- With no loops every sheaf is negated. -/
theorem mem_negatedSheaves_empty [Algebra ℚ k] (Y : Prestack k)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (Prestack.negatedSheaves Y ∅).obj (op ⦋0⦌) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun e he => absurd he (Set.notMem_empty e)

/-- More loops cut out fewer sheaves. -/
theorem negatedSheaves_antitone [Algebra ℚ k] (Y : Prestack k)
    {S T : Set ((Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌)} (h : S ⊆ T)
    {F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ (Prestack.negatedSheaves Y T).obj (op ⦋0⦌)) :
    F ∈ (Prestack.negatedSheaves Y S).obj (op ⦋0⦌) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun e he =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hF e (h he)

/-- A constant loop negates no sheaf whose value at the point is the ground ring. -/
theorem not_mem_negatedSheaves_constant [Algebra ℚ k] [Nontrivial k] (Y : Prestack k)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.sectionMap Y F).app _ y =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (show (moduleTuples k).Obj from unitTuple k))) :
    F ∉ (Prestack.negatedSheaves Y {(Prestack.dgPoints Y : SSet.{u + 1}).σ 0 y}).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨σ, -, h2, h1, h0⟩ :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h _ (Set.mem_singleton _)
  have he : (Prestack.dgPoints Y : SSet.{u + 1}).δ 1
      ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 y) = y :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y
  rw [he, hy] at h1 h0
  have hdeg := (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 1)
      (ComposableArrows.mk₀ (show (moduleTuples k).Obj from unitTuple k))).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq _))
  refine not_exists_homotopy_negEdge_id (k := k) ⟨σ, h0.trans hdeg, h1, ?_⟩
  refine h2.trans ?_
  rw [SSet.σ_naturality_apply, hy]
  exact hdeg

section NegationEdge

open MonoidalCategory CartesianMonoidalCategory

/-- A simplicial functor carries a constant simplicial functor to a constant one. -/
theorem ofOrderFunctor_comp_enriched {C D : Type (u + 1)} [Category.{u} C]
    [SimplicialCategory C] [Category.{u} D] [SimplicialCategory D] {J : Type u}
    [LinearOrder J] (x : J ⥤ C) (S : EnrichedFunctor SSet.{u} C D) :
    (CoherentNerve.ofOrderFunctor x).comp SSet S =
      CoherentNerve.ofOrderFunctor (x ⋙ CoherentNerve.underlying S) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d σ
  change (S.map _ _).app d ((CoherentNerve.constMap x i j).app d σ) =
    (CoherentNerve.constMap (x ⋙ CoherentNerve.underlying S) i j).app d σ
  rw [CoherentNerve.constMap_app x i j (SimplicialThickening.Path.le (σ.obj 0)),
    CoherentNerve.constMap_app _ i j (SimplicialThickening.Path.le (σ.obj 0)),
    NatTrans.naturality_apply, Functor.comp_map, CoherentNerve.underlying_map]
  exact congrArg _ ((homEquiv' _ _).apply_symm_apply _).symm

/-- Negation lies over the identity of the algebra. -/
theorem algebra_negEdge (X : SemifreeTuple k) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) X.negEdge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X)) := by
  refine (ofOrderFunctor_comp_enriched
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ X.negHom) _).trans ?_
  have h0 : (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (show (semifreeAlgebras k).Obj from X.alg)) :=
    (ofOrderFunctor_comp_enriched (CoherentNerve.down.{u} 0 ⋙
      ComposableArrows.mk₀ (show (moduleTuples k).Obj from X)) _).trans
        (congrArg CoherentNerve.ofOrderFunctor
      ((Functor.assoc _ _ _).trans (congrArg
        (fun z : ComposableArrows (semifreeAlgebras k).Obj 0 => CoherentNerve.down.{u} 0 ⋙ z)
        (ComposableArrows.ext₀ rfl))))
  refine Eq.trans (congrArg CoherentNerve.ofOrderFunctor
    ((Functor.assoc _ _ _).trans (congrArg
      (fun z : ComposableArrows (semifreeAlgebras k).Obj 1 => CoherentNerve.down.{u} 1 ⋙ z) ?_)))
    (((congrArg ((DGAlgebra k).σ 0) h0).trans
      ((SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 1)
        (ComposableArrows.mk₀ (show (semifreeAlgebras k).Obj from X.alg))).symm.trans
          (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
            (nerve.σ₀_mk₀_eq _)))).symm)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map X.negHom = 𝟙 _
  apply (homEquiv' _ _).injective
  rw [CoherentNerve.underlying_map]
  exact ((homEquiv' _ _).apply_symm_apply _).trans rfl

/-- Negation is homotopic to negation over the algebra of the modules. -/
theorem isNegationEdge_negEdge (X : SemifreeTuple k) :
    Prestack.IsNegationEdge ((moduleFamilyToAlgebra k).app _ (tupleVertex X)) (tupleVertex X)
      X.negEdge := by
  have hd : (moduleFamily k).δ 0 X.negEdge = tupleVertex X :=
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  refine ⟨(moduleFamily k).σ 1 X.negEdge, ?_,
    SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) X.negEdge,
    SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) X.negEdge,
    (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) X.negEdge).trans
      (congrArg _ hd)⟩
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨(SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)), ?_⟩
  rw [SSet.σ_naturality_apply, algebra_negEdge, op_comp, Functor.map_comp]
  rfl

/-- The identity of the ground ring is not homotopic to negation. -/
theorem not_isNegationEdge_id [Algebra ℚ k] [Nontrivial k] (R : (DGAlgebra k) _⦋0⦌) :
    ¬ Prestack.IsNegationEdge R (tupleVertex (unitTuple k))
      ((moduleFamily k).σ 0 (tupleVertex (unitTuple k))) := by
  rintro ⟨σ, -, h2, h1, h0⟩
  have hdeg := (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 1)
      (ComposableArrows.mk₀ (show (moduleTuples k).Obj from unitTuple k))).symm.trans
    (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq _))
  exact not_exists_homotopy_negEdge_id (k := k) ⟨σ, h0.trans hdeg, h1, h2.trans hdeg⟩

end NegationEdge

section Sides

open InfinityCat

/-- Property: the homotopy from an endomorphism to negation may be read on the other side. -/
theorem isNegationEdge_iff_left {v : (DGAlgebra k) _⦋0⦌} [Algebra ℚ k]
    {x : (Mod v : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge x x) :
    Prestack.IsNegationEdge v x.1 e.edge.1 ↔
      ∃ σ : (moduleFamily k) _⦋2⦌, σ ∈ (Mod v).obj _ ∧
        (moduleFamily k).δ 2 σ = (moduleFamily k).σ 0 x.1 ∧
        (moduleFamily k).δ 1 σ = negEdge (x.1.obj ⟨⟨0⟩⟩) ∧ (moduleFamily k).δ 0 σ = e.edge.1 := by
  have := Prestack.quasicategory_mod v
  let N := (moduleScaling v).scaleEdge (SSet.Edge.id x) (SatakeTheory.extendScalars
    fun _ : Fin (SemifreeTuple.index (x.1.obj ⟨⟨0⟩⟩)).card => -1)
  have hN : N.edge.1 = negEdge (x.1.obj ⟨⟨0⟩⟩) := scaleEdge_id_neg_one x rfl
  have h : Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id x) N) ↔
      Nonempty (SSet.Edge.CompStruct (SSet.Edge.id x) e N) := by
    rw [TwoCells.nonempty_compStruct_iff, TwoCells.nonempty_compStruct_iff]
    exact Eq.congr_left (((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans ((congrArg (· ≫ _)
        (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm)
  constructor
  · rintro ⟨σ, hσ, h₂, h₁, h₀⟩
    obtain ⟨c⟩ := h.1 ⟨SSet.Edge.CompStruct.mk ⟨σ, hσ⟩ (Subtype.ext h₂) (Subtype.ext h₀)
      (Subtype.ext (h₁.trans hN.symm))⟩
    exact ⟨c.simplex.1, c.simplex.2, congrArg Subtype.val c.d₂,
      (congrArg Subtype.val c.d₁).trans hN, congrArg Subtype.val c.d₀⟩
  · rintro ⟨σ, hσ, h₂, h₁, h₀⟩
    obtain ⟨c⟩ := h.2 ⟨SSet.Edge.CompStruct.mk ⟨σ, hσ⟩ (Subtype.ext h₂) (Subtype.ext h₀)
      (Subtype.ext (h₁.trans hN.symm))⟩
    exact ⟨c.simplex.1, c.simplex.2, congrArg Subtype.val c.d₂,
      (congrArg Subtype.val c.d₁).trans hN, congrArg Subtype.val c.d₀⟩

/-- An edge that is homotopic to negation of a module starts and ends at the module. -/
theorem δ_of_isNegationEdge {R : (DGAlgebra k) _⦋0⦌} {v : (moduleFamily k) _⦋0⦌}
    {m : (moduleFamily k) _⦋1⦌} (h : Prestack.IsNegationEdge R v m) (i : Fin 2) :
    (moduleFamily k).δ i m = v := by
  obtain ⟨σ, -, h₂, h₁, h₀⟩ := h
  fin_cases i
  · refine (congrArg _ h₂.symm).trans ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (by simp) σ).trans ((congrArg _ h₀).trans ?_))
    exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  · refine (congrArg _ h₂.symm).trans ((SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2))
      (by simp) σ).trans ((congrArg _ h₁).trans ?_))
    have hd : (moduleFamily k).δ 1 (negEdge (tupleOf v)) = tupleVertex (tupleOf v) :=
      (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) 1 _).symm.trans
        (congrArg _ (ComposableArrows.ext₀ rfl))
    exact hd.trans (tupleVertex_tupleOf v)

/-- Property: a loop negates a sheaf at its end exactly when it does so at its start. -/
theorem isNegatedBy_iff_end [Algebra ℚ k] {Y : Prestack k}
    {F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌} :
    Prestack.IsNegatedBy Y F e ↔
      Prestack.IsNegationEdge
        ((Prestack.dgPoints.algebra Y).app _ ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 e))
        ((Prestack.sectionMap Y F).app _ ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 e))
        ((Prestack.sectionMap Y F).app _ e) := by
  let m := (Prestack.sectionMap Y F).app _ e
  have hs : ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌, (Prestack.dgPoints.algebra Y).app _ y =
      (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y F).app _ y) := fun y =>
    (congrArg (fun f : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k => f.app _ y)
      (Prestack.sectionMap_comp_toAlgebra F)).symm
  have hm : ∀ i : Fin 2, (Prestack.sectionMap Y F).app _
      ((Prestack.dgPoints Y : SSet.{u + 1}).δ i e) = (moduleFamily k).δ i m := fun i =>
    SSet.δ_naturality_apply _ i e
  rw [Prestack.IsNegatedBy, hs, hs, hm, hm]
  exact ⟨fun h => by rwa [δ_of_isNegationEdge h 0, ← δ_of_isNegationEdge h 1],
    fun h => by rwa [δ_of_isNegationEdge h 1, ← δ_of_isNegationEdge h 0]⟩

end Sides

section ChainMaps

open DGModule InfinityCat ModuleFamilySanity

variable [Algebra ℚ k]

/-- Property: over an algebra `R` a chain endomorphism `f` of a module is homotopic to negation
exactly when some map `h` of degree one has `d h + h d = f + 1`. -/
theorem isNegationEdge_chainMapEdge_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P : SemifreeModule R.1.obj} (f : homCycles P.toDGModule P.toDGModule 0) :
    Prestack.IsNegationEdge (algebraVertex R) (moduleObject R P).1.1
        (chainMapEdge (R := R) f).edge.1.1 ↔
      ∃ h ∈ gradedHom P.toDGModule P.toDGModule 1,
        ∀ x, P.toDGModule.d (h x) + h (P.toDGModule.d x) = f.1 x + x := by
  refine (DerivedGeometry.isNegationEdge_chainMapEdge_iff f).trans ?_
  refine exists_congr fun h => and_congr_right fun _ => DFunLike.ext_iff.trans
    (forall_congr' fun x => ?_)
  rw [homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, sub_neg_eq_add]
  rfl

/-- Property: whether an endomorphism of modules over an algebra is homotopic to negation depends on
its homotopy class alone. -/
theorem isNegationEdge_congr {v : (DGAlgebra k) _⦋0⦌} {x : (Mod v : SSet.{u + 1}) _⦋0⦌}
    {e e' : SSet.Edge x x} (h : SSet.Edge.CompStruct e (SSet.Edge.id x) e') :
    Prestack.IsNegationEdge v x.1 e.edge.1 ↔ Prestack.IsNegationEdge v x.1 e'.edge.1 := by
  have := Prestack.quasicategory_mod v
  have he := (Category.comp_id _).symm.trans (((congrArg (_ ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id _)).symm).trans
      ((TwoCells.nonempty_compStruct_iff e (SSet.Edge.id x) e').1 ⟨h⟩))
  rw [isNegationEdge_iff_scalarMap, isNegationEdge_iff_scalarMap, he]

/-- Example: over the functions on the line a polynomial acts on the skyscraper at the origin by
negation exactly when its value at the origin is minus one. -/
theorem isNegationEdge_originScalar_iff (p : Line) :
    Prestack.IsNegationEdge (algebraVertex (polynomialDGAlgebra ℚ 1))
        (moduleObject (polynomialDGAlgebra ℚ 1) originResolution).1.1
        (chainMapEdge (R := polynomialDGAlgebra ℚ 1) (originScalar p)).edge.1.1 ↔
      coord ∣ p + 1 := by
  refine (isNegationEdge_iff_homMk _).trans (homMk_chainMapEdge_eq_iff.trans (Iff.trans ?_
    (homMk_chainMapEdge_eq_iff.symm.trans (hoMap_originScalar_eq_zero_iff (p + 1)))))
  have h : originScalar p - negIdCycle originResolution = originScalar (p + 1) :=
    Subtype.ext (AddMonoidHom.ext fun x : Fin 2 →₀ Line =>
      (sub_neg_eq_add (p • x) x).trans ((add_smul p 1 x).trans (by rw [one_smul])).symm)
  rw [← sub_eq_zero, ← h]
  exact Iff.rfl

/-- Example: the polynomial `x - 1` acts on the skyscraper at the origin by negation up to a
homotopy, but not by negation itself. -/
theorem exists_isNegationEdge_ne_negEdge :
    ∃ (v : (moduleFamily ℚ) _⦋0⦌) (m : (moduleFamily ℚ) _⦋1⦌),
      Prestack.IsNegationEdge (algebraVertex (polynomialDGAlgebra ℚ 1)) v m ∧
        m ≠ SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩) := by
  refine ⟨_, _, (isNegationEdge_originScalar_iff (coord - 1)).2 (by rw [sub_add_cancel]),
    fun h => ?_⟩
  have hc : originScalar (coord - 1) = negIdCycle originResolution :=
    chainMapEdge_injective (R := polynomialDGAlgebra ℚ 1) (Subtype.ext (Subtype.ext
      (h.trans (negEdge_eq_chainMapEdge _ originResolution))))
  let x : Fin 2 →₀ Line := Finsupp.single 0 1
  have hx : (coord - 1) • x = -x := congrArg (fun f => f.1 x) hc
  have h0 : coord - 1 = -1 := by simpa [x] using congrArg (fun y => y (0 : Fin 2)) hx
  exact MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 1) (sub_eq_neg_self.1 h0)

end ChainMaps

section SignTwist

open MonoidalCategory CartesianMonoidalCategory RanContractible

/-- The constant group of signs. -/
abbrev signs (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of (ULift.{u} ℤˣ))

/-- The classifying prestack of the group of signs. -/
abbrev signPrestack (k : Type u) [CommRing k] : ClassicalPrestack k :=
  ClassicalPrestack.classifying (signs k)

/-- The sign of a morphism of points. -/
def sign {a b : (signPrestack k).obj} (f : a ⟶ b) : ℤ :=
  ((show ActedFunctor.QuotientPoint.Hom a b from f).elem.down : ℤˣ)

theorem sign_id (a : (signPrestack k).obj) : sign (𝟙 a) = 1 := rfl

theorem sign_comp {a b c : (signPrestack k).obj} (f : a ⟶ b) (g : b ⟶ c) :
    sign (f ≫ g) = sign f * sign g :=
  (congrArg Units.val (mul_comm _ _)).trans (Units.val_mul _ _)

variable (V : SemifreeModule (groundAlgebra k).obj)
  {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}

/-- A map of algebras at one level with a sign, as a map of base changes. -/
def signedLevelHom (s : ℤ) {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    (coefficientTuple V R).level n ⟶ (coefficientTuple V S).level n' where
  algHom := σ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear σ.hom ((coefficientTuple V R).level n).obj a
    (ModuleTuple.fibre_id a) (((coefficientTuple V S).level n').obj a) (s • levelPush V σ)
    (fun {m u} h => zsmul_mem
      (show levelPush V σ u ∈ (((coefficientTuple V S).level n').obj a).deg m from
        fun i => σ.hom.map_mem (h i)) s)
    (fun r v => (congrArg (s • ·) (SemifreeModule.toBaseChange_smul _ σ.hom r v)).trans
      ((smulAddHom ((tensorForms S.1).obj n').obj.carrier
        ((coefficients V S.1).baseChange ((constIncl S.1).app n').hom).toDGModule.carrier
          (σ.hom.toAlgHom r)).map_zsmul s (levelPush V σ v)).symm)
    (fun v => (congrArg (s • ·) (levelPush_d V σ v)).trans
      (map_zsmul (((coefficientTuple V S).level n').obj a).d s (levelPush V σ v)).symm)

/-- The simplices of maps of base changes given by those of algebras, with a sign. -/
def signedPart (s : ℤ) (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    sHom (tensorForms R.1) (tensorForms S.1) ⟶
      sHom (coefficientTuple V R).forms (coefficientTuple V S).forms where
  app d := ↾fun G =>
    { app := fun n θ => signedLevelHom V s (G.app n θ)
      naturality := fun {n n'} f θ => by
        refine ModuleTuple.Hom.ext (G.naturality f θ) rfl fun a x => ?_
        change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
          (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
        refine congrArg₂ (fun (t : ℤ) w => t • w) rfl ?_
        refine Eq.trans ?_ (map_zsmul (SemifreeModule.baseChangeMap ((coefficientTuple V S).obj a)
          _ _ ((tensorForms S.1).map f).hom) s _).symm
        refine congrArg (fun w : ((coefficientTuple V S).level n').obj a |>.carrier => s • w)
          (Finsupp.ext fun i => ?_)
        exact congrArg (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' =>
          g.hom.toAlgHom ((show V.basis →₀ _ from (x a).val) i)) (G.naturality f θ) }
  naturality _ _ _ := rfl

/-- The part on maps under the forms. -/
def signedMaps (s : ℤ) (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    sHom (C := (semifreeAlgebras k).Obj) R S ⟶
      sHom (C := (moduleTuples k).Obj) (coefficientTuple V R) (coefficientTuple V S) :=
  SSet.Subcomplex.lift ((mapsUnderForms _ _).ι ≫ signedPart V s R S) (by
    rintro d _ ⟨⟨G, hG⟩, rfl⟩
    exact hG)

theorem signedMaps_comp (s t : ℤ) (R S T : (semifreeAlgebras k).Obj) {d : SimplexCategoryᵒᵖ}
    (x : (sHom R S).obj d) (y : (sHom S T).obj d) :
    (signedMaps V (s * t) R T).app d ((sHomComp R S T).app d (x, y)) =
      (sHomComp (C := (moduleTuples k).Obj) _ _ _).app d
        ((signedMaps V s R S).app d x, (signedMaps V t S T).app d y) := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))
  refine ModuleTuple.Hom.ext rfl (Category.comp_id (𝟙 _)).symm fun a x => ?_
  refine Eq.symm ?_
  change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ = _
  rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · change t • levelPush V _ (s • levelPush V _ _) = (s * t) • levelPush V _ _
    rw [map_zsmul, smul_smul, mul_comm t s]
    exact congrArg ((s * t) • ·) (Finsupp.ext fun i => rfl)
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

theorem signedMaps_id (R : (semifreeAlgebras k).Obj) :
    eId SSet R ≫ signedMaps V 1 R R =
      eId SSet (show (moduleTuples k).Obj from coefficientTuple V R) := by
  ext d ⟨⟩
  refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))
  refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
  change (1 : ℤ) • levelPush V _ _ = _
  rw [one_smul]
  exact Finsupp.ext fun i => rfl

variable {n : ℕ}

/-- The sign along two places of a chain of points. -/
def placeSign (g : ComposableArrows (signPrestack k).obj n)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) : ℤ :=
  if h : i.as.down ≤ j.as.down then sign (g.map (homOfLE h)) else 1

/-- A chain of points twists a simplex of algebras into one of modules. -/
def twist (g : ComposableArrows (signPrestack k).obj n)
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (semifreeAlgebras k).Obj) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj where
  obj i := coefficientTuple V (T.obj i)
  map i j := T.map i j ≫ signedMaps V (placeSign g i j) (T.obj i) (T.obj j)
  map_id i := by
    have h : placeSign g i i = 1 := by
      rw [placeSign, dif_pos le_rfl]
      exact (congrArg sign (g.map_id _)).trans (sign_id _)
    rw [← Category.assoc, T.map_id, h]
    exact signedMaps_id V (T.obj i)
  map_comp i j l := by
    ext d ⟨x, y⟩
    have hij : i.as.down ≤ j.as.down := (SimplicialThickening.Path.le (x.obj 0) :)
    have hjl : j.as.down ≤ l.as.down := (SimplicialThickening.Path.le (y.obj 0) :)
    have h : placeSign g i l = placeSign g i j * placeSign g j l := by
      rw [placeSign, placeSign, placeSign, dif_pos hij, dif_pos hjl, dif_pos (hij.trans hjl),
        ← sign_comp, ← g.map_comp]
      rfl
    have hT : (T.map i l).app d ((eComp SSet i j l).app d (x, y)) =
        (sHomComp (T.obj i) (T.obj j) (T.obj l)).app d
          ((T.map i j).app d x, (T.map j l).app d y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp i j l) d)
        ((x, y) : ((sHom i j ⊗ sHom j l : SSet.{u})).obj d)
    change (signedMaps V (placeSign g i l) _ _).app d
      ((T.map i l).app d ((eComp SSet i j l).app d (x, y))) = _
    rw [h]
    exact (congrArg ((signedMaps V _ _ _).app d) hT).trans
      (signedMaps_comp V _ _ _ _ _ ((T.map i j).app d x) ((T.map j l).app d y))

/-- The twist, natural in the simplices. -/
def twistMap : nerve (signPrestack k).obj ⊗ DGAlgebra k ⟶ moduleFamily k where
  app d := ↾fun p => twist V p.1 p.2
  naturality d d' f := by
    ext ⟨g, T⟩
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    ext l x
    have hij : i.as.down ≤ j.as.down := (SimplicialThickening.Path.le (x.obj 0) :)
    have h : placeSign (g := ((nerve (signPrestack k).obj).map f g)) i j =
        placeSign (g := g) ⟨⟨f.unop.toOrderHom i.as.down⟩⟩ ⟨⟨f.unop.toOrderHom j.as.down⟩⟩ := by
      unfold placeSign
      rw [dif_pos hij, dif_pos (f.unop.toOrderHom.monotone hij)]
      rfl
    exact congrArg (fun s : ℤ => (signedMaps V s _ _).app l ((T.map _ _).app l
      (((SimplicialThickening.functor f.unop.toOrderHom.uliftMap).map i j).app l x))) h

/-- The twist lies over the algebras. -/
theorem twistMap_algebra : twistMap V ≫ moduleFamilyToAlgebra k = snd _ _ := by
  ext d ⟨g, T⟩
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l x
  rfl

/-- The twist lands in the tuples of length one. -/
theorem twistMap_toNFin :
    twistMap V ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  ext d ⟨g, T⟩
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  rfl


open RanContractible in
/-- A map of algebras with a sign, as a map of base changes. -/
def signedHom (s : ℤ) {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S) :
    (show (moduleTuples k).Obj from coefficientTuple V R) ⟶
      (show (moduleTuples k).Obj from coefficientTuple V S) :=
  (homEquiv' _ _).symm ((signedMaps V s R S).app _ (homEquiv' R S φ))

theorem sign_eq_one_or {a b : (signPrestack k).obj} (f : a ⟶ b) : sign f = 1 ∨ sign f = -1 :=
  (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)

theorem signedHom_one {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S) :
    signedHom V 1 φ = (CoherentNerve.underlying (baseChangeFunctor V)).map φ := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  rw [underlying_baseChangeFunctor_app]
  refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
  change (1 : ℤ) • levelPush V _ _ = levelPush V _ _
  exact one_smul _ _

theorem signedHom_neg_one {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S) :
    signedHom V (-1) φ = (CoherentNerve.underlying (baseChangeFunctor V)).map φ ≫
      SemifreeTuple.negHom (coefficientTuple V S) := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  change _ = ((CoherentNerve.underlying (baseChangeFunctor V)).map φ).1.app n ≫
    (SemifreeTuple.negHom (coefficientTuple V S)).1.app n
  rw [underlying_baseChangeFunctor_app]
  refine ModuleTuple.Hom.ext (Category.comp_id _).symm (Category.comp_id _).symm fun a x => ?_
  refine Eq.symm ?_
  change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ = _
  rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · exact (neg_one_zsmul (levelPush V (φ.1.app n) (x a).val)).symm
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

theorem underlying_negHom (X : SemifreeTuple k) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map X.negHom = 𝟙 _ := by
  apply (homEquiv' _ _).injective
  rw [CoherentNerve.underlying_map]
  exact ((homEquiv' _ _).apply_symm_apply _).trans rfl

section
open CoherentNerve

/-- Following a strictly coCartesian morphism by an involution over identities keeps it so. -/
theorem isStrictlyCoCartesianPair_comp {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D] {F : Type (u + 1)} [Category.{0} F]
    (G : EnrichedFunctor SSet.{u} C D) (H : C ⥤ F) {X Y : C} (e : X ⟶ Y)
    (he : IsStrictlyCoCartesianPair.{u, u + 1} G H e) (f : Y ⟶ Y) (hf : f ≫ f = 𝟙 Y)
    (hG : (underlying G).map f = 𝟙 _) (hH : H.map f = 𝟙 _) :
    IsStrictlyCoCartesianPair.{u, u + 1} G H (e ≫ f) := by
  intro Z d x g β hx hxβ
  have hff : ∀ y : (sHom Y Z).obj d,
      sComp (constSimplex f d) (sComp (constSimplex f d) y) = y := fun y => by
    rw [← sComp_assoc, sComp_constSimplex, hf, constSimplex_id, sId_comp]
  have hGf : ∀ y : (sHom Y Z).obj d,
      (G.map Y Z).app d (sComp (constSimplex f d) y) = (G.map Y Z).app d y := fun y => by
    rw [map_app_sComp, map_app_constSimplex, hG, constSimplex_id]
    exact sId_comp _
  have hHf : ∀ y : (sHom Y Z).obj d,
      vertexValue.{u, u + 1} H (sComp (constSimplex f d) y) =
        vertexValue.{u, u + 1} H y := fun y => by
    rw [vertexValue_sComp.{u, u + 1}, vertexValue_constSimplex.{u, u + 1}, hH, Category.id_comp]
  have hef : ∀ y : (sHom Y Z).obj d,
      sComp (constSimplex (e ≫ f) d) y =
        sComp (constSimplex e d) (sComp (constSimplex f d) y) := fun y => by
    rw [← sComp_assoc, sComp_constSimplex]
  rw [Functor.map_comp, hG, Category.comp_id] at hx
  rw [Functor.map_comp, hH, Category.comp_id] at hxβ
  obtain ⟨y, ⟨⟨hyG, hyH⟩, hyx⟩, huniq⟩ := he Z d x g β hx hxβ
  refine ⟨sComp (constSimplex f d) y, ⟨⟨(hGf y).trans hyG, (hHf y).trans hyH⟩, ?_⟩,
    fun y' hy' => ?_⟩
  · rw [hef, hff]; exact hyx
  · rw [← huniq _ ⟨⟨(hGf y').trans hy'.1.1, (hHf y').trans hy'.1.2⟩,
      (hef y').symm.trans hy'.2⟩, hff]

end

theorem isStrictlyCoCartesianPair_signedHom {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (signedHom V s φ) := by
  rcases hs with rfl | rfl
  · exact signedHom_one V φ ▸ isStrictlyCoCartesianPair_baseChangeFunctor V φ
  · rw [signedHom_neg_one]
    exact isStrictlyCoCartesianPair_comp _ _ _ (isStrictlyCoCartesianPair_baseChangeFunctor V φ)
      _ (negHom_comp_negHom _) (underlying_negHom _) rfl

/-- The twist of an edge is the map of algebras with the sign of the edge of points. -/
theorem twistMap_edge (g : ComposableArrows (signPrestack k).obj 1)
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj) :
    (twistMap V).app (op ⦋1⦌) (g, T) =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (signedHom V (placeSign g ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
          ((CoherentNerve.underlying T).map
            (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
              (Fin.zero_le (1 : Fin 2)))))) := by
  have hmap : (CoherentNerve.underlying (twist V g T)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      signedHom V (placeSign g ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ((CoherentNerve.underlying T).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) := by
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    unfold signedHom
    exact (congrArg (fun z => (homEquiv' _ _).symm ((signedMaps V _ _ _).app _ z))
      (Equiv.apply_symm_apply _ _)).symm
  rw [← hmap]
  exact CoherentNerve.eq_ofOrderFunctor_mk₁ (twist V g T)

/-- The twist sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_twistMap [Algebra ℚ k]
    (e : (nerve (signPrestack k).obj ⊗ DGAlgebra k : SSet.{u + 1}) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((twistMap V).app _ e) := by
  obtain ⟨g, T⟩ := e
  have hs : placeSign g ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = 1 ∨ placeSign g ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = -1 := by
    unfold placeSign
    split
    · exact sign_eq_one_or _
    · exact Or.inl rfl
  refine Eq.mpr (congrArg (InfinityCat.IsCoCartesianEdge (moduleFamilyProj k))
    (twistMap_edge V g T)) ?_
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_signedHom V _ hs)

/-- With sign `-1` over the identity of an algebra the twist is negation. -/
theorem twistMap_eq_negEdge (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (g : ComposableArrows (signPrestack k).obj 1) (hg : placeSign g ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = -1) :
    (twistMap V).app (op ⦋1⦌) (g, (DGAlgebra k).σ 0 (algebraVertex R)) =
      SemifreeTuple.negEdge (coefficientTuple V R) := by
  have hT : (DGAlgebra k).σ 0 (algebraVertex R) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from R))) :=
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 1)
      (nerveEquiv.symm (show (semifreeAlgebras k).Obj from R))).symm.trans
        (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
          (nerve.σ₀_mk₀_eq _))
  rw [hT]
  refine (twistMap_edge V g (CoherentNerve.ofOrderFunctor
    (CoherentNerve.down.{u} 1 ⋙
      ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from R))))).trans ?_
  refine congrArg (fun f => (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f)) ?_
  rw [hg, signedHom_neg_one, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
  exact (congrArg (· ≫ SemifreeTuple.negHom (coefficientTuple V R))
    ((CoherentNerve.underlying (RanContractible.baseChangeFunctor V)).map_id _)).trans
      (Category.id_comp _)

/-- The sheaf on the de Rham prestack of the classifying prestack of signs given by the twist of a
complex. -/
def twistedComplex :
    (Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}) ⟶ moduleFamily k :=
  lift ((Prestack.dgPoints _).ι ≫ fst _ _ ≫ SSet.Subcomplex.ι _ ≫ fst _ _)
    (Prestack.dgPoints.algebra _) ≫ twistMap V

/-- The twisted structure sheaf. -/
def twistSection :
    (Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}) ⟶ moduleFamily k :=
  twistedComplex (SemifreeModule.unit (groundAlgebra k).obj)

/-- A loop of sign `-1` over the identity of an algebra. -/
def IsSignLoop (e : (Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}) _⦋1⦌) : Prop :=
  placeSign (k := k) (show ComposableArrows (signPrestack k).obj 1 from e.1.1.1.1)
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = -1 ∧
    ∃ R, (Prestack.dgPoints.algebra _).app _ e = (DGAlgebra k).σ 0 (algebraVertex R)

/-- Every semifree algebra has a loop of sign `-1` over it. -/
theorem exists_isSignLoop (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    ∃ e : (Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}) _⦋1⦌,
      IsSignLoop e ∧
        (Prestack.dgPoints.algebra _).app _ e = (DGAlgebra k).σ 0 (algebraVertex R) := by
  let a := algebraVertex R
  let α := (toAnimated k).app _ a
  let A : ComposableArrows (CommAlgCat.{u} k) 0 :=
    (animatedAlgebras.reducedPiZero k).app _ α
  let b : (signPrestack k).obj := ⟨A.obj 0, PUnit.unit⟩
  let f : b ⟶ b := ⟨𝟙 _, ⟨-1⟩, rfl⟩
  have h1 : (signPrestack k).pointsProjection.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (animatedAlgebras.reducedPiZero k).app _ ((animatedAlgebras k : SSet.{u + 1}).σ 0 α) := by
    rw [SSet.σ_naturality_apply]
    refine Eq.trans ?_ ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
      (ComposableArrows.ext₀ rfl : A = ComposableArrows.mk₀ (A.obj 0))).trans
        (nerve.σ₀_mk₀_eq _)).symm
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨⟨(⟨(ComposableArrows.mk₁ f, (animatedAlgebras k : SSet.{u + 1}).σ 0 α), h1⟩,
    (DGAlgebra k).σ 0 a), ?_⟩, ⟨?_, R, rfl⟩, rfl⟩
  · exact (SSet.σ_naturality_apply (toAnimated k) (0 : Fin 1) a).symm
  · exact (dif_pos (Fin.zero_le (1 : Fin 2))).trans rfl

/-- Example: every complex `V` of modules over `k` gives a twisted sheaf. The loops of sign `-1`
negate it, and its value at a point over an algebra `R` is the base change of `V` to `R`. -/
theorem exists_negated_coefficients [Algebra ℚ k] :
    ∃ F : (Prestack.QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (Prestack.negatedSheaves (signPrestack k).deRham {e | IsSignLoop e}).obj (op ⦋0⦌) ∧
        ∀ y R, (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
          ((Prestack.sectionMap _ F).app _ y).obj ⟨⟨0⟩⟩ =
            RanContractible.coefficientTuple V R := by
  have halg : twistedComplex V ≫ moduleFamilyToAlgebra k =
      Prestack.dgPoints.algebra (signPrestack k).deRham := by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (twistMap_algebra _)).trans (lift_snd _ _))
  have hfin : twistedComplex V ≫ moduleFamilyToNFin k =
      SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (twistMap_toNFin _)).trans (SSet.comp_const _ _))
  let x : (Prestack.QCohTensor (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(InfinityCat.homVertexEquiv _ _ (twistedComplex V), InfinityCat.NFin.pt.{u + 1} 1),
      (QCohSanity.vertex_mem_iff _ _ _).2 ⟨halg, hfin, fun e => isCoCartesianEdge_twistMap _ _⟩⟩
  let F : (Prestack.QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (QCohSanity.mem_QCoh_iff _ x).2 rfl⟩
  have hF : Prestack.sectionMap _ F = twistedComplex V :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  refine ⟨F, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_, fun y R hy => ?_⟩
  swap
  · rw [hF]
    exact congrArg (fun T : (DGAlgebra k) _⦋0⦌ =>
      RanContractible.coefficientTuple V (T.obj ⟨⟨0⟩⟩)) hy
  rintro e ⟨hs, R, hR⟩
  let X := RanContractible.coefficientTuple V R
  have he : (twistedComplex V).app _ e = X.negEdge :=
    (congrArg (fun T => (twistMap V).app (op ⦋1⦌)
      (e.1.1.1.1, T)) hR).trans (twistMap_eq_negEdge _ R _ hs)
  have hd : ∀ i : Fin 2, (moduleFamily k).δ i X.negEdge = tupleVertex X := fun i =>
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) i _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ (by fin_cases i <;> rfl)))
  have hy : (twistedComplex V).app _
      ((Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}).δ 1 e) = tupleVertex X :=
    (SSet.δ_naturality_apply _ (1 : Fin 2) e).trans ((congrArg _ he).trans (hd 1))
  have h0 : (moduleFamily k).δ 0 ((moduleFamily k).σ 1 X.negEdge) =
      (moduleFamily k).σ 0 (tupleVertex X) :=
    (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) X.negEdge).trans
      (congrArg _ (hd 0))
  unfold Prestack.IsNegatedBy
  simp only [hF, hy]
  refine ⟨(moduleFamily k).σ 1 X.negEdge, ?_,
    (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) X.negEdge).trans he.symm,
    SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) X.negEdge, h0⟩
  have h : (moduleFamilyToAlgebra k).app _ X.negEdge =
      (DGAlgebra k).σ 0 ((Prestack.dgPoints.algebra (signPrestack k).deRham).app _
        ((Prestack.dgPoints (signPrestack k).deRham : SSet.{u + 1}).δ 1 e)) := by
    rw [← he, ← NatTrans.comp_app_apply, halg, SSet.δ_naturality_apply, hR]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) (algebraVertex R)).symm
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨(SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)), ?_⟩
  rw [SSet.σ_naturality_apply, h, op_comp, Functor.map_comp]
  rfl

/-- Example: the twisted structure sheaf is negated by the loops of sign `-1`, and its value at a
point is free of rank one over the algebra of that point. -/
theorem exists_negated_free_of_rank_one [Algebra ℚ k] :
    ∃ F : (Prestack.QCoh (signPrestack k).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (Prestack.negatedSheaves (signPrestack k).deRham {e | IsSignLoop e}).obj (op ⦋0⦌) ∧
        ∀ y R, (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
          ((Prestack.sectionMap _ F).app _ y).obj ⟨⟨0⟩⟩ =
            RanContractible.coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) R :=
  exists_negated_coefficients _

end SignTwist

section Tensor

open InfinityCat MonoidalCategory Prestack LoopScalars

variable [Algebra ℚ k] {Y : Prestack k} {loops : Set ((dgPoints Y : SSet.{u + 1}) _⦋1⦌)}
  (hl : ∀ e ∈ loops, IsLoop e) {A B : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

include hl in
/-- Property: a tensor product of an odd number of negated sheaves is negated. -/
theorem tensor_mem_negatedSheaves {n : ℕ} (hn : Odd n) {F : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) (fun i => (F i).1) B.1)
    (hF : ∀ i, F i ∈ (negatedSheaves Y loops).obj (op ⦋0⦌)) :
    B ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_
  have hF' := fun i => (vertex_mem_fullSubcomplex_iff _).1 (hF i) e he
  obtain ⟨v, y, l, rfl⟩ := (hF' ⟨0, hn.pos⟩).exists_edge (hl e he).1
  refine (isNegatedBy_iff_scalarMap v B l).2 ((loopClass_tensor v h l (fun _ => -1) fun i =>
    (isNegatedBy_iff_scalarMap v (F i) l).1 (hF' i)).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow]

/-- Property: a loop acts by the identity on a tensor product of an even number of sheaves that it
negates. -/
theorem loopClass_tensor_eq_id {v : (DGAlgebra k) _⦋0⦌} {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y y) {n : ℕ} (hn : Even n) {F : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) (fun i => (F i).1) B.1)
    (hF : ∀ i, F i ∈ (negatedSheaves Y {e.edge.1}).obj (op ⦋0⦌)) : loopClass v B e = 𝟙 _ := by
  refine (loopClass_tensor v h e (fun _ => -1) fun i => (isNegatedBy_iff_scalarMap v (F i) e).1
    ((vertex_mem_fullSubcomplex_iff _).1 (hF i) _ (Set.mem_singleton _))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow]
  exact (moduleScaling v).scalarMap_one _

include hl in
/-- Property: the tensor product of a negated sheaf with a free one is negated. With one generator
it is a shift of the sheaf. -/
theorem tensor_free_mem_negatedSheaves {ι : Type u} {deg : ι → ℤ}
    (h : IsTensorOf (qcohProj Y) ![A.1, (freeFamilySheaf deg Y).1] B.1)
    (hA : A ∈ (negatedSheaves Y loops).obj (op ⦋0⦌)) :
    B ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => IsNegatedBy.tensor h (hl e he).1
    ((vertex_mem_fullSubcomplex_iff _).1 hA e he) (z := (freeSection deg).app _
      ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e))) ?_
  have hs : sectionMap Y (freeFamilySheaf deg Y) = dgPoints.algebra Y ≫ freeSection deg :=
    (homVertexEquiv _ _).symm_apply_apply _
  rw [hs]
  exact (congrArg _ (hl e he).2).trans (SSet.σ_naturality_apply (freeSection deg) 0 _)

include hl in
/-- Property: the sheaves on the base of a gerbe act on the twisted sheaves. For a map of prestacks
that makes the loops constant, the tensor product of a negated sheaf with a pulled back one is
negated. -/
theorem tensor_pullback_mem_negatedSheaves {X : Prestack k} (f : Y ⟶ X)
    (hf : ∀ e ∈ loops, ∃ z, (dgPointsMap f).app _ e = (dgPoints X : SSet.{u + 1}).σ 0 z)
    {G : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) ![A.1, ((underlyingPullback f).app _ G).1] B.1)
    (hA : A ∈ (negatedSheaves Y loops).obj (op ⦋0⦌)) :
    B ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_
  obtain ⟨z, hz⟩ := hf e he
  refine IsNegatedBy.tensor h (hl e he).1 ((vertex_mem_fullSubcomplex_iff _).1 hA e he)
    (z := (sectionMap X G).app _ z) ?_
  have hs : sectionMap Y ((underlyingPullback f).app _ G) = dgPointsMap f ≫ sectionMap X G := by
    unfold sectionMap
    rfl
  rw [hs]
  exact (congrArg _ hz).trans (SSet.σ_naturality_apply (sectionMap X G) 0 z)

/-- Property: a pulled back sheaf is negated by loops exactly when the sheaf is negated by their
images. -/
theorem pullback_mem_negatedSheaves_iff {X : Prestack k} (f : Y ⟶ X)
    (G : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback f).app _ G ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) ↔
      G ∈ (negatedSheaves X ((dgPointsMap f).app (op ⦋1⦌) '' loops)).obj (op ⦋0⦌) := by
  rw [negatedSheaves, negatedSheaves, vertex_mem_fullSubcomplex_iff, vertex_mem_fullSubcomplex_iff]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image]
  exact forall₂_congr fun e _ =>
    LanglandsTheory.NegationHomotopy.isNegatedBy_underlyingPullback f G e

end Tensor

section Colimits

open InfinityCat MonoidalCategory Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {loops : Set ((dgPoints Y : SSet.{u + 1}) _⦋1⦌)}

/-- Property: direct sums of negated sheaves are negated. -/
theorem directSum_mem_negatedSheaves (hl : ∀ e ∈ loops, LoopScalars.IsLoop e)
    {S : Type (u + 1)} [Small.{u} S]
    {h : DiscreteDiagram.sset S ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
    {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hG : IsColimitCocone h G)
    (hF : ∀ s, (SSet.ι₀ ≫ h).app _ s ∈ (negatedSheaves Y loops).obj (op ⦋0⦌)) :
    G ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun e he =>
    IsNegatedBy.of_isColimitCocone (hl e he).1 (hl e he).2 hG fun s =>
      (vertex_mem_fullSubcomplex_iff _).1 (hF s) e he

/-- Property: for loops whose square is homotopic to a constant loop, as in a gerbe of second roots
of unity, all small colimits of negated sheaves are negated. -/
theorem colimit_mem_negatedSheaves (hl : ∀ e ∈ loops, IsInvolutiveLoop e) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) {h : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
    {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hG : IsColimitCocone h G)
    (hF : ∀ v, (SSet.ι₀ ≫ h).app _ v ∈ (negatedSheaves Y loops).obj (op ⦋0⦌)) :
    G ∈ (negatedSheaves Y loops).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff _).2 fun e he =>
    (hl e he).isNegatedBy_of_isColimitCocone hK hG fun v =>
      (vertex_mem_fullSubcomplex_iff _).1 (hF v) e he

end Colimits

end DerivedGeometry.NegatedSheavesSanity

end
