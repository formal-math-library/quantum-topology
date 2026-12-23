import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The one-forms on an abelian variety

In an invariant frame a one-form is the family of its values on the frame, which are constants
for an abelian variety over an algebraically closed field. The number of fields of the frame is
the dimension.

## Main results

* `ClassicalLanglands.InvariantFrame.oneFormsEquiv`: the one-forms in an invariant frame.
* `ClassicalLanglands.InvariantFrame.Internal.formValue_field`: values of forms with coefficients.
* `ClassicalLanglands.InvariantFrame.rank_eq`: the rank of a frame is the dimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TensorProduct

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Two linear forms matched on a basis by a semilinear map are matched everywhere. -/
private theorem map_apply_eq_of_basis {R R' M M' : Type u} [CommRing R] [CommRing R']
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M'] (f : R →+* R') (g : M →+ M')
    (hg : ∀ a m, g (a • m) = f a • g m) (L : M →ₗ[R] R) (L' : M' →ₗ[R'] R') {n : ℕ}
    (b : Module.Basis (Fin n) R M) (h : ∀ i, f (L (b i)) = L' (g (b i))) (m : M) :
    f (L m) = L' (g m) := by
  obtain ⟨c, rfl⟩ : ∃ c : Fin n → R, ∑ i, c i • b i = m := ⟨_, b.sum_repr m⟩
  simp [map_sum, hg, h]

/-- Restriction of vector fields, as an additive map. -/
def restrictVectorFieldHom {U U' : A.left.Opens} (h : U' ≤ U) :
    vectorFields A U →+ vectorFields A U' where
  toFun := restrictVectorField h
  map_zero' := Subtype.ext (restrictOperators A h).map_zero
  map_add' Q Q' := Subtype.ext ((restrictOperators A h).map_add Q.1 Q'.1)

namespace InvariantFrame

variable (F : InvariantFrame A)

/-- The frame on an open, as a basis of the vector fields. -/
def basisOn (U : A.left.Opens) : Module.Basis (Fin F.rank) Γ(A.left, U) (vectorFields A U) :=
  frameBasis F.field F.bijective U

/-- The values of a one-form on the frame. -/
def oneFormValues : globalOneForms A →ₗ[k] Fin F.rank → Γ(A.left, ⊤) where
  toFun ω i := ω.1 ⊤ (F.field i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a one-form on a restriction of a field of the frame. -/
private theorem oneForm_field (ω : globalOneForms A) (U : A.left.Opens) (i : Fin F.rank) :
    ω.1 U (restrictVectorField le_top (F.field i)) =
      restrictSections A (le_top : U ≤ ⊤) (F.oneFormValues ω i) :=
  (ω.2 ⊤ U le_top (F.field i)).symm

/-- The vectors of the basis are the restrictions of the frame. -/
theorem basisOn_apply (U : A.left.Opens) (i : Fin F.rank) :
    F.basisOn U i = restrictVectorField le_top (F.field i) :=
  frameBasis_apply F.field F.bijective U i

/-- One-forms are arbitrary families of functions on the frame. -/
private theorem oneFormValues_bijective : Function.Bijective F.oneFormValues := by
  refine ⟨fun ω θ h => Subtype.ext (funext fun U => (F.basisOn U).ext fun i => ?_), fun c => ?_⟩
  · exact (congrArg (ω.1 U) (F.basisOn_apply U i)).trans <| (F.oneForm_field ω U i).trans <|
      (congrArg (fun c => restrictSections A (le_top : U ≤ ⊤) (c i)) h).trans <|
        (F.oneForm_field θ U i).symm.trans (congrArg (θ.1 U) (F.basisOn_apply U i)).symm
  let ω : ∀ U : A.left.Opens, vectorFields A U →ₗ[Γ(A.left, U)] Γ(A.left, U) := fun U =>
    (F.basisOn U).constr Γ(A.left, U) fun i => restrictSections A (le_top : U ≤ ⊤) (c i)
  have hω : ∀ (U : A.left.Opens) i, ω U (restrictVectorField le_top (F.field i)) =
      restrictSections A le_top (c i) := fun U i => by
    exact (congrArg (ω U) (F.basisOn_apply U i)).symm.trans
      ((F.basisOn U).constr_basis Γ(A.left, U) _ i)
  refine ⟨⟨ω, fun U U' h P => ?_⟩, funext fun i => ?_⟩
  · have hb : ∀ i, restrictSections A h (ω U (F.basisOn U i)) =
        ω U' (restrictVectorFieldHom h (F.basisOn U i)) := fun i => by
      refine (congrArg (restrictSections A h) ((congrArg (ω U) (F.basisOn_apply U i)).trans
        (hω U i))).trans ?_
      refine (restrictSections_restrictSections A le_top h (c i)).trans ?_
      exact ((congrArg (fun Q => ω U' (restrictVectorField h Q)) (F.basisOn_apply U i)).trans
        (hω U' i)).symm
    exact map_apply_eq_of_basis (R := Γ(A.left, U)) (R' := Γ(A.left, U'))
      (M := vectorFields A U) (M' := vectorFields A U')
      (RingHomClass.toRingHom (restrictSections A h)) (restrictVectorFieldHom h)
      (fun a Q => ConnectionAlong.restrictVectorField_smul h a Q)
      (ω U) (ω U') (F.basisOn U) hb P
  · exact (hω ⊤ i).trans (restrictSections_self A ⊤ (c i))

variable [IsAlgClosed k] [IsAbelianVariety A]

omit F in
/-- The functions on an abelian variety are the constants. -/
theorem bijective_algebraMap_top : Function.Bijective (algebraMap k Γ(A.left, ⊤)) := by
  change Function.Bijective (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    A.hom.appLE ⊤ ⊤ (le_top.trans_eq A.hom.preimage_top.symm)).hom)
  rw [show A.hom.appLE ⊤ ⊤ _ = A.hom.appTop from Scheme.Hom.appLE_eq_app _, CommRingCat.hom_comp,
    RingHom.coe_comp]
  exact (IsAbelianVariety.bijective_appTop A).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)

/-- The constant functions on an abelian variety. -/
def constantsEquiv (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] :
    k ≃ₗ[k] Γ(A.left, ⊤) :=
  LinearEquiv.ofBijective (Algebra.linearMap k Γ(A.left, ⊤)) bijective_algebraMap_top

/-- **The one-forms on an abelian variety** are the families of constants on an invariant
frame. -/
def oneFormsEquiv : globalOneForms A ≃ₗ[k] (Fin F.rank → k) :=
  (LinearEquiv.ofBijective _ F.oneFormValues_bijective).trans
    (LinearEquiv.piCongrRight fun _ => (constantsEquiv A).symm)

/-- The coordinates of a one-form are its constant values on the frame. -/
private theorem oneForm_field_eq_algebraMap (ω : globalOneForms A) (U : A.left.Opens)
    (i : Fin F.rank) : ω.1 U (restrictVectorField le_top (F.field i)) =
      algebraMap k Γ(A.left, U) (F.oneFormsEquiv ω i) := by
  refine (F.oneForm_field ω U i).trans
    (Eq.trans ?_ ((restrictSections A (le_top : U ≤ ⊤)).commutes (F.oneFormsEquiv ω i)))
  exact congrArg (restrictSections A le_top)
    ((constantsEquiv A).apply_symm_apply (F.oneFormValues ω i)).symm

include F in
/-- The one-forms on an abelian variety form a finite-dimensional space. -/
theorem finite_globalOneForms : Module.Finite k (globalOneForms A) :=
  Module.Finite.equiv F.oneFormsEquiv.symm

variable (T : Over (Spec (CommRingCat.of k)))

/-- One-forms with coefficients in the functions on `T`, in the frame. -/
def oneFormsTensorEquiv :
    Γ(T.left, ⊤) ⊗[k] globalOneForms A ≃ₗ[k] (Fin F.rank → Γ(T.left, ⊤)) :=
  (TensorProduct.congr (LinearEquiv.refl k _) F.oneFormsEquiv).trans
    ((TensorProduct.piScalarRight k k Γ(T.left, ⊤) (Fin F.rank)).restrictScalars k)

variable {T}

/-- The value on a field of the frame of a one-form with coefficients is its coordinate. -/
theorem Internal.formValue_field {U : A.left.Opens} {V : (A ⊗ T).left.Opens}
    (h : V ≤ (fst A T).left ⁻¹ᵁ U) (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A) (i : Fin F.rank) :
    formValue h (restrictVectorField le_top (F.field i)) θ =
      pullGlobal V (F.oneFormsTensorEquiv T θ i) := by
  induction θ using TensorProduct.induction_on with
  | zero =>
    exact (formValue h _).map_zero.trans ((congrArg (pullGlobal V)
      (congrFun (F.oneFormsTensorEquiv T).map_zero i)).trans
        (pullGlobal (T := T) V).map_zero).symm
  | add θ θ' hθ hθ' =>
    exact ((formValue h _).map_add θ θ').trans ((congrArg₂ (· + ·) hθ hθ').trans
      ((congrArg (pullGlobal V) (congrFun ((F.oneFormsTensorEquiv T).map_add θ θ') i)).trans
        ((pullGlobal (T := T) V).map_add _ _)).symm)
  | tmul r ω =>
    have hr : pullGlobal (A := A) V (algebraMap k Γ(T.left, ⊤) (F.oneFormsEquiv ω i)) =
        algebraMap k Γ((A ⊗ T).left, V) (F.oneFormsEquiv ω i) :=
      pullSection_algebraMap (A := T) (snd A T) _ _
    have hω : pullSection (fst A T) h (ω.1 U (restrictVectorField le_top (F.field i))) =
        algebraMap k Γ((A ⊗ T).left, V) (F.oneFormsEquiv ω i) :=
      (congrArg (pullSection (fst A T) h) (F.oneForm_field_eq_algebraMap ω U i)).trans
        (pullSection_algebraMap (fst A T) h _)
    change pullGlobal V r * pullSection (fst A T) h _ = _
    refine (congrArg (pullGlobal V r * ·) hω).trans ?_
    refine Eq.trans ?_ ((congrArg (pullGlobal V) (Algebra.smul_def (F.oneFormsEquiv ω i) r)).trans
      ((pullGlobal (T := T) V).map_mul _ _)).symm
    exact (mul_comm _ _).trans (congrArg (· * pullGlobal V r) hr.symm)

/-- The value of a one-form with coefficients on a combination of the frame. -/
theorem Internal.formValue_eq_sum {U : A.left.Opens} {V : (A ⊗ T).left.Opens}
    (h : V ≤ (fst A T).left ⁻¹ᵁ U) (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A)
    (a : Fin F.rank → Γ(A.left, U)) :
    formValue h (∑ i, a i • restrictVectorField le_top (F.field i)) θ =
      ∑ i, pullSection (fst A T) h (a i) * pullGlobal V (F.oneFormsTensorEquiv T θ i) := by
  suffices ∀ θ, formValue h (∑ i, a i • restrictVectorField le_top (F.field i)) θ =
      ∑ i, pullSection (fst A T) h (a i) *
        formValue h (restrictVectorField le_top (F.field i)) θ from
    (this θ).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (pullSection (fst A T) h (a i) * ·) (Internal.formValue_field F h θ i))
  intro θ
  induction θ using TensorProduct.induction_on with
  | zero =>
    exact (formValue h _).map_zero.trans (Finset.sum_eq_zero fun i _ =>
      (congrArg (pullSection (fst A T) h (a i) * ·) (formValue h _).map_zero).trans
        (mul_zero _)).symm
  | add θ θ' hθ hθ' =>
    exact ((formValue h _).map_add θ θ').trans ((congrArg₂ (· + ·) hθ hθ').trans
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm.trans
        (congrArg (pullSection (fst A T) h (a i) * ·) ((formValue h _).map_add θ θ').symm))))
  | tmul r ω =>
    change pullGlobal V r * pullSection (fst A T) h _ =
      ∑ i, _ * (pullGlobal V r * pullSection (fst A T) h _)
    refine (congrArg (pullGlobal V r * ·) ((congrArg (pullSection (fst A T) h)
      (map_sum (ω.1 U) _ _)).trans (map_sum (pullSection (fst A T) h) _ _))).trans
        ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine (congrArg (pullGlobal V r * ·) ((congrArg (pullSection (fst A T) h)
      ((ω.1 U).map_smul _ _)).trans ((pullSection (fst A T) h).map_mul _ _))).trans ?_
    exact mul_left_comm _ _ _

end InvariantFrame

/-- The value of a vector field on an affine open, as a linear map to derivations. -/
def vectorFieldDerivationLinear (U : A.left.Opens) :
    vectorFields A U →ₗ[Γ(A.left, U)] Derivation k Γ(A.left, U) Γ(A.left, U) where
  toFun := vectorFieldDerivation
  map_add' _ _ := rfl
  map_smul' a P := Derivation.ext fun s => by
    change restrictSections A le_rfl a * P.1.1 ⟨U, le_rfl⟩ s = a * P.1.1 ⟨U, le_rfl⟩ s
    rw [restrictSections_self]

namespace InvariantFrame

variable (F : InvariantFrame A)

include F in
/-- The derivations of an affine open form a free module on as many elements as the frame. -/
theorem nonempty_derivation_equiv [LocallyOfFiniteType A.hom] {W : A.left.Opens}
    (hW : IsAffineOpen W) :
    Nonempty ((Fin F.rank → Γ(A.left, W)) ≃ₗ[Γ(A.left, W)]
      Derivation k Γ(A.left, W) Γ(A.left, W)) := by
  obtain ⟨U₀, hU₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := A)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(A.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, U₀))) ⟶ A :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(A.left, U₀) j₀ = 1 := hε
  choose P hP using fun i => exists_invariantVectorField
    (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  have haff := fun W' hW' => invariant_bijective_affine b j₀ h₀ P hP (W := W') hW'
  refine ⟨(F.basisOn W).equivFun.symm.trans (LinearEquiv.ofBijective
    (vectorFieldDerivationLinear W) ⟨vectorFieldDerivation_injective hW, fun d => ?_⟩)⟩
  obtain ⟨a, ha⟩ := (haff W hW).2 d
  exact ⟨_, ha⟩

variable [IsAbelianVariety A]

include F in
/-- An abelian variety is smooth of relative dimension the rank of an invariant frame. -/
theorem smoothOfRelativeDimension : SmoothOfRelativeDimension F.rank A.hom := by
  have := IsAbelianVariety.smooth A
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth A.hom x
  have htop : U = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    rw [Subsingleton.elim y (A.hom x)]
    exact e hxV
  subst htop
  refine ⟨⊤, hU, V, hV, hxV, e, ?_⟩
  let E : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have hsm : (algebraMap k Γ(A.left, V)).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.right (A.hom.appLE ⊤ V e).hom E hf
  have : Algebra.IsStandardSmooth k Γ(A.left, V) := RingHom.isStandardSmooth_algebraMap.1 hsm
  have : Nonempty (V : Scheme) := ⟨⟨x, hxV⟩⟩
  obtain ⟨d⟩ := F.nonempty_derivation_equiv hV
  have hd : Module.finrank Γ(A.left, V) Ω[Γ(A.left, V)⁄k] = F.rank := by
    rw [← Module.finrank_linearMap_self Γ(A.left, V) Γ(A.left, V) (M := Ω[Γ(A.left, V)⁄k]),
      ((KaehlerDifferential.linearMapEquivDerivation k Γ(A.left, V)).trans d.symm).finrank_eq,
      Module.finrank_fin_fun]
  have h : Algebra.IsStandardSmoothOfRelativeDimension F.rank k Γ(A.left, V) := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, ← hd,
      Module.finrank_eq_rank]
  have h' : (algebraMap k Γ(A.left, V)).IsStandardSmoothOfRelativeDimension F.rank :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h
  have := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E.symm h'
  convert this using 1
  ext y
  exact congrArg (A.hom.appLE ⊤ V e).hom (E.apply_symm_apply y).symm

include F in
/-- **The rank of an invariant frame of an abelian variety is its dimension.** -/
theorem rank_eq [IsAlgClosed k] {g : ℕ} (hg : topologicalKrullDim A.left = g) : F.rank = g := by
  have := F.smoothOfRelativeDimension
  have := IsAbelianVariety.isIntegral A
  have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension A.hom F.rank
  rw [hg] at h
  exact_mod_cast h.symm

end InvariantFrame

end ClassicalLanglands

end
