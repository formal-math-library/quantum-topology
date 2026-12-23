import Canon.Lemmas.ClassicalLanglands.DeRham.Tautological
import Canon.Lemmas.ClassicalLanglands.DeRham.TensorForms
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineLineExt

/-!
# The relative de Rham complex along the affine line

Over a field of characteristic zero let `p : Z ⟶ 𝔸¹` and let `N` be an `O_Z`-module with a
connection along the line. Forms of degree zero and one on an open are the sections of `N`, and
the differential is the covariant derivative along `d/dx`. For the functions on the line it is the
derivative of polynomials.

## Main results

* `ClassicalLanglands.AffineLineForms.exists_polynomial_complex`: the complex of the line.
* `ClassicalLanglands.AffineLineForms.line_cohomology`: its cohomology.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry MvPolynomial

namespace ClassicalLanglands.AffineLineForms

open SixOperations.AffineLineExt

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k] [CharZero k]

/-- The vector field `d/dx`. -/
def lineField : vectorFields (affineLineOver k) ⊤ :=
  coordinateField (isAffineOpen_line k) (affineLineCoordinate k) le_rfl 0

/-- It differentiates polynomials. -/
theorem vectorFieldApply_lineField (f : MvPolynomial (Fin 1) k) :
    vectorFieldApply (lineField k) (polynomialEquiv k f) = polynomialEquiv k (pderiv 0 f) := by
  have e := vectorFieldApply_coordinateField (isAffineOpen_line k) (affineLineCoordinate k) le_rfl 0
    (polynomialEquiv k f)
  rw [restrictSections_self, restrictSections_self] at e
  exact e.trans (deriv_polynomialEquiv k f)

variable {k} {Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ affineLineOver k} {q : Z ⟶ S}
  {N : Z.left.Modules} {V : Z.left.Opens}

variable (p N V) in
/-- The value of a form along the line at `d/dx` in every place. -/
def lineValue (i : ℕ) : RelativeForm p N i V →+ Γ(N, V) :=
  AddMonoidHom.mk' (fun η => η.eval (fullDomain p V) fun _ => lineField k) fun _ _ => rfl

/-- It is the value on every increasing tuple of the frame. -/
theorem frameEquiv_apply {i : ℕ} (η : RelativeForm p N i V)
    (t : Set.powersetCard (Fin 1) i) :
    RelativeForm.frameEquiv _ (TensorForms.bijective_coordinateField (isAffineOpen_line k)
      (affineLineCoordinate k)) η t = lineValue p N V i η :=
  congrArg (η.eval (fullDomain p V)) (funext fun _ =>
    (restrictVectorField_coordinateField _ _ le_rfl le_rfl _).trans
      (congrArg (coordinateField _ _ le_rfl) (Subsingleton.elim _ 0)))

/-- Forms of degree zero and one along the line are sections. -/
theorem bijective_lineValue {i : ℕ} (hi : i ≤ 1) : Function.Bijective (lineValue p N V i) := by
  have hc : Nat.card (Set.powersetCard (Fin 1) i) = 1 := by
    rw [Set.powersetCard.card, Nat.card_fin]
    interval_cases i <;> rfl
  obtain ⟨_, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 hc
  let e := RelativeForm.frameEquiv (p := p) (N := N) (i := i) (V := V) _
    (TensorForms.bijective_coordinateField (isAffineOpen_line k) (affineLineCoordinate k))
  refine ⟨fun η η' h => e.injective (funext fun t => ?_), fun s => ⟨e.symm fun _ => s, ?_⟩⟩
  · exact (frameEquiv_apply η t).trans (h.trans (frameEquiv_apply η' t).symm)
  · exact (frameEquiv_apply _ t).symm.trans (congrFun (e.apply_symm_apply _) t)

/-- The differential of a form of degree zero is the covariant derivative along `d/dx`. -/
theorem lineValue_formDiff (C : ConnectionAlong p q N) (η : RelativeForm p N 0 V) :
    lineValue p N V 1 (C.formDiff 0 V η) =
      C.act (fullDomain p V).le_preimage (lineField k) (lineValue p N V 0 η) := by
  let D := fullDomain p V
  let : LieRingModule (vectorFields (affineLineOver k) D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ((affineLineOver k).left, D.base)
      (vectorFields (affineLineOver k) D.base) (PullSections p N D.le_preimage) :=
    C.isFlatConnection D.le_preimage
  change DeRhamForm.diff 0 (η.eval D) (fun _ => lineField k) = _
  have h := (DFunLike.congr_fun (DeRhamForm.curryLeft_diff_zero (lineField k) (η.eval D))
    ![]).trans (DeRhamForm.lieDeriv_zero_apply (lineField k) (η.eval D))
  refine Eq.trans ?_ (h.trans (congrArg (C.act D.le_preimage (lineField k))
    (congrArg (η.eval D) (Subsingleton.elim _ _))))
  exact congrArg (DeRhamForm.diff 0 (η.eval D)) (funext (Fin.cases rfl fun j => j.elim0))

section Complex

variable {R : Type u} [CommRing R] {X Z S : Over (Spec (CommRingCat.of R))} {p : Z ⟶ X}
  {q : Z ⟶ S} {N : Z.left.Modules} (C : ConnectionAlong p q N) (n : ℕ)

variable {C n} {i : ℕ} {m m' : ℤ}

/-- The forms of degree `i` are in degree `i - n` of the relative de Rham complex. -/
def complexTerm (h : -(n : ℤ) + i = m) :
    (C.relativeDeRhamComplex n).X m ≅ ConnectionAlong.formsModule p N q i :=
  C.deRhamComplexNat.extendXIso (ComplexShape.embeddingUpIntGE (-(n : ℤ))) h

/-- Its sections are the forms. -/
def complexForms (h : -(n : ℤ) + i = m) (V : Z.left.Opens) :
    ((C.relativeDeRhamComplex n).X m).val.obj (op V) ≃+ RelativeForm p N i V :=
  ((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op V)).mapIso
    (complexTerm (C := C) h)).toLinearEquiv.toAddEquiv

/-- The differential of the complex is that of forms. -/
theorem complexForms_d (h : -(n : ℤ) + i = m) (h' : -(n : ℤ) + (i + 1 : ℕ) = m')
    (V : Z.left.Opens) (s : ((C.relativeDeRhamComplex n).X m).val.obj (op V)) :
    complexForms h' V (((C.relativeDeRhamComplex n).d m m').val.app (op V) s) =
      C.formDiff i V (complexForms h V s) := by
  have e : (C.relativeDeRhamComplex n).d m m' =
      (complexTerm h).hom ≫ C.deRhamDifferential i ≫ (complexTerm (i := i + 1) h').inv :=
    (C.deRhamComplexNat.extend_d_eq (ComplexShape.embeddingUpIntGE (-(n : ℤ))) h h').trans
      (congrArg (fun f => _ ≫ f ≫ _) (CochainComplex.of_d ..))
  rw [e]
  exact (complexForms h' V).apply_symm_apply (C.formDiff i V (complexForms h V s))

variable {N' : Z.left.Modules} {C' : ConnectionAlong p q N'}

/-- The map induced by a horizontal map applies it to the values of the forms. -/
theorem complexForms_map (h : -(n : ℤ) + i = m) (φ : N ⟶ N')
    (hφ : ∀ {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
      (s : Γ(N, V)), (φ.app V).hom (C.act h v s) = C'.act h v ((φ.app V).hom s))
    (V : Z.left.Opens) (s : ((C.relativeDeRhamComplex n).X m).val.obj (op V)) :
    complexForms h V (((C.relativeDeRhamMap C' n φ hφ).f m).val.app (op V) s) =
      RelativeForm.mapValues φ (complexForms h V s) := by
  have e := HomologicalComplex.extendMap_f (C.deRhamMapNat C' φ hφ)
    (ComplexShape.embeddingUpIntGE (-(n : ℤ))) h
  rw [ConnectionAlong.relativeDeRhamMap, e]
  exact (complexForms h V).apply_symm_apply (RelativeForm.mapValues φ (complexForms h V s))

end Complex

variable (k) in
/-- The functions on the line with the derivative as connection. -/
abbrev lineConnection := tautologicalConnection (structureModule (affineLineOver k))

/-- The functions on the line are the polynomials. -/
def linePolynomials :
    Γ((forgetAction (affineLineOver k)).obj (structureModule (affineLineOver k)), ⊤) ≃+
      MvPolynomial (Fin 1) k :=
  (polynomialEquiv k).symm.toAddEquiv

/-- The connection differentiates polynomials along `d/dx`. -/
theorem linePolynomials_act
    (h : ⊤ ≤ (𝟙 (affineLineOver k) : affineLineOver k ⟶ _).left ⁻¹ᵁ ⊤)
    (s : Γ((forgetAction (affineLineOver k)).obj (structureModule (affineLineOver k)), ⊤)) :
    linePolynomials ((lineConnection k).act h (lineField k) s) = pderiv 0 (linePolynomials s) := by
  let a : Γ((affineLineOver k).left, ⊤) := s
  have e := vectorFieldApply_lineField k ((polynomialEquiv k).symm a)
  rw [RingEquiv.apply_symm_apply] at e
  have e' : (polynomialEquiv k).symm (vectorFieldApply (lineField k) a) =
      pderiv 0 ((polynomialEquiv k).symm a) := (polynomialEquiv k).symm_apply_eq.2 e
  exact e'

/-- Forms of degree zero and one on the line are the polynomials. -/
def polynomialForms {i : ℕ} (hi : i ≤ 1) :
    RelativeForm (𝟙 (affineLineOver k))
      ((forgetAction (affineLineOver k)).obj (structureModule (affineLineOver k))) i ⊤ ≃+
      MvPolynomial (Fin 1) k :=
  (AddEquiv.ofBijective _ (bijective_lineValue hi)).trans linePolynomials

/-- The differential of functions on the line is the derivative of polynomials. -/
theorem polynomialForms_formDiff (η : RelativeForm (𝟙 (affineLineOver k))
      ((forgetAction (affineLineOver k)).obj (structureModule (affineLineOver k))) 0 ⊤) :
    polynomialForms le_rfl ((lineConnection k).formDiff 0 ⊤ η) =
      pderiv 0 (polynomialForms zero_le_one η) :=
  (congrArg linePolynomials (lineValue_formDiff (lineConnection k) η)).trans
    (linePolynomials_act _ _)

/-- **The de Rham complex of the affine line is the derivative of polynomials.** -/
theorem exists_polynomial_complex :
    ∃ (a : (((lineConnection k).relativeDeRhamComplex 1).X (-1)).val.obj (op ⊤) ≃+
        MvPolynomial (Fin 1) k)
      (b : (((lineConnection k).relativeDeRhamComplex 1).X 0).val.obj (op ⊤) ≃+
        MvPolynomial (Fin 1) k),
      ∀ s, b ((((lineConnection k).relativeDeRhamComplex 1).d (-1) 0).val.app (op ⊤) s) =
        pderiv 0 (a s) :=
  have h₀ : -((1 : ℕ) : ℤ) + (0 : ℕ) = -1 := rfl
  have h₁ : -((1 : ℕ) : ℤ) + (0 + 1 : ℕ) = 0 := rfl
  ⟨(complexForms h₀ ⊤).trans (polynomialForms zero_le_one),
    (complexForms h₁ ⊤).trans (polynomialForms le_rfl), fun s =>
      (congrArg (polynomialForms le_rfl) (complexForms_d h₀ h₁ ⊤ s)).trans
        (polynomialForms_formDiff _)⟩

omit [CharZero k] in
/-- Polynomials are the functions on the line, and the derivation of its coordinate is `d/dx`. -/
theorem polynomialEquiv_pderiv_eq_iff (f g : MvPolynomial (Fin 1) k) :
    (affineLineCoordinate k).deriv 0 (polynomialEquiv k f) = polynomialEquiv k g ↔
      pderiv 0 f = g := by
  rw [deriv_polynomialEquiv, (polynomialEquiv k).injective.eq_iff]

/-- In characteristic zero every polynomial is a derivative. -/
theorem surjective_pderiv (g : MvPolynomial (Fin 1) k) : ∃ f, pderiv 0 f = g := by
  obtain ⟨a, ha⟩ := surjective_deriv k (polynomialEquiv k g)
  obtain ⟨f, rfl⟩ := (polynomialEquiv k).surjective a
  exact ⟨f, (polynomialEquiv_pderiv_eq_iff f g).1 ha⟩

/-- In characteristic zero the polynomials with derivative zero are the constants. -/
theorem pderiv_eq_zero_iff (f : MvPolynomial (Fin 1) k) :
    pderiv 0 f = 0 ↔ ∃ r : k, f = MvPolynomial.C r := by
  refine ⟨fun h => ?_, fun ⟨r, hr⟩ => by rw [hr, pderiv_C]⟩
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_deriv_eq_zero k
    (((polynomialEquiv_pderiv_eq_iff f 0).2 h).trans (map_zero _))
  exact ⟨r, (polynomialEquiv k).injective (hr.symm.trans (algebraMap_eq_polynomialEquiv_C k r))⟩

/-- **The cohomology of the line**: every form of degree one is exact, and the closed functions are
the constants. -/
theorem line_cohomology :
    let d := ((((lineConnection k).relativeDeRhamComplex 1).d (-1) 0).val.app (op ⊤)).hom
    Function.Surjective d ∧ Nonempty (LinearMap.ker d ≃+ k) := by
  intro d
  obtain ⟨a, b, h⟩ := exists_polynomial_complex (k := k)
  have hd (s) : d s = 0 ↔ ∃ r : k, a s = MvPolynomial.C r := by
    rw [← pderiv_eq_zero_iff, ← h]
    exact (map_eq_zero_iff b b.injective).symm
  have hC (r : k) : a.symm (MvPolynomial.C r) ∈ LinearMap.ker d :=
    (hd _).2 ⟨r, a.apply_symm_apply _⟩
  refine ⟨fun t => ?_, ⟨(AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun r => (⟨a.symm (MvPolynomial.C r), hC r⟩ : LinearMap.ker d)) fun r r' =>
      Subtype.ext ((congrArg a.symm (map_add _ _ _)).trans (map_add a.symm _ _)))
        ⟨fun r r' e => ?_, fun s => ?_⟩).symm⟩⟩
  · obtain ⟨f, hf⟩ := surjective_pderiv (b t)
    exact ⟨a.symm f, b.injective ((h _).trans ((congrArg _ (a.apply_symm_apply f)).trans hf))⟩
  · exact MvPolynomial.C_injective _ _ (a.symm.injective (congrArg Subtype.val e))
  · obtain ⟨r, hr⟩ := (hd s.1).1 s.2
    exact ⟨r, Subtype.ext (a.symm_apply_eq.2 hr.symm)⟩

end ClassicalLanglands.AffineLineForms

end
