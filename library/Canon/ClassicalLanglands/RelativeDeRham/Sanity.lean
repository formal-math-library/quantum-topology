import Canon.ClassicalLanglands.RelativeDeRham
import Canon.ClassicalLanglands.RelativeForms.Sanity
import Canon.Lemmas.ClassicalLanglands.DeRham.AffineLine

/-!
# Tests for the relative de Rham complex

For relative dimension `n` the forms of degree `i` sit in degree `i - n`. On an affine scheme with
coordinates the differential is `s ⊗ ω ↦ ∑ⱼ ∇ⱼ s ⊗ dxⱼ ∧ ω`. On the affine line the complex of the
functions is the derivative of polynomials, with cohomology the constants in degree `-1`. On the
tangent point the differential of the trivial connection sends `ε` to `dε`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry

namespace ClassicalLanglands.RelativeDeRhamSanity

open ConnectionAlongSanity RelativeFormsSanity ConnectionAlong TensorForms AffineLineForms

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {N : Z.left.Modules}

attribute [local instance] sectionsAlgebra

/-- The forms of degree `i` are in degree `i - n`; in particular the top forms are in degree
`0`. -/
theorem nonempty_X_iso (C : ConnectionAlong p q N) (n i : ℕ) :
    Nonempty ((C.relativeDeRhamComplex n).X ((i : ℤ) - n) ≅ formsModule p N q i) :=
  ⟨C.deRhamComplexNat.extendXIso (ComplexShape.embeddingUpIntGE (-(n : ℤ)))
    (show -(n : ℤ) + i = i - n by ring)⟩

/-- Nothing lies below degree `-n`. -/
theorem isZero_X_below (C : ConnectionAlong p q N) (n : ℕ) (m : ℤ) (hm : m < -n) :
    IsZero ((C.relativeDeRhamComplex n).X m) :=
  C.deRhamComplexNat.isZero_extend_X (ComplexShape.embeddingUpIntGE (-(n : ℤ))) m
    fun i (hi : -(n : ℤ) + i = m) => by omega

/-- The identity induces the identity. -/
theorem relativeDeRhamMap_id (C : ConnectionAlong p q N) (n : ℕ) :
    C.relativeDeRhamMap C n (𝟙 N) (fun _ _ _ => rfl) = 𝟙 (C.relativeDeRhamComplex n) :=
  (congrArg (HomologicalComplex.extendMap · _) (HomologicalComplex.hom_ext _ _ fun i =>
    (congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      ((relativeForms p i).map_id N)).trans ((SheafOfModules.restrictScalars
        (pulledBackInclusion q.left)).map_id _))).trans (HomologicalComplex.extendMap_id _ _)

lemma deRhamComplexNat_d (C : ConnectionAlong p q N) (i : ℕ) :
    C.deRhamComplexNat.d i (i + 1) = C.deRhamDifferential i :=
  CochainComplex.of_d ..

/-- In relative dimension one the differential from degree `-1` to `0` is that of the forms of
degree zero, up to the isomorphisms of the terms. -/
lemma d_neg_one_zero (C : ConnectionAlong p q N) :
    ∃ (a : (C.relativeDeRhamComplex 1).X (-1) ≅ formsModule p N q 0)
      (b : (C.relativeDeRhamComplex 1).X 0 ≅ formsModule p N q 1),
      (C.relativeDeRhamComplex 1).d (-1) 0 = a.hom ≫ C.deRhamDifferential 0 ≫ b.inv :=
  ⟨C.deRhamComplexNat.extendXIso (ComplexShape.embeddingUpIntGE (-((1 : ℕ) : ℤ)))
      (show -((1 : ℕ) : ℤ) + (0 : ℕ) = -1 from rfl),
    C.deRhamComplexNat.extendXIso (ComplexShape.embeddingUpIntGE (-((1 : ℕ) : ℤ)))
      (show -((1 : ℕ) : ℤ) + (1 : ℕ) = 0 from rfl),
    (C.deRhamComplexNat.extend_d_eq (ComplexShape.embeddingUpIntGE (-((1 : ℕ) : ℤ)))
      (show -((1 : ℕ) : ℤ) + (0 : ℕ) = -1 from rfl)
      (show -((1 : ℕ) : ℤ) + (1 : ℕ) = 0 from rfl)).trans
        (congrArg (fun f => _ ≫ f ≫ _) (deRhamComplexNat_d C 0))⟩

/-- A connection with zero first differential has zero differential of the forms of degree zero. -/
lemma differential_eq_zero (C : ConnectionAlong p q N)
    (h : (C.relativeDeRhamComplex 1).d (-1) 0 = 0) : C.deRhamDifferential 0 = 0 := by
  obtain ⟨a, b, e⟩ := d_neg_one_zero C
  refine (cancel_mono b.inv).1 ((cancel_epi a.hom).1 ((e.symm.trans h).trans ?_))
  simp

/-- The differential of a section takes the covariant derivative. -/
lemma eval_diff_ofSection (C : ConnectionAlong p q N) {V : Z.left.Opens} (s : Γ(N, V))
    (D : FormDomain p V) (P : vectorFields X D.base) :
    (C.formDiff 0 V (ofSection s)).eval D ![P] =
      C.act D.le_preimage P (restrictModuleSection N D.le s) := by
  let : LieRingModule (vectorFields X D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections p N D.le_preimage) := C.isFlatConnection D.le_preimage
  change DeRhamForm.diff 0 ((ofSection s).eval D) ![P] = _
  exact ((AlternatingMap.curryLeft_apply_apply (DeRhamForm.diff 0 ((ofSection s).eval D)) P
    ![]).symm.trans ((DFunLike.congr_fun (DeRhamForm.curryLeft_diff_zero P _) ![]).trans
      (DeRhamForm.lieDeriv_zero_apply P _)))

/-- If the first differential vanishes, so does that of every form of degree zero. -/
lemma formDiff_eq_zero (C : ConnectionAlong p q N)
    (h : (C.relativeDeRhamComplex 1).d (-1) 0 = 0) {V : Z.left.Opens}
    (η : RelativeForm p N 0 V) : C.formDiff 0 V η = 0 :=
  DFunLike.congr_fun (congrArg (fun φ : formsModule p N q 0 ⟶ formsModule p N q 1 =>
    ModuleCat.Hom.hom (φ.val.app (op V))) (differential_eq_zero C h)) η

/-- In degree one `dη (v, w) = v η(w) - w η(v) - η [v, w]`. -/
theorem eval_diff_oneForm (C : ConnectionAlong p q N) {V : Z.left.Opens}
    (η : RelativeForm p N 1 V) (D : FormDomain p V) (v w : vectorFields X D.base) :
    (C.formDiff 1 V η).eval D ![v, w] =
      C.act D.le_preimage v (η.eval D ![w]) - C.act D.le_preimage w (η.eval D ![v]) -
        (show Γ(N, D.dom) from η.eval D ![⁅v, w⁆]) := by
  let : LieRingModule (vectorFields X D.base) (PullSections p N D.le_preimage) :=
    C.lieRingModule D.le_preimage
  have : IsFlatConnection Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections p N D.le_preimage) := C.isFlatConnection D.le_preimage
  change DeRhamForm.diff 1 (η.eval D) ![v, w] = _
  refine (DFunLike.congr_fun (DeRhamForm.curryLeft_diff 0 v (η.eval D)) ![w]).trans ?_
  refine (AlternatingMap.sub_apply _ _ _).trans ?_
  have e₁ : DeRhamForm.lieDeriv 1 v (η.eval D) ![w] =
      ⁅v, η.eval D ![w]⁆ - η.eval D ![⁅v, w⁆] := by
    refine (DFunLike.congr_fun (DeRhamForm.curryLeft_lieDeriv 0 v w (η.eval D)) ![]).trans ?_
    exact congrArg (· - η.eval D ![⁅v, w⁆]) (DeRhamForm.lieDeriv_zero_apply v _)
  have e₂ : DeRhamForm.diff 0 ((η.eval D).curryLeft v) ![w] = ⁅w, η.eval D ![v]⁆ :=
    (DFunLike.congr_fun (DeRhamForm.curryLeft_diff_zero w _) ![]).trans
      (DeRhamForm.lieDeriv_zero_apply w _)
  refine (congrArg₂ (fun a b : Γ(N, D.dom) => a - b) e₁ e₂).trans ?_
  exact sub_right_comm (C.act D.le_preimage v (η.eval D ![w]))
    (show Γ(N, D.dom) from η.eval D ![⁅v, w⁆]) (C.act D.le_preimage w (η.eval D ![v]))

/-- The map commutes with the connections. -/
abbrev IsHorizontal {N' : Z.left.Modules} (C : ConnectionAlong p q N) (C' : ConnectionAlong p q N')
    (φ : N ⟶ N') : Prop :=
  ∀ {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
    (s : Γ(N, V)), (φ.app V).hom (C.act h v s) = C'.act h v ((φ.app V).hom s)

/-- The induced map applies `φ` to the values of the forms of every degree. -/
theorem relativeDeRhamMap_eval {N' : Z.left.Modules} (C : ConnectionAlong p q N)
    (C' : ConnectionAlong p q N') (n : ℕ) (φ : N ⟶ N') (hφ : IsHorizontal C C' φ)
    {i : ℕ} {m : ℤ} (h : -(n : ℤ) + i = m) (V : Z.left.Opens)
    (s : ((C.relativeDeRhamComplex n).X m).val.obj (op V)) (D : FormDomain p V) (v) :
    (complexForms h V (((C.relativeDeRhamMap C' n φ @hφ).f m).val.app (op V) s)).eval D v =
      (φ.app D.dom).hom ((complexForms h V s).eval D v) :=
  congrArg (fun η => η.eval D v) (complexForms_map h φ @hφ V s)

/-- The map of complexes respects composition. -/
theorem relativeDeRhamMap_comp {N' N'' : Z.left.Modules} (C : ConnectionAlong p q N)
    (C' : ConnectionAlong p q N') (C'' : ConnectionAlong p q N'') (n : ℕ) (φ : N ⟶ N')
    (ψ : N' ⟶ N'') (hφ : IsHorizontal C C' φ) (hψ : IsHorizontal C' C'' ψ) :
    C.relativeDeRhamMap C'' n (φ ≫ ψ)
        (fun h v s => (congrArg (ψ.app _).hom (hφ h v s)).trans (hψ h v _)) =
      C.relativeDeRhamMap C' n φ @hφ ≫ C'.relativeDeRhamMap C'' n ψ @hψ :=
  (congrArg (HomologicalComplex.extendMap · _) (HomologicalComplex.hom_ext _ _ fun i =>
    (congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      ((relativeForms p i).map_comp φ ψ)).trans ((SheafOfModules.restrictScalars
        (pulledBackInclusion q.left)).map_comp _ _))).trans
    (HomologicalComplex.extendMap_comp _ _ _)

section TangentPoint

variable (K : Type u) [Field K]

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- On the tangent point some connection has a non-zero differential: for the trivial one `ε`
goes to `dε`. -/
theorem exists_d_ne_zero : ∃ C : ConnectionAlong (𝟙 (tangentPoint K)) (toBase K)
    (functionsModule (tangentPoint K)), (C.relativeDeRhamComplex 1).d (-1) 0 ≠ 0 := by
  refine ⟨trivialConnection K, fun h => ?_⟩
  obtain ⟨P, hP, hne⟩ := trivialConnection_eps K
  let η : RelativeForm (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K)) 0 ⊤ :=
    ofSection (N := functionsModule (tangentPoint K)) (eps K)
  have hz : (trivialConnection K).formDiff 0 ⊤ η = 0 := formDiff_eq_zero _ h η
  have e := congrArg (fun η : RelativeForm (𝟙 (tangentPoint K))
      (functionsModule (tangentPoint K)) 1 ⊤ => η.eval (.mk ⊤ ⊤ le_rfl top_le) ![P]) hz
  replace e := (eval_diff_ofSection (trivialConnection K) (V := ⊤)
    (show Γ(functionsModule (tangentPoint K), ⊤) from eps K)
    (.mk ⊤ ⊤ le_rfl top_le) P).symm.trans e
  exact hne (hP.symm.trans (congrArg toFun ((congrArg
    ((trivialConnection K).act (U := ⊤) (V := ⊤) top_le P)
    (restrictSections_self (tangentPoint K) ⊤ (eps K)).symm).trans e)))

end TangentPoint

section Coordinates

variable {K : Type u} [Field K] [CharZero K]

/-- On an affine scheme with coordinates the complex is that of the sections of `N ⊗ Ωⁱ`, with
`d (s ⊗ dx_t) = ∑ⱼ ∇ⱼ s ⊗ dxⱼ ∧ dx_t`. -/
theorem exists_tensor_equiv {X Z S : Over (Spec (CommRingCat.of K))} {p : Z ⟶ X} {q : Z ⟶ S}
    {N : Z.left.Modules} (C : ConnectionAlong p q N) (hX : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ}
    (c : CoordinateSystem K Γ(X.left, ⊤) (Fin n)) (V : Z.left.Opens) :
    ∃ e : ∀ i : ℕ, TensorSections p N V i ≃+
        ((C.relativeDeRhamComplex n).X (-(n : ℤ) + i)).val.obj (op V),
      ∀ i s (t : Fin i → Fin n),
        ((C.relativeDeRhamComplex n).d _ (-(n : ℤ) + (i + 1 : ℕ))).val.app (op V)
            (e i (tensorCoord c s t)) =
          e (i + 1) (∑ j, tensorCoord c (along hX c C j s) (Fin.cons j t : Fin (i + 1) → Fin n)) :=
  ⟨fun i => (tensorEquiv hX c).trans (complexForms (C := C) (n := n) (i := i) rfl V).symm,
    fun i s t => (complexForms (C := C) (n := n) (i := i + 1) rfl V).injective <|
      (complexForms_d rfl rfl V _).trans <|
        (congrArg (C.formDiff i V) (AddEquiv.apply_symm_apply _ _)).trans <|
          (formDiff_tensorEquiv hX c C s t).trans (AddEquiv.apply_symm_apply _ _).symm⟩

/-- On the affine line the complex of the functions is the derivative of polynomials. -/
theorem exists_polynomial_complex :
    ∃ (a : (((lineConnection K).relativeDeRhamComplex 1).X (-1)).val.obj (op ⊤) ≃+
        MvPolynomial (Fin 1) K)
      (b : (((lineConnection K).relativeDeRhamComplex 1).X 0).val.obj (op ⊤) ≃+
        MvPolynomial (Fin 1) K),
      ∀ s, b ((((lineConnection K).relativeDeRhamComplex 1).d (-1) 0).val.app (op ⊤) s) =
        MvPolynomial.pderiv 0 (a s) :=
  AffineLineForms.exists_polynomial_complex

/-- Its cohomology is that of the affine line: every form of degree one is exact, and the closed
functions are the constants. -/
theorem line_cohomology :
    let d := ((((lineConnection K).relativeDeRhamComplex 1).d (-1) 0).val.app (op ⊤)).hom
    Function.Surjective d ∧ Nonempty (LinearMap.ker d ≃+ K) :=
  AffineLineForms.line_cohomology

end Coordinates

end ClassicalLanglands.RelativeDeRhamSanity

end
