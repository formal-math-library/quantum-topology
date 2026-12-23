import Canon.ClassicalLanglands.ConnectionAlong.Sanity
import Canon.ClassicalLanglands.RelativeForms
import Canon.Lemmas.ClassicalLanglands.DeRham.TensorForms
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.Fourier.DeRhamExact

/-!
# Tests for forms along a factor

Forms of degree zero are the sections of the values. On an affine scheme with coordinates the forms
are the sections of `N ⊗ Ωⁱ`; on the affine line those of degree one are the multiples of `dx`, and
there are none of higher degree. Along a point there are no forms of positive degree, but the
tangent point has one. In a frame of `n` vector fields a form of degree `i` is a family of sections
indexed by the `i`-element subsets of the frame.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry

namespace ClassicalLanglands.RelativeFormsSanity

open ConnectionAlongSanity TensorForms

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {N N' : Z.left.Modules}

attribute [local instance] sectionsAlgebra

/-- A section on `V` as a form of degree zero. -/
def ofSection {V : Z.left.Opens} (s : Γ(N, V)) : RelativeForm p N 0 V :=
  ⟨fun D => AlternatingMap.constOfIsEmpty Γ(X.left, D.base) (vectorFields X D.base) (Fin 0)
      (restrictModuleSection N D.le s : PullSections p N D.le_preimage),
    fun D _ _ hd _ =>
      (ConcreteCategory.congr_hom (N.presheaf.map_comp (homOfLE D.le).op (homOfLE hd).op) s).symm⟩

/-- Forms of degree zero are sections: the value on the whole open is a bijection. -/
theorem eval_zero_bijective (V : Z.left.Opens) :
    Function.Bijective fun η : Γ((relativeForms p 0).obj N, V) =>
      RelativeForm.eval (show RelativeForm p N 0 V from η)
        (.mk ⊤ V le_rfl fun _ _ => trivial) Fin.elim0 := by
  refine ⟨fun η η' h => RelativeForm.ext fun D v => ?_, fun s => ⟨ofSection s, ?_⟩⟩
  · obtain rfl : v = fun j => restrictVectorField (U := (⊤ : X.left.Opens)) le_top (Fin.elim0 j) :=
      funext fun j => j.elim0
    exact ((RelativeForm.res_eval (show RelativeForm p N 0 V from η)
      (.mk ⊤ V le_rfl fun _ _ => trivial) D le_top D.le Fin.elim0).symm.trans
        (congrArg (PullSections.res D.le_preimage D.le) h)).trans
      (RelativeForm.res_eval (show RelativeForm p N 0 V from η')
        (.mk ⊤ V le_rfl fun _ _ => trivial) D le_top D.le Fin.elim0)
  · exact ConcreteCategory.congr_hom (N.presheaf.map_id (op V)) s

/-- The induced map composes the values with the map of modules. -/
theorem map_eval (i : ℕ) (φ : N ⟶ N') (V : Z.left.Opens) (η : RelativeForm p N i V)
    (D : FormDomain p V) (v : Fin i → vectorFields X D.base) :
    RelativeForm.eval (show RelativeForm p N' i V from
        (((relativeForms p i).map φ).app V).hom η) D v =
      (φ.app D.dom).hom (η.eval D v) :=
  rfl

/-- Functions multiply the values. -/
theorem smul_eval_apply (i : ℕ) (V : Z.left.Opens) (c : Γ(Z.left, V))
    (η : Γ((relativeForms p i).obj N, V)) (D : FormDomain p V)
    (v : Fin i → vectorFields X D.base) :
    RelativeForm.eval (show RelativeForm p N i V from c • η) D v =
      Z.left.presheaf.map (homOfLE D.le).op c •
        RelativeForm.eval (show RelativeForm p N i V from η) D v :=
  rfl

/-- The value on a domain of the differential of a function. -/
def differentialAt (f : Γ(X.left, ⊤)) {V : X.left.Opens} (D : FormDomain (𝟙 X) V) :
    vectorFields X D.base [⋀^Fin 1]→ₗ[Γ(X.left, D.base)]
      PullSections (𝟙 X) (functionsModule X) D.le_preimage :=
  AlternatingMap.ofSubsingleton Γ(X.left, D.base) (vectorFields X D.base)
    (PullSections (𝟙 X) (functionsModule X) D.le_preimage) (0 : Fin 1)
    { toFun := fun P => (vectorFieldApply
        (restrictVectorField (show D.dom ≤ D.base from D.le_preimage) P)
        (restrictSections X le_top f) : Γ(X.left, D.dom))
      map_add' := fun P Q => add_apply (restrictVectorField _ P) (restrictVectorField _ Q) _
      map_smul' := fun a P => (smul_apply D.le_preimage a P _).trans
        (congrArg (fun r : Γ(X.left, D.dom) => r * vectorFieldApply
          (restrictVectorField (show D.dom ≤ D.base from D.le_preimage) P)
          (restrictSections X le_top f)) (pullSection_id D.le_preimage a).symm) }

/-- The differential of a function as a form of degree one. -/
def differential (f : Γ(X.left, ⊤)) (V : X.left.Opens) :
    RelativeForm (𝟙 X) (functionsModule X) 1 V :=
  ⟨differentialAt f, fun D D' hb hd v => by
    change restrictSections X hd (vectorFieldApply (restrictVectorField _ (v 0))
      (restrictSections X le_top f)) = vectorFieldApply
        (restrictVectorField _ (restrictVectorField hb (v 0))) (restrictSections X le_top f)
    simp only [restrictSections_vectorFieldApply, restrictVectorField_trans,
      restrictSections_restrictSections]⟩

/-- The differential takes the value `v(f)` on `v`. -/
theorem differential_eval (f : Γ(X.left, ⊤)) (P : vectorFields X (⊤ : X.left.Opens)) :
    toFun ((differential f ⊤).eval (.mk ⊤ ⊤ le_rfl top_le) fun _ => P) = vectorFieldApply P f := by
  change vectorFieldApply (restrictVectorField le_rfl P) (restrictSections X le_top f) = _
  rw [apply_restrict_self, restrictSections_self]

variable (K : Type u) [Field K]

/-- The tangent point has a non-zero form of degree one, with value `ε` on `ε d/dε`. -/
theorem exists_form_one_ne_zero :
    ∃ η : Γ((relativeForms (𝟙 (tangentPoint K)) 1).obj (functionsModule (tangentPoint K)), ⊤),
      η ≠ 0 := by
  refine ⟨differential (eps K) ⊤, fun h => ?_⟩
  obtain ⟨P, hP⟩ := exists_euler K
  have e := (differential_eval (eps K) P).symm.trans (congrArg
    (fun η : RelativeForm (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K)) 1 ⊤ =>
      toFun (η.eval (.mk ⊤ ⊤ le_rfl top_le) fun _ => P)) h)
  exact eps_ne_zero K (hP.symm.trans e)

/-- A point has no vector fields. -/
theorem subsingleton_vectorFields_base (U : (base K).left.Opens) :
    Subsingleton (vectorFields (base K) U) := by
  have : Subsingleton (base K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  refine subsingleton_of_forall_eq 0 fun P => Subtype.ext (Subtype.ext (funext fun W =>
    LinearMap.ext fun a => ?_))
  change P.1.1 W a = 0
  rcases ((W.1 : (base K).left.Opens) : Set (base K).left).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · have : W.1 = ⊥ := TopologicalSpace.Opens.ext h
    have : Subsingleton Γ((base K).left, W.1) := this ▸ inferInstance
    exact Subsingleton.elim _ _
  · obtain ⟨W, hW⟩ := W
    obtain rfl : W = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim x y ▸ hx
    have e : a = algebraMap K Γ((base K).left, ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a) := by
      change a = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (𝟙 (Spec (CommRingCat.of K)) : Spec (CommRingCat.of K) ⟶ _).appLE ⊤ ⊤ _).hom _
      simp [Scheme.Hom.appLE]
      exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) a).symm
    have h1 : P.1.1 ⟨⊤, hW⟩ 1 = 0 := by simpa using P.2 ⟨⊤, hW⟩ 1 1
    rw [e, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- Along a point there are no forms of positive degree, whatever lies over the point. -/
theorem subsingleton_base_succ {Z : Over (Spec (CommRingCat.of K))} (p : Z ⟶ base K)
    (N : Z.left.Modules) (i : ℕ) (V : Z.left.Opens) :
    Subsingleton Γ((relativeForms p (i + 1)).obj N, V) :=
  subsingleton_of_forall_eq 0 fun η => RelativeForm.ext fun D v =>
    ((RelativeForm.eval (show RelativeForm p N (i + 1) V from η) D).map_coord_zero 0
      (@Subsingleton.elim _ (subsingleton_vectorFields_base K D.base) (v 0) 0)).trans rfl

/-- A point has non-zero forms of degree zero. -/
theorem nontrivial_base_zero :
    Nontrivial Γ((relativeForms (𝟙 (base K)) 0).obj (functionsModule (base K)), ⊤) := by
  have : Nontrivial Γ((base K).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.surjective.nontrivial
  exact @Function.Surjective.nontrivial _ _
    (show Nontrivial (PullSections (𝟙 (base K)) (functionsModule (base K))
      (U := (⊤ : (base K).left.Opens)) (V := ⊤) fun _ _ => trivial) from this)
    _ (eval_zero_bijective (p := 𝟙 (base K)) (N := functionsModule (base K)) ⊤).2

/-- In a frame of `n` vector fields the forms of degree `i` are `n.choose i` copies of the
sections: their values on the increasing tuples of the frame. -/
theorem nonempty_frame_equiv {n : ℕ} (F : Fin n → vectorFields X ⊤)
    (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
      ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j)) (i : ℕ) (V : Z.left.Opens) :
    Nonempty (Γ((relativeForms p i).obj N, V) ≃+ (Fin (n.choose i) → Γ(N, V))) :=
  ⟨(RelativeForm.frameEquiv F hF).trans
    (AddEquiv.arrowCongr (Finite.equivFinOfCardEq (by rw [Set.powersetCard.card, Nat.card_fin]))
      (AddEquiv.refl Γ(N, V)))⟩

variable [CharZero K]

/-- On an affine scheme with coordinates the forms are the sections of `N ⊗ Ωⁱ`: the value of
`s ⊗ da₁ ∧ … ∧ daᵢ` on `(v₁, …, vᵢ)` is `det (vⱼ aₗ) s`. -/
theorem exists_tensor_equiv {X Z : Over (Spec (CommRingCat.of K))} (p : Z ⟶ X) (N : Z.left.Modules)
    (hX : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ} (c : CoordinateSystem K Γ(X.left, ⊤) (Fin n))
    (i : ℕ) (V : Z.left.Opens) :
    ∃ e : TensorSections p N V i ≃+ Γ((relativeForms p i).obj N, V), ∀ s a v,
      RelativeForm.eval (p := p) (N := N) (V := V) (e (tensorForm s a)) (fullDomain p V) v =
        (Matrix.of fun j l => vectorFieldApply (v j) (a l)).det • s :=
  ⟨tensorEquiv hX c, fun s a v => DFunLike.congr_fun (eval_tensorEquiv hX c s a) v⟩

omit [CharZero K] in
/-- The affine line is affine. -/
theorem isAffineOpen_line : IsAffineOpen (⊤ : (affineLineOver K).left.Opens) :=
  haveI : IsAffine (affineLineOver K).left := inferInstanceAs (IsAffine (Spec _))
  isAffineOpen_top _

/-- On the affine line every form of degree one is `f dx` for exactly one function `f`. -/
theorem existsUnique_smul_dx (V : (affineLineOver K).left.Opens)
    (η : Γ((relativeForms (𝟙 (affineLineOver K)) 1).obj (functionsModule (affineLineOver K)), V)) :
    ∃! f : Γ((affineLineOver K).left, V),
      f • differential ((affineLineCoordinate K).coord 0) V = η := by
  let e := RelativeForm.frameEquiv (p := 𝟙 (affineLineOver K))
    (N := functionsModule (affineLineOver K)) (i := 1) (V := V)
    (coordinateField (isAffineOpen_line K) (affineLineCoordinate K) le_rfl)
    (bijective_coordinateField (isAffineOpen_line K) (affineLineCoordinate K))
  obtain ⟨_, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1
    (show Nat.card (Set.powersetCard (Fin 1) 1) = 1 by
      rw [Set.powersetCard.card, Nat.card_fin, Nat.choose_self])
  have he (f : Γ((affineLineOver K).left, V)) (s : Set.powersetCard (Fin 1) 1) :
      toFun (e (f • differential ((affineLineCoordinate K).coord 0) V) s) = f := by
    change Γ((affineLineOver K).left, V) at f
    have h := vectorFieldApply_coordinateField_coordinateOn (isAffineOpen_line K)
      (affineLineCoordinate K) (le_top : V ≤ ⊤) 0 0
    change (affineLineOver K).left.presheaf.map (homOfLE le_rfl).op f *
      vectorFieldApply (restrictVectorField _ (restrictVectorField _ (coordinateField _ _ _ _)))
        (restrictSections _ le_top ((affineLineCoordinate K).coord 0)) = f
    rw [restrictVectorField_coordinateField, restrictVectorField_coordinateField,
      Subsingleton.elim (Set.powersetCard.ofFinEmbEquiv.symm s 0) 0]
    exact (congrArg₂ (· * ·) (restrictSections_self _ V f) (h.trans (if_pos rfl))).trans (mul_one f)
  refine ⟨toFun (e η t), e.injective (funext fun s => (he _ s).trans
    (congrArg (e η) (Subsingleton.elim t s))), fun f h => (he f t).symm.trans ?_⟩
  exact congrArg (fun θ => toFun (e θ t)) h

/-- The affine line has no forms of degree above one. -/
theorem isZero_line (i : ℕ) (N : (affineLineOver K).left.Modules) :
    IsZero ((relativeForms (𝟙 (affineLineOver K)) (i + 2)).obj N) :=
  isZero_relativeForms_of_lt (coordinateField (isAffineOpen_line K) (affineLineCoordinate K) le_rfl)
    (bijective_coordinateField (isAffineOpen_line K) (affineLineCoordinate K)) (by omega) N

end ClassicalLanglands.RelativeFormsSanity

end
