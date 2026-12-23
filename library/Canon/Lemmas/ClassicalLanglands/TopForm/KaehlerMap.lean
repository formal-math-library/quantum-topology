import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback
import Canon.Lemmas.ClassicalLanglands.TopForm.Sheaf

/-!
# From Kähler differentials to top forms

A function `a` has the differential `v ↦ v a` on vector fields. So the Kähler differentials act on
vector fields, and the `n`-th exterior power of their sheaf maps to the top forms: `da₁ ∧ ⋯ ∧ daₙ`
goes to the form with value `det (vⱼ aᵢ)` on `v₁, …, vₙ`.

## Main definitions

* `ClassicalLanglands.contraction`: the map from Kähler differentials to the dual of the tangent
  sheaf.
* `ClassicalLanglands.differentialsToTopForm`: the map from `⋀ⁿ Ω` to the sheaf of top forms.

## Main results

* `ClassicalLanglands.differentialsToTopForm_wedge_eval`: its value on `da₁ ∧ ⋯ ∧ daₙ`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open Scheme.Modules (functionals dual sheafifyLift wedge)

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-! ### Vector fields and differentials -/

variable {X}

/-- The differential of a function as a functional on vector fields. -/
def differentialFunctional {U : X.left.Opens} (a : Γ(X.left, U)) :
    functionals (tangentSheaf X) U :=
  ⟨fun V =>
    { toFun := fun v : vectorFields X V.1 => vectorFieldApply v (restrictSections X V.2 a)
      map_add' := fun _ _ => rfl
      map_smul' := fun b (v : vectorFields X V.1) => by
        change restrictSections X le_rfl b * vectorFieldApply v _ = b * vectorFieldApply v _
        rw [restrictSections_self] },
    fun V W hV h (v : vectorFields X V) => (restrictSections_vectorFieldApply h v _).trans
      (congrArg (vectorFieldApply (restrictVectorField h v))
        (restrictSections_restrictSections X hV h a))⟩

variable (X) in
/-- The differential as a derivation into the dual of the tangent sheaf. -/
def functionalDerivation :
    (Scheme.DifferentialsComparison.toPresheafModule (dual (tangentSheaf X))).Derivation'
      X.hom.constToPresheaf :=
  PresheafOfModules.Derivation'.mk
    (fun U => ModuleCat.Derivation.mk
      (fun a => (show functionals (tangentSheaf X) U.unop from differentialFunctional a))
      (fun a b => Subtype.ext <| funext fun V => LinearMap.ext fun (v : vectorFields X V.1) => by
        change vectorFieldApply v (restrictSections X V.2 (a + b)) = _
        rw [map_add, map_add]
        rfl)
      (fun a b => Subtype.ext <| funext fun V => LinearMap.ext fun (v : vectorFields X V.1) => by
        change vectorFieldApply v (restrictSections X V.2 (a * b)) = _
        rw [map_mul, vectorFieldApply_mul]
        rfl)
      fun r => Subtype.ext <| funext fun V => LinearMap.ext fun (v : vectorFields X V.1) =>
        (congrArg (vectorFieldApply v) ((restrictSections X V.2).commutes r)).trans
          (vectorFieldApply_algebraMap v r))
    fun _ _ i a => Subtype.ext <| funext fun V => LinearMap.ext fun (v : vectorFields X V.1) =>
      congrArg (vectorFieldApply v) (restrictSections_restrictSections X i.unop.le V.2 a)

variable (X) in
/-- The map from the Kähler differentials to the dual of the tangent sheaf, `da ↦ (v ↦ v a)`. -/
def contraction : X.hom.relativeDifferentialsSheaf ⟶ dual (tangentSheaf X) :=
  (Scheme.DifferentialsComparison.relativeDifferentialsIso X.hom).inv ≫
    (Scheme.DifferentialsComparison.homEquiv X.hom.constToPresheaf _).symm (functionalDerivation X)

theorem contraction_d {U : X.left.Opens} (a : Γ(X.left, U)) :
    (contraction X).app U (X.hom.relativeDifferentialsSheafDerivation.d (X := op U) a) =
      (show Γ(dual (tangentSheaf X), U) from differentialFunctional a) := by
  let e := Scheme.DifferentialsComparison.relativeDifferentialsIso X.hom
  have h : e.inv.app U (X.hom.relativeDifferentialsSheafDerivation.d (X := op U) a) =
      (Scheme.DifferentialsComparison.sheafDerivation X.hom.constToPresheaf).d (X := op U) a := by
    rw [← Scheme.DifferentialsComparison.relativeDifferentialsIso_hom_d]
    exact congrArg (fun φ : Scheme.relativeDifferentials X.hom ⟶ _ => φ.app U _) e.hom_inv_id
  refine (congrArg (((Scheme.DifferentialsComparison.homEquiv X.hom.constToPresheaf _).symm
    (functionalDerivation X)).app U) h).trans ?_
  refine (Scheme.DifferentialsComparison.homEquiv_d X.hom.constToPresheaf
    ((Scheme.DifferentialsComparison.homEquiv X.hom.constToPresheaf _).symm
      (functionalDerivation X)) (U := op U) a).symm.trans ?_
  exact PresheafOfModules.Derivation.congr_d (Equiv.apply_symm_apply _ _) a

/-! ### Forms from functionals -/

section Determinant

variable {A M : Type*} [CommRing A] [AddCommMonoid M] [Module A M]

/-- The form `v ↦ det (φᵢ(vⱼ))` of `n` functionals, in degree `m`: zero for `m ≠ n`. -/
def functionalDet {n : ℕ} (φ : Fin n → M →ₗ[A] A) (m : ℕ) : M [⋀^Fin m]→ₗ[A] A :=
  if h : m = n then
    ((Matrix.detRowAlternating (n := Fin n) (R := A)).compLinearMap
      (LinearMap.pi φ)).domDomCongr (finCongr h.symm)
  else 0

theorem functionalDet_self {n : ℕ} (φ : Fin n → M →ₗ[A] A) (v : Fin n → M) :
    functionalDet φ n v = (Matrix.of fun i j => φ i (v j)).det := by
  rw [functionalDet, dif_pos rfl]
  exact Matrix.det_transpose (Matrix.of fun i j => φ i (v j))

theorem functionalDet_of_ne {n m : ℕ} (h : m ≠ n) (φ : Fin n → M →ₗ[A] A) :
    functionalDet φ m = 0 :=
  dif_neg h

theorem map_functionalDet {A' M' : Type*} [CommRing A'] [AddCommMonoid M'] [Module A' M'] {n : ℕ}
    (φ : Fin n → M →ₗ[A] A) (φ' : Fin n → M' →ₗ[A'] A') (r : A →+* A') (g : M → M')
    (h : ∀ i v, r (φ i v) = φ' i (g v)) (m : ℕ) (v : Fin m → M) :
    r (functionalDet φ m v) = functionalDet φ' m fun j => g (v j) := by
  by_cases hm : m = n
  · subst hm
    rw [functionalDet_self, functionalDet_self, r.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => h i (v j))
  · rw [functionalDet_of_ne hm, functionalDet_of_ne hm]
    exact map_zero r

/-- The determinant form is alternating in the functionals. -/
def functionalDetAlternating (n m : ℕ) (v : Fin m → M) : (M →ₗ[A] A) [⋀^Fin n]→ₗ[A] A :=
  if h : m = n then
    (Matrix.detRowAlternating (n := Fin n) (R := A)).compLinearMap
      (LinearMap.pi fun j => LinearMap.applyₗ (v (Fin.cast h.symm j)))
  else 0

theorem functionalDetAlternating_apply {n : ℕ} (m : ℕ) (v : Fin m → M) (φ : Fin n → M →ₗ[A] A) :
    functionalDetAlternating n m v φ = functionalDet φ m v := by
  by_cases hm : m = n
  · subst hm
    rw [functionalDet_self, functionalDetAlternating, dif_pos rfl]
    rfl
  · rw [functionalDet_of_ne hm, functionalDetAlternating, dif_neg hm]
    rfl

/-- The value `det (φᵢ(vⱼ))` of `n` functionals on `m` vectors: zero for `m ≠ n`. -/
def functionalValue {n m : ℕ} (φ : Fin n → M →ₗ[A] A) (v : Fin m → M) : A :=
  functionalDet φ m v

theorem functionalValue_update_add {n m : ℕ} [DecidableEq (Fin n)] (φ : Fin n → M →ₗ[A] A)
    (v : Fin m → M) (i : Fin n) (x y : M →ₗ[A] A) :
    functionalValue (Function.update φ i (x + y)) v =
      functionalValue (Function.update φ i x) v + functionalValue (Function.update φ i y) v := by
  simp only [functionalValue, ← functionalDetAlternating_apply, AlternatingMap.map_update_add]

theorem functionalValue_update_smul {n m : ℕ} [DecidableEq (Fin n)] (φ : Fin n → M →ₗ[A] A)
    (v : Fin m → M) (i : Fin n) (a : A) (x : M →ₗ[A] A) :
    functionalValue (Function.update φ i (a • x)) v =
      a * functionalValue (Function.update φ i x) v := by
  simp only [functionalValue, ← functionalDetAlternating_apply, AlternatingMap.map_update_smul,
    smul_eq_mul]

theorem functionalValue_eq_zero {n m : ℕ} (φ : Fin n → M →ₗ[A] A) (v : Fin m → M) {i j : Fin n}
    (h : φ i = φ j) (hij : i ≠ j) : functionalValue φ v = 0 := by
  rw [functionalValue, ← functionalDetAlternating_apply]
  exact (functionalDetAlternating n m v).map_eq_zero_of_eq φ h hij

end Determinant

/-- A functional on the tangent sheaf over `U`, on the vector fields of a smaller open. -/
def fieldFunctional {U : X.left.Opens} (φ : functionals (tangentSheaf X) U)
    {V : X.left.Opens} (h : V ≤ U) : vectorFields X V →ₗ[Γ(X.left, V)] Γ(X.left, V) where
  toFun v := φ.1 ⟨V, h⟩ v
  map_add' v w := (φ.1 ⟨V, h⟩).map_add v w
  map_smul' a v := (φ.1 ⟨V, h⟩).map_smul a v

/-- The top form `(v₁, …, vₙ) ↦ det (φᵢ(vⱼ))` of `n` functionals on vector fields. -/
def functionalForm {U : X.left.Opens} {n : ℕ} (φ : Fin n → functionals (tangentSheaf X) U) :
    TopForm X U :=
  ⟨fun i => functionalDet (fun l => fieldFunctional (φ l) (i.2.2.trans inf_le_left)) i.1,
    fun m W W' h v => map_functionalDet (fun l => fieldFunctional (φ l) (W.2.trans inf_le_left))
      (fun l => fieldFunctional (φ l) (W'.2.trans inf_le_left))
      (restrictSections X h).toRingHom (restrictVectorField h)
      (fun l v => (φ l).2 W.1 W'.1 (W.2.trans inf_le_left) h v) m v⟩

theorem functionalForm_eval {U : X.left.Opens} {n : ℕ}
    (φ : Fin n → functionals (tangentSheaf X) U) (m : ℕ)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m}) (v : Fin m → vectorFields X W.1) :
    (functionalForm φ).eval m W v =
      functionalValue (fun l => fieldFunctional (φ l) (W.2.trans inf_le_left)) v :=
  rfl

theorem functionalForm_update_eval {U : X.left.Opens} {n : ℕ} [DecidableEq (Fin n)]
    (φ : Fin n → functionals (tangentSheaf X) U) (i : Fin n) (x : functionals (tangentSheaf X) U)
    (m : ℕ) (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X m})
    (v : Fin m → vectorFields X W.1) :
    (functionalForm (Function.update φ i x)).eval m W v = functionalValue
      (Function.update (fun l => fieldFunctional (φ l) (W.2.trans inf_le_left)) i
        (fieldFunctional x (W.2.trans inf_le_left))) v :=
  congrArg (functionalValue · v)
    (funext fun l => Function.apply_update (fun _ ψ => fieldFunctional ψ _) φ i x l)

theorem TopForm.eq_add {U : X.left.Opens} {η θ ζ : TopForm X U}
    (h : ∀ m W v, ζ.eval m W v = η.eval m W v + θ.eval m W v) : ζ = η + θ :=
  TopForm.ext h

theorem TopForm.eq_smul {U : X.left.Opens} {η ζ : TopForm X U} {a : Γ(X.left, U)}
    (h : ∀ m W v, ζ.eval m W v = restrictSections X (W.2.trans inf_le_left) a * η.eval m W v) :
    ζ = a • η :=
  TopForm.ext h

theorem functionalForm_update_add {U : X.left.Opens} {n : ℕ} [DecidableEq (Fin n)]
    (φ : Fin n → functionals (tangentSheaf X) U) (i : Fin n)
    (x y : functionals (tangentSheaf X) U) :
    functionalForm (Function.update φ i (x + y)) =
      functionalForm (Function.update φ i x) + functionalForm (Function.update φ i y) := by
  refine TopForm.eq_add fun m W v => ?_
  have h := functionalValue_update_add
    (fun l => fieldFunctional (φ l) (W.2.trans inf_le_left)) v i
    (fieldFunctional x (W.2.trans inf_le_left))
    (fieldFunctional y (W.2.trans inf_le_left))
  exact (functionalForm_update_eval φ i (x + y) m W v).trans (h.trans
    (congrArg₂ (· + ·) (functionalForm_update_eval φ i x m W v).symm
      (functionalForm_update_eval φ i y m W v).symm))

theorem functionalForm_update_smul {U : X.left.Opens} {n : ℕ} [DecidableEq (Fin n)]
    (φ : Fin n → functionals (tangentSheaf X) U) (i : Fin n) (a : Γ(X.left, U))
    (x : functionals (tangentSheaf X) U) :
    functionalForm (Function.update φ i (a • x)) = a • functionalForm (Function.update φ i x) := by
  refine TopForm.eq_smul fun m W v => ?_
  have h := functionalValue_update_smul
    (fun l => fieldFunctional (φ l) (W.2.trans inf_le_left)) v i
    (restrictSections X (W.2.trans inf_le_left) a)
    (fieldFunctional x (W.2.trans inf_le_left))
  rw [← functionalForm_update_eval φ i x m W v] at h
  exact (functionalForm_update_eval φ i (a • x) m W v).trans h

theorem functionalForm_eq_zero {U : X.left.Opens} {n : ℕ}
    (φ : Fin n → functionals (tangentSheaf X) U) (i j : Fin n) (h : φ i = φ j) (hij : i ≠ j) :
    functionalForm φ = 0 :=
  TopForm.ext fun m W v => (functionalForm_eval φ m W v).trans
    (functionalValue_eq_zero _ v (congrArg (fieldFunctional · _) h) hij)

/-- The form of `n` functionals is alternating and linear in them. -/
def functionalFormAlternating (U : X.left.Opens) (n : ℕ) :
    functionals (tangentSheaf X) U [⋀^Fin n]→ₗ[Γ(X.left, U)] TopForm X U where
  toFun := functionalForm
  map_update_add' := functionalForm_update_add
  map_update_smul' := functionalForm_update_smul
  map_eq_zero_of_eq' := functionalForm_eq_zero

theorem functionalForm_restrict {U V : X.left.Opens} (h : V ≤ U) {n : ℕ}
    (φ : Fin n → functionals (tangentSheaf X) U) :
    functionalForm (fun l => Scheme.Modules.restrictFunctionals h (φ l)) =
      TopForm.restrict h (functionalForm φ) :=
  rfl

/-- The form of `n` differentials commutes with restriction. -/
theorem functionalForm_contraction_restrict {U V : X.left.Opens} (h : V ≤ U) {n : ℕ}
    (ω : Fin n → Γ(X.hom.relativeDifferentialsSheaf, U)) :
    functionalForm (fun j => (contraction X).app V (Scheme.Modules.sectionRes _ h (ω j))) =
      TopForm.restrict h (functionalForm fun j => (contraction X).app U (ω j)) :=
  (congrArg functionalForm (funext fun j =>
    PresheafOfModules.naturality_apply (contraction X).val (homOfLE h).op (ω j))).trans
      (functionalForm_restrict h _)

variable (X) in
/-- The map from the `n`-th exterior power of the Kähler differentials to the top forms. -/
def differentialsToTopForm (n : ℕ) : X.hom.relativeDifferentialForms n ⟶ topFormSheaf X :=
  sheafifyLift <| PresheafOfModules.exteriorPowerDesc (R := X.left.presheaf) n
    (fun U => (functionalFormAlternating U.unop n).compLinearMap
      ((contraction X).val.app U).hom)
    fun _ _ i m => functionalForm_contraction_restrict i.unop.le m

attribute [local instance] Scheme.Modules.ringCatSheafSectionsCommRing in
/-- On a wedge of differentials `ω₁ ∧ ⋯ ∧ ωₙ` the map takes the form of the functionals `ωᵢ`. -/
theorem differentialsToTopForm_wedge {U : X.left.Opens} {n : ℕ}
    (ω : Fin n → Γ(X.hom.relativeDifferentialsSheaf, U)) :
    (differentialsToTopForm X n).app U (wedge (exteriorPower.ιMulti Γ(X.left, U) n ω)) =
      functionalForm fun i => (contraction X).app U (ω i) :=
  (Scheme.Modules.sheafifyLift_wedge _ U _).trans
    (ModuleCat.exteriorPower.desc_mk _ ω)

/-- **The form of `da₁ ∧ ⋯ ∧ daₙ` takes the value `det (vⱼ aᵢ)` on `v₁, …, vₙ`.** -/
theorem differentialsToTopForm_wedge_eval {U : X.left.Opens} {n : ℕ} (a : Fin n → Γ(X.left, U))
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    TopForm.eval ((differentialsToTopForm X n).app U (wedge (exteriorPower.ιMulti Γ(X.left, U) n
        fun i => X.hom.relativeDifferentialsSheafDerivation.d (X := op U) (a i)))) n W v =
      (Matrix.of fun i j =>
        vectorFieldApply (v j) (restrictSections X (W.2.trans inf_le_left) (a i))).det := by
  have h := (differentialsToTopForm_wedge fun i =>
    X.hom.relativeDifferentialsSheafDerivation.d (X := op U) (a i)).trans
      (congrArg functionalForm (funext fun i => contraction_d (a i)))
  refine (congrArg (fun η : TopForm X U => η.eval n W v) h).trans ?_
  exact functionalDet_self _ v

end ClassicalLanglands

end
