import Canon.Lemmas.ClassicalLanglands.TopForm.TransposeCoordinates
import Mathlib.LinearAlgebra.Determinant

/-!
# Top forms in a chart are functions

In a chart with coordinates taking the value on the coordinate derivations identifies top forms on
every open inside the chart with functions: the inverse sends a function `a` to `a` times the
determinant in the coordinates.

## Main results

* `ClassicalLanglands.formCoordEquiv`: the linear equivalence.
* `ClassicalLanglands.formCoordEquiv_restrict`: it commutes with restriction.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

section Alternating

variable {A A' M M' : Type*} [CommRing A] [CommRing A'] [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A' M'] {n : ℕ}

/-- The determinant in a basis as a form of any degree: zero in the other degrees. -/
def detOfDegree (b : Module.Basis (Fin n) A M) (m : ℕ) : M [⋀^Fin m]→ₗ[A] A :=
  if h : m = n then b.det.domDomCongr (finCongr h.symm) else 0

lemma detOfDegree_self (b : Module.Basis (Fin n) A M) (v : Fin n → M) :
    detOfDegree b n v = b.det v := by
  rw [detOfDegree, dif_pos rfl]
  rfl

lemma map_detOfDegree (b : Module.Basis (Fin n) A M) (b' : Module.Basis (Fin n) A' M')
    (r : A →+* A') (g : M → M') (hr : ∀ v, r (b.det v) = b'.det fun j => g (v j)) (m : ℕ)
    (v : Fin m → M) : r (detOfDegree b m v) = detOfDegree b' m fun j => g (v j) := by
  by_cases hm : m = n
  · subst hm
    rw [detOfDegree_self, detOfDegree_self, hr]
  · rw [detOfDegree, detOfDegree, dif_neg hm, dif_neg hm]
    exact map_zero r

/-- For modules with bases whose determinants agree under restriction, the multiples of the
determinants are compatible forms with every value on the basis. -/
lemma exists_forms_of_bases {L : Type*} [Preorder L] {A M : L → Type*} [∀ U, CommRing (A U)]
    [∀ U, AddCommGroup (M U)] [∀ U, Module (A U) (M U)] {V : L}
    (b : ∀ U ≤ V, Module.Basis (Fin n) (A U) (M U)) (r : ∀ {U U' : L}, U' ≤ U → A U →+* A U')
    (hr : ∀ {U U' U'' : L} (h : U' ≤ U) (h' : U'' ≤ U') (a : A U), r h' (r h a) = r (h'.trans h) a)
    (hV : ∀ a : A V, r le_rfl a = a) (g : ∀ {U U' : L}, U' ≤ U → M U → M U')
    (hb : ∀ {U U' : L} (hU : U ≤ V) (h : U' ≤ U) (v : Fin n → M U),
      r h ((b U hU).det v) = (b U' (h.trans hU)).det fun j => g h (v j)) (a : A V) :
    ∃ ω : ∀ (m : ℕ) (U : L) (_ : U ≤ V), M U [⋀^Fin m]→ₗ[A U] A U,
      (∀ m (U U' : L) (hU : U ≤ V) (h : U' ≤ U) (v : Fin m → M U),
        r h (ω m U hU v) = ω m U' (h.trans hU) fun j => g h (v j)) ∧
      ω n V le_rfl (b V le_rfl) = a := by
  refine ⟨fun m U hU => r hU a • detOfDegree (b U hU) m, fun m U U' hU h v =>
    (map_mul (r h) _ _).trans (congrArg₂ (· * ·) (hr hU h a)
      (map_detOfDegree _ _ (r h) (g h) (hb hU h) m v)), ?_⟩
  rw [AlternatingMap.smul_apply, detOfDegree_self, (b V le_rfl).det_self, hV, smul_eq_mul, mul_one]

/-- The same for the families indexed by degrees and by the opens of a condition `P`. -/
private lemma exists_family_of_bases {L : Type*} [Preorder L] {A M : L → Type*}
    [∀ U, CommRing (A U)] [∀ U, AddCommGroup (M U)] [∀ U, Module (A U) (M U)] {V : L}
    {P : ℕ → L → Prop} (hP : ∀ {m U}, P m U → U ≤ V) (hn : P n V)
    (b : ∀ U ≤ V, Module.Basis (Fin n) (A U) (M U)) (r : ∀ {U U' : L}, U' ≤ U → A U →+* A U')
    (hr : ∀ {U U' U'' : L} (h : U' ≤ U) (h' : U'' ≤ U') (a : A U), r h' (r h a) = r (h'.trans h) a)
    (hV : ∀ a : A V, r le_rfl a = a) (g : ∀ {U U' : L}, U' ≤ U → M U → M U')
    (hb : ∀ {U U' : L} (hU : U ≤ V) (h : U' ≤ U) (v : Fin n → M U),
      r h ((b U hU).det v) = (b U' (h.trans hU)).det fun j => g h (v j))
    {e : Fin n → M V} (he : ⇑(b V le_rfl) = e) (a : A V) :
    ∃ η : {ω : ∀ i : Σ m : ℕ, {U : L // P m U}, M i.2.1 [⋀^Fin i.1]→ₗ[A i.2.1] A i.2.1 //
        ∀ (m : ℕ) (U U' : {U : L // P m U}) (h : U'.1 ≤ U.1) (v : Fin m → M U.1),
          r h (ω ⟨m, U⟩ v) = ω ⟨m, U'⟩ fun j => g h (v j)},
      η.1 ⟨n, V, hn⟩ e = a := by
  obtain ⟨ω, hω, ha⟩ := exists_forms_of_bases b r hr hV g hb a
  exact ⟨⟨fun i => ω i.1 i.2.1 (hP i.2.2), fun m U U' h v => hω m U.1 U'.1 (hP U.2) h v⟩,
    he ▸ ha⟩

end Alternating

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n)

/-- The coefficients of a vector field in the coordinate derivations. -/
lemma coordinateFieldBasis_repr {V : X.left.Opens} (hV : V ≤ W) (θ : vectorFields X V)
    (i : Fin n) :
    (coordinateFieldBasis hW c hV).repr θ i = vectorFieldApply θ (coordinateOn c hV i) := by
  let L : vectorFields X V →ₗ[Γ(X.left, V)] Γ(X.left, V) :=
    { toFun := fun η => vectorFieldApply η (coordinateOn c hV i)
      map_add' := fun _ _ => rfl
      map_smul' := fun a η => vectorFieldApply_smul a η _ }
  have h : (coordinateFieldBasis hW c hV).coord i = L :=
    (coordinateFieldBasis hW c hV).ext fun j =>
      ((coordinateFieldBasis hW c hV).repr_self_apply j i).trans
        (((congrArg (fun η => vectorFieldApply η (coordinateOn c hV i))
          (congrFun (coe_coordinateFieldBasis hW c hV) j)).trans
            (vectorFieldApply_coordinateField_coordinateOn hW c hV j i)).symm)
  exact LinearMap.congr_fun h θ

/-- The determinant in the coordinate derivations commutes with restriction. -/
lemma restrictSections_det {V V' : X.left.Opens} (hV : V ≤ W) (h : V' ≤ V)
    (v : Fin n → vectorFields X V) :
    restrictSections X h ((coordinateFieldBasis hW c hV).det v) =
      (coordinateFieldBasis hW c (h.trans hV)).det fun j => restrictVectorField h (v j) := by
  refine (congrArg (restrictSections X h)
    ((coordinateFieldBasis hW c hV).det_apply v)).trans ?_
  refine Eq.trans ?_ ((coordinateFieldBasis hW c (h.trans hV)).det_apply _).symm
  refine ((restrictSections X h).toRingHom.map_det _).trans (congrArg Matrix.det ?_)
  refine Matrix.ext fun i j => ?_
  refine (congrArg (restrictSections X h) (coordinateFieldBasis_repr hW c hV (v j) i)).trans ?_
  refine Eq.trans ?_ (coordinateFieldBasis_repr hW c (h.trans hV) _ i).symm
  exact (vectorFieldApply_restrict h (v j) (coordinateOn c hV i)).symm.trans
    (congrArg _ (restrictSections_restrictSections X hV h (c.coord i)))

/-- Forms in a chart take every value on the coordinate derivations. -/
theorem formCoord_surjective {V : X.left.Opens} (hV : V ≤ W) :
    Function.Surjective (formCoord hW c hn hV) := fun a =>
  exists_family_of_bases (A := fun U : X.left.Opens => Γ(X.left, U))
    (M := fun U => vectorFields X U) (P := fun m U => U ≤ V ⊓ dimensionLocus X m)
    (fun h => h.trans inf_le_left) (le_inf le_rfl (hV.trans hn))
    (fun _ hU => coordinateFieldBasis hW c (hU.trans hV))
    (fun h => (restrictSections X h).toRingHom) (restrictSections_restrictSections X)
    (restrictSections_self X V) restrictVectorField
    (fun hU h v => restrictSections_det hW c (hU.trans hV) h v) (coe_coordinateFieldBasis hW c hV) a

/-- **Top forms on an open of a chart are functions.** -/
def formCoordEquiv [Smooth X.hom] {V : X.left.Opens} (hV : V ≤ W) :
    TopForm X V ≃ₗ[Γ(X.left, V)] Γ(X.left, V) :=
  LinearEquiv.ofBijective
    { toFun := formCoord hW c hn hV
      map_add' := formCoord_add hW c hn hV
      map_smul' := formCoord_smul hW c hn hV }
    ⟨formCoord_injective hW c hn hV, formCoord_surjective hW c hn hV⟩

@[simp]
lemma formCoordEquiv_apply [Smooth X.hom] {V : X.left.Opens} (hV : V ≤ W) (η : TopForm X V) :
    formCoordEquiv hW c hn hV η = formCoord hW c hn hV η :=
  rfl

lemma formCoordEquiv_restrict [Smooth X.hom] {V V' : X.left.Opens} (hV : V ≤ W) (h : V' ≤ V)
    (η : TopForm X V) :
    formCoordEquiv hW c hn (h.trans hV) (TopForm.restrict h η) =
      restrictSections X h (formCoordEquiv hW c hn hV η) :=
  formCoord_restrict hW c hn hV h η

lemma formCoordEquiv_symm_restrict [Smooth X.hom] {V V' : X.left.Opens} (hV : V ≤ W) (h : V' ≤ V)
    (a : Γ(X.left, V)) :
    TopForm.restrict h ((formCoordEquiv hW c hn hV).symm a) =
      (formCoordEquiv hW c hn (h.trans hV)).symm (restrictSections X h a) := by
  apply (formCoordEquiv hW c hn (h.trans hV)).injective
  rw [LinearEquiv.apply_symm_apply, formCoordEquiv_restrict hW c hn hV h,
    LinearEquiv.apply_symm_apply]

end ClassicalLanglands
