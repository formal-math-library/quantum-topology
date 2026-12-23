import Canon.LanglandsSatake.Torus.TwistedExterior

/-!
# Tests for the twisted exterior product and the convolution of families of stalks
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open CategoryTheory MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.TwistedExteriorTests

open scoped Classical
open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A tensor product with a zero left factor is zero. -/
theorem isZero_tensor_left {A : ModuleCat.{u} k} (hA : IsZero A) (B : ModuleCat.{u} k) :
    IsZero (A ⊗ B) := by
  have := ModuleCat.subsingleton_of_isZero hA
  exact @ModuleCat.isZero_of_subsingleton k _ _ (inferInstanceAs (Subsingleton (TensorProduct k A B)))

/-- A tensor product with a zero right factor is zero. -/
theorem isZero_tensor_right (A : ModuleCat.{u} k) {B : ModuleCat.{u} k} (hB : IsZero B) :
    IsZero (A ⊗ B) := by
  have := ModuleCat.subsingleton_of_isZero hB
  exact @ModuleCat.isZero_of_subsingleton k _ _ (inferInstanceAs (Subsingleton (TensorProduct k A B)))

/-! ### Tests -/

/-- The twisted product of two delta families is concentrated at the classes over their points. -/
theorem isZero_twistedExterior_delta {a b : TorusGrassmannianPoints k M} {q : TwistedPoints k M}
    (h : q ≠ TwistedPoints.ofPair a b) :
    IsZero (twistedExterior ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) q) := by
  by_cases ha : TwistedPoints.basePoint q = a
  · have hb : TwistedPoints.fibrePoint q ≠ b := fun hb => h (TwistedPoints.ext
      (ha.trans (TwistedPoints.basePoint_ofPair a b).symm)
      (hb.trans (TwistedPoints.fibrePoint_ofPair a b).symm))
    exact isZero_tensor_right _ (GradedObject.isInitialSingleObjApply b _ _ hb).isZero
  · exact isZero_tensor_left (GradedObject.isInitialSingleObjApply a _ _ ha).isZero _

/-- The twisted product of delta families at `a` and `b` is a line over their point. -/
theorem nonempty_twistedExterior_delta (a b : TorusGrassmannianPoints k M) :
    Nonempty (twistedExterior ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) (TwistedPoints.ofPair a b) ≅
      𝟙_ (ModuleCat.{u} k)) :=
  ⟨tensorIso (GradedObject.singleObjApplyIsoOfEq a _ _ (TwistedPoints.basePoint_ofPair a b))
    (GradedObject.singleObjApplyIsoOfEq b _ _ (TwistedPoints.fibrePoint_ofPair a b)) ≪≫ λ_ _⟩

/-- Convolving delta families at `a` and `b` gives nothing away from `a + b`. -/
theorem isZero_convolution_delta {a b y : TorusGrassmannianPoints k M} (h : y ≠ a + b) :
    IsZero (convolution ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) y) := by
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
  refine (isZero_twistedExterior_delta fun he => h ?_).eq_of_src _ _
  rw [← hq, he, TwistedPoints.convolutionMap_ofPair]

/-- Convolving delta families at `a` and `b` gives the ground field at `a + b`. -/
theorem nonempty_convolution_delta (a b : TorusGrassmannianPoints k M) :
    Nonempty (convolution ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k))) (a + b) ≅ 𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨e⟩ := nonempty_twistedExterior_delta a b
  refine ⟨Iso.trans
    { hom := GradedObject.descMapObj _ _ fun q _ =>
        if h : q = TwistedPoints.ofPair a b then eqToHom (by rw [h]) else 0
      inv := (twistedExterior ((GradedObject.single a).obj (𝟙_ (ModuleCat.{u} k)))
      ((GradedObject.single b).obj (𝟙_ (ModuleCat.{u} k)))).ιMapObj TwistedPoints.convolutionMap
        (TwistedPoints.ofPair a b) (a + b) (TwistedPoints.convolutionMap_ofPair a b)
      hom_inv_id := ?_
      inv_hom_id := ?_ } e⟩
  · refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ?_
    by_cases h : q = TwistedPoints.ofPair a b
    · subst h
      simp
    · exact (isZero_twistedExterior_delta h).eq_of_src _ _
  · simp

/-- A point of the twisted product over `y` with first projection `a` has second `y - a`. -/
theorem sub_basePoint_eq {y : TorusGrassmannianPoints k M} {q : TwistedPoints k M}
    (h : TwistedPoints.convolutionMap q = y) :
    y - TwistedPoints.basePoint q = TwistedPoints.fibrePoint q := by
  subst h
  rw [TwistedPoints.convolutionMap_eq, add_sub_cancel_left]

/-- The points of the twisted product over `y` are given by their first projection. -/
def fibreEquiv (y : TorusGrassmannianPoints k M) :
    {q : TwistedPoints k M // TwistedPoints.convolutionMap q = y} ≃
      TorusGrassmannianPoints k M where
  toFun q := TwistedPoints.basePoint q.1
  invFun a := ⟨TwistedPoints.ofPair a (y - a),
    (TwistedPoints.convolutionMap_ofPair _ _).trans (add_sub_cancel a y)⟩
  left_inv q := Subtype.ext (TwistedPoints.ext (TwistedPoints.basePoint_ofPair _ _)
    ((TwistedPoints.fibrePoint_ofPair _ _).trans (sub_basePoint_eq q.2)))
  right_inv a := TwistedPoints.basePoint_ofPair a _

/-- For arbitrary families the convolution at `y` is the sum of `A a ⊗ B (y - a)`, each
decomposition of `y` counted once. -/
theorem nonempty_convolution_iso_sum (A B : Stalks k M) (y : TorusGrassmannianPoints k M) :
    Nonempty (convolution A B y ≅ ∐ fun a => A a ⊗ B (y - a)) :=
  ⟨Sigma.whiskerEquiv
    (f := fun q : {q : TwistedPoints k M // TwistedPoints.convolutionMap q = y} =>
      twistedExterior A B q.1)
    (g := fun a => A a ⊗ B (y - a)) (fibreEquiv y) fun q =>
    tensorIso (Iso.refl _) (eqToIso (congrArg B (sub_basePoint_eq q.2)))⟩

end LanglandsSatake.TwistedExteriorTests

end
