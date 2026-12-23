import Canon.Lemmas.ClassicalLanglands.TopForm.CoordinateChart
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameIso
import Canon.Lemmas.ClassicalLanglands.TopForm.KaehlerFrame
import Canon.Lemmas.ClassicalLanglands.TopForm.KaehlerMap
import Canon.Lemmas.ClassicalLanglands.TopForm.Parts

/-!
# Top forms are the sections of the top exterior power of the Kähler differentials

On the part of dimension `n` of a scheme over any ring the sheaf of top forms is the `n`-th exterior
power of the sheaf of Kähler differentials: `da₁ ∧ ⋯ ∧ daₙ` corresponds to the form with value
`det (vⱼ aᵢ)` on `v₁, …, vₙ`.

## Main results

* `ClassicalLanglands.kaehlerEquivTopForm`: the linear equivalence on the sections over an open of
  the part of dimension `n`.
* `ClassicalLanglands.topFormEquivKaehler`: the equivalence on the sections over any open.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

open CurveBridge Scheme.Modules

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {n : ℕ} {U : X.left.Opens}

attribute [local instance] sectionsAlgebra

/-- Over the part of dimension `n` the map from the exterior power of the Kähler differentials to
the top forms is bijective. -/
theorem bijective_differentialsToTopForm (hU : U ≤ dimensionLocus X n) :
    Function.Bijective ((differentialsToTopForm X n).app U) := by
  refine bijective_app_of_nhds _ fun x hx => ?_
  obtain ⟨W, hWU, hxW, hW, ⟨c⟩⟩ := exists_coordinateSystem_of_mem_dimensionLocus hx (hU hx)
  refine ⟨W, hxW, fun V hV => (isFrame_topDifferentialForm hW c).bijective_app _
    (isFrame_topForm hW c (hWU.trans hU) ?_) hV⟩
  refine (differentialsToTopForm_wedge_eval c.coord ⟨W, le_inf le_rfl (hWU.trans hU)⟩ _).trans
    ((congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans Matrix.det_one)
  exact (congrFun (valuesOnCoordinates_fieldAlongCoordinate hW c le_rfl j) i).trans
    (Pi.single_apply j 1 i)

/-- **Top forms are the sections of the top exterior power of the Kähler differentials**, over an
open of the part of dimension `n` of a scheme over any ring. -/
def kaehlerEquivTopForm (hU : U ≤ dimensionLocus X n) :
    Γ(X.hom.relativeDifferentialForms n, U) ≃ₗ[Γ(X.left, U)] TopForm X U :=
  .ofBijective ((differentialsToTopForm X n).val.app (op U)).hom
    (bijective_differentialsToTopForm hU)

/-- The equivalence takes `da₁ ∧ ⋯ ∧ daₙ` to the form with value `det (vⱼ aᵢ)` on `v₁, …, vₙ`. -/
theorem kaehlerEquivTopForm_wedge_eval (hU : U ≤ dimensionLocus X n) (a : Fin n → Γ(X.left, U))
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X n}) (v : Fin n → vectorFields X W.1) :
    (kaehlerEquivTopForm hU (wedge (exteriorPower.ιMulti Γ(X.left, U) n fun i =>
        X.hom.relativeDifferentialsSheafDerivation.d (X := op U) (a i)))).eval n W v =
      (Matrix.of fun i j =>
        vectorFieldApply (v j) (restrictSections X (W.2.trans inf_le_left) (a i))).det :=
  differentialsToTopForm_wedge_eval a W v

/-- The equivalence commutes with restriction. -/
theorem kaehlerEquivTopForm_restrict (hU : U ≤ dimensionLocus X n) {V : X.left.Opens} (h : V ≤ U)
    (ω : Γ(X.hom.relativeDifferentialForms n, U)) :
    kaehlerEquivTopForm (h.trans hU) (sectionRes _ h ω) =
      TopForm.restrict h (kaehlerEquivTopForm hU ω) :=
  PresheafOfModules.naturality_apply (differentialsToTopForm X n).val (homOfLE h).op ω

variable (X U) in
/-- **Top forms over any open** are the families of sections of the `n`-th exterior powers of the
Kähler differentials over its parts of dimension `n`. -/
def topFormEquivKaehler : TopForm X U ≃+
    ∀ n, Γ(X.hom.relativeDifferentialForms n, U ⊓ dimensionLocus X n) :=
  .ofBijective (AddMonoidHom.mk' (fun η n => (kaehlerEquivTopForm inf_le_right).symm
      (TopForm.restrict inf_le_left η)) fun η η' => funext fun n => by simp)
    ((Equiv.piCongrRight fun n => (kaehlerEquivTopForm (X := X) (n := n) (U := U ⊓
      dimensionLocus X n) inf_le_right).symm.toEquiv).bijective.comp (bijective_restrict_parts X U))

/-- On the part of dimension `n` this is the equivalence above. -/
theorem kaehlerEquivTopForm_topFormEquivKaehler (η : TopForm X U) (n : ℕ) :
    kaehlerEquivTopForm inf_le_right (topFormEquivKaehler X U η n) =
      TopForm.restrict inf_le_left η :=
  (kaehlerEquivTopForm inf_le_right).apply_symm_apply _

/-- The equivalence over any open respects the products with functions. -/
theorem topFormEquivKaehler_smul (a : Γ(X.left, U)) (η : TopForm X U) (n : ℕ) :
    topFormEquivKaehler X U (a • η) n =
      restrictSections X (inf_le_left : U ⊓ dimensionLocus X n ≤ U) a •
        topFormEquivKaehler X U η n := by
  refine (kaehlerEquivTopForm inf_le_right).injective ?_
  rw [LinearEquiv.map_smul, kaehlerEquivTopForm_topFormEquivKaehler,
    kaehlerEquivTopForm_topFormEquivKaehler]
  exact TopForm.restrict_smul inf_le_left a η

/-- The equivalence over any open commutes with restriction. -/
theorem topFormEquivKaehler_restrict {V : X.left.Opens} (h : V ≤ U) (η : TopForm X U) (n : ℕ) :
    topFormEquivKaehler X V (TopForm.restrict h η) n =
      sectionRes _ (inf_le_inf_right _ h) (topFormEquivKaehler X U η n) := by
  refine (kaehlerEquivTopForm inf_le_right).injective ?_
  rw [kaehlerEquivTopForm_topFormEquivKaehler, kaehlerEquivTopForm_restrict inf_le_right,
    kaehlerEquivTopForm_topFormEquivKaehler]
  rfl

end ClassicalLanglands
