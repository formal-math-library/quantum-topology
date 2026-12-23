/-
The degrees of the structure 2-cells of a symmetric monoidal bicategory are constant.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Faces

/-!
# The degrees of the structure 2-cells

The pentagonator, the 2-unitors, the hexagonators and the syllepsis are modifications, so their
components at pointed objects have the same degree as the component at the unit object. These
degrees are invertible scalars of the unit object, one for each of the seven families.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace ComplementaryLemmas.UnitCoherence

open Pointed (point)

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  [UnitorMark U] [AssocMark U]

/-- The degree of the pentagonator. -/
def degπ (π : Pentagonator S) : (Scalar U.unit)ˣ :=
  degIso U.unit (π.app U.unit U.unit U.unit U.unit)

/-- The degree of the 2-unitor `λ`. -/
def degLambda (ν : TwoUnitors U) : (Scalar U.unit)ˣ := degIso U.unit (ν.lambda U.unit U.unit)

/-- The degree of the 2-unitor `μ`. -/
def degMu (ν : TwoUnitors U) : (Scalar U.unit)ˣ := degIso U.unit (ν.mu U.unit U.unit)

/-- The degree of the 2-unitor `ρ`. -/
def degRho (ν : TwoUnitors U) : (Scalar U.unit)ˣ := degIso U.unit (ν.rho U.unit U.unit)

section Braiding

variable {β : Braiding S} [BraidMark U β]

/-- The degree of the hexagonator `R`. -/
def degR (H : Hexagonators β) : (Scalar U.unit)ˣ :=
  degIso U.unit (H.hexR U.unit U.unit U.unit)

/-- The degree of the hexagonator `S`. -/
def degS (H : Hexagonators β) : (Scalar U.unit)ˣ :=
  degIso U.unit (H.hexS U.unit U.unit U.unit)

omit [AssocMark U] in
/-- The degree of the syllepsis. -/
def degσ (σ : Syllepsis β) : (Scalar U.unit)ˣ := degIso U.unit (σ.app U.unit U.unit)

end Braiding

section

variable {U}

/-- Isomorphisms of the same degree have inverses of the same degree. -/
theorem deg_inv_of_hom {I a b : M} [Pointed I a] [Pointed I b] {f g : a ⟶ b} [Marked I f]
    [Marked I g] {e : f ≅ g} {x : (Scalar I)ˣ} (h : deg I e.hom = x) :
    deg I e.inv = (x⁻¹ : (Scalar I)ˣ) :=
  Units.eq_inv_of_mul_eq_one_left (by rw [← h, deg_hom_mul_deg_inv])

variable (A B C D : M) [Pointed U.unit A] [Pointed U.unit B] [Pointed U.unit C] [Pointed U.unit D]

@[simp] theorem deg_pentagonator_hom (π : Pentagonator S) :
    deg U.unit (π.app A B C D).hom = degπ U π := by
  change deg U.unit _ = deg U.unit (π.app U.unit U.unit U.unit U.unit).hom
  have h := congrArg (deg U.unit) (π.naturality (point U.unit A) (point U.unit B)
    (point U.unit C) (point U.unit D))
  simpa [TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat] using h.symm

@[simp] theorem deg_pentagonator_inv (π : Pentagonator S) :
    deg U.unit (π.app A B C D).inv = ((degπ U π)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_pentagonator_hom A B C D π)

@[simp] theorem deg_lambda_hom (ν : TwoUnitors U) :
    deg U.unit (ν.lambda A B).hom = degLambda U ν := by
  change deg U.unit _ = deg U.unit (ν.lambda U.unit U.unit).hom
  have h := congrArg (deg U.unit) (ν.lambda_naturality (point U.unit A) (point U.unit B))
  simpa using h.symm

@[simp] theorem deg_lambda_inv (ν : TwoUnitors U) :
    deg U.unit (ν.lambda A B).inv = ((degLambda U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_lambda_hom A B ν)

@[simp] theorem deg_mu_hom (ν : TwoUnitors U) :
    deg U.unit (ν.mu A B).hom = degMu U ν := by
  change deg U.unit _ = deg U.unit (ν.mu U.unit U.unit).hom
  have h := congrArg (deg U.unit) (ν.mu_naturality (point U.unit A) (point U.unit B))
  simpa using h.symm

@[simp] theorem deg_mu_inv (ν : TwoUnitors U) :
    deg U.unit (ν.mu A B).inv = ((degMu U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_mu_hom A B ν)

@[simp] theorem deg_rho_hom (ν : TwoUnitors U) :
    deg U.unit (ν.rho A B).hom = degRho U ν := by
  change deg U.unit _ = deg U.unit (ν.rho U.unit U.unit).hom
  have h := congrArg (deg U.unit) (ν.rho_naturality (point U.unit A) (point U.unit B))
  simpa using h.symm

@[simp] theorem deg_rho_inv (ν : TwoUnitors U) :
    deg U.unit (ν.rho A B).inv = ((degRho U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_rho_hom A B ν)

@[simp] theorem deg_leftApp_hom (ν : TwoUnitors U) :
    deg U.unit (ν.leftApp A B).hom = ((degLambda U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_lambda_inv A B ν

@[simp] theorem deg_leftApp_inv (ν : TwoUnitors U) :
    deg U.unit (ν.leftApp A B).inv = degLambda U ν :=
  deg_lambda_hom A B ν

@[simp] theorem deg_middleApp_hom (ν : TwoUnitors U) :
    deg U.unit (ν.middleApp A B).hom = ((degMu U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_mu_inv A B ν

@[simp] theorem deg_middleApp_inv (ν : TwoUnitors U) :
    deg U.unit (ν.middleApp A B).inv = degMu U ν :=
  deg_mu_hom A B ν

@[simp] theorem deg_rightApp_hom (ν : TwoUnitors U) :
    deg U.unit (ν.rightApp A B).hom = ((degRho U ν)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_rho_inv A B ν

@[simp] theorem deg_rightApp_inv (ν : TwoUnitors U) :
    deg U.unit (ν.rightApp A B).inv = degRho U ν :=
  deg_rho_hom A B ν

variable {β : Braiding S} [BraidMark U β]

@[simp] theorem deg_hexR_hom (H : Hexagonators β) :
    deg U.unit (H.hexR A B C).hom = degR U H := by
  change deg U.unit _ = deg U.unit (H.hexR U.unit U.unit U.unit).hom
  have h := congrArg (deg U.unit) (H.hexR_naturality (point U.unit A) (point U.unit B)
    (point U.unit C))
  simpa using h.symm

@[simp] theorem deg_hexR_inv (H : Hexagonators β) :
    deg U.unit (H.hexR A B C).inv = ((degR U H)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_hexR_hom A B C H)

@[simp] theorem deg_hexS_hom (H : Hexagonators β) :
    deg U.unit (H.hexS A B C).hom = degS U H := by
  change deg U.unit _ = deg U.unit (H.hexS U.unit U.unit U.unit).hom
  have h := congrArg (deg U.unit) (H.hexS_naturality (point U.unit A) (point U.unit B)
    (point U.unit C))
  simpa using h.symm

@[simp] theorem deg_hexS_inv (H : Hexagonators β) :
    deg U.unit (H.hexS A B C).inv = ((degS U H)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_hexS_hom A B C H)

omit [AssocMark U] in
@[simp] theorem deg_syllepsis_hom (σ : Syllepsis β) :
    deg U.unit (σ.app A B).hom = degσ U σ := by
  change deg U.unit _ = deg U.unit (σ.app U.unit U.unit).hom
  have h := congrArg (deg U.unit) (σ.naturality (point U.unit A) (point U.unit B))
  simpa using h.symm

omit [AssocMark U] in
@[simp] theorem deg_syllepsis_inv (σ : Syllepsis β) :
    deg U.unit (σ.app A B).inv = ((degσ U σ)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_syllepsis_hom A B σ)

omit [AssocMark U] in
@[simp] theorem deg_fullTwistIso_hom (σ : Syllepsis β) :
    deg U.unit (σ.fullTwistIso A B).hom = degσ U σ := by
  simp [Syllepsis.fullTwistIso]

omit [AssocMark U] in
@[simp] theorem deg_fullTwistIso_inv (σ : Syllepsis β) :
    deg U.unit (σ.fullTwistIso A B).inv = ((degσ U σ)⁻¹ : (Scalar U.unit)ˣ) :=
  deg_inv_of_hom (deg_fullTwistIso_hom A B σ)

end

end ComplementaryLemmas.UnitCoherence
