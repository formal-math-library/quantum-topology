/-
Tangent vectors at the unit of an affine group scheme, with values in an algebra.
-/
import Canon.RingTheory.HopfAlgebra.Points
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Group

/-!
# Tangent vectors at the unit with values in an algebra

For an affine group scheme `G = Spec H` over `k` and a `k`-algebra `R`, a tangent vector at the
unit with values in `R` is a linear map `H → R` with the Leibniz rule at the counit; these are
the kernel of `G(R[ε]) → G(R)`, and the points of `G(R)` act on them by conjugation.

## Main definitions

* `HopfAlgebra.tangentSpace k H R`: the tangent vectors with values in `R`.
* `HopfAlgebra.tangentPoint`: the point of `G(R[ε])` of a tangent vector.
* `HopfAlgebra.tangentAdjoint`: the adjoint action of `G(R)`.
-/

noncomputable section

open Coalgebra WithConv TrivSqZeroExt

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {R : Type*} [CommRing R] [Algebra k R] {S : Type*} [CommRing S] [Algebra k S]

namespace Points

/-- The algebra map underlying a point. -/
def toAlgHom (g : Points k H R) : H →ₐ[k] R := (g : WithConv (H →ₐ[k] R)).ofConv

/-- The linear map underlying a point, in the convolution algebra. -/
def toConvForm (g : Points k H R) : WithConv (H →ₗ[k] R) := toConv g.toAlgHom.toLinearMap

/-- Points with the same underlying algebra map are equal. -/
theorem toAlgHom_injective : Function.Injective (toAlgHom (k := k) (H := H) (R := R)) :=
  fun _ _ h ↦ Units.ext (WithConv.ofConv_injective h)

/-- The unit point is the counit. -/
theorem toAlgHom_one_apply (h : H) :
    (1 : Points k H R).toAlgHom h = algebraMap k R (counit h) := rfl

/-- The algebra map of `ofAlgHom f` is `f`. -/
theorem toAlgHom_ofAlgHom (f : H →ₐ[k] R) : (Points.ofAlgHom k H f).toAlgHom = f :=
  AlgHom.ext fun _ ↦ rfl

/-- Every point comes from its algebra map. -/
theorem ofAlgHom_toAlgHom (g : Points k H R) : Points.ofAlgHom k H g.toAlgHom = g :=
  toAlgHom_injective (toAlgHom_ofAlgHom _)

/-- The algebra map of the image of a point. -/
theorem toAlgHom_pointsMap (φ : R →ₐ[k] S) (g : Points k H R) :
    (pointsMap k H φ g).toAlgHom = φ.comp g.toAlgHom := rfl

/-- The image of the point of an algebra map is the point of the composite. -/
theorem pointsMap_ofAlgHom (φ : R →ₐ[k] S) (f : H →ₐ[k] R) :
    pointsMap k H φ (Points.ofAlgHom k H f) = Points.ofAlgHom k H (φ.comp f) :=
  toAlgHom_injective (by rw [toAlgHom_pointsMap, toAlgHom_ofAlgHom, toAlgHom_ofAlgHom])

/-- The product of points is the convolution of linear maps. -/
theorem toConvForm_mul (g g' : Points k H R) :
    (g * g').toConvForm = g.toConvForm * g'.toConvForm := rfl

/-- The unit point is the unit of the convolution algebra. -/
theorem toConvForm_one : (1 : Points k H R).toConvForm = 1 := rfl

/-- Points with the same underlying linear map are equal. -/
theorem toConvForm_injective : Function.Injective (toConvForm (k := k) (H := H) (R := R)) :=
  fun _ _ h ↦ toAlgHom_injective (AlgHom.toLinearMap_injective (WithConv.toConv_injective h))

end Points

variable (k H R) in
/-- The tangent vectors at the unit of `Spec H` with values in `R`: the linear maps with the
Leibniz rule at the counit. -/
def tangentSpace : Submodule R (H →ₗ[k] R) where
  carrier := {D | ∀ a b : H,
    D (a * b) = algebraMap k R (counit a) * D b + D a * algebraMap k R (counit b)}
  zero_mem' a b := by simp
  add_mem' {D D'} hD hD' a b := by
    simp only [LinearMap.add_apply, hD a b, hD' a b]; ring
  smul_mem' r D hD a b := by
    simp only [LinearMap.smul_apply, hD a b, smul_eq_mul]; ring

/-- Tangent vectors vanish at one. -/
theorem tangentSpace_apply_one (D : tangentSpace k H R) : (D : H →ₗ[k] R) 1 = 0 := by
  simpa [Bialgebra.counit_one] using D.2 1 1

/-- The algebra map `H → R[ε]` of a tangent vector `D`: `h ↦ ε(h) + D(h) ε`. -/
def tangentAlgHom (D : tangentSpace k H R) : H →ₐ[k] DualNumber R where
  toFun h := inl (algebraMap k R (counit h)) + inr ((D : H →ₗ[k] R) h)
  map_one' := by simp [tangentSpace_apply_one]
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp [D.2 a b]; try ring)
  map_zero' := by simp
  map_add' a b := by simp only [map_add, inl_add, inr_add]; abel
  commutes' c := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl']) (by
    simp [Algebra.algebraMap_eq_smul_one,
      tangentSpace_apply_one])

@[simp]
theorem fst_tangentAlgHom (D : tangentSpace k H R) (h : H) :
    (tangentAlgHom D h).fst = algebraMap k R (counit h) := by simp [tangentAlgHom]

@[simp]
theorem snd_tangentAlgHom (D : tangentSpace k H R) (h : H) :
    (tangentAlgHom D h).snd = (D : H →ₗ[k] R) h := by simp [tangentAlgHom]

/-- The point of `G(R[ε])` of a tangent vector. -/
def tangentPoint (D : tangentSpace k H R) : Points k H (DualNumber R) :=
  Points.ofAlgHom k H (tangentAlgHom D)

variable (k R) in
/-- The reduction `R[ε] → R` at `ε = 0`, over `k`. -/
def fstAlgHom : DualNumber R →ₐ[k] R := TrivSqZeroExt.fstHom k R R

variable (k R) in
/-- The inclusion `R → R[ε]`, over `k`. -/
def inlAlgHom : R →ₐ[k] DualNumber R := TrivSqZeroExt.inlAlgHom k R R

@[simp]
theorem fstAlgHom_apply (x : DualNumber R) : fstAlgHom k R x = x.fst := rfl

@[simp]
theorem inlAlgHom_apply (r : R) : inlAlgHom k R r = inl r := rfl

/-- The value of the point of a tangent vector. -/
theorem toAlgHom_tangentPoint (D : tangentSpace k H R) :
    (tangentPoint D).toAlgHom = tangentAlgHom D := Points.toAlgHom_ofAlgHom _

/-- A tangent vector is determined by its point. -/
theorem tangentPoint_injective : Function.Injective (tangentPoint (k := k) (H := H) (R := R)) := by
  intro D D' h
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  have := congrArg (fun g ↦ ((g : Points k H (DualNumber R)).toAlgHom x).snd) h
  simpa [toAlgHom_tangentPoint] using this

/-- A point of `G(R[ε])` over the unit of `G(R)` comes from a tangent vector. -/
theorem exists_tangentPoint_eq {g : Points k H (DualNumber R)}
    (hg : pointsMap k H (fstAlgHom k R) g = 1) : ∃ D, tangentPoint D = g := by
  have h0 : ∀ x, (g.toAlgHom x).fst = algebraMap k R (counit x) := fun x ↦
    congrArg (fun p ↦ (p : Points k H R).toAlgHom x) hg
  refine ⟨⟨(TrivSqZeroExt.sndHom R R).restrictScalars k ∘ₗ g.toAlgHom.toLinearMap,
    fun a b ↦ ?_⟩, ?_⟩
  · simp [h0]; try ring
  · refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_)
    · simp [toAlgHom_tangentPoint, h0]
    · simp [toAlgHom_tangentPoint]

/-- Adding tangent vectors multiplies their points. -/
theorem tangentPoint_add (D D' : tangentSpace k H R) :
    tangentPoint (D + D') = tangentPoint D * tangentPoint D' := by
  let J (f : H →ₗ[k] R) : WithConv (H →ₗ[k] DualNumber R) :=
    toConv ((TrivSqZeroExt.inrHom R R).restrictScalars k ∘ₗ f)
  have hlin (E : tangentSpace k H R) : (tangentPoint E).toConvForm = 1 + J E := by
    refine WithConv.ext (LinearMap.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_) <;>
      simp [Points.toConvForm, toAlgHom_tangentPoint, J, TrivSqZeroExt.algebraMap_eq_inl']
  have hJ : J D * J D' = 0 := by
    refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
    simp [(ℛ k x).convMul_apply, J]
  refine Points.toConvForm_injective ?_
  have hadd : J (D + D' : tangentSpace k H R) = J D + J D' := by
    refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
    simp [J, add_smul]
  rw [Points.toConvForm_mul, hlin, hlin, hlin, hadd, mul_add, add_mul, add_mul, one_mul,
    one_mul, mul_one, hJ, add_zero]
  abel

/-- The zero tangent vector gives the unit. -/
theorem tangentPoint_zero : tangentPoint (0 : tangentSpace k H R) = 1 := by
  have h := tangentPoint_add (0 : tangentSpace k H R) 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

/-- A sum of tangent vectors over a list gives the product of their points. -/
theorem tangentPoint_list_sum {α : Type*} (l : List α) (f : α → tangentSpace k H R) :
    tangentPoint (l.map f).sum = (l.map fun i ↦ tangentPoint (f i)).prod := by
  induction l with
  | nil => simp [tangentPoint_zero]
  | cons a l ih => simp [tangentPoint_add, ih]

variable (k) in
/-- The endomorphism `ε ↦ r ε` of `R[ε]`, over `k`. -/
def scaleAlgHom (r : R) : DualNumber R →ₐ[k] DualNumber R :=
  (TrivSqZeroExt.map (r • LinearMap.id)).restrictScalars k

/-- Scaling a tangent vector scales `ε`. -/
theorem tangentPoint_smul (r : R) (D : tangentSpace k H R) :
    tangentPoint (r • D) = pointsMap k H (scaleAlgHom k r) (tangentPoint D) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_) <;>
    simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, scaleAlgHom]

/-- The action of `g ∈ G(R)` on tangent vectors, by conjugation in `G(R[ε])`, exists. -/
theorem exists_tangentPoint_eq_conj (g : Points k H R) (D : tangentSpace k H R) :
    ∃ D', tangentPoint D' = pointsMap k H (inlAlgHom k R) g * tangentPoint D *
      (pointsMap k H (inlAlgHom k R) g)⁻¹ := by
  refine exists_tangentPoint_eq ?_
  have h1 : pointsMap k H (fstAlgHom k R) (tangentPoint D) = 1 :=
    Points.toAlgHom_injective (AlgHom.ext fun x ↦ by
      simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, Points.toAlgHom_one_apply])
  simp [map_mul, map_inv, h1]

/-- The adjoint action of a point `g ∈ G(R)` on the tangent vectors with values in `R`. -/
def tangentAdjoint (g : Points k H R) : tangentSpace k H R →ₗ[R] tangentSpace k H R where
  toFun D := (exists_tangentPoint_eq_conj g D).choose
  map_add' D D' := tangentPoint_injective <| by
    rw [(exists_tangentPoint_eq_conj g _).choose_spec, tangentPoint_add, tangentPoint_add,
      (exists_tangentPoint_eq_conj g D).choose_spec,
      (exists_tangentPoint_eq_conj g D').choose_spec]
    group
  map_smul' r D := tangentPoint_injective <| by
    have hfix : pointsMap k H (scaleAlgHom k r) (pointsMap k H (inlAlgHom k R) g) =
        pointsMap k H (inlAlgHom k R) g :=
      Points.toAlgHom_injective (AlgHom.ext fun x ↦ TrivSqZeroExt.ext
        (by simp [Points.toAlgHom_pointsMap, scaleAlgHom])
        (by simp [Points.toAlgHom_pointsMap, scaleAlgHom]))
    rw [(exists_tangentPoint_eq_conj g _).choose_spec, RingHom.id_apply, tangentPoint_smul,
      tangentPoint_smul, (exists_tangentPoint_eq_conj g D).choose_spec, map_mul, map_mul,
      map_inv, hfix]

/-- The defining equation of the adjoint action. -/
theorem tangentPoint_tangentAdjoint (g : Points k H R) (D : tangentSpace k H R) :
    tangentPoint (tangentAdjoint g D) = pointsMap k H (inlAlgHom k R) g * tangentPoint D *
      (pointsMap k H (inlAlgHom k R) g)⁻¹ :=
  (exists_tangentPoint_eq_conj g D).choose_spec

/-- The adjoint action is multiplicative. -/
theorem tangentAdjoint_mul (g g' : Points k H R) :
    tangentAdjoint (g * g') = tangentAdjoint g ∘ₗ tangentAdjoint g' := by
  refine LinearMap.ext fun D ↦ tangentPoint_injective ?_
  simp only [LinearMap.comp_apply, tangentPoint_tangentAdjoint, map_mul]
  group

/-- The unit acts trivially. -/
theorem tangentAdjoint_one : tangentAdjoint (1 : Points k H R) = LinearMap.id := by
  refine LinearMap.ext fun D ↦ tangentPoint_injective ?_
  simp [tangentPoint_tangentAdjoint]

/-- The image of a tangent vector along a map of algebras. -/
def tangentBaseChange (φ : R →ₐ[k] S) (D : tangentSpace k H R) : tangentSpace k H S :=
  ⟨φ.toLinearMap ∘ₗ (D : H →ₗ[k] R), fun a b ↦ by simp [D.2 a b]⟩

/-- The adjoint action commutes with maps of algebras. -/
theorem tangentMap_tangentAdjoint (φ : R →ₐ[k] S) (g : Points k H R) (D : tangentSpace k H R) :
    tangentBaseChange φ (tangentAdjoint g D) = tangentAdjoint (pointsMap k H φ g) (tangentBaseChange φ D) := by
  let ψ : DualNumber R →ₐ[k] DualNumber S := DualNumber.lift
    ⟨((inlAlgHom k S).comp φ, DualNumber.eps), DualNumber.eps_mul_eps, fun _ ↦ Commute.all _ _⟩
  have hψ (x : DualNumber R) : ψ x = inl (φ x.fst) + inr (φ x.snd) :=
    TrivSqZeroExt.ext (by simp [ψ, DualNumber.lift_apply_apply]) (by
      simp [ψ, DualNumber.lift_apply_apply])
  have hT (E : tangentSpace k H R) :
      pointsMap k H ψ (tangentPoint E) = tangentPoint (tangentBaseChange φ E) := by
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ TrivSqZeroExt.ext ?_ ?_) <;>
      simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, hψ, tangentBaseChange]
  have hg : pointsMap k H ψ (pointsMap k H (inlAlgHom k R) g) =
      pointsMap k H (inlAlgHom k S) (pointsMap k H φ g) := by
    refine Points.toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    simp [Points.toAlgHom_pointsMap, hψ]
  apply tangentPoint_injective
  rw [← hT, tangentPoint_tangentAdjoint, tangentPoint_tangentAdjoint, map_mul, map_mul, map_inv,
    hg, hT]

end HopfAlgebra
