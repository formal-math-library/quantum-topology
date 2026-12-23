import Canon.AlgebraicGeometry.Group.Representation
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.Checks.ReductivePoints.Subgroups
import Canon.Lemmas.Hopf.ReductivePoints.Matrices
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Unipotent points and the representations of a complex affine group

Let `H` be the algebra of functions of an affine group over the complex numbers. A complex point is
unipotent if translation by it is locally unipotent on `H`. It then acts unipotently on every
representation of the functor of points of finite dimension. A matrix of functions whose values at
the points multiply as matrices gives a representation on columns.

## Main definitions

* `Checks.ReductivePoints.coaction ρ`: the coaction of `H` that a representation gives.
* `Checks.ReductivePoints.columns`: the representation on columns.

## Main results

* `Checks.ReductivePoints.isNilpotent_apply_sub_one`: unipotent points act unipotently.
-/

open CategoryTheory TensorProduct WithConv HopfPoint AffineGroup

noncomputable section

namespace Checks.ReductivePoints

section Representation

open AlgebraicGeometry.AffineGroupScheme

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation (points ℂ H) V)

/-- The coaction of the algebra of functions that a representation gives: the action of the
universal point. -/
def coaction : V →ₗ[ℂ] H ⊗[ℂ] V :=
  ((ρ.app (.of ℂ H)).hom (Points.of (AlgHom.id ℂ H))).1.restrictScalars ℂ ∘ₗ
    TensorProduct.mk ℂ H V 1

/-- A point acts by its values on the coaction. -/
theorem apply_one_tmul {R : Type} [CommRing R] [Algebra ℂ R] (x : Points ℂ H R) (v : V) :
    ((ρ.app (.of ℂ R)).hom x).1 (1 ⊗ₜ v) = x.hom.toLinearMap.rTensor V (coaction ρ v) := by
  have h := congrArg (fun f => f.hom (Points.of (AlgHom.id ℂ H)))
    (ρ.naturality (CommAlgCat.ofHom x.hom))
  have h' := LinearMap.congr_fun (congrArg Units.val h) (1 ⊗ₜ v)
  refine h'.trans ?_
  exact (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

/-- The action of a complex point on the space of a representation. -/
def action (g : Points ℂ H ℂ) : Module.End ℂ V :=
  (TensorProduct.lid ℂ V).toLinearMap ∘ₗ g.hom.toLinearMap.rTensor V ∘ₗ coaction ρ

/-- A complex point acts on every extension of scalars by its action on the space. -/
theorem apply_map_one_tmul (g : Points ℂ H ℂ) {R : Type} [CommRing R] [Algebra ℂ R] (v : V) :
    ((ρ.app (.of ℂ R)).hom (Points.map (Algebra.ofId ℂ R) g)).1 (1 ⊗ₜ v) = 1 ⊗ₜ action ρ g v := by
  have key (z : H ⊗[ℂ] V) :
      (Points.map (Algebra.ofId ℂ R) g).hom.toLinearMap.rTensor V z =
        1 ⊗ₜ TensorProduct.lid ℂ V (g.hom.toLinearMap.rTensor V z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
    | tmul x y => simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_tmul]
  exact (apply_one_tmul ρ _ v).trans (key _)

/-- The coaction carries the action of a complex point to the translation by it. -/
theorem coaction_action (g : Points ℂ H ℂ) (v : V) :
    coaction ρ (action ρ g v) = (translate g.hom).toLinearMap.rTensor V (coaction ρ v) := by
  let x : Points ℂ H H := .of (AlgHom.id ℂ H)
  have e : (x * Points.map (Algebra.ofId ℂ H) g).hom = translate g.hom := by
    refine AlgHom.ext fun a => ?_
    rw [Points.mul_hom, translate, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply]
    induction Bialgebra.comulAlgHom ℂ H a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y z => simp [x, Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  have h := LinearMap.congr_fun (congrArg Units.val
    (map_mul (ρ.app (.of ℂ H)).hom x (Points.map (Algebra.ofId ℂ H) g))) (1 ⊗ₜ v)
  have h' := (apply_one_tmul ρ (x * Points.map (Algebra.ofId ℂ H) g) v).symm.trans h
  rw [e] at h'
  refine (h'.trans ?_).symm
  exact congrArg ((ρ.app (.of ℂ H)).hom x).1 (apply_map_one_tmul ρ g v)

/-- The coaction is injective. -/
theorem coaction_injective : Function.Injective (coaction ρ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := apply_one_tmul ρ (1 : Points ℂ H ℂ) v
  rw [hv, map_zero] at h
  have h' : (1 : ℂ) ⊗ₜ[ℂ] v = 0 := (LinearMap.congr_fun (congrArg Units.val
    (map_one (ρ.app (.of ℂ ℂ)).hom)) (1 ⊗ₜ v)).symm.trans h
  simpa using congrArg (TensorProduct.lid ℂ V) h'

/-- A unipotent point acts unipotently on every representation of finite dimension. -/
theorem isNilpotent_apply_sub_one [Module.Finite ℂ V] {g : Points ℂ H ℂ}
    (hg : ∀ a : H, ∃ k : ℕ, (((translate g.hom).toLinearMap - 1) ^ k) a = 0) {R : Type} [CommRing R]
    [Algebra ℂ R] :
    IsNilpotent (((ρ.app (.of ℂ R)).hom (Points.map (Algebra.ofId ℂ R) g)).1 - 1) := by
  let τ : Module.End ℂ H := (translate g.hom).toLinearMap - 1
  have hadd (m n : ℕ) (z : H ⊗[ℂ] V) :
      (τ ^ (m + n)).rTensor V z = (τ ^ m).rTensor V ((τ ^ n).rTensor V z) := by
    rw [pow_add, LinearMap.rTensor_mul, Module.End.mul_apply]
  have hτ (z : H ⊗[ℂ] V) : ∃ k : ℕ, (τ ^ k).rTensor V z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by rw [map_add, hadd k l y, hl, add_comm k l, hadd l k x, hk, map_zero,
        map_zero, add_zero]⟩
    | tmul a v =>
      obtain ⟨k, hk⟩ := hg a
      exact ⟨k, by rw [LinearMap.rTensor_tmul, hk, zero_tmul]⟩
  have hstep (k : ℕ) (v : V) :
      coaction ρ (((action ρ g - 1) ^ k) v) = (τ ^ k).rTensor V (coaction ρ v) := by
    induction k generalizing v with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, LinearMap.rTensor_mul,
        Module.End.mul_apply, LinearMap.sub_apply, map_sub, coaction_action, LinearMap.rTensor_sub]
      simp [Module.End.one_eq_id]
  have hnil : IsNilpotent (action ρ g - 1) := Module.End.isNilpotent_iff_of_finite.2 fun v => by
    obtain ⟨k, hk⟩ := hτ (coaction ρ v)
    exact ⟨k, coaction_injective ρ ((hstep k v).trans (hk.trans (map_zero _).symm))⟩
  have e : ((ρ.app (.of ℂ R)).hom (Points.map (Algebra.ofId ℂ R) g)).1 - 1 =
      Module.End.baseChangeHom ℂ R V (action ρ g - 1) := by
    rw [map_sub, map_one]
    congr 1
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r v =>
      have hr : r ⊗ₜ[ℂ] v = r • ((1 : R) ⊗ₜ[ℂ] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul]
      exact congrArg (r • ·) (apply_map_one_tmul ρ g v)
  exact e ▸ hnil.map _

end Representation

section Matrices

open AlgebraicGeometry.AffineGroupScheme Module.GeneralLinearBasis

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.Smooth ℂ H] {n : ℕ}
  {c : Matrix (Fin n) (Fin n) H}

/-- The entries of the matrix of a product of points, with values in any algebra. -/
theorem map_point_mul (hc : IsPointMatrix c) {R : Type} [CommRing R] [Algebra ℂ R]
    (g h : Points ℂ H R) : c.map (g * h).hom = c.map g.hom * c.map h.hom := by
  ext i j
  let t : H ⊗[ℂ] H := Bialgebra.comulAlgHom ℂ H (c i j) - ∑ k, c i k ⊗ₜ c k j
  have e {R' : Type} [CommRing R'] [Algebra ℂ R'] (g h : Points ℂ H R') :
      Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map g.hom h.hom t) =
        (g * h).hom (c i j) - ∑ k, g.hom (c i k) * h.hom (c k j) := by
    simp only [t, map_sub, map_sum, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    rfl
  have h0 (f : H →ₐ[ℂ] R) (a : H) (ha : ∀ p ∈ (Set.univ : Set (H →ₐ[ℂ] ℂ)), p a = 0) : f a = 0 := by
    rw [eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun p => ha p trivial, map_zero]
  have := lmul_map_eq_zero (h0 g.hom) (h0 h.hom) (t := t) fun p _ q _ => (e (.of p) (.of q)).trans
    (sub_eq_zero.2 (congrFun (congrFun (hc.map_point_mul (toConv p) (toConv q)) i) j))
  exact sub_eq_zero.1 ((e g h).symm.trans this)

/-- The matrix of a point with values in an algebra, an invertible matrix. -/
def pointMatrix (hc : IsPointMatrix c) (R : Type) [CommRing R] [Algebra ℂ R] :
    Points ℂ H R →* (Matrix (Fin n) (Fin n) R)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => c.map g.hom
      map_one' := by
        ext i j
        have h := congrArg (algebraMap ℂ R) (congrFun (congrFun hc.map_point_one i) j)
        refine (Points.one_hom_apply (c i j)).trans (h.trans ?_)
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := map_point_mul hc }

/-- The action of a point on columns with entries in an algebra. -/
def columnsHom (hc : IsPointMatrix c) (R : Type) [CommRing R] [Algebra ℂ R] :
    Points ℂ H R →* LinearMap.GeneralLinearGroup R (R ⊗[ℂ] (Fin n → ℂ)) :=
  (matEquiv (Pi.basisFun ℂ (Fin n)) R).symm.toMonoidHom.comp (pointMatrix hc R)

/-- The matrix of the action of a point on columns is the matrix of the point. -/
theorem matEquiv_columnsHom (hc : IsPointMatrix c) (R : Type) [CommRing R] [Algebra ℂ R]
    (g : Points ℂ H R) :
    matEquiv (Pi.basisFun ℂ (Fin n)) R (columnsHom hc R g) = pointMatrix hc R g :=
  (matEquiv (Pi.basisFun ℂ (Fin n)) R).apply_symm_apply _

/-- The matrix of an automorphism in the basis of the columns. -/
theorem val_matEquiv (R : Type) [CommRing R] [Algebra ℂ R]
    (T : (Module.End R (R ⊗[ℂ] (Fin n → ℂ)))ˣ) : (matEquiv (Pi.basisFun ℂ (Fin n)) R T).1 =
      LinearMap.toMatrixAlgEquiv ((Pi.basisFun ℂ (Fin n)).baseChange R) T.1 :=
  rfl

/-- A point whose action on columns is unipotent has a unipotent matrix. -/
theorem isNilpotent_map_sub_one (hc : IsPointMatrix c) {R : Type} [CommRing R] [Algebra ℂ R]
    {g : Points ℂ H R} (hg : IsNilpotent ((columnsHom hc R g).1 - 1)) :
    IsNilpotent (c.map g.hom - 1) := by
  let T : Module.End R (R ⊗[ℂ] (Fin n → ℂ)) := (columnsHom hc R g).1
  have h : IsNilpotent (T - 1) := hg
  have h' := h.map (LinearMap.toMatrixAlgEquiv ((Pi.basisFun ℂ (Fin n)).baseChange R))
  have e : LinearMap.toMatrixAlgEquiv ((Pi.basisFun ℂ (Fin n)).baseChange R) T = c.map g.hom := by
    rw [← val_matEquiv, matEquiv_columnsHom]
    rfl
  have h₂ : LinearMap.toMatrixAlgEquiv ((Pi.basisFun ℂ (Fin n)).baseChange R) (T - 1) =
      c.map g.hom - 1 :=
    (map_sub (LinearMap.toMatrixAlgEquiv ((Pi.basisFun ℂ (Fin n)).baseChange R)) T 1).trans
      (congrArg₂ (· - ·) e (map_one _))
  exact h₂ ▸ h'

/-- The action on columns commutes with extensions of scalars. -/
theorem columnsHom_map (hc : IsPointMatrix c) {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S]
    [Algebra ℂ S] (f : R →ₐ[ℂ] S) (g : Points ℂ H R) :
    columnsHom hc S (Points.map f g) =
      Units.map (Module.End.baseChangeAlgHom f) (columnsHom hc R g) := by
  refine (matEquiv (Pi.basisFun ℂ (Fin n)) S).injective ?_
  rw [matEquiv_columnsHom, matEquiv_map, matEquiv_columnsHom]
  exact Units.ext rfl

/-- The points of a matrix group act on the space of columns. -/
def columns (hc : IsPointMatrix c) : Representation (points ℂ H) (Fin n → ℂ) where
  app R := GrpCat.ofHom (columnsHom hc R)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g => columnsHom_map hc f.hom g)

end Matrices

end Checks.ReductivePoints
