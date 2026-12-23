import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Irreducible representations of commutative group functors

Over an algebraically closed field an irreducible finite-dimensional representation of a
commutative group functor is a line, `ComplementaryLemmas.rank_le_one_of_commute`.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace ComplementaryLemmas

variable {L : Type u} [Field L] {V : Type u} [AddCommGroup V] [Module L V]

/-- The map `R ⊗ V → V` given by a linear form on `R`. -/
def contractForm {R : Type u} [AddCommGroup R] [Module L R] (f : Module.Dual L R) :
    R ⊗[L] V →ₗ[L] V :=
  (TensorProduct.lid L V).toLinearMap ∘ₗ f.rTensor V

@[simp]
theorem contractForm_tmul {R : Type u} [AddCommGroup R] [Module L R] (f : Module.Dual L R) (r : R)
    (v : V) : contractForm f (r ⊗ₜ[L] v) = f r • v := by
  simp [contractForm]

/-- An element of `R ⊗ V` all of whose contractions vanish is zero. -/
theorem eq_zero_of_contractForm {R : Type u} [AddCommGroup R] [Module L R] (x : R ⊗[L] V)
    (h : ∀ f : Module.Dual L R, contractForm f x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis L R
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  ext i
  have key : ∀ y : R ⊗[L] V,
      (TensorProduct.equivFinsuppOfBasisLeft b y) i = contractForm (b.coord i) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r v => simp
    | add y z hy hz => simp [hy, hz]
  rw [key, h, Finsupp.zero_apply]

/-- An element of `R ⊗ V` all of whose contractions lie in `W` comes from `R ⊗ W`. -/
theorem mem_range_baseChange {R : Type u} [CommRing R] [Algebra L R] (W : Submodule L V)
    (x : R ⊗[L] V) (h : ∀ f : Module.Dual L R, contractForm f x ∈ W) :
    x ∈ LinearMap.range (W.subtype.baseChange R) := by
  have hx : W.mkQ.lTensor R x = 0 := by
    refine eq_zero_of_contractForm _ fun f => ?_
    have key : ∀ y : R ⊗[L] V, contractForm f (W.mkQ.lTensor R y) = W.mkQ (contractForm f y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul r v => simp
      | add y z hy hz => simp [hy, hz]
    rw [key, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h f
  have hex : Function.Exact W.subtype W.mkQ :=
    LinearMap.exact_iff.2 (by simp)
  obtain ⟨y, hy⟩ := (lTensor_exact R hex W.mkQ_surjective x).1 hx
  exact ⟨y, hy⟩

/-- A vector `v` with `1 ⊗ v` in `L ⊗ W` lies in `W`. -/
theorem mem_of_tmul_mem_range (W : Submodule L V) (v : V)
    (h : (1 : L) ⊗ₜ[L] v ∈ LinearMap.range (W.subtype.baseChange L)) : v ∈ W := by
  obtain ⟨x, hx⟩ := h
  have key : ∀ x : L ⊗[L] W, TensorProduct.lid L V (W.subtype.baseChange L x) ∈ W := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a w => simpa using W.smul_mem a w.2
    | add x y hx hy => simpa using W.add_mem hx hy
  simpa [hx] using key x

variable {P : CommAlgCat.{u} L ⥤ GrpCat.{u}} (ρ : Representation P V)

/-- The operator on `V` given by a point `g` over `R` and a linear form on `R`. -/
def pointOperator {R : CommAlgCat.{u} L} (g : P.obj R) (f : Module.Dual L R) : V →ₗ[L] V :=
  contractForm f ∘ₗ ((ρ.app R).hom g).val.restrictScalars L ∘ₗ TensorProduct.mk L R V 1

theorem pointOperator_apply {R : CommAlgCat.{u} L} (g : P.obj R) (f : Module.Dual L R) (v : V) :
    pointOperator ρ g f v = contractForm f (((ρ.app R).hom g).val (1 ⊗ₜ v)) :=
  rfl

/-- A subspace stable under the operators of all points is stable under the points. -/
theorem mem_range_of_pointOperator (W : Submodule L V)
    (hW : ∀ (R : CommAlgCat.{u} L) (g : P.obj R) (f : Module.Dual L R), ∀ w ∈ W,
      pointOperator ρ g f w ∈ W) (R : CommAlgCat.{u} L) (g : P.obj R) (w : W) :
    ((ρ.app R).hom g).val (1 ⊗ₜ (w : V)) ∈ LinearMap.range (W.subtype.baseChange R) :=
  mem_range_baseChange W _ fun f => hW R g f w w.2

/-- The image of a point acts on `1 ⊗ v` by the image of the action of the point. -/
theorem app_map_tmul {R S : CommAlgCat.{u} L} (φ : R ⟶ S) (g : P.obj R) (v : V) :
    ((ρ.app S).hom ((P.map φ).hom g)).val (1 ⊗ₜ v) =
      φ.hom.toLinearMap.rTensor V (((ρ.app R).hom g).val (1 ⊗ₜ v)) := by
  have h : (ρ.app S).hom ((P.map φ).hom g) =
      ((Module.generalLinearGroupFunctor L V).map φ).hom ((ρ.app R).hom g) :=
    congrArg (fun F => F.hom g) (ρ.naturality φ)
  rw [h]
  change Module.End.baseChangeAlgHom φ.hom ((ρ.app R).hom g).val (1 ⊗ₜ v) = _
  simp [Module.End.baseChangeAlgHom]

/-- The product of two points in a common algebra, contracted by a product of linear forms, is the
composite of their operators. -/
theorem contractForm_app_mul {R R' S : CommAlgCat.{u} L} (i : R ⟶ S) (j : R' ⟶ S) (g : P.obj R)
    (h : P.obj R') (f : Module.Dual L R) (f' : Module.Dual L R') (F : Module.Dual L S)
    (hF : ∀ a b, F (i.hom a * j.hom b) = f a * f' b) (v : V) :
    contractForm F (((ρ.app S).hom ((P.map i).hom g * (P.map j).hom h)).val (1 ⊗ₜ v)) =
      pointOperator ρ g f (pointOperator ρ h f' v) := by
  have h1 : ∀ (b : R') (z : R ⊗[L] V),
      contractForm F (j.hom b • i.hom.toLinearMap.rTensor V z) = f' b • contractForm f z := by
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', contractForm_tmul, contractForm_tmul,
        smul_smul, mul_comm, ← hF, smul_eq_mul, mul_comm (j.hom b)]
      rfl
    | add y z hy hz => rw [map_add, smul_add, map_add, hy, hz, map_add, smul_add]
  have h2 : ∀ y : R' ⊗[L] V,
      contractForm F (((ρ.app S).hom ((P.map i).hom g)).val (j.hom.toLinearMap.rTensor V y)) =
        pointOperator ρ g f (contractForm f' y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      have e : j.hom.toLinearMap.rTensor V (b ⊗ₜ v) = j.hom b • ((1 : S) ⊗ₜ[L] v) := by
        rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [e, map_smul, app_map_tmul, h1, contractForm_tmul, map_smul, pointOperator_apply]
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [map_mul]
  change contractForm F (((ρ.app S).hom ((P.map i).hom g)).val
    (((ρ.app S).hom ((P.map j).hom h)).val (1 ⊗ₜ v))) = _
  rw [app_map_tmul, h2]
  rfl

/-- The operators of the points of a commutative group functor commute. -/
theorem pointOperator_comm (hP : ∀ (R : CommAlgCat.{u} L) (a b : P.obj R), a * b = b * a)
    {R R' : CommAlgCat.{u} L} (g : P.obj R) (h : P.obj R') (f : Module.Dual L R)
    (f' : Module.Dual L R') (v : V) :
    pointOperator ρ g f (pointOperator ρ h f' v) =
      pointOperator ρ h f' (pointOperator ρ g f v) := by
  let S : CommAlgCat.{u} L := CommAlgCat.of L (R ⊗[L] R')
  let i : R ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : R' ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let F : Module.Dual L S := LinearMap.mul' L L ∘ₗ TensorProduct.map f f'
  have hF : ∀ a b, F (i.hom a * j.hom b) = f a * f' b := by
    intro a b
    change LinearMap.mul' L L (TensorProduct.map f f'
      ((a ⊗ₜ[L] (1 : R')) * ((1 : R) ⊗ₜ[L] b))) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
  rw [← contractForm_app_mul ρ i j g h f f' F hF, hP,
    contractForm_app_mul ρ j i h g f' f F fun a b => by rw [mul_comm, hF, mul_comm]]

/-- Over an algebraically closed field an irreducible finite-dimensional representation of a
commutative group functor has dimension at most one. -/
theorem rank_le_one_of_commute [IsAlgClosed L] [FiniteDimensional L V] [Nontrivial V]
    (hP : ∀ (R : CommAlgCat.{u} L) (a b : P.obj R), a * b = b * a)
    (hirr : ∀ W : Submodule L V,
      (∀ (R : CommAlgCat.{u} L) (g : P.obj R) (w : W),
        ((ρ.app R).hom g).val (1 ⊗ₜ (w : V)) ∈ LinearMap.range (W.subtype.baseChange R)) →
      W = ⊥ ∨ W = ⊤) : Module.rank L V ≤ 1 := by
  have hscalar : ∀ (R : CommAlgCat.{u} L) (g : P.obj R) (f : Module.Dual L R),
      ∃ c : L, ∀ v, pointOperator ρ g f v = c • v := by
    intro R g f
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (pointOperator ρ g f)
    refine ⟨c, fun v => ?_⟩
    have htop := (hirr (Module.End.eigenspace (pointOperator ρ g f) c)
      (mem_range_of_pointOperator ρ _ fun R' h f' w hw => by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        rw [pointOperator_comm ρ hP, hw, map_smul])).resolve_left hc
    exact Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have htop : (L ∙ v) = ⊤ := by
    refine (hirr _ (mem_range_of_pointOperator ρ _ fun R g f w hw => ?_)).resolve_left
      (by rwa [Submodule.span_singleton_eq_bot])
    obtain ⟨c, hc⟩ := hscalar R g f
    rw [hc]
    exact Submodule.smul_mem _ c hw
  rw [← rank_top, ← htop]
  exact (rank_span_le _).trans (by simp)

end ComplementaryLemmas
