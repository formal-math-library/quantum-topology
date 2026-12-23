import Canon.AlgebraicGeometry.Spectral.Cospectrum

/-!
# Universal points of the cospectrum of a coalgebra

Let `p` be a projection of a cocommutative coalgebra `C` onto a subcoalgebra of finite rank. The
functionals on `C`, up to those that vanish on the image of `p`, form an algebra, and the points of
the cospectrum of `C` that are fixed by `p` come from a point over this algebra.

## Main results

* `ComplementaryLemmas.SmoothCoalgebra.FiniteProjection.universalPoint`
-/

universe u

open Coalgebra TensorProduct CategoryTheory

noncomputable section

namespace ComplementaryLemmas.SmoothCoalgebra

variable {R C : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- A point of the cospectrum of `C` from which all points fixed by the projection `p` of `C`
come, in a way that exhibits its ring as the dual of the image of `p`. -/
structure UniversalPoint (p : C →ₗ[R] C) where
  /-- The ring of functions on the part of the cospectrum that `p` cuts out. -/
  ring : CommAlgCat.{u} R
  /-- The universal point. -/
  point : (cospectrum R C).obj ring
  /-- The value of a function at an element of the coalgebra. -/
  eval : C →ₗ[R] ring →ₗ[R] R
  lid_eval (c : C) : TensorProduct.lid R C ((eval c).rTensor C point.val) = p c
  rid_eval (a : ring) : TensorProduct.rid R ring ((eval.flip a).lTensor ring point.val) = a
  exists_map {S : CommAlgCat.{u} R} (g : (cospectrum R C).obj S) (hg : p.lTensor S g.val = g.val) :
    ∃ φ : ring ⟶ S, (cospectrum R C).map φ point = g

/-- The linear map `p` is the projection onto a subcoalgebra of finite rank, in coordinates. -/
structure FiniteProjection (p : C →ₗ[R] C) where
  /-- The indices of the coordinates. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The coordinates. -/
  coord : ι → C →ₗ[R] R
  /-- Generators of the subcoalgebra. -/
  vector : ι → C
  sum_coord (c : C) : ∑ i, coord i c • vector i = p c
  map_vector (i : ι) : p (vector i) = vector i
  map_comul (i : ι) : TensorProduct.map p p (comul (R := R) (vector i)) = comul (R := R) (vector i)

namespace FiniteProjection

variable {p : C →ₗ[R] C} (P : FiniteProjection p)

instance : Fintype P.ι := P.fintype

include P in
theorem map_map (c : C) : p (p c) = p c := by
  rw [← P.sum_coord c, map_sum]
  simp only [map_smul, P.map_vector]

theorem sum_lTensor {S : Type u} [CommRing S] [Algebra R S] (y : S ⊗[R] C) :
    ∑ i, TensorProduct.rid R S ((P.coord i).lTensor S y) ⊗ₜ P.vector i = p.lTensor S y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul s c => simp [← P.sum_coord, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  | add y z hy hz => simp only [map_add, ← hy, ← hz, TensorProduct.add_tmul, Finset.sum_add_distrib]

theorem sum_map (y : C ⊗[R] C) : ∑ i, ∑ j,
    LinearMap.mul' R R (TensorProduct.map (P.coord i) (P.coord j) y) •
      P.vector i ⊗ₜ[R] P.vector j = TensorProduct.map p p y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    simp only [TensorProduct.map_tmul, ← P.sum_coord, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, LinearMap.mul'_apply]
    exact Finset.sum_comm
  | add y z hy hz => simp only [map_add, ← hy, ← hz, add_smul, Finset.sum_add_distrib]

theorem comp_eq_zero {h : C →ₗ[R] R} (hh : ∀ i, h (P.vector i) = 0) : h ∘ₗ p = 0 :=
  LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, ← P.sum_coord, map_sum]
    simp [hh]

/-- An algebra map on the functionals gives a point of the cospectrum. -/
theorem isGroupLikeElem_sum {S : Type u} [CommRing S] [Algebra R S] (a : (C →ₗ[R] R) →ₗ[R] S)
    (h₁ : a counit = 1)
    (hmul : ∀ h h', a h * a h' = a (LinearMap.mul' R R ∘ₗ TensorProduct.map h h' ∘ₗ comul))
    (hsum : ∀ h, ∑ i, h (P.vector i) • a (P.coord i) = a h) :
    IsGroupLikeElem S (∑ i, a (P.coord i) ⊗ₜ[R] P.vector i) := by
  refine ⟨?_, ?_⟩
  · simp only [map_sum, TensorProduct.counit_tmul, CommSemiring.counit_apply]
    exact (hsum counit).trans h₁
  · have h₂ (s : S) (y : C ⊗[R] C) : TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
        R S R S S S C C (((1 : S) ⊗ₜ[S] s) ⊗ₜ[R] TensorProduct.map p p y) =
          ∑ i, ∑ j, ((1 : S) ⊗ₜ[R] P.vector i) ⊗ₜ[S] ((LinearMap.mul' R R (TensorProduct.map
            (P.coord i) (P.coord j) y) • s) ⊗ₜ[R] P.vector j) := by
      rw [← P.sum_map]
      simp only [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    have h₃ (l : P.ι) := (congrArg (fun y =>
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R S R S S S C C
        (((1 : S) ⊗ₜ[S] a (P.coord l)) ⊗ₜ[R] y)) (P.map_comul l)).symm.trans (h₂ _ _)
    rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ => h₃ l).trans ?_
    rw [Finset.sum_comm, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    refine (congrArg (fun s : S => ((1 : S) ⊗ₜ[R] P.vector i) ⊗ₜ[S] (s ⊗ₜ[R] P.vector j))
      ((hsum (LinearMap.mul' R R ∘ₗ TensorProduct.map (P.coord i) (P.coord j) ∘ₗ comul)).trans
        (hmul _ _).symm)).trans ?_
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable [IsCocomm R C]

/-- The functionals that vanish on the image of the projection. -/
def annihilator : Ideal (WithConv (C →ₗ[R] R)) where
  carrier := {h | ∀ i, h (P.vector i) = 0}
  zero_mem' _ := rfl
  add_mem' {h h'} (hh : ∀ i, h (P.vector i) = 0) (hh' : ∀ i, h' (P.vector i) = 0) i :=
    (congrArg₂ (· + ·) (hh i) (hh' i)).trans (add_zero 0)
  smul_mem' g h (hh : ∀ i, h (P.vector i) = 0) i := by
    change LinearMap.mul' R R (TensorProduct.map g.ofConv h.ofConv (comul (P.vector i))) = 0
    rw [← P.map_comul, TensorProduct.map_map, P.comp_eq_zero hh, TensorProduct.map_zero_right,
      LinearMap.zero_apply, map_zero]

/-- The ring of functions on the part of the cospectrum that the projection cuts out. -/
def Functions : Type u := WithConv (C →ₗ[R] R) ⧸ P.annihilator

instance : CommRing P.Functions := Ideal.Quotient.commRing P.annihilator

instance : Algebra R P.Functions := Ideal.Quotient.algebra R

/-- The restriction of a functional to the image of the projection. -/
def restrict : (C →ₗ[R] R) →ₗ[R] P.Functions :=
  (Ideal.Quotient.mkₐ R P.annihilator).toLinearMap ∘ₗ (WithConv.linearEquiv R _).symm.toLinearMap

theorem restrict_surjective : Function.Surjective P.restrict :=
  (Ideal.Quotient.mkₐ_surjective R P.annihilator).comp (WithConv.linearEquiv R _).symm.surjective

theorem restrict_eq_restrict {h h' : C →ₗ[R] R} :
    P.restrict h = P.restrict h' ↔ ∀ i, h (P.vector i) = h' (P.vector i) :=
  Ideal.Quotient.eq.trans (forall_congr' (p := fun i => (h - h') (P.vector i) = 0)
    fun _ => sub_eq_zero)

theorem restrict_mul (h h' : C →ₗ[R] R) : P.restrict h * P.restrict h' =
    P.restrict (LinearMap.mul' R R ∘ₗ TensorProduct.map h h' ∘ₗ comul) :=
  rfl

theorem restrict_counit : P.restrict counit = 1 :=
  rfl

/-- The coordinates generate the functions. -/
theorem sum_smul_restrict (h : C →ₗ[R] R) :
    ∑ i, h (P.vector i) • P.restrict (P.coord i) = P.restrict h := by
  simp only [← map_smul, ← map_sum]
  rw [P.restrict_eq_restrict]
  intro i
  conv_rhs => rw [← P.map_vector, ← P.sum_coord, map_sum]
  simp [mul_comm]

/-- The value of a function at an element of the coalgebra. -/
def eval : C →ₗ[R] P.Functions →ₗ[R] R := LinearMap.flip <|
  ((P.annihilator.restrictScalars R).liftQ
    (LinearMap.lcomp R R p ∘ₗ (WithConv.linearEquiv R _).toLinearMap) fun _ => P.comp_eq_zero) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R P.annihilator).symm.toLinearMap

theorem eval_restrict (c : C) (h : C →ₗ[R] R) : P.eval c (P.restrict h) = h (p c) := rfl

/-- The universal point as an element of the base change. -/
def element : P.Functions ⊗[R] C := ∑ i, P.restrict (P.coord i) ⊗ₜ P.vector i

theorem isGroupLikeElem_element : IsGroupLikeElem P.Functions P.element :=
  P.isGroupLikeElem_sum P.restrict P.restrict_counit P.restrict_mul P.sum_smul_restrict

/-- **The points that are fixed by the projection come from a universal one.** -/
def universalPoint : UniversalPoint p where
  ring := .of R P.Functions
  point := ⟨P.element, P.isGroupLikeElem_element⟩
  eval := P.eval
  lid_eval c := by
    change TensorProduct.lid R C ((P.eval c).rTensor C P.element) = p c
    rw [element, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ((P.sum_coord (p c)).trans (P.map_map c))
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, P.eval_restrict]
  rid_eval a := by
    obtain ⟨h, rfl⟩ := P.restrict_surjective a
    change TensorProduct.rid R P.Functions
      ((P.eval.flip (P.restrict h)).lTensor P.Functions P.element) = P.restrict h
    rw [element, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (P.sum_smul_restrict h)
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.flip_apply, P.eval_restrict,
      P.map_vector]
  exists_map {S} g hg := by
    let φ₀ : WithConv (C →ₗ[R] R) →ₐ[R] S := ((cospectrumToSpecDual R C).app S g).hom
    let φ : P.Functions →ₐ[R] S := Ideal.Quotient.liftₐ P.annihilator φ₀ fun h hh => by
      change TensorProduct.rid R S (h.ofConv.lTensor S g.val) = 0
      rw [← hg, ← LinearMap.lTensor_comp_apply, P.comp_eq_zero hh, LinearMap.lTensor_zero,
        LinearMap.zero_apply, map_zero]
    refine ⟨CommAlgCat.ofHom φ, GroupLike.val_injective ?_⟩
    refine Eq.trans ?_ ((P.sum_lTensor g.val).trans hg)
    change φ.toLinearMap.rTensor C P.element = _
    rw [element, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl

end FiniteProjection

end ComplementaryLemmas.SmoothCoalgebra
