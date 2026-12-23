import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Adjoining polynomial variables to a resolution

Adjoining cycles of degree zero to a dg algebra `B` gives the algebra whose elements are the
polynomials with coefficients in `B`, with the differential on the coefficients. If `q : B ⟶ C`
is surjective with acyclic kernel, `C` an algebra in degree zero, the induced map to the
polynomial algebra over `C` is again surjective with acyclic kernel.

## Main definitions and results

* `CommDGAlgCat.ofZeroCyclesHom`: the map out of an algebra in degree zero given by a map to the
  cycles of degree zero.
* `DerivedGeometry.CellExtension.withVariables B σ`: the extension of `B` by variables of degree zero.
* `DerivedGeometry.CellExtension.toPolynomial`, `surjective_toPolynomial`,
  `toPolynomial_exists_primitive`: the map to the polynomials over a resolved algebra.
-/

universe u

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C]
  {T : CommDGAlgCat.{u} k}

/-- The map out of an algebra in degree zero given by a map to the cycles of degree zero. -/
noncomputable def ofZeroCyclesHom (φ : C →ₐ[k] zeroCycles T) : ofAlgebra k C ⟶ T :=
  ObjectProperty.homMk
    { toAlgHom := (zeroCycles T).val.comp φ
      map_mem := fun {m x} hx => by
        by_cases hm : m = 0
        · subst hm
          exact (φ x).2.1
        · rw [eq_zero_of_mem_degreeZeroDeg hm hx, map_zero]
          exact zero_mem _
      map_d := fun x => (map_zero _).trans (φ x).2.2.symm }

/-- The values of a map out of an algebra in degree zero are cycles of degree zero. -/
theorem mem_zeroCycles_of_hom (f : ofAlgebra k C ⟶ T) (c : C) :
    f.hom.toAlgHom c ∈ zeroCycles T :=
  ⟨f.hom.map_mem (mem_degreeZeroDeg_zero c), (f.hom.map_d c).symm.trans (map_zero _)⟩

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Variables

variable (B : CommDGAlgCat.{u} k) (σ : Type u)

/-- The extension of `B` by variables of degree zero. -/
@[reducible] noncomputable def withVariables : CellExtension B :=
  ofCycles B (fun _ : σ => 0) (fun _ => 0) (fun _ => zero_mem _) (fun _ => map_zero _)

variable {B σ}

theorem isAllowed_withVariables (e : σ →₀ ℕ) :
    FreeExtension.IsAllowed (withVariables B σ).degree e :=
  fun _ (h : Odd (0 : ℕ)) => absurd h (by decide)

theorem d_gen_withVariables (i : σ) : (withVariables B σ).total.obj.d ((withVariables B σ).gen i) = 0 := by
  rw [ofCycles_d_gen, map_zero]

theorem gen_mem_zeroCycles (i : σ) :
    (withVariables B σ).gen i ∈ CommDGAlgCat.zeroCycles (withVariables B σ).total :=
  ⟨(withVariables B σ).gen_mem i, d_gen_withVariables i⟩

/-- The differential of the extension by variables is that of the coefficients. -/
theorem d_monomial_withVariables (e : σ →₀ ℕ) (a : B.obj.carrier) :
    (withVariables B σ).total.obj.d (FreeExtension.monomial B (withVariables B σ).degree e a) =
      FreeExtension.monomial B (withVariables B σ).degree e (B.obj.d a) := by
  let _ : LinearOrder σ := (withVariables B σ).order
  have hm : FreeExtension.monomial B (withVariables B σ).degree e 1 ∈
      CommDGAlgCat.zeroCycles (withVariables B σ).total := by
    rw [← FreeExtension.orderedMonomial_gen]
    refine Subalgebra.list_prod_mem (R := k) (A := (withVariables B σ).total.obj.carrier) _ ?_
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact pow_mem (gen_mem_zeroCycles i) _
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero (withVariables B σ).total.obj.d
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]
    exact map_add (withVariables B σ).total.obj.d _ _
  | @homogeneous m b =>
    rw [FreeExtension.monomial_eq_mul e (b : B.obj.carrier),
      FreeExtension.monomial_eq_mul e (B.obj.d b)]
    refine ((withVariables B σ).total.obj.d_mul _ ((withVariables B σ).incl.hom.map_mem b.2)).trans ?_
    rw [hm.2, mul_zero, smul_zero, add_zero]
    exact congrArg₂ (fun x y : (withVariables B σ).total.obj.carrier => x * y)
      (((withVariables B σ).incl.hom.map_d _).symm) rfl

theorem coeff_d_withVariables (e : σ →₀ ℕ) (p : FreeExtension B (withVariables B σ).degree) :
    FreeExtension.coeff ⟨e, isAllowed_withVariables e⟩ ((withVariables B σ).total.obj.d p) =
      B.obj.d (FreeExtension.coeff ⟨e, isAllowed_withVariables e⟩ p) := by
  classical
  induction p using FreeExtension.induction_homogeneous with
  | zero =>
    refine (congrArg (FreeExtension.coeff _) (map_zero (withVariables B σ).total.obj.d)).trans ?_
    rw [map_zero, map_zero]
    exact map_zero _
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact (congrArg (FreeExtension.coeff _)
      (map_add (withVariables B σ).total.obj.d p q)).trans (map_add _ _ _)
  | mono f i a _ =>
    rw [d_monomial_withVariables]
    by_cases h : f = e
    · subst h
      rw [FreeExtension.coeff_monomial_self, FreeExtension.coeff_monomial_self]
    · rw [FreeExtension.coeff_monomial_of_ne h, FreeExtension.coeff_monomial_of_ne h, map_zero]

end Variables

section Polynomial

variable {B : CommDGAlgCat.{u} k} {C : Type u} [CommRing C] [Algebra k C]

theorem mul_orderedMonomial_X {σ : Type u} [LinearOrder σ] (c : C) (e : σ →₀ ℕ) :
    algebraMap C (MvPolynomial σ C) c * orderedMonomial (fun i => MvPolynomial.X i) e =
      MvPolynomial.monomial e c := by
  rw [MvPolynomial.monomial_eq, orderedMonomial, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

variable (σ : Type u) (q : B ⟶ CommDGAlgCat.ofAlgebra k C)

/-- The coefficients, as a map to the polynomials in degree zero. -/
noncomputable def constantsHom :
    CommDGAlgCat.ofAlgebra k C ⟶ CommDGAlgCat.ofAlgebra k (MvPolynomial σ C) :=
  CommDGAlgCat.ofZeroCyclesHom ((IsScalarTower.toAlgHom k C (MvPolynomial σ C)).codRestrict _
    fun _ => ⟨CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩)

theorem constantsHom_apply (c : C) :
    (constantsHom (k := k) σ).hom.toAlgHom c = algebraMap C (MvPolynomial σ C) c :=
  rfl

/-- The map from the extension by variables to the polynomials over `C`. -/
noncomputable def toPolynomial :
    (withVariables B σ).total ⟶ CommDGAlgCat.ofAlgebra k (MvPolynomial σ C) :=
  liftCycles (fun _ : σ => 0) (fun _ => 0) (fun _ => zero_mem _) (fun _ => map_zero _)
    (q ≫ constantsHom σ)
    (y := fun i => MvPolynomial.X i) (fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _)
    fun _ => (map_zero _).symm

theorem toPolynomial_monomial (e : σ →₀ ℕ) (a : B.obj.carrier) :
    (toPolynomial σ q).hom.toAlgHom (FreeExtension.monomial B (withVariables B σ).degree e a) =
      MvPolynomial.monomial e (q.hom.toAlgHom a) := by
  let _ : LinearOrder σ := (withVariables B σ).order
  have h1 : (toPolynomial σ q).hom.toAlgHom
      (FreeExtension.monomial B (withVariables B σ).degree e a) =
      (q ≫ constantsHom σ).hom.toAlgHom a * orderedMonomial (fun i => MvPolynomial.X i) e :=
    extend_monomial (E := withVariables B σ) (q ≫ constantsHom σ)
      (y := fun i => MvPolynomial.X i) (fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _) e a
  have h2 : (q ≫ constantsHom σ).hom.toAlgHom a =
      algebraMap C (MvPolynomial σ C) (q.hom.toAlgHom a) :=
    constantsHom_apply σ (q.hom.toAlgHom a)
  rw [h1, h2]
  exact mul_orderedMonomial_X (q.hom.toAlgHom a) e

theorem coeff_toPolynomial (e : σ →₀ ℕ) (p : FreeExtension B (withVariables B σ).degree) :
    MvPolynomial.coeff e ((toPolynomial σ q).hom.toAlgHom p) =
      q.hom.toAlgHom (FreeExtension.coeff ⟨e, isAllowed_withVariables e⟩ p) := by
  classical
  induction p using FreeExtension.induction_homogeneous with
  | zero =>
    rw [map_zero, map_zero]
    exact (congrArg (MvPolynomial.coeff e) (map_zero (toPolynomial σ q).hom.toAlgHom)).trans
      (MvPolynomial.coeff_zero e)
  | add p p' hp hp' =>
    rw [map_add, map_add, ← hp, ← hp']
    exact (congrArg (MvPolynomial.coeff e) (map_add (toPolynomial σ q).hom.toAlgHom p p')).trans
      (MvPolynomial.coeff_add _ _ _)
  | mono f i a _ =>
    rw [toPolynomial_monomial, MvPolynomial.coeff_monomial]
    by_cases h : f = e
    · subst h
      rw [if_pos rfl, FreeExtension.coeff_monomial_self]
    · rw [if_neg h, FreeExtension.coeff_monomial_of_ne h, map_zero]

variable {q}

/-- The map to the polynomials is surjective if the map to `C` is. -/
theorem surjective_toPolynomial (hq : Function.Surjective q.hom.toAlgHom) :
    Function.Surjective (toPolynomial σ q).hom.toAlgHom := fun f => by
  induction f using MvPolynomial.monomial_add_induction_on with
  | C c =>
    obtain ⟨a, rfl⟩ := hq c
    exact ⟨FreeExtension.monomial B (withVariables B σ).degree 0 a, toPolynomial_monomial σ q 0 a⟩
  | monomial_add e c f _ _ ih =>
    obtain ⟨a, rfl⟩ := hq c
    obtain ⟨p, rfl⟩ := ih
    exact ⟨(show (withVariables B σ).total.obj.carrier from
      FreeExtension.monomial B (withVariables B σ).degree e a) + p, (map_add _ _ _).trans
      (congrArg (· + _) (toPolynomial_monomial σ q e a))⟩

/-- The kernel of the map to the polynomials is acyclic if that of the map to `C` is. -/
theorem toPolynomial_exists_primitive
    (hker : ∀ a, q.hom.toAlgHom a = 0 → B.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ B.obj.d c = a)
    (p : (withVariables B σ).total.obj.carrier) (hp : (toPolynomial σ q).hom.toAlgHom p = 0)
    (hdp : (withVariables B σ).total.obj.d p = 0) :
    ∃ w, (toPolynomial σ q).hom.toAlgHom w = 0 ∧ (withVariables B σ).total.obj.d w = p := by
  classical
  have key : ∀ e : FreeExtension.Exponent (withVariables B σ).degree, ∃ c,
      q.hom.toAlgHom c = 0 ∧ B.obj.d c = FreeExtension.coeff e p := fun e =>
    hker _ ((coeff_toPolynomial σ q e.1 p).symm.trans
      ((congrArg (MvPolynomial.coeff e.1) hp).trans (MvPolynomial.coeff_zero _)))
      ((coeff_d_withVariables e.1 p).symm.trans ((congrArg _ hdp).trans (map_zero _)))
  choose c hc hdc using key
  let s : Finset (FreeExtension.Exponent (withVariables B σ).degree) :=
    (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier from p).support
  refine ⟨∑ e ∈ s, FreeExtension.monomial B (withVariables B σ).degree e.1 (c e), ?_, ?_⟩
  · refine (map_sum (toPolynomial σ q).hom.toAlgHom _ s).trans (Finset.sum_eq_zero fun e _ => ?_)
    rw [toPolynomial_monomial, hc, map_zero]
  · refine (map_sum (withVariables B σ).total.obj.d _ s).trans ?_
    refine (Finset.sum_congr rfl fun e _ => ?_).trans
      (Finsupp.sum_single (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier
        from p))
    rw [d_monomial_withVariables, hdc, FreeExtension.monomial_coe]
    rfl

end Polynomial

end DerivedGeometry.CellExtension
