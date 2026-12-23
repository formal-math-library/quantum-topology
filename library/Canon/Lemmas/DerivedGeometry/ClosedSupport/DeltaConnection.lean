import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Torsion
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylQuasiIso
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylResolution
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.RingTheory.WeylAlgebra.PrincipalParts
import Mathlib.Algebra.MvPolynomial.Division

/-!
# A connection with the delta module as homology

The delta module in homological degree `-1` is resolved by a semifree module over `k[x]` with a
connection.  Its homology is killed by powers of `x`, and since `x` is surjective on the delta
module with kernel spanned by the class of `x⁻¹`, its base change to the origin is
quasi-isomorphic to `k` in degree zero.

## Main results

* `DerivedGeometry.ClosedSupport.exists_deltaConnection`.
-/

universe u

open CategoryTheory
open scoped LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace DerivedGeometry.ClosedSupport

variable {k : Type u} [Field k]

/-! ### The principal parts -/

/-- Polynomials act on principal parts by multiplication. -/
theorem X_smul_principalPart (f : k[T;T⁻¹]) :
    (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) • WeylAlgebra.principalPart k f =
      WeylAlgebra.principalPart k (T 1 * f) := by
  have h : WeylAlgebra.principalPartsAction k (WeylAlgebra.X 0) =
      WeylAlgebra.principalPartsX k := by
    simp [WeylAlgebra.principalPartsAction, WeylAlgebra.lift, WeylAlgebra.X]
  show WeylAlgebra.principalPartsAction k (WeylAlgebra.X 0) (Submodule.Quotient.mk f) = _
  rw [h]
  rfl

/-- Every principal part is killed by a power of `x`. -/
theorem exists_pow_X_smul_eq_zero (y : WeylAlgebra.principalParts k) :
    ∃ j : ℕ, (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) ^ j • y = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (WeylAlgebra.polynomialPart k) y
  obtain ⟨j, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨j, ?_⟩
  have h : ∀ (i : ℕ) (g : k[T;T⁻¹]), (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) ^ i •
      WeylAlgebra.principalPart k g = WeylAlgebra.principalPart k (T (i : ℤ) * g) := by
    intro i
    induction i with
    | zero => intro g; rw [pow_zero, one_smul, Nat.cast_zero, LaurentPolynomial.T_zero, one_mul]
    | succ i ih =>
      intro g
      rw [pow_succ, mul_smul, X_smul_principalPart, ih, ← mul_assoc, ← LaurentPolynomial.T_add,
        Nat.cast_succ]
  refine (h j f).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨p, ?_⟩)
  rw [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply, hp, mul_comm]

/-- Every principal part is divisible by `x`. -/
theorem exists_X_smul_eq (y : WeylAlgebra.principalParts k) :
    ∃ z, (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) • z = y := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (WeylAlgebra.polynomialPart k) y
  refine ⟨WeylAlgebra.principalPart k (T (-1) * f), ?_⟩
  rw [X_smul_principalPart, ← mul_assoc, ← LaurentPolynomial.T_add]
  norm_num
  rfl

/-- The class of `x⁻¹` is killed by `x`. -/
theorem X_smul_principalPart_T_neg_one :
    (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) • WeylAlgebra.principalPart k (T (-1)) = 0 := by
  rw [X_smul_principalPart, ← LaurentPolynomial.T_add]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨1, by simp [Polynomial.toLaurentAlg_apply]⟩

/-- The scalars act on principal parts by multiplication. -/
theorem algebraMap_smul_principalPart (c : k) (f : k[T;T⁻¹]) :
    algebraMap k (WeylAlgebra k (Fin 1)) c • WeylAlgebra.principalPart k f =
      WeylAlgebra.principalPart k (c • f) := by
  show WeylAlgebra.principalPartsAction k (algebraMap k _ c) (Submodule.Quotient.mk f) = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]
  rfl

/-- The kernel of `x` is spanned by the class of `x⁻¹`. -/
theorem exists_eq_smul_of_X_smul_eq_zero {y : WeylAlgebra.principalParts k}
    (hy : (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) • y = 0) :
    ∃ c : k, y = algebraMap k (WeylAlgebra k (Fin 1)) c • WeylAlgebra.principalPart k (T (-1)) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (WeylAlgebra.polynomialPart k) y
  rw [show Submodule.Quotient.mk f = WeylAlgebra.principalPart k f from rfl,
    X_smul_principalPart] at hy
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
  rw [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply] at hp
  refine ⟨p.coeff 0, ?_⟩
  rw [algebraMap_smul_principalPart]
  refine (Submodule.Quotient.eq _).2 ⟨p.divX, ?_⟩
  rw [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply]
  have e : f = T (-1) * Polynomial.toLaurent p := by
    rw [hp, ← mul_assoc, ← LaurentPolynomial.T_add]
    norm_num
  conv_rhs => rw [e, ← p.X_mul_divX_add]
  rw [map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_add, ← mul_assoc,
    ← LaurentPolynomial.T_add, LaurentPolynomial.smul_eq_C_mul, mul_comm (T (-1 : ℤ))]
  norm_num

/-- The class of `x⁻¹` is not killed by a nonzero scalar. -/
theorem eq_zero_of_smul_principalPart_eq_zero {c : k}
    (h : algebraMap k (WeylAlgebra k (Fin 1)) c • WeylAlgebra.principalPart k (T (-1)) = 0) :
    c = 0 := by
  rw [algebraMap_smul_principalPart] at h
  obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [AlgHom.toLinearMap_apply, Polynomial.toLaurentAlg_apply] at hp
  have h1 : T 1 * Polynomial.toLaurent p = LaurentPolynomial.C c := by
    rw [hp, LaurentPolynomial.smul_eq_C_mul, mul_left_comm, ← LaurentPolynomial.T_add]
    norm_num
  rw [← Polynomial.toLaurent_X, ← Polynomial.toLaurent_C, ← map_mul,
    Polynomial.toLaurent_inj] at h1
  simpa using (congrArg (fun q : Polynomial k => q.coeff 0) h1).symm

/-! ### A complex with the delta module as homology -/

variable (M : ConnectionModule (lineDerivation k))
  (g : (toWeylComplex k).obj M ⟶
    (HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj (WeylAlgebra.principalParts k))

/-- A dg module over the ground algebra, as a module over the scalars. -/
@[implicit_reducible]
def groundModule (N : DGModule (groundAlgebra k).obj) : Module k N.carrier :=
  N.module

attribute [local instance] ConnectionModule.polynomialModule groundModule

/-- The map on elements of degree `-1` to the principal parts. -/
def deltaClass : M.toSemifree.toDGModule.deg (-1) →+ WeylAlgebra.principalParts k :=
  (g.f (-1) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).hom).hom.toAddMonoidHom

/-- The class commutes with the polynomials. -/
theorem deltaClass_smul (p : MvPolynomial (Fin 1) k) {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.deg (-1)) (h : p • v ∈ M.toSemifree.toDGModule.deg (-1)) :
    deltaClass M g ⟨p • v, h⟩ = WeylAlgebra.ofPolynomial p • deltaClass M g ⟨v, hv⟩ := by
  refine Eq.trans ?_ ((g.f (-1) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).hom).hom.map_smul (WeylAlgebra.ofPolynomial p)
    (show M.weylPiece (-1) from (⟨v, hv⟩ : M.toSemifree.toDGModule.deg (-1))))
  exact congrArg (g.f (-1) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).hom).hom
    ((M.pieceConnection (-1)).ofPolynomial_smul_section p
      (show M.piece (-1) from (⟨v, hv⟩ : M.toSemifree.toDGModule.deg (-1)))).symm

/-- The class is additive. -/
theorem deltaClass_sub {a b : M.toSemifree.toDGModule.carrier}
    (ha : a ∈ M.toSemifree.toDGModule.deg (-1)) (hb : b ∈ M.toSemifree.toDGModule.deg (-1))
    (h : a - b ∈ M.toSemifree.toDGModule.deg (-1)) :
    deltaClass M g ⟨a - b, h⟩ = deltaClass M g ⟨a, ha⟩ - deltaClass M g ⟨b, hb⟩ :=
  map_sub (deltaClass M g) (⟨a, ha⟩ : M.toSemifree.toDGModule.deg (-1))
    (⟨b, hb⟩ : M.toSemifree.toDGModule.deg (-1))

/-- The differential of the complex on elements. -/
theorem coe_d_toWeylComplex (m n : ℤ) (h : n + 1 = m) (x : M.piece m) :
    (show M.piece n from (((toWeylComplex k).obj M).d m n).hom x).1 =
      M.toSemifree.toDGModule.d x.1 := by
  subst h
  change (show M.piece n from
    (ChainComplex.of.d M.weylPiece M.weylBoundary (n + 1) n).hom x).1 = _
  rw [ChainComplex.of_d]
  rfl

/-- Elements of degree `n`, in the complex. -/
abbrev complexElement {n : ℤ} {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.deg n) : ((toWeylComplex k).obj M).X n :=
  show M.piece n from (⟨v, hv⟩ : M.toSemifree.toDGModule.deg n)

/-- The class kills boundaries. -/
theorem deltaClass_eq_zero_of_mem_boundaries {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.deg (-1))
    (h : v ∈ M.toSemifree.toDGModule.boundaries (-1)) : deltaClass M g ⟨v, hv⟩ = 0 := by
  obtain ⟨y, hy, rfl⟩ := h
  have hy0 : y ∈ M.toSemifree.toDGModule.deg 0 := hy
  have he : (((toWeylComplex k).obj M).d 0 (-1)).hom (complexElement M hy0) = complexElement M hv :=
    Subtype.ext (coe_d_toWeylComplex M 0 (-1) rfl _)
  have hc : (g.f (-1)).hom (complexElement M hv) = 0 := by
    rw [← he]
    refine (ConcreteCategory.congr_hom (g.comm 0 (-1)) _).symm.trans ?_
    simp
  show (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).hom.hom ((g.f (-1)).hom (complexElement M hv)) = 0
  rw [hc, map_zero]

variable (hg : QuasiIso g)

include g hg in
/-- Away from degree `-1` cycles bound. -/
theorem homologyVanishes_of_ne {n : ℤ} (hn : n ≠ -1) :
    M.toSemifree.toDGModule.HomologyVanishes n := by
  intro z hz
  obtain ⟨-, h⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff g (n + 1) n (n - 1)
    (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)).1 (hg.quasiIsoAt n)
  have : Subsingleton (((HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj
      (WeylAlgebra.principalParts k)).X n) :=
    ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  obtain ⟨y, hy⟩ := h (complexElement M hz.1) 0
    (Subtype.ext ((coe_d_toWeylComplex M n (n - 1) (sub_add_cancel n 1) _).trans hz.2))
    (Subsingleton.elim _ _)
  exact ⟨(show M.piece (n + 1) from y).1, (show M.piece (n + 1) from y).2,
    ((congrArg Subtype.val hy).trans (coe_d_toWeylComplex M (n + 1) n rfl y)).symm⟩

include hg in
/-- Every principal part is the class of a cycle. -/
theorem exists_cycle_deltaClass_eq (y : WeylAlgebra.principalParts k) :
    ∃ (v : M.toSemifree.toDGModule.carrier) (hv : v ∈ M.toSemifree.toDGModule.cycles (-1)),
      deltaClass M g ⟨v, hv.1⟩ = y := by
  obtain ⟨h, -⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff g 0 (-1) (-2)
    ((ChainComplex.prev ℤ (-1)).trans (by norm_num))
    ((ChainComplex.next ℤ (-1)).trans (by norm_num))).1 (hg.quasiIsoAt (-1))
  obtain ⟨x, w, hx, hxy⟩ := h ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).inv.hom y) (by simp)
  refine ⟨(show M.piece (-1) from x).1, ⟨(show M.piece (-1) from x).2,
    (coe_d_toWeylComplex M (-1) (-2) rfl x).symm.trans (congrArg Subtype.val hx)⟩, ?_⟩
  rw [HomologicalComplex.single_obj_d] at hxy
  have hy := congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-1)
    (WeylAlgebra.principalParts k)).hom.hom hxy
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, add_zero] at hy
  exact hy.symm.trans (Iso.inv_hom_id_apply _ y)

include hg in
/-- A cycle with class zero bounds. -/
theorem mem_boundaries_of_deltaClass_eq_zero {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.cycles (-1)) (h0 : deltaClass M g ⟨v, hv.1⟩ = 0) :
    v ∈ M.toSemifree.toDGModule.boundaries (-1) := by
  obtain ⟨-, h⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff g 0 (-1) (-2)
    ((ChainComplex.prev ℤ (-1)).trans (by norm_num))
    ((ChainComplex.next ℤ (-1)).trans (by norm_num))).1 (hg.quasiIsoAt (-1))
  obtain ⟨w, hw⟩ := h (complexElement M hv.1) 0
    (Subtype.ext ((coe_d_toWeylComplex M (-1) (-2) rfl _).trans hv.2)) (by
      rw [map_zero]
      refine ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.singleObjXSelf
        (ComplexShape.down ℤ) (-1) (WeylAlgebra.principalParts k)).hom).1 ?_)
      exact h0.trans (map_zero _).symm)
  exact ⟨(show M.piece 0 from w).1, (show M.piece 0 from w).2,
    ((congrArg Subtype.val hw).trans (coe_d_toWeylComplex M 0 (-1) rfl w)).symm⟩

/-- Polynomials keep degrees. -/
theorem polynomial_smul_mem (p : MvPolynomial (Fin 1) k) {n : ℤ}
    {v : M.toSemifree.toDGModule.carrier} (hv : v ∈ M.toSemifree.toDGModule.deg n) :
    p • v ∈ M.toSemifree.toDGModule.deg n := by
  have := M.toSemifree.toDGModule.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero p) hv
  rwa [zero_add] at this

/-- The differential is linear over the polynomials. -/
theorem d_polynomial_smul (p : MvPolynomial (Fin 1) k) (v : M.toSemifree.toDGModule.carrier) :
    M.toSemifree.toDGModule.d (p • v) = p • M.toSemifree.toDGModule.d v := by
  refine (M.toSemifree.toDGModule.d_smul v (CommDGAlgCat.mem_degreeZeroDeg_zero p)).trans ?_
  show (0 : MvPolynomial (Fin 1) k) • v + ((0 : ℤ).negOnePow : ℤ) •
    (p • M.toSemifree.toDGModule.d v) = p • M.toSemifree.toDGModule.d v
  rw [zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The coordinate is injective. -/
theorem eq_zero_of_X_smul_eq_zero {v : M.toSemifree.toDGModule.carrier}
    (hv : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • v = 0) : v = 0 := by
  let v' : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k := v
  have hv' : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • v' = 0 := hv
  exact (smul_eq_zero.1 hv').resolve_left (MvPolynomial.X_ne_zero 0)

include g hg in
/-- The homology is killed by powers of the coordinate. -/
theorem isTorsionAt_coordinate :
    M.toSemifree.toDGModule.IsTorsionAt (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) := by
  intro n z hz
  by_cases hn : n = -1
  · subst hn
    obtain ⟨j, hj⟩ := exists_pow_X_smul_eq_zero (deltaClass M g ⟨z, hz.1⟩)
    refine ⟨j, mem_boundaries_of_deltaClass_eq_zero M g hg
      (v := (MvPolynomial.X 0 ^ j : MvPolynomial (Fin 1) k) • z)
      ⟨polynomial_smul_mem M _ hz.1, (d_polynomial_smul M _ z).trans
        ((congrArg (_ • ·) hz.2).trans (smul_zero _))⟩ ?_⟩
    rw [deltaClass_smul M g _ hz.1, map_pow, WeylAlgebra.ofPolynomial_X, hj]
  · exact ⟨0, by rw [pow_zero, one_smul]; exact homologyVanishes_of_ne M g hg hn hz⟩

/-! ### The fibre at the origin -/

variable {ε : (polynomialDGAlgebra k 1).1 ⟶ groundAlgebra k}
  (hε : ∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p)

variable (ε) in
/-- The fibre at the origin of an element. -/
def originFibre : M.toSemifree.toDGModule.carrier →+
    (M.toSemifree.baseChange ε.hom).toDGModule.carrier :=
  M.toSemifree.toBaseChange ε.hom

/-- The fibre at the origin commutes with the differentials. -/
theorem originFibre_d (v : M.toSemifree.toDGModule.carrier) :
    originFibre M ε (M.toSemifree.toDGModule.d v) =
      (M.toSemifree.baseChange ε.hom).toDGModule.d (originFibre M ε v) :=
  M.toSemifree.toBaseChange_d ε.hom v

include hε in
/-- The fibre at the origin of a polynomial multiple. -/
theorem originFibre_polynomial_smul (p : MvPolynomial (Fin 1) k)
    (v : M.toSemifree.toDGModule.carrier) :
    originFibre M ε (p • v) = MvPolynomial.constantCoeff p • originFibre M ε v :=
  (M.toSemifree.toBaseChange_smul ε.hom _ v).trans (congrArg (· • _) (hε p))

include hε in
/-- The fibre at the origin kills multiples of the coordinate. -/
theorem originFibre_X_smul (v : M.toSemifree.toDGModule.carrier) :
    originFibre M ε ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • v) = 0 := by
  rw [originFibre_polynomial_smul M hε, MvPolynomial.constantCoeff_X]
  exact zero_smul _ _

include hε in
/-- An element with zero fibre at the origin is divisible by the coordinate in its degree. -/
theorem exists_eq_X_smul_of_originFibre_eq_zero {n : ℤ} {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.deg n) (h : originFibre M ε v = 0) :
    ∃ w ∈ M.toSemifree.toDGModule.deg n, v = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • w := by
  classical
  let s := Finsupp.single (0 : Fin 1) 1
  let v' : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k := v
  let w : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k :=
    v'.mapRange (fun p => p.divMonomial s) (MvPolynomial.zero_divMonomial s)
  refine ⟨w, fun i => ?_,
    (Finsupp.ext fun i => ?_ : v' = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • w)⟩
  · show w i ∈ CommDGAlgCat.degreeZeroDeg k _ (n - M.toSemifree.degree i)
    by_cases hi : n - M.toSemifree.degree i = 0
    · rw [hi]
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [Finsupp.mapRange_apply,
        show v' i = 0 from CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi (hv i),
        MvPolynomial.zero_divMonomial]
      exact zero_mem _
  · have h0 : MvPolynomial.constantCoeff (v' i) = 0 :=
      (hε _).symm.trans (DFunLike.congr_fun
        (show (show M.toSemifree.basis →₀ k from M.toSemifree.toBaseChange ε.hom v) = 0 from h) i)
    have hmod : (v' i).modMonomial s = 0 := by
      refine MvPolynomial.ext _ _ fun m => ?_
      by_cases hm : s ≤ m
      · rw [MvPolynomial.coeff_modMonomial_of_le _ hm, MvPolynomial.coeff_zero]
      · have : m = 0 := Finsupp.ext fun a => by
          obtain rfl : a = 0 := Subsingleton.elim _ _
          by_contra hne
          exact hm (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))
        subst this
        rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_zero]
        exact h0
    have := MvPolynomial.divMonomial_add_modMonomial_single (v' i) 0
    rw [hmod, add_zero] at this
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact this.symm

include hε in
/-- An element of the fibre at the origin lifts in its degree. -/
theorem exists_originFibre_eq {n : ℤ} {c : (M.toSemifree.baseChange ε.hom).toDGModule.carrier}
    (hc : c ∈ (M.toSemifree.baseChange ε.hom).toDGModule.deg n) :
    ∃ v ∈ M.toSemifree.toDGModule.deg n, originFibre M ε v = c := by
  let c' : M.toSemifree.basis →₀ k := c
  let v : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k :=
    c'.mapRange MvPolynomial.C (map_zero _)
  refine ⟨v, fun i => ?_, (Finsupp.ext fun i => ?_ :
    (show M.toSemifree.basis →₀ k from M.toSemifree.toBaseChange ε.hom v) = c')⟩
  · show v i ∈ CommDGAlgCat.degreeZeroDeg k _ (n - M.toSemifree.degree i)
    by_cases hi : n - M.toSemifree.degree i = 0
    · rw [hi]
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [Finsupp.mapRange_apply, show c' i = 0 from eq_zero_of_mem_groundDeg k hi (hc i), map_zero]
      exact zero_mem _
  · exact (hε _).trans (MvPolynomial.constantCoeff_C _ _)

/-- The fibre at the origin takes boundaries to boundaries. -/
theorem originFibre_mem_boundaries {n : ℤ} {v : M.toSemifree.toDGModule.carrier}
    (hv : v ∈ M.toSemifree.toDGModule.boundaries n) :
    originFibre M ε v ∈
      (M.toSemifree.baseChange ε.hom).toDGModule.boundaries n := by
  obtain ⟨s, hs, rfl⟩ := hv
  exact ⟨M.toSemifree.toBaseChange ε.hom s, M.toSemifree.toBaseChange_mem ε.hom hs,
    (originFibre_d M s).symm⟩

include g hg hε in
/-- Outside degree zero the fibre at the origin has no homology. -/
theorem homologyVanishes_baseChange_of_ne {n : ℤ} (hn : n ≠ 0) :
    (M.toSemifree.baseChange ε.hom).toDGModule.HomologyVanishes n := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := exists_originFibre_eq M hε hc.1
  obtain ⟨v₁, hv₁, hdv⟩ := exists_eq_X_smul_of_originFibre_eq_zero M hε
    (M.toSemifree.toDGModule.d_mem hv) ((originFibre_d M v).trans hc.2)
  have hdv₁ : M.toSemifree.toDGModule.d v₁ = 0 := eq_zero_of_X_smul_eq_zero M
    ((d_polynomial_smul M _ v₁).symm.trans
      ((congrArg M.toSemifree.toDGModule.d hdv).symm.trans (M.toSemifree.toDGModule.d_d v)))
  obtain ⟨t, ht, hdt⟩ := homologyVanishes_of_ne M g hg (n := n - 1) (by omega)
    (show v₁ ∈ M.toSemifree.toDGModule.cycles (n - 1) from ⟨hv₁, hdv₁⟩)
  rw [sub_add_cancel] at ht
  let v' := v - (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • t
  have hcyc : v' ∈ M.toSemifree.toDGModule.cycles n :=
    DGModule.mem_cycles.2 ⟨sub_mem hv (polynomial_smul_mem M _ ht), by
    rw [map_sub, d_polynomial_smul, hdt, hdv]
    exact sub_self _⟩
  have hv' : v' ∈ M.toSemifree.toDGModule.deg n := (DGModule.mem_cycles.1 hcyc).1
  have hπ : originFibre M ε v' = originFibre M ε v :=
    (map_sub _ v _).trans ((congrArg (_ - ·) (originFibre_X_smul M hε t)).trans (sub_zero _))
  rw [← hπ]
  by_cases hn' : n = -1
  · subst hn'
    obtain ⟨y, hy⟩ := exists_X_smul_eq (deltaClass M g ⟨v', hv'⟩)
    obtain ⟨x, hx, rfl⟩ := exists_cycle_deltaClass_eq M g hg y
    obtain ⟨hx₁, hdx⟩ := DGModule.mem_cycles.1 hx
    let p : MvPolynomial (Fin 1) k := MvPolynomial.X 0
    have hpx : p • x ∈ M.toSemifree.toDGModule.deg (-1) := polynomial_smul_mem M p hx₁
    have hsub : v' - p • x ∈ M.toSemifree.toDGModule.deg (-1) := sub_mem hv' hpx
    have hcl : deltaClass M g ⟨v' - p • x, hsub⟩ = 0 := by
      refine (deltaClass_sub M g hv' hpx hsub).trans ?_
      rw [deltaClass_smul M g p hx₁, WeylAlgebra.ofPolynomial_X, hy, sub_self]
    have hb := originFibre_mem_boundaries M (ε := ε)
      (mem_boundaries_of_deltaClass_eq_zero M g hg
        (DGModule.mem_cycles.2 ⟨hsub, by
          rw [map_sub, (DGModule.mem_cycles.1 hcyc).2, d_polynomial_smul, hdx, smul_zero,
            sub_zero]⟩) hcl)
    rwa [show originFibre M ε (v' - p • x) = originFibre M ε v'
      from (map_sub _ v' _).trans ((congrArg (_ - ·) (originFibre_X_smul M hε x)).trans
        (sub_zero _))] at hb
  · exact originFibre_mem_boundaries M (homologyVanishes_of_ne M g hg hn' hcyc)

variable {w u : M.toSemifree.toDGModule.carrier} (hw : w ∈ M.toSemifree.toDGModule.deg (-1))
  (hdw : M.toSemifree.toDGModule.d w = 0)
  (hwclass : deltaClass M g ⟨w, hw⟩ = WeylAlgebra.principalPart k (T (-1)))
  (hu : u ∈ M.toSemifree.toDGModule.deg 0)
  (hdu : M.toSemifree.toDGModule.d u = (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • w)

include hwclass in
/-- The class of a multiple of `w`. -/
theorem deltaClass_C_smul (a : k)
    (h : (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w ∈ M.toSemifree.toDGModule.deg (-1)) :
    deltaClass M g ⟨(MvPolynomial.C a : MvPolynomial (Fin 1) k) • w, h⟩ =
      algebraMap k (WeylAlgebra k (Fin 1)) a • WeylAlgebra.principalPart k (T (-1)) := by
  rw [deltaClass_smul M g _ hw h, hwclass]
  exact congrArg (· • _) (WeylAlgebra.ofPolynomial.commutes a)

include g hg hε hw hdw hwclass hu hdu in
/-- The cycles of degree zero of the fibre are multiples of that of `u`. -/
theorem exists_sub_smul_mem_boundaries {c : (M.toSemifree.baseChange ε.hom).toDGModule.carrier}
    (hc : c ∈ (M.toSemifree.baseChange ε.hom).toDGModule.cycles 0) :
    ∃ a : k, a • originFibre M ε u - c ∈
      (M.toSemifree.baseChange ε.hom).toDGModule.boundaries 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_originFibre_eq M hε hc.1
  have hd₀ : M.toSemifree.toDGModule.d v ∈ M.toSemifree.toDGModule.deg (-1) :=
    (zero_sub (1 : ℤ)) ▸ M.toSemifree.toDGModule.d_mem hv
  obtain ⟨v₁, hv₁, hdv⟩ := exists_eq_X_smul_of_originFibre_eq_zero M hε hd₀
    ((originFibre_d M v).trans hc.2)
  have hdv₁ : M.toSemifree.toDGModule.d v₁ = 0 := eq_zero_of_X_smul_eq_zero M
    ((d_polynomial_smul M _ v₁).symm.trans
      ((congrArg M.toSemifree.toDGModule.d hdv).symm.trans (M.toSemifree.toDGModule.d_d v)))
  have hcls : (WeylAlgebra.X 0 : WeylAlgebra k (Fin 1)) • deltaClass M g ⟨v₁, hv₁⟩ = 0 := by
    rw [← WeylAlgebra.ofPolynomial_X, ← deltaClass_smul M g _ hv₁ (polynomial_smul_mem M _ hv₁)]
    exact deltaClass_eq_zero_of_mem_boundaries M g _ (DGModule.mem_boundaries.2 ⟨v, hv, hdv⟩)
  obtain ⟨a, ha⟩ := exists_eq_smul_of_X_smul_eq_zero hcls
  refine ⟨a, ?_⟩
  have hCw : (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w ∈ M.toSemifree.toDGModule.deg (-1) :=
    polynomial_smul_mem M _ hw
  have hsub : v₁ - (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w ∈
      M.toSemifree.toDGModule.deg (-1) := sub_mem hv₁ hCw
  have hcl : deltaClass M g ⟨v₁ - (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w, hsub⟩ = 0 :=
    (deltaClass_sub M g hv₁ hCw hsub).trans
      (sub_eq_zero.2 (ha.trans (deltaClass_C_smul M g hw hwclass a hCw).symm))
  obtain ⟨t, ht, hdt⟩ := DGModule.mem_boundaries.1 (mem_boundaries_of_deltaClass_eq_zero M g hg
    (v := v₁ - (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w)
    (DGModule.mem_cycles.2 ⟨hsub, by
      rw [map_sub, hdv₁, d_polynomial_smul, hdw, smul_zero, sub_zero]⟩) hcl)
  have ht' : t ∈ M.toSemifree.toDGModule.deg 0 := ht
  have hb := originFibre_mem_boundaries M (ε := ε) (homologyVanishes_of_ne M g hg (n := 0)
    (by norm_num) (show (MvPolynomial.C a : MvPolynomial (Fin 1) k) • u +
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • t - v ∈ M.toSemifree.toDGModule.cycles 0 from
      DGModule.mem_cycles.2
        ⟨sub_mem (add_mem (polynomial_smul_mem M _ hu) (polynomial_smul_mem M _ ht')) hv, by
        rw [map_sub, map_add, d_polynomial_smul, d_polynomial_smul, hdu, hdt, hdv, smul_sub,
          smul_comm (MvPolynomial.C a : MvPolynomial (Fin 1) k)
            (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) w]
        abel⟩))
  rwa [map_sub, map_add, originFibre_X_smul M hε, add_zero, originFibre_polynomial_smul M hε,
    MvPolynomial.constantCoeff_C] at hb

include g hε hw hwclass hu hdu in
/-- No nonzero multiple of the cycle of `u` bounds in the fibre. -/
theorem eq_zero_of_smul_mem_boundaries {a : k}
    (h : a • originFibre M ε u ∈
      (M.toSemifree.baseChange ε.hom).toDGModule.boundaries 0) : a = 0 := by
  obtain ⟨y, hy, hdy⟩ := h
  obtain ⟨s, hs, rfl⟩ := exists_originFibre_eq M hε hy
  have hds : M.toSemifree.toDGModule.d s ∈ M.toSemifree.toDGModule.deg 0 :=
    (add_sub_cancel_right (0 : ℤ) 1) ▸ M.toSemifree.toDGModule.d_mem hs
  obtain ⟨t, ht, hut⟩ := exists_eq_X_smul_of_originFibre_eq_zero M hε
    (sub_mem (polynomial_smul_mem M (MvPolynomial.C a) hu) hds) (by
      rw [map_sub, originFibre_polynomial_smul M hε, MvPolynomial.constantCoeff_C]
      exact sub_eq_zero.2 (hdy.symm.trans (originFibre_d M s).symm))
  have key : M.toSemifree.toDGModule.d t = (MvPolynomial.C a : MvPolynomial (Fin 1) k) • w := by
    refine sub_eq_zero.1 (eq_zero_of_X_smul_eq_zero M ?_)
    have h := congrArg M.toSemifree.toDGModule.d hut
    rw [map_sub, d_polynomial_smul, hdu, M.toSemifree.toDGModule.d_d, sub_zero,
      d_polynomial_smul] at h
    rw [smul_sub, ← h, smul_comm (MvPolynomial.C a : MvPolynomial (Fin 1) k)
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) w, sub_self]
  have ha := deltaClass_eq_zero_of_mem_boundaries M g (polynomial_smul_mem M (MvPolynomial.C a) hw)
    (DGModule.mem_boundaries.2 ⟨t, ht, key⟩)
  rw [deltaClass_C_smul M g hw hwclass] at ha
  exact eq_zero_of_smul_principalPart_eq_zero ha

include g hg hε in
/-- The fibre at the origin is quasi-isomorphic to `k` in degree zero. -/
theorem exists_unit_quasiIso :
    ∃ f : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule ⟶
        (M.toSemifree.baseChange ε.hom).toDGModule,
      DGModule.quasiIsomorphisms (groundAlgebra k).obj f := by
  obtain ⟨w, hw, hwclass⟩ := exists_cycle_deltaClass_eq M g hg
    (WeylAlgebra.principalPart k (T (-1)))
  have hw₁ : w ∈ M.toSemifree.toDGModule.deg (-1) := hw.1
  have hdw : M.toSemifree.toDGModule.d w = 0 := hw.2
  obtain ⟨u, hu', hdu⟩ := mem_boundaries_of_deltaClass_eq_zero M g hg
    (v := (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • w)
    ⟨polynomial_smul_mem M _ hw₁, (d_polynomial_smul M _ w).trans
      ((congrArg (_ • ·) hdw).trans (smul_zero _))⟩ (by
      rw [deltaClass_smul M g _ hw₁, hwclass, WeylAlgebra.ofPolynomial_X]
      exact X_smul_principalPart_T_neg_one)
  have hu : u ∈ M.toSemifree.toDGModule.deg 0 := hu'
  have hz : (M.toSemifree.baseChange ε.hom).toDGModule.d (originFibre M ε u) = 0 :=
    (originFibre_d M u).symm.trans
      ((congrArg (originFibre M ε) hdu).trans (originFibre_X_smul M hε w))
  let f := (SemifreeModule.unit (groundAlgebra k).obj).lift
    (N := (M.toSemifree.baseChange ε.hom).toDGModule) (fun _ => originFibre M ε u)
    (fun _ => M.toSemifree.toBaseChange_mem ε.hom hu) fun _ => hz.trans (map_zero _).symm
  have hf : ∀ x : PUnit.{u + 1} →₀ k, f.toLinearMap x = x PUnit.unit • originFibre M ε u :=
    fun x => by
      show Finsupp.linearCombination _ (fun _ => originFibre M ε u) x = _
      exact (congrArg (Finsupp.linearCombination _ _) (Finsupp.unique_single x)).trans
        (Finsupp.linearCombination_single _ _ _)
  have hP : ∀ {m : ℤ}, m ≠ 0 → ∀ {y : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.carrier},
      y ∈ (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.deg m → y = 0 :=
    fun {m} hm {y} hy =>
      (Finsupp.ext fun i => eq_zero_of_mem_groundDeg k (by simpa using hm) (hy i) :
        (show PUnit.{u + 1} →₀ k from y) = 0)
  refine ⟨f, fun n => ⟨fun c hc => ?_, fun x hx hb => ?_⟩⟩
  · by_cases hn : n = 0
    · subst hn
      obtain ⟨a, ha⟩ := exists_sub_smul_mem_boundaries M g hg hε hw₁ hdw hwclass hu hdu hc
      let x : PUnit.{u + 1} →₀ k := Finsupp.single PUnit.unit a
      have hx : (show (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.carrier from x) ∈
          (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.deg 0 :=
        (SemifreeModule.unit (groundAlgebra k).obj).single_mem (m := 0) (by simp [groundDeg])
          (add_zero _)
      refine ⟨x, DGModule.mem_cycles.2 ⟨hx, hP (by decide)
        ((SemifreeModule.unit (groundAlgebra k).obj).toDGModule.d_mem hx)⟩, ?_⟩
      rw [show f.toLinearMap x = a • originFibre M ε u from
        (hf x).trans (congrArg (· • _) Finsupp.single_eq_same)]
      exact ha
    · exact ⟨0, zero_mem _, by
        rw [map_zero, zero_sub]
        exact neg_mem (homologyVanishes_baseChange_of_ne M g hg hε hn hc)⟩
  · suffices hx0 : x = 0 by
      rw [hx0]
      exact zero_mem _
    by_cases hn : n = 0
    · subst hn
      have ha := eq_zero_of_smul_mem_boundaries M g hε hw₁ hwclass hu hdu
        (a := (show PUnit.{u + 1} →₀ k from x) PUnit.unit) (by rw [← hf]; exact hb)
      exact (Finsupp.ext fun i => ha : (show PUnit.{u + 1} →₀ k from x) = 0)
    · exact hP hn (DGModule.mem_cycles.1 hx).1

variable (k) in
include hε in
/-- **A connection with the delta module as homology**: torsion at the coordinate, and with fibre
`k` at the origin. -/
theorem exists_deltaConnection :
    ∃ (M : ConnectionModule (lineDerivation k)) (g : (toWeylComplex k).obj M ⟶
        (HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj
          (WeylAlgebra.principalParts k)),
      QuasiIso g ∧
        M.toSemifree.toDGModule.IsTorsionAt (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ∧
        ∃ f : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule ⟶
            (M.toSemifree.baseChange ε.hom).toDGModule,
          DGModule.quasiIsomorphisms (groundAlgebra k).obj f := by
  obtain ⟨G, α, -, hα, -, -⟩ := DeRhamLine.exists_connectionReplacement k
  exact ⟨_, α.app _, hα _, isTorsionAt_coordinate _ _ (hα _),
    exists_unit_quasiIso _ _ (hα _) hε⟩

end DerivedGeometry.ClosedSupport

end
