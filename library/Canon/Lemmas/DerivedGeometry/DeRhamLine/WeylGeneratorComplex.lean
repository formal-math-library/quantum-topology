import Canon.Lemmas.Algebra.Homology.FreeChainClasses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylGenerator
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylResolution

/-!
# The complex of the free connection on the line

As a complex of modules over the Weyl algebra, the free connection on `e 0, e 1, …` is the Weyl
algebra in degree zero: `w` goes to `w • e 0`, and `q(x) ∂^j` to `q e j`.

## Main results

* `DerivedGeometry.DeRhamLine.nonempty_toWeylComplex_weylGenerator_iso`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k]

attribute [local instance] ConnectionModule.polynomialModule

/-- The generator `e j` in degree zero. -/
private def genPiece (j : ℕ) : (weylGenerator k).weylPiece 0 :=
  ⟨(Finsupp.single (ULift.up j) 1 : ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k),
    fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _⟩

/-- The value of an element of degree zero on the generators. -/
private def pieceValue (x : (weylGenerator k).weylPiece 0) :
    ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k :=
  x.1

private theorem D_smul_genPiece (j : ℕ) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • genPiece k j = genPiece k (j + 1) := by
  refine (((weylGenerator k).pieceConnection 0).D_smul_section 0 (genPiece k j)).trans ?_
  refine Subtype.ext ((weylGeneratorDel_single k _ _).trans ?_)
  rw [MvPolynomial.pderiv_one, Finsupp.single_zero, zero_add]
  rfl

private theorem D_pow_smul_genPiece (j : ℕ) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) ^ j • genPiece k 0 = genPiece k j := by
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih => rw [pow_succ', mul_smul, ih, D_smul_genPiece]

attribute [local instance] leftPolynomialModule in
/-- `w ↦ w • e 0` is a bijection of the Weyl algebra with the free connection in degree zero. -/
private theorem bijective_smul_genPiece :
    Function.Bijective fun w : WeylAlgebra k (Fin 1) => w • genPiece k 0 := by
  refine (linearCombination_D_pow_bijective.of_comp_iff _).1 ?_
  let E : (ℕ →₀ Polynomial k) ≃+ (ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k) :=
    (Finsupp.domCongr Equiv.ulift.symm).trans
      (Finsupp.mapRange.addEquiv (toCoordinate k).symm.toAddEquiv)
  have key : ∀ l : ℕ →₀ Polynomial k,
      pieceValue k (Finsupp.linearCombination (Polynomial k)
        (fun j : ℕ => (WeylAlgebra.D default : WeylAlgebra k (Fin 1)) ^ j) l • genPiece k 0) =
        E l := by
    intro l
    induction l using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero, zero_smul]
      rfl
    | add a b ha hb =>
      rw [map_add, map_add, add_smul, ← ha, ← hb]
      rfl
    | single j q =>
      rw [Finsupp.linearCombination_single]
      change pieceValue k ((coordPoly k (Fin 1) q *
        (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) ^ j) • genPiece k 0) = _
      rw [mul_smul, D_pow_smul_genPiece,
        ← (toCoordinate k).apply_symm_apply q, coordPoly_toCoordinate]
      refine (congrArg Subtype.val (((weylGenerator k).pieceConnection 0).ofPolynomial_smul_section
        ((toCoordinate k).symm q) (genPiece k j))).trans ?_
      rw [AlgEquiv.apply_symm_apply]
      refine (Finsupp.smul_single ((toCoordinate k).symm q) (ULift.up j)
        (1 : MvPolynomial (Fin 1) k)).trans ?_
      simp [E, Finsupp.domCongr_apply]
  refine ⟨fun a b h => E.injective ?_, fun x => ⟨E.symm (pieceValue k x), Subtype.ext ?_⟩⟩
  · rw [← key, ← key]
    exact congrArg (pieceValue k) h
  · exact (key _).trans (E.apply_symm_apply _)

/-- The free connection vanishes outside degree zero. -/
private theorem isZero_weylPiece {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((weylGenerator k).weylPiece n) := by
  have : Subsingleton ((weylGenerator k).weylPiece n) :=
    ⟨fun x y => Subtype.ext (Finsupp.ext fun a => by
      have hx : ∀ z : (weylGenerator k).weylPiece n,
          (show ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k from z.1) a = 0 := fun z =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (show n - 0 ≠ 0 by simpa using hn) (z.2 a)
      exact (hx x).trans (hx y).symm)⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- **The complex of the free connection on the line is the Weyl algebra in degree zero.** -/
theorem nonempty_toWeylComplex_weylGenerator_iso :
    Nonempty ((toWeylComplex k).obj (weylGenerator k) ≅
      ModuleCat.freeSingle (WeylAlgebra k (Fin 1)) 0) := by
  let φ : ModuleCat.of (WeylAlgebra k (Fin 1)) (WeylAlgebra k (Fin 1)) ⟶
      (weylGenerator k).weylPiece 0 :=
    ModuleCat.ofHom (X := WeylAlgebra k (Fin 1)) (Y := (weylGenerator k).weylPiece 0)
      (LinearMap.toSpanSingleton _ ((weylGenerator k).weylPiece 0) (genPiece k 0))
  have hφ : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 (bijective_smul_genPiece k)
  let f := HomologicalComplex.mkHomFromSingle (K := (toWeylComplex k).obj (weylGenerator k)) φ
    fun i hi => (isZero_weylPiece k (by rintro rfl; simp at hi)).eq_of_tgt _ _
  have : ∀ n, IsIso (f.f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      rw [show f.f 0 = _ ≫ φ from HomologicalComplex.mkHomFromSingle_f _ _]
      exact IsIso.comp_isIso' inferInstance hφ
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ n hn).isIso (isZero_weylPiece k hn) _
  have := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨(asIso f).symm⟩

end DerivedGeometry.DeRhamLine

end
