import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.SingularSupport.ParameterClass

/-!
# The value of classes of degree two at a parameter

Let `e` of degree one in a semifree algebra have as differential a constant. A class of degree
two, a class of maps from the differentials, has a value at `de` in `H₀`, linear in the class.
The values of related classes correspond, and `e` may be changed by a boundary.

## Main definitions

* `DerivedGeometry.DG.parameterValue he hde`: the value.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

theorem universalDerivation_algebraMap (c : k) :
    universalDerivation A (algebraMap k A.obj.carrier c) = 0 :=
  Subtype.ext (sub_eq_zero.2 (((derivationSection A).hom.toAlgHom.commutes c).trans
    ((zeroSection A).hom.toAlgHom.commutes c).symm))

/-- The differentials of an element with constant differential form a cycle. -/
theorem d_universalDerivation_eq_zero {a : A.obj.carrier} {c : k}
    (ha : A.obj.d a = algebraMap k A.obj.carrier c) :
    (differentials A).d (universalDerivation A a) = 0 := by
  rw [← universalDerivation_d, ha, universalDerivation_algebraMap]

variable (hA : IsSemifree A) {e : A.obj.carrier} (he : e ∈ A.obj.deg 1) {c : k}
  (hde : A.obj.d e = algebraMap k A.obj.carrier c)

include hA he in
theorem mem_zeroCycles_value (f : homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    (f.1 (universalDerivation A e) : A.obj.carrier) ∈ A.obj.deg 0 ∧
      A.obj.d (f.1 (universalDerivation A e)) = 0 :=
  ⟨f.2.1.1 (universalDerivation_mem he),
    (FreeGenerators.nonempty_of_isSemifree hA).some.eq_zero_of_neg
      (show (1 + -1 - 1 : ℤ) < 0 by norm_num)
      (A.obj.d_mem (f.2.1.1 (universalDerivation_mem he)))⟩

include he hde in
/-- A boundary among the maps of degree `-1` has as value a boundary. -/
theorem value_mem_boundaries {N : DGModule A.obj} {g : (differentials A).carrier →+ N.carrier}
    (hg : g ∈ homBoundaries (differentials A) N (-1)) :
    ∃ y ∈ N.deg 1, N.d y = g (universalDerivation A e) := by
  obtain ⟨w, hw, rfl⟩ := hg
  refine ⟨w (universalDerivation A e), ?_, ?_⟩
  · have := hw.1 (universalDerivation_mem he)
    rwa [show (1 + (-1 + 1) : ℤ) = 1 by norm_num] at this
  · rw [homD_apply, d_universalDerivation_eq_zero hde, map_zero, smul_zero, sub_zero]

variable [Fact (IsSemifree A)]

/-- The value of a class of degree two at `e`. -/
def parameterValue : DegreeTwoClass A →ₗ[zeroHomology A] zeroHomology A :=
  let g : homCycles (differentials A) (DGModule.self A.obj) (-1) →+ A.zeroCycles :=
    AddMonoidHom.mk' (fun f => ⟨f.1 (universalDerivation A e), mem_zeroCycles_value hA he f⟩)
      fun _ _ => Subtype.ext rfl
  let l : DegreeTwoClass A →+ A.zeroHomology :=
    QuotientAddGroup.lift _ ((CommDGAlgCat.toZeroHomology A).toLinearMap.toAddMonoidHom.comp g) fun f hf =>
      Ideal.Quotient.eq_zero_iff_mem.2
        (show g f ∈ CommDGAlgCat.zeroBoundaries A from value_mem_boundaries he hde hf)
  { toFun := l
    map_add' := map_add l
    map_smul' := fun a ξ => by
      obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
      induction ξ using QuotientAddGroup.induction_on with
      | H f =>
        refine Eq.trans ?_
          (map_mul (CommDGAlgCat.toZeroHomology A) a ⟨f.1 (universalDerivation A e), mem_zeroCycles_value hA he f⟩)
        rfl }

theorem parameterValue_homClass (f : homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    parameterValue hA he hde (homClass f) =
      CommDGAlgCat.toZeroHomology A ⟨f.1 (universalDerivation A e), mem_zeroCycles_value hA he f⟩ :=
  rfl

/-- A boundary added to `e` does not change the value. -/
theorem parameterValue_eq_of_boundary {e' : A.obj.carrier} (he' : e' ∈ A.obj.deg 1)
    (hde' : A.obj.d e' = algebraMap k A.obj.carrier c) {h : A.obj.carrier}
    (hh : h ∈ A.obj.deg 2) (hee : e' = e + A.obj.d h) :
    parameterValue hA he' hde' = parameterValue hA he hde := by
  refine LinearMap.ext fun ξ => ?_
  induction ξ using QuotientAddGroup.induction_on with
  | H f =>
    refine (parameterValue_homClass hA he' hde' f).trans
      (Eq.trans ?_ (parameterValue_homClass hA he hde f).symm)
    refine Ideal.Quotient.eq.2 ⟨-(f.1 (universalDerivation A h) : A.obj.carrier), ?_, ?_⟩
    · have := f.2.1.1 (universalDerivation_mem hh)
      rw [show (2 + -1 : ℤ) = 1 by norm_num] at this
      exact neg_mem this
    · have hf := DFunLike.congr_fun (AddMonoidHom.mem_ker.1 f.2.2) (universalDerivation A h)
      rw [homD_apply, ← universalDerivation_d, Int.negOnePow_neg, Int.negOnePow_one] at hf
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add,
        AddMonoidHom.zero_apply] at hf
      show A.obj.d (-(f.1 (universalDerivation A h) : A.obj.carrier)) =
        f.1 (universalDerivation A e') - f.1 (universalDerivation A e)
      rw [hee, map_add (universalDerivation A), map_add f.1]
      refine (map_neg A.obj.d (f.1 (universalDerivation A h) : A.obj.carrier)).trans ?_
      exact (neg_eq_of_add_eq_zero_right hf).trans (add_sub_cancel_left _ _).symm

/-- The values of related classes correspond. -/
theorem zeroHomologyMap_parameterValue [Fact (IsSemifree B)] (hB : IsSemifree B) (φ : A ⟶ B)
    {ξ : DegreeTwoClass A} {ξ' : DegreeTwoClass B} (h : IsRelatedClass φ ξ ξ') :
    zeroHomologyMap φ (parameterValue hA he hde ξ) =
      parameterValue hB (e := φ.hom.toAlgHom e) (φ.hom.map_mem he)
        (by rw [← φ.hom.map_d, hde, AlgHom.commutes]) ξ' := by
  obtain ⟨f, f', rfl, rfl, g, hg, hfg⟩ := exists_cycles_of_isRelatedClass φ h
  rw [parameterValue_homClass, parameterValue_homClass, zeroHomologyMap_toZeroHomology]
  refine Ideal.Quotient.eq.2 ?_
  obtain ⟨y, hy, hdy⟩ := value_mem_boundaries he hde hg
  exact ⟨y, hy, hdy.trans (eq_sub_of_add_eq' (hfg e).symm)⟩

/-- At `e` with `de = c` the class of a derivation `D` of the ground ring has the value
`- D c`. -/
theorem parameterValue_parameterClass [Algebra ℚ k] (G : FreeGenerators A) (D : Derivation ℤ k k) :
    parameterValue hA he hde (G.parameterClass D) = - algebraMap k (zeroHomology A) (D c) := by
  refine (parameterValue_homClass hA he hde _).trans ?_
  rw [← (CommDGAlgCat.toZeroHomology A).commutes, ← map_neg]
  refine Ideal.Quotient.eq.2 ⟨G.coefficientMap D e, G.coefficientMap_mem D he, ?_⟩
  change _ = G.parameterMap D (universalDerivation A e) - -algebraMap k A.obj.carrier (D c)
  rw [G.parameterMap_universalDerivation, G.parameterDerivation_apply, hde,
    G.coefficientMap_algebraMap]
  abel

end DerivedGeometry.DG

end
