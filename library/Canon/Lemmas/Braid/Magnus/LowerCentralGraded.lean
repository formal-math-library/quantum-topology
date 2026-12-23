/-
The graded Lie algebra of the lower central series of the pure braid group.
-/
import Canon.GroupTheory.LowerCentralGraded
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv

/-!
# The graded Lie algebra of the lower central series of the pure braid group

The classes in the Drinfeld–Kohno Lie algebra define a linear map on the graded Lie algebra of
the lower central series of the pure braid group, and so that Lie algebra is isomorphic to the
Drinfeld–Kohno Lie algebra (`Braid.exists_lieEquiv_lowerCentralGradedAux`).
-/

open scoped TensorProduct DirectSum commutatorElement

namespace Braid

open ChordDiagram Group Group.LowerCentralGraded

attribute [local instance] Group.LowerCentralGraded.commGroupQuot

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

/-- The classes in the Drinfeld–Kohno Lie algebra on a quotient of two consecutive terms. -/
noncomputable def quotClass (k : ℕ+) :
    Piece ↥(PureBraidGroup n) k →ₗ[ℤ] DrinfeldKohnoLieAlgebra F n :=
  (MonoidHom.toAdditiveLeft (QuotientGroup.lift (nextTerm ↥(PureBraidGroup n) k)
    (MonoidHom.mk' (fun g : term ↥(PureBraidGroup n) k =>
        Multiplicative.ofAdd (infinitesimalClass F k.natPred (g : ↥(PureBraidGroup n))))
      fun g h => congrArg Multiplicative.ofAdd (infinitesimalClass_mul g.2 h.2))
    fun g hg => congrArg Multiplicative.ofAdd (infinitesimalClass_eq_zero
      (by rw [PNat.natPred_add_one]; exact hg)))).toIntLinearMap

/-- The classes in the Drinfeld–Kohno Lie algebra on the graded Lie algebra of the lower central
series. -/
noncomputable def gradedClass :
    LowerCentralGraded F ↥(PureBraidGroup n) →ₗ[F] DrinfeldKohnoLieAlgebra F n :=
  DirectSum.toModule F ℕ+ _ fun k => LinearMap.liftBaseChange F (quotClass F k)

/-- The linear map on a class. -/
theorem gradedClass_cls (k : ℕ+) (g : term ↥(PureBraidGroup n) k) :
    gradedClass F (cls F k g) = infinitesimalClass F k.natPred (g : ↥(PureBraidGroup n)) := by
  rw [cls, incl, gradedClass]
  erw [DirectSum.toModule_lof]
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

open Classical in
/-- The class of a braid in degree `a + 1` of the graded Lie algebra, `0` outside its term. -/
noncomputable def gradedOf (a : ℕ) (g : ↥(PureBraidGroup n)) :
    LowerCentralGraded F ↥(PureBraidGroup n) :=
  if hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a then
    cls F a.succPNat ⟨g, hg⟩ else 0

variable {F}

omit [CharZero F] in
/-- The class of a braid that lies in the term. -/
theorem gradedOf_of_mem {a : ℕ} {g : ↥(PureBraidGroup n)}
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a) :
    gradedOf F a g = cls F a.succPNat ⟨g, hg⟩ :=
  dif_pos hg

variable (F n) in
omit [CharZero F] in
/-- The part of degree `a + 1` is spanned by the classes. -/
theorem degreePart_eq_span (a : ℕ) :
    degreePart F ↥(PureBraidGroup n) a.succPNat = Submodule.span F (gradedOf F a ''
      ((⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a : Set ↥(PureBraidGroup n))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul r q =>
      induction q using Additive.rec with | _ q => ?_
      induction q using QuotientGroup.induction_on with | H g => ?_
      have e : r ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot ↥(PureBraidGroup n) a.succPNat) =
          r • ((1 : F) ⊗ₜ[ℤ]
            Additive.ofMul (QuotientGroup.mk g : Quot ↥(PureBraidGroup n) a.succPNat)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [e, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨g, g.2, gradedOf_of_mem g.2⟩)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · rintro _ ⟨g, hg, rfl⟩
    rw [gradedOf_of_mem hg]
    exact ⟨_, rfl⟩

variable (F n) in
/-- The Drinfeld–Kohno Lie algebra is the graded Lie algebra of the lower central series of the
pure braid group, degree by degree, a generator going to the class of its braid. -/
theorem exists_lieEquiv_lowerCentralGradedAux :
    ∃ e : DrinfeldKohnoLieAlgebra F n ≃ₗ⁅F⁆ LowerCentralGraded F ↥(PureBraidGroup n),
      (∀ k : ℕ+, (DrinfeldKohnoLieAlgebra.gradedPart F n k).map e.toLieHom.toLinearMap =
        degreePart F ↥(PureBraidGroup n) k) ∧
      ∀ (i j : Fin n) (h : i ≠ j), e (DrinfeldKohnoLieAlgebra.gen F i j h) =
        classOf F 1 (pureA i j) (Subgroup.mem_top _) := by
  obtain ⟨e, he, hdeg⟩ := exists_lieEquiv_of_classes (gradedOf F) (gradedClass F (n := n))
    (fun a g hg h hh => by
      rw [gradedOf_of_mem hg, gradedOf_of_mem hh, gradedOf_of_mem (mul_mem hg hh), ← cls_mul]
      rfl)
    (fun a g hg => by
      rw [gradedOf_of_mem (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ a) hg)]
      exact cls_eq_zero F hg)
    (fun a b g hg h hh => by
      have hgh : ⁅g, h⁆ ∈ pureLCS n (a + b + 1) :=
        commutator_mem hg hh le_rfl
      rw [gradedOf_of_mem hg, gradedOf_of_mem hh, gradedOf_of_mem hgh]
      refine (cls_congr F (k := (a + b + 1).succPNat) (k' := a.succPNat + b.succPNat)
        (g := ⟨⁅g, h⁆, hgh⟩) (g' := ⟨⁅g, h⁆, commutator_mem hg hh (natPred_add _ _).le⟩)
        ?_ rfl).trans
        (bracketHom_cls F a.succPNat b.succPNat ⟨g, hg⟩ ⟨h, hh⟩).symm
      exact PNat.eq (by simp only [PNat.add_coe, Nat.succPNat_coe]; omega))
    (eq_top_iff.mpr fun z _ => by
      induction z using induction_incl with
      | zero => exact zero_mem _
      | incl k w =>
        obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
        have hw : incl F _ a.succPNat w ∈ degreePart F ↥(PureBraidGroup n) a.succPNat := ⟨w, rfl⟩
        rw [degreePart_eq_span] at hw
        exact Submodule.span_mono
          (Set.subset_iUnion
            (fun a => gradedOf F a '' (pureLCS n a : Set ↥(PureBraidGroup n))) a) hw
      | add u v hu hv => exact add_mem (hu trivial) (hv trivial))
    (fun a g hg => by rw [gradedOf_of_mem hg, gradedClass_cls]; rfl)
  refine ⟨e, fun k => ?_, fun i j h => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
    rw [degreePart_eq_span, Nat.succPNat_coe]
    exact hdeg a
  · rw [he i j h, gradedOf_of_mem (Subgroup.mem_top _)]
    rfl

end Braid
