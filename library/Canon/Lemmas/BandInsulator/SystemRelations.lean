import Canon.Lemmas.BandInsulator.SystemSplitting
import Canon.Lemmas.BandInsulator.GradedModel
import Canon.Lemmas.BandInsulator.KHom

/-!
# The graded band of a gapped system respects the relations

The band of a system graded by the sign of a Hamiltonian, and the band of an insulator pair with
the two signs, turn direct sums into direct sums up to isomorphism and paths of Hamiltonians into
paths of gradations.

## Main definitions

* `AltlandZirnbauer.GappedSystem.bandGraded`: the graded band of a system.
* `AltlandZirnbauer.InsulatorPair.bandTriple`: the triple of a pair.

## Main results

* `AltlandZirnbauer.GappedSystem.mk_bandGraded_of_isDirectSum`,
  `AltlandZirnbauer.GappedSystem.mk_bandGraded_of_homotopic` and the same for pairs.
-/

noncomputable section

open KTheory Matrix Bundle

namespace AltlandZirnbauer

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d}

instance LatticeSymmetry.compactSpace_twist : CompactSpace σ.twist.space :=
  inferInstanceAs (CompactSpace σ.Torus)

instance LatticeSymmetry.t2Space_twist : T2Space σ.twist.space :=
  inferInstanceAs (T2Space σ.Torus)

instance LatticeSymmetry.fintype_twist : Fintype (σ.twist.sym ⧸ σ.twist.kernel) :=
  haveI := σ.finiteIndex
  haveI : Finite (σ.twist.sym ⧸ σ.twist.kernel) :=
    inferInstanceAs (Finite (σ.sym ⧸ σ.translations))
  Fintype.ofFinite _

namespace LatticeSystem

variable {S Q R : LatticeSystem σ}

/-- The sign of a Hamiltonian on the band. -/
def Hamiltonian.sign (H : S.Hamiltonian) : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ :=
  S.bandFrame.flatField H.field

/-- The sign of a Hamiltonian is a sign field. -/
lemma Hamiltonian.isSign_sign (H : S.Hamiltonian) : S.bandFrame.IsSign H.sign :=
  H.isGapped_field.isSign_flatField

/-- Signs depend continuously on the Hamiltonian. -/
lemma continuous_sign {a : unitInterval → S.Hamiltonian} (ha : Continuous fun t => (a t).op) :
    Continuous fun p : unitInterval × σ.twist.space => (a p.1).sign p.2 :=
  BandFrame.continuous_flatField (B := S.bandFrame) (a := fun t χ => (a t).field χ)
    (Hamiltonian.continuous_field (S := S) (a := a) ha) fun t => (a t).isGapped_field

/-- The bundle of a band sum is that of a splitting. -/
theorem Splitting.exists_sumMap (s : Splitting S Q R) :
    ∃ f, S.bandFrame.twisted.IsSumMap Q.bandFrame.twisted R.bandFrame.twisted f ∧
      ∀ (χ : σ.twist.space) (v : S.bandFrame.twisted.bundle.E χ),
        ((f χ v).1.1 = s.left χ *ᵥ v.1) ∧ (f χ v).2.1 = s.right χ *ᵥ v.1 := by
  have hW : S.bandFrame.Intertwines (Q.bandFrame.sum R.bandFrame)
      fun χ => fromRows (s.left χ) (s.right χ) := by
    refine ⟨continuous_matrix fun i j => ?_, fun χ => ?_, fun χ => ?_, fun e χ => ?_⟩
    · rcases i with i | i
      · exact s.left.continuous.matrix_elem i j
      · exact s.right.continuous.matrix_elem i j
    · show fromBlocks (Q.projMatrix χ) 0 0 (R.projMatrix χ) * fromRows _ _ = _
      rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add]
      exact congrArg₂ fromRows (s.proj_mul_left χ) (s.proj_mul_right χ)
    · show fromRows _ _ * S.projMatrix χ = _
      rw [fromRows_mul]
      exact congrArg₂ fromRows (s.left_mul_proj χ) (s.right_mul_proj χ)
    · show fromBlocks (Q.repMatrix e χ) 0 0 (R.repMatrix e χ) * cj _ (fromRows _ _) =
        fromRows _ _ * S.repMatrix e χ
      have e1 : cj (σ.twist.antiFlag e) (fromRows (s.left χ) (s.right χ)) =
          fromRows (cj (σ.twist.antiFlag e) (s.left χ))
            (cj (σ.twist.antiFlag e) (s.right χ)) := by
        ext (i | i) j <;> cases σ.twist.antiFlag e <;> simp [cj]
      rw [e1, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
        fromRows_mul]
      exact congrArg₂ fromRows (s.left_equiv e χ) (s.right_equiv e χ)
  have hl : ∀ χ, (fromRows (s.left χ) (s.right χ))ᴴ * fromRows (s.left χ) (s.right χ) =
      S.bandFrame.P χ := fun χ => by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, s.isometry]
    rfl
  have hr : ∀ χ, fromRows (s.left χ) (s.right χ) * (fromRows (s.left χ) (s.right χ))ᴴ =
      (Q.bandFrame.sum R.bandFrame).P χ := fun χ => by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
      s.left_coisometry, s.right_coisometry, s.left_right, s.right_left]
    rfl
  have hi := BandFrame.isIsoMap_isoMap hW hW.adjoint hl hr
  refine ⟨_, hi.comp_sum (Q.bandFrame.isSumMap_sum R.bandFrame), fun χ v => ⟨?_, ?_⟩⟩
  · show (fromRows (s.left χ) (s.right χ) *ᵥ v.1) ∘ Sum.inl = _
    rw [fromRows_mulVec, Sum.elim_comp_inl]
  · show (fromRows (s.left χ) (s.right χ) *ᵥ v.1) ∘ Sum.inr = _
    rw [fromRows_mulVec, Sum.elim_comp_inr]

/-- A splitting that intertwines fields of Hamiltonians intertwines their signs. -/
lemma Splitting.sign_comm (s : Splitting S Q R) {H : S.Hamiltonian} {HQ : Q.Hamiltonian}
    {HR : R.Hamiltonian} (hQ : ∀ χ, s.left χ * H.field χ = HQ.field χ * s.left χ)
    (hR : ∀ χ, s.right χ * H.field χ = HR.field χ * s.right χ)
    {f : ∀ χ, S.bandFrame.twisted.bundle.E χ ≃ₗ[ℂ]
      Q.bandFrame.twisted.bundle.E χ × R.bandFrame.twisted.bundle.E χ}
    (hf : ∀ (χ : σ.twist.space) (v : S.bandFrame.twisted.bundle.E χ),
      ((f χ v).1.1 = s.left χ *ᵥ v.1) ∧ (f χ v).2.1 = s.right χ *ᵥ v.1)
    (χ : σ.twist.space) (v : S.bandFrame.twisted.bundle.E χ) :
    f χ ((S.bandFrame.gradation H.isSign_sign.odd H.isSign_sign.sq).toFun χ v) =
      ((Q.bandFrame.gradation HQ.isSign_sign.odd HQ.isSign_sign.sq).toFun χ (f χ v).1,
        (R.bandFrame.gradation HR.isSign_sign.odd HR.isSign_sign.sq).toFun χ (f χ v).2) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [(hf χ _).1]
    show s.left χ *ᵥ (H.sign χ *ᵥ v.1) = HQ.sign χ *ᵥ (f χ v).1.1
    rw [(hf χ v).1, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ v.1) (BandFrame.flatField_intertwine H.isGapped_field
      HQ.isGapped_field χ (s.proj_mul_left χ) (s.left_mul_proj χ) (hQ χ))
  · rw [(hf χ _).2]
    show s.right χ *ᵥ (H.sign χ *ᵥ v.1) = HR.sign χ *ᵥ (f χ v).2.1
    rw [(hf χ v).2, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ v.1) (BandFrame.flatField_intertwine H.isGapped_field
      HR.isGapped_field χ (s.proj_mul_right χ) (s.right_mul_proj χ) (hR χ))

end LatticeSystem

namespace GappedSystem

/-- The band of a system graded by the sign of its Hamiltonian. -/
abbrev bandGraded (P : GappedSystem σ) : GradedTwistedBundle σ.twist (.trivial _) :=
  P.system.bandFrame.graded P.hamiltonian.isSign_sign.odd P.hamiltonian.isSign_sign.sq

/-- The class of the graded band is additive. -/
theorem mk_bandGraded_of_isDirectSum {P Q R : GappedSystem σ} (h : P.IsDirectSum Q R) :
    ModuleClasses.mk P.bandGraded =
      ModuleClasses.mk Q.bandGraded + ModuleClasses.mk R.bandGraded := by
  obtain ⟨e, he, hH⟩ := h
  obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
  obtain ⟨hl, hr⟩ := hs _ _ _ hH
  obtain ⟨f, hf, hfv⟩ := s.exists_sumMap
  exact ModuleClasses.mk_of_isDirectSum
    (Supplements.isDirectSum_iff.2 ⟨f, hf, s.sign_comm hl hr hfv⟩)

/-- The class of the graded band is constant along paths. -/
theorem mk_bandGraded_of_homotopic {P Q : GappedSystem σ} (h : P.Homotopic Q) :
    ModuleClasses.mk P.bandGraded = ModuleClasses.mk Q.bandGraded := by
  obtain ⟨S, a, ha, rfl, rfl⟩ := h
  exact ModuleClasses.mk_iso (GradedTwistedBundle.iso_of_path _
    (fun t => S.bandFrame.gradation (a t).isSign_sign.odd (a t).isSign_sign.sq)
    (S.bandFrame.continuous_gradation_path (LatticeSystem.continuous_sign ha)
      (fun t => (a t).isSign_sign.odd) fun t => (a t).isSign_sign.sq))

end GappedSystem

namespace InsulatorPair

/-- The band of a pair with the signs of the two Hamiltonians. -/
abbrev bandTriple (P : InsulatorPair σ) : GradationTriple σ.twist :=
  P.system.bandFrame.triple P.first.isSign_sign.odd P.first.isSign_sign.sq
    P.second.isSign_sign.odd P.second.isSign_sign.sq

/-- The class of the triple is additive. -/
theorem mk_bandTriple_of_isDirectSum {P Q R : InsulatorPair σ} (h : P.IsDirectSum Q R) :
    KaroubiK.mk P.bandTriple = KaroubiK.mk Q.bandTriple + KaroubiK.mk R.bandTriple := by
  obtain ⟨e, he, h₁, h₂⟩ := h
  obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
  obtain ⟨hl, hr⟩ := hs _ _ _ h₁
  obtain ⟨kl, kr⟩ := hs _ _ _ h₂
  obtain ⟨f, hf, hfv⟩ := s.exists_sumMap
  exact KaroubiK.mk_of_isDirectSum ⟨f, hf, s.sign_comm hl hr hfv, s.sign_comm kl kr hfv⟩

/-- The class of the triple is constant along paths. -/
theorem mk_bandTriple_of_homotopic {P Q : InsulatorPair σ} (h : P.Homotopic Q) :
    KaroubiK.mk P.bandTriple = KaroubiK.mk Q.bandTriple := by
  obtain ⟨S, -, a, b, ha, hb, rfl, rfl⟩ := h
  exact KaroubiK.mk_of_homotopic ⟨S.bandFrame.twisted,
    fun t => S.bandFrame.gradation (a t).isSign_sign.odd (a t).isSign_sign.sq,
    fun t => S.bandFrame.gradation (b t).isSign_sign.odd (b t).isSign_sign.sq,
    S.bandFrame.continuous_gradation_path (LatticeSystem.continuous_sign ha)
      (fun t => (a t).isSign_sign.odd) fun t => (a t).isSign_sign.sq,
    S.bandFrame.continuous_gradation_path (LatticeSystem.continuous_sign hb)
      (fun t => (b t).isSign_sign.odd) fun t => (b t).isSign_sign.sq, rfl, rfl⟩

end InsulatorPair

end AltlandZirnbauer

end
