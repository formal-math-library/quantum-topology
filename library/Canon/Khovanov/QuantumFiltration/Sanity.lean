/-
Tests for the quantum filtration on the Lee complex.
-/
import Canon.Khovanov.QuantumFiltration
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Khovanov.Rasmussen
import Canon.Khovanov.Rasmussen.Sanity
import Canon.Khovanov.Lee.Sanity
import Canon.Lemmas.Khovanov.Rasmussen

/-!
# Tests for the quantum filtration on the Lee complex

The levels `KhovanovB.quantumFiltration D o i` are tested on generators and by supports: a chain
lies in the level `i` exactly when all its generators have quantum grading at least `i`, so that
the level `i` contains the homogeneous elements of quantum grading `j ≥ i` and is the sum of the
piece of quantum grading `i` and of the level `i + 1`.  The levels decrease, start with the whole
complex and end with zero, and Lee's differential of a planar diagram maps every level into
itself.  On the diagram of the unknot with one negative crossing, Lee's differential of the
generator `v₋` is `v₋ ⊗ v₋ + v₊ ⊗ v₊`, which is not homogeneous: it lies in the level `-3` of
`v₋` and not in the level `-2`.  For the round circle all levels are computed.  The levels are
the terms of the filtration `KhovanovB.qFiltration`, from which Rasmussen's invariant is defined.
-/

namespace KhovanovB

namespace QuantumFiltrationSanity

open Diagram Diagram.Example BasicSanity QuantumGradingSanity

/-! ### Comparison with `KhovanovB.qFiltration` and the chains of a level -/

/-- Link. The level `i` of the quantum filtration is the term of index `i` of the filtration
`KhovanovB.qFiltration` of Lee's complex. -/
theorem quantumFiltration_eq_qFiltration (D : PD) (o : D.Orientation) (i : ℤ) :
    quantumFiltration D o i = qFiltration D o i := by
  rw [qFiltration_eq_iSup_quantumGrading]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro v ⟨j, hj, hv⟩
    exact Submodule.mem_iSup_of_mem ⟨j, hj⟩ hv
  · exact iSup_le fun j v hv => Submodule.subset_span ⟨j, j.2, hv⟩

/-- Property. A chain lies in the level `i` exactly when every generator that occurs in it has
quantum grading at least `i`. -/
theorem mem_quantumFiltration_iff (D : PD) (o : D.Orientation) (i : ℤ)
    (f : EnhancedState D → ℚ) :
    f ∈ quantumFiltration D o i ↔ ∀ x, f x ≠ 0 → i ≤ x.quantumDegree o := by
  rw [quantumFiltration_eq_qFiltration, mem_qFiltration_iff]
  exact forall_congr' fun x => by rw [quantumDegree_eq_qDegree]

/-- Property. The generator of an enhanced state `x` lies in the level `i` exactly when
`i ≤ q(x)`. -/
theorem single_mem_quantumFiltration_iff (D : PD) (o : D.Orientation) (i : ℤ)
    (x : EnhancedState D) :
    Pi.single x 1 ∈ quantumFiltration D o i ↔ i ≤ x.quantumDegree o := by
  rw [mem_quantumFiltration_iff]
  constructor
  · intro h
    exact h x (by rw [Pi.single_eq_same]; exact one_ne_zero)
  · intro h y hy
    by_cases hxy : y = x
    · rw [hxy]
      exact h
    · exact absurd (Pi.single_eq_of_ne hxy 1) hy

/-- Property. The homogeneous elements of quantum grading `j` lie in the level `i` when
`i ≤ j`. -/
theorem quantumGrading_le_quantumFiltration (D : PD) (o : D.Orientation) {i j : ℤ} (h : i ≤ j) :
    quantumGrading ℚ D o j ≤ quantumFiltration D o i :=
  fun _ hv => Submodule.subset_span ⟨j, h, hv⟩

/-! ### The levels decrease -/

/-- Property. The filtration is decreasing: `C_i ⊇ C_{i+1}`. -/
theorem quantumFiltration_succ_le (D : PD) (o : D.Orientation) (i : ℤ) :
    quantumFiltration D o (i + 1) ≤ quantumFiltration D o i := by
  intro f hf
  rw [mem_quantumFiltration_iff] at hf ⊢
  intro x hx
  have := hf x hx
  omega

/-- Property. The level `i` is the sum of the piece of quantum grading `i` and of the level
`i + 1`: the filtration is the filtration of the quantum grading. -/
theorem quantumFiltration_eq_sup (D : PD) (o : D.Orientation) (i : ℤ) :
    quantumFiltration D o i = quantumGrading ℚ D o i ⊔ quantumFiltration D o (i + 1) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro v ⟨j, hj, hv⟩
    rcases hj.eq_or_lt with rfl | hlt
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right (quantumGrading_le_quantumFiltration D o hlt hv)
  · exact sup_le (quantumGrading_le_quantumFiltration D o le_rfl) (quantumFiltration_succ_le D o i)

/-- Property. The filtration has finite length: it starts with the whole complex and ends with
zero. -/
theorem exists_quantumFiltration_eq_top_bot (D : PD) (o : D.Orientation) :
    ∃ a b : ℤ, quantumFiltration D o a = ⊤ ∧ quantumFiltration D o b = ⊥ := by
  obtain ⟨a, b, ha, hb⟩ := RasmussenSanity.qFiltration_finite_length D o
  exact ⟨a, b, by rw [quantumFiltration_eq_qFiltration, ha],
    by rw [quantumFiltration_eq_qFiltration, hb]⟩

/-! ### Lee's differential -/

/-- Property. The levels are subcomplexes of Lee's complex: Lee's differential of a planar
diagram maps every level into itself, `d′(C_i) ⊆ C_i`. -/
theorem leeDifferential_mem_quantumFiltration (D : PD) (hD : D.IsPlanar) (o : D.Orientation)
    (i : ℤ) (f : EnhancedState D → ℚ) (hf : f ∈ quantumFiltration D o i) :
    leeDifferential D f ∈ quantumFiltration D o i := by
  rw [quantumFiltration_eq_qFiltration] at hf ⊢
  exact RasmussenSanity.leeDifferential_mem_qFiltration o hD i f hf

/-- Non-example and value. On the diagram of the unknot with one negative crossing, the generator
`v₋` of the resolution `0` is homogeneous of quantum grading `-3`, and Lee's differential sends it
to `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`, which is not homogeneous: `v₋ ⊗ v₋` has quantum grading `-3` and
`v₊ ⊗ v₊` has quantum grading `1`.  So Lee's differential does not preserve the quantum grading;
the image lies in the level `-3` and not in the level `-2`. -/
theorem leeDifferential_kinkNeg_not_homogeneous :
    Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState kinkNeg) 1 ∈
        quantumGrading ℚ kinkNeg kinkNegOrientation (-3) ∧
      (∀ j : ℤ, leeDifferential kinkNeg (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∉
        quantumGrading ℚ kinkNeg kinkNegOrientation j) ∧
      leeDifferential kinkNeg (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∈
        quantumFiltration kinkNeg kinkNegOrientation (-3) ∧
      leeDifferential kinkNeg (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∉
        quantumFiltration kinkNeg kinkNegOrientation (-2) := by
  have hne : (⟨fun _ => true, fun _ => true⟩ : EnhancedState kinkNeg) ≠
      ⟨fun _ => true, fun _ => false⟩ := by
    intro h
    have := congrArg (fun z : EnhancedState kinkNeg =>
      z.label (kinkNeg.dartCircle z.state ((0 : Fin 1), (0 : ZMod 4)))) h
    revert this
    decide
  have h1 : (Pi.single ⟨fun _ => true, fun _ => true⟩ 1 +
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState kinkNeg → ℚ)
        ⟨fun _ => true, fun _ => true⟩ ≠ 0 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]
    norm_num
  have h2 : (Pi.single ⟨fun _ => true, fun _ => true⟩ 1 +
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState kinkNeg → ℚ)
        ⟨fun _ => true, fun _ => false⟩ ≠ 0 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
    norm_num
  rw [LeeSanity.leeDifferential_kinkNeg_minus]
  refine ⟨single_mem_quantumGrading ℚ _ _ _ _ (by decide), fun j hj => ?_, ?_, fun h => ?_⟩
  · rw [mem_quantumGrading_iff] at hj
    have e1 := hj _ h1
    have e2 := hj _ h2
    rw [← e2] at e1
    revert e1
    decide
  · exact Submodule.add_mem _
      ((single_mem_quantumFiltration_iff _ _ _ _).2 (by decide))
      ((single_mem_quantumFiltration_iff _ _ _ _).2 (by decide))
  · rw [mem_quantumFiltration_iff] at h
    have e1 := h _ h1
    revert e1
    decide

/-! ### Values -/

/-- Value. The Lee complex of the round circle has the generators `v₊` of quantum grading `1` and
`v₋` of quantum grading `-1`: `v₊` lies in the levels `1` and `-1` and not in the level `2`, `v₋`
lies in the level `-1` and not in the level `0`, the level `-1` is the whole complex and the
level `2` is zero. -/
theorem quantumFiltration_unknot (o : unknot.Orientation) :
    Pi.single (mk unknot (st0 1) [] []) 1 ∈ quantumFiltration unknot o 1 ∧
      Pi.single (mk unknot (st0 1) [] []) 1 ∈ quantumFiltration unknot o (-1) ∧
      Pi.single (mk unknot (st0 1) [] []) 1 ∉ quantumFiltration unknot o 2 ∧
      Pi.single (mk unknot (st0 1) [] [loop]) 1 ∈ quantumFiltration unknot o (-1) ∧
      Pi.single (mk unknot (st0 1) [] [loop]) 1 ∉ quantumFiltration unknot o 0 ∧
      quantumFiltration unknot o (-1) = ⊤ ∧ quantumFiltration unknot o 2 = ⊥ := by
  have hp : (Finset.univ.filter fun c : unknot.Crossing => unknot.sign o c = 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c => c.elim0
  have hn : (Finset.univ.filter fun c : unknot.Crossing => unknot.sign o c = -1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c => c.elim0
  have key : ∀ x : EnhancedState unknot, x.quantumDegree o = x.pDegree := by
    intro x
    have hs : (Finset.univ.filter fun c : unknot.Crossing => x.state c = true) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c => c.elim0
    unfold EnhancedState.quantumDegree EnhancedState.homologicalDegree
    rw [hp, hn, hs]
    simp
  have hall : ∀ y : EnhancedState unknot, y.pDegree = 1 ∨ y.pDegree = -1 := by decide
  simp only [single_mem_quantumFiltration_iff, key]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine eq_top_iff.2 fun f _ => ?_
    rw [mem_quantumFiltration_iff]
    intro x _
    rw [key]
    rcases hall x with h | h <;> omega
  · refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    rw [mem_quantumFiltration_iff] at hf
    funext x
    by_contra hx
    have hq := hf x hx
    rw [key] at hq
    rcases hall x with h | h <;> omega

end QuantumFiltrationSanity

end KhovanovB
