/-
Tests for the quantum grading on the Khovanov complex.
-/
import Canon.Khovanov.QuantumGrading
import Canon.Khovanov.Homology
import Canon.Khovanov.Rasmussen
import Canon.Khovanov.Basic.Sanity
import Canon.Khovanov.Lee.Sanity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Homology.PiecesTotal
import Canon.Lemmas.Khovanov.Incidence

/-!
# Tests for the quantum grading on the Khovanov complex

The pieces `KhovanovB.quantumGrading R D o j` are tested on generators: the two generators of the
round circle have the quantum gradings `1` and `-1`, and there are no chains in other degrees;
on a positive diagram with `n` crossings the generator that labels the `k` circles of the
all-`0` resolution by `v₋` has the quantum grading `n - k`; on the diagram of the unknot with one
negative crossing, where `n₋` enters, two generators are computed.  In general a chain lies in
the piece of degree `j` when all its generators have quantum grading `j`; the pieces form a
direct sum decomposition of the complex; the Khovanov differential of a planar diagram preserves
them, and Lee's differential does not; the chains of homological grading `i` and quantum grading
`j` are the chains from which the group `KhovanovB.homology R D o i j` is built; and the
generators of quantum grading at least `n` span the term `KhovanovB.qFiltration D o n` of the
filtration of Lee's complex.
-/

namespace KhovanovB

namespace QuantumGradingSanity

open Diagram Diagram.Example BasicSanity

/-! ### Chains of a quantum grading -/

/-- Property. A chain lies in the piece of degree `j` exactly when it is a combination of
generators of quantum grading `j`: its coefficient at every other generator vanishes. -/
theorem mem_quantumGrading_iff (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (j : ℤ)
    (f : EnhancedState D → R) :
    f ∈ quantumGrading R D o j ↔ ∀ x, f x ≠ 0 → x.quantumDegree o = j := by
  unfold quantumGrading
  rw [ModuleComplex.span_basisFun_image_eq_supportedOn, ModuleComplex.mem_supportedOn]
  exact forall_congr' fun x => not_imp_comm

/-- The generator of an enhanced state of quantum grading `j` lies in the piece of degree `j`. -/
theorem single_mem_quantumGrading (R : Type) [CommRing R] (D : PD) (o : D.Orientation) (j : ℤ)
    (x : EnhancedState D) (h : x.quantumDegree o = j) : Pi.single x 1 ∈ quantumGrading R D o j :=
  Submodule.subset_span ⟨x, h, Pi.basisFun_apply R _ x⟩

/-- Property. The generator of an enhanced state `x` lies in the piece of degree `j` exactly when
`q(x) = j`, over a ring that is not zero. -/
theorem single_mem_quantumGrading_iff (R : Type) [CommRing R] [Nontrivial R] (D : PD)
    (o : D.Orientation) (j : ℤ) (x : EnhancedState D) :
    Pi.single x 1 ∈ quantumGrading R D o j ↔ x.quantumDegree o = j := by
  rw [mem_quantumGrading_iff]
  constructor
  · intro h
    exact h x (by rw [Pi.single_eq_same]; exact one_ne_zero)
  · intro h y hy
    by_cases hxy : y = x
    · rw [hxy]
      exact h
    · exact absurd (Pi.single_eq_of_ne hxy 1) hy

/-- Property. The pieces of the quantum grading form a direct sum decomposition of the
complex. -/
theorem isInternal_quantumGrading (R : Type) [CommRing R] (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal (quantumGrading R D o) := by
  have h : quantumGrading R D o =
      ModuleComplex.supportedOn R fun x : EnhancedState D => x.quantumDegree o :=
    funext fun j => ModuleComplex.span_basisFun_image_eq_supportedOn R _ j
  rw [h]
  exact DirectSum.Decomposition.isInternal _

/-! ### Comparison with the bracket, with `KhovanovB.homology` and with the filtration -/

/-- The quantum grading of a generator is its degree in the bracket, the internal grading plus the
number of 1-resolutions, shifted by `n₊ - 2 n₋`. -/
theorem quantumDegree_eq_qDegree {D : PD} (o : D.Orientation) (x : EnhancedState D) :
    x.quantumDegree o = x.qDegree +
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) := by
  unfold EnhancedState.quantumDegree EnhancedState.pDegree EnhancedState.homologicalDegree
    EnhancedState.qDegree EnhancedState.height
  ring

/-- Link. The chains of homological grading `i` and quantum grading `j` are the chains of the
bracket of height `i + n₋` and degree `j - n₊ + 2 n₋`, those from which the group
`KhovanovB.homology R D o i j` is built: its second index is the quantum grading. -/
theorem mem_bracketPiece_iff_mem_quantumGrading (R : Type) [CommRing R] (D : PD)
    (o : D.Orientation) (i j : ℤ) (f : EnhancedState D → R) :
    f ∈ bracketPiece R D
        (i + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ))
        (j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) ↔
      (∀ x, f x ≠ 0 → x.homologicalDegree o = i) ∧ f ∈ quantumGrading R D o j := by
  rw [mem_quantumGrading_iff]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := (h x hx).1
      unfold EnhancedState.homologicalDegree
      unfold EnhancedState.height at h1
      omega
    · have h2 := (h x hx).2
      rw [quantumDegree_eq_qDegree]
      omega
  · rintro ⟨h1, h2⟩ x hx
    have h3 := h1 x hx
    have h4 := h2 x hx
    rw [quantumDegree_eq_qDegree] at h4
    unfold EnhancedState.homologicalDegree at h3
    refine ⟨?_, ?_⟩
    · unfold EnhancedState.height
      omega
    · omega

/-- Link. The piece of degree `j` lies in the term of index `n` of the filtration
`KhovanovB.qFiltration` of Lee's complex as soon as `n ≤ j`, and that term is spanned by these
pieces. -/
theorem qFiltration_eq_iSup_quantumGrading (D : PD) (o : D.Orientation) (n : ℤ) :
    qFiltration D o n = ⨆ j : {j : ℤ // n ≤ j}, quantumGrading ℚ D o j := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : n ≤ x.quantumDegree o := by
      rw [quantumDegree_eq_qDegree]
      exact hx
    exact Submodule.mem_iSup_of_mem ⟨x.quantumDegree o, hx'⟩
      (Submodule.subset_span ⟨x, rfl, rfl⟩)
  · refine iSup_le fun j => Submodule.span_mono (Set.image_mono fun x hx => ?_)
    have hx' : x.quantumDegree o = j := hx
    rw [quantumDegree_eq_qDegree] at hx'
    have hj := j.2
    show n ≤ _
    omega

/-! ### The differentials -/

/-- Property. The Khovanov differential of a planar diagram preserves the quantum grading, so
that the complex is the direct sum of the subcomplexes of its pieces. -/
theorem differential_mem_quantumGrading (R : Type) [CommRing R] (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) (j : ℤ) (f : EnhancedState D → R) (hf : f ∈ quantumGrading R D o j) :
    differential R D f ∈ quantumGrading R D o j := by
  rw [mem_quantumGrading_iff] at hf ⊢
  intro y hy
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : incidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  rw [quantumDegree_eq_qDegree, (incidence_ne_zero hD hinc).2, ← quantumDegree_eq_qDegree]
  exact hf x hfx

/-- Non-example. Lee's differential does not preserve the quantum grading: on the diagram of the
unknot with one positive crossing the generator `v₋ ⊗ v₋` of the resolution `0` has quantum
grading `-1`, and its image under Lee's differential, the generator `v₊` of the resolution `1`,
has quantum grading `3`. -/
theorem leeDifferential_not_mem_quantumGrading :
    Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState kink) 1 ∈
        quantumGrading ℚ kink kinkOrientation (-1) ∧
      leeDifferential kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∉
        quantumGrading ℚ kink kinkOrientation (-1) ∧
      leeDifferential kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∈
        quantumGrading ℚ kink kinkOrientation 3 := by
  rw [LeeSanity.leeDifferential_kink_minus_minus, single_mem_quantumGrading_iff,
    single_mem_quantumGrading_iff, single_mem_quantumGrading_iff]
  decide

/-! ### Values -/

/-- Value. The complex of the round circle has two generators, `v₊` of quantum grading `1` and
`v₋` of quantum grading `-1`, and no chains in any other degree: its homology, which has rank
two, is supported in the quantum gradings `1` and `-1`. -/
theorem quantumGrading_unknot (R : Type) [CommRing R] (o : unknot.Orientation) :
    Pi.single (mk unknot (st0 1) [] []) 1 ∈ quantumGrading R unknot o 1 ∧
      Pi.single (mk unknot (st0 1) [] [loop]) 1 ∈ quantumGrading R unknot o (-1) ∧
      ∀ j : ℤ, j ≠ 1 → j ≠ -1 → quantumGrading R unknot o j = ⊥ := by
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
  refine ⟨single_mem_quantumGrading R _ o _ _ ?_, single_mem_quantumGrading R _ o _ _ ?_,
    fun j h1 h2 => ?_⟩
  · rw [key]
    decide
  · rw [key]
    decide
  · refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    rw [mem_quantumGrading_iff] at hf
    funext x
    by_contra hx
    have hq := hf x hx
    rw [key] at hq
    have hall : ∀ y : EnhancedState unknot, y.pDegree = 1 ∨ y.pDegree = -1 := by decide
    rcases hall x with h | h <;> omega

/-- Value. On a diagram all of whose `n` crossings are positive, the generator that labels every
circle of the all-`0` resolution by `v₋` has the quantum grading `n - k`, where `k` is the number
of circles of that resolution: `p = -k`, `gr = 0`, `n₊ = n` and `n₋ = 0`. -/
theorem quantumGrading_of_positive (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (h : ∀ c, D.sign o c = 1) (x : EnhancedState D) (hs : ∀ c, x.state c = false)
    (hl : ∀ C, x.label C = true) :
    Pi.single x 1 ∈ quantumGrading R D o (-(D.numCircles x.state : ℤ) + D.numCrossings) := by
  refine single_mem_quantumGrading R D o _ x ?_
  have hp : (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => h c
  have hn : (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [h c]; decide
  have h1 : (Finset.univ.filter fun c => x.state c = true) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [hs c]; decide
  have h2 : (Finset.univ.filter fun C => x.label C = false) = ∅ :=
    Finset.filter_false_of_mem fun C _ => by rw [hl C]; decide
  have h3 : (Finset.univ.filter fun C => x.label C = true) = Finset.univ :=
    Finset.filter_true_of_mem fun C _ => hl C
  unfold EnhancedState.quantumDegree EnhancedState.pDegree EnhancedState.homologicalDegree
  rw [hp, hn, h1, h2, h3, Finset.card_univ, Finset.card_univ, D.card_circle, Fintype.card_fin]
  simp

/-- Value. For Bar-Natan's diagram of the right-handed trefoil, with three positive crossings,
the all-`0` resolution has two circles, and the generator labelling both by `v₋` has the quantum
grading `3 - 2 = 1`. -/
theorem quantumGrading_trefoil (R : Type) [CommRing R] :
    Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState trefoil) 1 ∈
      quantumGrading R trefoil (⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩ :
        trefoil.Orientation) 1 := by
  exact single_mem_quantumGrading R _ _ _ _ (by decide)

/-- Value. On the diagram of the unknot with one negative crossing, `n₊ = 0` and `n₋ = 1`: the
generator `v₊ ⊗ v₊` of the resolution `1` has `p = 2`, `gr = 0` and the quantum grading `1`, and
the generator `v₋` of the resolution `0` has `p = -1`, `gr = -1` and the quantum grading `-3`. -/
theorem quantumGrading_kinkNeg (R : Type) [CommRing R] :
    Pi.single (⟨fun _ => true, fun _ => false⟩ : EnhancedState kinkNeg) 1 ∈
        quantumGrading R kinkNeg kinkNegOrientation 1 ∧
      Pi.single (⟨fun _ => false, fun _ => true⟩ : EnhancedState kinkNeg) 1 ∈
        quantumGrading R kinkNeg kinkNegOrientation (-3) := by
  exact ⟨single_mem_quantumGrading R _ _ _ _ (by decide),
    single_mem_quantumGrading R _ _ _ _ (by decide)⟩

end QuantumGradingSanity

end KhovanovB
