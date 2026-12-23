/-
Tests for the Lee cohomology groups of an oriented link diagram.
-/
import Canon.Khovanov.LeeCohomology
import Canon.Khovanov.Lee.Sanity

/-!
# Tests for `KhovanovB.leeCohomology`

Throughout, `x(D)` is the number of negative crossings of an oriented diagram and `y(D)` the
number of its positive crossings.

* The two groups of a degree: a class lies in `H̄^i(D)` when a cocycle of height `i` represents
  it; `H̄` does not depend on the orientation; `H^i(D) = H̄^{i + x(D)}(D)`, and `H^i(D)` is the
  part of degree `i` of the Lee homology of the oriented diagram.
* Each family is a direct sum decomposition of the cohomology of the whole complex, and each
  group is the space of the cocycles of its degree modulo the coboundaries of the chains of the
  degree below.
* `H̄^i(D)` vanishes unless `0 ≤ i ≤ x(D) + y(D)`, and `H^i(D)` vanishes unless
  `-x(D) ≤ i ≤ y(D)`.
* The coboundary is `Φ + d`: its matrix is the matrix of the Khovanov differential plus the
  matrix of the cube for Lee's maps `m′(v₋ ⊗ v₋) = v₊` and `Δ′(v₋) = v₊ ⊗ v₊`.
* Values: for a diagram without crossings both families lie in the degree `0`, with total
  dimension `2` for the unknot; for a diagram of a knot `H` lies in the degree `0`, where its
  dimension is `2`, and `H̄` lies in the degree `x(D)`; for the diagram `kinkNeg` of the unknot
  with one negative crossing `H` lies in the degree `0` and `H̄` in the degree `1`, so that the
  two families differ; for the Hopf link `H` does not vanish in the degrees `0` and `2` when the
  crossings are positive, and in the degrees `-2` and `0` when they are negative, while `H̄` does
  not vanish in the degrees `0` and `2` in both cases.
-/

namespace KhovanovB

namespace LeeCohomologySanity

open Diagram Diagram.Example

/-! ### The two groups of a degree -/

/-- Property. The second group is the part of degree `i` of the Lee homology of the oriented
diagram. -/
theorem leeCohomology_snd (D : PD) (o : D.Orientation) (i : ℤ) :
    (leeCohomology D o i).2 = leeHomologyDegree D o i :=
  rfl

/-- Property. The first group is the part of Lee homology of degree `i - x(D)`: the unshifted
complex is numbered by the height. -/
theorem leeCohomology_fst (D : PD) (o : D.Orientation) (i : ℤ) :
    (leeCohomology D o i).1 =
      leeHomologyDegree D o (i - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  have h : {x : EnhancedState D | x.height = i} =
      {x | x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
        i - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    omega
  unfold leeCohomology leeHomologyDegree
  rw [h]

/-- Property. `H^i(D) = H̄^{i + x(D)}(D)`: the shifted complex is the unshifted one with the
degrees lowered by the number of negative crossings. -/
theorem leeCohomology_snd_eq_fst (D : PD) (o : D.Orientation) (i : ℤ) :
    (leeCohomology D o i).2 =
      (leeCohomology D o (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))).1 := by
  rw [leeCohomology_fst, add_sub_cancel_right]
  rfl

/-- Property. The unshifted groups do not depend on the orientation. -/
theorem leeCohomology_fst_orientation (D : PD) (o o' : D.Orientation) (i : ℤ) :
    (leeCohomology D o i).1 = (leeCohomology D o' i).1 :=
  rfl

/-- Property. A class lies in `H̄^i(D)` exactly when it is the class of a cocycle that is a
combination of generators of height `i`. -/
theorem mem_leeCohomology_fst_iff (D : PD) (o : D.Orientation) (i : ℤ) (ξ : LeeHomology D) :
    ξ ∈ (leeCohomology D o i).1 ↔ ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 → y.height = i) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = ξ := by
  rw [leeCohomology_fst, mem_leeHomologyDegree_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, fun y hy => by have := hz y hy; omega, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, fun y hy => by have := hz y hy; omega, rfl⟩

/-- Property. A class lies in `H^i(D)` exactly when it is the class of a cocycle that is a
combination of generators of height `i + x(D)`. -/
theorem mem_leeCohomology_snd_iff (D : PD) (o : D.Orientation) (i : ℤ) (ξ : LeeHomology D) :
    ξ ∈ (leeCohomology D o i).2 ↔ ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 →
        y.height = i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = ξ := by
  rw [leeCohomology_snd_eq_fst, mem_leeCohomology_fst_iff]

/-! ### Direct sums and subquotients -/

/-- Property. The cohomology of the shifted complex is the direct sum of the groups
`H^i(D)`. -/
theorem isInternal_leeCohomology_snd (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal fun i => (leeCohomology D o i).2 :=
  isInternal_leeHomologyDegree D o

/-- Property. The cohomology of the unshifted complex is the direct sum of the groups
`H̄^i(D)`. -/
theorem isInternal_leeCohomology_fst (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal fun i => (leeCohomology D o i).1 := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (isInternal_leeHomologyDegree D o)
  have he : (fun i => (leeCohomology D o i).1) = leeHomologyDegree D o ∘
      (Equiv.subRight ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
    funext i
    exact leeCohomology_fst D o i
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, he]
  exact ⟨h.1.comp (Equiv.injective _), (Equiv.iSup_comp (g := leeHomologyDegree D o) _).trans h.2⟩

/-- Property. The group `H^i(D)` as the source has it: the space of the cocycles of degree `i`
of the shifted complex modulo the coboundaries of its chains of degree `i - 1`, a chain having
the degree `i` when it vanishes at the generators `v` with `|v| - x(D) ≠ i`. -/
theorem leeCohomology_snd_equiv_quotient (D : PD) (o : D.Orientation) (i : ℤ) :
    Nonempty ((↥(LinearMap.ker (leeDifferential D) ⊓ ModuleComplex.supportedOn ℚ
          (fun x : EnhancedState D =>
            x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) i) ⧸
        ((ModuleComplex.supportedOn ℚ (fun x : EnhancedState D =>
            x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) (i - 1)).map
          (leeDifferential D)).comap (LinearMap.ker (leeDifferential D) ⊓
            ModuleComplex.supportedOn ℚ (fun x : EnhancedState D =>
              x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) i).subtype) ≃ₗ[ℚ]
      ↥(leeCohomology D o i).2) :=
  LeeSanity.leeHomologyDegree_equiv_quotient D o i

/-! ### The range of the degrees -/

/-- Value. `H^i(D)` vanishes for `i < -x(D)`. -/
theorem leeCohomology_snd_eq_bot_of_lt (D : PD) (o : D.Orientation) (i : ℤ)
    (hi : i < -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) :
    (leeCohomology D o i).2 = ⊥ :=
  LeeSanity.leeHomologyDegree_eq_bot_of_lt D o i hi

/-- Value. `H^i(D)` vanishes for `i > y(D)`. -/
theorem leeCohomology_snd_eq_bot_of_gt (D : PD) (o : D.Orientation) (i : ℤ)
    (hi : ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < i) :
    (leeCohomology D o i).2 = ⊥ :=
  LeeSanity.leeHomologyDegree_eq_bot_of_gt D o i hi

/-- Value. `H̄^i(D)` vanishes for `i < 0`. -/
theorem leeCohomology_fst_eq_bot_of_neg (D : PD) (o : D.Orientation) (i : ℤ) (hi : i < 0) :
    (leeCohomology D o i).1 = ⊥ := by
  rw [leeCohomology_fst]
  exact LeeSanity.leeHomologyDegree_eq_bot_of_lt D o _ (by omega)

/-- Value. `H̄^i(D)` vanishes for `i` above the number of crossings. -/
theorem leeCohomology_fst_eq_bot_of_gt (D : PD) (o : D.Orientation) (i : ℤ)
    (hi : (D.numCrossings : ℤ) < i) : (leeCohomology D o i).1 = ⊥ := by
  rw [leeCohomology_fst]
  refine LeeSanity.leeHomologyDegree_eq_bot_of_gt D o _ ?_
  have h := LeeSanity.card_positive_add_card_negative D o
  omega

/-- Property. A family that fills the cohomology in one degree vanishes in the others. -/
theorem leeCohomology_snd_eq_bot_of_eq_top (D : PD) (o : D.Orientation) {i j : ℤ} (hij : i ≠ j)
    (hj : (leeCohomology D o j).2 = ⊤) : (leeCohomology D o i).2 = ⊥ := by
  have h := (isInternal_leeCohomology_snd D o).submodule_iSupIndep.pairwiseDisjoint hij
  have h3 : (leeCohomology D o i).2 ⊓ (leeCohomology D o j).2 = ⊥ := h.eq_bot
  rwa [hj, inf_top_eq] at h3

/-- Property. The unshifted family too vanishes away from a degree in which it fills the
cohomology. -/
theorem leeCohomology_fst_eq_bot_of_eq_top (D : PD) (o : D.Orientation) {i j : ℤ} (hij : i ≠ j)
    (hj : (leeCohomology D o j).1 = ⊤) : (leeCohomology D o i).1 = ⊥ := by
  have h := (isInternal_leeCohomology_fst D o).submodule_iSupIndep.pairwiseDisjoint hij
  have h3 : (leeCohomology D o i).1 ⊓ (leeCohomology D o j).1 = ⊥ := h.eq_bot
  rwa [hj, inf_top_eq] at h3

/-! ### The coboundary `Φ + d` -/

/-- Property. Lee's coboundary is the Khovanov differential plus Lee's map `Φ`: the matrix of
`KhovanovB.leeDifferential` is the matrix of the Khovanov differential plus the matrix of the
cube of resolutions for the maps `m′` and `Δ′`, where `m′(v₋ ⊗ v₋) = v₊` and `m′` vanishes on
the other three basis tensors, and `Δ′(v₋) = v₊ ⊗ v₊`, `Δ′(v₊) = 0`. -/
theorem leeIncidence_eq_incidence_add_phi (D : PD) (x y : EnhancedState D) :
    leeIncidence D x y = incidence D x y +
      cubeIncidence (fun a b c => if (a, b, c) = (true, true, false) then 1 else 0)
        (fun a b c => if (a, b, c) = (true, false, false) then 1 else 0) D x y := by
  have hm : leeMulCoeff = fun a b c =>
      mulCoeff a b c + if (a, b, c) = (true, true, false) then 1 else 0 := by
    funext a b c
    revert a b c
    decide
  have hΔ : leeComulCoeff = fun a b c =>
      comulCoeff a b c + if (a, b, c) = (true, false, false) then 1 else 0 := by
    funext a b c
    revert a b c
    decide
  unfold leeIncidence incidence
  rw [hm, hΔ]
  exact LeeSanity.cubeIncidence_add _ _ _ _ D x y

/-! ### Diagrams without crossings -/

/-- Example. For a diagram without crossings both families lie in the degree `0`. -/
theorem leeCohomology_unlink_zero (k : ℕ) (o : (unlink k).Orientation) :
    leeCohomology (unlink k) o 0 = (⊤, ⊤) := by
  have h2 : (Finset.univ.filter fun c => (unlink k).sign o c = -1).card = 0 := by
    have h3 := Finset.card_le_univ (Finset.univ.filter fun c => (unlink k).sign o c = -1)
    rw [Fintype.card_fin] at h3
    exact Nat.le_zero.1 h3
  refine Prod.ext ?_ (LeeSanity.leeHomologyDegree_unlink_zero k o)
  show (leeCohomology (unlink k) o 0).1 = ⊤
  rw [leeCohomology_fst, h2]
  exact LeeSanity.leeHomologyDegree_unlink_zero k o

/-- Value. The Lee cohomology of the diagram of the unknot without crossings has total
dimension `2`: both families lie in the degree `0`, where the dimension is `2`, and vanish in
the other degrees. -/
theorem leeCohomology_unknot (o : unknot.Orientation) :
    Module.finrank ℚ (leeCohomology unknot o 0).1 = 2 ∧
      Module.finrank ℚ (leeCohomology unknot o 0).2 = 2 ∧
      ∀ i : ℤ, i ≠ 0 → leeCohomology unknot o i = (⊥, ⊥) := by
  have h0 := leeCohomology_unlink_zero 1 o
  have h1 : (leeCohomology unknot o 0).1 = ⊤ := congrArg Prod.fst h0
  have h2 : (leeCohomology unknot o 0).2 = ⊤ := congrArg Prod.snd h0
  refine ⟨?_, ?_, fun i hi => Prod.ext ?_ ?_⟩
  · rw [h1, finrank_top]
    exact LeeSanity.finrank_leeHomology_unknot
  · rw [h2, finrank_top]
    exact LeeSanity.finrank_leeHomology_unknot
  · exact leeCohomology_fst_eq_bot_of_eq_top unknot o hi h1
  · exact leeCohomology_snd_eq_bot_of_eq_top unknot o hi h2

/-! ### Knots -/

/-- Value. Lee cohomology of a knot: for a planar diagram with one component and any of its
orientations, `H^0` is the whole cohomology and has dimension `2`, and `H^i` vanishes for
`i ≠ 0`. -/
theorem leeCohomology_snd_of_numComponents_eq_one {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) :
    (leeCohomology D o 0).2 = ⊤ ∧ Module.finrank ℚ (leeCohomology D o 0).2 = 2 ∧
      ∀ i : ℤ, i ≠ 0 → (leeCohomology D o i).2 = ⊥ :=
  LeeSanity.leeHomologyDegree_of_numComponents_eq_one hD h1 o

/-- Value. For a diagram of a knot the unshifted cohomology lies in the degree `x(D)`, the
number of negative crossings: there its dimension is `2`, and it vanishes in the other
degrees. -/
theorem leeCohomology_fst_of_numComponents_eq_one {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) :
    (leeCohomology D o ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).1 = ⊤ ∧
      Module.finrank ℚ
        (leeCohomology D o ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).1 = 2 ∧
      ∀ i : ℤ, i ≠ ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) →
        (leeCohomology D o i).1 = ⊥ := by
  obtain ⟨h0, hr, -⟩ := LeeSanity.leeHomologyDegree_of_numComponents_eq_one hD h1 o
  have htop : (leeCohomology D o
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).1 = ⊤ := by
    rw [leeCohomology_fst, sub_self]
    exact h0
  refine ⟨htop, ?_, fun i hi => leeCohomology_fst_eq_bot_of_eq_top D o hi htop⟩
  rw [leeCohomology_fst, sub_self]
  exact hr

/-! ### The unknot with one crossing -/

/-- Example. For the diagram `kinkNeg` of the unknot with one negative crossing the two
families differ: `H` lies in the degree `0`, and `H̄` in the degree `1`, the height of the
generators of its cohomology. -/
theorem leeCohomology_kinkNeg (o : kinkNeg.Orientation) :
    leeCohomology kinkNeg o 0 = (⊥, ⊤) ∧ leeCohomology kinkNeg o 1 = (⊤, ⊥) := by
  have h0 := LeeSanity.leeHomologyDegree_kinkNeg_zero o
  have h1 : (leeCohomology kinkNeg o 1).1 = ⊤ := by
    rw [leeCohomology_fst, LeeSanity.card_negative_kinkNeg o]
    exact h0
  refine ⟨Prod.ext ?_ h0, Prod.ext h1 ?_⟩
  · exact leeCohomology_fst_eq_bot_of_eq_top kinkNeg o (by decide) h1
  · exact LeeSanity.leeHomologyDegree_kinkNeg_of_ne o (by decide)

/-- Value. Both groups of `kinkNeg` that do not vanish have dimension `2`. -/
theorem finrank_leeCohomology_kinkNeg (o : kinkNeg.Orientation) :
    Module.finrank ℚ (leeCohomology kinkNeg o 1).1 = 2 ∧
      Module.finrank ℚ (leeCohomology kinkNeg o 0).2 = 2 := by
  have h := leeCohomology_kinkNeg o
  have h1 : (leeCohomology kinkNeg o 1).1 = ⊤ := congrArg Prod.fst h.2
  have h2 : (leeCohomology kinkNeg o 0).2 = ⊤ := congrArg Prod.snd h.1
  rw [h1, h2, finrank_top]
  exact ⟨LeeSanity.finrank_leeHomology_kinkNeg, LeeSanity.finrank_leeHomology_kinkNeg⟩

/-- Example. For the diagram `kink` of the unknot with one positive crossing both families lie
in the degree `0`. -/
theorem leeCohomology_kink_zero (o : kink.Orientation) : leeCohomology kink o 0 = (⊤, ⊤) := by
  have h0 := LeeSanity.leeHomologyDegree_kink_zero o
  refine Prod.ext ?_ h0
  show (leeCohomology kink o 0).1 = ⊤
  rw [leeCohomology_fst, LeeSanity.card_negative_kink o]
  exact h0

/-! ### The Hopf link -/

/-- Example. For the Hopf link diagram the unshifted cohomology does not vanish in the degrees
`0` and `2`, whichever way the diagram is oriented; with two positive crossings `H` does not
vanish in the degrees `0` and `2`, and with two negative crossings in the degrees `-2` and
`0`. -/
theorem leeCohomology_hopf :
    ((leeCohomology hopf hopfOrientation 0).1 ≠ ⊥ ∧ (leeCohomology hopf hopfOrientation 2).1 ≠ ⊥) ∧
      ((leeCohomology hopf hopfOrientation 0).2 ≠ ⊥ ∧
        (leeCohomology hopf hopfOrientation 2).2 ≠ ⊥) ∧
      (leeCohomology hopf hopfOrientationNeg (-2)).2 ≠ ⊥ ∧
        (leeCohomology hopf hopfOrientationNeg 0).2 ≠ ⊥ := by
  have hp := LeeSanity.leeHomologyDegree_hopf_ne_bot
  have hn := LeeSanity.leeHomologyDegree_hopf_neg_ne_bot
  refine ⟨?_, hp, hn⟩
  have hcard : (Finset.univ.filter fun c => hopf.sign hopfOrientation c = -1).card = 0 := by
    decide
  constructor
  · rw [leeCohomology_fst, hcard]
    exact hp.1
  · rw [leeCohomology_fst, hcard]
    exact hp.2

end LeeCohomologySanity

end KhovanovB
