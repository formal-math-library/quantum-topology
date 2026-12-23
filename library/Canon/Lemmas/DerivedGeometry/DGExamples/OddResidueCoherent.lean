import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueField
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The residue field of the dual numbers with an odd variable is coherent

The resolution of the residue field of `ℚ[ε]`, `|ε| = 1`, has infinitely many generators, and its
homology is `ℚ` in degree zero.

* `DerivedGeometry.OddResidueField.homologyVanishes_residueField`: no homology outside degree `0`.
* `DerivedGeometry.OddResidueField.isCoherent_residueField`: it is coherent.
* `DerivedGeometry.OddResidueField.isCoherent_self`: so is the algebra, whose homology in degree
  zero is Noetherian (`DerivedGeometry.OddResidueField.isNoetherianRing_zeroHomology`).
-/

open CategoryTheory DerivedGeometry.DGModule CommDGAlgCat DualNumber TrivSqZeroExt

namespace DerivedGeometry.OddResidueField

open DGExamples

/-- An element of degree one is a rational multiple of `ε`. -/
theorem inl_snd_mul_eps {c : DualNumber ℚ} (h : c ∈ oddGrading 1) :
    (inl c.snd : DualNumber ℚ) * ε = c := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [mem_oddGrading_one.1 h]
  · simp

/-- The differential on a single coefficient. -/
theorem d_single (i : ℕ) (c : closedOddDual.obj.carrier) :
    residueField.toDGModule.d (Finsupp.single i c : ℕ →₀ closedOddDual.obj.carrier) =
      (Twist.twist closedOddDual.obj c • residueField.differential i :
        ℕ →₀ closedOddDual.obj.carrier) := by
  refine (SemifreeModule.extendD_single _ i c).trans ?_
  rw [show closedOddDual.obj.d c = 0 from rfl, Finsupp.single_zero, zero_add]
  rfl

/-- An element of degree `n` has its only coefficient at `i` with `n - 2 i` zero or one. -/
theorem eq_single_of_mem {n : ℤ} {i : ℕ} (hi : n = 2 * i ∨ n = 2 * i + 1)
    {x : ℕ →₀ closedOddDual.obj.carrier}
    (hx : ∀ j : ℕ, x j ∈ oddGrading (n - 2 * (j : ℤ))) : x = Finsupp.single i (x i) := by
  refine Finsupp.ext fun j => ?_
  by_cases h : i = j
  · subst h; exact Finsupp.single_eq_same.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact (Submodule.mem_bot ℚ).1 ((oddGrading_eq_bot (n := n - 2 * (j : ℤ)) (by omega)
      (by omega)).le (hx j))

/-- There is nothing in negative degrees. -/
theorem eq_zero_of_neg {n : ℤ} (hn : n < 0) {x : ℕ →₀ closedOddDual.obj.carrier}
    (hx : ∀ j : ℕ, x j ∈ oddGrading (n - 2 * (j : ℤ))) : x = 0 :=
  Finsupp.ext fun j => (Submodule.mem_bot ℚ).1
    ((oddGrading_eq_bot (n := n - 2 * (j : ℤ)) (by omega) (by omega)).le (hx j))

/-- The resolution has no homology outside degree zero. -/
theorem homologyVanishes_residueField {n : ℤ} (hn : n ≠ 0) :
    residueField.toDGModule.HomologyVanishes n := by
  intro (y : ℕ →₀ closedOddDual.obj.carrier) hy
  have hy' : ∀ j : ℕ, y j ∈ oddGrading (n - 2 * (j : ℤ)) := hy.1
  have hd : residueField.toDGModule.d y = 0 := hy.2
  rcases lt_or_gt_of_ne hn with h | h
  · rw [eq_zero_of_neg h hy']
    exact zero_mem _
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have e := eq_single_of_mem (i := p + 1) (Or.inl (by push_cast; rfl)) hy'
    have hc : y (p + 1) ∈ closedOddDual.obj.deg 0 := by
      have := hy' (p + 1)
      rwa [show ((2 * (p + 1) : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) = 0 by push_cast; ring] at this
    generalize y (p + 1) = c at e hc
    have h1 := congrArg (fun z : ℕ →₀ closedOddDual.obj.carrier => (dual (z p)).snd)
      ((d_single (p + 1) c).symm.trans ((congrArg residueField.toDGModule.d e.symm).trans hd))
    change (dual ((Twist.twist closedOddDual.obj c • Finsupp.single p oddVariable :
      ℕ →₀ closedOddDual.obj.carrier) p)).snd = _ at h1
    rw [Twist.twist_apply hc, Int.negOnePow_zero, Units.val_one, one_smul, Finsupp.smul_apply,
      Finsupp.single_eq_same] at h1
    have hz : (dual c).fst = 0 := by
      change ((dual c) * ε).snd = (0 : DualNumber ℚ).snd at h1
      rw [DualNumber.snd_mul, fst_eps, snd_eps, snd_zero] at h1
      simpa using h1
    have hc0 : c = 0 := TrivSqZeroExt.ext hz (mem_oddGrading_zero.1 hc)
    rw [e, hc0, Finsupp.single_zero]
    exact zero_mem _
  · have e := eq_single_of_mem (i := q) (Or.inr (by push_cast; rfl)) hy'
    have hc : y q ∈ closedOddDual.obj.deg 1 := by
      have := hy' q
      rwa [show ((2 * q + 1 : ℕ) : ℤ) - 2 * (q : ℤ) = 1 by push_cast; ring] at this
    generalize y q = c at e hc
    let a : closedOddDual.obj.carrier := (inl (dual c).snd : DualNumber ℚ)
    have ha : a ∈ closedOddDual.obj.deg 0 := mem_oddGrading_zero.2 (snd_inl ..)
    refine ⟨(Finsupp.single (q + 1) a : ℕ →₀ closedOddDual.obj.carrier),
      SemifreeModule.single_mem residueField ha ?_, (d_single (q + 1) a).trans ?_⟩
    · change 0 + 2 * ((q + 1 : ℕ) : ℤ) = _; push_cast; ring
    change (Twist.twist closedOddDual.obj a • Finsupp.single q oddVariable :
      ℕ →₀ closedOddDual.obj.carrier) = y
    rw [e, Twist.twist_apply ha, Int.negOnePow_zero, Units.val_one, one_smul]
    exact (Finsupp.smul_single ..).trans (congrArg (Finsupp.single q) (inl_snd_mul_eps hc))

/-- The resolution is coherent. -/
theorem isCoherent_residueField : residueField.toDGModule.IsCoherent := by
  classical
  refine ⟨⟨0, 0, fun n hn => homologyVanishes_residueField (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨{gen 0}, ?_, fun (y : ℕ →₀ closedOddDual.obj.carrier) hy =>
      AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ?_)⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      refine ⟨SemifreeModule.single_mem residueField (SetLike.one_mem_graded _) rfl, ?_⟩
      refine (d_single 0 1).trans ?_
      exact smul_zero (A := ℕ →₀ closedOddDual.obj.carrier)
        (Twist.twist closedOddDual.obj (1 : closedOddDual.obj.carrier))
    · have hy' : ∀ j : ℕ, y j ∈ oddGrading (0 - 2 * (j : ℤ)) := hy.1
      have e := eq_single_of_mem (i := 0) (Or.inl rfl) hy'
      refine ⟨y 0, hy' 0, rfl, gen 0, Finset.mem_singleton_self _, ?_⟩
      · change (y (0 : ℕ) • Finsupp.single (0 : ℕ) 1 : ℕ →₀ closedOddDual.obj.carrier) = y
        exact ((Finsupp.smul_single ..).trans (congrArg _ (mul_one _))).trans e.symm
  · exact ⟨∅, by simp, le_sup_of_le_right (homologyVanishes_residueField hn)⟩

/-- The algebra is coherent over itself. -/
theorem isCoherent_self : (DGModule.self closedOddDual.obj).IsCoherent := by
  classical
  have hzero : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → (DGModule.self closedOddDual.obj).HomologyVanishes n := by
    intro n h0 h1 (x : closedOddDual.obj.carrier) hx
    have hx0 : x = 0 := (Submodule.mem_bot ℚ).1 ((oddGrading_eq_bot h0 h1).le hx.1)
    rw [hx0]
    exact zero_mem _
  refine ⟨⟨0, 1, fun n hn => hzero n (by omega) (by omega)⟩, fun n => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    refine ⟨{(1 : closedOddDual.obj.carrier)}, ?_, fun (x : closedOddDual.obj.carrier) hx =>
      AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x, hx.1, rfl, (1 : closedOddDual.obj.carrier), Finset.mem_singleton_self _,
          mul_one x⟩)⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hz)
    exact ⟨SetLike.one_mem_graded closedOddDual.obj.deg, rfl⟩
  by_cases h1 : n = 1
  · subst h1
    refine ⟨{oddVariable}, ?_, fun (x : closedOddDual.obj.carrier) hx =>
      AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨(inl (dual x).snd : DualNumber ℚ), mem_oddGrading_zero.2 (snd_inl ..), rfl,
          oddVariable, Finset.mem_singleton_self _, inl_snd_mul_eps hx.1⟩)⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hz)
    exact ⟨oddVariable_mem, rfl⟩
  · exact ⟨∅, by simp, le_sup_of_le_right (hzero n h0 h1)⟩

/-- Its homology in degree zero is Noetherian, a quotient of `ℚ`. -/
theorem isNoetherianRing_zeroHomology :
    IsNoetherianRing (CommDGAlgCat.zeroHomology closedOddDual) := by
  refine isNoetherianRing_of_surjective ℚ _ (algebraMap ℚ _) fun z => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := zeroBoundaries closedOddDual) z
  refine ⟨(dual a.1).fst, ?_⟩
  refine Eq.trans ?_ (congrArg (toZeroHomology closedOddDual) (show
    algebraMap ℚ (zeroCycles closedOddDual) (dual a.1).fst = a from Subtype.ext
      (TrivSqZeroExt.ext (fst_inl ..) ((snd_inl ..).trans (mem_oddGrading_zero.1 a.2.1).symm))))
  exact ((toZeroHomology closedOddDual).commutes _).symm

end DerivedGeometry.OddResidueField
