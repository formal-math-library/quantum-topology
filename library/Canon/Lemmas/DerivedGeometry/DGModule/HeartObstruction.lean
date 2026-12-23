import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# Maps out of semifree modules over a connective algebra

A map of any degree out of a semifree module is given by its values on the generators, and an
equation `D h = g` is solved generator by generator as soon as the obstruction at each generator,
a cycle of the target, is a boundary.  Over an algebra without elements of negative degree this
shows that the identity of a semifree module without homology in negative degree is homotopic to
a map killing all elements of negative degree, and that a cycle of degree `n` into a module
without homology above degree `n` is null-homotopic when it kills the elements of negative
degree and sends those of degree zero to boundaries.

## Main results

* `DerivedGeometry.SemifreeModule.gradedExtend`: maps of degree `n` from values on generators.
* `DerivedGeometry.SemifreeModule.exists_homD_eqOn`: solving `D h = g` on generators.
* `DerivedGeometry.SemifreeModule.exists_truncation`: the map killing negative degrees.
* `DerivedGeometry.SemifreeModule.mem_homBoundaries_of_vanishing`: the null-homotopy criterion.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule Twist

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A) (N : DGModule A)
  (n : ℤ)

/-- The additive map of degree `n` with given values on the generators. -/
noncomputable def gradedExtend (v : M.basis → N.carrier) : M.toDGModule.carrier →+ N.carrier :=
  (Finsupp.linearCombination A.carrier v).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (twistPow A n))

variable {M N n}

theorem gradedExtend_single (v : M.basis → N.carrier) (i : M.basis) (a : A.carrier) :
    M.gradedExtend N n v (Finsupp.single i a) = twistPow A n a • v i := by
  show Finsupp.linearCombination A.carrier v
    (Finsupp.mapRange (twistPow A n) (map_zero _) (Finsupp.single i a)) = _
  rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]

theorem gradedExtend_gen (v : M.basis → N.carrier) (i : M.basis) :
    M.gradedExtend N n v (M.gen i).val = v i := by
  rw [gen_val, gradedExtend_single,
    twistPow_apply n (SetLike.one_mem_graded A.deg), mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul, one_smul]

/-- A combination of generators is the sum of its terms, a scalar times a generator. -/
theorem sum_smul_gen (x : M.basis →₀ A.carrier) :
    ∑ i ∈ x.support, x i • (M.gen i).val = (x : M.toDGModule.carrier) :=
  (Finset.sum_congr rfl fun i _ =>
    (Finsupp.smul_single (x i) i 1).trans (congrArg _ (mul_one (x i)))).trans x.sum_single

theorem gradedExtend_mem {v : M.basis → N.carrier} (hv : ∀ i, v i ∈ N.deg (M.degree i + n)) :
    M.gradedExtend N n v ∈ gradedHom M.toDGModule N n := by
  refine ⟨fun {m} (x : M.basis →₀ A.carrier) hx => ?_,
    fun {e a} ha (x : M.basis →₀ A.carrier) => ?_⟩
  · show Finsupp.linearCombination A.carrier v (Finsupp.mapRange (twistPow A n) (map_zero _) x) ∈ _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun i _ => ?_
    rw [Finsupp.mapRange_apply]
    convert N.smul_mem (twistPow_mem n (hx i)) (hv i) using 2
    ring
  · show Finsupp.linearCombination A.carrier v
        (Finsupp.mapRange (twistPow A n) (map_zero _) (a • x)) =
      ((n * e).negOnePow : ℤ) • (a • Finsupp.linearCombination A.carrier v
        (Finsupp.mapRange (twistPow A n) (map_zero _) x))
    rw [show Finsupp.mapRange (twistPow A n) (map_zero _) (a • x) =
        twistPow A n a • Finsupp.mapRange (twistPow A n) (map_zero _) x from
      Finsupp.ext fun i => by simp [twistPow_mul]]
    rw [map_smul, twistPow_apply n ha, smul_assoc]

/-- The value of a map of degree `n` on an element, from its values on generators. -/
theorem apply_eq_sum {f : M.toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom M.toDGModule N n) (x : M.basis →₀ A.carrier) :
    f x = ∑ i ∈ x.support, twistPow A n (x i) • f (M.gen i).val := by
  refine (congrArg f (sum_smul_gen (M := M) x).symm).trans ((map_sum f _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = c
  induction c using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | @homogeneous e a => rw [hf.2 a.2, twistPow_apply n a.2, smul_assoc]

/-- Two maps of degree `n` that agree on the generators occurring in an element agree there. -/
theorem apply_eq_of_support {f g : M.toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom M.toDGModule N n) (hg : g ∈ gradedHom M.toDGModule N n)
    (x : M.basis →₀ A.carrier) (h : ∀ i, x i ≠ 0 → f (M.gen i).val = g (M.gen i).val) :
    f x = g x := by
  rw [apply_eq_sum hf, apply_eq_sum hg]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finsupp.mem_support_iff.1 hi)]

/-- The value of a map of degree `n` on the differential of a generator is known on the generators
occurring there, all of lower rank. -/
theorem apply_d_gen_congr {f g : M.toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom M.toDGModule N n) (hg : g ∈ gradedHom M.toDGModule N n) (i : M.basis)
    (h : ∀ j, M.differential i j ≠ 0 → f (M.gen j).val = g (M.gen j).val) :
    f (M.toDGModule.d (M.gen i).val) = g (M.toDGModule.d (M.gen i).val) :=
  (congrArg f (M.d_gen i)).trans
    ((apply_eq_of_support hf hg (M.differential i) h).trans (congrArg g (M.d_gen i)).symm)

/-- **Solving `D h = g` on generators.**  Let `T` be closed under the differential of the
generators.  If for each generator in `T` the obstruction, which is a cycle, is the differential
of an element with a prescribed property, then some map `h` has this property on `T` and satisfies
`D h = g` there. -/
theorem exists_homD_eqOn {g : M.toDGModule.carrier →+ N.carrier}
    (hg : g ∈ homCycles M.toDGModule N n) (T : Set M.basis)
    (hT : ∀ i ∈ T, ∀ j, M.differential i j ≠ 0 → j ∈ T) (P : M.basis → N.carrier → Prop)
    (step : ∀ i ∈ T, ∀ h ∈ gradedHom M.toDGModule N (n + 1),
      (∀ j ∈ T, M.rank j < M.rank i → P j (h (M.gen j).val)) →
      g (M.gen i).val + ((n + 1).negOnePow : ℤ) • h (M.toDGModule.d (M.gen i).val) ∈
        N.cycles (M.degree i + n) →
      ∃ w ∈ N.deg (M.degree i + (n + 1)), P i w ∧
        N.d w = g (M.gen i).val + ((n + 1).negOnePow : ℤ) • h (M.toDGModule.d (M.gen i).val)) :
    ∃ h ∈ gradedHom M.toDGModule N (n + 1), ∀ i ∈ T, P i (h (M.gen i).val) ∧
      homD M.toDGModule N (n + 1) h (M.gen i).val = g (M.gen i).val := by
  classical
  let Good (r : ℕ) (v : M.basis → N.carrier) : Prop :=
    (∀ i, v i ∈ N.deg (M.degree i + (n + 1))) ∧ ∀ i ∈ T, M.rank i < r →
      P i (v i) ∧ homD M.toDGModule N (n + 1) (M.gradedExtend N (n + 1) v) (M.gen i).val =
        g (M.gen i).val
  have hd : ∀ (v v' : M.basis → N.carrier) (hv : ∀ i, v i ∈ N.deg (M.degree i + (n + 1)))
      (hv' : ∀ i, v' i ∈ N.deg (M.degree i + (n + 1))) (i : M.basis),
      (∀ j, M.rank j < M.rank i → v j = v' j) →
      M.gradedExtend N (n + 1) v (M.toDGModule.d (M.gen i).val) =
        M.gradedExtend N (n + 1) v' (M.toDGModule.d (M.gen i).val) := fun v v' hv hv' i h =>
    apply_d_gen_congr (gradedExtend_mem hv) (gradedExtend_mem hv') i fun j hj => by
      rw [gradedExtend_gen, gradedExtend_gen, h j (M.rank_lt i j hj)]
  have hcongr : ∀ (v v' : M.basis → N.carrier) (hv : ∀ i, v i ∈ N.deg (M.degree i + (n + 1)))
      (hv' : ∀ i, v' i ∈ N.deg (M.degree i + (n + 1))) (i : M.basis),
      (∀ j, M.rank j ≤ M.rank i → v j = v' j) →
      homD M.toDGModule N (n + 1) (M.gradedExtend N (n + 1) v) (M.gen i).val =
        homD M.toDGModule N (n + 1) (M.gradedExtend N (n + 1) v') (M.gen i).val := by
    intro v v' hv hv' i h
    rw [homD_apply, homD_apply, gradedExtend_gen, gradedExtend_gen, h i le_rfl,
      hd v v' hv hv' i fun j hj => h j hj.le]
  have next : ∀ r v, Good r v → ∃ v', Good (r + 1) v' ∧ ∀ i, M.rank i < r → v' i = v i := by
    intro r v hv
    have hext : M.gradedExtend N (n + 1) v ∈ gradedHom M.toDGModule N (n + 1) :=
      gradedExtend_mem hv.1
    have key : ∀ i ∈ T, M.rank i = r → ∃ w ∈ N.deg (M.degree i + (n + 1)), P i w ∧
        N.d w = g (M.gen i).val +
          ((n + 1).negOnePow : ℤ) • M.gradedExtend N (n + 1) v (M.toDGModule.d (M.gen i).val) := by
      intro i hi hr
      have hmem : g (M.gen i).val + ((n + 1).negOnePow : ℤ) •
          M.gradedExtend N (n + 1) v (M.toDGModule.d (M.gen i).val) ∈
            N.deg (M.degree i + n) := by
        refine add_mem (hg.1.1 (M.gen_mem i)) (zsmul_mem ?_ _)
        have h := hext.1 (M.toDGModule.d_mem (M.gen_mem i))
        rwa [show M.degree i - 1 + (n + 1) = M.degree i + n by ring] at h
      have hcyc : N.d (g (M.gen i).val + ((n + 1).negOnePow : ℤ) •
          M.gradedExtend N (n + 1) v (M.toDGModule.d (M.gen i).val)) = 0 := by
        have hDh : homD M.toDGModule N (n + 1) (M.gradedExtend N (n + 1) v)
            (M.toDGModule.d (M.gen i).val) = g (M.toDGModule.d (M.gen i).val) := by
          refine apply_d_gen_congr ?_ hg.1 i fun j hj =>
            (hv.2 j (hT i hi j hj) (hr ▸ M.rank_lt i j hj)).2
          simpa using homD_mem _ _ hext
        have hg' : homD M.toDGModule N n g (M.gen i).val = 0 :=
          DFunLike.congr_fun (show homD M.toDGModule N n g = 0 from hg.2) _
        rw [homD_apply, M.toDGModule.d_d, map_zero, smul_zero, sub_zero] at hDh
        rw [homD_apply, sub_eq_zero] at hg'
        rw [map_add, map_zsmul, hg', hDh, ← add_smul, Int.negOnePow_succ]
        simp
      exact step i hi _ hext (fun j hj hjr => by
        rw [gradedExtend_gen]; exact (hv.2 j hj (hr ▸ hjr)).1) ⟨hmem, hcyc⟩
    choose w hw hP hdw using key
    let v' : M.basis → N.carrier := fun i =>
      if h : i ∈ T ∧ M.rank i = r then w i h.1 h.2 else v i
    have hagree : ∀ i, M.rank i < r → v' i = v i := fun i hi =>
      dif_neg fun h => hi.ne h.2
    have hv' : ∀ i, v' i ∈ N.deg (M.degree i + (n + 1)) := fun i => by
      by_cases h : i ∈ T ∧ M.rank i = r
      · simpa only [v', dif_pos h] using hw i h.1 h.2
      · simpa only [v', dif_neg h] using hv.1 i
    refine ⟨v', ⟨hv', fun i hi hr => ?_⟩, hagree⟩
    rcases (Nat.lt_succ_iff.1 hr).lt_or_eq with h | h
    · rw [hagree i h, hcongr v' v hv' hv.1 i fun j hj => hagree j (hj.trans_lt h)]
      exact hv.2 i hi h
    · have e : v' i = w i hi h := dif_pos ⟨hi, h⟩
      refine ⟨e ▸ hP i hi h, ?_⟩
      rw [homD_apply, gradedExtend_gen,
        hd v' v hv' hv.1 i fun j hj => hagree j (h ▸ hj), e, hdw i hi h, add_sub_cancel_right]
  choose f hf hfeq using next
  let V : ∀ r : ℕ, {v // Good r v} := fun r =>
    Nat.rec ⟨fun _ => 0, fun _ => zero_mem _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      (fun r v => ⟨f r v.1 v.2, hf r v.1 v.2⟩) r
  have stable : ∀ r i, M.rank i < r → ∀ s, r ≤ s → (V s).1 i = (V r).1 i := by
    intro r i hi s hs
    induction hs with
    | refl => rfl
    | @step s hs ih => exact (hfeq s (V s).1 (V s).2 i (hi.trans_le hs)).trans ih
  let v : M.basis → N.carrier := fun i => (V (M.rank i + 1)).1 i
  have hv : ∀ i, v i ∈ N.deg (M.degree i + (n + 1)) := fun i => (V (M.rank i + 1)).2.1 i
  refine ⟨M.gradedExtend N (n + 1) v, gradedExtend_mem hv, fun i hi => ?_⟩
  rw [gradedExtend_gen, hcongr v (V (M.rank i + 1)).1 hv (V (M.rank i + 1)).2.1 i fun j hj =>
    (stable (M.rank j + 1) j (Nat.lt_succ_self _) (M.rank i + 1) (by omega)).symm]
  exact (V (M.rank i + 1)).2.2 i hi (Nat.lt_succ_self _)

section Connective

variable (hA : ∀ m < 0, A.deg m = ⊥)

include hA

/-- The generators occurring in an element have degree at most that of the element. -/
theorem degree_le_of_apply_ne_zero {m : ℤ} {x : M.basis →₀ A.carrier}
    (hx : x ∈ M.degSubgroup m) {j : M.basis} (hj : x j ≠ 0) : M.degree j ≤ m :=
  le_of_not_gt fun h => hj ((Submodule.mem_bot k).1 (hA (m - M.degree j) (by omega) ▸ hx j))

/-- The differential of a generator only involves generators of lower degree. -/
theorem degree_lt_of_differential_ne_zero {i j : M.basis} (hj : M.differential i j ≠ 0) :
    M.degree j < M.degree i := by
  have := degree_le_of_apply_ne_zero (M := M) hA (fun j => M.differential_mem i j) hj
  omega

/-- **Truncation.**  The identity of a semifree module without homology in negative degree is
homotopic to a map that kills the elements of negative degree. -/
theorem exists_truncation (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) :
    ∃ s ∈ homCycles M.toDGModule M.toDGModule 0,
      AddMonoidHom.id _ - s ∈ homBoundaries M.toDGModule M.toDGModule 0 ∧
        ∀ m < 0, ∀ x ∈ M.toDGModule.deg m, s x = 0 := by
  have hid : AddMonoidHom.id M.toDGModule.carrier ∈ homCycles M.toDGModule M.toDGModule 0 := by
    refine ⟨⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩, ?_⟩
    show homD _ _ 0 _ = 0
    ext x
    simp
  obtain ⟨h, hh, hhT⟩ := exists_homD_eqOn hid {i | M.degree i < 0}
    (fun i hi j hj => (degree_lt_of_differential_ne_zero hA hj).trans hi) (fun _ _ => True)
    fun i hi h _ _ hw => by
      obtain ⟨w, hw', hdw⟩ := hM _ (by simpa using hi) hw
      exact ⟨w, by simpa [add_assoc] using hw', trivial, hdw⟩
  have hD : homD M.toDGModule M.toDGModule (0 + 1) h ∈
      homBoundaries M.toDGModule M.toDGModule 0 := ⟨h, hh, rfl⟩
  refine ⟨AddMonoidHom.id _ - homD M.toDGModule M.toDGModule (0 + 1) h,
    sub_mem hid (homBoundaries_le_homCycles 0 hD), by rwa [sub_sub_cancel],
    fun m hm x hx => ?_⟩
  rw [AddMonoidHom.sub_apply, sub_eq_zero]
  exact apply_eq_of_support hid.1 (homBoundaries_le_homCycles 0 hD).1 x fun i hi =>
    ((hhT i ((degree_le_of_apply_ne_zero hA hx hi).trans_lt hm)).2).symm

/-- **Null homotopies.**  A cycle of degree `n` into a module without homology above degree `n`
that kills the elements of negative degree and sends those of degree zero to boundaries is a
boundary. -/
theorem mem_homBoundaries_of_vanishing {g : M.toDGModule.carrier →+ N.carrier}
    (hg : g ∈ homCycles M.toDGModule N n) (hN : ∀ j, n < j → N.HomologyVanishes j)
    (hneg : ∀ m < 0, ∀ x ∈ M.toDGModule.deg m, g x = 0)
    (hzero : ∀ x ∈ M.toDGModule.deg 0, g x ∈ N.boundaries n) :
    g ∈ homBoundaries M.toDGModule N n := by
  obtain ⟨h, hh, hhT⟩ := exists_homD_eqOn hg Set.univ (fun _ _ _ _ => trivial)
    (fun i w => M.degree i < 0 → w = 0) fun i _ h hh hlow hw => by
      have hlower : M.degree i ≤ 0 → h (M.toDGModule.d (M.gen i).val) = 0 := fun hi =>
        apply_d_gen_congr hh (zero_mem _) i fun j hj => hlow j trivial (M.rank_lt i j hj)
          (lt_of_lt_of_le (degree_lt_of_differential_ne_zero hA hj) hi)
      rcases lt_trichotomy (M.degree i) 0 with hi | hi | hi
      · exact ⟨0, zero_mem _, fun _ => rfl, by
          rw [map_zero, hneg _ hi _ (M.gen_mem i), hlower hi.le, smul_zero, add_zero]⟩
      · obtain ⟨w, hw', hdw⟩ := hzero _ (hi ▸ M.gen_mem i)
        exact ⟨w, by simpa [hi] using hw', fun h => absurd hi h.ne, by
          rw [hdw, hlower hi.le, smul_zero, add_zero]⟩
      · obtain ⟨w, hw', hdw⟩ := hN (M.degree i + n) (by omega) hw
        exact ⟨w, by rwa [← add_assoc], fun h => absurd hi h.asymm, hdw⟩
  refine ⟨h, hh, AddMonoidHom.ext fun x => ?_⟩
  have hmem : homD M.toDGModule N (n + 1) h ∈ gradedHom M.toDGModule N n := by
    simpa using homD_mem _ _ hh
  exact apply_eq_of_support hmem hg.1 x fun i _ => (hhT i trivial).2

end Connective

end DerivedGeometry.SemifreeModule
