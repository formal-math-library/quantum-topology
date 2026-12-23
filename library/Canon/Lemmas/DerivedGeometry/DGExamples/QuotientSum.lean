import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells

/-!
# Sums of quotients of an algebra

For elements `f i` of a commutative algebra the semifree module on generators `u i` and `v i` of
degrees zero and one with `d (v i) = f i • u i`.  When the elements are regular it is a resolution
of the sum of the quotients by them, which is not finitely generated if there are infinitely many.

* `DerivedGeometry.DGExamples.quotientSum`: the module;
* `DerivedGeometry.DGExamples.exists_prod_smul_eq_zero`: a product of the elements kills a given
  class of maps to it from a module with finitely many generators in each degree;
* `DerivedGeometry.DGExamples.dvd_of_smul_homId_eq_zero`: what kills the identity is a multiple of
  each element, so no power of an element kills that of the sum of the quotients by its powers.
-/

universe u

namespace DerivedGeometry.DGExamples

open DGModule SemifreeModule CommDGAlgCat Twist

variable (k : Type u) [CommRing k] {P : Type u} [CommRing P] [Algebra k P] {ι : Type u}

/-- The semifree module on `u i` and `v i` of degrees zero and one with `d (v i) = f i • u i`. -/
@[reducible] noncomputable def quotientSum (f : ι → P) : SemifreeModule (ofAlgebra k P).obj where
  basis := ι × Bool
  degree i := i.2.toNat
  rank i := i.2.toNat
  differential i := bif i.2 then Finsupp.single (i.1, false) (f i.1) else 0
  differential_mem := by
    classical
    rintro ⟨i, _ | _⟩ ⟨j, b⟩
    · exact zero_mem _
    · refine (congrArg (· ∈ degreeZeroDeg k P _) (Finsupp.single_apply ..)).mpr ?_
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact mem_degreeZeroDeg_zero _
      · exact zero_mem _
  rank_lt := by
    classical
    rintro ⟨i, _ | _⟩ ⟨j, b⟩ h
    · exact (h rfl).elim
    · rw [Ne, cond_true, Finsupp.single_apply, ite_eq_right_iff, Classical.not_imp] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.1
      exact Nat.one_pos
  differential_sq := by
    rintro ⟨i, _ | _⟩
    · exact map_zero _
    · refine (extendD_single _ _ _).trans ?_
      simp

/-- The coefficient of `u i` in a boundary. -/
theorem quotientSum_d_apply (f : ι → P) (x : ι × Bool →₀ P) (i : ι) :
    (show ι × Bool →₀ P from (quotientSum k f).toDGModule.d x) (i, false) = x (i, true) * f i := by
  change extendD (ofAlgebra k P).obj (quotientSum k f).differential x (i, false) = _
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, zero_mul]
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, add_mul]
  | single j c =>
    classical
    rw [extendD_single, Twist.twist_apply (mem_degreeZeroDeg_zero c)]
    obtain ⟨j, _ | _⟩ := j
    · simp
    · by_cases h : j = i <;> simp [h]

variable {k} (f : ι → P)

/-- On the summands of a finite set multiplication by the product of its elements is homotopic to
zero. -/
theorem exists_homD_gen_eq (s : Finset ι) :
    ∃ h ∈ gradedHom (quotientSum k f).toDGModule (quotientSum k f).toDGModule 1,
      ∀ i : ι × Bool, i.1 ∈ s → homD _ _ 1 h ((quotientSum k f).gen i).val =
        (Finsupp.single i (∏ j ∈ s, f j) : _ →₀ P) := by
  classical
  let F := quotientSum k f
  let v (i : F.basis) : F.toDGModule.carrier := bif i.2 then (0 : ι × Bool →₀ P)
    else Finsupp.single (i.1, true) (∏ j ∈ s.erase i.1, f j)
  have hv (i) : v i ∈ F.toDGModule.deg (F.degree i + 1) := by
    obtain ⟨i, _ | _⟩ := i
    · exact F.single_mem (mem_degreeZeroDeg_zero _) rfl
    · exact zero_mem _
  refine ⟨F.extendDeg 1 v, extendDeg_mem 1 hv, fun i hi => ?_⟩
  rw [homD_apply]
  refine (congrArg₂ (· - ·) (congrArg F.toDGModule.d (extendDeg_gen 1 v i))
    (congrArg (fun y => ((1 : ℤ).negOnePow : ℤ) • F.extendDeg 1 v y) (F.d_gen i))).trans ?_
  obtain ⟨i, _ | _⟩ := i
  · have h1 : F.toDGModule.d (v (i, false)) =
        (Finsupp.single (i, false) (∏ j ∈ s, f j) : _ →₀ P) := by
      refine (extendD_single _ _ _).trans ?_
      rw [twist_apply (mem_degreeZeroDeg_zero _)]
      change Finsupp.single _ (0 : P) + _ • Finsupp.single _ _ = _
      simp [Finset.prod_erase_mul _ _ hi]
    have h2 : F.extendDeg 1 v (F.differential (i, false)) = 0 := map_zero _
    rw [h1, h2, smul_zero]
    exact sub_zero _
  · have h1 : F.toDGModule.d (v (i, true)) = 0 := map_zero _
    have h2 : F.extendDeg 1 v (F.differential (i, true)) =
        (Finsupp.single (i, true) (∏ j ∈ s, f j) : _ →₀ P) := by
      refine (extendDeg_single 1 v _ _).trans ?_
      rw [twistPow_apply 1 (mem_degreeZeroDeg_zero _)]
      refine (Finsupp.smul_single _ _ _).trans ?_
      simp [Finset.mul_prod_erase _ _ hi]
    rw [h1, h2]
    change 0 - (-1 : ℤ) • (Finsupp.single _ _ : ι × Bool →₀ P) = _
    rw [neg_one_zsmul, zero_sub, neg_neg]

/-- A product of the elements kills a given class of maps to the sum of the quotients from a module
with finitely many generators in each degree. -/
theorem exists_prod_smul_eq_zero {Q : SemifreeModule (ofAlgebra k P).obj}
    (hQ : ∀ q, {i | Q.degree i = q}.Finite) {n : ℤ}
    (y : homHomology Q.toDGModule (quotientSum k f).toDGModule n) :
    ∃ s : Finset ι,
      toZeroHomology (ofAlgebra k P) ⟨∏ i ∈ s, f i, mem_degreeZeroDeg_zero _, rfl⟩ • y = 0 := by
  classical
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hdeg (i : Q.basis) (j : ι × Bool)
      (h : (show ι × Bool →₀ P from g.1 (Q.gen i).val) j ≠ 0) :
      i ∈ {i | Q.degree i = -n} ∪ {i | Q.degree i = 1 - n} := by
    have h1 := g.2.1.1 (Q.gen_mem i) j
    have h2 : Q.degree i + n - j.2.toNat = 0 := by
      by_contra h0
      exact h (eq_zero_of_mem_degreeZeroDeg h0 h1)
    obtain ⟨m, _ | _⟩ := j
    · exact Or.inl (by simp at h2; simp; omega)
    · exact Or.inr (by simp at h2; simp; omega)
  have hfin := ((hQ (-n)).union (hQ (1 - n))).biUnion fun i _ =>
    (Finsupp.hasFiniteSupport (show ι × Bool →₀ P from g.1 (Q.gen i).val)).image Prod.fst
  obtain ⟨h, hh, hhs⟩ := exists_homD_gen_eq (k := k) f hfin.toFinset
  refine ⟨hfin.toFinset, (homClass_eq_zero_iff _).2 ⟨h.comp g.1, comp_mem_gradedHom hh g.2.1, ?_⟩⟩
  have hg : homD _ _ n g.1 = 0 := g.2.2
  rw [homD_comp, hg, AddMonoidHom.comp_zero, smul_zero, add_zero]
  refine gradedHom_ext _ (n := n) (by simpa using comp_mem_gradedHom (homD_mem _ _ hh) g.2.1)
    (by simpa using comp_mem_gradedHom (scalarCycle _ _).2.1 g.2.1) fun i => ?_
  refine apply_congr (n := 0) (by simpa using homD_mem _ _ hh) (scalarCycle _ _).2.1 _
    fun j hj => ?_
  refine (hhs j (hfin.mem_toFinset.2 (Set.mem_biUnion (hdeg i j hj) ⟨j, hj, rfl⟩))).trans ?_
  refine Eq.symm ((Finsupp.smul_single _ _ _).trans ?_)
  simp

/-- An algebra in degree zero has finitely generated homology. -/
theorem hasFiniteHomology_self (n : ℤ) :
    (DGModule.self (ofAlgebra k P).obj).HasFiniteHomology n := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨{(1 : P)}, fun x hx => ?_, fun (x : P) _ => AddSubgroup.mem_sup_left
      (AddSubgroup.subset_closure ⟨x, mem_degreeZeroDeg_zero (k := k) x, rfl, (1 : P),
        Finset.mem_singleton_self _, mul_one x⟩)⟩
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hx)
    exact ⟨mem_degreeZeroDeg_zero (k := k) (1 : P), rfl⟩
  · refine ⟨∅, by simp, le_sup_of_le_right fun (x : P) hx => ?_⟩
    exact (eq_zero_of_mem_degreeZeroDeg (x := x) hn hx.1).symm ▸ zero_mem _

/-- An algebra in degree zero is coherent. -/
theorem isCoherent_self_ofAlgebra : (DGModule.self (ofAlgebra k P).obj).IsCoherent := by
  refine ⟨⟨0, 0, fun n hn (x : P) hx => ?_⟩, hasFiniteHomology_self⟩
  exact (eq_zero_of_mem_degreeZeroDeg (x := x) (show n ≠ 0 by omega) hx.1).symm ▸ zero_mem _

/-- The homology of a Noetherian algebra in degree zero is Noetherian. -/
instance isNoetherianRing_zeroHomology_ofAlgebra [IsNoetherianRing P] :
    IsNoetherianRing (ofAlgebra k P).zeroHomology :=
  let c : P →ₐ[k] zeroCycles (ofAlgebra k P) := (AlgHom.id k P).codRestrict
    (zeroCycles (ofAlgebra k P)) fun x => ⟨mem_degreeZeroDeg_zero x, rfl⟩
  isNoetherianRing_of_surjective P _ ((toZeroHomology (ofAlgebra k P)).comp c).toRingHom
    (Ideal.Quotient.mk_surjective.comp fun x => ⟨x.1, rfl⟩)

/-- Over a Noetherian algebra a product of the elements kills a given class of maps to the sum of
the quotients from a coherent module. -/
theorem exists_prod_smul_eq_zero_of_isCoherent [IsNoetherianRing P]
    {Q : SemifreeModule (ofAlgebra k P).obj} (hQ : Q.toDGModule.IsCoherent) {n : ℤ}
    (y : homHomology Q.toDGModule (quotientSum k f).toDGModule n) :
    ∃ s : Finset ι,
      toZeroHomology (ofAlgebra k P) ⟨∏ i ∈ s, f i, mem_degreeZeroDeg_zero _, rfl⟩ • y = 0 := by
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := hQ
  obtain ⟨Q', hQ', -, p, hp, hpi⟩ := exists_finiteCells_resolution (R := ofAlgebra k P)
    (fun _ he => eq_bot_iff.2 fun _ hx => eq_zero_of_mem_degreeZeroDeg he.ne hx)
    hasFiniteHomology_self Q.toDGModule (fun n hn => hab n (Or.inl hn)) hfin
  have hpq : IsQuasiIsoMap (⟨p, hp⟩ : homCycles Q'.toDGModule Q.toDGModule 0) :=
    isQuasiIsoMap_of_homology _ (fun n y hy =>
      let ⟨x, hx, h⟩ := (hpi n).1 y hy
      ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 h⟩) fun n => (hpi n).2
  obtain ⟨c, hc⟩ := (homComp_bijective (F := Q) hpq 0).2 (homId Q.toDGModule)
  obtain ⟨s, hs⟩ := exists_prod_smul_eq_zero f hQ' (homComp (zero_add n) y (homClass ⟨p, hp⟩))
  have hy : y = homComp (zero_add n) (homComp (zero_add n) y (homClass ⟨p, hp⟩)) c := by
    rw [← homComp_assoc (hab := add_zero 0) (h := zero_add n), hc]
    induction y using QuotientAddGroup.induction_on with
    | H y => rfl
  have key (a : zeroCycles (ofAlgebra k P))
      (z : homHomology Q'.toDGModule (quotientSum k f).toDGModule n) :
      toZeroHomology (ofAlgebra k P) a • homComp (zero_add n) z c =
        homComp (zero_add n) (toZeroHomology (ofAlgebra k P) a • z) c :=
    homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n)
      (homClass (scalarCycle _ a)) z c
  exact ⟨s, by rw [hy, key, hs, map_zero, AddMonoidHom.zero_apply]⟩

/-- A function that kills the identity of the sum of the quotients is a multiple of each of the
elements. -/
theorem dvd_of_smul_homId_eq_zero {a : P}
    (h : toZeroHomology (ofAlgebra k P) ⟨a, mem_degreeZeroDeg_zero _, rfl⟩ •
      homId (quotientSum k f).toDGModule = 0) (i : ι) : f i ∣ a := by
  let F := quotientSum k f
  obtain ⟨g, -, hg⟩ := (homClass_eq_zero_iff (scalarCycle F.toDGModule _)).1 h
  have h1 := DFunLike.congr_fun hg (F.gen (i, false)).val
  rw [homD_apply, d_gen, show g (F.differential (i, false)) = 0 from map_zero g, smul_zero,
    sub_zero] at h1
  have h2 := (quotientSum_d_apply k f _ i).symm.trans
    (congrArg (fun x : ι × Bool →₀ P => x (i, false)) h1)
  exact ⟨_, ((mul_comm _ _).trans (h2.trans (show
    (a • (Finsupp.single (i, false) 1 : ι × Bool →₀ P)) (i, false) = a by simp))).symm⟩

/-- No power of a nonzero nonunit of a domain kills the identity of the sum of the quotients by its
powers. -/
theorem pow_smul_homId_ne_zero {P : Type} [CommRing P] [IsDomain P] {k : Type} [CommRing k]
    [Algebra k P] {f : P} (h0 : f ≠ 0) (hf : ¬ IsUnit f) (N : ℕ) :
    toZeroHomology (ofAlgebra k P) ⟨f ^ N, mem_degreeZeroDeg_zero _, rfl⟩ •
      homId (quotientSum k fun n : ℕ => f ^ n).toDGModule ≠ 0 := fun h =>
  (Nat.lt_succ_self N).not_ge ((pow_dvd_pow_iff h0 hf).1 (dvd_of_smul_homId_eq_zero _ h (N + 1)))

end DerivedGeometry.DGExamples
