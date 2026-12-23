import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.ConeQuotient
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Singular support of shifts and cones

A shift is isomorphic to the module by classes of degree one and minus one, so has the same
singular support.  A class into the cone of a map that vanishes in the shift of the source comes
from the target, so the singular support of a cone lies in the union of those of the two modules.

## Main results

* `DerivedGeometry.SemifreeModule.exists_coneProj`: classes out of a cone.
* `DerivedGeometry.SemifreeModule.IsCellQuotient.exists_comp_incl`: classes into a module with a
  quotient by cells.
* `DerivedGeometry.DG.mapSupport_shift_subset`: shifts.
* `DerivedGeometry.DG.mapSupport_cone_subset`: cones.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A scalar times a generator. -/
theorem smul_single_one {ι : Type u} (c : A.carrier) (j : ι) :
    c • (Finsupp.single j 1 : ι →₀ A.carrier) = Finsupp.single j c := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A map of dg modules is a cycle of degree zero. -/
theorem toAddMonoidHom_mem_homCycles {M N : DGModule A} (f : M ⟶ N) :
    f.toLinearMap.toAddMonoidHom ∈ homCycles M N 0 := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
  · rw [add_zero]
    exact f.map_mem hx
  · simp
  · simp [f.map_d]

/-- A map of semifree modules is a class of degree zero. -/
noncomputable abbrev mapClass {M N : DGModule A} (f : M ⟶ N) : homHomology M N 0 :=
  homClass ⟨_, toAddMonoidHom_mem_homCycles f⟩

variable {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule)

/-- The projection of a cone to the shift of the source, and the factorisation through it of
classes that vanish on the target. -/
theorem exists_coneProj :
    ∃ π : (cone f).toDGModule ⟶ (M.shift 1).toDGModule,
      ∀ (P : DGModule A) (n : ℤ) (z : homHomology (cone f).toDGModule P n),
        homComp (zero_add n) z (mapClass (coneIncl f)) = 0 →
          ∃ w, homComp (zero_add n) w (mapClass π) = z := by
  let S := M.shift 1
  let v : N.basis ⊕ M.basis → S.toDGModule.carrier := Sum.elim (fun _ => 0) fun i => (S.gen i).val
  let π : (cone f).toDGModule ⟶ S.toDGModule := (cone f).lift v
    (by
      rintro (j | i)
      exacts [zero_mem _, S.gen_mem i])
    (by
      rintro (j | i)
      · refine (map_zero _).trans (Eq.symm ?_)
        refine (Finsupp.linearCombination_mapDomain A.carrier (v' := v) Sum.inl
          (N.differential j)).trans ?_
        exact (Finsupp.linearCombination_apply A.carrier _).trans (by simp [v])
      · refine (S.d_gen i).trans (Eq.symm ?_)
        change Finsupp.linearCombination A.carrier v
          (Finsupp.mapDomain Sum.inl (genValue f i) - coneShift (M.differential i)) = _
        rw [map_sub, extend_coneShift, Finsupp.linearCombination_mapDomain,
          show S.differential i = -((M.differential i).mapRange (Twist.twist A) (map_zero _)) by
            ext j
            simp [S, shift, shiftDifferential, suspend, Twist.twistPow]]
        refine (congrArg₂ (· - ·) ?_ ?_).trans (zero_sub _)
        · exact (Finsupp.linearCombination_apply A.carrier _).trans (by simp [v])
        · refine (Finsupp.linearCombination_apply A.carrier _).trans ?_
          refine Eq.trans ?_ (Finsupp.sum_single _)
          refine Finsupp.sum_congr fun j _ => ?_
          exact smul_single_one _ j)
  refine ⟨π, fun P n z hz => ?_⟩
  induction z using QuotientAddGroup.induction_on with
  | H g =>
    obtain ⟨h, hh, hhd⟩ := (homClass_eq_zero_iff _).1 hz
    let h' := (cone f).extendDeg (n + 1) (Sum.elim (fun j => h (N.gen j).val) fun _ => 0)
    have hh' : h' ∈ gradedHom (cone f).toDGModule P (n + 1) := extendDeg_mem _ (by
      rintro (j | i)
      exacts [hh.1 (N.gen_mem j), zero_mem _])
    have hι : ∀ j : N.basis, (coneIncl f).toLinearMap (N.gen j).val =
        ((cone f).gen (Sum.inl j : N.basis ⊕ M.basis)).val := fun j =>
      mapBasis_gen (M := N) (M' := cone f) _ _ _ j
    have hπ : ∀ p, π.toLinearMap ((cone f).gen p).val = v p := fun p => (cone f).lift_gen _ _ _ p
    let g' : (cone f).toDGModule.carrier →+ P.carrier := g.1 - homD _ _ (n + 1) h'
    have hg' : g' ∈ homCycles (cone f).toDGModule P n :=
      sub_mem g.2 (homBoundaries_le_homCycles n ⟨h', hh', rfl⟩)
    -- the corrected cycle vanishes on the target
    have hh'ι : ∀ x, h' ((coneIncl f).toLinearMap x) = h x := fun x => by
      refine apply_congr (f := h'.comp (coneIncl f).toLinearMap.toAddMonoidHom) ?_ hh x fun j _ => ?_
      · simpa using comp_mem_gradedHom hh' (toAddMonoidHom_mem_homCycles (coneIncl f)).1
      · exact (congrArg h' (hι j)).trans (extendDeg_gen (F := cone f) _ _ (Sum.inl j : N.basis ⊕ M.basis))
    have hg'ι : ∀ j : N.basis, g' ((cone f).gen (Sum.inl j : N.basis ⊕ M.basis)).val = 0 :=
      fun j => by
        rw [← hι, AddMonoidHom.sub_apply, homD_apply, hh'ι, ← (coneIncl f).map_d, hh'ι,
          ← homD_apply N.toDGModule P (n + 1) h, hhd]
        exact sub_self _
    let w := S.extendDeg n fun i => g' ((cone f).gen (Sum.inr i : N.basis ⊕ M.basis)).val
    have hw : w ∈ gradedHom S.toDGModule P n := extendDeg_mem _ fun i =>
      hg'.1.1 ((cone f).gen_mem (Sum.inr i : N.basis ⊕ M.basis))
    have hwπ : w.comp π.toLinearMap.toAddMonoidHom = g' := AddMonoidHom.ext fun x => by
      refine apply_congr (f := w.comp π.toLinearMap.toAddMonoidHom) ?_ hg'.1 x fun p _ => ?_
      · simpa using comp_mem_gradedHom hw (toAddMonoidHom_mem_homCycles π).1
      · rcases p with j | i
        · exact (congrArg w (hπ (Sum.inl j : N.basis ⊕ M.basis))).trans ((map_zero w).trans (hg'ι j).symm)
        · exact (congrArg w (hπ (Sum.inr i : N.basis ⊕ M.basis))).trans (extendDeg_gen (F := S) _ _ i)
    have hwc : homD S.toDGModule P n w = 0 := AddMonoidHom.ext fun x => by
      refine apply_congr (homD_mem _ _ hw) (zero_mem _) x fun i _ => ?_
      have he : π.toLinearMap ((cone f).gen (Sum.inr i : N.basis ⊕ M.basis)).val = (S.gen i).val :=
        hπ _
      rw [← he, homD_apply, ← π.map_d]
      exact DFunLike.congr_fun (show homD _ _ n (w.comp π.toLinearMap.toAddMonoidHom) = 0 by
        rw [hwπ]; exact hg'.2) ((cone f).gen (Sum.inr i : N.basis ⊕ M.basis)).val
    refine ⟨homClass ⟨w, hw, hwc⟩, ?_⟩
    rw [homComp_homClass]
    refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
    change w.comp π.toLinearMap.toAddMonoidHom - g.1 ∈ homBoundaries _ _ n
    exact ⟨-h', neg_mem hh', by rw [map_neg, hwπ]; simp [g']⟩

/-- A class into `K` that the projection to the quotient kills comes from `L`. -/
theorem IsCellQuotient.exists_comp_incl {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : IsCellQuotient i q h e) {T : SemifreeModule A} {n : ℤ}
    (z : homHomology T.toDGModule K.toDGModule n) (hz : homComp (add_zero n) (mapClass q) z = 0) :
    ∃ w, homComp (add_zero n) (mapClass i) w = z := by
  induction z using QuotientAddGroup.induction_on with
  | H g =>
    obtain ⟨s, hs, hsd⟩ := (homClass_eq_zero_iff _).1 hz
    let s' := T.extendDeg (V := K.toDGModule) (n + 1) fun t =>
      (Finsupp.mapDomain e (s (T.gen t).val : P.basis →₀ A.carrier) : K.basis →₀ A.carrier)
    have hs' : s' ∈ gradedHom T.toDGModule K.toDGModule (n + 1) :=
      extendDeg_mem _ fun t => hq.section_mem (hs.1 (T.gen_mem t))
    have hqs : ∀ x, q.toLinearMap (s' x) = s x := fun x =>
      apply_congr (f := q.toLinearMap.toAddMonoidHom.comp s')
        (by simpa using comp_mem_gradedHom (toAddMonoidHom_mem_homCycles q).1 hs') hs x fun t _ =>
          (congrArg q.toLinearMap (extendDeg_gen (F := T) _ _ t)).trans (hq.proj_section _)
    let g' : T.toDGModule.carrier →+ K.toDGModule.carrier := g.1 - homD _ _ (n + 1) s'
    have hg' : g' ∈ homCycles T.toDGModule K.toDGModule n :=
      sub_mem g.2 (homBoundaries_le_homCycles n ⟨s', hs', rfl⟩)
    have hqg : ∀ x, q.toLinearMap (g' x) = 0 := fun x => by
      have e₁ : q.toLinearMap (g.1 x) = homD _ _ (n + 1) s x := (DFunLike.congr_fun hsd x).symm
      change q.toLinearMap (g.1 x - homD _ _ (n + 1) s' x) = 0
      rw [map_sub, e₁, homD_apply, homD_apply, map_sub, map_zsmul, q.map_d, hqs, hqs, sub_self]
    choose a ha hag using fun t => hq.exists_eq_incl (hqg (T.gen t).val)
      (hg'.1.1 (T.gen_mem t))
    let w := T.extendDeg (V := L.toDGModule) n a
    have hw : w ∈ gradedHom T.toDGModule L.toDGModule n := extendDeg_mem _ ha
    have hiw : i.toLinearMap.toAddMonoidHom.comp w = g' := AddMonoidHom.ext fun x =>
      apply_congr (f := i.toLinearMap.toAddMonoidHom.comp w)
        (by simpa using comp_mem_gradedHom (toAddMonoidHom_mem_homCycles i).1 hw) hg'.1 x fun t _ =>
          (congrArg i.toLinearMap (extendDeg_gen (F := T) _ _ t)).trans
            ((hq.incl_apply _).trans (hag t))
    have hwc : homD T.toDGModule L.toDGModule n w = 0 := AddMonoidHom.ext fun x => by
      refine hq.incl_injective ?_
      change i.toLinearMap (homD _ _ n w x) = i.toLinearMap 0
      rw [map_zero, homD_apply, map_sub, map_zsmul, i.map_d]
      exact DFunLike.congr_fun (show homD _ _ n (i.toLinearMap.toAddMonoidHom.comp w) = 0 by
        rw [hiw]; exact hg'.2) x
    refine ⟨homClass ⟨w, hw, hwc⟩, ?_⟩
    rw [homComp_homClass]
    refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
    change i.toLinearMap.toAddMonoidHom.comp w - g.1 ∈ homBoundaries _ _ n
    exact ⟨-s', neg_mem hs', by rw [map_neg, hiw]; simp [g']⟩
/-- A module and its shift are identified by cycles of degrees `n` and `-n`. -/
theorem exists_shiftCycles (M : SemifreeModule A) (n : ℤ) :
    ∃ (i : homCycles (M.shift n).toDGModule M.toDGModule (-n))
      (r : homCycles M.toDGModule (M.shift n).toDGModule n),
      (∀ x, r.1 (i.1 x) = x) ∧ ∀ x, i.1 (r.1 x) = x := by
  let S := M.shift n
  let r : M.toDGModule.carrier →+ S.toDGModule.carrier := M.extendDeg n fun i => (S.gen i).val
  let i : S.toDGModule.carrier →+ M.toDGModule.carrier := S.extendDeg (-n) fun j => (M.gen j).val
  have hr : r ∈ gradedHom M.toDGModule S.toDGModule n := extendDeg_mem _ fun j => S.gen_mem j
  have hi : i ∈ gradedHom S.toDGModule M.toDGModule (-n) := extendDeg_mem _ fun j => by
    rw [show S.degree j + -n = M.degree j by simp [S, SemifreeModule.shift]]
    exact M.gen_mem j
  have hrg : ∀ x : M.basis →₀ A.carrier, r x = M.suspend n x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact (map_zero r).trans (map_zero (M.suspend n)).symm
    | add a b ha hb => exact (map_add r a b).trans ((congrArg₂ (· + ·) ha hb).trans
        (map_add (M.suspend n) a b).symm)
    | single j c =>
      refine (extendDeg_single n _ j c).trans (Eq.trans ?_ (M.suspend_single n j c).symm)
      exact smul_single_one _ j
  have hig : ∀ x : M.basis →₀ A.carrier, i x = M.suspend (-n) x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact (map_zero i).trans (map_zero (M.suspend (-n))).symm
    | add a b ha hb => exact (map_add i a b).trans ((congrArg₂ (· + ·) ha hb).trans
        (map_add (M.suspend (-n)) a b).symm)
    | single j c =>
      refine (extendDeg_single (-n) _ j c).trans (Eq.trans ?_ (M.suspend_single (-n) j c).symm)
      exact smul_single_one _ j
  have hsusp : ∀ x : M.basis →₀ A.carrier, M.suspend (-n) x = M.suspend n x := fun x => by
    ext j
    simp [SemifreeModule.suspend, Twist.twistPow, even_neg]
  have hrd : homD M.toDGModule S.toDGModule n r = 0 := AddMonoidHom.ext fun x => by
    rw [homD_apply, AddMonoidHom.zero_apply, sub_eq_zero]
    exact (congrArg S.toDGModule.d (hrg x)).trans ((M.extendD_suspend n x).trans
      (congrArg ((n.negOnePow : ℤ) • ·) (hrg _).symm))
  have hid : homD S.toDGModule M.toDGModule (-n) i = 0 := AddMonoidHom.ext fun x => by
    rw [homD_apply, AddMonoidHom.zero_apply, sub_eq_zero, Int.negOnePow_neg]
    refine (congrArg M.toDGModule.d ((hig x).trans (hsusp x))).trans
      (Eq.trans ?_ (congrArg ((n.negOnePow : ℤ) • ·) ((hig _).trans (hsusp _)).symm))
    have e : extendD A (M.shiftDifferential n) x =
        (n.negOnePow : ℤ) • M.suspend n (extendD A M.differential (M.suspend n x)) := by
      conv_lhs => rw [← M.suspend_suspend n x, extendD_suspend]
    show extendD A M.differential (M.suspend n x) =
      (n.negOnePow : ℤ) • M.suspend n (extendD A (M.shiftDifferential n) x)
    rw [e, map_zsmul, suspend_suspend, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  refine ⟨⟨i, hi, hid⟩, ⟨r, hr, hrd⟩, fun x => ?_, fun x => ?_⟩
  · exact (congrArg r (hig x)).trans ((hrg _).trans
      ((congrArg (M.suspend n) (hsusp x)).trans (M.suspend_suspend n x)))
  · exact (congrArg i (hrg x)).trans ((hig _).trans
      ((hsusp _).trans (M.suspend_suspend n x)))

end SemifreeModule

namespace DG

open SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N : SemifreeModule R.obj}

/-- A shift is supported inside the module. -/
theorem mapSupport_shift_subset [Fact (IsSemifree R)] (n : ℤ) :
    mapSupport (M.shift n) ⊆ mapSupport M := by
  obtain ⟨i, r, hri, -⟩ := exists_shiftCycles M n
  exact mapSupport_subset_of_retract (neg_add_cancel n) (homClass i) (homClass r)
    ((homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri))))

/-- A cone is supported where the source or the target is. -/
theorem mapSupport_cone_subset [Fact (IsSemifree R)] (f : M.toDGModule ⟶ N.toDGModule) :
    mapSupport (cone f) ⊆ mapSupport N ∪ mapSupport M := by
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone f
  exact (mapSupport_subset_union (mapClass (coneIncl f)) (mapClass q) fun _ _ =>
    hq.exists_comp_incl).trans (Set.union_subset_union_right _ (mapSupport_shift_subset 1))

end DG

end DerivedGeometry
