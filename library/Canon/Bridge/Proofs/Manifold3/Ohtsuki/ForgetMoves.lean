import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.BandSlide

/-!
# Forgetting strands after moving and doubling

Forgetting the strand at `i` is carried by a braid `g` to forgetting the strand at `i'` when `g`
takes the passage of `i` to the end to that of `i'`. So forgetting commutes with passing another
strand to the end, with adding straight strands and with doubling the last strand.

## Main definitions

* `Canon.BraidGroup.conjPureHom`: conjugation of pure braids by a braid.
* `Canon.BraidGroup.outerInclusion`: a straight strand added before the last.

## Main results

* `Canon.BraidGroup.forgetStrand_conjPure`, `Canon.BraidGroup.forgetStrand_conjPure_toLast`.
* `Canon.BraidGroup.forgetStrand_pureDoubleLast`.
-/

noncomputable section

namespace Canon.BraidGroup

variable {m n : ℕ}

/-- Conjugation of pure braids by a braid. -/
def conjPureHom (g : BraidGroup n) : pureBraidGroup n →* pureBraidGroup n :=
  haveI : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
  (MulAut.conjNormal g).toMonoidHom

/-- Conjugation of pure braids by `g` is `x ↦ g x g⁻¹`. -/
@[simp]
theorem coe_conjPure (g : BraidGroup n) (x : pureBraidGroup n) :
    (conjPureHom g x : BraidGroup n) = g * x * g⁻¹ := by
  have : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
  exact MulAut.conjNormal_apply g x

/-- The passage from the end to `p` is one crossing after the passage to `p + 1`. -/
theorem fromLast_eq_natGen_mul : ∀ {n p : ℕ}, p < n →
    fromLast n p = natGen (n + 1) p * fromLast n (p + 1)
  | n + 1, p, h => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | h
    · rw [fromLast_succ le_rfl, fromLast_of_le le_rfl, map_one, one_mul, fromLast_of_le le_rfl,
        mul_one]
    · rw [fromLast_succ h.le, fromLast_eq_natGen_mul h, map_mul, fromLast_succ h,
        inclusion_natGen _ (show p < n + 1 - 1 by omega), mul_assoc]

/-- The passage of the strand at `j` to the end moves the crossings after it one step back. -/
theorem natGen_mul_fromLast {a j : ℕ} (hj : j < a) (ha : a < n) :
    natGen (n + 1) a * fromLast n j = fromLast n j * natGen (n + 1) (a - 1) := by
  rw [fromLast_eq_natGen_mul (hj.trans ha)]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | h
  · have hc : Commute (natGen (n + 1) j) (fromLast n (j + 2)) := by
      suffices key : ∀ d k, k + d = n → j + 2 ≤ k → Commute (natGen (n + 1) j) (fromLast n k) from
        key (n - (j + 2)) _ (by omega) le_rfl
      intro d
      induction d with
      | zero => intro k hk _; rw [fromLast_of_le (by omega)]; exact Commute.one_right _
      | succ d ih =>
        intro k hk hjk
        rw [fromLast_eq_natGen_mul (show k < n by omega)]
        exact (commute_natGen (Or.inl hjk)).mul_right (ih (k + 1) (by omega) (by omega))
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [fromLast_eq_natGen_mul (show j + 1 < n from ha), mul_assoc,
      mul_assoc (natGen (n + 1) (j + 1)) (fromLast n (j + 1 + 1)), ← hc.eq, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← natGen_braid (n := n + 1) (i := j) (by omega)]
  · rw [← mul_assoc, (commute_natGen (Or.inr (show j + 2 ≤ a by omega))).eq, mul_assoc,
      natGen_mul_fromLast h ha, ← mul_assoc]
termination_by n - j

/-- The passage of the strand at `j` to the end commutes with the crossings before it. -/
theorem commute_natGen_fromLast {a j : ℕ} (h : a + 2 ≤ j) :
    Commute (natGen (n + 1) a) (fromLast n j) := by
  rcases le_or_gt n j with hj | hj
  · rw [fromLast_of_le hj]; exact Commute.one_right _
  · rw [fromLast_eq_natGen_mul hj]
    exact (commute_natGen (Or.inl h)).mul_right (commute_natGen_fromLast (by omega))
termination_by n - j

/-- Deletion of a strand under conjugation by a braid that carries its passage to the end. -/
theorem deleteStrand_conjPure {g : BraidGroup (n + 1)} {i i' : Fin (n + 1)} {g' : BraidGroup n}
    (h : g * fromLast n i = fromLast n i' * inclusion n.le_succ g')
    (x : pureBraidGroup (n + 1)) :
    deleteStrand i' (conjPureHom g x) = conjPureHom g' (deleteStrand i x) := by
  obtain ⟨u, hu⟩ := exists_pureLoop_mul_deleteLast
    (⟨_, conj_fromLast_mem i x⟩ : pureBraidGroup (n + 1))
  have hk : (fromLast n i)⁻¹ * x * fromLast n i = FreeGroup.lift (lastLoop n) u *
      inclusion n.le_succ (deleteLast n ⟨_, conj_fromLast_mem i x⟩) := by
    refine (congrArg Subtype.val hu).trans ?_
    rw [Subgroup.coe_mul, coe_pureInclusion, coe_pureLoop]
  rw [deleteStrand_apply i rfl (h := ⟨_, conj_fromLast_mem i x⟩), deleteStrand_apply i'
    (h := pureLoop n (loopAction g' u) *
      pureInclusion n (conjPureHom g' (deleteLast n ⟨_, conj_fromLast_mem i x⟩))) ?_]
  · simp
  · rw [Subgroup.coe_mul, coe_pureLoop, inclusion_conj, coe_pureInclusion, coe_conjPure,
      map_mul, map_mul, map_inv, coe_conjPure]
    calc _ = inclusion n.le_succ g' * ((fromLast n i)⁻¹ * x * fromLast n i) *
          (inclusion n.le_succ g')⁻¹ := by
          conv_rhs => rw [hk]
          group
      _ = _ := by
          rw [show inclusion n.le_succ g' = (fromLast n i')⁻¹ * (g * fromLast n i) by
            rw [h]; group]
          group

/-- Forgetting a strand under conjugation by a braid that carries its passage to the end. -/
theorem forgetStrand_conjPure {g : BraidGroup (n + 1)} {i i' : Fin (n + 1)} {g' : BraidGroup n}
    (h : g * fromLast n i = fromLast n i' * inclusion n.le_succ g')
    (x : pureBraidGroup (n + 1)) :
    forgetStrand i' (conjPureHom g x) = conjPureHom g (forgetStrand i x) := by
  refine Subtype.ext ?_
  rw [coe_forgetStrand, deleteStrand_conjPure h, coe_conjPure, coe_conjPure, coe_forgetStrand,
    map_mul, map_mul, map_inv]
  calc _ = fromLast n i' * inclusion n.le_succ g' * inclusion n.le_succ (deleteStrand i x) *
        (fromLast n i' * inclusion n.le_succ g')⁻¹ := by group
    _ = _ := by rw [← h]; group

/-- The passage of the strand at `a` to the end, seen from the passage of another strand. -/
theorem exists_toLast_mul_fromLast_succAbove : ∀ (a : Fin (n + 1)) (j : Fin n),
    ∃ g', toLast n a * fromLast n (a.succAbove j) =
      fromLast n j.castSucc * inclusion n.le_succ g' := fun a j => by
  obtain ⟨a, ha⟩ := a
  induction hd : n - a generalizing a with
  | zero =>
    obtain rfl : a = n := by omega
    exact ⟨1, by rw [toLast_of_le _ le_rfl, show (⟨a, ha⟩ : Fin (a + 1)) = Fin.last a from rfl,
      Fin.succAbove_last]; simp⟩
  | succ d ih =>
    have han : a < n := by omega
    obtain ⟨g', hg⟩ := ih (a + 1) (by omega) (by omega)
    obtain ⟨g'', hg''⟩ : ∃ g'', natGen (n + 1) a * fromLast n ((⟨a,
        ha⟩ : Fin (n + 1)).succAbove j) =
        fromLast n ((⟨a + 1, by omega⟩ : Fin (n + 1)).succAbove j) *
          inclusion n.le_succ g'' := by
      rcases lt_trichotomy (j : ℕ) a with hj | hj | hj
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hj),
          Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega), Fin.val_castSucc]
        exact ⟨natGen n (a - 1), by
          rw [natGen_mul_fromLast hj han, inclusion_natGen _ (show a - 1 < n - 1 by omega)]⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
          Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega), Fin.val_castSucc,
          Fin.val_succ]
        exact ⟨1, by rw [map_one, mul_one, hj, ← fromLast_eq_natGen_mul han]⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), Fin.val_succ]
        exact ⟨natGen n a, by
          rw [(commute_natGen_fromLast (show a + 2 ≤ (j : ℕ) + 1 by omega)).eq,
            inclusion_natGen _ (show a < n - 1 by omega)]⟩
    refine ⟨g' * g'', ?_⟩
    rw [show toLast n a = toLast n (a + 1) * natGen (n + 1) a from toLast_succ n han, mul_assoc,
      hg'', ← mul_assoc, hg, mul_assoc, map_mul]

/-- Forgetting commutes with the passage of another strand to the end. -/
theorem forgetStrand_conjPure_toLast (a : Fin (n + 1)) (j : Fin n) (x : pureBraidGroup (n + 1)) :
    forgetStrand j.castSucc (conjPureHom (toLast n a) x) =
      conjPureHom (toLast n a) (forgetStrand (a.succAbove j) x) := by
  obtain ⟨g', h⟩ := exists_toLast_mul_fromLast_succAbove a j
  exact forgetStrand_conjPure h x

/-- Forgetting the last strand is deleting it and adding it back. -/
theorem forgetStrand_last :
    forgetStrand (Fin.last n) = (pureInclusion n).comp (deleteLast n) := by
  refine MonoidHom.ext fun x => Subtype.ext ?_
  rw [coe_forgetStrand, deleteStrand_apply _ (h := x) (by simp [fromLast_of_le]),
    MonoidHom.comp_apply, coe_pureInclusion]
  simp [fromLast_of_le]

/-- Forgetting a strand kills a loop of the last strand exactly when it is an end of that loop. -/
theorem forgetStrand_pureLoop_of (i : Fin (n + 1)) (k : Fin n) :
    forgetStrand i (pureLoop n (FreeGroup.of k)) =
      if i = Fin.last n ∨ i = k.castSucc then 1 else pureLoop n (FreeGroup.of k) := by
  rw [pureLoop_of_eq_standardBand, forgetStrand_standardBand]
  simp [Fin.ext_iff]

/-- The standard bands are bands. -/
theorem isBand_standardBand : ∀ {n : ℕ} (l : Fin n) (k : Fin (l : ℕ)),
    IsBand (⟨k, k.2.trans l.2⟩ : Fin n) l (standardBand l k)
  | 0, l, _ => l.elim0
  | n + 1, l, k => by
    induction l using Fin.lastCases with
    | last =>
      have h := isBand_pureLoop_of (Fin.cast (Fin.val_last n) k)
      rwa [pureLoop_of_eq_standardBand] at h
    | cast l =>
      have h := (isBand_standardBand l (Fin.cast (by simp) k)).pureInclusion
      rwa [pureInclusion_standardBand] at h

/-- Forgetting commutes with adding a straight strand. -/
theorem forgetStrand_pureInclusion (i : Fin n) (x : pureBraidGroup n) :
    forgetStrand i.castSucc (pureInclusion n x) = pureInclusion n (forgetStrand i x) := by
  refine DFunLike.congr_fun (f := (forgetStrand i.castSucc).comp (pureInclusion n))
    (g := (pureInclusion n).comp (forgetStrand i)) (pureBraidGroup_hom_ext fun l k => ?_) x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, pureInclusion_standardBand,
    forgetStrand_standardBand, forgetStrand_standardBand, apply_ite (pureInclusion n), map_one,
    pureInclusion_standardBand]
  simp

/-- A straight strand added before the last one. -/
def outerInclusion (n : ℕ) : pureBraidGroup (n + 1) →* pureBraidGroup (n + 2) :=
  (conjPureHom (natGen (n + 2) n)).comp (pureInclusion (n + 1))

/-- Adding a straight strand before the last is the inclusion conjugated by the last crossing. -/
theorem coe_outerInclusion (x : pureBraidGroup (n + 1)) :
    (outerInclusion n x : BraidGroup (n + 2)) =
      natGen (n + 2) n * inclusion (n + 1).le_succ x * (natGen (n + 2) n)⁻¹ := by
  rw [outerInclusion, MonoidHom.comp_apply, coe_conjPure, coe_pureInclusion]

/-- A straight strand before the last leaves loops of the last strand in place. -/
theorem outerInclusion_pureLoop (u : FreeGroup (Fin n)) :
    outerInclusion n (pureLoop n u) = pureLoop (n + 1) (FreeGroup.map Fin.castSucc u) := by
  refine Subtype.ext ?_
  rw [coe_outerInclusion, coe_pureLoop, coe_pureLoop, lift_lastLoop_map_castSucc]

/-- Forgetting commutes with adding a straight strand before the last one. -/
theorem forgetStrand_outerInclusion (i : Fin n) (x : pureBraidGroup (n + 1)) :
    forgetStrand i.castSucc.castSucc (outerInclusion n x) =
      outerInclusion n (forgetStrand i.castSucc x) := by
  simp only [outerInclusion, MonoidHom.comp_apply, ← forgetStrand_pureInclusion]
  refine forgetStrand_conjPure (g' := natGen (n + 1) (n - 1)) ?_ _
  rw [Fin.val_castSucc, Fin.val_castSucc,
    natGen_mul_fromLast (show (i : ℕ) < n by omega) n.lt_succ_self,
    inclusion_natGen _ (show n - 1 < n + 1 - 1 by have := i.2; omega)]

/-- Doubling the last strand of a pure braid is doubling it as a braid. -/
theorem coe_pureDoubleLast (x : pureBraidGroup (n + 1)) :
    (pureDoubleLast n x : BraidGroup (n + 2)) = doubleLast n x :=
  rfl

/-- Doubling a straight last strand gives two straight strands. -/
theorem pureDoubleLast_pureInclusion (x : pureBraidGroup n) :
    pureDoubleLast n (pureInclusion n x) = pureInclusion (n + 1) (pureInclusion n x) := by
  refine Subtype.ext ?_
  rw [coe_pureDoubleLast, coe_pureInclusion, coe_pureInclusion, coe_pureInclusion,
    doubleLast_inclusion]

/-- Doubling the last strand turns a loop into the loop of the pair. -/
theorem pureDoubleLast_pureLoop (u : FreeGroup (Fin n)) :
    (pureDoubleLast n (pureLoop n u) : BraidGroup (n + 2)) = pairLoop n u := by
  rw [coe_pureDoubleLast, coe_pureLoop, doubleLast_lift_lastLoop]

/-- A doubled loop around one strand is two loops. -/
theorem pureDoubleLast_pureLoop_of (k : Fin n) :
    pureDoubleLast n (pureLoop n (FreeGroup.of k)) =
      pureInclusion (n + 1) (pureLoop n (FreeGroup.of k)) *
        pureLoop (n + 1) (FreeGroup.of k.castSucc) := by
  refine Subtype.ext ?_
  rw [pureDoubleLast_pureLoop, pairLoop_of, Subgroup.coe_mul, coe_pureInclusion, coe_pureLoop,
    coe_pureLoop, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]

/-- Two homomorphisms of the pure braids that agree on the loops around one strand and on the
braids with the last strand straight are equal. -/
theorem pureBraidGroup_succ_hom_ext {G : Type*} [Group G] {f g : pureBraidGroup (n + 1) →* G}
    (hl : ∀ k, f (pureLoop n (FreeGroup.of k)) = g (pureLoop n (FreeGroup.of k)))
    (hi : ∀ x, f (pureInclusion n x) = g (pureInclusion n x)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨u, b, rfl⟩ := exists_combed x
  rw [map_mul, map_mul, hi, show f (pureLoop n u) = g (pureLoop n u) from
    DFunLike.congr_fun (FreeGroup.ext_hom (f.comp (pureLoop n)) (g.comp (pureLoop n)) hl) u]

/-- Forgetting commutes with doubling the last strand. -/
theorem forgetStrand_pureDoubleLast (i : Fin n) (x : pureBraidGroup (n + 1)) :
    forgetStrand i.castSucc.castSucc (pureDoubleLast n x) =
      pureDoubleLast n (forgetStrand i.castSucc x) := by
  refine DFunLike.congr_fun (f := (forgetStrand i.castSucc.castSucc).comp (pureDoubleLast n))
    (g := (pureDoubleLast n).comp (forgetStrand i.castSucc))
    (pureBraidGroup_succ_hom_ext (fun k => ?_) fun b => ?_) x
  · simp only [MonoidHom.comp_apply, pureDoubleLast_pureLoop_of, map_mul,
      forgetStrand_pureInclusion, forgetStrand_pureLoop_of,
      apply_ite (pureDoubleLast n), apply_ite (pureInclusion (n + 1)), map_one,
      Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]
    split_ifs <;> simp
  · simp only [MonoidHom.comp_apply, pureDoubleLast_pureInclusion, forgetStrand_pureInclusion]

/-- Deleting the second copy undoes doubling. -/
theorem deleteLast_pureDoubleLast (x : pureBraidGroup (n + 1)) :
    deleteLast (n + 1) (pureDoubleLast n x) = x := by
  refine DFunLike.congr_fun (f := (deleteLast (n + 1)).comp (pureDoubleLast n))
    (g := MonoidHom.id _) (pureBraidGroup_succ_hom_ext (fun k => ?_) fun b => ?_) x
  · simp [pureDoubleLast_pureLoop_of]
  · simp [pureDoubleLast_pureInclusion]

/-- Forgetting the first copy of a doubled loop leaves the second. -/
theorem forgetStrand_pureDoubleLast_pureLoop (u : FreeGroup (Fin n)) :
    forgetStrand (Fin.last n).castSucc (pureDoubleLast n (pureLoop n u)) =
      pureLoop (n + 1) (FreeGroup.map Fin.castSucc u) := by
  refine DFunLike.congr_fun (f := ((forgetStrand (Fin.last n).castSucc).comp
      (pureDoubleLast n)).comp (pureLoop n))
    (g := (pureLoop (n + 1)).comp (FreeGroup.map Fin.castSucc))
    (FreeGroup.ext_hom _ _ fun k => ?_) u
  simp only [MonoidHom.comp_apply, pureDoubleLast_pureLoop_of, map_mul, forgetStrand_pureInclusion,
    forgetStrand_pureLoop_of, FreeGroup.map.of]
  simp [(Fin.castSucc_ne_last k).symm]

end Canon.BraidGroup

end
