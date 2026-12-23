import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBehind
import Canon.FoamCategories.Webster.Proofs.CupFirst.PositionFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.PassLift
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondBox

/-!
# The generators of the box of the first two strands, behind the first strand

Forgetting the first strand and appending the third takes a generator of the box of the first two
red strands to a generator of the box of the second and third. Below the box in front the two
give the same diagram.

## Main definitions

* `FloerLinks.Webster.CupFirst.frontBoxHom`: the box in front of all first strands.
* `FloerLinks.Webster.CupFirst.IsBehindLift`: a diagram behind that lifts one in front.

## Main results

* `FloerLinks.Webster.CupFirst.exists_isBehindLift_e`, `exists_isBehindLift_x`,
  `exists_isBehindLift_tau`: the generators lift.
-/

noncomputable section

universe u v

/-- Out of range a placed dot is zero. -/
theorem Canon.Stendhal.Placement.hom_x_of_not_lt {I : Type u} {m L : ℕ} {lam : Fin m → I → ℕ}
    {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ} (π : Placement lam Λ ν N) {k : Type v} [CommRing k]
    {D : CartanDatum I} (P : KLRParameters D k) {a : ℕ} (h : ¬a < KLR.size ν + m) :
    π.hom P (StendhalAlgebra.x P lam ν a) = 0 := by
  rw [StendhalAlgebra.x, hom_mk, freeHom, FreeAlgebra.lift_ι_apply, gen, insertGen, if_neg h,
    zero_mul]

/-- Out of range a placed crossing is zero. -/
theorem Canon.Stendhal.Placement.hom_tau_of_not_lt {I : Type u} {m L : ℕ} {lam : Fin m → I → ℕ}
    {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ} (π : Placement lam Λ ν N) {k : Type v} [CommRing k]
    {D : CartanDatum I} (P : KLRParameters D k) {a : ℕ} (h : ¬a + 1 < KLR.size ν + m) :
    π.hom P (StendhalAlgebra.tau P lam ν a) = 0 := by
  rw [StendhalAlgebra.tau, hom_mk, freeHom, FreeAlgebra.lift_ι_apply, gen, insertGen, if_neg h,
    zero_mul]

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple Placement redCount)
open FloerLinks.Webster.Stendhal (frame insertBox boxLabels)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- A diagram that a fixed unit absorbs from both sides is fixed with it by an anti-involution. -/
theorem flip_mul_of_absorb {I : Type u} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I}
    {a U : TensorProductAlgebra Q ls ν}
    (ha : TensorProductAlgebra.flip Q ls a = a) (hU : TensorProductAlgebra.flip Q ls U = U)
    (h : U * (a * U) = a * U) :
    TensorProductAlgebra.flip Q ls (a * U) = a * U := by
  conv_lhs => rw [← h]
  rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul, ha, hU, mul_assoc, h]

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lam) in
/-- A diagram of the box in front of all the arrangements that begin with a red strand. -/
def frontBoxHom : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 2))) g →ₗ[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) :=
  (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ).toLinearMap ∘ₗ
    ∑ W : Triple μ l, ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl
      (redCons W))).hom hQ.toOther : _ →ₗ[k] _)

omit [Fact (IsParameterPolynomials C Q)] in
/-- Its unit is the arrangements in front. -/
theorem frontBoxHom_one :
    frontBoxHom C Q w lam hν hg hQ 1 = frontSecond C Q w lam hν hg hQ := by
  rw [frontBoxHom, frontSecond, LinearMap.comp_apply, LinearMap.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun W _ => Placement.hom_one _ _)

omit [Fact (IsParameterPolynomials C Q)] in
/-- Behind the first strands two diagrams multiply. -/
theorem secondHom_mul
    (r r' : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g) :
    secondHom C Q w lam hν hg hQ r * secondHom C Q w lam hν hg hQ r' =
      secondHom C Q w lam hν hg hQ (r * r') := by
  simp only [secondHom, LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    ← map_mul]
  refine congrArg (toBelow C Q w lam _ hν hg hQ) ?_
  show (∑ W : Triple μ l, (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl)).hom hQ.toOther r) * (∑ W : Triple μ l, (frame lam g
      (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl)).hom hQ.toOther r') = ∑ W : Triple μ l, (frame lam g
      (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl)).hom hQ.toOther (r * r')
  refine id ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun W _ => ?_))
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single W (fun W' _ hne => ?_)
    fun h => absurd (Finset.mem_univ W) h).trans ?_)
  · show (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W) rfl)).hom hQ.toOther r *
      (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W') rfl)).hom hQ.toOther r' = 0
    rw [← mul_one r, ← one_mul r', map_mul, map_mul, Placement.hom_one, Placement.hom_one,
      mul_assoc, ← mul_assoc (Placement.unit _ _) (Placement.unit _ _),
      ← Placement.sum_idem, ← Placement.sum_idem, Finset.sum_mul]
    refine (congrArg (_ * ·) (congrArg (· * _) (Finset.sum_eq_zero fun z _ => ?_))).trans
      (by rw [zero_mul, mul_zero])
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun z' _ => ?_
    rw [Stendhal.idem_frame, Stendhal.idem_frame]
    refine Canon.StendhalAlgebra.e_mul_of_ne _ _ fun e => hne ?_
    have e' := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) e
    simp only [Stendhal.insertBox_val, redCons, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.cons.injEq, true_and] at e'
    exact Triple.ext (List.append_inj e' (by simp [z.length_eq, z'.length_eq])).2.symm
  · exact (map_mul _ _ _).symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement in front that begins with a black strand is zero. -/
theorem frontBoxHom_e_black {s : Triple g 2} {i : I} {L : List (Option I)}
    (h : s.1 = some i :: L) :
    frontBoxHom C Q w lam hν hg hQ (Canon.StendhalAlgebra.e hQ.toOther _ s) = 0 := by
  rw [frontBoxHom, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun W _ => (toBelow_eq_zero_iff hν hg hQ).2 ?_
  show _ ∈ Stendhal.violatedPart hQ.toOther lam
  show (frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))).hom hQ.toOther
    (Canon.StendhalAlgebra.e hQ.toOther _ s) ∈ _
  rw [Placement.hom_e, Stendhal.idem_frame]
  exact Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _
    ⟨i, L ++ (redCons W).1, by simp [h]⟩

omit [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement in front that begins with a red strand is one behind. -/
theorem secondHom_e_place (s : Triple g 1) :
    secondHom C Q w lam hν hg hQ (Canon.StendhalAlgebra.e hQ.toOther _
        ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).place ⟨⟩ s)) =
      frontBoxHom C Q w lam hν hg hQ (Canon.StendhalAlgebra.e hQ.toOther _ (redCons s)) := by
  rw [secondHom, frontBoxHom, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun W _ => ?_)
  refine ((Placement.hom_e _ _ _).trans (Stendhal.idem_frame ..)).trans
    (Eq.trans ?_ ((Placement.hom_e _ _ _).trans (Stendhal.idem_frame ..)).symm)
  refine congrArg _ (Triple.ext ?_)
  show [none] ++ (s.1 ++ [none]) ++ W.1 = [] ++ (none :: s.1) ++ (none :: W.1)
  simp

omit [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front, as arrangements behind. -/
theorem secondHom_lastUnit :
    secondHom C Q w lam hν hg hQ
        ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).unit hQ.toOther) =
      frontSecond C Q w lam hν hg hQ := by
  rw [← frontBoxHom_one hν hg hQ, ← Placement.sum_idem, map_sum,
    ← Canon.StendhalAlgebra.sum_e hQ.toOther, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
    (Fintype.sum_of_injective redCons (fun a b e => ?_) _ _ (fun s hs => ?_) fun _ => rfl)
  · refine (congrArg _ (Finset.sum_eq_single_of_mem (PUnit.unit : (Placement.lastRed g
      (boxLabels lam (0 : Fin (l + 1)).succ)).Context) (Finset.mem_univ _)
      fun _ _ h => absurd rfl h)).trans ?_
    exact secondHom_e_place hν hg hQ s
  · exact Triple.ext (List.cons.inj (congrArg Triple.val e)).2
  · rcases eq_redCons_or s with ⟨s', rfl⟩ | ⟨i, L, hL⟩
    · exact absurd ⟨s', rfl⟩ hs
    · exact frontBoxHom_e_black hν hg hQ hL

omit [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front are idempotent. -/
theorem frontSecond_mul_self :
    frontSecond C Q w lam hν hg hQ * frontSecond C Q w lam hν hg hQ =
      frontSecond C Q w lam hν hg hQ := by
  conv_lhs => arg 1; rw [frontSecond, map_sum]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [frontSecond, map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← Placement.sum_idem, map_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [Stendhal.idem_frame, ← map_sum]
  exact e_mul_frontSecond hν hg hQ W s

variable (C Q D w lam) in
/-- A diagram behind that forgetting and appending give from one in front, fixed by the
reflection, with the same value below the box in front. -/
def IsBehindLift (hc : content C w (lam (0 : Fin (l + 1)).succ.castSucc) =
      content C w (lam (0 : Fin (l + 2)).castSucc))
    (v : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 2))) g)
    (v' : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g) : Prop :=
  dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
      (lam (0 : Fin (l + 1)).succ.succ) hc
      ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) =
    (TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v') ∧
  TensorProductAlgebra.flip Q _ ((TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v')) =
    (TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v') ∧
  secondHom C Q w lam hν hg hQ v' * frontSecond C Q w lam hν hg hQ =
    frontBoxHom C Q w lam hν hg hQ v

omit [Fact (IsParameterPolynomials C Q)] in
/-- The label after the first of the box in front is the first of the box behind. -/
theorem boxLabels_comp_succ (lam : Fin (l + 3) → I → ℕ) :
    boxLabels lam (0 : Fin (l + 2)) ∘ Fin.succ =
      Fin.init (boxLabels lam (0 : Fin (l + 1)).succ) :=
  funext fun m => by fin_cases m; rfl

variable (hc : content C w (lam (0 : Fin (l + 1)).succ.castSucc) =
    content C w (lam (0 : Fin (l + 2)).castSucc))

include hg in
/-- Forgetting and appending on a diagram of words. -/
theorem dropAppend_ofStendhal
    (v : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 2))) g) :
    dropAppend C Q w (lam (0 : Fin (l + 2)).castSucc) (lam (0 : Fin (l + 1)).succ.castSucc)
        (lam (0 : Fin (l + 1)).succ.succ) hc
        ((TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) =
      (TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.appendRed hQ.toOther g
          (boxLabels lam (0 : Fin (l + 1)).succ)
          (castLabels (boxLabels_comp_succ lam) g
            (dropFirstRed hQ.toOther (boxLabels lam (0 : Fin (l + 2))) g
              (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)))) := by
  obtain rfl : g = Multiset.toFinsupp (content C w (lam (0 : Fin (l + 2)).castSucc)) := by
    rw [← hc, ← Finsupp.toMultiset_toFinsupp g, hg]
  refine congrArg (TensorProductAlgebra.otherEquiv hQ _ hg).symm
    (congrArg (Canon.TensorProductAlgebra.appendRed hQ.toOther _ _)
      (congrArg (castLabels (succ_eq_init _ _ _) _)
        (congrArg (dropFirstRed hQ.toOther _ _) ?_)))
  exact (TensorProductAlgebra.otherEquiv hQ _ (hg.trans hc)).apply_symm_apply _

omit [Fact (IsParameterPolynomials C Q)] in
/-- The placed diagrams are fixed by the reflection when their generators are. -/
theorem flip_lastRed {a : Canon.StendhalAlgebra hQ.toOther
      (Fin.init (boxLabels lam (0 : Fin (l + 1)).succ)) g}
    {a' : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g}
    (ha : (Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).hom hQ.toOther a =
      a' * (Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).unit hQ.toOther)
    (ha' : TensorProductAlgebra.flip Q _ ((TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ a')) =
      (TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ a')) :
    TensorProductAlgebra.flip Q _ ((TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _
          ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).hom hQ.toOther a))) =
      (TensorProductAlgebra.otherEquiv hQ _ hg).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _
          ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).hom hQ.toOther a)) := by
  set π := Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)
  rw [ha, map_mul, map_mul]
  refine flip_mul_of_absorb ha' ?_ ?_
  · rw [← Placement.sum_idem, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Placement.idem, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e,
      TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← ha, ← π.hom_one, ← map_mul, one_mul]

/-- An arrangement that begins with a red strand lifts. -/
theorem exists_isBehindLift_e (W : Triple g 2) :
    ∃ v', IsBehindLift C Q w lam hν hg hQ hc (Canon.StendhalAlgebra.e hQ.toOther _ W) v' := by
  rcases eq_redCons_or W with ⟨s, rfl⟩ | ⟨i, L, hL⟩
  · refine ⟨Canon.StendhalAlgebra.e hQ.toOther _
      ((Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).place ⟨⟩ s), ?_, ?_, ?_⟩
    · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.e, dropFirstRed_mk, dropGen_redCons,
        Canon.TensorProductAlgebra.e, Canon.StendhalAlgebra.e, castLabels_ofStendhal,
        ← Canon.StendhalAlgebra.e, ← Canon.TensorProductAlgebra.e,
        Canon.TensorProductAlgebra.appendRed_e]
      rfl
    · rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e,
        TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]
    · rw [secondHom_e_place, ← mul_one (Canon.StendhalAlgebra.e hQ.toOther _ (redCons s)),
        frontBoxHom, LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
        map_sum]
      refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun W _ => ?_)
      show toBelow C Q w lam _ hν hg hQ (Placement.hom _ _ (_ * 1)) * _ = _
      rw [mul_one, Placement.hom_e, Stendhal.idem_frame]
      refine (e_mul_frontSecond hν hg hQ W (redCons s)).trans ?_
      show _ = toBelow C Q w lam _ hν hg hQ (Placement.hom _ _ _)
      rw [Placement.hom_e, Stendhal.idem_frame]
  · refine ⟨0, ?_, by simp only [map_zero], ?_⟩
    · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.e, dropFirstRed_mk,
        dropGen_eq_zero hL]
      simp only [map_zero]
    · rw [map_zero, zero_mul, frontBoxHom_e_black hν hg hQ hL]

omit [Fact (IsParameterPolynomials C Q)] in
/-- Nothing moves on the first strand below the box in front. -/
theorem toBelow_x_tau_zero_mul_frontSecond :
    toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          (Canon.StendhalAlgebra.x hQ.toOther lam (μ + g) 0) *
        frontSecond C Q w lam hν hg hQ = 0 ∧
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          (Canon.StendhalAlgebra.tau hQ.toOther lam (μ + g) 0) *
        frontSecond C Q w lam hν hg hQ = 0 := by
  have key : ∀ b : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ),
      (∀ (W : Triple μ l) (s : Triple g 1), b * TensorProductAlgebra.idem Q lam
          ((tripleEquiv (toMultiset_add_capContent C w lam _ hν hg)).symm
            (insertBox (redCons W) 1 ((Placement.lastRed g
              (boxLabels lam (0 : Fin (l + 1)).succ)).place ⟨⟩ s))) = 0) →
      b * frontSecond C Q w lam hν hg hQ = 0 := fun b h => by
    rw [← secondHom_lastUnit, secondHom, LinearMap.comp_apply, LinearMap.sum_apply,
      AlgHom.toLinearMap_apply, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun W _ => ?_)
    show _ * toBelow C Q w lam _ hν hg hQ (Placement.hom _ _ _) = 0
    rw [← Placement.sum_idem, map_sum, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
    rw [Placement.idem, map_sum, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun c _ => ?_)
    rw [Placement.hom_e, Stendhal.idem_frame, toBelow_apply,
      StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem]
    exact h W s
  refine ⟨key _ fun W s => ?_, key _ fun W s => ?_⟩
  · rw [toBelow_apply, StendhalAlgebra.ofOther_x]
    show dotPos Q lam 0 * _ = 0
    rw [dotPos_mul_idem, StendhalAlgebra.xAt_eq_zero_of_red Q _
      (by rw [word_tripleEquiv_symm]; rfl), map_zero]
  · rw [toBelow_apply, StendhalAlgebra.ofOther_tau]
    show crossPos Q lam 0 * _ = 0
    rcases hs : s.1 with _ | ⟨_ | i, L⟩
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_red Q _
        (by rw [word_tripleEquiv_symm]; rfl)
        (by
          rw [word_tripleEquiv_symm]
          show ([none] ++ (s.1 ++ [none]) ++ W.1)[1]? = _
          rw [hs]; rfl), map_zero]
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_red Q _
        (by rw [word_tripleEquiv_symm]; rfl)
        (by
          rw [word_tripleEquiv_symm]
          show ([none] ++ (s.1 ++ [none]) ++ W.1)[1]? = _
          rw [hs]; rfl), map_zero]
    · rw [← idem_swapPos_mul_crossPos, TensorProductAlgebra.idem_eq_zero_of_isViolated, zero_mul]
      refine (isViolated_iff_word _).2 ⟨i, ?_⟩
      rw [word_swapPos, word_tripleEquiv_symm]
      show (Canon.KLR.swapAt ([none] ++ (s.1 ++ [none]) ++ W.1) 0)[0]? = _
      rw [hs]
      rfl

omit [Fact (IsParameterPolynomials C Q)] in
/-- A placed diagram behind, moved by the length of the first strand. -/
theorem secondHom_shift_lastUnit
    {a : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g}
    {b : Canon.StendhalAlgebra hQ.toOther lam (μ + g)}
    (h : ∀ W : Triple μ l, (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W) rfl)).hom hQ.toOther a =
      b * (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W) rfl)).unit hQ.toOther) :
    secondHom C Q w lam hν hg hQ
        (a * (Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)).unit hQ.toOther) *
        frontSecond C Q w lam hν hg hQ =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ b *
        frontSecond C Q w lam hν hg hQ := by
  have ha : secondHom C Q w lam hν hg hQ a =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ b *
        secondHom C Q w lam hν hg hQ 1 := by
    simp only [secondHom, LinearMap.comp_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
      ← map_mul]
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun W _ =>
      (h W).trans (congrArg (b * ·) (Placement.hom_one _ _).symm))
  rw [← secondHom_mul hν hg hQ, ha, mul_assoc (toBelow C Q w lam _ hν hg hQ b),
    secondHom_mul hν hg hQ, one_mul, secondHom_lastUnit hν hg hQ, mul_assoc,
    frontSecond_mul_self hν hg hQ]

omit [Fact (IsParameterPolynomials C Q)] in
/-- A placed diagram in front. -/
theorem frontBoxHom_eq_mul
    {v : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 2))) g}
    {b : Canon.StendhalAlgebra hQ.toOther lam (μ + g)}
    (h : ∀ W : Triple μ l, (frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl
        (redCons W))).hom hQ.toOther v =
      b * (frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl
        (redCons W))).unit hQ.toOther) :
    frontBoxHom C Q w lam hν hg hQ v =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ b *
        frontSecond C Q w lam hν hg hQ := by
  rw [frontBoxHom, frontSecond, LinearMap.comp_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, ← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun W _ => h W)

/-- A dot lifts. -/
theorem exists_isBehindLift_x (p : ℕ) :
    ∃ v', IsBehindLift C Q w lam hν hg hQ hc
      (Canon.StendhalAlgebra.x hQ.toOther _ g p) v' := by
  rcases p with _ | p
  · refine ⟨0, ?_, by simp only [map_zero], ?_⟩
    · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.x, dropFirstRed_mk]
      show _ = _
      simp only [dropGen, map_zero]
    · rw [map_zero, zero_mul, frontBoxHom_eq_mul hν hg hQ (v := Canon.StendhalAlgebra.x _ _ g 0)
        (b := Canon.StendhalAlgebra.x _ lam (μ + g) (0 + 0))
        fun W => Placement.hom_x _ _ (show 0 < Canon.KLR.size g + 2 by omega)]
      exact (toBelow_x_tau_zero_mul_frontSecond hν hg hQ).1.symm
  set π := Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)
  refine ⟨π.hom hQ.toOther (Canon.StendhalAlgebra.x hQ.toOther _ g p), ?_, ?_, ?_⟩
  · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.x, dropFirstRed_mk]
    show (TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.appendRed _ g _ (castLabels _ g
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ (Canon.StendhalAlgebra.x _ _ g p)))) = _
    rw [Canon.StendhalAlgebra.x, castLabels_ofStendhal, Canon.TensorProductAlgebra.appendRed,
      Placement.quotientHom_ofStendhal]
    rfl
  · by_cases h : p < Canon.KLR.size g + 1
    · refine flip_lastRed hg hQ (Placement.hom_x _ _ h) ?_
      rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_x]
      exact flip_dotPos _
    · rw [Placement.hom_x_of_not_lt _ _ h]
      simp only [map_zero]
  · by_cases h : p < Canon.KLR.size g + 1
    · rw [Placement.hom_x _ _ h,
        frontBoxHom_eq_mul hν hg hQ (v := Canon.StendhalAlgebra.x _ _ g (p + 1))
          (b := Canon.StendhalAlgebra.x _ lam (μ + g) (0 + (p + 1)))
          fun W => Placement.hom_x _ _ (show p + 1 < Canon.KLR.size g + 2 by omega)]
      refine (secondHom_shift_lastUnit hν hg hQ (a := Canon.StendhalAlgebra.x _ _ g (0 + p))
          (b := Canon.StendhalAlgebra.x _ lam (μ + g) (1 + (0 + p)))
          (fun W => Placement.hom_x _ _
            (show 0 + p < Canon.KLR.size g + 2 by omega))).trans ?_
      exact congrArg (fun n => toBelow C Q w lam _ hν hg hQ
        (Canon.StendhalAlgebra.x _ lam (μ + g) n) * _) (by
          show 1 + (0 + p) = 0 + (p + 1)
          omega)
    · rw [Placement.hom_x_of_not_lt _ _ h, map_zero, zero_mul, frontBoxHom, LinearMap.comp_apply,
        LinearMap.sum_apply]
      refine ((congrArg _ (Finset.sum_eq_zero fun W _ => ?_)).trans (map_zero _)).symm
      exact Placement.hom_x_of_not_lt _ _ (show ¬p + 1 < Canon.KLR.size g + 2 by omega)

/-- A crossing lifts. -/
theorem exists_isBehindLift_tau (p : ℕ) :
    ∃ v', IsBehindLift C Q w lam hν hg hQ hc
      (Canon.StendhalAlgebra.tau hQ.toOther _ g p) v' := by
  rcases p with _ | p
  · refine ⟨0, ?_, by simp only [map_zero], ?_⟩
    · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.tau, dropFirstRed_mk]
      show _ = _
      simp only [dropGen, map_zero]
    · rw [map_zero, zero_mul, frontBoxHom_eq_mul hν hg hQ (v := Canon.StendhalAlgebra.tau _ _ g 0)
        (b := Canon.StendhalAlgebra.tau _ lam (μ + g) (0 + 0))
        fun W => Placement.hom_tau _ _ (show 0 + 1 < Canon.KLR.size g + 2 by omega)]
      exact (toBelow_x_tau_zero_mul_frontSecond hν hg hQ).2.symm
  set π := Placement.lastRed g (boxLabels lam (0 : Fin (l + 1)).succ)
  refine ⟨π.hom hQ.toOther (Canon.StendhalAlgebra.tau hQ.toOther _ g p), ?_, ?_, ?_⟩
  · rw [dropAppend_ofStendhal hg hQ hc, Canon.StendhalAlgebra.tau, dropFirstRed_mk]
    show (TensorProductAlgebra.otherEquiv hQ _ hg).symm
      (Canon.TensorProductAlgebra.appendRed _ g _ (castLabels _ g
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ (Canon.StendhalAlgebra.tau _ _ g p)))) = _
    rw [Canon.StendhalAlgebra.tau, castLabels_ofStendhal, Canon.TensorProductAlgebra.appendRed,
      Placement.quotientHom_ofStendhal]
    rfl
  · by_cases h : p + 1 < Canon.KLR.size g + 1
    · refine flip_lastRed hg hQ (Placement.hom_tau _ _ h) ?_
      rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_tau]
      exact flip_crossPos _
    · rw [Placement.hom_tau_of_not_lt _ _ h]
      simp only [map_zero]
  · by_cases h : p + 1 < Canon.KLR.size g + 1
    · rw [Placement.hom_tau _ _ h,
        frontBoxHom_eq_mul hν hg hQ (v := Canon.StendhalAlgebra.tau _ _ g (p + 1))
          (b := Canon.StendhalAlgebra.tau _ lam (μ + g) (0 + (p + 1)))
          fun W => Placement.hom_tau _ _ (show p + 1 + 1 < Canon.KLR.size g + 2 by omega)]
      refine (secondHom_shift_lastUnit hν hg hQ (a := Canon.StendhalAlgebra.tau _ _ g (0 + p))
          (b := Canon.StendhalAlgebra.tau _ lam (μ + g) (1 + (0 + p)))
          (fun W => Placement.hom_tau _ _
            (show 0 + p + 1 < Canon.KLR.size g + 2 by omega))).trans ?_
      exact congrArg (fun n => toBelow C Q w lam _ hν hg hQ
        (Canon.StendhalAlgebra.tau _ lam (μ + g) n) * _) (by
          show 1 + (0 + p) = 0 + (p + 1)
          omega)
    · rw [Placement.hom_tau_of_not_lt _ _ h, map_zero, zero_mul, frontBoxHom,
        LinearMap.comp_apply, LinearMap.sum_apply]
      refine ((congrArg _ (Finset.sum_eq_zero fun W _ => ?_)).trans (map_zero _)).symm
      exact Placement.hom_tau_of_not_lt _ _ (show ¬p + 1 + 1 < Canon.KLR.size g + 2 by omega)

end FloerLinks.Webster.CupFirst

end
