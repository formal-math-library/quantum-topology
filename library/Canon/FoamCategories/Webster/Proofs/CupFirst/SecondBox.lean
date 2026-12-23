import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxSubmodule
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrontSpan
import Canon.FoamCategories.Webster.Proofs.CupFirst.TailPlaced

/-!
# A cup at the second place below the box of the first two strands

Below the first two red strands with as many black strands between them as the box has, the
bimodule of a cup at the second place is what the box behind the first strand leaves, with the
strands beside it.

## Main definitions

* `FloerLinks.Webster.CupFirst.secondHom`: the box behind all first strands.
* `FloerLinks.Webster.CupFirst.frontSecond`: the arrangements of a box in front of all the
  arrangements that begin with a red strand.
* `FloerLinks.Webster.CupFirst.secondSpan`: what the box with strands beside it gives.

## Main results

* `FloerLinks.Webster.CupFirst.secondClass_mul_mem`: this is all that is below that box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (frame frameKilled placedKilled insertBox)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- A list of strands with one red one. -/
theorem exists_split_of_count_eq_one {J : Type*} {L : List (Option J)}
    (h : L.count none = 1) :
    ∃ pre mid : List J, L = pre.map some ++ none :: mid.map some := by
  induction L with
  | nil => simp at h
  | cons o L ih =>
    rcases o with _ | i
    · refine ⟨[], L.filterMap id, ?_⟩
      have h0 : none ∉ L := List.count_eq_zero.1 (by simpa using h)
      rw [List.map_nil, List.nil_append]
      congr 1
      clear h ih
      induction L with
      | nil => rfl
      | cons o L ih =>
        rcases o with _ | i
        · simp at h0
        · simp only [List.mem_cons, not_or] at h0
          simp only [List.filterMap_cons, id_eq, List.map_cons, List.cons.injEq, true_and]
          exact ih h0.2
    · obtain ⟨pre, mid, rfl⟩ := ih (by simpa using h)
      exact ⟨i :: pre, mid, rfl⟩

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fintype I] [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lam) in
/-- A diagram of the box behind all first strands. -/
def secondHom : Canon.StendhalAlgebra hQ.toOther
    (Stendhal.boxLabels lam (0 : Fin (l + 1)).succ) g →ₗ[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) :=
  (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ).toLinearMap ∘ₗ
    ∑ W : Triple μ l, ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl)).hom hQ.toOther : _ →ₗ[k] _)

variable (C Q w lam) in
/-- The arrangements of a box in front of those that begin with a red strand. -/
def frontSecond : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) :=
  toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
    (∑ W : Triple μ l,
      (frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))).unit hQ.toOther)

variable (C Q D w lam) in
/-- What the box behind the first strand with the strands beside it gives below the box in
front. -/
def secondSpan : Submodule k ((TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
      capRelations C Q D w lam (0 : Fin (l + 1)).succ ν) :=
  Submodule.span k {y | ∃ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)
      (r : Canon.StendhalAlgebra hQ.toOther
        (Stendhal.boxLabels lam (0 : Fin (l + 1)).succ) g), y =
    (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
      secondClass C Q D w succ_zero_val
        (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ)}

omit [Fintype I] in
/-- It is stable from above. -/
theorem smul_mem_secondSpan (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)
    {y} (hy : y ∈ secondSpan C Q D w lam hν hg hQ) :
    (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
      y ∈ secondSpan C Q D w lam hν hg hQ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', r, rfl⟩ := hy
    refine Submodule.subset_span ⟨a * a', r, ?_⟩
    rw [smul_smul]
    exact congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]))
  | zero => rw [smul_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => rw [smul_add]; exact add_mem hy hy'
  | smul c y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ c hy

omit [Fintype I] in
/-- Below one first strand the box behind it is among the spanning classes. -/
theorem secondClass_frame_hom_mul_mem (W : Triple μ l)
    (r : Canon.StendhalAlgebra hQ.toOther
      (Stendhal.boxLabels lam (0 : Fin (l + 1)).succ) g) :
    secondClass C Q D w succ_zero_val (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
          (w := redCons W) rfl)).hom hQ.toOther r) * frontSecond C Q w lam hν hg hQ) ∈
      secondSpan C Q D w lam hν hg hQ := by
  refine Submodule.subset_span
    ⟨TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1, r, ?_⟩
  rw [secondClass_idem succ_zero_val hν hg hQ]
  refine secondClass_congr succ_zero_val fun t => ?_
  have hF : ∀ W', toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
      ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W') rfl)).hom hQ.toOther r) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W') *
        toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
            (w := redCons W') rfl)).hom hQ.toOther r) := fun W' => by
    rw [← tailBelow_unit hν hg hQ W', ← tailBelow_frame_hom hν hg hQ W', ← map_mul,
      ← Canon.Stendhal.Placement.hom_one, ← map_mul, one_mul]
  rw [secondHom, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [← mul_assoc (capIdem C Q w _) (secondUnit C Q w succ_zero_val hν hg hQ _),
    capIdem_mul_secondUnit]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ((Finset.mul_sum _ _ _).trans ?_).symm
    refine (Finset.sum_eq_single W (fun W' _ hne => ?_)
      fun h => absurd (Finset.mem_univ W) h).trans ?_
    · show _ * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ _ = 0
      refine (congrArg (_ * ·) (hF W')).trans ?_
      rw [← mul_assoc, capIdem_mul_secondUnit,
        if_neg fun e => hne ((leadTriple_bijective hν).1 e).symm, zero_mul]
    · rfl
  · rw [zero_mul, hF W, ← mul_assoc, ← mul_assoc, capIdem_mul_secondUnit, if_neg h, zero_mul,
      zero_mul]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement below the box in front is kept by all of them. -/
theorem e_mul_frontSecond (W : Triple μ l) (s : Triple g 2) :
    toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W) 0 s)) *
        frontSecond C Q w lam hν hg hQ =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W) 0 s)) := by
  rw [frontSecond, ← map_mul, Finset.mul_sum]
  refine congrArg _ ((Finset.sum_eq_single W (fun W' _ hne => ?_)
    fun h => absurd (Finset.mem_univ W) h).trans ?_)
  · rw [← Canon.Stendhal.Placement.sum_idem, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [Stendhal.idem_frame]
    refine Canon.StendhalAlgebra.e_mul_of_ne _ _ fun e => hne ?_
    have e' := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) e
    simp only [Stendhal.insertBox_val, List.take_zero, List.nil_append,
      List.drop_zero] at e'
    have h2 := (List.append_inj e' (by rw [s.length_eq, s'.length_eq])).2
    exact (Triple.ext (List.cons.inj h2).2).symm
  · rw [← Stendhal.idem_frame (h := isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))]
    exact Canon.Stendhal.Placement.idem_mul_unit _ _ s

omit [Fintype I] in
/-- One diagram of the box behind a first strand above one arrangement below the box in front. -/
theorem secondClass_frame_hom_mul_e_mem (W W' : Triple μ l) (s : Triple g 2)
    (a : Canon.StendhalAlgebra hQ.toOther
      (Stendhal.boxLabels lam (0 : Fin (l + 1)).succ) g) :
    secondClass C Q D w succ_zero_val (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
          (w := redCons W) rfl)).hom hQ.toOther a *
            Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W') 0 s))) ∈
      secondSpan C Q D w lam hν hg hQ := by
  set π := frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
    (w := redCons W) rfl) with hπ
  conv => arg 2; arg 2; arg 2; arg 1; rw [← mul_one a, ← Canon.StendhalAlgebra.sum_e hQ.toOther,
    Finset.mul_sum, map_sum]
  rw [Finset.sum_mul, map_sum, map_sum]
  refine sum_mem fun z _ => ?_
  by_cases h : insertBox (redCons W) 1 z = insertBox (redCons W') 0 s
  · have he : π.hom hQ.toOther (a * Canon.StendhalAlgebra.e hQ.toOther _ z) =
        π.hom hQ.toOther a * Canon.StendhalAlgebra.e hQ.toOther lam
          (insertBox (redCons W') 0 s) := by
      rw [map_mul, Canon.Stendhal.Placement.hom_e, hπ, Stendhal.idem_frame, h]
    have h2 := secondClass_frame_hom_mul_mem (D := D) hν hg hQ W
      (a * Canon.StendhalAlgebra.e hQ.toOther _ z)
    rw [← hπ, he, map_mul (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ), mul_assoc,
      e_mul_frontSecond, ← map_mul (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ),
      ← he] at h2
    rw [he, mul_assoc, Canon.StendhalAlgebra.e_mul_self, ← he]
    exact h2
  · rw [map_mul (π.hom hQ.toOther), mul_assoc, Canon.Stendhal.Placement.hom_e, hπ,
      Stendhal.idem_frame,
      Canon.StendhalAlgebra.e_mul_of_ne _ _ h, mul_zero, map_zero, map_zero]
    exact zero_mem _

omit [Fintype I] in
/-- What the span in the tail gives behind a first strand. -/
theorem secondClass_tail_mem (W W' : Triple μ l) (s : Triple g 2)
    {S : Triple (μ + g) (l + 2)} (hS : redCons S = insertBox (redCons W') 0 s)
    {x : Canon.StendhalAlgebra hQ.toOther (lam ∘ Fin.succ) (μ + g)}
    (hx : x ∈ frontSpan (Lam := lam ∘ Fin.succ)
      (boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ) W S) :
    secondClass C Q D w succ_zero_val
        (secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
          tailBelow C Q w lam hν hg hQ x) ∈ secondSpan C Q D w lam hν hg hQ := by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, mul_add, map_add]
  refine add_mem ?_ ?_
  · obtain ⟨y', hy', he⟩ := tailBelow_mem_boxKilled hν hg hQ W hx₁
    rw [secondClass_secondUnit_mul, (Submodule.Quotient.mk_eq_zero _).2
      (capTensor_mem_capRelations ?_)]
    · exact zero_mem _
    rw [← he, toBelow_mem_boxKilled_second_iff succ_zero_val hν hg hQ]
    have key : ∀ (W₁ : Triple μ (l + 1)) (h₁ : W₁.IsGap (0 : Fin (l + 1)).succ 1),
        W₁ = redCons W → y' ∈ frameKilled hQ.toOther lam
          (boxRelations C Q D w lam (0 : Fin (l + 1)).succ hg hQ) h₁ := fun W₁ h₁ e => by
      subst e
      exact hy'
    exact key _ _ (toTriple_leadTriple hν W)
  clear hx
  induction hx₂ using Submodule.span_induction with
  | zero => rw [map_zero, mul_zero, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, mul_add, map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul, mul_smul_comm, map_smul]
    exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨a, b, W'', rfl⟩ := hx
    set E := Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther
      ((lam ∘ Fin.succ) ∘ gapSkip (0 : Fin (l + 1)))) W.toSeq
    set E' := Canon.KLR.e (Canon.Stendhal.extParams hQ.toOther
      ((lam ∘ Fin.succ) ∘ gapSkip (0 : Fin (l + 1)))) W''.toSeq
    have hrest : cornerValue hQ.toOther (lam ∘ Fin.succ) (μ + g)
        (boxJoin 0 (lam ∘ Fin.succ) hQ.toOther μ g
          (redUnit hQ.toOther _ g ⊗ₜ (E * b * E'))) = restValue (E * b * E') := by
      refine congrArg (fun y => cornerValue hQ.toOther _ (μ + g)
        (boxJoin 0 (lam ∘ Fin.succ) hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ y))) ?_
      rw [mul_assoc E, ← mul_assoc _ E, Canon.Stendhal.redUnit_mul_toSeq, mul_assoc,
        mul_assoc b, Canon.Stendhal.toSeq_mul_redUnit]
    rw [hrest, frame_hom_mul_restValue W W'' a b, mul_assoc,
      map_mul (tailBelow C Q w lam hν hg hQ), ← secondClass_idem succ_zero_val hν hg hQ]
    refine smul_mem_secondSpan hν hg hQ _ ?_
    obtain ⟨c, hc⟩ := exists_tailBelow_restValue_smul (D := D) hν hg hQ (E * b * E')
    rw [hc]
    refine smul_mem_secondSpan hν hg hQ _ ?_
    rw [map_mul (tailBelow C Q w lam hν hg hQ), tailBelow_frame_hom, tailBelow_e, hS,
      ← map_mul (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ)]
    exact secondClass_frame_hom_mul_e_mem hν hg hQ W'' W' s a

omit [Fintype I] in
/-- A tail above an arrangement of two red strands in front, behind one first strand. -/
theorem secondClass_secondUnit_tail_mem (W W' : Triple μ l) (s : Triple g 2)
    {S : Triple (μ + g) (l + 2)} (hS : redCons S = insertBox (redCons W') 0 s) {pre mid : List I}
    (hS1 : S.1 = pre.map some ++ none :: (mid.map some ++ none :: W'.1))
    (hlen : pre.length + mid.length = Canon.KLR.size g)
    (y : Canon.StendhalAlgebra hQ.toOther (lam ∘ Fin.succ) (μ + g)) :
    secondClass C Q D w succ_zero_val
        (secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
          tailBelow C Q w lam hν hg hQ (y * Canon.StendhalAlgebra.e _ _ S)) ∈
      secondSpan C Q D w lam hν hg hQ := by
  have hmem := secondClass_tail_mem (D := D) hν hg hQ W W' s hS
    (unit_mul_e_mem (Lam := lam ∘ Fin.succ)
      (R := boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ)
      (fun r hr u => mul_mem_boxSubmodule hg hQ hr u)
      (hasBlackEdges_boxRelations hg hQ) W S hS1 hlen y)
  refine Eq.mp (congrArg (· ∈ secondSpan C Q D w lam hν hg hQ) ?_) hmem
  refine secondClass_congr succ_zero_val fun t => ?_
  rw [mul_assoc _ y, map_mul (tailBelow C Q w lam hν hg hQ) _ (y * _), tailBelow_unit]
  simp only [← mul_assoc, capIdem_mul_secondUnit]
  split_ifs with h
  · rw [capIdem_mul_secondUnit, if_pos h]
  · rw [zero_mul]

omit [Fintype I] in
/-- **Below the box in front there is only the box behind with strands beside it.** -/
theorem secondClass_mul_mem
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) :
    secondClass C Q D w succ_zero_val (z * frontSecond C Q w lam hν hg hQ) ∈
      secondSpan C Q D w lam hν hg hQ := by
  obtain ⟨z, rfl⟩ := toBelow_surjective hν hg hQ z
  rw [frontSecond, ← map_mul, Finset.mul_sum, map_sum, map_sum]
  refine sum_mem fun W' _ => ?_
  rw [← Canon.Stendhal.Placement.sum_idem, Finset.mul_sum, map_sum, map_sum]
  refine sum_mem fun s _ => ?_
  rw [Stendhal.idem_frame, map_mul]
  generalize toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ z = z
  have hviol : (insertBox (redCons W') 0 s).IsViolated →
      secondClass C Q D w succ_zero_val (z * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W') 0 s))) ∈
          secondSpan C Q D w lam hν hg hQ := fun hv => by
    rw [(toBelow_eq_zero_iff hν hg hQ).2
      (Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _ hv), mul_zero, map_zero]
    exact zero_mem _
  rcases eq_redCons_or s with ⟨s', rfl⟩ | ⟨i, L, hL⟩
  swap
  · exact hviol ⟨i, L ++ (redCons W').1, by simp [hL]⟩
  rcases eq_redCons_or (insertBox (redCons W') 0 (redCons s')) with ⟨S, hS⟩ | ⟨i, L, hL⟩
  swap
  · exact absurd hL (by simp [redCons])
  have hcount : s'.1.count none = 1 := by
    rw [← Multiset.coe_count, s'.2, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.2 (by simp)]
  obtain ⟨pre, mid, hpm⟩ := exists_split_of_count_eq_one hcount
  have hS1 : S.1 = pre.map some ++ none :: (mid.map some ++ none :: W'.1) := by
    have := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) hS
    simpa [redCons, hpm] using this
  have hlen : pre.length + mid.length = Canon.KLR.size g := by
    have := s'.length_eq
    simp [hpm] at this
    omega
  obtain ⟨y, rfl⟩ := tailBelow_surjective hν hg hQ z
  rw [← hS, ← tailBelow_e, ← map_mul, ← secondClass_sum_secondUnit_mul hν hg hQ,
    ← (leadTriple_bijective (lam := lam) hν).sum_comp]
  refine (congrArg (· ∈ secondSpan C Q D w lam hν hg hQ) ((congrArg (secondClass C Q D w _)
    (Finset.sum_mul _ _ _)).trans (map_sum _ _ _))).mpr (sum_mem fun W _ => ?_)
  exact secondClass_secondUnit_tail_mem hν hg hQ W W' (redCons s') hS hS1 hlen y

end FloerLinks.Webster.CupFirst

end
