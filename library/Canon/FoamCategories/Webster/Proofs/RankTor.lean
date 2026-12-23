/-
Vanishing of Tor below the rank of the last red strand.
-/
import Canon.Bridge.Proofs.Stendhal.RestrictionProjective
import Canon.FoamCategories.Webster.Proofs.StandardLayerBases
import Canon.Lemmas.FloerLinks.Webster.TorBelowInduced
import Canon.Lemmas.KLR.StrandAdditionFlip
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandCases

/-!
# Tor below the rank of the last red strand

Rank the triples of `T^λ` by the number of black strands right of the last red strand. A diagram
that ends in a black strand of label `i` and starts at a triple of rank less than `r` passes
through the triples with that strand added of inner rank less than `r`, so the induction along
the strand carries the quotient by the ideal of ranks `< r` to a module killed by that ideal. A
right module killed by the idempotents of positive rank therefore has `Tor_p = 0`, for `p < r`,
with every left module killed by the ideal of ranks `< r` (compare Webster, Corollary 7.10).

## Main results

* `FloerLinks.Webster.idem_mul_mul_addRight_mem`: the spanning of the diagrams that end in a
  black strand.
* `FloerLinks.Webster.projective_inducedBimodule_addRight`: their bimodule is projective on
  the right.
* `FloerLinks.Webster.torVanishesBelow_of_rankIdeal`: the vanishing.
* `FloerLinks.Webster.concentrated_of_rankIdeal_top`: concentration in the top degree.
-/

noncomputable section

universe u v

open MulOpposite KLR KLR.TensorProductAlgebra

namespace FloerLinks.Webster

section Other

open Canon Canon.Stendhal

variable {I : Type u}

/-- Leaving out a letter does not lengthen the tail of black letters. -/
theorem tailLength_erase_le {J : Type u} (A B : List (Option J)) (j : J) :
    tailLength (A ++ B) ≤ tailLength (A ++ some j :: B) := by
  simp only [tailLength, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  induction B.reverse with
  | nil => simp
  | cons b L ih =>
    cases h : b.isSome
    · simp [h]
    · simp [h, ih]

/-- A black strand added at the right end, as a placement that adds the last strand. -/
def addsLastBlack {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (j : I) :
    AddsLastStrand (Placement.lastBlack ν lam j) (some j) where
  context := PUnit.unit
  eq_context _ := rfl
  offset := rfl
  post := rfl
  size_eq := by simp [KLR.size, map_add]; omega
  exists_place z l hz := by
    refine ⟨⟨l, ?_⟩, Triple.ext hz.symm⟩
    have h2 := z.2
    rw [hz, map_add, Multiset.map_add, ← Multiset.coe_add, Finsupp.toMultiset_single,
      one_nsmul, Multiset.map_singleton] at h2
    refine add_right_cancel (b := ({some j} : Multiset (Option I))) ?_
    rw [← Multiset.coe_singleton, h2, Multiset.coe_singleton]
    abel_nf

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) {μ : I →₀ ℕ} (j : I)

/-- A diagram from `z` that ends in the added strand is a combination of diagrams through triples
with no longer tail. -/
theorem addStrand_mul_mul_e_mem (z : Triple (μ + Finsupp.single j 1) ℓ)
    (y : Canon.TensorProductAlgebra P lam (μ + Finsupp.single j 1)) :
    Canon.TensorProductAlgebra.addStrand μ P lam j 1 * y * Canon.TensorProductAlgebra.e P lam z ∈
      AddSubgroup.closure {t | ∃ (u : Triple μ ℓ) (b : Canon.TensorProductAlgebra P lam μ)
        (a : Canon.TensorProductAlgebra P lam (μ + Finsupp.single j 1)),
          tailLength u.1 ≤ tailLength z.1 ∧
          Canon.TensorProductAlgebra.addStrand μ P lam j
            (b * Canon.TensorProductAlgebra.e P lam u) * a = t} := by
  classical
  let π := Placement.lastBlack μ lam j
  let h := addsLastBlack lam μ j
  have hq : ∀ b, π.quotientHom P h.isViolated_place b =
      Canon.TensorProductAlgebra.addStrand μ P lam j b := fun b => by
    obtain ⟨r, rfl⟩ := Canon.TensorProductAlgebra.ofStendhal_surjective P lam b
    rw [π.quotientHom_ofStendhal P, Canon.TensorProductAlgebra.addStrand_ofStendhal]
  have hunit : Canon.TensorProductAlgebra.ofStendhal P lam _ (π.unit P) =
      Canon.TensorProductAlgebra.addStrand μ P lam j 1 := by
    rw [← π.hom_one P, ← Canon.TensorProductAlgebra.addStrand_ofStendhal, map_one]
  have hee : ∀ w, Canon.TensorProductAlgebra.e P lam w * Canon.TensorProductAlgebra.e P lam w =
      Canon.TensorProductAlgebra.e P lam (ν := μ + Finsupp.single j 1) w := fun w => by
    simp only [Canon.TensorProductAlgebra.e, ← map_mul, Canon.StendhalAlgebra.e_mul_self]
  have h11 : Canon.TensorProductAlgebra.addStrand μ P lam j 1 *
      Canon.TensorProductAlgebra.addStrand μ P lam j 1 =
        Canon.TensorProductAlgebra.addStrand μ P lam j 1 := by rw [← map_mul, mul_one]
  obtain ⟨G, hG, -, he⟩ := h.exists_evalT_eq (P := P) z
    (Canon.TensorProductAlgebra.addStrand μ P lam j 1 * y * Canon.TensorProductAlgebra.e P lam z)
    (by
      rw [hunit, ← mul_assoc, ← mul_assoc, h11, mul_assoc _ (Canon.TensorProductAlgebra.e P lam z),
        hee])
  rw [← he]
  clear he
  rw [← Finsupp.sum_single G, map_finsuppSum]
  refine sum_mem fun c _ => ?_
  show h.evalT P z (Finsupp.single c (G c)) ∈ _
  rw [h.evalT_single]
  refine sum_mem fun d _ => AddSubgroup.subset_closure ?_
  obtain ⟨A, B, hz, -, -, hin, -⟩ := h.exists_split z d
  refine ⟨h.inner z d, G c d, _, ?_, congrArg (· * _) ((congrArg _ (hG c d)).trans (hq _).symm)⟩
  rw [hin, hz]
  exact tailLength_erase_le A B j

end Other

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ)

include hQ in
/-- A diagram from a triple `w` that ends in a black strand added on the right is a combination
of diagrams through added triples of rank at most that of `w`. -/
theorem idem_mul_mul_addRight_mem {ν : Multiset I} (i : I)
    (w : StendhalTriple lam (ν + {i})) (y : TensorProductAlgebra Q lam (ν + {i})) :
    idem Q lam w * y * addRight Q lam i 1 ∈ AddSubgroup.closure {t | ∃ (u : StendhalTriple lam ν)
      (b : TensorProductAlgebra Q lam ν) (a : TensorProductAlgebra Q lam (ν + {i})),
        lastBlockCount lam u ≤ lastBlockCount lam w ∧
        a * addRight Q lam i (idem Q lam u * b) = t} := by
  classical
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  let hν' := StendhalTriple.toMultiset_add_single hν i
  let E := otherEquiv hQ.out lam hν
  let E' := otherEquiv hQ.out lam hν'
  have key := addStrand_mul_mul_e_mem hQ.out.toOther lam i (w.toTriple hν')
    (E' (TensorProductAlgebra.flip Q lam y))
  have hback : addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w ∈
      AddSubgroup.closure {t | ∃ (u : StendhalTriple lam ν) (b : TensorProductAlgebra Q lam ν)
        (a : TensorProductAlgebra Q lam (ν + {i})),
          lastBlockCount lam u ≤ lastBlockCount lam w ∧
          addRight Q lam i (b * idem Q lam u) * a = t} := by
    have he : E' (addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w) =
        Canon.TensorProductAlgebra.addStrand _ hQ.out.toOther lam i 1 *
          E' (TensorProductAlgebra.flip Q lam y) *
            Canon.TensorProductAlgebra.e hQ.out.toOther lam (w.toTriple hν') := by
      rw [map_mul, map_mul, otherEquiv_idem, ← otherEquiv_addStrand_symm Q lam hν i, map_one]
    rw [← he] at key
    rw [← E'.symm_apply_apply
      (addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w)]
    generalize E' (addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w) = x
      at key ⊢
    induction key using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | neg p _ hp => rw [map_neg]; exact neg_mem hp
    | mem p hp =>
      obtain ⟨u, b, a, hu, rfl⟩ := hp
      refine AddSubgroup.subset_closure ⟨(StendhalTriple.tripleEquiv hν).symm u, E.symm b,
        E'.symm a, ?_, ?_⟩
      · rw [← tailLength_word, ← tailLength_word, StendhalTriple.word_tripleEquiv_symm]
        exact hu
      · apply E'.injective
        rw [E'.apply_symm_apply, map_mul, E'.apply_symm_apply, ← otherEquiv_addStrand_symm Q lam hν i,
          map_mul, otherEquiv_idem, E.apply_symm_apply, ← StendhalTriple.tripleEquiv_apply hν,
          Equiv.apply_symm_apply]
  have hf : TensorProductAlgebra.flip Q lam
      (addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w) =
        idem Q lam w * y * addRight Q lam i 1 := by
    show TensorProductAlgebra.flip Q lam (addStrand Q lam ν i 1 * _ * _) = _
    rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip, TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_addStrand_one, mul_assoc]
    rfl
  rw [← hf]
  clear hf key
  generalize addRight Q lam i 1 * TensorProductAlgebra.flip Q lam y * idem Q lam w = x at hback ⊢
  induction hback using AddSubgroup.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | neg p _ hp => rw [map_neg]; exact neg_mem hp
  | mem p hp =>
    obtain ⟨u, b, a, hu, rfl⟩ := hp
    refine AddSubgroup.subset_closure
      ⟨u, TensorProductAlgebra.flip Q lam b, TensorProductAlgebra.flip Q lam a, hu, ?_⟩
    show _ = TensorProductAlgebra.flip Q lam (addStrand Q lam ν i (b * idem Q lam u) * a)
    rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_addStrand, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_idem]
    rfl

include hQ in
/-- The diagrams that end in an added black strand form a projective right module over the
smaller algebra. -/
theorem projective_inducedBimodule_addRight [DecidableEq I] (ν : Multiset I) (i : I) :
    Module.Projective (TensorProductAlgebra Q lam ν)ᵐᵒᵖ (inducedBimodule (addRight (ν := ν) Q lam i)) := by
  have := (isFGProjective_restrict_regular (C := C) Q lam ν i).2
  let σ : TensorProductAlgebra Q lam ν →+* (TensorProductAlgebra Q lam ν)ᵐᵒᵖ :=
    (flipRingEquiv Q lam).toRingHom
  let τ : (TensorProductAlgebra Q lam ν)ᵐᵒᵖ →+* TensorProductAlgebra Q lam ν :=
    (flipRingEquiv Q lam).symm.toRingHom
  have : RingHomInvPair σ τ := RingHomInvPair.of_ringEquiv (flipRingEquiv Q lam)
  have : RingHomInvPair τ σ := RingHomInvPair.symm _ _
  let R := (GradedModuleCatB.restrict (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
    (ℬ := grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i})) (addRight (ν := ν) Q lam i)
    fun _ _ h => addStrand_mem_grading Q lam i C.pairing (fun i => (C.d i : ℤ)) h).obj
      (GradedModuleCatB.regular (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i})))
  have hone : TensorProductAlgebra.flip Q lam (addRight (ν := ν) Q lam i 1) =
      addRight (ν := ν) Q lam i 1 := TensorProductAlgebra.flip_addStrand_one Q lam i
  let val : R → TensorProductAlgebra Q lam (ν + {i}) := fun x => Subtype.val x
  let l : R ≃ₛₗ[σ] inducedBimodule (addRight (ν := ν) Q lam i) :=
    { toFun := fun x => ⟨TensorProductAlgebra.flip Q lam (val x), by
        show _ * addRight Q lam i 1 = _
        have h := congrArg (TensorProductAlgebra.flip Q lam)
          (show addRight (ν := ν) Q lam i 1 * val x = val x from x.2)
        rw [TensorProductAlgebra.flip_mul, hone] at h
        exact h⟩
      invFun := fun y => ⟨TensorProductAlgebra.flip Q lam y.1, by
        show addRight Q lam i 1 * _ = _
        have h := congrArg (TensorProductAlgebra.flip Q lam)
          (show y.1 * addRight Q lam i 1 = y.1 from y.2)
        rw [TensorProductAlgebra.flip_mul, hone] at h
        exact h⟩
      left_inv := fun x => Subtype.ext (TensorProductAlgebra.flip_flip Q lam _)
      right_inv := fun y => Subtype.ext (TensorProductAlgebra.flip_flip Q lam _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun b x => Subtype.ext (by
        show TensorProductAlgebra.flip Q lam (addStrand Q lam ν i b * val x) =
          TensorProductAlgebra.flip Q lam (val x) * addStrand Q lam ν i (σ b).unop
        rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_addStrand]
        rfl) }
  exact Module.Projective.of_equiv l

/-! ### The chain of the ranks -/

variable {ν : Multiset I}

/-- The ideal of the triples of rank less than `r`. -/
abbrev lastRedIdeal (ν : Multiset I) (r : ℕ) : Ideal (TensorProductAlgebra Q lam ν) :=
  Ranked.rankIdeal (idem Q lam : StendhalTriple lam ν → _) (lastBlockCount lam)
    (Multiset.card ν + 1) r

omit hQ in
/-- The idempotent of a triple of rank less than `r` lies in the ideal. -/
theorem idem_mem_lastRedIdeal {w : StendhalTriple lam ν} {r : ℕ} (h : lastBlockCount lam w < r) :
    idem Q lam w ∈ lastRedIdeal Q lam ν r :=
  StandardStratification.chainIdeal_mono _ (Nat.succ_le_of_lt h)
    (Ranked.idem_mem_rankIdeal (orthogonalIdempotents_idem Q lam) rfl (lastBlockCount_lt lam w))

omit hQ in
/-- An additive subgroup with the products `p e(w) q` of the triples of rank less than `r` holds
the ideal. -/
theorem mem_of_mem_lastRedIdeal {r : ℕ} {S : AddSubgroup (TensorProductAlgebra Q lam ν)}
    (h : ∀ w : StendhalTriple lam ν, lastBlockCount lam w < r → ∀ p q, p * idem Q lam w * q ∈ S)
    {a : TensorProductAlgebra Q lam ν} (ha : a ∈ lastRedIdeal Q lam ν r) : a ∈ S := by
  have ha' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1 (TwoSidedIdeal.mem_asIdeal.1 ha)
  clear ha
  induction ha' using AddSubgroup.closure_induction with
  | zero => exact zero_mem _
  | add p q _ _ hp hq => exact add_mem hp hq
  | neg p _ hp => exact neg_mem hp
  | mem x hx =>
    obtain ⟨_, ⟨p, -, _, ⟨j, hj, rfl⟩, rfl⟩, q, -, rfl⟩ := hx
    show p * Ranked.rankIdem (idem Q lam) (lastBlockCount lam) j * q ∈ S
    rw [Ranked.rankIdem]
    erw [Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun w hw => h w ?_ p q
    rw [(Finset.mem_filter.1 hw).2]
    exact hj

omit hQ in
/-- An added black strand is right of the last red strand. -/
theorem lastBlockCount_addStrand (i : I) (u : StendhalTriple lam ν) :
    lastBlockCount lam (u.addStrand i) = lastBlockCount lam u + 1 := by
  have := (u.kappa (Fin.last l)).isLt
  rw [lastBlockCount, lastBlockCount, StendhalTriple.addStrand_kappa, Multiset.card_add,
    Multiset.card_singleton]
  omega

omit hQ in
/-- A triple of positive rank has a black strand at the right end of its word. -/
theorem exists_getLast?_word (w : StendhalTriple lam ν) (h : 0 < lastBlockCount lam w) :
    ∃ i ∈ ν, w.word.getLast? = some (some i) := by
  rw [← tailLength_word, tailLength] at h
  cases hr : w.word.reverse with
  | nil => simp [hr] at h
  | cons b L =>
    cases b with
    | none => simp [hr] at h
    | some i =>
      have hlast : w.word.getLast? = some (some i) := by
        rw [← List.head?_reverse, hr]
        rfl
      refine ⟨i, ?_, hlast⟩
      have : some i ∈ (w.word : Multiset (Option I)) :=
        Multiset.mem_coe.2 (List.mem_of_getLast? hlast)
      rw [StendhalTriple.coe_word, Multiset.mem_add] at this
      simpa [Multiset.mem_replicate] using this

/-- A triple with a black strand of label `i` at the right end comes from a smaller one. -/
theorem exists_addStrand_eq (i : I) (w : StendhalTriple lam (ν + {i}))
    (hw : w.word.getLast? = some (some i)) : ∃ u : StendhalTriple lam ν, u.addStrand i = w := by
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.1 hw
  have h := StendhalTriple.coe_word w
  rw [hL, ← Multiset.coe_add, Multiset.map_add, Multiset.coe_singleton, Multiset.map_singleton,
    add_right_comm] at h
  obtain ⟨u, hu⟩ := StendhalTriple.exists_word_eq (lam := lam) (w := L) (ν := ν)
    (add_right_cancel h)
  exact ⟨u, StendhalTriple.word_injective (by rw [StendhalTriple.word_addStrand, hu, hL])⟩

/-- Adding a black strand, into a block known to have the sum of the labels. -/
abbrev addRightTo (i : I) (ν₀ : Multiset I) (h : ν₀ + {i} = ν) :
    TensorProductAlgebra Q lam ν₀ →ₙ+* TensorProductAlgebra Q lam ν :=
  h ▸ addRight (ν := ν₀) Q lam i

include hQ in
/-- A right module killed by the idempotents of positive rank has `Tor_p = 0` for `p < r` with
every module killed by the ideal of the ranks less than `r`. -/
theorem torVanishesBelow_of_rankIdeal [DecidableEq I] {M : Type (max u v)} [AddCommGroup M]
    [Module (TensorProductAlgebra Q lam ν)ᵐᵒᵖ M]
    (hM : ∀ s : StendhalTriple lam ν, 0 < lastBlockCount lam s →
      ∀ m : M, op (idem Q lam s) • m = 0)
    (r : ℕ) (N : Type (max u v)) [AddCommGroup N] [Module (TensorProductAlgebra Q lam ν) N]
    (hN : ∀ a ∈ lastRedIdeal Q lam ν r, ∀ x : N, a • x = 0) :
    TorVanishesBelow (TensorProductAlgebra Q lam ν) M r N := by
  classical
  have hi : ∀ i : ν.toFinset, ν.erase (i : I) + {(i : I)} = ν := fun i => by
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (Multiset.mem_toFinset.1 i.2)]
  have hone : ∀ (i : I) (ν₀ : Multiset I) (h : ν₀ + {i} = ν),
      Module.Projective (TensorProductAlgebra Q lam ν₀)ᵐᵒᵖ
        (inducedBimodule (addRightTo Q lam i ν₀ h)) ∧
      (∀ m : M, op (addRightTo Q lam i ν₀ h 1) • m = 0) ∧
      (∀ q, ∀ b ∈ lastRedIdeal Q lam ν₀ q,
        addRightTo Q lam i ν₀ h b ∈ lastRedIdeal Q lam ν (q + 1)) ∧
      (∀ q, ∀ a ∈ lastRedIdeal Q lam ν q, ∀ y, a * (y * addRightTo Q lam i ν₀ h 1) ∈
        AddSubgroup.closure
          {z | ∃ x, ∃ b ∈ lastRedIdeal Q lam ν₀ q, x * addRightTo Q lam i ν₀ h b = z}) ∧
      ∀ w : StendhalTriple lam ν, w.word.getLast? = some (some i) →
        idem Q lam w ∈ Ideal.span {addRightTo Q lam i ν₀ h 1} := by
    intro i ν₀ h
    subst h
    refine ⟨projective_inducedBimodule_addRight (C := C) Q lam ν₀ i, fun m => ?_, fun q b hb => ?_,
      fun q a ha y => ?_, fun w hw => ?_⟩
    · show op (addStrand Q lam ν₀ i 1) • m = 0
      rw [addStrand_one, Finset.op_sum, Finset.sum_smul]
      exact Finset.sum_eq_zero fun u _ => hM _ (by rw [lastBlockCount_addStrand]; omega) m
    · exact mem_of_mem_lastRedIdeal Q lam
        (S := (lastRedIdeal Q lam (ν₀ + {i}) (q + 1)).toAddSubgroup.comap
          (addRight (ν := ν₀) Q lam i).toAddMonoidHom)
        (fun w hw p p' => by
          show addRight Q lam i (p * idem Q lam w * p') ∈ lastRedIdeal Q lam (ν₀ + {i}) (q + 1)
          rw [map_mul, map_mul]
          refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
          show addStrand Q lam ν₀ i (idem Q lam w) ∈ _
          rw [addStrand_idem]
          exact idem_mem_lastRedIdeal Q lam (by rw [lastBlockCount_addStrand]; omega)) hb
    · exact mem_of_mem_lastRedIdeal Q lam
        (S := (AddSubgroup.closure {z | ∃ x, ∃ b ∈ lastRedIdeal Q lam ν₀ q,
            x * addRight (ν := ν₀) Q lam i b = z}).comap
          (AddMonoidHom.mulRight (y * addRight (ν := ν₀) Q lam i 1)))
        (fun w hw p p' => by
          rw [AddSubgroup.mem_comap, AddMonoidHom.mulRight_apply,
            show p * idem Q lam w * p' * (y * addRight Q lam i 1) =
              p * (idem Q lam w * (p' * y) * addRight Q lam i 1) by simp only [mul_assoc]]
          have key := idem_mul_mul_addRight_mem (C := C) Q lam i w (p' * y)
          generalize idem Q lam w * (p' * y) * addRight Q lam i 1 = x at key ⊢
          induction key using AddSubgroup.closure_induction with
          | zero => rw [mul_zero]; exact zero_mem _
          | add s t _ _ hs ht => rw [mul_add]; exact add_mem hs ht
          | neg s _ hs => rw [mul_neg]; exact neg_mem hs
          | mem s hs =>
            obtain ⟨u, b, c, hu, rfl⟩ := hs
            exact AddSubgroup.subset_closure ⟨p * c, idem Q lam u * b, Ideal.mul_mem_right _ _
              (idem_mem_lastRedIdeal Q lam (by omega)), by rw [mul_assoc]⟩) ha
    · obtain ⟨u, rfl⟩ := exists_addStrand_eq lam i w hw
      have e : idem Q lam (u.addStrand i) * addRight Q lam i 1 = idem Q lam (u.addStrand i) := by
        show idem Q lam (u.addStrand i) * addStrand Q lam ν₀ i 1 = _
        rw [← addStrand_idem Q lam i u, ← map_mul, mul_one]
      exact e ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have := fun i : ν.toFinset => (hone (i : I) _ (hi i)).1
  refine torVanishesBelow_of_induced (fun i : ν.toFinset => addRightTo Q lam (i : I) _ (hi i))
    (fun i => (hone (i : I) _ (hi i)).2.1) (fun q => lastRedIdeal Q lam ν q)
    (fun i q => lastRedIdeal Q lam (ν.erase (i : I)) q)
    (fun i => (hone (i : I) _ (hi i)).2.2.1) (fun i => (hone (i : I) _ (hi i)).2.2.2.1)
    (fun q => ?_) r N hN
  rw [← sum_idem Q lam]
  refine sum_mem fun s _ => ?_
  rcases Nat.lt_or_ge (lastBlockCount lam s) (q + 1) with hs | hs
  · exact Submodule.mem_sup_left (idem_mem_lastRedIdeal Q lam hs)
  · obtain ⟨i, hiν, hlast⟩ := exists_getLast?_word lam s (by omega)
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
      (⟨i, Multiset.mem_toFinset.2 hiν⟩ : ν.toFinset)
      ((hone i _ (hi ⟨i, Multiset.mem_toFinset.2 hiν⟩)).2.2.2.2 s hlast))

include hQ in
/-- If the quotient by the ideal of the ranks less than the top one is semisimple, a right module
killed by the idempotents of positive rank has `Tor` only in the top degree with the modules
killed by that ideal. -/
theorem concentrated_of_rankIdeal_top [DecidableEq I] {M : Type (max u v)} [AddCommGroup M]
    [Module (TensorProductAlgebra Q lam ν)ᵐᵒᵖ M]
    (hM : ∀ s : StendhalTriple lam ν, 0 < lastBlockCount lam s →
      ∀ m : M, op (idem Q lam s) • m = 0)
    (hS : IsSemisimpleRing
      (TensorProductAlgebra Q lam ν ⧸ lastRedIdeal Q lam ν (Multiset.card ν)))
    (N : Type (max u v)) [AddCommGroup N] [Module (TensorProductAlgebra Q lam ν) N]
    (hN : ∀ a ∈ lastRedIdeal Q lam ν (Multiset.card ν), ∀ x : N, a • x = 0) :
    (∀ n, n + 1 ≠ Multiset.card ν → TorVanishes (TensorProductAlgebra Q lam ν) M n N) ∧
      (0 < Multiset.card ν →
        Subsingleton (BalancedTensorProduct (TensorProductAlgebra Q lam ν) M N)) :=
  TorVanishesBelow.concentrated_of_isSemisimpleRing (lastRedIdeal Q lam ν (Multiset.card ν))
    (hasProjectiveDimensionLT_quotient_ideal
      (lastRedStratification Q lam (hasLastRedBases lam hQ.out ν)) _ (Nat.le_succ _))
    hN (torVanishesBelow_of_rankIdeal (C := C) Q lam hM _ N hN)

end FloerLinks.Webster

end
