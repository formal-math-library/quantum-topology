import Canon.FoamCategories.Webster.Proofs.RedOrder.OneOrigin
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap

/-!
# The extended KLR algebra onto one red origin modulo red dots

In the KLR algebra of the extended datum the red strands have colours of their own. Putting one
red strand of weight `1` on these colours in front and forgetting their dots gives a map onto the
quotient that defines the graded dimensions `seqGdim`. Its kernel is made of the red dots and
what begins with a black colour, and the homogeneous corners of the quotient are the images of
the homogeneous diagrams.

## Main definitions

* `FloerLinks.Webster.RedOrder.redProjection`: the map.

## Main statements

* `FloerLinks.Webster.RedOrder.redProjection_eq_zero_iff`: its kernel.
* `FloerLinks.Webster.RedOrder.mem_modCorner_redProjection_iff`: the homogeneous corners.
* `FloerLinks.Webster.RedOrder.iSupIndep_map_degreePiece`: degrees stay independent.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The position of a colour after the red strand. -/
theorem idxOf_none_cons_map_some {α : Type*} {d : DecidableEq α} {d' : DecidableEq (Option α)}
    (c : α) (L : List α) : (none :: L.map some).idxOf (some c) = L.idxOf c + 1 := by
  rw [List.idxOf_cons_ne _ (Option.some_ne_none c).symm]
  congr 1
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases h : b = c
    · simp [h]
    · rw [List.map_cons, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ (by simpa using h), ih]

/-- What lies in one of independent spaces and is a combination from subspaces of them lies in
the subspace of that one. -/
theorem inf_iSup_eq_of_iSupIndep {ι k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {M N : ι → Submodule k V} (hle : ∀ i, M i ≤ N i) (hN : iSupIndep N) (i : ι) :
    N i ⊓ ⨆ j, M j = M i := by
  rw [iSup_split_single M i, inf_comm, sup_inf_assoc_of_le _ (hle i),
    ((hN i).mono_right (iSup₂_mono fun j _ => hle j)).symm.eq_bot, sup_bot_eq]

/-- If independent spaces contain spaces that span, they are equal to them. -/
theorem eq_of_iSup_eq_top {ι k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {M N : ι → Submodule k V} (hle : ∀ i, M i ≤ N i) (hN : iSupIndep N) (hM : ⨆ i, M i = ⊤)
    (i : ι) : M i = N i := by
  refine le_antisymm (hle i) fun x hx => ?_
  exact inf_iSup_eq_of_iSupIndep hle hN i ▸ ⟨hx, hM ▸ trivial⟩

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]

section Origin

variable {P : KLRParameters D k} {lam : Fin 1 → I → ℕ} {μ : I →₀ ℕ}

/-- The value at the idempotent of a sequence. -/
theorem fromKLR_e (s : KLR.Seq μ) :
    fromKLR P lam μ (KLR.e P s) = TensorProductAlgebra.e P lam (originTriple s) := by
  rw [fromKLR, KLR.e, KLR.lift_mk]
  rfl

/-- The value at a dot. -/
theorem fromKLR_x (a : ℕ) :
    fromKLR P lam μ (KLR.x P μ a) = ofStendhal P lam μ (StendhalAlgebra.x P lam μ (a + 1)) := by
  rw [fromKLR, KLR.x, KLR.lift_mk]
  rfl

/-- The value at a crossing. -/
theorem fromKLR_tau (a : ℕ) :
    fromKLR P lam μ (KLR.tau P μ a) = ofStendhal P lam μ (StendhalAlgebra.tau P lam μ (a + 1)) := by
  rw [fromKLR, KLR.tau, KLR.lift_mk]
  rfl

/-- Every diagram comes from the KLR algebra. -/
theorem fromKLR_surjective : Function.Surjective (fromKLR P lam μ) := fun y => by
  obtain ⟨r, hr⟩ := RingQuot.mkAlgHom_surjective k (firstDotRel P lam μ)
    ((originEquiv P lam μ).symm y)
  refine ⟨r, ?_⟩
  rw [← fromCyclotomicAlg_apply]
  exact ((originEquiv P lam μ).apply_symm_apply y ▸ congrArg (originEquiv P lam μ) hr :)

/-- **Homogeneous diagrams come from homogeneous ones.** -/
theorem map_fromKLR_degreePiece (n : ℤ) :
    (KLR.degreePiece P μ n).map (fromKLR P lam μ).toLinearMap = degreePiece P lam μ n := by
  let M : ℤ → Submodule k (KLR.KLRAlgebra P μ) := fun n =>
    KLR.degreePiece P μ n ⊓ (degreePiece P lam μ n).comap (fromKLR P lam μ).toLinearMap
  have hd : ∀ (s : KLR.Seq μ) a, dotDegree D (originTriple s).1 (a + 1) = KLR.dotDegree D s.1 a := by
    intro s a
    rw [dotDegree, KLR.dotDegree, originTriple_val, List.getElem?_cons_succ, List.getElem?_map]
    cases s.1[a]? <;> rfl
  have hc : ∀ (s : KLR.Seq μ) a, crossingDegree D lam (originTriple s).1 (a + 1) =
      KLR.crossingDegree D s.1 a := by
    intro s a
    rw [crossingDegree, KLR.crossingDegree, originTriple_val, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_map]
    cases s.1[a]? <;> cases s.1[a + 1]? <;> rfl
  have hmul : ∀ {i j : ℤ} {a b : KLR.KLRAlgebra P μ}, a ∈ M i → b ∈ M j → a * b ∈ M (i + j) :=
    fun {i j a b} ha hb => ⟨SetLike.GradedMul.mul_mem ha.1 hb.1, by
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact SetLike.GradedMul.mul_mem ha.2 hb.2⟩
  have hM : ⨆ n, M n = ⊤ := by
    refine eq_top_iff.2 fun r _ => ?_
    induction r using KLR.induction with
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 ⟨SetLike.GradedOne.one_mem, ?_⟩)
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one]
      exact SetLike.GradedOne.one_mem
    | e s =>
      refine Submodule.mem_iSup_of_mem 0 ⟨KLR.e_mem_degreePiece P s, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, fromKLR_e]
      exact TensorProductAlgebra.e_mem_degreePiece P lam _
    | x a =>
      rw [← mul_one (KLR.x P μ a), ← KLR.sum_e P, Finset.mul_sum]
      refine sum_mem fun s _ => Submodule.mem_iSup_of_mem _
        ⟨KLR.x_mul_e_mem_degreePiece P a s, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, fromKLR_x,
        fromKLR_e, TensorProductAlgebra.e, ← map_mul, ← hd]
      exact ⟨_, Submodule.subset_span (HasDegree.x _ _), rfl⟩
    | tau a =>
      rw [← mul_one (KLR.tau P μ a), ← KLR.sum_e P, Finset.mul_sum]
      refine sum_mem fun s _ => Submodule.mem_iSup_of_mem _
        ⟨KLR.tau_mul_e_mem_degreePiece P a s, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, fromKLR_tau,
        fromKLR_e, TensorProductAlgebra.e, ← map_mul, ← hc]
      exact ⟨_, Submodule.subset_span (HasDegree.tau _ _), rfl⟩
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | mul a b ha hb =>
      refine Submodule.iSup_induction M (motive := (· * b ∈ ⨆ n, M n)) (ha trivial)
        (fun i a' ha' => ?_) (by simp) fun y z hy hz => by simpa [add_mul] using add_mem hy hz
      exact Submodule.iSup_induction M (motive := (a' * · ∈ ⨆ n, M n)) (hb trivial)
        (fun j b' hb' => Submodule.mem_iSup_of_mem _ (hmul ha' hb'))
        (by simp) fun y z hy hz => by simpa [mul_add] using add_mem hy hz
  have hpiece := (KLR.isInternal_degreePiece P μ).submodule_iSupIndep
  refine eq_of_iSup_eq_top (fun n => Submodule.map_le_iff_le_comap.2 fun r hr =>
    ((eq_of_iSup_eq_top (fun n => inf_le_left) hpiece hM n).ge hr).2)
    (isInternal_quotient_degreePiece P lam μ).submodule_iSupIndep ?_ n
  rw [← Submodule.map_iSup, KLR.iSup_degreePiece, Submodule.map_top]
  exact LinearMap.range_eq_top.2 fromKLR_surjective

/-- The projection to a degree keeps the multiples of dots of colours that occur once. -/
theorem proj_mem_dotSpace {S : Set I} (hS : ∀ i ∈ S, μ i ≤ 1)
    {y : TensorProductAlgebra P lam μ} (hy : y ∈ dotSpace P lam μ S) (n : ℤ) :
    GradedAlgebra.proj (degreePiece P lam μ) n y ∈ dotSpace P lam μ S := by
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [LinearMap.mulLeft_apply, (commute_ofStendhal_singleDot (hS i i.2) b).eq,
      show n = (n - D.dot i i) + D.dot i i by ring,
      GradedAlgebra.proj_mul_of_right_mem (degreePiece P lam μ)
        (show ofStendhal P lam μ (singleDot P lam μ i) ∈ degreePiece P lam μ (D.dot i i) from
          ⟨_, singleDot_mem_degreePiece (i : I), rfl⟩),
      ← (commute_ofStendhal_singleDot (hS i i.2) _).eq]
    exact singleDot_mul_mem_dotSpace i.2 _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz

/-- Modulo the dots of colours that occur once the degrees stay independent. -/
theorem iSupIndep_map_degreePiece {S : Set I} (hS : ∀ i ∈ S, μ i ≤ 1) :
    iSupIndep fun n => (degreePiece P lam μ n).map (dotSpace P lam μ S).mkQ := by
  intro n
  rw [Submodule.disjoint_def]
  rintro _ ⟨a, ha, rfl⟩ h
  simp only [← Submodule.map_iSup] at h
  obtain ⟨b, hb, hab⟩ := h
  have hp : GradedAlgebra.proj (degreePiece P lam μ) n b = 0 := by
    refine (iSup₂_le (fun j hj y hy => ?_) : (⨆ j, ⨆ (_ : j ≠ n), degreePiece P lam μ j) ≤
      LinearMap.ker (GradedAlgebra.proj (degreePiece P lam μ) n)) hb
    exact (GradedAlgebra.proj_apply _ _ _).trans (DirectSum.decompose_of_mem_ne _ hy hj)
  have h2 := proj_mem_dotSpace hS ((Submodule.Quotient.eq _).1 hab) n
  rw [map_sub, hp, GradedAlgebra.proj_of_mem (degreePiece P lam μ) ha, zero_sub, neg_mem_iff] at h2
  exact (Submodule.Quotient.mk_eq_zero _).2 h2

end Origin

variable (P : KLRParameters D k) {l : ℕ} (lam : Fin l → I → ℕ) (μ : I →₀ ℕ)
  (o : Fin 1 → I ⊕ ℕ → ℕ)

/-- The red colours occur once. -/
theorem redContent_le_one : ∀ c ∈ Set.range (Sum.inr : ℕ → I ⊕ ℕ), redContent μ l c ≤ 1 := by
  rintro _ ⟨m, rfl⟩
  rw [← Finsupp.count_toMultiset, toMultiset_redContent, Multiset.count_add,
    Multiset.count_eq_zero.2 (by simp), zero_add]
  exact Multiset.nodup_iff_count_le_one.1 ((Multiset.nodup_range l).map Sum.inr_injective) _

/-- The extended KLR algebra onto the diagrams after the origin, modulo red dots. -/
def redProjection : RedAlgebra P lam μ →ₗ[k]
    ModDots (extParams P lam) o (redContent μ l) (Set.range Sum.inr) :=
  (dotSpace (extParams P lam) o (redContent μ l) (Set.range Sum.inr)).mkQ ∘ₗ
    (fromKLR (extParams P lam) o (redContent μ l)).toLinearMap

variable {P lam μ o}

/-- The dot of a red colour is the image of that of the extended algebra. -/
theorem fromKLR_redDot (m : ℕ) :
    fromKLR (extParams P lam) o (redContent μ l) (redDot P lam μ m) =
      ofStendhal _ _ _ (singleDot (extParams P lam) o (redContent μ l) (Sum.inr m)) := by
  rw [redDot, singleDot, map_sum, map_sum]
  refine Finset.sum_bij_ne_zero (fun s _ _ => originTriple s) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ h => originTriple_injective h) (fun w _ hw => ?_) fun s _ _ => ?_
  · rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
    · refine ⟨s, Finset.mem_univ _, fun h => hw ?_, rfl⟩
      rw [map_mul, fromKLR_x, fromKLR_e, TensorProductAlgebra.e, ← map_mul] at h
      rw [originTriple_val, idxOf_none_cons_map_some]
      exact h
    · refine absurd ?_ hw
      rw [map_mul, show ofStendhal (extParams P lam) o (redContent μ l)
        (StendhalAlgebra.e _ _ w) = 0 from
          TensorProductAlgebra.e_eq_zero_of_isViolated _ _ hv, mul_zero]
  · rw [map_mul, fromKLR_x, fromKLR_e, TensorProductAlgebra.e, ← map_mul]
    rw [originTriple_val, idxOf_none_cons_map_some]

/-- **The kernel**: the red dots and what begins with a black colour. -/
theorem redProjection_eq_zero_iff (hblack : ∀ i, o 0 (.inl i) = 0) (hred : ∀ m, o 0 (.inr m) = 1)
    (r : RedAlgebra P lam μ) :
    redProjection P lam μ o r = 0 ↔ redQuotientMap P lam μ r ∈
      (blackFirst P lam μ).map (redQuotientMap P lam μ).toLinearMap := by
  set F := fromKLR (extParams P lam) o (redContent μ l)
  set S : Set (I ⊕ ℕ) := Set.range Sum.inr
  constructor
  · intro h
    let J : Ideal (RedAlgebra P lam μ) :=
      { carrier := {r | redQuotientMap P lam μ r ∈
          (blackFirst P lam μ).map (redQuotientMap P lam μ).toLinearMap}
        zero_mem' := by
          simp only [Set.mem_ofPred_eq, map_zero]
          exact zero_mem _
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add]
          exact add_mem ha hb
        smul_mem' := fun c a ha => by
          obtain ⟨y, hy, hya⟩ := ha
          refine ⟨c * y * 1, mul_mul_mem_blackFirst hy c 1, ?_⟩
          rw [mul_one, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul, map_mul, ← hya]
          rfl }
    have : J.IsTwoSided := ⟨fun {a} c ha => by
      obtain ⟨y, hy, hya⟩ := ha
      refine ⟨1 * y * c, mul_mul_mem_blackFirst hy 1 c, ?_⟩
      rw [one_mul, AlgHom.toLinearMap_apply, map_mul, map_mul, ← hya]
      rfl⟩
    have hJ : ∀ y ∈ redIdeal P lam μ, y ∈ J := fun y hy => by
      show redQuotientMap P lam μ y ∈
        (blackFirst P lam μ).map (redQuotientMap P lam μ).toLinearMap
      rw [show redQuotientMap P lam μ y = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hy]
      exact zero_mem _
    have hrel : ∀ ⦃a b⦄, firstDotRel (extParams P lam) o (redContent μ l) a b →
        Ideal.Quotient.mkₐ k J a = Ideal.Quotient.mkₐ k J b := by
      rintro a b ⟨rfl, s, c, L, hs, rfl⟩
      rw [map_zero]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rcases c with i | m
      · refine ⟨_, Submodule.subset_span ⟨1, 1, s, i, L, hs, rfl⟩, ?_⟩
        simp [hblack]
      · refine hJ _ ?_
        simpa [hred] using x_zero_mul_e_mem_redIdeal hs
    have key : ∀ a, F a = 0 → a ∈ J := by
      intro a ha
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      show Ideal.Quotient.mkₐ k J a = 0
      rw [← fromCyclotomicAlg_apply] at ha
      have h0 : toOriginCyclotomic (extParams P lam) o (redContent μ l) a = 0 :=
        (originEquiv (extParams P lam) o (redContent μ l)).injective
          (ha.trans (map_zero _).symm)
      rw [← RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel a]
      exact (congrArg (RingQuot.liftAlgHom k ⟨Ideal.Quotient.mkₐ k J, hrel⟩) h0).trans (map_zero _)
    have hdot : dotSpace (extParams P lam) o (redContent μ l) S ≤
        ((redIdeal P lam μ).restrictScalars k).map F.toLinearMap := by
      refine iSup_le ?_
      rintro ⟨_, m, rfl⟩ _ ⟨b, rfl⟩
      rcases lt_or_ge m l with hm | hm
      · obtain ⟨b, rfl⟩ := fromKLR_surjective b
        refine ⟨b * redDot P lam μ m, Ideal.mul_mem_left _ b (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩), ?_⟩
        rw [← (commute_redDot m b).eq]
        show F (redDot P lam μ m * b) = _
        rw [map_mul, fromKLR_redDot]
        rfl
      · have h0 : redContent μ l (Sum.inr m) = 0 := by
          rw [← Finsupp.count_toMultiset, toMultiset_redContent]
          exact Multiset.count_eq_zero.2 (by simp; omega)
        rw [LinearMap.mulLeft_apply, singleDot_eq_zero h0, map_zero, zero_mul]
        exact zero_mem _
    obtain ⟨y, hy, hyr⟩ := hdot ((Submodule.Quotient.mk_eq_zero _).1 h)
    have := add_mem (hJ y hy) (key (r - y) (by rw [map_sub]; exact sub_eq_zero.2 hyr.symm))
    rwa [add_sub_cancel] at this
  · rintro ⟨y, hy, hyr⟩
    have hy0 : F y = 0 := by
      clear hyr
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, b, f, i, L, hf, rfl⟩ := hy
        have h := toOriginCyclotomic_firstDot (P := extParams P lam) (lam := o) hf
        rw [hblack, pow_zero, one_mul] at h
        have h' : F (KLR.e (extParams P lam) f) = 0 := by
          show fromKLR _ _ _ _ = 0
          rw [← fromCyclotomicAlg_apply, h, map_zero]
        rw [map_mul, map_mul, h', mul_zero, zero_mul]
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    have hmem : ∀ z ∈ redIdeal P lam μ,
        F z ∈ dotSpace (extParams P lam) o (redContent μ l) S := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, rfl⟩ := hz
        rw [fromKLR_redDot, ← mul_one (ofStendhal _ _ _ _)]
        exact singleDot_mul_mem_dotSpace
          (show (Sum.inr (m : ℕ) : I ⊕ ℕ) ∈ Set.range Sum.inr from ⟨_, rfl⟩) _
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha =>
        rw [smul_eq_mul, map_mul]
        exact mul_mem_dotSpace_left (redContent_le_one μ) ha _
    have hd := hmem _ (Ideal.Quotient.eq.1 hyr)
    rw [map_sub, hy0, zero_sub, neg_mem_iff] at hd
    exact (Submodule.Quotient.mk_eq_zero _).2 hd

/-- **The homogeneous corners are the images of the homogeneous diagrams.** -/
theorem mem_modCorner_redProjection_iff (s t : KLR.Seq (redContent μ l)) (n : ℤ)
    (y : ModDots (extParams P lam) o (redContent μ l) (Set.range Sum.inr)) :
    y ∈ modCorner (extParams P lam) o (Set.range Sum.inr) (originTriple s)
        (originTriple t) n ↔
      ∃ r ∈ KLR.degreePiece (extParams P lam) (redContent μ l) n,
        redProjection P lam μ o (KLR.e _ s * r * KLR.e _ t) = y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (map_fromKLR_degreePiece (P := extParams P lam) (lam := o)
      (μ := redContent μ l) n).ge hz.1
    refine ⟨r, hr, congrArg (dotSpace _ _ _ _).mkQ ?_⟩
    show fromKLR _ _ _ _ = fromKLR _ _ _ r
    rw [map_mul, map_mul, fromKLR_e, fromKLR_e]
    exact (congrArg (· * _) hz.2.1).trans hz.2.2
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fromKLR _ _ _ (KLR.e _ s * r * KLR.e _ t), ⟨?_, ?_, ?_⟩, rfl⟩
    · refine (map_fromKLR_degreePiece n).le ⟨_, ?_, rfl⟩
      simpa using SetLike.GradedMul.mul_mem
        (SetLike.GradedMul.mul_mem (KLR.e_mem_degreePiece (extParams P lam) s) hr)
        (KLR.e_mem_degreePiece (extParams P lam) t)
    · rw [map_mul, map_mul, fromKLR_e, ← mul_assoc, ← mul_assoc,
        TensorProductAlgebra.e_mul_self]
    · rw [map_mul, map_mul, fromKLR_e, fromKLR_e, mul_assoc, TensorProductAlgebra.e_mul_self]

end FloerLinks.Webster.RedOrder

end
