import Canon.FoamCategories.Webster.Proofs.CupFirst.RestValue
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondAction
import Canon.FoamCategories.Webster.Proofs.FirstRed.TailLift

/-!
# The box behind the first red strand, from the tail

The diagrams behind the first red strand have the box of a cup at the second place in front. So the
diagrams of this box and those beside it are images of those of a cup at the first place.

## Main definitions

* `FloerLinks.Webster.CupFirst.tailBelow`: the tail, below the cap.
* `FloerLinks.Webster.CupFirst.leadTriple`: an arrangement of the tail, as one above.

## Main results

* `FloerLinks.Webster.CupFirst.tailBelow_frame_hom`: a box in front goes to a box behind.
* `FloerLinks.Webster.CupFirst.exists_tailBelow_restValue_smul`: a diagram beside the box acts
  from above.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (frame frameKilled placedKilled)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fintype I] [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The position of the second place. -/
theorem succ_zero_val {n : ℕ} : ((0 : Fin (n + 1)).succ : ℕ) = 1 := rfl

variable (C Q w lam) in
/-- A diagram of the tail, below the cap. -/
def tailBelow : Canon.StendhalAlgebra hQ.toOther (lam ∘ Fin.succ) (μ + g) →ₐ[k]
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) :=
  (TensorProductAlgebra.otherEquiv hQ lam
    (toMultiset_add_capContent C w lam (0 : Fin (l + 1)).succ hν hg)).symm.toAlgHom.comp
    (tailLift hQ.toOther lam (μ + g))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every element below comes from the tail. -/
theorem tailBelow_surjective : Function.Surjective (tailBelow C Q w lam hν hg hQ) :=
  (TensorProductAlgebra.otherEquiv hQ lam
    (toMultiset_add_capContent C w lam (0 : Fin (l + 1)).succ hν hg)).symm.surjective.comp
    tailLift_surjective

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An arrangement of the tail. -/
theorem tailBelow_e (W : Triple (μ + g) (l + 2)) :
    tailBelow C Q w lam hν hg hQ (Canon.StendhalAlgebra.e _ _ W) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e _ _ (redCons W)) :=
  congrArg (TensorProductAlgebra.otherEquiv hQ lam _).symm (tailLift_e W)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A dot of the tail. -/
theorem tailBelow_x (a : ℕ) :
    tailBelow C Q w lam hν hg hQ (Canon.StendhalAlgebra.x _ _ (μ + g) a) =
      dotPos Q lam (a + 1) := by
  refine (congrArg (TensorProductAlgebra.otherEquiv hQ lam _).symm (tailLift_x a)).trans ?_
  show toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ _ = _
  rw [toBelow_apply, StendhalAlgebra.ofOther_x]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A crossing of the tail. -/
theorem tailBelow_tau (a : ℕ) :
    tailBelow C Q w lam hν hg hQ (Canon.StendhalAlgebra.tau _ _ (μ + g) a) =
      crossPos Q lam (a + 1) := by
  refine (congrArg (TensorProductAlgebra.otherEquiv hQ lam _).symm (tailLift_tau a)).trans ?_
  show toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ _ = _
  rw [toBelow_apply, StendhalAlgebra.ofOther_tau]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- **A box in front in the tail is one behind the first red strand.** -/
theorem tailBelow_frame_hom (W : Triple μ l)
    (r : Canon.StendhalAlgebra hQ.toOther
      (Stendhal.boxLabels lam (0 : Fin (l + 1)).succ) g) :
    tailBelow C Q w lam hν hg hQ
        ((frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom hQ.toOther r) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        ((frame lam g
          (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W) rfl)).hom
            hQ.toOther r) := by
  set π := frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)
  set π' := frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W) rfl)
  have hidem : ∀ z, tailBelow C Q w lam hν hg hQ (π.idem hQ.toOther z) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ (π'.idem hQ.toOther z) := fun z => by
    rw [Stendhal.idem_frame, Stendhal.idem_frame, tailBelow_e]
    rfl
  have hgen : (tailBelow C Q w lam hν hg hQ).comp (π.freeHom hQ.toOther) =
      (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ).comp (π'.freeHom hQ.toOther) := by
    refine FreeAlgebra.hom_ext (funext fun c => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, Canon.Stendhal.Placement.freeHom,
      FreeAlgebra.lift_ι_apply, Canon.Stendhal.Placement.gen]
    rcases c with z | a | a
    · exact hidem z
    all_goals simp only [Canon.Stendhal.insertGen]
    · split_ifs with h
      · rw [tailBelow_x, toBelow_apply, StendhalAlgebra.ofOther_x]
        exact congrArg (dotPos Q lam) (show 0 + a + 1 = 1 + a by omega)
      · rw [map_zero, map_zero]
    · split_ifs with h
      · rw [tailBelow_tau, toBelow_apply, StendhalAlgebra.ofOther_tau]
        exact congrArg (crossPos Q lam) (show 0 + a + 1 = 1 + a by omega)
      · rw [map_zero, map_zero]
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ r
  refine (congrArg _ (π.hom_mk hQ.toOther p)).trans (Eq.trans ?_
    (congrArg _ (π'.hom_mk hQ.toOther p)).symm)
  rw [map_mul, map_mul, ← π.sum_idem, ← π'.sum_idem, map_sum, map_sum]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun hgen p) (Finset.sum_congr rfl fun z _ => hidem z)

omit [Fintype I] in
/-- **What a box in front kills in the tail, the box behind kills.** -/
theorem tailBelow_mem_boxKilled (W : Triple μ l) {y} (hy : y ∈ placedKilled
      (frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W))
      (boxRelations C Q D w lam (0 : Fin (l + 1)).succ hg hQ)) :
    ∃ y' ∈ frameKilled hQ.toOther lam (boxRelations C Q D w lam (0 : Fin (l + 1)).succ hg hQ)
        (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W) rfl),
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ y' = tailBelow C Q w lam hν hg hQ y := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha, ea⟩ := ha
    obtain ⟨b', hb, eb⟩ := hb
    exact ⟨a' + b', add_mem ha hb, by rw [map_add, map_add, ea, eb]⟩
  | smul c a _ ha =>
    obtain ⟨a', ha, ea⟩ := ha
    exact ⟨c • a', Submodule.smul_mem _ c ha, by rw [map_smul, map_smul, ea]⟩
  | mem y hy =>
    obtain ⟨z, hy⟩ := hy
    obtain ⟨z', hz'⟩ := toBelow_surjective hν hg hQ (tailBelow C Q w lam hν hg hQ z)
    have hone := tailBelow_frame_hom hν hg hQ W 1
    rw [Canon.Stendhal.Placement.hom_one, Canon.Stendhal.Placement.hom_one] at hone
    rcases hy with rfl | ⟨r, hr, rfl⟩
    · exact ⟨_, Submodule.mem_sup_left (Submodule.subset_span ⟨z', .inl rfl⟩), by
        rw [map_mul, map_mul, map_sub, map_sub, map_one, map_one, hone, hz']⟩
    · exact ⟨_, Submodule.mem_sup_left (Submodule.subset_span ⟨z', .inr ⟨r, hr, rfl⟩⟩), by
        rw [map_mul, map_mul, tailBelow_frame_hom hν hg hQ W r, hz']⟩

variable (lam) in
/-- An arrangement of the tail, as an arrangement above that begins with a red strand. -/
def leadTriple (W : Triple μ l) : LeadingTriple lam (0 : Fin (l + 1)).succ ν :=
  ⟨(tripleEquiv hν).symm (redCons W), ⟨W.1, by rw [word_tripleEquiv_symm]; rfl⟩⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It is the triple behind the red strand. -/
theorem toTriple_leadTriple (W : Triple μ l) :
    (leadTriple lam hν W).1.toTriple hν = redCons W :=
  (tripleEquiv hν).apply_symm_apply _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every arrangement that begins with a red strand comes from one of the tail. -/
theorem leadTriple_bijective : Function.Bijective (leadTriple lam hν (μ := μ) (ν := ν)) := by
  refine ⟨fun W W' h => ?_, fun t => ?_⟩
  · have h' := congrArg (fun t : LeadingTriple lam (0 : Fin (l + 1)).succ ν => t.1.toTriple hν) h
    simp only [toTriple_leadTriple] at h'
    exact Triple.ext (List.cons.inj (congrArg (fun x : Triple μ (l + 1) => x.1) h')).2
  · obtain ⟨L, hL⟩ := t.2
    have h := (t.1.toTriple hν).2
    rw [show (t.1.toTriple hν).val = none :: L from hL, ← Multiset.cons_coe,
      Multiset.replicate_succ none l, Multiset.add_cons, Multiset.cons_inj_right] at h
    refine ⟨⟨L, h⟩, Subtype.ext (word_injective ?_)⟩
    rw [hL]
    exact word_tripleEquiv_symm hν _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The units in front in the tail are the units behind the first strand. -/
theorem tailBelow_unit (W : Triple μ l) :
    tailBelow C Q w lam hν hg hQ
        ((frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).unit hQ.toOther) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) := by
  have h1 := tailBelow_frame_hom hν hg hQ W 1
  rw [Canon.Stendhal.Placement.hom_one, Canon.Stendhal.Placement.hom_one] at h1
  have key : ∀ (W' : Triple μ (l + 1)) (hW' : W'.IsGap (0 : Fin (l + 1)).succ 1),
      W' = redCons W → toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          ((frame lam g hW').unit hQ.toOther) =
        tailBelow C Q w lam hν hg hQ
          ((frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).unit
            hQ.toOther) := fun W' hW' e => by
    subst e
    exact h1.symm
  exact (key _ (isGap_leading succ_zero_val hν _) (toTriple_leadTriple hν W)).symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- All of them together. -/
theorem tailBelow_frontSum :
    tailBelow C Q w lam hν hg hQ (frontSum : Canon.StendhalAlgebra hQ.toOther
        (lam ∘ Fin.succ) (μ + g)) =
      ∑ t, secondUnit C Q w succ_zero_val hν hg hQ t := by
  rw [frontSum, map_sum, ← (leadTriple_bijective (lam := lam) hν).sum_comp]
  exact Finset.sum_congr rfl fun W _ => tailBelow_unit hν hg hQ W

omit [Fintype I] in
/-- All units behind the first strands keep every class. -/
theorem secondClass_sum_secondUnit_mul
    (z : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) :
    secondClass C Q D w succ_zero_val
        ((∑ t, secondUnit C Q w succ_zero_val hν hg hQ t) * z) =
      secondClass C Q D w succ_zero_val z := by
  refine secondClass_congr succ_zero_val fun t => ?_
  rw [← mul_assoc]
  refine congrArg (· * z) ((Finset.mul_sum _ _ _).trans ?_)
  refine (Finset.sum_congr rfl fun i _ => capIdem_mul_secondUnit succ_zero_val
    hν hg hQ i t).trans ((Finset.sum_eq_single t (fun i _ h => if_neg (Ne.symm h))
      fun h => absurd (Finset.mem_univ t) h).trans (if_pos rfl))

omit [Fintype I] in
/-- **A diagram beside the box acts from above.** -/
theorem exists_tailBelow_restValue_smul
    (b : RedAlgebra hQ.toOther ((lam ∘ Fin.succ) ∘ gapSkip (0 : Fin (l + 1))) μ) :
    ∃ a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν, ∀ z,
      secondClass C Q D w succ_zero_val (tailBelow C Q w lam hν hg hQ (restValue b) * z) =
        (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam
          (0 : Fin (l + 1)).succ))) • secondClass C Q D w succ_zero_val z := by
  suffices h : ∀ v, ∃ b', cornerValue hQ.toOther _ μ b' = v ∧
      ∃ a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν, ∀ z,
        secondClass C Q D w succ_zero_val (tailBelow C Q w lam hν hg hQ (restValue b') * z) =
          (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam
            (0 : Fin (l + 1)).succ))) • secondClass C Q D w succ_zero_val z by
    obtain ⟨b', hb', a, ha⟩ := h (cornerValue hQ.toOther _ μ b)
    exact ⟨a, restValue_congr (g := g) hb' ▸ ha⟩
  have hnum : Canon.KLR.size g =
      Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ) := by
    rw [Canon.KLR.size, hg]
  have hshift : ∀ p, Canon.KLR.size g + 2 + p + 1 =
      boxShiftPos 1 (Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ)) (p + 1) :=
    fun p => by
      rw [boxShiftPos, if_neg (by omega)]
      omega
  intro v
  induction v using Canon.StendhalAlgebra.induction with
  | algebraMap c =>
    refine ⟨c • redUnit hQ.toOther _ μ, by
      rw [map_smul, cornerValue_redUnit, Algebra.algebraMap_eq_smul_one], c • 1, fun z => ?_⟩
    rw [map_smul, map_smul, smul_mul_assoc, map_smul, restValue_redUnit, tailBelow_frontSum,
      secondClass_sum_secondUnit_mul, ← TensorProduct.smul_tmul', smul_assoc]
    exact congrArg (c • ·) (one_smul _ _).symm
  | add v v' hv hv' =>
    obtain ⟨⟨x, hx, a, ha⟩, ⟨x', hx', a', ha'⟩⟩ := And.intro hv hv'
    refine ⟨x + x', by rw [map_add, hx, hx'], a + a', fun z => ?_⟩
    rw [map_add, map_add, add_mul, map_add, ha, ha', TensorProduct.add_tmul, add_smul]
  | mul v v' hv hv' =>
    obtain ⟨⟨x, hx, a, ha⟩, ⟨x', hx', a', ha'⟩⟩ := And.intro hv hv'
    refine ⟨x * redUnit hQ.toOther _ μ * x', by rw [cornerValue_mul, hx, hx'], a * a',
      fun z => ?_⟩
    rw [restValue_mul, map_mul (tailBelow C Q w lam hν hg hQ), mul_assoc, ha, ha', smul_smul]
    refine congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans ?_)
    rw [one_mul]
  | e W =>
    refine ⟨_, cornerValue_e W,
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1, fun z => ?_⟩
    rw [restValue_e, tailBelow_unit, secondClass_idem succ_zero_val hν hg hQ]
  | x p =>
    refine ⟨_, cornerValue_x p, dotPos Q _ (p + 1), fun z => ?_⟩
    rw [restValue_x, map_mul (tailBelow C Q w lam hν hg hQ), tailBelow_x,
      tailBelow_frontSum, hshift, mul_assoc,
      ← secondClass_dotPos succ_zero_val, secondClass_sum_secondUnit_mul]
  | tau p =>
    refine ⟨_, cornerValue_tau p, crossPos Q _ (p + 1), fun z => ?_⟩
    rw [restValue_tau, map_mul (tailBelow C Q w lam hν hg hQ),
      map_mul (tailBelow C Q w lam hν hg hQ), tailBelow_tau, tailBelow_frontSum, hshift, mul_assoc,
      secondClass_sum_secondUnit_mul, mul_assoc,
      ← secondClass_crossPos succ_zero_val p.succ_ne_zero,
      secondClass_sum_secondUnit_mul]

end FloerLinks.Webster.CupFirst

end
