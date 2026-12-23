import Canon.FoamCategories.Webster.Proofs.CupFirst.Placed
import Canon.FoamCategories.Webster.Proofs.CupFirst.Killed
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours
import Canon.FoamCategories.Webster.Proofs.RedKLR.PassStrand

/-!
# The box behind the first red strand

Put the box of a cap at the second place behind the first red strand, this strand being in front
of all others. On coloured strands the word that takes this strand over the box exchanges the
frame of the box with the box juxtaposed with the other strands, and takes what is killed in the
frame to what is killed in the two parts.

## Main definitions

* `FloerLinks.Webster.CupFirst.gapPass`: the word of the first strand over the box.
* `FloerLinks.Webster.CupFirst.gapUnit`: the arrangements of the box behind the first strand.

## Main statements

* `FloerLinks.Webster.CupFirst.gapPass_mul_mem_killed`: killed goes to killed.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {μ g : I →₀ ℕ}

/-- Behind a first red strand is a gap of a cap at the second place. -/
theorem isGap_one (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) : w.IsGap j 1 := by
  have h := w.length_eq
  rw [hw, List.length_cons] at h
  exact ⟨by omega, by simp [hw, hj, redCount]⟩

variable (P Lam μ g) in
/-- The word that takes the first strand over as many strands as the box has. -/
def gapPass : RedAlgebra P Lam (μ + g) :=
  Canon.KLR.crossingWord (extParams P Lam) _
    (Canon.KLR.passLetters 0 (Canon.KLR.size g + 2))

variable (P Lam g) in
/-- The arrangements of the box behind the first strand of a triple. -/
def gapUnit (w : Triple μ l) : RedAlgebra P Lam (μ + g) :=
  ∑ z : Triple g 2, Canon.KLR.e (extParams P Lam) (insertBox w 1 z).toSeq

/-- With the box behind the first strand the colours are that strand, the box and the others. -/
theorem toSeq_insertBox_one (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) (z : Triple g 2) :
    (insertBox w 1 z).toSeq.1 = Sum.inr 0 :: ((embedSeq (boxColour j) g z).1 ++
        (embedSeq (restColour j) μ w).1.tail) ∧
      (embedSeq (restColour j) μ w).1 = Sum.inr 0 :: (embedSeq (restColour j) μ w).1.tail := by
  have hrest : (embedSeq (restColour j) μ w).1 =
      Sum.inr 0 :: (colours 1 L).map (strandColour I (restColour j)) := by
    rw [embedSeq_val, hw, colours, List.map_cons, strandColour_inr,
      show restColour j 0 = 0 from if_pos (by omega)]
  refine ⟨?_, by rw [hrest, List.tail_cons]⟩
  rw [hrest, List.tail_cons]
  show colours 0 (insertBox w 1 z).1 = _
  rw [insertBox_val, hw, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, List.cons_append, colours, colours_append, embedSeq_val]
  congr 2
  · exact colours_eq_map _ _ 0 1 fun c hc => by
      rw [z.redCount_eq] at hc
      show (if 0 + c < 2 then _ else _) = _
      rw [if_pos (by omega)]
      omega
  · rw [z.redCount_eq]
    exact colours_eq_map _ _ 1 3 fun c _ => by
      show (if 1 + c < (j : ℕ) then _ else _) = _
      rw [if_neg (by omega)]
      omega

/-- The first red colour of a triple does not come again. -/
theorem zero_notMem_of_toSeq {n : ℕ} {ν : I →₀ ℕ} {W : Triple ν n} {t : List (I ⊕ ℕ)}
    (h : W.toSeq.1 = Sum.inr 0 :: t) : Sum.inr 0 ∉ t := fun hm => by
  have hp := pairwise_getRight_of_sublist W (List.Sublist.refl _)
  rw [h, List.filterMap_cons_some (show Sum.getRight? (Sum.inr 0 : I ⊕ ℕ) = some 0 from rfl),
    List.pairwise_cons] at hp
  exact lt_irrefl 0 (hp.1 0 (List.mem_filterMap.2 ⟨_, hm, rfl⟩))

/-- The first strand passes the box: its word leads to the box juxtaposed with the others. -/
theorem gapPass_mul_e (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) (z : Triple g 2) :
    gapPass P Lam μ g * Canon.KLR.e (extParams P Lam) (insertBox w 1 z).toSeq =
      boxJoin j Lam P μ g (Canon.KLR.e _ z.toSeq ⊗ₜ Canon.KLR.e _ w.toSeq) *
        gapPass P Lam μ g := by
  obtain ⟨hs, hrest⟩ := toSeq_insertBox_one (g := g) hj hw z
  have hlen : (embedSeq (boxColour j) g z).1.length = Canon.KLR.size g + 2 := by
    rw [embedSeq_val, List.length_map, length_colours, z.length_eq]
  rw [gapPass, Canon.KLR.crossingWord_mul_e, boxJoin_tmul, embedIso_e, embedIso_e,
    Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
  refine congrArg (fun s => Canon.KLR.e (extParams P Lam) s * _) (Canon.KLR.Seq.ext ?_)
  rw [wordSeq_passLetters_val _ hs (by rw [List.length_append]; omega), ← hlen,
    List.take_left, List.drop_left]
  exact congrArg ((embedSeq (boxColour j) g z).1 ++ ·) hrest.symm

/-- The word exchanges the two units. -/
theorem gapPass_mul_gapUnit (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) :
    gapPass P Lam μ g * gapUnit P Lam g w =
      boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) *
        gapPass P Lam μ g := by
  rw [gapUnit, redUnit, TensorProduct.sum_tmul, map_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => gapPass_mul_e hj hw z

/-- The value of the arrangements is the unit of the frame. -/
theorem cornerValue_gapUnit {w : Triple μ l} (h : w.IsGap j 1) :
    cornerValue P Lam (μ + g) (gapUnit P Lam g w) = (frame Lam g h).unit P := by
  rw [gapUnit, map_sum, ← Placement.sum_idem]
  exact Finset.sum_congr rfl fun z _ => by rw [cornerValue_e, idem_frame]

/-- The arrangements stay among triples. -/
theorem gapUnit_mul_redUnit (w : Triple μ l) :
    gapUnit P Lam g w * redUnit P Lam (μ + g) = gapUnit P Lam g w ∧
      redUnit P Lam (μ + g) * gapUnit P Lam g w = gapUnit P Lam g w := by
  rw [gapUnit, Finset.sum_mul, Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl fun z _ => toSeq_mul_redUnit _,
    Finset.sum_congr rfl fun z _ => redUnit_mul_toSeq _⟩

/-- The arrangements are idempotent. -/
theorem gapUnit_mul_self (w : Triple μ l) :
    gapUnit P Lam g w * gapUnit P Lam g w = gapUnit P Lam g w := by
  simp only [gapUnit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single z]
  · exact Canon.KLR.e_mul_self _ _
  · intro z' _ hne
    refine Canon.KLR.e_mul_of_ne _ fun h => hne (Triple.ext ?_)
    have h' := congrArg Triple.val (Triple.toSeq_injective h)
    simpa using h'.symm
  · simp

/-- A dot of the box behind the first strand passes to the box. -/
theorem gapPass_mul_x (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) {a : ℕ} (ha : a < Canon.KLR.size g + 2) (z : Triple g 2) :
    gapPass P Lam μ g * (Canon.KLR.x (extParams P Lam) _ (a + 1) *
        Canon.KLR.e _ (insertBox w 1 z).toSeq) =
      boxJoin j Lam P μ g
          ((Canon.KLR.x _ _ a * Canon.KLR.e _ z.toSeq) ⊗ₜ Canon.KLR.e _ w.toSeq) *
        gapPass P Lam μ g := by
  obtain ⟨hs, -⟩ := toSeq_insertBox_one (g := g) hj hw z
  have hlen : (embedSeq (boxColour j) g z).1.length = Canon.KLR.size g + 2 := by
    rw [embedSeq_val, List.length_map, length_colours, z.length_eq]
  have hsz : a < Canon.KLR.size (embedContent (boxColour j) g 2) := by
    rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour j)) rfl, size_redContent]
    exact ha
  have h := x_mul_passLetters (P := extParams P Lam) (insertBox w 1 z).toSeq hs
    (zero_notMem_of_toSeq hs) (N := Canon.KLR.size g + 2) (by rw [List.length_append]; omega) ha
  rw [← mul_assoc]
  refine (h.symm.trans ?_)
  rw [mul_assoc]
  exact (congrArg (_ * ·) (gapPass_mul_e hj hw z)).trans (by rw [boxJoin_x_mul hsz, mul_assoc])

/-- A crossing of the box behind the first strand passes to the box. -/
theorem gapPass_mul_tau (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) {a : ℕ} (ha : a + 1 < Canon.KLR.size g + 2) (z : Triple g 2) :
    gapPass P Lam μ g * (Canon.KLR.tau (extParams P Lam) _ (a + 1) *
        Canon.KLR.e _ (insertBox w 1 z).toSeq) =
      boxJoin j Lam P μ g
          ((Canon.KLR.tau _ _ a * Canon.KLR.e _ z.toSeq) ⊗ₜ Canon.KLR.e _ w.toSeq) *
        gapPass P Lam μ g := by
  obtain ⟨hs, -⟩ := toSeq_insertBox_one (g := g) hj hw z
  have hlen : (embedSeq (boxColour j) g z).1.length = Canon.KLR.size g + 2 := by
    rw [embedSeq_val, List.length_map, length_colours, z.length_eq]
  have hsz : a + 1 < Canon.KLR.size (embedContent (boxColour j) g 2) := by
    rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour j)) rfl, size_redContent]
    exact ha
  have h := tau_mul_passLetters (P := extParams P Lam) (insertBox w 1 z).toSeq hs
    (zero_notMem_of_toSeq hs) (N := Canon.KLR.size g + 2) (by rw [List.length_append]; omega) ha
  rw [← mul_assoc]
  refine (h.symm.trans ?_)
  rw [mul_assoc]
  exact (congrArg (_ * ·) (gapPass_mul_e hj hw z)).trans (by rw [boxJoin_tau_mul hsz, mul_assoc])

/-- A diagram of the box behind the first strand passes to the box. -/
theorem exists_gapPass_mul_eq (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) (v : Canon.StendhalAlgebra P (boxLabels Lam j) g) :
    ∃ (y : RedAlgebra P (boxLabels Lam j) g) (r : RedAlgebra P Lam (μ + g)),
      cornerValue P (boxLabels Lam j) g y = v ∧
      cornerValue P Lam (μ + g) r = (frame Lam g (isGap_one hj hw)).hom P v ∧
      r * redUnit P Lam (μ + g) = r ∧
      gapPass P Lam μ g * r = boxJoin j Lam P μ g
          ((redUnit P _ g * y * redUnit P _ g) ⊗ₜ Canon.KLR.e _ w.toSeq) *
        gapPass P Lam μ g := by
  set u := redUnit P (boxLabels Lam j) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip j)) w.toSeq with hE
  set M := gapUnit P Lam g w with hM
  set T := gapPass P Lam μ g with hT
  have huu : u * u = u := (isIdempotentElem_redUnit P (boxLabels Lam j) g).eq
  have hEE : E * E = E := Canon.KLR.e_mul_self _ _
  have hTM : T * M = boxJoin j Lam P μ g (u ⊗ₜ E) * T := gapPass_mul_gapUnit hj hw
  have hMU : M * redUnit P Lam (μ + g) = M := (gapUnit_mul_redUnit w).1
  have hMv : cornerValue P Lam (μ + g) M = (frame Lam g (isGap_one hj hw)).unit P :=
    cornerValue_gapUnit _
  induction v using StendhalAlgebra.induction with
  | algebraMap c =>
    refine ⟨c • u, c • M, ?_, ?_, by rw [smul_mul_assoc, hMU], ?_⟩
    · rw [map_smul, hu, cornerValue_redUnit, Algebra.algebraMap_eq_smul_one]
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hMv, Placement.hom_one]
    · rw [mul_smul_comm, hTM, mul_smul_comm, smul_mul_assoc, huu, huu, ← TensorProduct.smul_tmul',
        map_smul, smul_mul_assoc]
  | add a b ha hb =>
    obtain ⟨⟨y, r, h1, h2, h3, h4⟩, ⟨y', r', h1', h2', h3', h4'⟩⟩ := And.intro ha hb
    refine ⟨y + y', r + r', by rw [map_add, h1, h1'], by rw [map_add, h2, h2', map_add],
      by rw [add_mul, h3, h3'], ?_⟩
    rw [mul_add T, h4, h4', mul_add u, add_mul, TensorProduct.add_tmul, map_add, add_mul]
  | mul a b ha hb =>
    obtain ⟨⟨y, r, h1, h2, h3, h4⟩, ⟨y', r', h1', h2', h3', h4'⟩⟩ := And.intro ha hb
    refine ⟨y * u * y', r * r', by rw [hu, cornerValue_mul, h1, h1'], ?_,
      by rw [mul_assoc, h3'], ?_⟩
    · rw [← h3, cornerValue_mul, h2, h2', map_mul]
    · rw [← mul_assoc, h4, mul_assoc, h4', ← mul_assoc, ← boxJoin_mul_tmul, hEE]
      congr 3
      simp only [← mul_assoc]
      rw [mul_assoc (u * y) u u, huu]
  | e z =>
    refine ⟨Canon.KLR.e _ z.toSeq, Canon.KLR.e _ (insertBox w 1 z).toSeq, cornerValue_e z,
      by rw [cornerValue_e, Placement.hom_e, idem_frame], toSeq_mul_redUnit _, ?_⟩
    rw [hu, redUnit_mul_toSeq, toSeq_mul_redUnit]
    exact gapPass_mul_e hj hw z
  | x a =>
    rcases le_or_gt (Canon.KLR.size g + 2) a with ha | ha
    · exact ⟨0, 0, by rw [map_zero, StendhalAlgebra.x_out P _ ha],
        by rw [StendhalAlgebra.x_out P _ ha, map_zero, map_zero], zero_mul _, by simp⟩
    refine ⟨Canon.KLR.x _ _ a, Canon.KLR.x _ _ (a + 1) * M, cornerValue_x a, ?_,
      by rw [mul_assoc, hMU], ?_⟩
    · rw [show Canon.KLR.x (extParams P Lam) (redContent (μ + g) (l + 2)) (a + 1) * M =
          Canon.KLR.x (extParams P Lam) _ (a + 1) * redUnit P Lam (μ + g) * M by
            rw [mul_assoc, hM, (gapUnit_mul_redUnit w).2],
        cornerValue_mul, cornerValue_x, hMv, Placement.hom_x _ _ ha]
      exact congrArg (fun q => StendhalAlgebra.x P Lam (μ + g) q * _) (Nat.add_comm a 1)
    · have hux : u * Canon.KLR.x _ _ a * u = ∑ z : Triple g 2,
          Canon.KLR.x _ _ a * Canon.KLR.e _ z.toSeq := by
        have hcx : u * Canon.KLR.x _ _ a = Canon.KLR.x _ _ a * u := by
          rw [hu, redUnit, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => (Canon.KLR.x_mul_e _ a z.toSeq).symm
        rw [hcx, mul_assoc, huu, hu, redUnit, Finset.mul_sum]
      rw [hux, TensorProduct.sum_tmul, map_sum, Finset.sum_mul, hM, gapUnit, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => gapPass_mul_x hj hw ha z
  | tau a =>
    rcases le_or_gt (Canon.KLR.size g + 2) (a + 1) with ha | ha
    · exact ⟨0, 0, by rw [map_zero, StendhalAlgebra.tau_out P _ ha],
        by rw [StendhalAlgebra.tau_out P _ ha, map_zero, map_zero], zero_mul _, by simp⟩
    refine ⟨Canon.KLR.tau _ _ a, M * Canon.KLR.tau _ _ (a + 1) * M, cornerValue_tau a, ?_,
      by rw [mul_assoc, hMU], ?_⟩
    · rw [show M * Canon.KLR.tau (extParams P Lam) (redContent (μ + g) (l + 2)) (a + 1) * M =
          M * redUnit P Lam (μ + g) * Canon.KLR.tau (extParams P Lam) _ (a + 1) *
            redUnit P Lam (μ + g) * M by
            rw [hMU, mul_assoc _ (redUnit P Lam (μ + g)) M, hM, (gapUnit_mul_redUnit w).2],
        cornerValue_mul, cornerValue_mul, cornerValue_tau, hMv, ← Placement.hom_one,
        ← one_mul (StendhalAlgebra.tau P (boxLabels Lam j) g a), map_mul,
        Placement.hom_tau _ _ ha, Placement.hom_one, mul_assoc]
      exact congrArg (fun q => _ * (StendhalAlgebra.tau P Lam (μ + g) q * _)) (Nat.add_comm a 1)
    · have key : T * (Canon.KLR.tau _ _ (a + 1) * M) =
          boxJoin j Lam P μ g ((Canon.KLR.tau _ _ a * u) ⊗ₜ E) * T := by
        rw [hu, redUnit, Finset.mul_sum, TensorProduct.sum_tmul, map_sum, Finset.sum_mul, hM,
          gapUnit, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => gapPass_mul_tau hj hw ha z
      rw [mul_assoc, ← mul_assoc T, hTM, mul_assoc, key, ← mul_assoc, ← boxJoin_mul_tmul, hEE,
        mul_assoc u]

/-- **The word takes what is killed in the frame to what is killed in the two parts.** -/
theorem gapPass_mul_mem_killed (hj : (j : ℕ) = 1) {w : Triple μ l} {L : List (Option I)}
    (hw : w.1 = none :: L) {R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam j) g)}
    (hmul : ∀ r ∈ R, ∀ b, r * b ∈ R)
    (hR : ∀ v, Canon.TensorProductAlgebra.ofStendhal P (boxLabels Lam j) g v = 0 → v ∈ R)
    {y : Canon.StendhalAlgebra P Lam (μ + g)}
    (hy : y ∈ frameKilled P Lam (R : Set _) (isGap_one hj hw))
    {r : RedAlgebra P Lam (μ + g)} (hr : cornerValue P Lam (μ + g) r = y) :
    (Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)).symm
        (gapPass P Lam μ g * gapUnit P Lam g w * r * redUnit P Lam (μ + g)) ∈
      juxtaposedKilled P Lam j μ g R := by
  set φ := Canon.KLR.weightCast (extParams P Lam) (embedContent_add j μ g)
  set K := juxtaposedKilled P Lam j μ g R
  set U := redUnit P Lam (μ + g) with hU
  set M := gapUnit P Lam g w with hM
  set T := gapPass P Lam μ g with hT
  set u := redUnit P (boxLabels Lam j) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip j)) w.toSeq with hE
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ g).eq
  have hMU : M * U = M := (gapUnit_mul_redUnit w).1
  have hMM : M * M = M := gapUnit_mul_self w
  have hTM : T * M = boxJoin j Lam P μ g (u ⊗ₜ E) * T := gapPass_mul_gapUnit hj hw
  have hfront : ∀ r, φ.symm (T * M * r) = Canon.KLR.concatUnit _ _ _ * φ.symm (T * M * r) :=
    fun r => by
      rw [hTM, boxJoin_tmul, map_mul, map_mul, AlgEquiv.symm_apply_apply, ← mul_assoc, ← mul_assoc,
        Canon.KLR.concatUnit_mul_juxtapose]
  -- what has the value zero
  have hzero : ∀ r, cornerValue P Lam (μ + g) r ∈ violatedPart P Lam →
      φ.symm (T * M * r * U) ∈ K := fun r hr => by
    have h' : U * r * U ∈ blackFirst P Lam (μ + g) ⊔
        (redIdeal P Lam (μ + g)).restrictScalars k :=
      cornerMap_eq_zero_iff.1 ((ofStendhal_cornerValue r).symm.trans hr)
    have e : T * M * r * U = T * M * (U * r * U) := by
      simp only [← mul_assoc]
      rw [mul_assoc T M U, hMU]
    rw [e, hfront, ← mul_one (Canon.KLR.concatUnit _ _ _ * _)]
    refine concatUnit_mul_mem_killed hR ?_ 1
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 h'
    rw [← hpq, mul_add]
    exact Submodule.add_mem_sup (by simpa using mul_mul_mem_blackFirst hp (T * M) 1)
      (Ideal.mul_mem_left _ _ hq)
  have hsub : ∀ {r r'}, cornerValue P Lam (μ + g) r = cornerValue P Lam (μ + g) r' →
      φ.symm (T * M * r' * U) ∈ K → φ.symm (T * M * r * U) ∈ K := fun {r r'} he hr => by
    have := hzero (r - r') (by rw [map_sub, he, sub_self]; exact zero_mem _)
    rw [mul_sub, sub_mul, map_sub] at this
    simpa using add_mem this hr
  suffices h : ∀ y₁ ∈ placedKilled (frame Lam g (isGap_one hj hw)) (R : Set _),
      ∀ r, cornerValue P Lam (μ + g) r = y₁ → φ.symm (T * M * r * U) ∈ K by
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y₁
    have h2 := hzero (r - r₁) (by rw [map_sub, hr, hr₁, add_sub_cancel_left]; exact h₂)
    rw [mul_sub, sub_mul, map_sub] at h2
    simpa using add_mem h2 (h y₁ h₁ r₁ hr₁)
  intro y₁ h₁
  induction h₁ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl | ⟨rb, hrb, rfl⟩⟩ := hy
    · obtain ⟨rz, rfl⟩ := cornerValue_surjective z
      intro r hr
      refine hsub (r' := (U - M) * U * rz) ?_ ?_
      · rw [hr, cornerValue_mul, map_sub, cornerValue_redUnit,
          cornerValue_gapUnit (isGap_one hj hw)]
      · rw [← mul_assoc, ← mul_assoc, mul_sub, mul_assoc T M U, hMU, mul_assoc T M M, hMM,
          sub_self, zero_mul, zero_mul, zero_mul, map_zero]
        exact zero_mem _
    · obtain ⟨rz, rfl⟩ := cornerValue_surjective z
      obtain ⟨x, rx, hx, hrx, -, hpass⟩ := exists_gapPass_mul_eq hj hw rb
      intro r hr
      refine hsub (r' := M * U * rx * U * rz) ?_ ?_
      · rw [hr, cornerValue_mul, cornerValue_mul, cornerValue_gapUnit (isGap_one hj hw), hrx,
          ← Placement.hom_one, ← map_mul, one_mul]
      · have e : T * M * (M * U * rx * U * rz) * U =
            boxJoin j Lam P μ g ((u * x * u) ⊗ₜ E) * (T * U * rz * U) := by
          simp only [← mul_assoc]
          rw [mul_assoc T M M, hMM, mul_assoc T M U, hMU, hTM, mul_assoc _ T rx, hpass,
            ← mul_assoc, ← boxJoin_mul_tmul, ← mul_assoc u (u * x), ← mul_assoc u u x, huu, hE,
            Canon.KLR.e_mul_self]
        rw [e, map_mul, boxJoin_tmul, AlgEquiv.symm_apply_apply]
        refine mul_mem_juxtaposeKilled _ _ (juxtapose_mem_killed (Or.inl
          (mem_boxKilledColours.2 fun c => ?_))) _
        rw [show u * x * u * c = (u * x * u) * u * c by rw [mul_assoc (u * x) u u, huu],
          cornerValue_mul, cornerValue_redUnit_mul_mul, hx]
        exact hmul _ hrb _
  | zero =>
    intro r hr
    exact hzero r (by rw [hr]; exact zero_mem _)
  | add y y' _ _ h h' =>
    intro r hr
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y
    obtain ⟨r₂, hr₂⟩ := cornerValue_surjective y'
    refine hsub (r' := r₁ + r₂) (by rw [hr, map_add, hr₁, hr₂]) ?_
    rw [mul_add, add_mul, map_add]
    exact add_mem (h r₁ hr₁) (h' r₂ hr₂)
  | smul c y _ h =>
    intro r hr
    obtain ⟨r₁, hr₁⟩ := cornerValue_surjective y
    refine hsub (r' := c • r₁) (by rw [hr, map_smul, hr₁]) ?_
    rw [mul_smul_comm, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ c (h r₁ hr₁)

end FloerLinks.Webster.CupFirst

end
