import Canon.FoamCategories.Webster.Proofs.CupFirst.PassLift
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondBox
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The strands beside the box behind a first strand lose nothing

Take the first strand over the box. What the box behind the strand kills goes to what is killed
in the box or among the other strands, and juxtaposed diagrams are free modulo these. So the
box and the strands beside it, below the box in front, are as independent as in a tensor product.

## Main definitions

* `FloerLinks.Webster.CupFirst.secondTensor`: a box and an element above to the bimodule.

## Main results

* `FloerLinks.Webster.CupFirst.map_mkQ_eq_zero_of_secondTensor_eq_zero`: injectivity.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple RedAlgebra redUnit extParams redIdeal blackFirst)
open FloerLinks.Webster.Stendhal (frame frameKilled insertBox boxLabels HasBlackEdges IsBlackAt)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The word of crossings does not depend on the name of the content. -/
theorem weightCast_crossingWord {J : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum J}
    (P : Canon.KLRParameters D k) {α β : J →₀ ℕ} (h : α = β) (L : List ℕ) :
    Canon.KLR.weightCast P h (Canon.KLR.crossingWord P α L) = Canon.KLR.crossingWord P β L := by
  subst h
  rfl

/-- The mask of a block behind one strand. -/
theorem shuffleLetters_gapMask (N q : ℕ) :
    Canon.KLR.shuffleLetters 0 (false :: (List.replicate N true ++ List.replicate q false)) =
      Canon.KLR.passLetters 0 N := by
  rw [Canon.KLR.shuffleLetters, Canon.KLR.shuffleLetters_replicate_append_replicate,
    List.append_nil, List.count_append, List.count_replicate_self, List.count_replicate]
  simp

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fintype I] [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

variable (C Q D w lam) in
/-- A diagram of the box and an element above, in the bimodule below the box in front. -/
def secondTensor :
    Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g ⊗[k]
        TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν →ₗ[k]
      (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν ⊗[k]
        TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) ⧸
          capRelations C Q D w lam (0 : Fin (l + 1)).succ ν :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun r a => (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam
        (0 : Fin (l + 1)).succ))) •
      secondClass C Q D w succ_zero_val
        (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ))
    (fun r r' a => by rw [map_add, add_mul, map_add, smul_add])
    (fun c r a => by rw [map_smul, smul_mul_assoc, map_smul, smul_comm])
    (fun r a a' => by rw [TensorProduct.add_tmul, add_smul])
    fun c r a => by rw [← TensorProduct.smul_tmul', smul_assoc])

omit [Fintype I] in
/-- Its value. -/
theorem secondTensor_tmul
    (r : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g)
    (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) :
    secondTensor C Q D w lam hν hg hQ (r ⊗ₜ a) =
      (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam
          (0 : Fin (l + 1)).succ))) •
        secondClass C Q D w succ_zero_val
          (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := rfl

omit [Fintype I] in
/-- A product below is the action from below, reflected. -/
theorem secondClass_mul
    (z b : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) :
    secondClass C Q D w succ_zero_val (z * b) =
      ((1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lam b) • secondClass C Q D w succ_zero_val z := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk (_ • _)
  refine congrArg Submodule.Quotient.mk ?_
  refine ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_)).symm
  rw [capTensor, capTensor, ← mul_assoc, TensorProductAlgebra.flip_mul (y := b)]
  exact (tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul])

omit [Fintype I] in
/-- Pairs killed in one part go to zero in the box modulo what it kills and the algebra above. -/
theorem sum_mkQ_cornerValue_tmul_eq_zero {ι : Type*} (S : Finset ι)
    (x : ι → RedAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g)
    (b : ι → RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ) μ)
    (h : TensorProduct.map
      ((boxKilledColours hQ.toOther lam (0 : Fin (l + 1)).succ g
          (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam)).toLinearMap).mkQ
      ((restKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ).map
        (embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam)).toLinearMap).mkQ
      (∑ i ∈ S, embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam) (x i) ⊗ₜ[k]
        embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam) (b i)) = 0) :
    ∑ i ∈ S, (boxSubmodule C Q D w lam hg hQ).mkQ (cornerValue hQ.toOther _ g (x i)) ⊗ₜ[k]
      (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther _ μ (b i))) = 0 := by
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam)
  set R := boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ
  set L₁ := Submodule.liftQ
    ((boxKilledColours hQ.toOther lam (0 : Fin (l + 1)).succ g R).map σ.toLinearMap)
    (R.mkQ ∘ₗ cornerValue hQ.toOther _ g ∘ₗ σ.symm.toLinearMap) (by
      rintro _ ⟨z, hz, rfl⟩
      show R.mkQ (cornerValue hQ.toOther _ g (σ.symm (σ z))) = 0
      rw [AlgEquiv.symm_apply_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← mul_one z]
      exact mem_boxKilledColours.1 hz 1) with hL₁
  set f : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ) μ →ₗ[k]
      Canon.TensorProductAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ) μ :=
    (Canon.TensorProductAlgebra.ofStendhal _ _ _).toLinearMap ∘ₗ cornerValue hQ.toOther _ μ with hf
  set L₂ := Submodule.liftQ
    ((restKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ).map ρ.toLinearMap)
    (f ∘ₗ ρ.symm.toLinearMap) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, p', hp', rfl⟩ := Submodule.mem_sup.1 hz
      show f (ρ.symm (ρ (p + p'))) = 0
      rw [AlgEquiv.symm_apply_apply, hf]
      show Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther _ μ (p + p')) = 0
      rw [map_add, map_add, ofStendhal_cornerValue, ofStendhal_cornerValue,
        Canon.Stendhal.cornerMap_eq_zero_of_mem_blackFirst hp,
        Canon.Stendhal.cornerMap_eq_zero_of_mem_redIdeal hp', add_zero]) with hL₂
  set τ := (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 1)).succ)
    hν).symm.toAlgHom.toLinearMap with hτ
  have h2 := congrArg (fun y => TensorProduct.map LinearMap.id τ (TensorProduct.map L₁ L₂ y)) h
  simp only [map_zero, map_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = R.mkQ (cornerValue hQ.toOther _ g (σ.symm (σ (x i)))) ⊗ₜ[k] τ (f (ρ.symm (ρ (b i))))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hf, hτ]
  rfl

omit [Fintype I] in
/-- Colours taken out by the mask of a block behind one strand. -/
theorem leftPart_gapMask {α : Type*} (c : α) (A B : List α) :
    Canon.KLR.leftPart (false :: (List.replicate A.length true ++ List.replicate B.length false))
        (c :: (A ++ B)) = A ∧
      Canon.KLR.rightPart (false :: (List.replicate A.length true ++ List.replicate B.length false))
        (c :: (A ++ B)) = c :: B := by
  induction A with
  | nil =>
    induction B with
    | nil => exact ⟨rfl, rfl⟩
    | cons b B ih =>
      simp only [List.length_nil, List.replicate_zero, List.nil_append, List.length_cons,
        List.replicate_succ, Canon.KLR.leftPart, Canon.KLR.rightPart] at ih ⊢
      exact ⟨ih.1, by simpa using ih.2⟩
  | cons a A ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, Canon.KLR.leftPart,
      Canon.KLR.rightPart] at ih ⊢
    exact ⟨by simpa using ih.1, ih.2⟩

omit [Fintype I] in
/-- Juxtaposed pairs below the passed strand are killed only in one of the parts. -/
theorem map_mkQ_eq_zero_of_mem_killed {ι : Type*} (S : Finset ι) (W'' : Triple μ l)
    (z0 : Triple g 2)
    (x : ι → RedAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g)
    (b : ι → RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ) μ)
    (h : (Canon.KLR.weightCast (extParams hQ.toOther lam)
        (embedContent_add (0 : Fin (l + 1)).succ μ g)).symm
      (∑ i ∈ S, boxJoin (0 : Fin (l + 1)).succ lam hQ.toOther μ g (x i ⊗ₜ b i) *
        (gapPass hQ.toOther lam μ g *
          Canon.KLR.e _ (insertBox (redCons W'') 1 z0).toSeq)) ∈
      juxtaposedKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ g
        (boxSubmodule C Q D w lam hg hQ)) :
    TensorProduct.map
      ((boxKilledColours hQ.toOther lam (0 : Fin (l + 1)).succ g
          (boxSubmodule C Q D w lam hg hQ)).map
        (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam)).toLinearMap).mkQ
      ((restKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ).map
        (embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam)).toLinearMap).mkQ
      (∑ i ∈ S, embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam)
          (x i * Canon.KLR.e _ z0.toSeq) ⊗ₜ[k]
        embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam)
          (b i * Canon.KLR.e _ (redCons W'').toSeq)) = 0 := by
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)).succ lam) with hσ
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)).succ lam) with hρ
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lam)
    (embedContent_add (0 : Fin (l + 1)).succ μ g) with hφ
  obtain ⟨hs, hrest⟩ := toSeq_insertBox_one (g := g) (j := (0 : Fin (l + 1)).succ) succ_zero_val
    (w := redCons W'') rfl z0
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1)).succ) g 2 +
      embedContent (restColour (0 : Fin (l + 1)).succ) μ (l + 1)) :=
    ⟨(insertBox (redCons W'') 1 z0).toSeq.1, by
      rw [embedContent_add]; exact (insertBox (redCons W'') 1 z0).toSeq.2⟩
  have hlenz : (embedSeq (boxColour (0 : Fin (l + 1)).succ) g z0).1.length =
      Canon.KLR.size g + 2 := by
    rw [embedSeq_val, List.length_map, Canon.Stendhal.length_colours, z0.length_eq]
  set m := false :: (List.replicate (Canon.KLR.size g + 2) true ++
    List.replicate (embedSeq (restColour (0 : Fin (l + 1)).succ) μ (redCons W'')).1.tail.length
      false) with hm
  have hp := leftPart_gapMask (Sum.inr 0) (embedSeq (boxColour (0 : Fin (l + 1)).succ) g z0).1
    (embedSeq (restColour (0 : Fin (l + 1)).succ) μ (redCons W'')).1.tail
  rw [hlenz, ← hm, ← hs] at hp
  let f₀ : Canon.KLR.Shuffle _ _ s := ⟨m, by
    rw [← s.length_eq, show s.1 = _ from hs, hm, List.length_cons, List.length_cons,
      List.length_append, List.length_append, List.length_replicate, List.length_replicate, hlenz],
    by rw [show s.1 = (insertBox (redCons W'') 1 z0).toSeq.1 from rfl, hp.1]
       exact (embedSeq (boxColour (0 : Fin (l + 1)).succ) g z0).2⟩
  have hleft : f₀.leftSeq = embedSeq (boxColour (0 : Fin (l + 1)).succ) g z0 :=
    Canon.KLR.Seq.ext hp.1
  have hright : f₀.rightSeq = embedSeq (restColour (0 : Fin (l + 1)).succ) μ (redCons W'') :=
    Canon.KLR.Seq.ext (hp.2.trans hrest.symm)
  have he : Canon.KLR.e (extParams hQ.toOther lam) f₀.leftSeq ⊗ₜ[k]
      Canon.KLR.e (extParams hQ.toOther lam) f₀.rightSeq =
        σ (Canon.KLR.e _ z0.toSeq) ⊗ₜ[k] ρ (Canon.KLR.e _ (redCons W'').toSeq) := by
    rw [hleft, hright, embedSeq, embedSeq, hσ, hρ, embedIso_e, embedIso_e]
  have hW : Canon.KLR.crossingWord (extParams hQ.toOther lam) _
      (Canon.KLR.shuffleLetters 0 f₀.1) * Canon.KLR.e _ s =
      φ.symm (gapPass hQ.toOther lam μ g *
        Canon.KLR.e _ (insertBox (redCons W'') 1 z0).toSeq) := by
    apply φ.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, hφ, weightCast_crossingWord, Canon.KLR.weightCast_e,
      show f₀.1 = m from rfl, hm, shuffleLetters_gapMask]
    rfl
  have hfree := (mem_juxtaposeKilled_single_shuffle
    (X := (boxKilledColours hQ.toOther lam (0 : Fin (l + 1)).succ g
      (boxSubmodule C Q D w lam hg hQ)).map σ.toLinearMap)
    (Y := (restKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ).map ρ.toLinearMap)
    (fun x hx a => by
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := σ.surjective a
      exact ⟨x * a, mul_mem_boxKilledColours hx a, map_mul σ _ _⟩)
    (fun x hx a => by
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := ρ.surjective a
      exact ⟨x * a, one_mul x ▸ mul_mul_mem_restKilled hx 1 a, map_mul ρ _ _⟩) f₀
    (∑ i ∈ S, σ (x i) ⊗ₜ[k] ρ (b i))).1 ?_
  · rw [he, Finset.sum_mul] at hfree
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ, ← map_mul ρ] at hfree
    exact hfree
  refine (congrArg (· ∈ juxtaposedKilled hQ.toOther lam (0 : Fin (l + 1)).succ μ g _) ?_).mp h
  have hTe : gapPass hQ.toOther lam μ g * Canon.KLR.e _ (insertBox (redCons W'') 1 z0).toSeq =
      boxJoin (0 : Fin (l + 1)).succ lam hQ.toOther μ g
        (Canon.KLR.e _ z0.toSeq ⊗ₜ Canon.KLR.e _ (redCons W'').toSeq) *
          gapPass hQ.toOther lam μ g := gapPass_mul_e succ_zero_val rfl z0
  apply φ.injective
  rw [AlgEquiv.apply_symm_apply, he, hW, map_mul φ, AlgEquiv.apply_symm_apply, Finset.sum_mul,
    map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ, ← map_mul ρ, hσ, hρ, hφ, ← boxJoin_tmul,
    hTe, boxJoin_mul_tmul, mul_assoc, ← mul_assoc (boxJoin _ _ _ _ _ (Canon.KLR.e _ _ ⊗ₜ _)),
    ← boxJoin_mul_tmul, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self]

omit [Fintype I] in
/-- **What goes to zero below one arrangement is killed in the box or above.** -/
theorem map_mkQ_eq_zero_of_secondClass (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν)
    (W W'' : Triple μ l) (z0 : Triple g 2)
    (S : Finset (Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g ×
      TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν))
    (h : ∑ i ∈ S, ((TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2 *
            TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
        secondClass C Q D w succ_zero_val (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
              (w := redCons W'') rfl)).hom hQ.toOther i.1 *
            Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W'') 1 z0))) = 0) :
    ∑ i ∈ S, (boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ).mkQ
        (i.1 * Canon.StendhalAlgebra.e hQ.toOther _ z0) ⊗ₜ[k]
      (TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2 *
        TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) = 0 := by
  choose b rb hb hbe hrb hpass hact using fun i : _ × _ =>
    exists_passLift (D := D) hν hg hQ i.2 W W''
  choose y rv hy hrv hrvU hpassv using fun i : _ × _ =>
    exists_gapPass_mul_eq (P := hQ.toOther) (Lam := lam) (μ := μ)
      (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W'') rfl i.1
  set U := redUnit hQ.toOther lam (μ + g) with hU
  set eS := Canon.KLR.e (extParams hQ.toOther lam) (insertBox (redCons W'') 1 z0).toSeq with heS
  set u := redUnit hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g with hu
  set r := ∑ i ∈ S, rb i * U * (rv i * eS) with hr
  have hrU : ∀ i, rb i * U = rb i := fun i => by
    conv_lhs => rw [← hrb i, mul_assoc, (gapUnit_mul_redUnit _).1]
    exact hrb i
  have hclass : secondClass C Q D w succ_zero_val (toBelow C Q w lam _ hν hg hQ
      (cornerValue hQ.toOther lam (μ + g) r)) = 0 := by
    rw [← h, hr, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cornerValue_mul, map_mul (toBelow C Q w lam _ hν hg hQ), hact,
      show rv i * eS = rv i * U * eS by rw [hrvU], cornerValue_mul, hrv, heS, cornerValue_e]
  have h1 := (secondClass_eq_zero_iff succ_zero_val hmod _).1 hclass (leadTriple lam hν W)
  rw [toBelow_mem_boxKilled_second_iff succ_zero_val hν hg hQ] at h1
  have key : ∀ (W₁ : Triple μ (l + 1)) (h₁ : W₁.IsGap (0 : Fin (l + 1)).succ 1),
      W₁ = redCons W → cornerValue hQ.toOther lam (μ + g) r ∈ frameKilled hQ.toOther lam
        (boxRelations C Q D w lam _ hg hQ) h₁ →
      cornerValue hQ.toOther lam (μ + g) r ∈ frameKilled hQ.toOther lam
        (boxRelations C Q D w lam _ hg hQ)
        (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W) rfl) :=
    fun W₁ h₁ e hh => by
      subst e
      exact hh
  have hmem := gapPass_mul_mem_killed (j := (0 : Fin (l + 1)).succ) succ_zero_val
    (w := redCons W) rfl (R := boxSubmodule C Q D w lam hg hQ)
    (fun r hr b => mul_mem_boxSubmodule hg hQ hr b)
    (fun v hv => mem_boxSubmodule_of_ofStendhal_eq_zero hg hQ hv)
    (key _ _ (toTriple_leadTriple hν W) h1) rfl
  have huu : u * u = u := (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq
  have hfree := map_mkQ_eq_zero_of_mem_killed hg hQ S W'' z0 (fun i => u * y i * u) b
    ((congrArg (· ∈ juxtaposedKilled hQ.toOther lam _ μ g _) (congrArg _ ?_)).mp hmem)
  · have h3 := sum_mkQ_cornerValue_tmul_eq_zero hν hg hQ S
      (fun i => u * y i * u * Canon.KLR.e _ z0.toSeq)
      (fun i => b i * Canon.KLR.e _ (redCons W'').toSeq) hfree
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show b i * Canon.KLR.e _ (redCons W'').toSeq = b i by
        rw [← hbe i, mul_assoc, Canon.KLR.e_mul_self], hb,
      mul_assoc (u * y i) u, hu, Canon.Stendhal.redUnit_mul_toSeq,
      show redUnit hQ.toOther _ g * y i * Canon.KLR.e _ z0.toSeq =
          redUnit hQ.toOther _ g * y i * redUnit hQ.toOther _ g * Canon.KLR.e _ z0.toSeq by
        rw [mul_assoc _ (redUnit hQ.toOther _ g) (Canon.KLR.e _ _),
          Canon.Stendhal.redUnit_mul_toSeq],
      cornerValue_mul, cornerValue_redUnit_mul, hy, cornerValue_e]
  rw [hr, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hMrb : gapUnit hQ.toOther lam g (redCons W) * rb i = rb i := by
    conv_lhs => rw [← hrb i, ← mul_assoc, ← mul_assoc, gapUnit_mul_self]
    exact hrb i
  rw [hrU, mul_assoc (_ * _) _ U, mul_assoc (rb i) _ U, mul_assoc (rv i) eS U, heS,
    Canon.Stendhal.toSeq_mul_redUnit, mul_assoc _ _ (rb i * _), ← mul_assoc _ (rb i) (rv i * _),
    hMrb, ← mul_assoc _ (rb i), hpass, mul_assoc (boxJoin _ _ _ _ _ _) _ (rv i * _),
    ← mul_assoc _ (rv i), hpassv, mul_assoc (boxJoin _ _ _ _ _ _) _ (Canon.KLR.e _ _),
    ← mul_assoc (boxJoin _ _ _ _ _ _), ← boxJoin_mul_tmul, ← mul_assoc u (u * y i) u,
    ← mul_assoc u u (y i), huu,
    show b i * Canon.KLR.e _ (redCons W'').toSeq = b i by
      rw [← hbe i, mul_assoc, Canon.KLR.e_mul_self]]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box in front keeps an arrangement it has. -/
theorem frontSecond_mul_e (W : Triple μ l) (s : Triple g 2) :
    frontSecond C Q w lam hν hg hQ * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W) 0 s)) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W) 0 s)) := by
  rw [frontSecond, ← map_mul, Finset.sum_mul]
  refine congrArg _ ((Finset.sum_eq_single W (fun W' _ hne => ?_)
    fun h => absurd (Finset.mem_univ W) h).trans ?_)
  · rw [← Canon.Stendhal.Placement.sum_idem, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [Stendhal.idem_frame]
    refine Canon.StendhalAlgebra.e_mul_of_ne _ _ fun e => hne ?_
    have e' := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) e
    simp only [Stendhal.insertBox_val, List.take_zero, List.nil_append,
      List.drop_zero] at e'
    have h2 := (List.append_inj e' (by rw [s.length_eq, s'.length_eq])).2
    exact Triple.ext (List.cons.inj h2).2
  · rw [← Stendhal.idem_frame (h := isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))]
    exact Canon.Stendhal.Placement.unit_mul_idem _ _ s

omit [Fintype I] in
/-- A box with red edges behind a first strand has the box in front. -/
theorem exists_insertBox_eq (W : Triple μ l) {z : Triple g 2}
    (hz : ¬ (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z)) :
    ∃ s : Triple g 2, insertBox (redCons W) 1 z = insertBox (redCons W) 0 s := by
  obtain ⟨L, hL⟩ : ∃ L, z.1 = L ++ [none] := by
    rcases z.1.eq_nil_or_concat' with h | ⟨L, o, h⟩
    · simpa [h] using z.length_eq
    rcases o with _ | i
    · exact ⟨L, h⟩
    · have := z.length_eq
      rw [h, List.length_append, List.length_singleton] at this
      refine absurd (Or.inr ⟨i, ?_⟩) hz
      rw [h, show Canon.KLR.size g + 2 - 1 = L.length by omega]
      simp
  refine ⟨⟨none :: L, ?_⟩, Triple.ext ?_⟩
  · rw [← z.2, hL]
    exact Multiset.coe_eq_coe.2 (List.perm_append_singleton none L).symm
  · show (redCons W).1.take 1 ++ z.1 ++ (redCons W).1.drop 1 = [] ++ (none :: L) ++ (none :: W.1)
    simp [hL, redCons]

omit [Fintype I] in
/-- **Strands beside the box behind a first strand lose nothing.** -/
theorem map_mkQ_eq_zero_of_secondTensor_eq_zero
    (hmod : HasCapModules C Q D w lam (0 : Fin (l + 1)).succ ν)
    {c : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g ⊗[k]
      TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν}
    (h : secondTensor C Q D w lam hν hg hQ c = 0) :
    TensorProduct.map (boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ).mkQ
      LinearMap.id c = 0 := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset c
  set R := boxSubmodule C Q D w lam (j := (0 : Fin (l + 1)).succ) hg hQ
  have hA := one_eq_sum_leadTriple (lam := lam) (μ := μ) hν hQ
  have key : ∀ W W'' z0, ∑ i ∈ S, R.mkQ (i.1 * Canon.StendhalAlgebra.e hQ.toOther _ z0) ⊗ₜ[k]
      (TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2 *
        TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) = 0 := fun W W'' z0 => by
    by_cases hz : IsBlackAt 0 z0 ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z0
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).2
        (hasBlackEdges_boxRelations hg hQ i.1 z0 hz), TensorProduct.zero_tmul]
    refine map_mkQ_eq_zero_of_secondClass hν hg hQ hmod W W'' z0 S ?_
    obtain ⟨s, hs⟩ := exists_insertBox_eq W'' hz
    have h' := congrArg (fun y => ((TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1) ⊗ₜ[k]
      TensorProductAlgebra.flip Q lam (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W'') 1 z0)))) • y) h
    simp only [smul_zero, map_sum, secondTensor_tmul, Finset.smul_sum] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun i _ => ?_
    set e := toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
      (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W'') 1 z0)) with he
    have hsplit : ∀ a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν,
        ∀ x : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ),
        (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam
          (0 : Fin (l + 1)).succ))) * (1 ⊗ₜ[k] x) = a ⊗ₜ[k] x := fun a x =>
      (tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul, mul_one])
    have hcomm : (TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 ⊗ₜ[k]
          TensorProductAlgebra.flip Q lam e) * (i.2 ⊗ₜ[k] 1) =
        ((TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2) ⊗ₜ[k]
            (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) *
          (1 ⊗ₜ[k] TensorProductAlgebra.flip Q lam e) := by
      rw [hsplit]
      exact (tmul_mul_tmul_eq _ _ _ _).trans (by rw [mul_one])
    rw [smul_smul, hcomm, ← smul_smul, ← secondClass_mul,
      mul_assoc (secondHom C Q w lam hν hg hQ _),
      he, hs, frontSecond_mul_e, ← hs]
    rw [show (TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2 *
        TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ)) =
      ((TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2) ⊗ₜ[k] 1) *
        (TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1 ⊗ₜ[k] 1) from
      ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul])).symm, ← smul_smul,
      secondClass_idem succ_zero_val hν hg hQ, map_mul (toBelow C Q w lam _ hν hg hQ)]
    have hz : secondHom C Q w lam hν hg hQ i.1 * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W'') 1 z0)) =
        toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          ((frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
            (w := redCons W'') rfl)).hom hQ.toOther i.1 *
              Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W'') 1 z0)) := by
      rw [secondHom, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul,
        LinearMap.sum_apply, Finset.sum_mul]
      refine congrArg _ (Finset.sum_eq_single W'' (fun W' _ hne => ?_)
        fun h => absurd (Finset.mem_univ W'') h)
      show (frame lam g (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
        (w := redCons W') rfl)).hom hQ.toOther i.1 * _ = 0
      rw [← mul_one i.1, map_mul, Canon.Stendhal.Placement.hom_one, mul_assoc,
        ← Canon.Stendhal.Placement.sum_idem, Finset.sum_mul,
        Finset.sum_eq_zero fun z _ => ?_, mul_zero]
      rw [Stendhal.idem_frame]
      refine Canon.StendhalAlgebra.e_mul_of_ne _ _ fun e => hne ?_
      have e' := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) e
      simp only [Stendhal.insertBox_val, redCons, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.cons_append,
        List.cons.injEq, true_and] at e'
      exact Triple.ext (List.append_inj e' (by simp [z.length_eq, z0.length_eq])).2
    refine congrArg (_ • ·) ?_
    rw [hz, ← map_mul (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ)]
    refine congrArg (secondClass C Q D w succ_zero_val) ?_
    rw [← tailBelow_unit hν hg hQ W'', ← Canon.Stendhal.Placement.hom_one,
      tailBelow_frame_hom hν hg hQ W'', ← map_mul, ← mul_assoc,
      ← map_mul ((frame lam g _).hom hQ.toOther), one_mul]
  rw [map_sum]
  calc ∑ i ∈ S, TensorProduct.map R.mkQ LinearMap.id (i.1 ⊗ₜ[k] i.2)
      = ∑ i ∈ S, ∑ W, ∑ W'', ∑ z0, R.mkQ (i.1 * Canon.StendhalAlgebra.e hQ.toOther _ z0) ⊗ₜ[k]
          (TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * i.2 *
            TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) :=
        Finset.sum_congr rfl fun i _ => by
          simp only [← TensorProduct.sum_tmul, ← map_sum, ← Finset.mul_sum,
            Canon.StendhalAlgebra.sum_e, mul_one, ← TensorProduct.tmul_sum,
            TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
          refine congrArg (_ ⊗ₜ[k] ·) (Eq.trans ?_ (Finset.sum_congr rfl fun a _ =>
            Finset.mul_sum _ _ _))
          refine Eq.trans ?_ (Finset.sum_congr rfl fun a _ => congrArg (_ * ·) hA)
          simp only [mul_one]
          exact (one_mul i.2).symm.trans ((congrArg (· * i.2) hA).trans (Finset.sum_mul _ _ _))
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun W'' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun z0 _ => key W W'' z0

end FloerLinks.Webster.CupFirst

end
