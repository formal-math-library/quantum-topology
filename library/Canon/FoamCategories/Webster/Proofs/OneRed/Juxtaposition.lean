/-
Lemmas only: juxtaposition with black strands on the right of one red strand has a right
splitting.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerInduction
import Canon.FoamCategories.Webster.Proofs.OneRed.Layer
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.Layer
import Canon.FoamCategories.Webster.Proofs.StandardTransfer
import Canon.Lemmas.FloerLinks.Webster.InducedOuter
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedSerre
import Mathlib.Data.Bool.Count

/-!
# Black strands on the right of a red strand

`juxtaposeRight` places a diagram of a quiver Hecke algebra on the right of one with a red strand.
The algebra with a red strand is the quiver Hecke algebra of the extended datum modulo the central
dot on the red strand, so the bases of the quiver Hecke algebras on shuffles descend to it.

## Main results

* `FloerLinks.Webster.OneRed.juxtaposeRight_mem_degreePiece`
* `FloerLinks.Webster.OneRed.exists_juxtaposeRight_split`: homogeneous elements split
  `B (φ 1)` as a right module.
* `FloerLinks.Webster.OneRed.exists_e_mul_juxtaposeRight_sub_mem`: up to what passes a left
  block that ends black, the corner of a layer is the layer algebra.
-/

noncomputable section

open Canon Canon.Stendhal MulOpposite
open scoped TensorProduct

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

namespace FloerLinks.Webster.OneRed

open scoped Classical

universe u v

section cast

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {N N' : I →₀ ℕ} (h : N = N')

/-- Algebras of equal weights. -/
def castEquiv : KLR.KLRAlgebra P N ≃ₐ[k] KLR.KLRAlgebra P N' := h ▸ AlgEquiv.refl

/-- The idempotent of a sequence, of an equal weight. -/
lemma castEquiv_e (s : KLR.Seq N) :
    castEquiv P h (KLR.e P s) = KLR.e P ⟨s.1, s.2.trans (congrArg _ h)⟩ := by
  subst h; rfl

/-- A dot, of an equal weight. -/
lemma castEquiv_x (a : ℕ) : castEquiv P h (KLR.x P N a) = KLR.x P N' a := by
  subst h; rfl

/-- A crossing, of an equal weight. -/
lemma castEquiv_tau (a : ℕ) : castEquiv P h (KLR.tau P N a) = KLR.tau P N' a := by
  subst h; rfl

end cast

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν ν' : I →₀ ℕ)

/-- The black colours among those of the extended datum. -/
abbrev blackColour : I ↪ I ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩

/-- The colour content with black strands added on the right. -/
lemma redContent_add :
    redContent ν 1 + ν'.mapDomain Sum.inl = redContent (ν + ν') 1 := by
  rw [redContent, redContent, Finsupp.mapDomain_add]
  abel

/-- The extended algebra of the joint content, on the algebra with a red strand. -/
def jointMap : KLR.KLRAlgebra (extParams P lam) (redContent ν 1 + ν'.mapDomain Sum.inl) →ₐ[k]
    StendhalAlgebra P lam (ν + ν') :=
  (oneRedMap (ν + ν') P lam).comp (castEquiv (extParams P lam) (redContent_add ν ν')).toAlgHom

/-- The black colour sequences among those of the extended datum. -/
def blackSeq : KLR.Seq ν' ≃ KLR.Seq (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ)) :=
  KLR.seqEquiv blackColour rfl

/-- The colours of a black sequence. -/
lemma blackSeq_val (s : KLR.Seq ν') : (blackSeq ν' s).1 = s.1.map Sum.inl :=
  KLR.seqEquiv_val blackColour rfl s

/-- The extended algebra of black strands is the algebra of the black strands. -/
def unlabel : KLR.KLRAlgebra (extParams P lam) (ν'.mapDomain Sum.inl) →ₐ[k] KLR.KLRAlgebra P ν' :=
  (KLR.relabel (extParams P lam) blackColour (ν := ν') rfl).symm.toAlgHom

/-- The value on an idempotent. -/
lemma unlabel_e (s : KLR.Seq ν') :
    unlabel P lam ν' (KLR.e (extParams P lam) (blackSeq ν' s)) = KLR.e P s :=
  (congrArg (KLR.relabel (extParams P lam) blackColour (ν := ν') rfl).symm
    (KLR.relabel_e _ _ _ s).symm).trans (AlgEquiv.symm_apply_apply _ _)

/-- The value on a dot. -/
lemma unlabel_x (a : ℕ) : unlabel P lam ν' (KLR.x _ _ a) = KLR.x P ν' a :=
  (congrArg (KLR.relabel (extParams P lam) blackColour (ν := ν') rfl).symm
    (KLR.relabel_x _ _ _ a).symm).trans (AlgEquiv.symm_apply_apply _ _)

/-- The value on a crossing. -/
lemma unlabel_tau (a : ℕ) : unlabel P lam ν' (KLR.tau _ _ a) = KLR.tau P ν' a :=
  (congrArg (KLR.relabel (extParams P lam) blackColour (ν := ν') rfl).symm
    (KLR.relabel_tau _ _ _ a).symm).trans (AlgEquiv.symm_apply_apply _ _)

/-- The extended algebras of the two blocks, on the algebras with and without a red strand. -/
def factorMap : KLR.KLRAlgebra (extParams P lam) (redContent ν 1) ⊗[k]
      KLR.KLRAlgebra (extParams P lam) (ν'.mapDomain Sum.inl) →ₐ[k]
    StendhalAlgebra P lam ν ⊗[k] KLR.KLRAlgebra P ν' :=
  Algebra.TensorProduct.map (oneRedMap ν P lam) (unlabel P lam ν')

/-- Juxtaposition with black strands on the right. -/
def juxtaposeRight : StendhalAlgebra P lam ν ⊗[k] KLR.KLRAlgebra P ν' →ₙₐ[k]
    StendhalAlgebra P lam (ν + ν') :=
  (StendhalAlgebra.juxtapose P (ℓ := 1) (m := 0) lam ν ν').comp
    (Algebra.TensorProduct.map (AlgHom.id k _)
      (StendhalAlgebra.ofKLR P ν' fun b => lam (Fin.natAdd 1 b))).toNonUnitalAlgHom

/-- A triple followed by black strands. -/
abbrev appendTriple (w : Triple ν 1) (t : KLR.Seq ν') : Triple (ν + ν') 1 :=
  w.append (Triple.ofSeq t)

variable {P lam ν ν'}

/-- The value on a pair of idempotents. -/
lemma juxtaposeRight_e (w : Triple ν 1) (t : KLR.Seq ν') :
    juxtaposeRight P lam ν ν' (StendhalAlgebra.e P lam w ⊗ₜ KLR.e P t) =
      StendhalAlgebra.e P lam (appendTriple ν ν' w t) := by
  show StendhalAlgebra.juxtapose P (ℓ := 1) (m := 0) lam ν ν'
    (_ ⊗ₜ StendhalAlgebra.ofKLR P ν' _ _) = _
  rw [StendhalAlgebra.ofKLR_e]
  exact StendhalAlgebra.juxtapose_e P (ℓ := 1) (m := 0) lam ν ν' w _

/-- The map of extended algebras is onto. -/
lemma oneRedMap_surjective (μ : I →₀ ℕ) : Function.Surjective (oneRedMap μ P lam) := fun r => by
  induction r using StendhalAlgebra.induction with
  | algebraMap c => exact ⟨_, AlgHom.commutes _ c⟩
  | add a b ha hb =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro ha hb
    exact ⟨a + b, map_add _ _ _⟩
  | mul a b ha hb =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro ha hb
    exact ⟨a * b, map_mul _ _ _⟩
  | e w => exact ⟨_, by rw [oneRedMap_e, Triple.ofRedSeq_toSeq]⟩
  | x a => exact ⟨_, oneRedMap_x P lam a⟩
  | tau a => exact ⟨_, oneRedMap_tau P lam a⟩

/-- The dot on the red strand has the value zero. -/
lemma oneRedMap_redDot (μ : I →₀ ℕ) : oneRedMap μ P lam (redDot P lam μ 0) = 0 := by
  rw [redDot, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_mul, oneRedMap_x, oneRedMap_e]
  have hmem : Sum.inr 0 ∈ s.1 := by
    rw [← Multiset.mem_coe, s.2, toMultiset_redContent]
    simp
  obtain ⟨l₁, l₂, hl₁, hs⟩ : ∃ l₁ l₂, Sum.inr 0 ∉ l₁ ∧ s.1 = l₁ ++ Sum.inr 0 :: l₂ := by
    obtain ⟨l₁, l₂, h, hl₁⟩ := List.eq_append_cons_of_mem hmem
    exact ⟨l₁, l₂, hl₁, h⟩
  refine StendhalAlgebra.x_red P lam (l₁ := l₁.map strandOfColour)
    (l₂ := l₂.map strandOfColour) (by simp [hs, strandOfColour]) ?_
  rw [hs, List.idxOf_append_of_notMem hl₁, List.idxOf_cons_self, List.length_map, Nat.add_zero]

/-- The kernel consists of the multiples of the dot on the red strand. -/
lemma exists_eq_mul_redDot (μ : I →₀ ℕ) {r : RedAlgebra P lam μ}
    (hr : oneRedMap μ P lam r = 0) : ∃ b, r = b * redDot P lam μ 0 := by
  have key : ∀ r : RedAlgebra P lam μ,
      (redEmbedding P lam μ (oneRedMap μ P lam r)).val = redQuotientMap P lam μ r := fun r => by
    have h1 : redUnit P lam μ = 1 := by
      rw [redUnit, ← KLR.sum_e]
      refine Fintype.sum_bijective _ ⟨Triple.toSeq_injective, fun s => ?_⟩ _ _ fun _ => rfl
      exact ⟨Triple.ofRedSeq s,
        Triple.ofRedSeq_bijective.injective (Triple.ofRedSeq_toSeq _)⟩
    have hval : ∀ y : RedAlgebra P lam μ, (IsIdempotentElem.Corner.mk'
        (isIdempotentElem_quotient_redUnit P lam μ) (redQuotientMap P lam μ y)).val =
          redQuotientMap P lam μ y := fun y => by
      rw [IsIdempotentElem.Corner.val_mk', h1, map_one, one_mul, mul_one]
    induction r using KLR.induction with
    | algebraMap c =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, IsIdempotentElem.Corner.val_algebraMap,
        h1, map_one, Algebra.algebraMap_eq_smul_one]
    | e s =>
      rw [oneRedMap_e]
      refine (congrArg IsIdempotentElem.Corner.val (StendhalAlgebra.lift_mk _ _ _)).trans ?_
      rw [val_redGen_e]
      exact congrArg (fun t => redQuotientMap P lam μ (KLR.e _ t))
        (Triple.ofRedSeq_bijective.injective (Triple.ofRedSeq_toSeq _))
    | x a =>
      rw [oneRedMap_x]
      exact (congrArg IsIdempotentElem.Corner.val (StendhalAlgebra.lift_mk _ _ _)).trans (hval _)
    | tau a =>
      rw [oneRedMap_tau]
      exact (congrArg IsIdempotentElem.Corner.val (StendhalAlgebra.lift_mk _ _ _)).trans (hval _)
    | add a b ha hb => simp only [map_add, IsIdempotentElem.Corner.val_add, ha, hb]
    | mul a b ha hb => simp only [map_mul, IsIdempotentElem.Corner.val_mul, ha, hb]
  have hmem : r ∈ redIdeal P lam μ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (key r).symm.trans (by rw [hr, map_zero]; rfl)
  rw [redIdeal, Set.range_unique, Ideal.mem_span_singleton'] at hmem
  obtain ⟨b, hb⟩ := hmem
  exact ⟨b, hb.symm⟩

/-- The joint map on an idempotent of two blocks. -/
lemma jointMap_e_append (s : KLR.Seq (redContent ν 1))
    (t : KLR.Seq ν') :
    jointMap P lam ν ν' (KLR.e (extParams P lam) (s.append (blackSeq ν' t))) =
      StendhalAlgebra.e P lam (appendTriple ν ν' (Triple.ofRedSeq s) t) := by
  show oneRedMap (ν + ν') P lam (castEquiv _ _ _) = _
  rw [castEquiv_e, oneRedMap_e]
  refine congrArg _ (Triple.ext ?_)
  simp [blackSeq_val, strandOfColour, Function.comp_def]

/-- The maps of the two blocks and of the joint content agree on juxtapositions. -/
lemma jointMap_juxtapose (z : KLR.KLRAlgebra (extParams P lam) (redContent ν 1) ⊗[k]
    KLR.KLRAlgebra (extParams P lam) (ν'.mapDomain Sum.inl)) :
    jointMap P lam ν ν' (KLR.juxtapose (extParams P lam) _ _ z) =
      juxtaposeRight P lam ν ν' (factorMap P lam ν ν' z) := by
  set J := KLR.juxtapose (extParams P lam) (redContent ν 1) (ν'.mapDomain Sum.inl)
  set π := Placement.left ν ν' (ℓ := 1) (m := 0) lam
  set π' := Placement.right ν ν' (ℓ := 1) (m := 0) lam
  have he : ∀ s t, jointMap P lam ν ν' (J (KLR.e _ s ⊗ₜ KLR.e _ t)) =
      juxtaposeRight P lam ν ν' (factorMap P lam ν ν' (KLR.e _ s ⊗ₜ KLR.e _ t)) := fun s t => by
    obtain ⟨t, rfl⟩ := (blackSeq ν').surjective t
    rw [KLR.juxtapose_e, jointMap_e_append, factorMap, Algebra.TensorProduct.map_tmul,
      oneRedMap_e, unlabel_e, juxtaposeRight_e]
  have hone : jointMap P lam ν ν' (J (1 ⊗ₜ 1)) =
      juxtaposeRight P lam ν ν' (factorMap P lam ν ν' (1 ⊗ₜ 1)) := by
    rw [← KLR.sum_e (extParams P lam) (ν := redContent ν 1),
      ← KLR.sum_e (extParams P lam) (ν := ν'.mapDomain Sum.inl)]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, he]
  have hunit : jointMap P lam ν ν' (KLR.concatUnit (extParams P lam) _ _) = π.unit P := by
    rw [← KLR.juxtapose_one]
    refine hone.trans ?_
    rw [factorMap, Algebra.TensorProduct.map_tmul, map_one, map_one]
    show π.hom P 1 * π'.hom P (StendhalAlgebra.ofKLR P ν' _ 1) = _
    rw [map_one (StendhalAlgebra.ofKLR P ν' _), π.hom_one, π'.hom_one]
    exact (congrArg (π.unit P * ·)
      (Placement.unit_left_eq_unit_right ν ν' (ℓ := 1) (m := 0) lam P).symm).trans
        (π.unit_mul_unit P)
  have hx : ∀ a, jointMap P lam ν ν' (KLR.x _ _ a) = StendhalAlgebra.x P lam (ν + ν') a :=
    fun a => by
      show oneRedMap (ν + ν') P lam (castEquiv _ _ _) = _
      rw [castEquiv_x, oneRedMap_x]
  have htau : ∀ a, jointMap P lam ν ν' (KLR.tau _ _ a) = StendhalAlgebra.tau P lam (ν + ν') a :=
    fun a => by
      show oneRedMap (ν + ν') P lam (castEquiv _ _ _) = _
      rw [castEquiv_tau, oneRedMap_tau]
  have hsize : KLR.size (redContent ν 1) = KLR.size ν + 1 := size_redContent ν 1
  have hsize' : KLR.size (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ)) = KLR.size ν' :=
    (KLR.size_eq_of_mapDomain_eq blackColour (ν := ν') rfl).symm
  have hleft : ∀ a : StendhalAlgebra P lam ν,
      juxtaposeRight P lam ν ν' (a ⊗ₜ 1) = π.hom P a * π.unit P := fun a => by
    show π.hom P a * π'.hom P (StendhalAlgebra.ofKLR P ν' _ 1) = _
    rw [map_one, π'.hom_one]
    exact congrArg (π.hom P a * ·)
      (Placement.unit_left_eq_unit_right ν ν' (ℓ := 1) (m := 0) lam P).symm
  have hright : ∀ b : KLR.KLRAlgebra P ν', juxtaposeRight P lam ν ν' (1 ⊗ₜ b) =
      π.unit P * π'.hom P (StendhalAlgebra.ofKLR P ν' _ b) := fun b => by
    show π.hom P 1 * _ = _
    rw [π.hom_one]
    rfl
  have hcomm : ∀ y : KLR.KLRAlgebra (extParams P lam) _,
      y * KLR.concatUnit (extParams P lam) (redContent ν 1) (ν'.mapDomain Sum.inl) =
        KLR.concatUnit (extParams P lam) _ _ * y →
      jointMap P lam ν ν' y * π.unit P = π.unit P * jointMap P lam ν ν' y := fun y h => by
    rw [← hunit, ← map_mul, h, map_mul]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul a b =>
    have split : ∀ a b, (a ⊗ₜ[k] b : KLR.KLRAlgebra (extParams P lam) (redContent ν 1) ⊗[k]
        KLR.KLRAlgebra (extParams P lam) (ν'.mapDomain Sum.inl)) = (a ⊗ₜ 1) * (1 ⊗ₜ b) :=
      fun a b => by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [split, map_mul, map_mul, map_mul, map_mul]
    congr 1
    · induction a using KLR.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
        simp only [map_smul, hone]
      | e s =>
        rw [← KLR.sum_e (extParams P lam) (ν := ν'.mapDomain Sum.inl)]
        simp only [TensorProduct.tmul_sum, map_sum, he]
      | x p =>
        rcases lt_or_ge p (KLR.size (redContent ν 1)) with hp | hp
        · rw [KLR.juxtapose_x_one _ hp, map_mul, hx, hunit, factorMap,
            Algebra.TensorProduct.map_tmul, oneRedMap_x, map_one, hleft,
            show π.hom P (StendhalAlgebra.x P lam ν p) =
              StendhalAlgebra.x P lam (ν + ν') (π.offset + p) * π.unit P from
              π.hom_x P (by omega), mul_assoc, π.unit_mul_unit]
          simp [π, Placement.left]
        · simp [KLR.x_out _ hp]
      | tau p =>
        rcases lt_or_ge (p + 1) (KLR.size (redContent ν 1)) with hp | hp
        · rw [KLR.juxtapose_tau_one _ hp, map_mul, htau, hunit, factorMap,
            Algebra.TensorProduct.map_tmul, oneRedMap_tau, map_one, hleft,
            show π.hom P (StendhalAlgebra.tau P lam ν p) =
              StendhalAlgebra.tau P lam (ν + ν') (π.offset + p) * π.unit P from
              π.hom_tau P (by omega), mul_assoc, π.unit_mul_unit]
          simp [π, Placement.left]
        · simp [KLR.tau_out _ hp]
      | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
      | mul p q hp hq =>
        rw [show (p * q) ⊗ₜ[k] (1 : KLR.KLRAlgebra (extParams P lam) (ν'.mapDomain Sum.inl)) =
          (p ⊗ₜ 1) * (q ⊗ₜ 1) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        simp only [map_mul, hp, hq]
    · induction b using KLR.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
        simp only [map_smul, hone]
      | e t =>
        rw [← KLR.sum_e (extParams P lam) (ν := redContent ν 1)]
        simp only [TensorProduct.sum_tmul, map_sum, he]
      | x p =>
        rcases lt_or_ge p (KLR.size (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ))) with hp | hp
        · rw [KLR.juxtapose_one_x, map_mul, hx, hunit, factorMap, hsize,
            Algebra.TensorProduct.map_tmul, map_one, unlabel_x,
            hright, StendhalAlgebra.ofKLR_x, π'.hom_x P (by omega)]
          set y := StendhalAlgebra.x P lam (ν + ν') (KLR.size ν + 1 + p)
          have h2 : y * π.unit P = π.unit P * y := by
            simpa only [hx] using hcomm _ (KLR.x_mul_concatUnit _ _ _ _)
          show y * π.unit P = π.unit P * (y * π'.unit P)
          rw [show π'.unit P = π.unit P from
            (Placement.unit_left_eq_unit_right ν ν' (ℓ := 1) (m := 0) lam P).symm, ← mul_assoc,
            ← h2, mul_assoc, π.unit_mul_unit]
        · simp [KLR.x_out _ hp]
      | tau p =>
        rcases lt_or_ge (p + 1) (KLR.size (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ))) with hp | hp
        · rw [KLR.juxtapose_one_tau, map_mul, htau, hunit, factorMap, hsize,
            Algebra.TensorProduct.map_tmul, map_one, unlabel_tau,
            hright, StendhalAlgebra.ofKLR_tau, π'.hom_tau P (by omega)]
          set y := StendhalAlgebra.tau P lam (ν + ν') (KLR.size ν + 1 + p)
          have h2 : y * π.unit P = π.unit P * y := by
            simpa only [htau] using hcomm _ (KLR.tau_mul_concatUnit _ _ _ (by omega))
          show y * π.unit P = π.unit P * (y * π'.unit P)
          rw [show π'.unit P = π.unit P from
            (Placement.unit_left_eq_unit_right ν ν' (ℓ := 1) (m := 0) lam P).symm, ← mul_assoc,
            ← h2, mul_assoc, π.unit_mul_unit]
        · simp [KLR.tau_out _ hp]
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
      | mul p q hp hq =>
        rw [show (1 : KLR.KLRAlgebra (extParams P lam) (redContent ν 1)) ⊗ₜ[k] (p * q) =
          (1 ⊗ₜ p) * (1 ⊗ₜ q) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        simp only [map_mul, hp, hq]

variable (P lam ν ν') in
/-- The maps of the two blocks are onto. -/
lemma factorMap_surjective : Function.Surjective (factorMap P lam ν ν') :=
  TensorProduct.map_surjective (oneRedMap_surjective ν)
    (KLR.relabel (extParams P lam) blackColour (ν := ν') rfl).symm.surjective

variable (P lam) in
/-- The dot on the red strand absorbs an idempotent to the dot in its position. -/
lemma redDot_mul_e (μ : I →₀ ℕ) (s : KLR.Seq (redContent μ 1)) :
    redDot P lam μ 0 * KLR.e (extParams P lam) s =
      KLR.x _ _ (s.1.idxOf (Sum.inr 0)) * KLR.e (extParams P lam) s := by
  rw [redDot, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [mul_assoc, KLR.e_mul_self]
  · intro t _ h
    rw [mul_assoc, KLR.e_mul_of_ne _ h, mul_zero]
  · simp

variable (P lam ν ν') in
/-- The dot on the red strand of the joint content, cut to the two blocks, is that of the left
block. -/
lemma castEquiv_juxtapose_redDot :
    castEquiv (extParams P lam) (redContent_add ν ν')
        (KLR.juxtapose (extParams P lam) (redContent ν 1) _ (redDot P lam ν 0 ⊗ₜ 1)) =
      redDot P lam (ν + ν') 0 * castEquiv (extParams P lam) (redContent_add ν ν')
        (KLR.concatUnit (extParams P lam) _ _) := by
  rw [← mul_one (redDot P lam ν 0), ← KLR.sum_e (extParams P lam) (ν := redContent ν 1),
    ← KLR.sum_e (extParams P lam) (ν := ν'.mapDomain (Sum.inl : I → I ⊕ ℕ)),
    show KLR.concatUnit (extParams P lam) (redContent ν 1) (ν'.mapDomain Sum.inl) =
      ∑ s : KLR.Seq (redContent ν 1), ∑ t : KLR.Seq (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ)),
        KLR.e (extParams P lam) (s.append t) from rfl]
  simp only [Finset.mul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hmem : Sum.inr 0 ∈ s.1 := by
    rw [← Multiset.mem_coe, s.2, toMultiset_redContent]
    simp
  rw [redDot_mul_e, castEquiv_e, redDot_mul_e, show (KLR.x (extParams P lam) (redContent ν 1)
      (s.1.idxOf (Sum.inr 0)) * KLR.e (extParams P lam) s) ⊗ₜ[k] KLR.e (extParams P lam) t =
      (KLR.x (extParams P lam) (redContent ν 1) (s.1.idxOf (Sum.inr 0)) ⊗ₜ 1) *
        (KLR.e (extParams P lam) s ⊗ₜ KLR.e (extParams P lam) t) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
    map_mul (KLR.juxtapose _ _ _), KLR.juxtapose_x_one _ (s.length_eq ▸
      List.idxOf_lt_length_of_mem hmem), KLR.juxtapose_e, mul_assoc,
    KLR.concatUnit_mul_e_append, map_mul, castEquiv_x, castEquiv_e]
  simp [List.idxOf_append_of_mem hmem]

variable (P lam ν ν') in
/-- The map onto the algebra with a red strand is onto. -/
lemma jointMap_surjective : Function.Surjective (jointMap P lam ν ν') :=
  (oneRedMap_surjective (ν + ν')).comp
    (castEquiv (extParams P lam) (redContent_add ν ν')).surjective

variable (P lam ν ν') in
/-- The word of a shuffle, reflected, in the algebra with a red strand. -/
def shuffleElement (j : Σ s : KLR.Seq (redContent ν 1 + ν'.mapDomain Sum.inl),
    KLR.Shuffle (redContent ν 1) (ν'.mapDomain Sum.inl) s) :
    StendhalAlgebra P lam (ν + ν') :=
  jointMap P lam ν ν' (QuiverHecke.reflectLinear (extParams P lam) _
    (KLR.crossingWord (extParams P lam) _ (KLR.shuffleLetters 0 j.2.1) *
      KLR.e (extParams P lam) j.1))

variable (P lam ν ν') in
/-- **Juxtaposition splits on the right.** To the right of its unit the algebra with a red strand
is spanned over juxtapositions by the words of the shuffles, with linear coefficients that respect
the right action. -/
theorem exists_juxtaposeRight_basis :
    ∃ c : StendhalAlgebra P lam (ν + ν') →ₗ[k]
        (Σ s : KLR.Seq (redContent ν 1 + ν'.mapDomain Sum.inl),
          KLR.Shuffle (redContent ν 1) (ν'.mapDomain Sum.inl) s) →
          StendhalAlgebra P lam ν ⊗[k] KLR.KLRAlgebra P ν',
      (∀ y a j, c (y * juxtaposeRight P lam ν ν' a) j = c y j * a) ∧
        ∀ y, ∑ j, shuffleElement P lam ν ν' j * juxtaposeRight P lam ν ν' (c y j) =
          y * juxtaposeRight P lam ν ν' 1 := by
  obtain ⟨C, hC, hsum⟩ := QuiverHecke.exists_rightCoeff (P := extParams P lam) (redContent ν 1)
    (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ))
  set π := (jointMap P lam ν ν').toLinearMap
  let F : _ →ₗ[k] _ → StendhalAlgebra P lam ν ⊗[k] KLR.KLRAlgebra P ν' :=
    LinearMap.pi fun j => (factorMap P lam ν ν').toLinearMap ∘ₗ LinearMap.proj j ∘ₗ C
  have hker : LinearMap.ker π ≤ LinearMap.ker F := fun r hr => by
    obtain ⟨b, hb⟩ := exists_eq_mul_redDot (ν + ν') (LinearMap.mem_ker.1 hr)
    obtain ⟨b, rfl⟩ := (castEquiv (extParams P lam) (redContent_add ν ν')).surjective b
    have hU : KLR.juxtapose (extParams P lam) (redContent ν 1) (ν'.mapDomain Sum.inl) 1 =
        KLR.concatUnit (extParams P lam) _ _ := by
      rw [Algebra.TensorProduct.one_def, KLR.juxtapose_one]
    have hr' : r * KLR.concatUnit (extParams P lam) _ _ =
        b * KLR.juxtapose (extParams P lam) (redContent ν 1) _ (redDot P lam ν 0 ⊗ₜ 1) := by
      refine (castEquiv (extParams P lam) (redContent_add ν ν')).injective ?_
      rw [map_mul, map_mul, castEquiv_juxtapose_redDot, ← mul_assoc]
      exact congrArg (· * _) hb
    refine LinearMap.mem_ker.2 (funext fun j => ?_)
    show factorMap P lam ν ν' (C r j) = 0
    rw [← mul_one (C r j), ← hC, hU, hr', hC, map_mul, factorMap, Algebra.TensorProduct.map_tmul,
      oneRedMap_redDot, TensorProduct.zero_tmul, mul_zero]
  let c := (LinearMap.ker π).liftQ F hker ∘ₗ
    (π.quotKerEquivOfSurjective (jointMap_surjective P lam ν ν')).symm.toLinearMap
  have hc : ∀ r j, c (jointMap P lam ν ν' r) j = factorMap P lam ν ν' (C r j) := fun r j => by
    show (LinearMap.ker π).liftQ F hker
      ((π.quotKerEquivOfSurjective _).symm (π r)) j = _
    rw [show (π.quotKerEquivOfSurjective (jointMap_surjective P lam ν ν')).symm (π r) =
      Submodule.Quotient.mk r from (LinearEquiv.symm_apply_eq _).2 rfl]
    rfl
  refine ⟨c, fun y a j => ?_, fun y => ?_⟩
  · obtain ⟨r, rfl⟩ := jointMap_surjective P lam ν ν' y
    obtain ⟨z, rfl⟩ := factorMap_surjective P lam ν ν' a
    rw [← jointMap_juxtapose, ← map_mul, hc, hC, map_mul, hc]
  · obtain ⟨r, rfl⟩ := jointMap_surjective P lam ν ν' y
    simp only [hc, shuffleElement, ← jointMap_juxtapose, ← map_mul, ← map_sum, hsum]
    rw [map_mul, ← map_one (factorMap P lam ν ν'), ← jointMap_juxtapose,
      Algebra.TensorProduct.one_def, KLR.juxtapose_one]

/-- Equal weights have equal degrees. -/
lemma castEquiv_mem_degreePiece {J : Type u} {E : CartanDatum J} (Q : KLRParameters E k)
    {N N' : J →₀ ℕ} (h : N = N') {n : ℤ} {r : KLR.KLRAlgebra Q N}
    (hr : r ∈ KLR.degreePiece Q N n) : castEquiv Q h r ∈ KLR.degreePiece Q N' n := by
  subst h; exact hr

/-- Juxtaposition keeps degrees. -/
theorem juxtaposeRight_mem_degreePiece {n : ℤ} {z : LayerRing P lam ν ν'}
    (hz : z ∈ layerDegree P lam ν ν' n) :
    juxtaposeRight P lam ν ν' z ∈ StendhalAlgebra.degreePiece P lam (ν + ν') n := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl, v, hv, w, hw, rfl⟩ := hx
    exact StendhalAlgebra.juxtapose_mem_degreePiece P (ℓ := 1) (m := 0) lam ν ν' hv
      (StendhalAlgebra.ofKLR_mem_degreePiece P _ hw)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The words of the shuffles are homogeneous. -/
lemma shuffleElement_mem_degreePiece (j : Σ s : KLR.Seq (redContent ν 1 + ν'.mapDomain Sum.inl),
    KLR.Shuffle (redContent ν 1) (ν'.mapDomain Sum.inl) s) :
    ∃ n : ℤ, shuffleElement P lam ν ν' j ∈ StendhalAlgebra.degreePiece P lam (ν + ν') n :=
  ⟨_, oneRedMap_mem_degreePiece P lam (castEquiv_mem_degreePiece _ _
    (KLR.reflection_mem_degreePiece (extParams P lam)
      (KLR.crossingWord_shuffle_mul_e_mem (extParams P lam) j.2)))⟩

variable (P lam ν ν') in
/-- **Induction from a layer splits on the right**, by finitely many homogeneous elements. -/
theorem exists_juxtaposeRight_split :
    ∃ (ι : Type u) (_ : Fintype ι) (u : ι → StendhalAlgebra P lam (ν + ν'))
      (c : StendhalAlgebra P lam (ν + ν') →ₗ[k] ι →₀ LayerRing P lam ν ν'),
      (∀ j, ∃ n : ℤ, u j ∈ StendhalAlgebra.degreePiece P lam (ν + ν') n) ∧
      IsRightSplit ((juxtaposeRight P lam ν ν' :
        LayerRing P lam ν ν' →ₙ+* StendhalAlgebra P lam (ν + ν'))) u c.toAddMonoidHom := by
  obtain ⟨c, hc, hu⟩ := exists_juxtaposeRight_basis P lam ν ν'
  refine ⟨_, inferInstance, shuffleElement P lam ν ν',
    (Finsupp.linearEquivFunOnFinite k _ _).symm.toLinearMap ∘ₗ c, shuffleElement_mem_degreePiece,
    fun y a j => hc y a j, fun y => ?_⟩
  rw [Finsupp.sum_fintype _ _ fun j => by rw [map_zero, mul_zero]]
  exact hu y

section words

variable {J : Type u}

/-- The left block of two lines. -/
lemma leftPart_append : ∀ {f g : List Bool} {l m : List J}, f.length = l.length →
    KLR.leftPart (f ++ g) (l ++ m) = KLR.leftPart f l ++ KLR.leftPart g m
  | [], _, [], _, _ => rfl
  | true :: f, g, a :: l, m, h => by
    simp only [List.cons_append, KLR.leftPart,
      leftPart_append (f := f) (g := g) (l := l) (m := m) (by simpa using h)]
  | false :: f, g, a :: l, m, h => by
    simp only [List.cons_append, KLR.leftPart,
      leftPart_append (f := f) (g := g) (l := l) (m := m) (by simpa using h)]

/-- If a strand occurring once is the last of the left block, no more strands are to its right
than there are in the right block, and as many only if nothing crosses. -/
lemma tail_le_of_getLast?_leftPart {f : List Bool} {A B : List J} {p : J}
    (hf : f.length = (A ++ p :: B).length) (hA : p ∉ A) (hB : p ∉ B)
    (hlast : (KLR.leftPart f (A ++ p :: B)).getLast? = some p) :
    B.length ≤ f.count false ∧
      (B.length = f.count false → KLR.shuffleLetters 0 f = []) := by
  obtain ⟨fA, rest, rfl, hfA⟩ : ∃ fA rest, f = fA ++ rest ∧ fA.length = A.length :=
    ⟨f.take A.length, f.drop A.length, (List.take_append_drop _ _).symm,
      List.length_take_of_le (by simp at hf; omega)⟩
  obtain _ | ⟨b, fB⟩ := rest
  · simp at hf; omega
  have hfB : fB.length = B.length := by simp at hf; omega
  rw [leftPart_append hfA] at hlast
  have hmem : ∀ {g : List Bool} {l : List J}, g.length = l.length →
      ∀ x ∈ KLR.leftPart g l, x ∈ l := fun hl x hx =>
    (KLR.perm_leftPart_append_rightPart hl).subset (List.mem_append_left _ hx)
  have hnil : b = true ∧ KLR.leftPart fB B = [] := by
    cases b
    · simp only [KLR.leftPart] at hlast
      have := List.mem_of_getLast? hlast
      rcases List.mem_append.1 this with h | h
      · exact absurd (hmem hfA _ h) hA
      · exact absurd (hmem hfB _ h) hB
    · refine ⟨rfl, ?_⟩
      by_contra h
      simp only [KLR.leftPart] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
        List.getLast?_eq_some_getLast h] at hlast
      simp at hlast
      exact hB (hmem hfB _ (hlast ▸ List.getLast_mem h))
  obtain ⟨rfl, hnil⟩ := hnil
  have hB' : fB = List.replicate B.length false := by
    refine List.eq_replicate_iff.2 ⟨hfB, fun x hx => ?_⟩
    cases x
    · rfl
    · have := List.count_pos_iff.2 hx
      rw [← KLR.length_leftPart hfB, hnil] at this
      simp at this
  have hcount : (fA ++ true :: fB).count false = fA.count false + B.length := by
    simp [hB']
  refine ⟨by omega, fun h => ?_⟩
  have hA' : fA = List.replicate fA.length true := by
    refine List.eq_replicate_iff.2 ⟨rfl, fun x hx => ?_⟩
    cases x
    · exact absurd hx (List.count_eq_zero.1 (by omega))
    · rfl
  rw [hA', hB', ← List.singleton_append, ← List.append_assoc,
    show List.replicate fA.length true ++ [true] = List.replicate (fA.length + 1) true from
      List.replicate_succ'.symm]
  exact KLR.shuffleLetters_replicate_append_replicate _ _ _

/-- Black strands on the right add to the black tail. -/
lemma tailLength_append_map_some (w : List (Option J)) (t : List J) :
    tailLength (w ++ t.map some) = t.length + tailLength w := by
  simp [tailLength, List.takeWhile_append_of_pos, List.mem_map]

/-- A red strand followed by black ones only. -/
lemma tailLength_append_none (w : List (Option J)) (t : List J) :
    tailLength (w ++ none :: t.map some) = t.length := by
  rw [← List.singleton_append, ← List.append_assoc, tailLength_append_map_some]
  simp [tailLength]

end words

variable (P lam ν ν') in
/-- Each word of a shuffle passes through a triple whose left block ends black, or is killed by the
triples with enough black strands on the right, or is the idempotent of a triple of the layer. -/
lemma shuffleElement_cases (j : Σ s : KLR.Seq (redContent ν 1 + ν'.mapDomain Sum.inl),
    KLR.Shuffle (redContent ν 1) (ν'.mapDomain Sum.inl) s) :
    (∃ (z : Triple ν 1) (t : KLR.Seq ν'), z.1.getLast? ≠ some none ∧
        shuffleElement P lam ν ν' j = shuffleElement P lam ν ν' j *
          StendhalAlgebra.e P lam (appendTriple ν ν' z t)) ∨
      (∀ w : Triple (ν + ν') 1, KLR.size ν' ≤ tailLength w.1 →
        StendhalAlgebra.e P lam w * shuffleElement P lam ν ν' j = 0) ∨
      ∃ (z : Triple ν 1) (t : KLR.Seq ν'), z.1.getLast? = some none ∧
        shuffleElement P lam ν ν' j = StendhalAlgebra.e P lam (appendTriple ν ν' z t) := by
  obtain ⟨s, f⟩ := j
  have hword := (KLR.crossingWord_shuffleLetters_mem_degreePiece (extParams P lam) f.1 s.1 [] s
    f.length_eq rfl).1
  rw [List.nil_append, List.length_nil] at hword
  have htop : f.leftSeq.append f.rightSeq = KLR.wordSeq (KLR.shuffleLetters 0 f.1) s :=
    KLR.Seq.ext hword.symm
  obtain ⟨t, ht⟩ := (blackSeq ν').surjective f.rightSeq
  by_cases hred : (Triple.ofRedSeq f.leftSeq).1.getLast? = some none
  swap
  · refine Or.inl ⟨Triple.ofRedSeq f.leftSeq, t, hred, ?_⟩
    rw [← jointMap_e_append, ht, htop, shuffleElement, ← map_mul]
    refine congrArg _ ?_
    conv_rhs => rw [← QuiverHecke.reflectLinear_reflectLinear
      (KLR.e (extParams P lam) (KLR.wordSeq (KLR.shuffleLetters 0 f.1) s))]
    rw [← QuiverHecke.reflectLinear_mul]
    simp only [QuiverHecke.reflectLinear_apply, KLR.reflection_e, unop_op]
    rw [← mul_assoc, ← KLR.crossingWord_mul_e, mul_assoc, KLR.e_mul_self]
  have hmem : Sum.inr 0 ∈ s.1 := by
    rw [← Multiset.mem_coe, s.2, map_add, toMultiset_redContent]
    simp
  obtain ⟨A, B, hs, hA⟩ := List.eq_append_cons_of_mem hmem
  have hB : ∀ c ∈ B, ∃ i : I, c = Sum.inl i := by
    rintro (i | m) hc
    · exact ⟨i, rfl⟩
    · let s' : KLR.Seq (redContent (ν + ν') 1) :=
        ⟨s.1, s.2.trans (congrArg _ (redContent_add ν ν'))⟩
      have hm : Sum.inr m ∈ s'.1 := by simp [s', hs, hc]
      obtain rfl := eq_zero_of_mem_redSeq hm
      have h := count_inr_redContent s' 0
      rw [show s'.1 = A ++ Sum.inr 0 :: B from hs, List.count_append, List.count_cons_self] at h
      have := List.count_pos_iff.2 hc
      omega
  obtain ⟨t', rfl⟩ : ∃ t' : List I, B = t'.map Sum.inl := by
    obtain ⟨t', ht'⟩ : B ∈ Set.range (List.map (Sum.inl : I → I ⊕ ℕ)) := by
      rw [Set.range_list_map]
      exact fun c hc => let ⟨i, hi⟩ := hB c hc; ⟨i, hi.symm⟩
    exact ⟨t', ht'.symm⟩
  have hlast : (KLR.leftPart f.1 s.1).getLast? = some (Sum.inr 0) := by
    rw [Triple.ofRedSeq_val, List.getLast?_map] at hred
    rcases h : (KLR.leftPart f.1 s.1).getLast? with _ | (i | m)
    · simp [show f.leftSeq.1 = KLR.leftPart f.1 s.1 from rfl, h] at hred
    · simp [show f.leftSeq.1 = KLR.leftPart f.1 s.1 from rfl, h, strandOfColour] at hred
    · have := List.mem_of_getLast? h
      rw [eq_zero_of_mem_redSeq (s := f.leftSeq) this]
  obtain ⟨hle, heq⟩ := tail_le_of_getLast?_leftPart (f := f.1) (A := A) (B := t'.map Sum.inl)
    (p := (Sum.inr 0 : I ⊕ ℕ)) (by rw [f.length_eq, hs]) hA (by simp) (by rw [← hs]; exact hlast)
  have hfalse : f.1.count false = KLR.size ν' := by
    have h1 := f.count_true
    have h2 : f.1.length = KLR.size (redContent ν 1 + ν'.mapDomain Sum.inl) := f.2.1
    have h3 := List.count_true_add_count_false (f.1)
    have h5 := KLR.size_add (redContent ν 1) (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ))
    have h4 : KLR.size (ν'.mapDomain (Sum.inl : I → I ⊕ ℕ)) = KLR.size ν' :=
      (KLR.size_eq_of_mapDomain_eq blackColour (ν := ν') rfl).symm
    omega
  rcases (hfalse ▸ hle).lt_or_eq with hlt | heq'
  · refine Or.inr (Or.inl fun w hw => ?_)
    have hu : shuffleElement P lam ν ν' ⟨s, f⟩ = jointMap P lam ν ν' (KLR.e _ s) *
        shuffleElement P lam ν ν' ⟨s, f⟩ := by
      rw [shuffleElement, ← map_mul]
      refine congrArg _ ?_
      conv_rhs => rw [← QuiverHecke.reflectLinear_reflectLinear (KLR.e (extParams P lam) s)]
      rw [← QuiverHecke.reflectLinear_mul]
      simp only [QuiverHecke.reflectLinear_apply, KLR.reflection_e, unop_op, mul_assoc,
        KLR.e_mul_self]
    rw [hu, ← mul_assoc, show jointMap P lam ν ν' (KLR.e _ s) =
      oneRedMap (ν + ν') P lam (castEquiv _ (redContent_add ν ν') (KLR.e _ s)) from rfl,
      castEquiv_e, oneRedMap_e, StendhalAlgebra.e_mul_of_ne P lam, zero_mul]
    intro hws
    simp [hws, hs, strandOfColour, Function.comp_def, tailLength_append_none] at hw hlt
    omega
  · have hnil := heq (heq'.trans hfalse.symm)
    refine Or.inr (Or.inr ⟨Triple.ofRedSeq f.leftSeq, t, hred, ?_⟩)
    rw [hnil] at htop
    rw [← jointMap_e_append, ht, htop, shuffleElement, hnil]
    simp [QuiverHecke.reflectLinear_apply, KLR.wordSeq, KLR.crossingWord]

variable (P lam ν ν') in
/-- **The corner of a layer.** Between a triple with enough black strands on the right and the
juxtapositions, a diagram is a juxtaposition up to what passes a triple whose left block ends black,
and is nothing else unless the triple lies in the layer. -/
theorem exists_e_mul_juxtaposeRight_sub_mem (w : Triple (ν + ν') 1)
    (hw : KLR.size ν' ≤ tailLength w.1) (y : StendhalAlgebra P lam (ν + ν')) :
    ∃ a, StendhalAlgebra.e P lam w * y * juxtaposeRight P lam ν ν' 1 -
        juxtaposeRight P lam ν ν' a ∈
      AddSubgroup.closure {x | ∃ b z q, z.1.getLast? ≠ some none ∧
        x = b * juxtaposeRight P lam ν ν' ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q)} ∧
      ((∀ z t, z.1.getLast? = some none → appendTriple ν ν' z t ≠ w) → a = 0) := by
  classical
  obtain ⟨c, -, hu⟩ := exists_juxtaposeRight_basis P lam ν ν'
  let P' := fun j => ∃ (z : Triple ν 1) (t : KLR.Seq ν'), z.1.getLast? = some none ∧
    appendTriple ν ν' z t = w ∧
    shuffleElement P lam ν ν' j = StendhalAlgebra.e P lam (appendTriple ν ν' z t)
  let a := fun j => if h : P' j then
    (StendhalAlgebra.e P lam h.choose ⊗ₜ KLR.e P h.choose_spec.choose) * c y j else 0
  refine ⟨∑ j, a j, ?_, fun hout => Finset.sum_eq_zero fun j _ => dif_neg ?_⟩
  swap
  · rintro ⟨z, t, hz, hzw, -⟩
    exact hout z t hz hzw
  rw [mul_assoc, ← hu, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  simp only [a]
  split_ifs with h
  · obtain ⟨-, hzw, hj⟩ := h.choose_spec.choose_spec
    generalize h.choose_spec.choose = t at hzw hj ⊢
    generalize h.choose = z at hzw hj ⊢
    rw [hj, ← hzw, ← mul_assoc, StendhalAlgebra.e_mul_self, map_mul, juxtaposeRight_e, sub_self]
    exact zero_mem _
  rw [map_zero, sub_zero]
  rcases shuffleElement_cases P lam ν ν' j with ⟨z, t, hz, hj⟩ | hj | ⟨z, t, hz, hj⟩
  · refine AddSubgroup.subset_closure ⟨StendhalAlgebra.e P lam w * shuffleElement P lam ν ν' j, z,
      (1 ⊗ₜ KLR.e P t) * c y j, hz, ?_⟩
    rw [← mul_assoc (StendhalAlgebra.e P lam z ⊗ₜ[k] _), Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, map_mul, juxtaposeRight_e]
    conv_lhs => rw [hj]
    simp only [mul_assoc]
  · rw [← mul_assoc, hj w hw, zero_mul]
    exact zero_mem _
  · rw [← mul_assoc, hj, StendhalAlgebra.e_mul_of_ne P lam
      fun hzw => h ⟨z, t, hz, hzw.symm, hj⟩, zero_mul]
    exact zero_mem _

end FloerLinks.Webster.OneRed

end
