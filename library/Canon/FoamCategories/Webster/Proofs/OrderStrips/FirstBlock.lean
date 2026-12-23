/-
A first block of strands against the strips between orders of the red colours.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.BlockModule
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Juxtaposed
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders

/-!
# A first block against strips between orders

A first block of weight `ν`, with the red colours `σ₀`, is juxtaposed with further strands. In
every order of red colours that begins with `σ₀` the diagrams from the juxtaposition split by the
shuffles into diagrams of the block and diagrams between orders of the further strands. So a
module `L ⊗ Y` induced along the juxtaposition has no higher `Tor` against the strips between such
orders if `Y` has none against the strips of the further strands.

## Main definitions

* `FloerLinks.Webster.firstBlock`: juxtaposition with all weights of the further strands.

## Main results

* `FloerLinks.Webster.isTorAcyclic_firstBlock`: the vanishing against the elements above an
  order.
* `FloerLinks.Webster.firstBlock_mul_orderIdem`: the juxtaposed idempotent lies under that of
  the whole order.
* `FloerLinks.Webster.isTorAcyclic_induced_firstBlock`: the vanishing for the induced module.
-/

noncomputable section

universe u v w

open MulOpposite BalancedTensorProduct Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

/-- Freeness passes along a map with a section that absorbs multiples. -/
theorem IsLeftFree.comp {A B R : Type u} [Ring A] [Ring B] [Ring R] {j : B →ₙ+* R} {e : R}
    {ι : Type w} {x : ι → B} {y : ι → R} (h : IsLeftFree j e x y) (φ : A →+* B) (s : B →ₙ+* A)
    (hφ : ∀ b, φ (s b) = b) (hs : ∀ a b, a * s b = s (φ a * b)) :
    IsLeftFree (j.comp φ.toNonUnitalRingHom) e (s ∘ x) y where
  idem m := (h.idem m).map s
  mul_right := h.mul_right
  left_mul m := by
    show j (φ (s (x m))) * y m = y m
    rw [hφ, h.left_mul]
  exists_coeff z h₁ h₂ := by
    have h₁' : j 1 * z = z := by
      have h0 := h₁
      rwa [show j.comp φ.toNonUnitalRingHom 1 = j 1 from congrArg j (map_one φ)] at h0
    obtain ⟨c, hc, hz⟩ := h.exists_coeff z h₁' h₂
    refine ⟨c.mapRange s (map_zero s), fun m => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply, Function.comp_apply, ← map_mul, hc]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp), ← hz]
      exact Finsupp.sum_congr fun m _ => congrArg (fun b => j b * y m) (hφ _)
  eq_zero c hc hsum := by
    have hcm : ∀ m, c m = s (φ (c m) * x m) := fun m => by
      rw [← hs]
      exact (hc m).symm
    have h0 := h.eq_zero (c.mapRange φ (map_zero φ)) (fun m => ?_) ?_
    · refine Finsupp.ext fun m => ?_
      have hm : φ (c m) = 0 := by
        simpa using DFunLike.congr_fun h0 m
      rw [hcm m, hm, zero_mul, map_zero, Finsupp.zero_apply]
    · rw [Finsupp.mapRange_apply]
      conv_rhs => rw [hcm m, hφ]
    · rw [Finsupp.sum_mapRange_index (fun m => by simp)]
      exact hsum

variable {I : Type u}

/-- The left colours of a shuffle are among the colours in their order. -/
theorem leftPart_sublist : ∀ (f : List Bool) (l : List I), (leftPart f l).Sublist l
  | [], l => by cases l <;> simp [leftPart]
  | _ :: _, [] => by simp [leftPart]
  | b :: f, i :: l => by
    cases b with
    | true => simpa [leftPart] using (leftPart_sublist f l).cons_cons i
    | false => simpa [leftPart] using (leftPart_sublist f l).cons i

/-- The right colours of a shuffle are among the colours in their order. -/
theorem rightPart_sublist : ∀ (f : List Bool) (l : List I), (rightPart f l).Sublist l
  | [], l => by cases l <;> simp [rightPart]
  | _ :: _, [] => by simp [rightPart]
  | b :: f, i :: l => by
    cases b with
    | true => simpa [rightPart] using (rightPart_sublist f l).cons i
    | false => simpa [rightPart] using (rightPart_sublist f l).cons_cons i

/-- A sublist with the same members as a part of a list without repetitions is that part. -/
theorem eq_left_of_sublist {A B L : List I} (h : L.Sublist (A ++ B)) (hnd : (A ++ B).Nodup)
    (hperm : L.Perm A) : L = A := by
  have hB : B.filter (fun a => decide (a ∈ A)) = [] := List.filter_eq_nil_iff.2 fun b hb => by
    have := (List.nodup_append.1 hnd).2.2
    simpa using fun ha => this b ha b hb rfl
  have hs := h.filter (fun a => decide (a ∈ A))
  rw [List.filter_append, hB, List.append_nil,
    List.filter_eq_self.2 (fun a ha => by simpa using hperm.subset ha),
    List.filter_eq_self.2 (fun a ha => by simpa using ha)] at hs
  exact hs.eq_of_length hperm.length_eq

/-- A sublist with the same members as the rest of a list without repetitions is that rest. -/
theorem eq_right_of_sublist {A B L : List I} (h : L.Sublist (A ++ B)) (hnd : (A ++ B).Nodup)
    (hperm : L.Perm B) : L = B := by
  have hA : A.filter (fun a => decide (a ∈ B)) = [] := List.filter_eq_nil_iff.2 fun a ha => by
    have := (List.nodup_append.1 hnd).2.2
    simpa using fun hb => this a ha a hb rfl
  have hs := h.filter (fun a => decide (a ∈ B))
  rw [List.filter_append, hA, List.nil_append,
    List.filter_eq_self.2 (fun a ha => by simpa using hperm.subset ha),
    List.filter_eq_self.2 (fun a ha => by simpa using ha)] at hs
  exact hs.eq_of_length hperm.length_eq

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : Canon.KLRParameters D k)
  (ν ν' : I →₀ ℕ)

/-- Juxtaposition of the first block with further strands of every weight, read at one of them. -/
def firstBlock : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') →ₙ+* SizeAlgebra P (size (ν + ν')) :=
  (blockJuxtapose P ν ν').comp (Algebra.TensorProduct.map (AlgHom.id k (KLRAlgebra P ν))
    (Pi.evalAlgHom k (fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
      ⟨ν', rfl⟩)).toRingHom.toNonUnitalRingHom

/-- A pair of diagrams, as one of the first block and further strands. -/
def blockSection : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₙ+*
    KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') where
  toFun := TensorProduct.map LinearMap.id
    (LinearMap.single k (fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1) ⟨ν', rfl⟩)
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' c d := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | tmul a b =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.single_apply, Pi.single_mul]

variable {P ν ν'}

theorem firstBlock_apply_tmul (a : KLRAlgebra P ν) (b : SizeAlgebra P (size ν')) :
    firstBlock P ν ν' (a ⊗ₜ[k] b) = Pi.single ⟨ν + ν', rfl⟩
      (juxtapose P ν ν' (a ⊗ₜ b ⟨ν', rfl⟩)) :=
  rfl

/-- The juxtaposition lies in the factor of the sum of the weights. -/
theorem single_firstBlock_apply (c : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν')) :
    Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) => KLRAlgebra P μ.1) ⟨ν + ν', rfl⟩
      (firstBlock P ν ν' c ⟨ν + ν', rfl⟩) = firstBlock P ν ν' c := by
  rw [firstBlock]
  simp only [NonUnitalRingHom.comp_apply, blockJuxtapose_apply, Pi.single_eq_same]

/-- The diagrams from the juxtaposition into a sequence are free on the shuffles. -/
theorem isLeftFree_firstBlock (s : Seq (ν + ν')) :
    IsLeftFree (firstBlock P ν ν') (E P s.1)
      (fun f : Shuffle ν ν' s => blockSection P ν ν' (e P f.leftSeq ⊗ₜ[k] e P f.rightSeq))
      (fun f : Shuffle ν ν' s => Pi.single ⟨ν + ν', rfl⟩
        (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s)) := by
  refine (isLeftFree_blockJuxtapose (P := P) s).comp _ (blockSection P ν ν') (fun c => ?_)
    fun a c => ?_
  · induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul a b =>
      show a ⊗ₜ[k] Pi.single (M := fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
        ⟨ν', rfl⟩ b ⟨ν', rfl⟩ = a ⊗ₜ b
      rw [Pi.single_eq_same]
  · induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul x y =>
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, hp, hq]
      | tmul p q =>
        show (p ⊗ₜ[k] q) * (x ⊗ₜ[k] Pi.single (M := fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
          ⟨ν', rfl⟩ y) =
          blockSection P ν ν' ((p ⊗ₜ[k] q ⟨ν', rfl⟩) * (x ⊗ₜ[k] y))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_single_apply]
        rfl

/-- The piece of a shuffle. -/
theorem blockSection_e {s : Seq (ν + ν')} (m : Shuffle ν ν' s) :
    blockSection P ν ν' (e P m.leftSeq ⊗ₜ[k] e P m.rightSeq) =
      e P m.leftSeq ⊗ₜ[k] E (n := size ν') P m.rightSeq.1 := by
  show e P m.leftSeq ⊗ₜ[k] Pi.single (M := fun μ : SizeWeight I (size ν') => KLRAlgebra P μ.1)
    ⟨ν', rfl⟩ (e P m.rightSeq) = _
  refine congrArg _ (funext fun μ' => ?_)
  by_cases hμ : μ' = ⟨ν', rfl⟩
  · subst hμ
    rw [Pi.single_eq_same]
    exact (E_apply (⟨ν', rfl⟩ : SizeWeight I (size ν')) m.rightSeq).symm
  · rw [Pi.single_eq_of_ne hμ, E_apply_of_ne μ' fun h => hμ (Subtype.ext
      (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp (h.symm.trans m.rightSeq.2)))]

variable (S : Set I) (σ₀ σ τ : List I) (P ν ν')

/-- The idempotent of the first block in the order `σ₀`. -/
abbrev blockOrder : KLRAlgebra P ν :=
  cornerIdem P (size ν) (orderLists S σ₀) ⟨ν, rfl⟩

theorem isIdempotentElem_blockOrder : IsIdempotentElem (blockOrder P ν S σ₀) :=
  congrFun (cornerIdem_mul_self (P := P) (n := size ν) (O := orderLists S σ₀)) ⟨ν, rfl⟩

variable {P ν ν' S σ₀ σ τ}
  {L : Type (max u v)} [AddCommGroup L] [Module k L]
  [Module (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  [SMulCommClass (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ k L]
  [IsScalarTower k (isIdempotentElem_blockOrder P ν S σ₀).Cornerᵐᵒᵖ L]
  {Y : Type (max u v)} [AddCommGroup Y] [Module k Y]
  [Module (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Cornerᵐᵒᵖ Y]
  [SMulCommClass (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ k Y]
  [IsScalarTower k (isIdempotentElem_cornerIdem (P := P) (n := size ν')
    (orderLists S σ)).Cornerᵐᵒᵖ Y]
  {hf : IsIdempotentElem (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ)}

omit [AddCommGroup L] [Module k L] in
/-- A shuffle into an order that begins with the block consists of sequences of the two orders. -/
theorem parts_mem_orderLists
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I)) (hnd : (σ₀ ++ τ).Nodup)
    {s : Seq (ν + ν')} (hs : s.1 ∈ orderLists S (σ₀ ++ τ)) (m : Shuffle ν ν' s) :
    m.leftSeq.1 ∈ orderLists S σ₀ ∧ m.rightSeq.1 ∈ orderLists S τ := by
  rw [mem_orderLists] at hs
  refine ⟨?_, ?_⟩ <;> rw [mem_orderLists]
  · have hsub := (leftPart_sublist m.1 s.1).filter (fun a => decide (a ∈ S))
    rw [hs] at hsub
    refine eq_left_of_sublist hsub hnd (Multiset.coe_eq_coe.1 ?_)
    rw [← hν, ← m.leftSeq.2, Multiset.filter_coe]
  · have hsub := (rightPart_sublist m.1 s.1).filter (fun a => decide (a ∈ S))
    rw [hs] at hsub
    refine eq_right_of_sublist hsub hnd (Multiset.coe_eq_coe.1 ?_)
    rw [← hν', ← m.rightSeq.2, Multiset.filter_coe]

/-- Against elements free on pieces that lie in the orders of the two parts. -/
theorem isTorAcyclic_blockPieces {R : Type (max u v)} [Ring R]
    {j : KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν') →ₙ+* R} {g : R} {hg : IsIdempotentElem g}
    {ι : Type w} {x : ι → KLRAlgebra P ν ⊗[k] SizeAlgebra P (size ν')} {y : ι → R}
    (h : IsLeftFree j g x y)
    (hpieces : ∀ m, ∃ (a : Seq ν) (b : List I),
      x m = e P a ⊗ₜ[k] E P b ∧ a.1 ∈ orderLists S σ₀ ∧ b ∈ orderLists S τ)
    (hY : ∀ t, t ∈ orderLists S τ → IsTorAcyclic
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Corner Y
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (size ν')))
        (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
        (NonUnitalRingHom.id (SizeAlgebra P (size ν'))) (isIdempotentElem_E (P := P) t))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    IsTorAcyclic hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id _) hg) := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  refine isTorAcyclic_of_pieces h fun m => ?_
  obtain ⟨a, b, he, hleft, hright⟩ := hpieces m
  have hl : e P a * blockOrder P ν S σ₀ = e P a ∧ blockOrder P ν S σ₀ * e P a = e P a := by
    have h1 := cornerIdem_mul_e (P := P) (n := size ν) (O := orderLists S σ₀) ⟨ν, rfl⟩ a
    rw [if_pos hleft] at h1
    refine ⟨?_, h1⟩
    show e P a * ∑ t, _ = _
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [if_pos hleft, e_mul_self]
    · intro t _ ht
      split_ifs
      · exact e_mul_of_ne P fun h => ht h.symm
      · rw [mul_zero]
    · simp
  have key := isTorAcyclic_twoBlockModule (k := k)
    (hf₀ := isIdempotentElem_blockOrder P ν S σ₀) (hf := hf) (L := L) (Y := Y)
    (e_mul_self P a) (huv := by rw [← he]; exact h.idem m) hl.1 hl.2 (hY _ hright)
  intro n
  exact (key n).congr_right (Strip.congrRight (congrArg (NonUnitalRingHom.id _) he.symm))

/-- Against the elements above one sequence whose parts lie in the orders `σ₀` and `τ`. -/
theorem isTorAcyclic_firstBlock_parts {s : Seq (ν + ν')}
    (hparts : ∀ m : Shuffle ν ν' s, m.leftSeq.1 ∈ orderLists S σ₀ ∧ m.rightSeq.1 ∈ orderLists S τ)
    (hY : ∀ t, t ∈ orderLists S τ → IsTorAcyclic
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Corner Y
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (size ν')))
        (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
        (NonUnitalRingHom.id (SizeAlgebra P (size ν'))) (isIdempotentElem_E (P := P) t))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    IsTorAcyclic hf.Corner (L ⊗[k] Y) (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _)
      (isIdempotentElem_E (P := P) s.1)) :=
  isTorAcyclic_blockPieces (isLeftFree_firstBlock s)
    (fun m => ⟨_, _, blockSection_e m, hparts m⟩) hY

/-- Against the elements above an order, from those above its sequences, for a map into one
weight. -/
theorem isTorAcyclic_strip_of_seq {B : Type (max u v)} [Ring B] {N : ℕ} (μ : SizeWeight I N)
    {j : B →ₙ+* SizeAlgebra P N} (hj : ∀ c, Pi.single μ (j c μ) = j c) {O : Set (List I)}
    {f : B} {hf : IsIdempotentElem f} {M : Type (max u v)} [AddCommGroup M]
    [Module hf.Cornerᵐᵒᵖ M]
    (hpiece : ∀ s : {s : Seq μ.1 // s.1 ∈ O}, IsTorAcyclic hf.Corner M
      (Strip j hf (NonUnitalRingHom.id _) (isIdempotentElem_E (P := P) s.1.1))) :
    IsTorAcyclic hf.Corner M (Strip j hf (NonUnitalRingHom.id _)
      (isIdempotentElem_cornerIdem (P := P) (n := N) O)) := by
  let T := Strip j hf (NonUnitalRingHom.id _)
    (isIdempotentElem_cornerIdem (P := P) (n := N) (O))
  have hsup : ∀ x : T, x.val = Pi.single μ (x.val μ) := fun x => by
    conv_lhs => rw [← x.left_val, ← hj, single_mul_apply]
    conv_rhs => rw [← x.left_val, Pi.mul_apply]
  let inj : ∀ s : {s : Seq μ.1 // s.1 ∈ O},
      Strip j hf (NonUnitalRingHom.id _) (isIdempotentElem_E (P := P) s.1.1)
        →ₗ[hf.Corner] T := fun s =>
    { toFun := fun x => Strip.mk x.val x.left_val (by
        have h := x.val_right
        rw [NonUnitalRingHom.id_apply] at h ⊢
        rw [← h, mul_assoc, E_mul_cornerIdem, if_pos s.2])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : ∀ s : {s : Seq μ.1 // s.1 ∈ O},
      T →ₗ[hf.Corner] Strip j hf (NonUnitalRingHom.id _)
        (isIdempotentElem_E (P := P) s.1.1) := fun s =>
    { toFun := fun x => Strip.mk (x.val * E P s.1.1) (by rw [← mul_assoc, x.left_val])
        (by
          show x.val * E P s.1.1 * E P s.1.1 = _
          rw [mul_assoc, (isIdempotentElem_E (P := P) s.1.1).eq])
      map_add' := fun x y => Strip.ext (add_mul (Strip.val x) (Strip.val y) _)
      map_smul' := fun a x => Strip.ext (mul_assoc _ (Strip.val x) _) }
  have hdec : ∀ x : T, ∑ s, inj s (proj s x) = x := by
    intro x
    refine Strip.ext ?_
    rw [Strip.val_sum]
    show ∑ s : {s : Seq μ.1 // s.1 ∈ O}, x.val * E P s.1.1 = x.val
    rw [← Finset.mul_sum]
    conv_rhs => rw [← x.val_right, NonUnitalRingHom.id_apply]
    rw [hsup x, single_mul_apply, single_mul_apply, Finset.sum_apply]
    refine congrArg (fun r => Pi.single (M := fun μ : SizeWeight I N =>
      KLRAlgebra P μ.1) μ (x.val μ * r)) ?_
    show _ = ∑ s : Seq μ.1, if s.1 ∈ O then e P s else 0
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_congr ?_ fun s _ => E_apply μ s.1
    exact (Finset.subtype_univ _).symm
  refine fun n => TorVanishes.of_family_right proj inj
    (fun x => ⟨Finset.univ, fun U hU => ?_⟩) fun s => hpiece s n
  rw [Finset.univ_subset_iff.1 hU]
  exact hdec x

/-- **Against the elements above an order that begins with the block.** -/
theorem isTorAcyclic_firstBlock
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (τ : Multiset I)) (hnd : (σ₀ ++ τ).Nodup)
    (hY : ∀ t, t ∈ orderLists S τ → IsTorAcyclic
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Corner Y
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (size ν')))
        (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
        (NonUnitalRingHom.id (SizeAlgebra P (size ν'))) (isIdempotentElem_E (P := P) t))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    IsTorAcyclic hf.Corner (L ⊗[k] Y)
      (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ τ)))) := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  exact isTorAcyclic_strip_of_seq ⟨ν + ν', rfl⟩ single_firstBlock_apply fun s =>
    isTorAcyclic_firstBlock_parts (parts_mem_orderLists hν hν' hnd s.2) hY

/-- The juxtaposed idempotent lies under that of the whole order. -/
theorem firstBlock_mul_orderIdem :
    firstBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) *
        orderIdem P (size (ν + ν')) S (σ₀ ++ σ) =
      firstBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) ∧
    orderIdem P (size (ν + ν')) S (σ₀ ++ σ) *
        firstBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) =
      firstBlock P ν ν' (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ) := by
  let μ : SizeWeight I (size (ν + ν')) := ⟨ν + ν', rfl⟩
  have hjux : juxtapose P ν ν'
      (blockOrder P ν S σ₀ ⊗ₜ[k] orderIdem P (size ν') S σ ⟨ν', rfl⟩) =
      ∑ s : Seq ν, ∑ t : Seq ν', if s.1 ∈ orderLists S σ₀ ∧ t.1 ∈ orderLists S σ then
        e P (s.append t) else 0 := by
    show juxtapose P ν ν' ((∑ s : Seq ν, if s.1 ∈ orderLists S σ₀ then e P s else 0) ⊗ₜ[k]
      (∑ t : Seq ν', if t.1 ∈ orderLists S σ then e P t else 0)) = _
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum (R := k), map_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : s.1 ∈ orderLists S σ₀ <;> by_cases ht : t.1 ∈ orderLists S σ <;>
      simp [hs, ht]
  have hmem : ∀ (s : Seq ν) (t : Seq ν'), s.1 ∈ orderLists S σ₀ → t.1 ∈ orderLists S σ →
      (s.append t).1 ∈ orderLists S (σ₀ ++ σ) := fun s t hs ht => by
    rw [mem_orderLists] at hs ht ⊢
    show (s.1 ++ t.1).filter _ = _
    rw [List.filter_append, hs, ht]
  rw [firstBlock_apply_tmul, single_mul_apply, mul_single_apply]
  refine ⟨congrArg (Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) => KLRAlgebra P μ.1) μ) ?_,
    congrArg (Pi.single (M := fun μ : SizeWeight I (size (ν + ν')) => KLRAlgebra P μ.1) μ) ?_⟩ <;>
    simp only [hjux, Finset.sum_mul, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  · split_ifs with h
    · show e P (s.append t) * ∑ q : Seq μ.1, _ = _
      rw [Finset.mul_sum, Finset.sum_eq_single (s.append t)]
      · rw [if_pos (hmem s t h.1 h.2), e_mul_self]
      · intro q _ hq
        split_ifs
        · exact e_mul_of_ne P fun h' => hq h'.symm
        · rw [mul_zero]
      · simp
    · rw [zero_mul]
  · split_ifs with h
    · exact (cornerIdem_mul_e (P := P) (n := size (ν + ν'))
        (O := orderLists S (σ₀ ++ σ)) μ (s.append t)).trans (if_pos (hmem s t h.1 h.2))
    · rw [mul_zero]

/-- **The induced module against a strip between orders that begin with the block.** -/
theorem isTorAcyclic_induced_firstBlock
    (hν : ((Finsupp.toMultiset ν).filter (· ∈ S)) = (σ₀ : Multiset I))
    (hν' : ((Finsupp.toMultiset ν').filter (· ∈ S)) = (σ : Multiset I)) (hperm : σ.Perm τ)
    (hnd : (σ₀ ++ σ).Nodup)
    (hY : ∀ ρ, σ.Perm ρ → ∀ t, t ∈ orderLists S ρ → IsTorAcyclic
      (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)).Corner Y
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (size ν')))
        (isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ))
        (NonUnitalRingHom.id (SizeAlgebra P (size ν'))) (isIdempotentElem_E (P := P) t))) :
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
    IsTorAcyclic (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν'))
        (orderLists S (σ₀ ++ σ))).Corner
      (BalancedTensorProduct hf.Corner (L ⊗[k] Y)
        (Strip (firstBlock P ν ν') hf (NonUnitalRingHom.id _)
          (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ σ)))))
      (Strip (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ σ)))
        (NonUnitalRingHom.id _)
        (isIdempotentElem_cornerIdem (P := P) (n := size (ν + ν')) (orderLists S (σ₀ ++ τ)))) := by
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder P ν S σ₀)
      (hf₁ := isIdempotentElem_cornerIdem (P := P) (n := size ν') (orderLists S σ)) hf L Y
  exact isTorAcyclic_induced firstBlock_mul_orderIdem.1 firstBlock_mul_orderIdem.2
    (isTorAcyclic_firstBlock hν hν' hnd (hY σ (List.Perm.refl σ)))
    (isTorAcyclic_firstBlock hν (hν'.trans (Multiset.coe_eq_coe.2 hperm))
      ((List.perm_append_left_iff σ₀).2 hperm |>.nodup_iff.1 hnd) (hY τ hperm))

end FloerLinks.Webster

end
