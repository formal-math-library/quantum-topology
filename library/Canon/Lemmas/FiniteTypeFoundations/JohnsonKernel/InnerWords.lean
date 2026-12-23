/-
The words whose conjugation is realised by automorphisms fixing the surface word.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Words

/-!
# Conjugations modulo the surface word

An automorphism `α` fixing the surface word realises the word `w` when it is the conjugation by
`w` modulo the normal closure of the surface word.  The words realised in a subgroup form a
subgroup, stable under the stabiliser if the subgroup is normal.  In genus at least two every
word is realised; and if a normal subgroup holds the twists about the curves that bound the first
handle and all but the last handle, then it realises every product of commutators.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.realisedWords_top`: every word is realised.
* `FiniteTypeFoundations.JohnsonKernel.commutator_le_realisedWords_of_mem`,
  `FiniteTypeFoundations.JohnsonKernel.commutator_le_realisedWords`: the products of commutators.
* `FiniteTypeFoundations.JohnsonKernel.cl_eq_zero_of_realises`: a realised word of an automorphism
  trivial modulo the third term of the lower central series has class zero.
-/

open scoped commutatorElement
open QuotientGroup (mk)

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB autOfImages)
open MoritaCore (Aut Vec cl handleTwist quadraticLift freeClass)

variable {g n : ℕ}

variable (g) in
/-- The normal closure of the surface word. -/
abbrev wordClosure : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
  Subgroup.normalClosure {Surface.surfaceRelator g}

/-- The automorphism is the conjugation by `w` modulo the normal closure of the surface word. -/
def Realises (α : wordStabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) : Prop :=
  ∀ z, (w * z * w⁻¹)⁻¹ * (α : Aut g) z ∈ wordClosure g

/-- Realisation as an equation in the surface group. -/
theorem realises_iff {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)} :
    Realises α w ↔
      ∀ z, (mk ((α : Aut g) z) : _ ⧸ wordClosure g) = mk w * mk z * (mk w)⁻¹ := by
  simp only [Realises, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv]
  exact forall_congr' fun z => (QuotientGroup.eq.symm.trans eq_comm)

/-- It suffices to check realisation on the generators. -/
theorem realises_of_gen {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (h : ∀ a, (mk ((α : Aut g) (FreeGroup.of a)) : _ ⧸ wordClosure g) =
      mk w * mk (FreeGroup.of a) * (mk w)⁻¹) : Realises α w :=
  realises_iff.2 fun z => DFunLike.congr_fun
    (FreeGroup.ext_hom ((QuotientGroup.mk' (wordClosure g)).comp (α : Aut g).toMonoidHom)
      ((MulAut.conj (mk w : _ ⧸ wordClosure g)).toMonoidHom.comp (QuotientGroup.mk' _))
      fun a => h a) z

/-- An automorphism fixing the surface word is defined on the surface group. -/
theorem mk_apply_congr (β : wordStabilizer g) {x y : FreeGroup (Fin g ⊕ Fin g)}
    (h : (mk x : _ ⧸ wordClosure g) = mk y) :
    (mk ((β : Aut g) x) : _ ⧸ wordClosure g) = mk ((β : Aut g) y) := by
  have hle : wordClosure g ≤ (wordClosure g).comap (β : Aut g).toMonoidHom :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        show (β : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g from β.2]
      exact Subgroup.subset_normalClosure rfl))
  rw [QuotientGroup.eq] at h ⊢
  simpa using hle h

/-- **The words realised in a subgroup.** -/
def realisedWords (S : Subgroup (wordStabilizer g)) : Subgroup (FreeGroup (Fin g ⊕ Fin g)) where
  carrier := {w | ∃ α ∈ S, Realises α w}
  one_mem' := ⟨1, one_mem _, realises_iff.2 fun z => by simp⟩
  mul_mem' := fun {v w} ⟨α, hα, hv⟩ ⟨β, hβ, hw⟩ => ⟨α * β, mul_mem hα hβ, realises_iff.2 fun z => by
    have h1 := mk_apply_congr α (x := (β : Aut g) z) (y := w * z * w⁻¹)
      (by rw [realises_iff.1 hw z]; rfl)
    rw [Subgroup.coe_mul, MulAut.mul_apply, h1, realises_iff.1 hv]
    simp [mul_assoc]⟩
  inv_mem' := fun {w} ⟨α, hα, hw⟩ => ⟨α⁻¹, inv_mem hα, realises_iff.2 fun z => by
    have h1 := realises_iff.1 hw ((α : Aut g)⁻¹ z)
    rw [MulAut.apply_inv_self] at h1
    rw [InvMemClass.coe_inv, h1, QuotientGroup.mk_inv]
    group⟩

/-- An element that conjugates a subgroup into itself maps the words realised in it to
themselves. -/
theorem apply_mem_realisedWords_of_conj {S : Subgroup (wordStabilizer g)} {β : wordStabilizer g}
    (hβ : ∀ α ∈ S, β * α * β⁻¹ ∈ S) {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : w ∈ realisedWords S) : (β : Aut g) w ∈ realisedWords S := by
  obtain ⟨α, hα, hw⟩ := hw
  refine ⟨β * α * β⁻¹, hβ α hα, realises_iff.2 fun z => ?_⟩
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rw [mk_apply_congr β (y := w * (β : Aut g)⁻¹ z * w⁻¹) (realises_iff.1 hw _), map_mul, map_mul,
    map_inv, MulAut.apply_inv_self]
  rfl

/-- The stabiliser permutes the words realised in a normal subgroup. -/
theorem apply_mem_realisedWords {S : Subgroup (wordStabilizer g)} [S.Normal]
    (β : wordStabilizer g) {w : FreeGroup (Fin g ⊕ Fin g)} (hw : w ∈ realisedWords S) :
    (β : Aut g) w ∈ realisedWords S :=
  apply_mem_realisedWords_of_conj (fun α hα => Subgroup.Normal.conj_mem inferInstance α hα β) hw

/-- The images of the generators under the push of the loop `a 0` or its inverse. -/
def pushImages (n : ℕ) (e : Bool) : Fin (n + 1) ⊕ Fin (n + 1) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  let Y := genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ *
    FreeGroup.map (behind n) (Surface.surfaceRelator n)
  let q := if e then Y else Y⁻¹
  Sum.elim (fun j => if j = 0 then genA j else q * genA j * q⁻¹)
    (fun j => if j = 0 then q * genB j else q * genB j * q⁻¹)

/-- A lift that conjugates the handles behind the first conjugates their words. -/
theorem lift_pushImages_map (e : Bool) (u : FreeGroup (Fin n ⊕ Fin n)) :
    FreeGroup.lift (pushImages n e) (FreeGroup.map (behind n) u) =
      MulAut.conj (pushImages n e (.inr 0) * (genB 0)⁻¹) (FreeGroup.map (behind n) u) := by
  refine DFunLike.congr_fun (f := (FreeGroup.lift (pushImages n e)).comp
    (FreeGroup.map (behind n))) (g := (MulAut.conj _).toMonoidHom.comp
      (FreeGroup.map (behind n))) (FreeGroup.ext_hom _ _ fun a => ?_) u
  rcases a with i | i <;> cases e <;>
    simp [pushImages, behind, Fin.succ_ne_zero, genA, genB, mul_assoc]

/-- The two tables of the push are inverse to each other. -/
theorem lift_pushImages (e : Bool) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    FreeGroup.lift (pushImages n e) (pushImages n (!e) x) = FreeGroup.of x := by
  have hC := lift_pushImages_map (n := n) e (Surface.surfaceRelator n)
  rcases x with j | j <;> by_cases hj : j = 0 <;> cases e <;>
    simp [pushImages, genA, genB, hj, map_mul, map_inv, MulAut.conj_apply] at hC ⊢ <;>
    simp [hC] <;> group

/-- The push of the loop `a 0`: the handles behind the first are conjugated by a word equal to
`(a 0)⁻¹` in the surface group. -/
def handlePush (n : ℕ) : wordStabilizer (n + 1) :=
  ⟨autOfImages (pushImages n true) (pushImages n false)
      (fun x => lift_pushImages false x) (fun x => lift_pushImages true x), by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    show FreeGroup.lift (pushImages n true) _ = _
    rw [surfaceRelator_succ, map_mul, lift_pushImages_map, map_commutatorElement]
    simp [pushImages, genA, genB, commutatorElement_def]
    group⟩

/-- The push realises `(a 0)⁻¹` after the twist `alpha 0`. -/
theorem realises_handlePush (n : ℕ) : Realises (handlePush n * alpha 0) (genA 0)⁻¹ := by
  have hz : (mk (Surface.surfaceRelator (n + 1)) : _ ⧸ wordClosure (n + 1)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hC : (mk (FreeGroup.map (behind n) (Surface.surfaceRelator n)) : _ ⧸ wordClosure (n + 1)) =
      mk (genB 0) * mk (genA 0) * (mk (genB 0))⁻¹ * (mk (genA 0))⁻¹ := by
    have h := (congrArg (QuotientGroup.mk' (wordClosure (n + 1)))
      (surfaceRelator_succ (n := n))).symm.trans hz
    rw [map_mul, map_commutatorElement, mul_eq_one_iff_inv_eq, commutatorElement_inv,
      commutatorElement_def] at h
    exact h.symm
  refine realises_of_gen fun a => ?_
  rcases a with j | j <;> by_cases hj : j = 0
  all_goals simp [handlePush, pushImages, hj, alpha_beta_gen, genA, genB] at hC ⊢
  all_goals simp [hC, mul_assoc]

/-- The inverse of an exchange carries a handle to the next. -/
theorem exchange_symm_gen (k : Fin n) :
    (exchange k : Aut (n + 1))⁻¹ (genA k.castSucc) = genA k.succ ∧
      (exchange k : Aut (n + 1))⁻¹ (genB k.castSucc) = genB k.succ := by
  have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
  simp [MulAut.inv_apply, MulEquiv.symm_apply_eq, genA, genB, exchange_gen, exchangeImages, hne]

/-- A normal subgroup that realises `a 0` realises every word. -/
theorem realisedWords_eq_top {S : Subgroup (wordStabilizer (n + 1))} [S.Normal]
    (ha : genA 0 ∈ realisedWords S) : realisedWords S = ⊤ := by
  set P := realisedWords S
  have hb : genB 0 ∈ P := by
    have := mul_mem (inv_mem ha) (apply_mem_realisedWords (beta 0) ha)
    rwa [(alpha_beta_gen 0 0).2.2.1, if_pos rfl, inv_mul_cancel_left] at this
  have hall : ∀ i, genA i ∈ P ∧ genB i ∈ P := fun i => by
    induction i using Fin.induction with
    | zero => exact ⟨ha, hb⟩
    | succ k ih =>
      rw [← (exchange_symm_gen k).1, ← (exchange_symm_gen k).2]
      exact ⟨apply_mem_realisedWords (exchange k)⁻¹ ih.1,
        apply_mem_realisedWords (exchange k)⁻¹ ih.2⟩
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i | i, rfl⟩
  exacts [(hall i).1, (hall i).2]

/-- **Every word is realised.** -/
theorem realisedWords_top (n : ℕ) :
    realisedWords (⊤ : Subgroup (wordStabilizer (n + 1))) = ⊤ :=
  realisedWords_eq_top
    (by simpa using inv_mem (show (genA 0)⁻¹ ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 1)))
      from ⟨_, trivial, realises_handlePush n⟩))

/-- The words realised in a normal subgroup form a normal subgroup. -/
theorem realisedWords_normal {S : Subgroup (wordStabilizer (n + 1))} [S.Normal] :
    (realisedWords S).Normal := ⟨fun w hw v => by
  obtain ⟨β, -, hβ⟩ : v ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 1))) :=
    realisedWords_top n ▸ trivial
  obtain ⟨α, hα, h⟩ := apply_mem_realisedWords β hw
  refine ⟨α, hα, realises_iff.2 fun z => ?_⟩
  rw [realises_iff.1 h, realises_iff.1 hβ]
  rfl⟩

/-- The twists about the curves that bound some of the first handles, on the generators of a
handle outside. -/
theorem handleTwist_gen {h m : ℕ} (e : h + m = g) (j : Fin g) :
    ((e ▸ handleTwist h m : wordStabilizer g) : Aut g) (genA j) =
        (if (j : ℕ) < h then MulAut.conj (List.ofFn fun i : Fin h =>
          ⁅genA (⟨i, by omega⟩ : Fin g), genB ⟨i, by omega⟩⁆).prod else 1) (genA j) ∧
      ((e ▸ handleTwist h m : wordStabilizer g) : Aut g) (genB j) =
        (if (j : ℕ) < h then MulAut.conj (List.ofFn fun i : Fin h =>
          ⁅genA (⟨i, by omega⟩ : Fin g), genB ⟨i, by omega⟩⁆).prod else 1) (genB j) := by
  subst e
  have hW : FreeGroup.map (MoritaCore.inclusion h m) (Surface.surfaceRelator h) =
      (List.ofFn fun i : Fin h =>
        ⁅genA (⟨i, by omega⟩ : Fin (h + m)), genB ⟨i, by omega⟩⁆).prod := by
    simp [Surface.surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
      Function.comp_def, map_commutatorElement, MoritaCore.inclusion, genA, genB]
    rfl
  induction j using Fin.addCases with
  | left i =>
    simp [← hW, handleTwist, MoritaCore.relatorConj, MoritaCore.coe_addHandles,
      MoritaCore.addHandlesAut_of, MoritaCore.addImages, MoritaCore.inclusion, genA, genB]
  | right i =>
    simp [handleTwist, MoritaCore.coe_addHandles, MoritaCore.addHandlesAut_of,
      MoritaCore.addImages, genA, genB]

/-- A cycle of exchanges carries the first handle to the `k`-th. -/
theorem exists_cycle (k : Fin (n + 1)) : ∃ β : wordStabilizer (n + 1),
    (β : Aut (n + 1)) (genA 0) = genA k ∧ (β : Aut (n + 1)) (genB 0) = genB k ∧
      ∀ i : Fin n, (k ≤ i.castSucc → (β : Aut (n + 1)) (genA i.succ) = genA i.succ ∧
          (β : Aut (n + 1)) (genB i.succ) = genB i.succ) ∧
        (i.castSucc < k →
          (β : Aut (n + 1)) (genA i.succ) =
            ⁅genA k, genB k⁆⁻¹ * genA i.castSucc * ⁅genA k, genB k⁆ ∧
          (β : Aut (n + 1)) (genB i.succ) =
            ⁅genA k, genB k⁆⁻¹ * genB i.castSucc * ⁅genA k, genB k⁆) := by
  induction k using Fin.induction with
  | zero => exact ⟨1, rfl, rfl, fun i => ⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩⟩
  | succ k ih =>
    obtain ⟨β, hA, hB, hi⟩ := ih
    obtain ⟨eA, eB⟩ := exchange_symm_gen k
    have hoff : ∀ j, j ≠ k.castSucc → j ≠ k.succ →
        (exchange k : Aut (n + 1))⁻¹ (genA j) = genA j ∧
          (exchange k : Aut (n + 1))⁻¹ (genB j) = genB j := fun j h h' => by
      simp [MulAut.inv_apply, MulEquiv.symm_apply_eq, genA, genB, exchange_gen, exchangeImages,
        h, h']
    have hq : (exchange k : Aut (n + 1))⁻¹ (genA k.succ) =
          ⁅genA k.succ, genB k.succ⁆⁻¹ * genA k.castSucc * ⁅genA k.succ, genB k.succ⁆ ∧
        (exchange k : Aut (n + 1))⁻¹ (genB k.succ) =
          ⁅genA k.succ, genB k.succ⁆⁻¹ * genB k.castSucc * ⁅genA k.succ, genB k.succ⁆ := by
      have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
      simp [MulAut.inv_apply, MulEquiv.symm_apply_eq, genA, genB, exchange_gen, exchangeImages,
        map_commutatorElement, hne]
      simp [commutatorElement_def, mul_assoc]
    refine ⟨(exchange k)⁻¹ * β, ?_, ?_, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply, hA, hB, eA, eB]
    · simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h
      have hk : k.castSucc ≤ i.castSucc := Fin.le_def.2 (by simp; omega)
      rw [((hi i).1 hk).1, ((hi i).1 hk).2]
      exact hoff _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    · simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h
      rcases eq_or_ne (i : ℕ) k with hik | hik
      · obtain rfl : i = k := Fin.ext hik
        rw [((hi i).1 le_rfl).1, ((hi i).1 le_rfl).2]
        exact hq
      · have hk : i.castSucc < k.castSucc := Fin.lt_def.2 (by simp; omega)
        obtain ⟨h1, h2⟩ := (hi i).2 hk
        obtain ⟨o1, o2⟩ := hoff i.castSucc (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)
        rw [h1, h2, map_mul, map_mul, map_mul, map_mul, map_inv, map_commutatorElement, eA, eB,
          o1, o2]
        exact ⟨rfl, rfl⟩

/-- The commutator of the last handle is realised by the twists about the first handle and about
all but the last. -/
theorem exists_realises_lastCommutator (e : 1 + (n + 1) = n + 2) : ∃ β : wordStabilizer (n + 2),
    Realises ((handleTwist (n + 1) 1 : wordStabilizer (n + 2))⁻¹ *
        (β * (e ▸ handleTwist 1 (n + 1)) * β⁻¹))
      ⁅genA (Fin.last (n + 1)), genB (Fin.last (n + 1))⁆ := by
  set l : Fin (n + 2) := Fin.last (n + 1)
  obtain ⟨β, hA, hB, hi⟩ := exists_cycle (n := n + 1) l
  set t := (e ▸ handleTwist 1 (n + 1) : wordStabilizer (n + 2))
  set t' := β * t * β⁻¹
  have ht : ∀ u, (t' : Aut (n + 2)) ((β : Aut (n + 2)) u) =
      (β : Aut (n + 2)) ((t : Aut (n + 2)) u) := fun u => by simp [t']
  have h0 := handleTwist_gen (show 1 + (n + 1) = n + 2 by omega) (0 : Fin (n + 2))
  have hs := fun i : Fin (n + 1) =>
    handleTwist_gen (show 1 + (n + 1) = n + 2 by omega) i.succ
  simp only [Fin.val_zero, Nat.zero_lt_one, if_true, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, MulAut.conj_apply] at h0
  simp only [Fin.val_succ, show ∀ m : ℕ, ¬ m + 1 < 1 from fun m => by omega, if_false,
    MulAut.one_apply] at hs
  have hlA : (t' : Aut (n + 2)) (genA l) = ⁅genA l, genB l⁆ * genA l * ⁅genA l, genB l⁆⁻¹ ∧
      (t' : Aut (n + 2)) (genB l) = ⁅genA l, genB l⁆ * genB l * ⁅genA l, genB l⁆⁻¹ := by
    rw [← hA, ← hB, ht, ht, h0.1, h0.2]
    simp [map_commutatorElement]
  have hC : (t' : Aut (n + 2)) ⁅genA l, genB l⁆ = ⁅genA l, genB l⁆ := by
    rw [map_commutatorElement, hlA.1, hlA.2]
    simp only [commutatorElement_def]
    group
  have hoff : ∀ i : Fin (n + 1), (t' : Aut (n + 2)) (genA i.castSucc) = genA i.castSucc ∧
      (t' : Aut (n + 2)) (genB i.castSucc) = genB i.castSucc := fun i => by
    obtain ⟨h1, h2⟩ := (hi i).2 (Fin.castSucc_lt_last i)
    have k1 := (ht (genA i.succ)).trans (congrArg _ (hs i).1)
    have k2 := (ht (genB i.succ)).trans (congrArg _ (hs i).2)
    rw [h1, map_mul, map_mul, map_inv, hC] at k1
    rw [h2, map_mul, map_mul, map_inv, hC] at k2
    exact ⟨mul_left_cancel (mul_right_cancel k1), mul_left_cancel (mul_right_cancel k2)⟩
  refine ⟨β, realises_of_gen fun a => ?_⟩
  change (mk (((handleTwist (n + 1) 1 : wordStabilizer (n + 2))⁻¹ * t' : wordStabilizer (n + 2)).1
    (FreeGroup.of a)) : _ ⧸ wordClosure (n + 2)) = _
  have hz : (mk (List.ofFn fun i : Fin (n + 1) =>
      ⁅genA (⟨i, by omega⟩ : Fin (n + 2)), genB ⟨i, by omega⟩⁆).prod :
      _ ⧸ wordClosure (n + 2)) = (mk ⁅genA l, genB l⁆)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    have hrel : (List.ofFn fun i : Fin (n + 1) =>
        ⁅genA (⟨i, by omega⟩ : Fin (n + 2)), genB ⟨i, by omega⟩⁆).prod * ⁅genA l, genB l⁆ =
        Surface.surfaceRelator (n + 2) := by
      rw [Surface.surfaceRelator, List.ofFn_succ' (n := n + 1), List.concat_eq_append,
        List.prod_append, List.prod_singleton]
      simp only [← commutatorElement_def]
      rfl
    rw [hrel]
    exact Subgroup.subset_normalClosure rfl
  set T : wordStabilizer (n + 2) := handleTwist (n + 1) 1
  have hT := fun j => handleTwist_gen (show (n + 1) + 1 = n + 2 from rfl) j
  have hTA : ∀ j : Fin (n + 1), (T : Aut (n + 2)) (genA j.castSucc) = _ ∧
      (T : Aut (n + 2)) (genB j.castSucc) = _ := fun j => hT j.castSucc
  have hTl := hT l
  simp only [l, Fin.val_last, lt_irrefl, if_false, MulAut.one_apply] at hTl
  simp only [Fin.val_castSucc, Fin.is_lt, if_true, MulAut.conj_apply] at hTA
  change (T : Aut (n + 2)) (genA l) = genA l ∧ (T : Aut (n + 2)) (genB l) = genB l at hTl
  have key : ∀ x y : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)),
      (mk ((T : Aut (n + 2)) (⁅genA l, genB l⁆ * x * ⁅genA l, genB l⁆⁻¹)) :
          _ ⧸ wordClosure (n + 2)) = mk y →
        (mk ((T : Aut (n + 2))⁻¹ y) :
          _ ⧸ wordClosure (n + 2)) =
        mk ⁅genA l, genB l⁆ * mk x * (mk ⁅genA l, genB l⁆)⁻¹ := by
    intro x y h
    have := mk_apply_congr T⁻¹ h
    rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at this
    exact this.symm
  have hTC : (T : Aut (n + 2)) ⁅genA l, genB l⁆ = ⁅genA l, genB l⁆ := by
    rw [map_commutatorElement, hTl.1, hTl.2]
  simp only [Subgroup.coe_mul, MulAut.mul_apply, InvMemClass.coe_inv]
  rcases a with j | j <;> induction j using Fin.lastCases with
  | last =>
    first
      | (change _ = _ * mk (genA l) * _; rw [hlA.1])
      | (change _ = _ * mk (genB l) * _; rw [hlA.2])
    refine key _ _ ?_
    simp only [map_mul, map_inv, hTC, hTl]
  | cast j =>
    first
      | (change _ = _ * mk (genA j.castSucc) * _; rw [(hoff j).1])
      | (change _ = _ * mk (genB j.castSucc) * _; rw [(hoff j).2])
    refine key _ _ ?_
    simp only [map_mul, map_inv, hTC, hTA, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hz]
    group

/-- **Products of commutators are realised** by a normal subgroup that realises the commutator of
the last handle. -/
theorem commutator_le_realisedWords_of_mem (N : Subgroup (wordStabilizer (n + 2))) [N.Normal]
    (hl : ⁅genA (Fin.last (n + 1)), genB (Fin.last (n + 1))⁆ ∈ realisedWords N) :
    commutator (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))) ≤ realisedWords N := by
  set W := realisedWords N
  have : W.Normal := realisedWords_normal
  let q := QuotientGroup.mk' W
  set l : Fin (n + 2) := Fin.last (n + 1)
  -- the generators commute modulo the realised words
  have hsw : ∀ (k : Fin (n + 1)) (j : Fin (n + 2)), ⁅genA j, genB j⁆ ∈ W → j = k.succ →
      ⁅genA k.castSucc, genB k.castSucc⁆ ∈ W := fun k j hj e => by
    subst e
    have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ (i := k)).ne'
    simpa [map_commutatorElement, genA, genB, exchange_gen, exchangeImages, hne] using
      apply_mem_realisedWords (exchange k) hj
  have hc : ∀ j, ⁅genA j, genB j⁆ ∈ W := fun j => by
    induction j using Fin.reverseInduction with
    | last => exact hl
    | cast k ih => exact hsw k _ ih rfl
  let A := fun j => q (genA j)
  let B := fun j => q (genB j)
  have hq : ∀ {x y}, ⁅x, y⁆ ∈ W ↔ Commute (q x) (q y) := fun {x y} => by
    rw [← QuotientGroup.eq_one_iff, show (mk ⁅x, y⁆ : _ ⧸ W) = q ⁅x, y⁆ from rfl,
      map_commutatorElement, commutatorElement_eq_one_iff_commute]
  have hAB : ∀ j, Commute (A j) (B j) := fun j => hq.1 (hc j)
  have hmove : ∀ (β : wordStabilizer (n + 2)) (x y : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))),
      Commute (q x) (q y) → Commute (q ((β : Aut (n + 2)) x)) (q ((β : Aut (n + 2)) y)) :=
    fun β x y h => hq.1 (map_commutatorElement (β : Aut (n + 2)) x y ▸
      apply_mem_realisedWords β (hq.2 h))
  let R := fun i j : Fin (n + 2) => Commute (A i) (A j) ∧ Commute (A i) (B j) ∧
    Commute (B i) (A j) ∧ Commute (B i) (B j)
  have h01 : R 0 1 := by
    have hg := hmove (gamma (0 : Fin (n + 1))) _ _ (hAB 0)
    have e1 : q ((gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genA 0)) = A 0 := by
      simp [A, genA, gamma_gen, joinImages]
    have e2 : q ((gamma (0 : Fin (n + 1)) : Aut (n + 2)) (genB 0)) =
        B 0 * (A 0)⁻¹ * (B 0)⁻¹ * A 1 * B 0 := by
      simp [A, B, genA, genB, gamma_gen, joinImages, joinWord]
    rw [e1, e2] at hg
    have haa : Commute (A 0) (A 1) := by
      have h' := (((((hAB 0).mul_right ((Commute.refl (A 0)).inv_right)).mul_right
        (hAB 0).inv_right).inv_right).mul_right hg).mul_right (hAB 0).inv_right
      simpa [mul_assoc] using h'
    have hb0 := alpha_beta_gen (0 : Fin (n + 2))
    have hb1 := alpha_beta_gen (1 : Fin (n + 2))
    have hab : Commute (A 0) (B 1) := by
      have h := hmove (beta 1) _ _ haa
      rw [(hb1 0).2.2.1, (hb1 1).2.2.1, if_neg (by simp), if_pos rfl, map_mul] at h
      simpa [A, B, mul_assoc] using haa.inv_right.mul_right h
    have hba : Commute (B 0) (A 1) := by
      have h := hmove (beta 0) _ _ haa
      rw [(hb0 0).2.2.1, (hb0 1).2.2.1, if_pos rfl, if_neg (by simp), map_mul] at h
      simpa [A, B, mul_assoc] using haa.inv_left.mul_left h
    have hbb : Commute (B 0) (B 1) := by
      have h := hmove (beta 1) _ _ hba
      rw [(hb1 0).2.2.2, (hb1 1).2.2.1, if_pos rfl, map_mul] at h
      simpa [A, B, mul_assoc] using hba.inv_right.mul_right h
    exact ⟨haa, hab, hba, hbb⟩
  have hswap : ∀ (k : Fin (n + 1)) (i : Fin (n + 2)),
      q ((exchange k : Aut (n + 2)) (genA i)) = A (Equiv.swap k.castSucc k.succ i) ∧
        q ((exchange k : Aut (n + 2)) (genB i)) = B (Equiv.swap k.castSucc k.succ i) := by
    intro k i
    have hc1 : q ⁅genA k.castSucc, genB k.castSucc⁆ = 1 := (QuotientGroup.eq_one_iff _).2 (hc _)
    simp only [genA, genB] at hc1
    simp only [A, B, genA, genB, exchange_gen, exchangeImages, if_true, Sum.elim_inl,
      Sum.elim_inr, Equiv.swap_apply_def]
    constructor <;> split_ifs <;> simp only [map_mul, map_inv, hc1, one_mul, inv_one, mul_one]
  have hR : ∀ (k : Fin (n + 1)) i j, R i j →
      R (Equiv.swap k.castSucc k.succ i) (Equiv.swap k.castSucc k.succ j) := by
    intro k i j ⟨h1, h2, h3, h4⟩
    simp only [R, ← (hswap k _).1, ← (hswap k _).2]
    exact ⟨hmove _ _ _ h1, hmove _ _ _ h2, hmove _ _ _ h3, hmove _ _ _ h4⟩
  have h0 : ∀ j : Fin (n + 1), R 0 j.succ := fun j => by
    induction j using Fin.induction with
    | zero => exact h01
    | succ j ih =>
      have := hR j.succ _ _ ih
      rwa [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (Fin.succ_ne_zero _).symm,
        ← Fin.succ_castSucc, Equiv.swap_apply_left] at this
  have hlt : ∀ i j : Fin (n + 2), i < j → R i j := fun i => by
    induction i using Fin.induction with
    | zero =>
      intro j hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj.ne'
      exact h0 j
    | succ i ih =>
      intro j hj
      have := hR i _ _ (ih j (Fin.castSucc_lt_succ.trans hj))
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_lt_succ.trans hj).ne' hj.ne'] at this
  have hgen : ∀ a b, Commute (q (FreeGroup.of a)) (q (FreeGroup.of b)) := by
    rintro (i | i) (j | j) <;> rcases lt_trichotomy i j with h | rfl | h
    all_goals first
      | exact Commute.refl _
      | exact hAB _
      | exact (hAB _).symm
      | exact (hlt _ _ h).1
      | exact (hlt _ _ h).1.symm
      | exact (hlt _ _ h).2.1
      | exact (hlt _ _ h).2.2.1.symm
      | exact (hlt _ _ h).2.2.1
      | exact (hlt _ _ h).2.1.symm
      | exact (hlt _ _ h).2.2.2
      | exact (hlt _ _ h).2.2.2.symm
  refine Subgroup.commutator_le.2 fun x hx y hy => hq.2 ?_
  clear hx hy
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of a =>
    induction y using FreeGroup.induction_on with
    | C1 => simp
    | of b => exact hgen a b
    | inv_of b h => simpa using h.inv_right
    | mul u v hu hv => simpa using hu.mul_right hv
  | inv_of a h => simpa using h.inv_left
  | mul u v hu hv => simpa using hu.mul_left hv

/-- Products of commutators are realised in a normal subgroup that holds the twists about the
first handle and about all but the last. -/
theorem commutator_le_realisedWords (N : Subgroup (wordStabilizer (n + 2))) [N.Normal]
    (hfirst : ∀ e : 1 + (n + 1) = n + 2, (e ▸ handleTwist 1 (n + 1)) ∈ N)
    (hlast : ∀ e : (n + 1) + 1 = n + 2, (e ▸ handleTwist (n + 1) 1) ∈ N) :
    commutator (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))) ≤ realisedWords N :=
  have e : 1 + (n + 1) = n + 2 := by omega
  have ⟨β, hβ⟩ := exists_realises_lastCommutator e
  commutator_le_realisedWords_of_mem N
    ⟨_, mul_mem (inv_mem (hlast rfl)) (Subgroup.Normal.conj_mem inferInstance _ (hfirst e) β), hβ⟩

/-- **Realised by an automorphism that moves the first handle within the third term, a word has
class zero.** -/
theorem cl_eq_zero_of_realises_of_first (hg : 2 ≤ g) {θ : wordStabilizer g}
    {w : FreeGroup (Fin g ⊕ Fin g)} (hw : Realises θ w)
    (hθ : ∀ y : Fin g ⊕ Fin g, ((y.elim id id : Fin g) : ℕ) = 0 →
      (θ : Aut g) (FreeGroup.of y) * (FreeGroup.of y)⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) : cl w = 0 := by
  funext x
  -- a generator of the first handle and a form that kills the surface word
  let P : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℤ := fun p q =>
    (LinearMap.lsmul ℤ ℤ).compl₁₂ (LinearMap.proj p) (LinearMap.proj q)
  obtain ⟨y, B, hy0, hsum, hB⟩ : ∃ (y : Fin g ⊕ Fin g) (B : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℤ),
      ((y.elim id id : Fin g) : ℕ) = 0 ∧
      (∑ i, (B (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) -
        B (Pi.single (.inr i) 1) (Pi.single (.inl i) 1))) = 0 ∧
      ∀ v, B v (Pi.single y 1) - B (Pi.single y 1) v = v x := by
    have h01 : (⟨1, by omega⟩ : Fin g) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rcases x with a | a <;> by_cases ha : a = (⟨0, by omega⟩ : Fin g)
    · exact ⟨.inr a, P (.inl a) (.inr a) - P (.inl ⟨1, by omega⟩) (.inr ⟨1, by omega⟩),
        by simp [ha], by simp [P, Pi.single_apply], fun v => by simp [P, ha, h01]⟩
    · exact ⟨.inl ⟨0, by omega⟩, P (.inl a) (.inl ⟨0, by omega⟩), rfl,
        by simp [P], fun v => by simp [P, ha]⟩
    · exact ⟨.inl a, P (.inr a) (.inl a) - P (.inr ⟨1, by omega⟩) (.inl ⟨1, by omega⟩),
        by simp [ha], by simp [P, Pi.single_apply], fun v => by simp [P, ha, h01]⟩
    · exact ⟨.inl ⟨0, by omega⟩, P (.inr a) (.inl ⟨0, by omega⟩), rfl,
        by simp [P, Pi.single_apply, ha], fun v => by simp [P]⟩
  let φ := quadraticLift (fun a => Pi.single a (1 : ℤ)) B
  have hmul : ∀ u v, φ (u * v) = φ u + φ v + B (cl u) (cl v) :=
    MoritaCore.quadraticLift_mul _ _
  have hcomm : ∀ u v, φ ⁅u, v⁆ = B (cl u) (cl v) - B (cl v) (cl u) :=
    MoritaCore.quadraticLift_commutator _ _
  let S : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    { carrier := {e | cl e = 0 ∧ φ e = 0}
      one_mem' := ⟨by simp, MoritaCore.quadraticLift_one _ _⟩
      mul_mem' := fun {u v} ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by simp [h1, h3], by simp [*]⟩
      inv_mem' := fun {u} ⟨h1, h2⟩ => ⟨by simp [h1], by
        have := hmul u u⁻¹
        rw [mul_inv_cancel, show φ 1 = 0 from MoritaCore.quadraticLift_one _ _, h1, h2] at this
        simpa using this.symm⟩ }
  have : S.Normal := ⟨fun e ⟨h1, h2⟩ v => ⟨by simp [h1], by
    have h3 := hmul v v⁻¹
    rw [mul_inv_cancel, show φ 1 = 0 from MoritaCore.quadraticLift_one _ _] at h3
    rw [hmul, hmul, h2, MoritaCore.cl_mul, h1]
    simp only [map_zero, add_zero]
    linarith⟩⟩
  have hz : Surface.surfaceRelator g ∈ S := by
    refine ⟨MoritaCore.cl_surfaceRelator, ?_⟩
    simp only [φ, Surface.surfaceRelator, ← commutatorElement_def,
      MoritaCore.quadraticLift_prod_commutator]
    simpa [genA, genB] using hsum
  have hl1 : ∀ u ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1, cl u = 0 := by
    have hle : (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 ≤
        (FreeGroup.lift fun a => Multiplicative.ofAdd (Pi.single a (1 : ℤ) : Vec g)).ker := by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Abelianization.commutator_subset_ker _
    exact fun u hu => congrArg Multiplicative.toAdd (hle hu)
  have hl2 : (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 ≤ S := by
    rw [Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_le.2 fun u hu v _ => ⟨by simp, ?_⟩
    simp [hcomm, hl1 u hu]
  have hwy : ⁅w, FreeGroup.of y⁆ ∈ S := by
    have h1 : (w * FreeGroup.of y * w⁻¹)⁻¹ * (θ : Aut g) (FreeGroup.of y) ∈ S :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hz) (hw _)
    have h2 := mul_mem (this.conj_mem _ (inv_mem h1) ((θ : Aut g) (FreeGroup.of y)))
      (hl2 (hθ y hy0))
    rw [commutatorElement_def]
    convert h2 using 1
    group
  have h := hwy.2
  rw [hcomm] at h
  rw [MoritaCore.cl_of, hB] at h
  exact h

/-- **Realised by an automorphism trivial modulo the third term, a word has class zero.** -/
theorem cl_eq_zero_of_realises (hg : 2 ≤ g) {θ : wordStabilizer g}
    {w : FreeGroup (Fin g ⊕ Fin g)} (hw : Realises θ w)
    (hθ : ∀ u, (θ : Aut g) u * u⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) : cl w = 0 :=
  cl_eq_zero_of_realises_of_first hg hw fun _ _ => hθ _

end FiniteTypeFoundations.JohnsonKernel
