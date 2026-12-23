/-
The linking matrix of a word with a kink inserted in it.
-/
import Canon.Lemmas.Braid.ClosedBraid.InnerStrand
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureSelfLinking
import Canon.Lemmas.Braid.LabelledMarkov

/-!
# A kink inside a word

A crossing of a new innermost strand with the last old one, inserted between two parts of a
word, changes the diagonal of the linking matrix at the component through that place by the sign
of the crossing and nowhere else.  The diagonal is the same for homotopic loops of
configurations, as the linking number with the vertical push-off.

## Main definitions

* `FieldTheoryResults.Orbifold.kinkWord A B k b`: the word with the crossing inserted.

## Main results

* `FieldTheoryResults.Orbifold.linkingMatrix_kinkWord`: its diagonal.
* `FieldTheoryResults.Orbifold.linkingMatrix_eq_of_confHomotopic`: the invariance.
-/

open Set Function
open Braid Braid.ClosedBraid ReshetikhinTuraev

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n m : ℕ}

/-- The word `A`, then the crossing of the slot `k` with the next one, then `B`, on one more
strand. -/
def kinkWord (A B : List (Fin (n - 1) × Bool)) (k : Fin (n + 1 - 1)) (b : Bool) :
    List (Fin (n + 1 - 1) × Bool) :=
  A.map liftLetter ++ (k, b) :: B.map liftLetter

/-- **The diagonal of the linking matrix with a kink.** -/
theorem linkingMatrix_kinkWord {A B : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    (hf : ∀ x, ∃! c, (strandPerm (A ++ B)).SameCycle (f c) x) (k : Fin n) (hk : k.val + 1 = n)
    (b : Bool)
    (hf' : ∀ x, ∃! c,
      (strandPerm (kinkWord A B ⟨k.val, by omega⟩ b)).SameCycle (f c).castSucc x) (c : Fin m) :
    linkingMatrix (kinkWord A B ⟨k.val, by omega⟩ b)
        (Component.mk _ (f c).castSucc) (Component.mk _ (f c).castSucc) =
      linkingMatrix (A ++ B) (Component.mk _ (f c)) (Component.mk _ (f c)) +
        if (strandPerm (A ++ B)).SameCycle (f c) ((strandPerm A)⁻¹ k) then
          if b then 1 else -1 else 0 := by
  classical
  choose lab hlab hlabu using hf
  have hinv : ∀ x, lab (strandPerm (A ++ B) x) = lab x := fun x => (hlabu _ (lab x)
    ((hlab x).trans (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ x)))).symm
  have hbase : ∀ i, lab (f i) = i := fun i =>
    (hlabu (f i) i (Equiv.Perm.SameCycle.refl _ _)).symm
  have hcycle : ∀ x, (strandPerm (A ++ B)).SameCycle (f c) x ↔ lab x = c := fun x =>
    ⟨fun h => (hlabu x c h).symm, fun h => h ▸ hlab x⟩
  -- the labels between the two parts
  set lab₁ : Fin n → Fin m := lab ∘ ⇑(strandPerm A)⁻¹ with hlab₁def
  have h₁A : ∀ x, lab₁ (strandPerm A x) = lab x := fun x => by simp [hlab₁def]
  have hB : ∀ x, lab (strandPerm B x) = lab₁ x := fun x => by
    obtain ⟨y, rfl⟩ := (strandPerm A).surjective x
    rw [h₁A]
    simpa [strandPerm_append] using hinv y
  set c₀ := lab₁ k with hc₀
  set lab' : Fin (n + 1) → Fin m := Fin.snoc (α := fun _ => Fin m) lab c₀ with hlab'
  set lab₁' : Fin (n + 1) → Fin m := Fin.snoc (α := fun _ => Fin m) lab₁ c₀ with hlab₁'
  have hc : ∀ x : Fin n, lab' x.castSucc = lab x := fun x =>
    Fin.snoc_castSucc (α := fun _ => Fin m) _ _ x
  have hc₁ : ∀ x : Fin n, lab₁' x.castSucc = lab₁ x := fun x =>
    Fin.snoc_castSucc (α := fun _ => Fin m) _ _ x
  have hl : lab' (Fin.last n) = c₀ := Fin.snoc_last (α := fun _ => Fin m) _ _
  have hl₁ : lab₁' (Fin.last n) = c₀ := Fin.snoc_last (α := fun _ => Fin m) _ _
  have hA' : ∀ x, lab₁' (strandPerm (A.map liftLetter) x) = lab' x := fun x => by
    induction x using Fin.lastCases with
    | last => rw [strandPerm_map_liftLetter_last, hl₁, hl]
    | cast x => rw [strandPerm_map_liftLetter_castSucc, hc₁, h₁A, hc]
  have hB' : ∀ x, lab' (strandPerm (B.map liftLetter) x) = lab₁' x := fun x => by
    induction x using Fin.lastCases with
    | last => rw [strandPerm_map_liftLetter_last, hl₁, hl]
    | cast x => rw [strandPerm_map_liftLetter_castSucc, hc₁, hc, hB]
  have hswap : lab₁' ∘ ⇑(BraidGroup.adjSwap (n + 1) (⟨k.val, by omega⟩ : Fin (n + 1 - 1))) =
      lab₁' := snoc_comp_adjSwap lab₁ k hk
  have hinv' : ∀ x, lab' (strandPerm (kinkWord A B ⟨k.val, by omega⟩ b) x) = lab' x := fun x => by
    rw [kinkWord, strandPerm_append, strandPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hB', show lab₁' (BraidGroup.adjSwap (n + 1) (⟨k.val, by omega⟩ : Fin (n + 1 - 1))
        (strandPerm (A.map liftLetter) x)) = lab₁' (strandPerm (A.map liftLetter) x) from
        congrFun hswap _, hA']
  have hinvA : lab' ∘ ⇑(strandPerm (A.map liftLetter))⁻¹ = lab₁' := funext fun x => by
    obtain ⟨y, rfl⟩ := (strandPerm (A.map liftLetter)).surjective x
    simp [hA']
  have e₀ : lab₁' ⟨k.val, by omega⟩ = c₀ := hc₁ k
  have e₁ : lab₁' ⟨k.val + 1, by omega⟩ = c₀ := by
    rw [← hl₁]; exact congrArg lab₁' (Fin.ext hk)
  rw [linkingMatrix_self_eq_weightedExponent hf' hinv' (fun i => (hc (f i)).trans (hbase i)) c,
    linkingMatrix_self_eq_weightedExponent (fun x => ⟨lab x, hlab x, hlabu x⟩) hinv hbase c,
    kinkWord, weightedExponent_append, hinvA, weightedExponent_cons, hswap,
    weightedExponent_append, ← hlab₁def]
  rw [show weightedExponent (fun x y => if x = c ∧ y = c then (1 : ℤ) else 0)
        (A.map liftLetter) lab' = weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) A lab
      from weightedExponent_map_castSucc _ A lab lab' hc,
    show weightedExponent (fun x y => if x = c ∧ y = c then (1 : ℤ) else 0)
        (B.map liftLetter) lab₁' =
          weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) B lab₁
      from weightedExponent_map_castSucc _ B lab₁ lab₁' hc₁]
  simp only [e₀, e₁, hcycle, and_self]
  rw [show lab ((strandPerm A)⁻¹ k) = c₀ from rfl]
  cases b <;> by_cases h : c₀ = c <;> simp [h] <;> ring

/-- **The diagonal of the linking matrix is invariant under homotopy** of the loops of
configurations. -/
theorem linkingMatrix_eq_of_confHomotopic {w w' : List (Fin (n - 1) × Bool)}
    (h : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (fun k θ => (strandPos w' k θ).1)
      (fun k θ => (strandPos w' k θ).2))
    (hw : strandPerm w' = strandPerm w) {f : Fin m → Fin n}
    (hf : ∀ x, ∃! c, (strandPerm w).SameCycle (f c) x) (c : Fin m) :
    linkingMatrix w' (Component.mk w' (f c)) (Component.mk w' (f c)) =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  have hf' : ∀ x, ∃! c, (strandPerm w').SameCycle (f c) x := by rwa [hw]
  have h₀ := isClosedBraidFrom_closedBraid w f hf
  have h₁ := isClosedBraidFrom_closedBraid w' f hf'
  have hb₀ : IsBraided (closedBraid w f hf) := IsClosedBraid.isBraided ⟨f, h₀⟩
  have hb₁ : IsBraided (closedBraid w' f hf') := IsClosedBraid.isBraided ⟨f, h₁⟩
  have hiso := upright_isotopic_of_confHomotopic h f hf _ _ hb₀ hb₁ (fun c t => h₀.2 c t)
    fun c t => by rw [h₁.2 c t, hw]
  obtain ⟨ε, hε, e⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₀, hε₀, e₀⟩ := IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq
    (K := upright (closedBraid w f hf) hb₀) h₀ (isBlackboard_upright _ hb₀) c
  obtain ⟨ε₁, hε₁, e₁⟩ := IsClosedBraidFrom.exists_pos_linkingIntegral_pushoff_eq
    (K := upright (closedBraid w' f hf') hb₁) h₁ (isBlackboard_upright _ hb₁) c
  set δ := min ε (min ε₀ ε₁) with hδdef
  have hδ : 0 < δ := lt_min hε (lt_min hε₀ hε₁)
  have h' := e δ hδ (min_le_left _ _) c
  rw [e₀ δ hδ ((min_le_right _ _).trans (min_le_left _ _)),
    e₁ δ hδ ((min_le_right _ _).trans (min_le_right _ _))] at h'
  exact_mod_cast (mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) h').symm

end FieldTheoryResults.Orbifold

end
