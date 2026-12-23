import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetMoves
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.KeepStrands
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Reduction

/-!
# One strand for each marked component

A braid with numbers, some of whose components are marked, presents a class for each set of
marks: surgery on the unmarked components and on those marked in the set. If the marked ones are
framed `±1` and link nothing, the braid may be changed, keeping all these classes, until each
mark is one fixed position: the self-crossings of a marked component are traded for unmarked
unknots, and then it loses a position by a destabilisation.

## Main definitions

* `Canon.BraidGroup.markSet`: the positions kept by a set of marks.
* `Canon.BraidGroup.IsMarkedPresentation`: the braid presents the given classes.

## Main results

* `Canon.BraidGroup.IsMarkedPresentation.exists_fixed`.
-/

noncomputable section

open Function

namespace Canon.BraidGroup

variable {d n : ℕ}

/-- The positions that are unmarked or marked in `S`. -/
def markSet (T : Fin n → Option (Fin d)) (S : Finset (Fin d)) : Fin n → Bool :=
  fun p => (T p).elim true fun i => decide (i ∈ S)

theorem markSet_comp {m : ℕ} (T : Fin n → Option (Fin d)) (S : Finset (Fin d))
    (e : Fin m → Fin n) : markSet (T ∘ e) S = markSet T S ∘ e :=
  rfl

theorem markSet_snoc (T : Fin n → Option (Fin d)) (S : Finset (Fin d)) (a : Option (Fin d)) :
    markSet (Fin.snoc T a) S = Fin.snoc (markSet T S) (a.elim true fun i => decide (i ∈ S)) := by
  funext p
  induction p using Fin.lastCases <;> simp [markSet]

/-- The braid with numbers and marks presents `x`, its marked components framed `±1`, one for
each mark, and without crossings, counted with sign, with any other. -/
structure IsMarkedPresentation (x : Finset (Fin d) → HomologySphereClass →₀ ℚ)
    (β : BraidGroup n) (φ : Fin n → ℤ) (T : Fin n → Option (Fin d)) : Prop where
  apply_mark : ∀ p, T (toPerm β p) = T p
  apply_number : ∀ p, φ (toPerm β p) = φ p
  exists_position : ∀ i, ∃ p, T p = some i
  eq_of_mark : ∀ f : Fin n → ℕ, (∀ p, f (toPerm β p) = f p) →
    ∀ p q i, T p = some i → T q = some i → f p = f q
  number_mark : ∀ p i, T p = some i → φ p = 1 ∨ φ p = -1
  split : ∀ f : Fin n → ℕ, (∀ p, f (toPerm β p) = f p) →
    ∀ p q i, T p = some i → (∀ r, f r = f p → T r = some i) → f p ≠ f q →
      crossingCount β f s(f p, f q) = 0
  class_eq : ∀ S, keepClass β φ (markSet T S) = x S

variable {x : Finset (Fin d) → HomologySphereClass →₀ ℚ}

/-- The number of marked positions. -/
def markCount (T : Fin n → Option (Fin d)) : ℕ :=
  (Finset.univ.filter fun p => T p ≠ none).card

theorem markCount_comp (T : Fin n → Option (Fin d)) (π : Equiv.Perm (Fin n)) :
    markCount (T ∘ π) = markCount T := by
  rw [markCount, markCount]
  exact Finset.card_equiv π fun p => by simp

theorem markCount_snoc (T : Fin n → Option (Fin d)) (a : Option (Fin d)) :
    markCount (Fin.snoc T a) = markCount T + if a = none then 0 else 1 := by
  rw [markCount, markCount, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs <;> simp_all

namespace IsMarkedPresentation

variable {β : BraidGroup n} {φ : Fin n → ℤ} {T : Fin n → Option (Fin d)}

/-- A conjugate presents the same classes. -/
theorem conj (h : IsMarkedPresentation x β φ T) (g : BraidGroup n) :
    IsMarkedPresentation x (g⁻¹ * β * g) (φ ∘ toPerm g) (T ∘ toPerm g) := by
  have hπ : ∀ p, toPerm g (toPerm (g⁻¹ * β * g) p) = toPerm β (toPerm g p) := fun p => by
    simp [map_mul, map_inv]
  have hf : ∀ f : Fin n → ℕ, (∀ p, f (toPerm (g⁻¹ * β * g) p) = f p) →
      ∀ p, f ((toPerm g)⁻¹ (toPerm β p)) = f ((toPerm g)⁻¹ p) := fun f hf p => by
    have := hf ((toPerm g)⁻¹ p)
    simpa [map_mul, map_inv] using this
  refine ⟨fun p => ?_, fun p => ?_, fun i => ?_, fun f hf' p q i hp hq => ?_, fun p i hp => ?_,
    fun f hf' p q i hp halone hpq => ?_, fun S => ?_⟩
  · rw [comp_apply, comp_apply, hπ, h.apply_mark]
  · rw [comp_apply, comp_apply, hπ, h.apply_number]
  · obtain ⟨p, hp⟩ := h.exists_position i
    exact ⟨(toPerm g)⁻¹ p, by simp [hp]⟩
  · have := h.eq_of_mark (f ∘ ⇑(toPerm g)⁻¹) (hf f hf') _ _ i hp hq
    simpa using this
  · exact h.number_mark _ i hp
  · have hsplit := h.split (f ∘ ⇑(toPerm g)⁻¹) (hf f hf') _ (toPerm g q) i hp
      (fun r e => by simpa using halone ((toPerm g)⁻¹ r) (by simpa using e)) (by simpa using hpq)
    rw [← crossingCount_conj β g (f := f ∘ ⇑(toPerm g)⁻¹) (hf f hf'), comp_assoc,
      ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, comp_id] at hsplit
    simpa using hsplit
  · rw [markSet_comp, keepClass_conj β g φ fun p => by simp only [markSet, h.apply_mark]]
    exact h.class_eq S

/-- A stabilisation presents the same classes. -/
theorem stabilization_iff {β : BraidGroup (n + 1)} {φ : Fin (n + 1) → ℤ}
    {T : Fin (n + 1) → Option (Fin d)} (o : Bool) :
    IsMarkedPresentation x (Canon.BraidGroup.stabilization n.succ_pos β o)
        (Fin.snoc φ (φ (Fin.last n))) (Fin.snoc T (T (Fin.last n))) ↔
      IsMarkedPresentation x β φ T := by
  obtain ⟨hK, hL, hR⟩ := toPerm_stabilization_apply β o
  set σ' := Canon.BraidGroup.stabilization n.succ_pos β o
  -- functions constant on the cycles correspond
  have hup : ∀ {α : Type} (f : Fin (n + 1) → α), (∀ p, f (toPerm β p) = f p) →
      ∀ p, (Fin.snoc f (f (Fin.last n)) : Fin (n + 2) → α) (toPerm σ' p) =
        (Fin.snoc f (f (Fin.last n)) : Fin (n + 2) → α) p := fun f hf p => by
    induction p using Fin.lastCases with
    | last => rw [hL, Fin.snoc_castSucc, Fin.snoc_last, hf]
    | cast p =>
      rcases eq_or_ne p (Fin.last n) with rfl | hp
      · rw [hK, Fin.snoc_last, Fin.snoc_castSucc]
      · rw [hR p hp, Fin.snoc_castSucc, Fin.snoc_castSucc, hf]
  have hdown : ∀ {α : Type} (f : Fin (n + 2) → α), (∀ p, f (toPerm σ' p) = f p) →
      f = Fin.snoc (f ∘ Fin.castSucc) ((f ∘ Fin.castSucc) (Fin.last n)) ∧
        ∀ p, (f ∘ Fin.castSucc) (toPerm β p) = (f ∘ Fin.castSucc) p := fun f hf => by
    have e : f (Fin.last (n + 1)) = f (Fin.last n).castSucc := by
      rw [← hK]; exact hf _
    refine ⟨funext fun p => ?_, fun p => ?_⟩
    · induction p using Fin.lastCases with
      | last => rw [Fin.snoc_last, comp_apply, e]
      | cast p => rw [Fin.snoc_castSucc, comp_apply]
    · rcases eq_or_ne p (Fin.last n) with rfl | hp
      · rw [comp_apply, comp_apply, ← hL, hf, e]
      · rw [comp_apply, comp_apply, ← hR p hp, hf]
  have hlift : ∀ (S : Finset (Fin d)), (∀ p, markSet T S (toPerm β p) = markSet T S p) →
      keepClass σ' (Fin.snoc φ (φ (Fin.last n))) (markSet (Fin.snoc T (T (Fin.last n))) S) =
        keepClass β φ (markSet T S) := fun S hS => by
    rw [markSet_snoc]
    exact keepClass_stabilization β φ _ hS o
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm : ∀ p, T (toPerm β p) = T p := fun p => by
      have := (hdown _ h.apply_mark).2 p
      simpa using this
    refine ⟨hm, fun p => ?_, fun i => ?_, fun f hf p q i hp hq => ?_, fun p i hp => ?_,
      fun f hf p q i hp halone hpq => ?_, fun S => ?_⟩
    · simpa using (hdown _ h.apply_number).2 p
    · obtain ⟨p, hp⟩ := h.exists_position i
      induction p using Fin.lastCases with
      | last => exact ⟨Fin.last n, by simpa using hp⟩
      | cast p => exact ⟨p, by simpa using hp⟩
    · simpa using h.eq_of_mark _ (hup f hf) p.castSucc q.castSucc i (by simpa using hp)
        (by simpa using hq)
    · simpa using h.number_mark p.castSucc i (by simpa using hp)
    · have := h.split _ (hup f hf) p.castSucc q.castSucc i (by simpa using hp) (fun r e => by
          induction r using Fin.lastCases with
          | last => simpa using halone (Fin.last n) (by simpa using e)
          | cast r => simpa using halone r (by simpa using e))
        (by simpa using hpq)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
        crossingCount_stabilization β o hf (by simpa using hpq)] at this
      exact this
    · rw [← hlift S fun p => by simp only [markSet, hm]]
      exact h.class_eq S
  · have hmark : ∀ (p : Fin (n + 2)) i, (Fin.snoc T (T (Fin.last n)) : Fin (n + 2) → _) p =
        some i → ∃ r, T r = some i ∧ ∀ {α : Type} (f : Fin (n + 1) → α),
          (Fin.snoc f (f (Fin.last n)) : Fin (n + 2) → α) p = f r := fun p i hp => by
      induction p using Fin.lastCases with
      | last => exact ⟨Fin.last n, by simpa using hp, fun f => by simp⟩
      | cast p => exact ⟨p, by simpa using hp, fun f => by simp⟩
    refine ⟨hup T h.apply_mark, hup φ h.apply_number, fun i => ?_, fun f hf p q i hp hq => ?_,
      fun p i hp => ?_, fun f hf p q i hp halone hpq => ?_, fun S => ?_⟩
    · obtain ⟨p, hp⟩ := h.exists_position i
      exact ⟨p.castSucc, by simpa using hp⟩
    · obtain ⟨e, hf'⟩ := hdown f hf
      obtain ⟨r, hr, hrf⟩ := hmark p i hp
      obtain ⟨r', hr', hrf'⟩ := hmark q i hq
      rw [e, hrf, hrf']
      exact h.eq_of_mark _ hf' r r' i hr hr'
    · obtain ⟨r, hr, hrf⟩ := hmark p i hp
      rw [hrf]
      exact h.number_mark r i hr
    · obtain ⟨e, hf'⟩ := hdown f hf
      rw [e] at hpq ⊢
      obtain ⟨r, hr, hrf⟩ := hmark p i hp
      obtain ⟨r', hrq⟩ : ∃ r', (Fin.snoc (f ∘ Fin.castSucc) ((f ∘ Fin.castSucc) (Fin.last n)) :
          Fin (n + 2) → ℕ) q = (f ∘ Fin.castSucc) r' := by
        induction q using Fin.lastCases with
        | last => exact ⟨Fin.last n, by simp⟩
        | cast q => exact ⟨q, by simp⟩
      rw [hrf, hrq] at hpq ⊢
      rw [crossingCount_stabilization β o hf' (by simpa using hpq)]
      refine h.split _ hf' r r' i hr (fun u eu => ?_) hpq
      have := halone u.castSucc (by rw [e, Fin.snoc_castSucc, hrf, eu])
      simpa using this
    · rw [hlift S fun p => by simp only [markSet, h.apply_mark]]
      exact h.class_eq S

/-- A self-crossing traded, `W` being the circle of the trade. -/
theorem of_trade {A V : BraidGroup (n + 2)} {W : BraidGroup (n + 3)} {φ : Fin (n + 2) → ℤ}
    {T : Fin (n + 2) → Option (Fin d)} {η : ℤ}
    (h : IsMarkedPresentation x (A * V) φ T) (hV : toPerm V = 1) (hW : toPerm W = 1)
    (hVc : ∀ f : Fin (n + 2) → ℕ, f (Fin.last n).castSucc = f (Fin.last (n + 1)) →
      ∀ a b, a ≠ b → crossingCount V f s(a, b) = 0)
    (hWc : ∀ f : Fin (n + 3) → ℕ, f (Fin.last n).castSucc.castSucc =
      f (Fin.last (n + 1)).castSucc → ∀ z, crossingCount W f z = 0)
    (hA : toPerm A (Fin.last n).castSucc = Fin.last (n + 1))
    (hclass : ∀ s, (∀ p, s (toPerm A p) = s p) → keepClass (A * V) φ s =
      keepClass (inclusion (n + 2).le_succ A * W) (Fin.snoc φ η) (Fin.snoc s true)) :
    IsMarkedPresentation x (inclusion (n + 2).le_succ A * W) (Fin.snoc φ η) (Fin.snoc T none) := by
  have hπ : toPerm (inclusion (n + 2).le_succ A * W) = toPerm (inclusion (n + 2).le_succ A) := by
    rw [map_mul, hW, mul_one]
  have hπA : toPerm (A * V) = toPerm A := by rw [map_mul, hV, mul_one]
  have hAm : ∀ p, T (toPerm A p) = T p := fun p => hπA ▸ h.apply_mark p
  have hres : ∀ {α : Type} (f : Fin (n + 3) → α),
      (∀ p, f (toPerm (inclusion (n + 2).le_succ A * W) p) = f p) →
      ∀ p, (f ∘ Fin.castSucc) (toPerm (A * V) p) = (f ∘ Fin.castSucc) p := fun f hf p => by
    rw [hπA, comp_apply, comp_apply, ← toPerm_inclusion_castSucc, ← hπ, hf]
  refine ⟨fun p => ?_, fun p => ?_, fun i => ?_, fun f hf p q i hp hq => ?_, fun p i hp => ?_,
    fun f hf p q i hp halone hpq => ?_, fun S => ?_⟩
  · rw [hπ]
    induction p using Fin.lastCases with
    | last => rw [toPerm_inclusion_last]
    | cast p => rw [toPerm_inclusion_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hAm]
  · rw [hπ]
    induction p using Fin.lastCases with
    | last => rw [toPerm_inclusion_last]
    | cast p =>
      rw [toPerm_inclusion_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, ← hπA, h.apply_number]
  · obtain ⟨p, hp⟩ := h.exists_position i
    exact ⟨p.castSucc, by simpa using hp⟩
  · induction p using Fin.lastCases with
    | last => simp at hp
    | cast p =>
      induction q using Fin.lastCases with
      | last => simp at hq
      | cast q => exact h.eq_of_mark _ (hres f hf) p q i (by simpa using hp) (by simpa using hq)
  · induction p using Fin.lastCases with
    | last => simp at hp
    | cast p => simpa using h.number_mark p i (by simpa using hp)
  · induction p using Fin.lastCases with
    | last => simp at hp
    | cast p =>
      have hfe : (f ∘ Fin.castSucc) (Fin.last n).castSucc =
          (f ∘ Fin.castSucc) (Fin.last (n + 1)) := by
        rw [← hA, ← hπA, hres f hf]
      have hfA : f ∘ ⇑(toPerm (inclusion (n + 2).le_succ A)) = f := funext fun r => hπ ▸ hf r
      have hcA : ∀ z : Sym2 ℕ, crossingCount (inclusion (n + 2).le_succ A * W) f z =
          crossingCount A (f ∘ Fin.castSucc) z := fun z => by
        rw [crossingCount_mul, hfA, hWc f hfe, add_zero, crossingCount_inclusion]
      have hcV : ∀ r, f p.castSucc ≠ f r → crossingCount (A * V) (f ∘ Fin.castSucc)
          s(f p.castSucc, f r) = crossingCount A (f ∘ Fin.castSucc) s(f p.castSucc, f r) :=
        fun r hr => by
          rw [crossingCount_mul, show (f ∘ Fin.castSucc) ∘ ⇑(toPerm A) = f ∘ Fin.castSucc from
            funext fun r => hπA ▸ hres f hf r, hVc _ hfe _ _ hr, add_zero]
      rw [hcA]
      by_cases hq : ∃ r : Fin (n + 2), f r.castSucc = f q
      · obtain ⟨r, hr⟩ := hq
        have hpr : f p.castSucc ≠ f r.castSucc := hr ▸ hpq
        rw [← hr, ← hcV _ hpr]
        exact h.split _ (hres f hf) p r i (by simpa using hp)
          (fun u eu => by simpa using halone u.castSucc eu) hpr
      · push Not at hq
        exact crossingCount_eq_zero_of_forall_ne _ _ (Sym2.mem_mk_right _ _) hq
  · rw [markSet_snoc, Option.elim_none, ← hclass _ fun r => by simp only [markSet, hAm]]
    exact h.class_eq S

end IsMarkedPresentation

/-- The loop of the last strand around the one before it, as a band. -/
theorem crossingCount_lastLoop_labels {κ : Type*} (k : Fin (n + 2)) (f : Fin (n + 3) → κ)
    (z : Sym2 κ) : crossingCount (lastLoop (n + 2) k) f z =
      2 * pairIndicator z (f k.castSucc) (f (Fin.last (n + 2))) := by
  have h := crossingCount_band_labels
    (isBand_standardBand (Fin.last (n + 2)) ⟨(k : ℕ), k.2⟩) f z
  rw [coe_standardBand] at h
  refine Eq.trans ?_ (h.trans rfl)
  congr 1
  exact (inclusion_le_rfl _).symm

theorem crossingCount_trade_loops (f : Fin (n + 3) → ℕ)
    (hf : f (Fin.last n).castSucc.castSucc = f (Fin.last (n + 1)).castSucc) (z : Sym2 ℕ) :
    crossingCount (lastLoop (n + 2) (Fin.last n).castSucc *
        (natGen (n + 3) (n + 1) ^ 2)⁻¹) f z = 0 ∧
      crossingCount (natGen (n + 3) (n + 1) ^ 2 *
        (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹) f z = 0 := by
  have ht : natGen (n + 3) (n + 1) ^ 2 = lastLoop (n + 2) (Fin.last (n + 1)) :=
    (lastLoop_of_succ_eq (n := n + 2) (k := Fin.last (n + 1)) rfl).symm
  have hmem : ∀ k, lastLoop (n + 2) k ∈ pureBraidGroup (n + 3) := fun k =>
    MonoidHom.mem_ker.2 (toPerm_lastLoop _ k)
  have hpair : ∀ a b : Fin (n + 2), f a.castSucc = f b.castSucc →
      crossingCount (lastLoop (n + 2) a * (lastLoop (n + 2) b)⁻¹) f z = 0 := fun a b hab => by
    have h := crossingCount_coe_mul (⟨_, hmem a⟩ : pureBraidGroup (n + 3)) (⟨_, hmem b⟩)⁻¹ f z
    rw [crossingCount_coe_inv, crossingCount_lastLoop_labels, crossingCount_lastLoop_labels,
      hab, add_neg_cancel] at h
    exact h
  rw [ht]
  exact ⟨hpair _ _ hf, hpair _ _ hf.symm⟩

theorem crossingCount_natGen_sq_labels (f : Fin (n + 2) → ℕ)
    (hf : f (Fin.last n).castSucc = f (Fin.last (n + 1))) {a b : ℕ} (hab : a ≠ b) :
    crossingCount (natGen (n + 2) n ^ 2) f s(a, b) = 0 ∧
      crossingCount (natGen (n + 2) n ^ 2)⁻¹ f s(a, b) = 0 := by
  let g : pureBraidGroup (n + 2) :=
    ⟨natGen (n + 2) n ^ 2, MonoidHom.mem_ker.2 (toPerm_natGen_sq _ _)⟩
  have hg : g = standardBand (Fin.last (n + 1)) (Fin.cast (by simp) (Fin.last n)) := by
    refine Subtype.ext ?_
    rw [coe_standardBand]
    exact ((inclusion_le_rfl _).trans (lastLoop_of_succ_eq (n := n + 1) (k := Fin.last n) rfl)).symm
  have h : crossingCount (g : BraidGroup (n + 2)) f s(a, b) = 0 := by
    rw [hg, crossingCount_band_labels (isBand_standardBand _ _), pairIndicator, if_neg, mul_zero]
    intro e
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact hab (e₁ ▸ e₂ ▸ hf)
    · exact hab (e₁ ▸ e₂ ▸ hf.symm)
  exact ⟨h, (crossingCount_coe_inv g f _).trans (by rw [h, neg_zero])⟩

namespace IsMarkedPresentation

/-- A turn of the loop of the last strand, around the one before or not. -/
def turnValue : Bool ⊕ FreeGroup (Fin n) → FreeGroup (Fin (n + 1))
  | .inl o => FreeGroup.of (Fin.last n) ^ (if o then 1 else -1 : ℤ)
  | .inr w => FreeGroup.map Fin.castSucc w

/-- The word of the turns, the first of the list read last. -/
def turnWord : List (Bool ⊕ FreeGroup (Fin n)) → FreeGroup (Fin (n + 1))
  | [] => 1
  | a :: l => turnWord l * turnValue a

/-- The turns of a strand around the one before. -/
def turnCount (l : List (Bool ⊕ FreeGroup (Fin n))) : ℕ :=
  l.countP Sum.isLeft

theorem turnWord_append (l₁ l₂ : List (Bool ⊕ FreeGroup (Fin n))) :
    turnWord (l₁ ++ l₂) = turnWord l₂ * turnWord l₁ := by
  induction l₁ with
  | nil => simp [turnWord]
  | cons a l ih => rw [List.cons_append, turnWord, turnWord, ih, mul_assoc]

theorem exists_turnWord_eq (z : FreeGroup (Fin (n + 1))) : ∃ l, turnWord l = z := by
  have hgen : ∀ (i : Fin (n + 1)) (o : Bool), ∃ a : Bool ⊕ FreeGroup (Fin n),
      turnValue a = FreeGroup.of i ^ (if o then 1 else -1 : ℤ) := fun i o => by
    induction i using Fin.lastCases with
    | last => exact ⟨.inl o, rfl⟩
    | cast i =>
      exact ⟨.inr (FreeGroup.of i ^ (if o then 1 else -1 : ℤ)), by
        rw [turnValue, map_zpow, FreeGroup.map.of]⟩
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of i =>
    obtain ⟨a, ha⟩ := hgen i true
    exact ⟨[a], by simpa [turnWord] using ha⟩
  | inv_of i _ =>
    obtain ⟨a, ha⟩ := hgen i false
    exact ⟨[a], by simpa [turnWord] using ha⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l' ++ l, turnWord_append l' l⟩

/-- The turns seen past a strand put before the last two. -/
def flankTurn : Bool ⊕ FreeGroup (Fin n) → Bool ⊕ FreeGroup (Fin (n + 1)) :=
  Sum.map id fun w => (FreeGroup.of (Fin.last n))⁻¹ * FreeGroup.map Fin.castSucc w *
    FreeGroup.of (Fin.last n)

theorem flankLoop_turnWord (l : List (Bool ⊕ FreeGroup (Fin n))) :
    flankLoop (turnWord l) = turnWord (l.map flankTurn) := by
  induction l with
  | nil => simp [turnWord]
  | cons a l ih =>
    rw [List.map_cons, turnWord, turnWord, map_mul, ih]
    congr 1
    rcases a with o | w
    · cases o <;> simp [turnValue, flankTurn, flankLoop]
    · simp only [flankTurn, Sum.map_inr, turnValue]
      refine DFunLike.congr_fun (f := flankLoop.comp (FreeGroup.map Fin.castSucc))
        (g := (FreeGroup.map Fin.castSucc).comp
          ((MulAut.conj (FreeGroup.of (Fin.last n))⁻¹).toMonoidHom.comp
            (FreeGroup.map Fin.castSucc)))
        (FreeGroup.ext_hom _ _ fun i => by simp [flankLoop]) w |>.trans ?_
      simp

theorem turnCount_map_flankTurn (l : List (Bool ⊕ FreeGroup (Fin n))) :
    turnCount (l.map flankTurn) = turnCount l := by
  rw [turnCount, turnCount, List.countP_map]
  exact List.countP_congr fun a _ => by cases a <;> simp [flankTurn]

theorem comp_toPerm_natGen_eq {α : Type*} {n : ℕ} {b : BraidGroup (n + 1)}
    {z : FreeGroup (Fin (n + 1))} {f : Fin (n + 2) → α}
    (hf : ∀ p, f (toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b *
      FreeGroup.lift (lastLoop (n + 1)) z) p) = f p) :
    f ∘ toPerm (natGen (n + 2) n) = f := by
  have h := hf (Fin.last (n + 1))
  rw [map_mul, toPerm_lift_lastLoop, mul_one, map_mul, Equiv.Perm.mul_apply, toPerm_inclusion_last,
    toPerm_natGen _ n.lt_succ_self,
    show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
    Equiv.swap_apply_right] at h
  funext p
  rw [comp_apply, toPerm_natGen _ n.lt_succ_self, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · exact (congrArg f h₁ ▸ h.symm : _)
  · exact (congrArg f h₂ ▸ h : _)
  · rfl

/-- A marked component whose loop has been read at the last strand loses a position. -/
theorem exists_markCount_lt : ∀ (k n : ℕ) (l : List (Bool ⊕ FreeGroup (Fin n)))
    (b : BraidGroup (n + 1)) (φ : Fin (n + 2) → ℤ) (T : Fin (n + 2) → Option (Fin d)),
    turnCount l ≤ k → IsMarkedPresentation x (natGen (n + 2) n * inclusion (n + 1).le_succ b *
      FreeGroup.lift (lastLoop (n + 1)) (turnWord l)) φ T →
    T (Fin.last (n + 1)) ≠ none →
    ∃ (n' : ℕ) (β' : BraidGroup n') (φ' : Fin n' → ℤ) (T' : Fin n' → Option (Fin d)),
      IsMarkedPresentation x β' φ' T' ∧ markCount T' < markCount T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro n l
    induction l with
    | nil =>
      intro b φ T _ h hT
      have hTs := comp_toPerm_natGen_eq h.apply_mark
      have hφs := comp_toPerm_natGen_eq h.apply_number
      have h₁ := h.conj (natGen (n + 2) n)
      rw [hTs, hφs] at h₁
      rw [turnWord, map_one, mul_one, ← mul_assoc, inv_mul_cancel, one_mul] at h₁
      have hTl : T (Fin.last (n + 1)) = T (Fin.last n).castSucc := by
        conv_lhs => rw [← hTs, comp_apply, toPerm_natGen _ n.lt_succ_self,
          show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
          Equiv.swap_apply_right]
        rfl
      have hφl : φ (Fin.last (n + 1)) = φ (Fin.last n).castSucc := by
        conv_lhs => rw [← hφs, comp_apply, toPerm_natGen _ n.lt_succ_self,
          show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
          Equiv.swap_apply_right]
        rfl
      have hTeq : T = Fin.snoc (T ∘ Fin.castSucc) ((T ∘ Fin.castSucc) (Fin.last n)) := by
        funext p; induction p using Fin.lastCases <;> simp [hTl]
      have hφeq : φ = Fin.snoc (φ ∘ Fin.castSucc) ((φ ∘ Fin.castSucc) (Fin.last n)) := by
        funext p; induction p using Fin.lastCases <;> simp [hφl]
      have hst : inclusion (n + 1).le_succ b * natGen (n + 2) n =
          Canon.BraidGroup.stabilization n.succ_pos b true := by
        rw [Canon.BraidGroup.stabilization, cond_true, natGen_of_lt (show n < n + 2 - 1 by omega)]
        rfl
      rw [hst, hTeq, hφeq] at h₁
      refine ⟨n + 1, b, _, _, (stabilization_iff true).1 h₁, ?_⟩
      conv_rhs => rw [hTeq]
      rw [markCount_snoc, if_neg]
      · omega
      · rw [comp_apply, ← hTl]; exact hT
    | cons a l ih =>
      intro b φ T hk h hT
      rcases a with o | w
      swap
      · -- a turn off the neighbour moves through the crossing
        set u := FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.map Fin.castSucc w) with hu
        have h₁ := h.conj u⁻¹
        have hp : toPerm u⁻¹ = 1 := by rw [map_inv, hu, toPerm_lift_lastLoop, inv_one]
        rw [hp, Equiv.Perm.coe_one, comp_id, comp_id, turnWord, map_mul, turnValue, ← hu] at h₁
        refine ih (FreeGroup.lift (lastLoop n) w * b) φ T
          (by simpa [turnCount] using hk) ?_ hT
        convert h₁ using 1
        rw [map_mul, hu, lift_lastLoop_map_castSucc]
        group
      have hTs := comp_toPerm_natGen_eq h.apply_mark
      have hφs := comp_toPerm_natGen_eq h.apply_number
      have h₁ := h.conj (natGen (n + 2) n)
      rw [hTs, hφs] at h₁
      set z := turnWord l with hz
      set A := inclusion (n + 1).le_succ b * FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n
        with hAdef
      have hA : toPerm A (Fin.last n).castSucc = Fin.last (n + 1) := by
        rw [hAdef, map_mul, map_mul, toPerm_lift_lastLoop, mul_one, Equiv.Perm.mul_apply,
          toPerm_natGen _ n.lt_succ_self,
          show (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc from rfl,
          Equiv.swap_apply_left]
        exact toPerm_inclusion_last _ _
      have hlift : FreeGroup.lift (lastLoop (n + 1)) (turnWord (Sum.inl o :: l)) =
          FreeGroup.lift (lastLoop (n + 1)) z *
            (natGen (n + 2) n ^ 2) ^ (if o then 1 else -1 : ℤ) := by
        rw [turnWord, map_mul, turnValue, map_zpow, FreeGroup.lift_apply_of,
          lastLoop_of_succ_eq rfl]
        rfl
      have hk' : turnCount l < k := by
        simp only [turnCount, List.countP_cons, Sum.isLeft_inl, if_true] at hk ⊢
        omega
      have hπV : ∀ V : BraidGroup (n + 2), toPerm V = 1 → toPerm (A * V) = toPerm A := fun V hV =>
        by rw [map_mul, hV, mul_one]
      cases o
      · rw [hlift, if_neg Bool.false_ne_true, zpow_neg_one,
          show (natGen (n + 2) n)⁻¹ * (natGen (n + 2) n * inclusion (n + 1).le_succ b *
              (FreeGroup.lift (lastLoop (n + 1)) z * (natGen (n + 2) n ^ 2)⁻¹)) * natGen (n + 2) n =
            A * (natGen (n + 2) n ^ 2)⁻¹ by rw [hAdef]; group] at h₁
        have hV : toPerm (natGen (n + 2) n ^ 2)⁻¹ = 1 := by
          rw [map_inv, toPerm_natGen_sq, inv_one]
        have h₂ := h₁.of_trade hV (by
            rw [map_mul, map_inv, toPerm_natGen_sq, toPerm_lastLoop, inv_one, one_mul])
          (fun f hf a b hab => (crossingCount_natGen_sq_labels f hf hab).2)
          (fun f hf z => (crossingCount_trade_loops f hf z).1) hA (η := -1)
          fun s hs => keepClass_selfCrossing_neg A hA φ
            (fun p => by rw [← hπV _ hV]; exact h₁.apply_number p) s hs
        obtain ⟨g, b', he, hg⟩ := exists_conj_flank_neg b z
        have h₃ := h₂.conj g
        rw [← hAdef] at he
        rw [he, hz, flankLoop_turnWord,
          show (FreeGroup.of (Fin.last n).castSucc)⁻¹ * turnWord (l.map flankTurn) =
            turnWord (l.map flankTurn ++ [.inr (FreeGroup.of (Fin.last n))⁻¹]) by
            rw [turnWord_append]; simp [turnWord, turnValue]] at h₃
        obtain ⟨n', β', φ', T', h', hlt⟩ := ihk (turnCount l) hk' (n + 1) _ b' _ _
          (by
            simp only [turnCount, List.countP_append]
            rw [← turnCount, turnCount_map_flankTurn]
            simp [turnCount]) h₃
          (by rw [comp_apply, hg, Fin.snoc_castSucc]; exact hT)
        refine ⟨n', β', φ', T', h', hlt.trans_le ?_⟩
        rw [markCount_comp, markCount_snoc, if_pos rfl, add_zero]
      · rw [hlift, if_pos rfl, zpow_one,
          show (natGen (n + 2) n)⁻¹ * (natGen (n + 2) n * inclusion (n + 1).le_succ b *
              (FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n ^ 2)) * natGen (n + 2) n =
            A * natGen (n + 2) n ^ 2 by rw [hAdef]; group] at h₁
        have hV : toPerm (natGen (n + 2) n ^ 2) = 1 := toPerm_natGen_sq _ _
        have h₂ := h₁.of_trade hV (by
            rw [map_mul, map_inv, toPerm_natGen_sq, toPerm_lastLoop, inv_one, one_mul])
          (fun f hf a b hab => (crossingCount_natGen_sq_labels f hf hab).1)
          (fun f hf z => (crossingCount_trade_loops f hf z).2) hA (η := 1)
          fun s hs => keepClass_selfCrossing A hA φ
            (fun p => by rw [← hπV _ hV]; exact h₁.apply_number p) s hs
        have h₃ := h₂.conj (lastLoop (n + 2) (Fin.last n).castSucc)
        rw [toPerm_lastLoop, Equiv.Perm.coe_one, comp_id, comp_id,
          show (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹ * (inclusion (n + 2).le_succ A *
              (natGen (n + 3) (n + 1) ^ 2 * (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹)) *
              lastLoop (n + 2) (Fin.last n).castSucc =
            (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹ * inclusion (n + 2).le_succ A *
              natGen (n + 3) (n + 1) ^ 2 by group] at h₃
        have h₄ := (stabilization_iff true).2 h₃
        obtain ⟨g, b', he, hg⟩ := exists_conj_flank b z
        have h₅ := h₄.conj g
        rw [← hAdef] at he
        rw [he, hz, flankLoop_turnWord, flankLoop_turnWord,
          show FreeGroup.of (Fin.last (n + 1)).castSucc *
              turnWord ((l.map flankTurn).map flankTurn) =
            turnWord ((l.map flankTurn).map flankTurn ++
              [.inr (FreeGroup.of (Fin.last (n + 1)))]) by
            rw [turnWord_append]; simp [turnWord, turnValue]] at h₅
        obtain ⟨n', β', φ', T', h', hlt⟩ := ihk (turnCount l) hk' (n + 2) _ b' _ _
          (by
            simp only [turnCount, List.countP_append]
            rw [← turnCount, turnCount_map_flankTurn, turnCount_map_flankTurn]
            simp [turnCount]) h₅
          (by rw [comp_apply, hg, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hT)
        refine ⟨n', β', φ', T', h', hlt.trans_le ?_⟩
        rw [markCount_comp, markCount_snoc, markCount_snoc, Fin.snoc_last, if_pos rfl, add_zero,
          add_zero]

/-- **Each mark on one fixed position.** -/
theorem exists_fixed {β : BraidGroup n} {φ : Fin n → ℤ} {T : Fin n → Option (Fin d)}
    (h : IsMarkedPresentation x β φ T) :
    ∃ (n' : ℕ) (β' : BraidGroup n') (φ' : Fin n' → ℤ) (T' : Fin n' → Option (Fin d)),
      IsMarkedPresentation x β' φ' T' ∧ ∀ p, T' p ≠ none → toPerm β' p = p := by
  suffices key : ∀ (m n : ℕ) (β : BraidGroup n) (φ : Fin n → ℤ) (T : Fin n → Option (Fin d)),
      markCount T ≤ m → IsMarkedPresentation x β φ T →
      ∃ (n' : ℕ) (β' : BraidGroup n') (φ' : Fin n' → ℤ) (T' : Fin n' → Option (Fin d)),
        IsMarkedPresentation x β' φ' T' ∧ ∀ p, T' p ≠ none → toPerm β' p = p from
    key _ n β φ T le_rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n β φ T hm h
    by_cases hfix : ∀ p, T p ≠ none → toPerm β p = p
    · exact ⟨n, β, φ, T, h, hfix⟩
    push Not at hfix
    obtain ⟨p, hpT, hp⟩ := hfix
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
      refine ⟨n - 2, ?_⟩
      have h₁ := p.2
      have h₂ := (toPerm β p).2
      have h₃ : (toPerm β p : ℕ) ≠ p := fun e => hp (Fin.ext e)
      omega
    set e := Equiv.swap (Fin.last (k + 1)) p
    obtain ⟨g, hg⟩ := exists_toPerm_eq
      (e * Equiv.swap (Fin.last k).castSucc (e (toPerm β p)))
    have hne : e (toPerm β p) ≠ Fin.last (k + 1) := fun h' =>
      hp (e.injective (h'.trans (Equiv.swap_apply_right _ _).symm))
    have hgl : toPerm g (Fin.last (k + 1)) = p := by
      rw [hg, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm hne.symm]
      exact Equiv.swap_apply_left _ _
    have hnext : toPerm (g⁻¹ * β * g) (Fin.last (k + 1)) = (Fin.last k).castSucc := by
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_eq_iff_eq, hgl, hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact (Equiv.swap_apply_self _ _ _).symm
    obtain ⟨b, z, hbz⟩ := exists_eq_crossing_mul_loop hnext
    obtain ⟨l, rfl⟩ := exists_turnWord_eq z
    have h₁ := h.conj g
    rw [hbz] at h₁
    obtain ⟨n', β', φ', T', h', hlt⟩ := exists_markCount_lt (turnCount l) k l b _ _ le_rfl h₁
      (by rw [comp_apply, hgl]; exact hpT)
    rw [markCount_comp] at hlt
    exact ih _ (hlt.trans_le hm) n' β' φ' T' le_rfl h'

end IsMarkedPresentation

end Canon.BraidGroup

end
