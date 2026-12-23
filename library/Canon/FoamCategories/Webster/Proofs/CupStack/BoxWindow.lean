/-
Diagrams of a box placed in the words of a larger algebra.
-/
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.StrandFrames
import Canon.FoamCategories.Webster.Proofs.CupStack.GapClass

/-!
# Diagrams of a box in a word

A diagram of a box is placed at a position of a word by the dots and the crossings of the
positions. Below a maximum this is the diagram inserted there. The placements in several words at
once are told apart by the arrangements around the box.

## Main results

* `FloerLinks.Webster.insertDiagram_eq_windowDiagram`,
  `FloerLinks.Webster.mul_windowDiagram`.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open KLRAlgebra (Seq lo hi)
open Canon.Stendhal (redCount redCount_append)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

section Window

variable {n : ℕ} {lam : Fin n → I → ℕ} {ν : Multiset I} {r : Fin 2 → I → ℕ} {g : Multiset I}

/-- The word of a box with all its arrangements has two red strands. -/
theorem redCount_word_box (s : StendhalTriple r g) : redCount s.word = 2 := by
  simpa [List.take_of_length_le, Finset.filter_true_of_mem, redPos_lt] using
    redCount_take_word s (Multiset.card g + 2)

/-- A diagram of a generator in a word is an arrangement, a dot or a crossing, in the same way
in every word and at every position. -/
theorem windowDiagram_ι_cases (y : StendhalAlgebra.Gen r g) :
    ∃ s : StendhalTriple r g,
      (∀ {n' : ℕ} (lam' : Fin n' → I → ℕ) {ν' : Multiset I} (O : ℕ)
          (E : StendhalTriple r g → TensorProductAlgebra Q lam' ν'),
          windowDiagram Q lam' O E (FreeAlgebra.ι k y) = E s) ∨
        (∃ p, p < Multiset.card g + 2 ∧ ∀ {n' : ℕ} (lam' : Fin n' → I → ℕ) {ν' : Multiset I}
          (O : ℕ) (E : StendhalTriple r g → TensorProductAlgebra Q lam' ν'),
          windowDiagram Q lam' O E (FreeAlgebra.ι k y) = dotPos Q lam' (O + p) * E s) ∨
        ∃ p, p + 1 < Multiset.card g + 2 ∧ ∀ {n' : ℕ} (lam' : Fin n' → I → ℕ) {ν' : Multiset I}
          (O : ℕ) (E : StendhalTriple r g → TensorProductAlgebra Q lam' ν'),
          windowDiagram Q lam' O E (FreeAlgebra.ι k y) = crossPos Q lam' (O + p) * E s := by
  simp only [windowDiagram, FreeAlgebra.lift_ι_apply]
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact ⟨s, .inl (by intros; rfl)⟩
  · exact ⟨s, .inr (.inl ⟨_, blackPos_lt s.kappa a, by intros; rfl⟩)⟩
  · exact ⟨s, .inr (.inr ⟨_, h.blackPos_hi ▸ blackPos_lt s.kappa (hi a), by intros; rfl⟩)⟩
  · exact ⟨s, .inr (.inr ⟨_, h.redPos_target ▸ redPos_lt t.kappa m, by intros; rfl⟩)⟩
  · exact ⟨t, .inr (.inr ⟨_, h.redPos_target ▸ redPos_lt t.kappa m, by intros; rfl⟩)⟩

variable {ι : Type*} [Fintype ι] {W : ι → List (Option I)} {P : ℕ}

omit [Fintype ι] in
/-- The sum of the placements of all arrangements of the box in one word keeps one placement. -/
theorem sum_mul_idemWord_insertWord (hP : ∀ L, P ≤ (W L).length) (L : ι)
    (s : StendhalTriple r g) :
    (∑ s' : StendhalTriple r g, idemWord (ν := ν) Q lam (insertWord (W L) P s'.word)) *
        idemWord Q lam (insertWord (W L) P s.word) =
      idemWord Q lam (insertWord (W L) P s.word) := by
  refine (Finset.sum_mul _ _ _).trans
    ((Finset.sum_eq_single s (fun s' _ hne => ?_) fun hn => absurd (Finset.mem_univ s) hn).trans
      idemWord_mul_self)
  exact idemWord_mul_idemWord_of_ne fun e =>
    hne (word_injective (eq_of_insertWord_eq (hP L) (hP L) (by simp) e).2)

omit [Fintype ι] in
/-- The sum of the placements of the box in one word kills those in another. -/
theorem sum_mul_idemWord_insertWord_of_ne (hP : ∀ L, P ≤ (W L).length)
    (hW : Function.Injective W) {L L' : ι} (h : L' ≠ L) (s : StendhalTriple r g) :
    (∑ s' : StendhalTriple r g, idemWord (ν := ν) Q lam (insertWord (W L) P s'.word)) *
        idemWord Q lam (insertWord (W L') P s.word) = 0 :=
  (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun s' _ =>
    idemWord_mul_idemWord_of_ne fun e =>
      h (hW (eq_of_insertWord_eq (hP L) (hP L') (by simp) e).1).symm)

omit [Fintype ι] in
/-- A crossing inside the box moves its placement. -/
theorem crossPos_mul_idemWord_insertWord (hP : ∀ L, P ≤ (W L).length) (L : ι)
    (s : StendhalTriple r g) {p : ℕ} (hp : p + 1 < Multiset.card g + 2) :
    crossPos (ν := ν) Q lam (P + p) * idemWord Q lam (insertWord (W L) P s.word) =
      idemWord Q lam (insertWord (W L) P (s.swapPos p).word) * crossPos Q lam (P + p) := by
  rw [← idemWord_swapAt_mul_crossPos, word_swapPos,
    swapAt_insertWord_inside (hP L) (by simpa using hp)]

/-- The placements in several words act on each word as the placement in it. -/
theorem mul_windowDiagram (hP : ∀ L, P ≤ (W L).length) (hW : Function.Injective W) (L : ι)
    (v : FreeAlgebra k (StendhalAlgebra.Gen r g)) :
    let F := ∑ s : StendhalTriple r g, idemWord (ν := ν) Q lam (insertWord (W L) P s.word)
    let w' := windowDiagram Q lam P fun s => idemWord (ν := ν) Q lam (insertWord (W L) P s.word)
    let w := windowDiagram Q lam P
      fun s => ∑ L', idemWord (ν := ν) Q lam (insertWord (W L') P s.word)
    F * w v = w' v * F ∧ F * w' v = w' v * F ∧ w v * F = w' v * F := by
  classical
  intro F w' w
  set E : StendhalTriple r g → TensorProductAlgebra Q lam ν :=
    fun s => idemWord Q lam (insertWord (W L) P s.word) with hE
  set E' : StendhalTriple r g → TensorProductAlgebra Q lam ν :=
    fun s => ∑ L', idemWord Q lam (insertWord (W L') P s.word) with hE'
  have hF : ∀ s, F * E s = E s := fun s => sum_mul_idemWord_insertWord hP L s
  have hF' : ∀ s, E s * F = E s := fun s => by
    refine (Finset.mul_sum _ _ _).trans
      ((Finset.sum_eq_single s (fun s' _ hne => ?_) fun hn => absurd (Finset.mem_univ s) hn).trans
        idemWord_mul_self)
    exact idemWord_mul_idemWord_of_ne fun e =>
      hne (word_injective (eq_of_insertWord_eq (hP L) (hP L) (by simp) e).2).symm
  have hFs : ∀ s, F * E' s = E s := fun s =>
    (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single L
      (fun L' _ hne => sum_mul_idemWord_insertWord_of_ne hP hW hne s)
      fun hn => absurd (Finset.mem_univ L) hn).trans (hF s))
  have hsF : ∀ s, E' s * F = E s := fun s => by
    refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single L (fun L' _ hne => ?_)
      fun hn => absurd (Finset.mem_univ L) hn).trans (hF' s))
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s' _ =>
      idemWord_mul_idemWord_of_ne fun e =>
        hne (hW (eq_of_insertWord_eq (hP L') (hP L) (by simp) e).1))
  induction v using FreeAlgebra.induction with
  | grade0 c =>
    simp only [AlgHom.commutes]
    exact ⟨(Algebra.commutes c F).symm, (Algebra.commutes c F).symm, trivial⟩
  | grade1 y =>
    obtain ⟨s, hy | ⟨p, hp, hy⟩ | ⟨p, hp, hy⟩⟩ :=
      windowDiagram_ι_cases (Q := Q) y
    · simp only [w, w', hy]
      exact ⟨(hFs s).trans (hF' s).symm, (hF s).trans (hF' s).symm, (hsF s).trans (hF' s).symm⟩
    · simp only [w, w', hy]
      have hc : F * dotPos Q lam (P + p) = dotPos Q lam (P + p) * F :=
        (Finset.sum_mul _ _ _).trans ((Finset.sum_congr rfl fun s' _ =>
          idemWord_mul_dotPos _ _).trans (Finset.mul_sum _ _ _).symm)
      refine ⟨?_, ?_, ?_⟩
      · rw [← mul_assoc, hc, mul_assoc, hFs, mul_assoc, hF']
      · rw [← mul_assoc, hc, mul_assoc, hF, mul_assoc, hF']
      · rw [mul_assoc, hsF, mul_assoc, hF']
    · simp only [w, w', hy]
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_assoc _ (E s) F, hF']
        refine (congrArg (F * ·) (Finset.mul_sum _ _ _)).trans ((Finset.mul_sum _ _ _).trans
          ((Finset.sum_eq_single L (fun L' _ hne => ?_)
            fun hn => absurd (Finset.mem_univ L) hn).trans ?_))
        · rw [crossPos_mul_idemWord_insertWord hP L' s hp, ← mul_assoc,
            sum_mul_idemWord_insertWord_of_ne hP hW hne, zero_mul]
        · rw [crossPos_mul_idemWord_insertWord hP L s hp, ← mul_assoc,
            sum_mul_idemWord_insertWord hP L]
      · rw [mul_assoc _ (E s) F, hF', crossPos_mul_idemWord_insertWord hP L s hp, ← mul_assoc,
          sum_mul_idemWord_insertWord hP L]
      · rw [mul_assoc, hsF, mul_assoc, hF']
  | mul a b ha hb =>
    simp only [map_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, ha.1, mul_assoc, hb.1, ← mul_assoc]
    · rw [← mul_assoc, ha.2.1, mul_assoc, hb.2.1, ← mul_assoc]
    · rw [mul_assoc, hb.2.2, ← hb.2.1, ← mul_assoc, ha.2.2, mul_assoc, hb.2.1, ← mul_assoc]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul]
    exact ⟨by rw [ha.1, hb.1], by rw [ha.2.1, hb.2.1], by rw [ha.2.2, hb.2.2]⟩

end Window

section Insert

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

/-- A diagram inserted below a maximum is placed at its gap. -/
theorem insertDiagram_eq_windowDiagram (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) :
    insertDiagram (Q := Q) x v = windowDiagram Q lamPlus (x.pos + j)
      (fun s => TensorProductAlgebra.idem Q lamPlus (insertTriple x s)) v := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun y => ?_)) v
  simp only [Function.comp_apply, insertDiagram, windowDiagram, FreeAlgebra.lift_ι_apply]
  have hred : ∀ (s : StendhalTriple (capPair lamPlus j) g) (m : Fin 2),
      redPos (insertTriple x s).kappa ⟨j + m, by omega⟩ = x.pos + j + redPos s.kappa m := by
    intro s m
    show insertKappa x s _ + _ = _
    simp only [insertKappa, redPos]
    have := m.isLt
    rw [dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
    omega
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · have hlt : x.pos + (a : ℕ) < Multiset.card (ν + g) := by
      have := pos_le_card x
      have := a.isLt
      simp only [Multiset.card_add]
      omega
    show dotAt Q lamPlus (x.pos + a) * _ = dotPos Q lamPlus _ * _
    rw [dotAt_mul_idem_eq (s := insertTriple x s) ⟨_, hlt⟩, dotPos_mul_idem,
      StendhalAlgebra.xAt_blackPos Q _ (blackPos_insertTriple x s a (b := ⟨_, hlt⟩) rfl)]
  · have hlt : x.pos + (a : ℕ) < Multiset.card (ν + g) - 1 := by
      have := pos_le_card x
      have := a.isLt
      simp only [Multiset.card_add]
      omega
    show crossAt Q lamPlus (x.pos + a) * _ = crossPos Q lamPlus _ * _
    rw [crossAt_mul_idem_eq (adjacent_insertTriple x h (b := ⟨_, hlt⟩) rfl), crossPos_mul_idem,
      StendhalAlgebra.tauAt_cross Q (adjacent_insertTriple x h (b := ⟨_, hlt⟩) rfl)
        (blackPos_insertTriple x s (lo a) (by simp))]
  · show TensorProductAlgebra.idem Q lamPlus _ * _ * _ = crossPos Q lamPlus _ * _
    rw [(idem_mul_redAt_mul_idem_eq (step_insertTriple x h)).1, crossPos_mul_idem,
      StendhalAlgebra.tauAt_up Q (step_insertTriple x h) (hred s m)]
  · show TensorProductAlgebra.idem Q lamPlus _ * _ * _ = crossPos Q lamPlus _ * _
    rw [(idem_mul_redAt_mul_idem_eq (step_insertTriple x h)).2, crossPos_mul_idem,
      StendhalAlgebra.tauAt_down Q (step_insertTriple x h) (hred s m)]

end Insert

end FloerLinks.Webster

end
