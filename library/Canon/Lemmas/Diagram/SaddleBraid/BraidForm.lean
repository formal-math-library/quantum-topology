/-
A numbered crossing without defects as two closed braids that differ by one letter.
-/
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Braid.ClosureDiagram.Relabel
import Canon.Lemmas.Braid.ClosureDiagram.Skein
import Canon.Lemmas.Diagram.CurlBlackboard
import Canon.Lemmas.Diagram.Layout.Numbered
import Canon.Lemmas.Diagram.SaddleBraid.VogelChain
import Canon.Lemmas.Diagram.Vogel.BraidForm
import Canon.Lemmas.LinkPoly.MarkingIso

/-!
# A numbered crossing without defects as two closed braids

An oriented code without defects is the closure diagram of a braid word, and a rotation of the
word brings a given crossing to the first letter.  The smoothing of the crossing along the
directions is then the closure diagram of the word without that letter.  If the crossing is
numbered, both links are closed braids with their numbers, and at every position of the strands
the two numbers are related, or are those of two curves without crossings.

## Main results

* `Braid.exists_isClosedBraidFrom_of_isMarking`: a marked closure diagram is a diagram of a
  closed braid with the same numbers.
* `Diagram.PD.IsNumberedCrossing.exists_isClosedBraidFrom`: the two closed braids.
-/

open scoped Manifold

namespace Braid

open Diagram

variable {n : ℕ}

/-- Every closure diagram can be rotated so that a given crossing is the first letter. -/
theorem exists_isIsoVia_cons_of_crossing (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    ∃ (x : Fin (n - 1) × Bool) (t : List (Fin (n - 1) × Bool))
      (e : (closureDiagram w).Crossing ≃ (closureDiagram (x :: t)).Crossing)
      (r : (closureDiagram w).Crossing → ZMod 4)
      (h : (closureDiagram w).IsIsoVia (closureDiagram (x :: t)) e r),
      (∀ d, (closureOrientation (x :: t)).out (h.dartEquiv d) = (closureOrientation w).out d) ∧
        (e j).val = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, j.val = k := ⟨_, rfl⟩
  induction k generalizing w with
  | zero =>
    match w, j with
    | x :: t, j =>
      exact ⟨x, t, Equiv.refl _, fun _ => 0, ⟨rfl, fun c i => by simp, fun c i => by simp⟩,
        fun d => congrArg (fun z : ZMod 4 => decide (z = 0 ∨ z = 3)) (add_zero d.2), hk⟩
  | succ k ih =>
    match w, j with
    | y :: u, j =>
      have h := closureDiagram_cons_isIsoVia y u
      have hj := rotateLetters_val_succ y u j (by omega)
      obtain ⟨x, t, e, r, h', hout, hval⟩ := ih (u ++ [y]) (rotateLetters y u j) (by omega)
      refine ⟨x, t, _, _, h.trans h', fun d => ?_, hval⟩
      refine Eq.trans ?_ ((hout (h.dartEquiv d)).trans
        (congrArg (fun z : ZMod 4 => decide (z = 0 ∨ z = 3)) (add_zero d.2)))
      exact congrArg (fun z : ZMod 4 => decide (z = 0 ∨ z = 3)) (add_assoc _ _ _).symm

/-- Below a letter that is the last one at its position, a strand stays at the position. -/
theorem strandPerm_dartSlot_of_last (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    {i : ZMod 4} (hi : i = 0 ∨ i = 3)
    (hlast : ∀ j' : Fin w.length, j < j' → j' ∉ lettersAt w (dartPosition w (j, i))) :
    (strandPerm w (dartSlot w (j, i))).val = dartPosition w (j, i) := by
  rw [← posAt_length]
  exact posAt_val_eq_of_forall w _ (Nat.succ_le_of_lt j.isLt) le_rfl
    (posAt_succ_dartSlot_of_below w j hi) fun j' h1 _ =>
      (not_mem_lettersAt w _ j').1 (hlast j' (Nat.lt_of_succ_le h1))

/-- If the first crossing of a closure diagram is the end of no arc at both sides, then the
positions of the first letter are those of later letters. -/
theorem exists_mem_lettersAt_of_edge_fst_ne {x : Fin (n - 1) × Bool}
    {t : List (Fin (n - 1) × Bool)}
    (hnd : ∀ z : ZMod 4, (closureEdge (x :: t) (0, z)).1 ≠ 0) {p : ℕ}
    (hp : p = x.1.val ∨ p = x.1.val + 1) : ∃ a, a ∈ lettersAt t p := by
  have hmem : (0 : Fin (x :: t).length) ∈ lettersAt (x :: t) p := (mem_lettersAt _ _ _).2 hp
  have hpos := dartPosition_dartAt (x :: t) hmem true
  have hb := (dartAt_below_iff (x :: t) 0 p true).2 rfl
  have hne := hnd (dartAt (x :: t) 0 p true)
  rw [closureEdge, if_pos hb, hpos] at hne
  have hin := nextLetterAt_mem (x :: t) p hmem
  generalize nextLetterAt (x :: t) p 0 = z at hne hin
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hne
  have ha := (mem_lettersAt (x :: t) p a.succ).1 hin
  exact ⟨a, (mem_lettersAt t p a).2 ha⟩

/-- **A marked closure diagram is a diagram of a closed braid with the same numbers.**  The
slots carry the numbers of the components through them, the number of a position at which no
letter crosses is that of no crossing, and a renumbering that moves no number of a crossing keeps
the link. -/
theorem exists_isClosedBraidFrom_of_isMarking {m : ℕ} (w : List (Fin (n - 1) × Bool))
    {D : PlaneDiagram m} {comp : (closureDiagram w).Dart → Fin m}
    {par : (closureDiagram w).Dart → ℝ}
    (hm : (closureDiagram w).IsMarking (closureOrientation w) D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : D.IsDiagramOf L) :
    ∃ (f : Fin m → Fin n)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (lab : Fin n → Fin m),
      IsClosedBraidFrom w f C ∧
      (∀ π : Equiv.Perm (Fin m), (∀ d, π (comp d) = comp d) →
        IsClosedBraidFrom w (f ∘ π) (C.reindex π) ∧ L.IsotopicB (C.reindex π)) ∧
      (∀ c, lab (f c) = c) ∧ (∀ k, lab (strandPerm w k) = lab k) ∧
      (∀ k, (strandPerm w).SameCycle (f (lab k)) k) ∧
      (∀ d, lab (dartSlot w d) = comp d) ∧
      ∀ k : Fin n, (∀ g ∈ w, k.val ≠ g.1.val ∧ k.val ≠ g.1.val + 1) →
        f (lab k) = k ∧ lab k ∉ Set.range comp := by
  obtain ⟨eC, -⟩ := hm.exists_componentEquiv
  obtain ⟨C, f, hf⟩ := ClosedBraid.exists_isClosedBraid_of_card (k := m) w
    ((Fintype.card_congr eC).trans (Fintype.card_fin m))
  have hm' := hf.isMarking hf.isProjectionOf_planeDiagram
  obtain ⟨σ, φ, -, hplace⟩ := hm.isCourse.exists_reparam hm'.isCourse
  have hσ : ∀ d, σ (comp d) = hf.baseOf (dartSlot w d) := fun d => (hplace d).1
  have hcyc : ∀ k, (strandPerm w).SameCycle (f (hf.baseOf k)) k := fun k =>
    ⟨hf.turnOf k, hf.zpow_turnOf k⟩
  have hbase : ∀ {k c}, (strandPerm w).SameCycle (f c) k → hf.baseOf k = c := fun h =>
    (hf.1 _).unique (hcyc _) h
  have hre : ∀ ρ : Equiv.Perm (Fin m), IsClosedBraidFrom w (f ∘ ρ) (C.reindex ρ) := fun ρ =>
    ⟨fun k => by
      obtain ⟨c, hc, huniq⟩ := hf.1 k
      refine ⟨ρ.symm c, by simpa using hc, fun c' hc' => ?_⟩
      rw [← huniq (ρ c') hc', Equiv.symm_apply_apply],
    fun c t => hf.2 (ρ c) t⟩
  refine ⟨f ∘ σ, C.reindex σ, fun k => σ.symm (hf.baseOf k), hre σ, fun π hπ => ?_,
    fun c => ?_, fun k => ?_, fun k => ?_, fun d => ?_, fun k hk => ?_⟩
  · rw [Knot.Link.reindex_reindex]
    refine ⟨hre (σ * π), hm.isotopicB hm' hL ⟨C, Knot.Link.IsotopicB.refl C,
      hf.isProjectionOf_planeDiagram⟩ fun d => ?_⟩
    rw [Equiv.Perm.mul_apply, hπ, hσ]
    rfl
  · show σ.symm (hf.baseOf (f (σ c))) = c
    rw [hbase (Equiv.Perm.SameCycle.refl _ _), Equiv.symm_apply_apply]
  · show σ.symm (hf.baseOf (strandPerm w k)) = σ.symm (hf.baseOf k)
    rw [hbase ((hcyc k).trans ⟨1, by simp⟩)]
  · simpa using hcyc k
  · exact (congrArg σ.symm (hσ d)).symm.trans (σ.symm_apply_apply _)
  · have hfix := strandPerm_apply_of_forall_ne w hk
    refine ⟨?_, ?_⟩
    · exact ((by simpa using hcyc k : (strandPerm w).SameCycle (f (σ (σ.symm (hf.baseOf k)))) k)
        ).symm.eq_of_left hfix |>.symm
    rintro ⟨⟨(j : Fin w.length), z⟩, hd⟩
    have hd' : σ (comp (j, z)) = hf.baseOf k := by rw [hd, Equiv.apply_symm_apply]
    rw [hσ] at hd'
    have hc : (strandPerm w).SameCycle (f (hf.baseOf k)) (dartSlot w (j, z)) :=
      (congrArg (fun c => (strandPerm w).SameCycle (f c) (dartSlot w (j, z))) hd').mp (hcyc _)
    have hslot : k = dartSlot w (j, z) := ((hcyc k).symm.trans hc).eq_of_left hfix
    have h3 := congrArg Fin.val (posAt_dartSlot w j z)
    rw [← hslot, posAt_val_of_forall_ne w hk j.isLt.le] at h3
    by_cases hz : z = 1 ∨ z = 3
    · exact (hk _ (List.get_mem w j)).2 (h3.trans (dartAbove_val_of_odd w j hz))
    · exact (hk _ (List.get_mem w j)).1 (h3.trans (dartAbove_val_of_even w j hz))

/-- **Two marked closure diagrams that differ by the first letter are those of closed braids with
the same numbers.**  At each position the two numbers are related, or are matched by `β`. -/
theorem exists_isClosedBraidFrom_pair {n₁ n₀ : ℕ} {i : Fin (n - 1)} {b : Bool}
    {t : List (Fin (n - 1) × Bool)}
    (hnd : ∀ z : ZMod 4, (closureEdge ((i, b) :: t) (0, z)).1 ≠ 0)
    {D₁ : PlaneDiagram n₁} {C₁ : (closureDiagram ((i, b) :: t)).Dart → Fin n₁}
    {q₁ : (closureDiagram ((i, b) :: t)).Dart → ℝ}
    (hm₁ : (closureDiagram ((i, b) :: t)).IsMarking (closureOrientation _) D₁ C₁ q₁)
    {D₀ : PlaneDiagram n₀} {C₀ : (closureDiagram t).Dart → Fin n₀}
    {q₀ : (closureDiagram t).Dart → ℝ}
    (hm₀ : (closureDiagram t).IsMarking (closureOrientation t) D₀ C₀ q₀)
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (hL₁ : D₁.IsDiagramOf L₁)
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    (hL₀ : D₀.IsDiagramOf L₀) {R : Fin n₁ → Fin n₀ → Prop}
    (hR : ∀ (a : Fin t.length) (z : ZMod 4), R (C₁ (a.succ, z)) (C₀ (a, z)))
    (hR₁ : ∀ x y, R x y → x ∈ Set.range C₁) (hR₀ : ∀ x y, R x y → y ∈ Set.range C₀)
    (β : {x // ∀ y, ¬ R x y} ≃ {y // ∀ x, ¬ R x y}) :
    ∃ (f₁ : Fin n₁ → Fin n) (f₀ : Fin n₀ → Fin n)
      (C₁' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (C₀' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
      (lab₁ : Fin n → Fin n₁) (lab₀ : Fin n → Fin n₀),
      IsClosedBraidFrom ((i, b) :: t) f₁ C₁' ∧ L₁.IsotopicB C₁' ∧
      IsClosedBraidFrom t f₀ C₀' ∧ L₀.IsotopicB C₀' ∧
      (∀ c, lab₁ (f₁ c) = c) ∧ (∀ k, lab₁ (strandPerm ((i, b) :: t) k) = lab₁ k) ∧
      (∀ c, lab₀ (f₀ c) = c) ∧ (∀ k, lab₀ (strandPerm t k) = lab₀ k) ∧
      ∀ k, R (lab₁ k) (lab₀ k) ∨ ∃ h, (β ⟨lab₁ k, h⟩).1 = lab₀ k := by
  classical
  obtain ⟨f₁, K₁, lab₁, hf₁, hiso₁, hlf₁, hperm₁, hcyc₁, hcomp₁, hout₁⟩ :=
    exists_isClosedBraidFrom_of_isMarking _ hm₁ hL₁
  obtain ⟨f₀, K₀, lab₀, hf₀, hiso₀, hlf₀, hperm₀, -, hcomp₀, hout₀⟩ :=
    exists_isClosedBraidFrom_of_isMarking _ hm₀ hL₀
  have htouch : ∀ (k : Fin n) (a : Fin t.length), a ∈ lettersAt t k.val →
      R (lab₁ k) (lab₀ k) := by
    intro k a ha
    obtain ⟨a₀, ha₀, hmax⟩ := (lettersAt t k.val).toFinset.exists_max_image id
      ⟨a, List.mem_toFinset.2 ha⟩
    have ha₀' := List.mem_toFinset.1 ha₀
    set z := dartAt t a₀ k.val true
    have hz : z = 0 ∨ z = 3 := (dartAt_below_iff t a₀ k.val true).2 rfl
    have hpos : dartPosition t (a₀, z) = k.val := dartPosition_dartAt t ha₀' true
    have hpos' : dartPosition ((i, b) :: t) (a₀.succ, z) = k.val := hpos
    have e₀ : strandPerm t (dartSlot t (a₀, z)) = k := Fin.ext
      ((strandPerm_dartSlot_of_last t a₀ hz fun a' h1 h2 => (not_le.2 h1)
        (hmax a' (List.mem_toFinset.2 (hpos ▸ h2)))).trans hpos)
    have e₁ : strandPerm ((i, b) :: t) (dartSlot ((i, b) :: t) (a₀.succ, z)) = k := by
      refine Fin.ext ((strandPerm_dartSlot_of_last ((i, b) :: t) a₀.succ hz
        fun a' h1 h2 => ?_).trans hpos')
      obtain ⟨a'', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h1)
      rw [hpos'] at h2
      have h3 := (mem_lettersAt ((i, b) :: t) k.val a''.succ).1 h2
      exact (not_le.2 (Fin.succ_lt_succ_iff.1 h1))
        (hmax a'' (List.mem_toFinset.2 ((mem_lettersAt t _ a'').2 h3)))
    rw [← e₁, hperm₁, hcomp₁, e₁, ← e₀, hperm₀, hcomp₀]
    exact hR a₀ z
  have hfree : ∀ k : Fin n, (∀ a, a ∉ lettersAt t k.val) →
      ∀ g ∈ (i, b) :: t, k.val ≠ g.1.val ∧ k.val ≠ g.1.val + 1 := by
    intro k hk g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, ha⟩ := exists_mem_lettersAt_of_edge_fst_ne hnd (Or.inl h)
        exact hk a ha
      · obtain ⟨a, ha⟩ := exists_mem_lettersAt_of_edge_fst_ne hnd (Or.inr h)
        exact hk a ha
    · obtain ⟨a, rfl⟩ := List.get_of_mem hg
      exact (not_mem_lettersAt t _ a).1 (hk a)
  have hun : ∀ k, (∀ a, a ∉ lettersAt t k.val) → ∀ y, ¬ R (lab₁ k) y := fun k hk y hy =>
    (hout₁ k (hfree k hk)).2 (hR₁ _ _ hy)
  have huntouch : ∀ y : {y // ∀ x, ¬ R x y}, ∀ a, a ∉ lettersAt t (f₀ y.1).val :=
    fun y a ha => y.2 _ (hlf₀ y.1 ▸ htouch (f₀ y.1) a ha)
  let F : {y // ∀ x, ¬ R x y} → {y // ∀ x, ¬ R x y} := fun y =>
    β ⟨lab₁ (f₀ y.1), hun _ (huntouch y)⟩
  have hF : Function.Bijective F := Finite.injective_iff_bijective.1 fun y y' h => by
    have h1 : lab₁ (f₀ y.1) = lab₁ (f₀ y'.1) := congrArg Subtype.val (β.injective h)
    have h2 := congrArg f₁ h1
    rw [(hout₁ _ (hfree _ (huntouch y))).1, (hout₁ _ (hfree _ (huntouch y'))).1] at h2
    exact Subtype.ext (by rw [← hlf₀ y.1, h2, hlf₀])
  let π := Equiv.Perm.ofSubtype (Equiv.ofBijective F hF)
  have hπ : ∀ d, π.symm (C₀ d) = C₀ d := fun d => by
    rw [Equiv.symm_apply_eq]
    exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ fun h => h _ (hR d.1 d.2)).symm
  refine ⟨f₁ ∘ (1 : Equiv.Perm (Fin n₁)), f₀ ∘ π.symm, K₁.reindex 1, K₀.reindex π.symm, lab₁,
    fun k => π (lab₀ k), (hiso₁ 1 fun _ => rfl).1, (hiso₁ 1 fun _ => rfl).2,
    (hiso₀ _ hπ).1, (hiso₀ _ hπ).2, hlf₁, hperm₁, fun c => ?_, fun k => ?_, fun k => ?_⟩
  · simp [hlf₀]
  · show π (lab₀ (strandPerm t k)) = π (lab₀ k)
    rw [hperm₀]
  by_cases hk : ∃ a, a ∈ lettersAt t k.val
  · obtain ⟨a, ha⟩ := hk
    have h := htouch k a ha
    have hfixed : π (lab₀ k) = lab₀ k :=
      Equiv.Perm.ofSubtype_apply_of_not_mem _ fun h' => h' _ h
    exact Or.inl (hfixed.symm ▸ h : R (lab₁ k) (π (lab₀ k)))
  · push Not at hk
    obtain ⟨hfk, hlk⟩ := hout₀ k fun g hg => hfree k hk g (List.mem_cons_of_mem _ hg)
    refine Or.inr ⟨hun k hk, ?_⟩
    show (β ⟨lab₁ k, hun k hk⟩).1 = π (lab₀ k)
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ fun x hx => hlk (hR₀ x _ hx)]
    simp [F, hfk]

end Braid

namespace Diagram

namespace PD

variable {n₁ n₀ : ℕ}

/-- **A numbered crossing in a code without defects as two closed braids.**  The two links are
closed braids of a word and of the word without its first letter, and at each position of the
strands the numbers of the two curves are related, or are matched by `β`. -/
theorem IsNumberedCrossing.exists_isClosedBraidFrom {Y : Σ D : PD, D.Orientation}
    {q : Y.1.Crossing}
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {R : Fin n₁ → Fin n₀ → Prop} (h : IsNumberedCrossing Y q L₁ L₀ R)
    (hY : ¬ Y.1.HasDefect Y.2) (β : {x // ∀ y, ¬ R x y} ≃ {y // ∀ x, ¬ R x y}) :
    ∃ (s : ℕ) (i : Fin (s - 1)) (b : Bool) (t : List (Fin (s - 1) × Bool))
      (f₁ : Fin n₁ → Fin s) (f₀ : Fin n₀ → Fin s)
      (C₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (C₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
      (lab₁ : Fin s → Fin n₁) (lab₀ : Fin s → Fin n₀),
      Braid.IsClosedBraidFrom ((i, b) :: t) f₁ C₁ ∧ L₁.IsotopicB C₁ ∧
      Braid.IsClosedBraidFrom t f₀ C₀ ∧ L₀.IsotopicB C₀ ∧
      (∀ c, lab₁ (f₁ c) = c) ∧ (∀ k, lab₁ (Braid.strandPerm ((i, b) :: t) k) = lab₁ k) ∧
      (∀ c, lab₀ (f₀ c) = c) ∧ (∀ k, lab₀ (Braid.strandPerm t k) = lab₀ k) ∧
      ∀ k, R (lab₁ k) (lab₀ k) ∨ ∃ h, (β ⟨lab₁ k, h⟩).1 = lab₀ k := by
  obtain ⟨hnd, b₀, o₀, D₁, C₁, q₁, D₀, C₀, q₀, hb, ho₀, hL₁, hm₁, hL₀, hm₀, hR⟩ := h
  obtain ⟨w, hloops, e₀, r₀, he₀, hov₀, hdir₀⟩ :=
    exists_isoCarrying_closureDiagram_of_not_hasDefect hY
  have hiso₀ : Y.1.IsIsoVia (Braid.closureDiagram w) e₀ r₀ := ⟨hloops, he₀, hov₀⟩
  obtain ⟨⟨i, b⟩, t, e₁, r₁, h₁, hout₁, hval⟩ :=
    Braid.exists_isIsoVia_cons_of_crossing w (e₀ q)
  obtain ⟨e, r, hh, hout, hq⟩ :
      ∃ e r, ∃ h : Y.1.IsIsoVia (Braid.closureDiagram ((i, b) :: t)) e r,
        (∀ d, (Braid.closureOrientation ((i, b) :: t)).out (h.dartEquiv d) = Y.2.out d) ∧
          e q = Braid.midLetter [] (i, b) t := by
    refine ⟨_, _, hiso₀.trans h₁, fun d => ?_, Fin.ext hval⟩
    refine Eq.trans ?_ ((hout₁ (hiso₀.dartEquiv d)).trans (hdir₀ d.1 d.2))
    exact congrArg (fun z : ZMod 4 => decide (z = 0 ∨ z = 3)) (add_assoc _ _ _).symm
  obtain rfl : b₀ = !b := by
    rw [← hb, ← LinkPoly.Descent.orientedState_of_isIsoVia hh hout, hq]
    exact Braid.orientedState_midLetter [] t i b
  have hres : ∀ p, p = Braid.midLetter [] (i, b) t →
      ((Braid.closureDiagram ((i, b) :: t)).resolve p (!b)).IsIsoVia (Braid.closureDiagram t)
        (finCongr rfl) fun _ => 0 := by
    rintro _ rfl
    exact Braid.isIsoVia_resolve_mid [] t i b
  have h₀ := (hh.resolve q (!b)).trans (hres (e q) hq)
  -- the darts of the shorter word are those away from the first letter
  have hlink : ∀ u, hh.dartEquiv (Y.1.resolveDart q (!b) u) =
      ((h₀.dartEquiv u).1.succ, (h₀.dartEquiv u).2) := by
    intro u
    have hv := congrArg Fin.val (skip_skipEquiv e q u.1)
    rw [skip_val, hq] at hv
    refine Prod.ext (Fin.ext (hv.symm.trans (if_neg (Nat.not_lt_zero _)))) ?_
    show u.2 + r (skip q u.1) = u.2 + (r (skip q u.1) + 0)
    rw [add_zero]
  have hm₁' := (hh.isMarking hm₁).congr_out
    (o' := Braid.closureOrientation ((i, b) :: t)) fun d => by
      obtain ⟨d, rfl⟩ := hh.dartEquiv.surjective d
      rw [hout, hh.mapOrientation_out_apply, Equiv.symm_apply_apply]
  have hm₀' := (h₀.isMarking hm₀).congr_out
    (o' := Braid.closureOrientation t) fun d => by
      obtain ⟨u, rfl⟩ := h₀.dartEquiv.surjective d
      rw [h₀.mapOrientation_out_apply, Equiv.symm_apply_apply, ho₀, ← hout, hlink]
      rfl
  have hnd' : ∀ z : ZMod 4, (Braid.closureEdge ((i, b) :: t) (0, z)).1 ≠ 0 := fun z hz => by
    have h1 := hh.edge_dartEquiv (q, z - r q)
    rw [hh.dartEquiv_apply, hh.dartEquiv_apply, sub_add_cancel, hq] at h1
    have h2 := (congrArg Prod.fst h1).symm.trans hz
    exact hnd _ (e.injective (h2.trans hq.symm))
  refine ⟨_, i, b, t, Braid.exists_isClosedBraidFrom_pair hnd' hm₁' hm₀' hL₁ hL₀ (R := R)
    (fun a z => (hR _ _).2 ⟨h₀.dartEquiv.symm (a, z), ?_, rfl⟩)
    (fun x y hxy => ?_) (fun x y hxy => ?_) β⟩
  · refine congrArg C₁ (hh.dartEquiv.eq_symm_apply.2 ?_)
    rw [hlink, Equiv.apply_symm_apply]
    rfl
  · obtain ⟨u, hu, -⟩ := (hR x y).1 hxy
    exact ⟨hh.dartEquiv (Y.1.resolveDart q (!b) u),
      (congrArg C₁ (Equiv.symm_apply_apply _ _)).trans hu⟩
  · obtain ⟨u, -, hu⟩ := (hR x y).1 hxy
    exact ⟨h₀.dartEquiv u, (congrArg C₀ (Equiv.symm_apply_apply _ _)).trans hu⟩

end PD

end Diagram
