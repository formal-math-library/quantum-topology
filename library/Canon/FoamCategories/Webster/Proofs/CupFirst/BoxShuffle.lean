import Canon.FoamCategories.Webster.Proofs.CupFirst.Killed
import Canon.FoamCategories.Webster.Proofs.PlacedBox
import Canon.FoamCategories.Webster.Proofs.RedKLR.OrderedColours
import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleSingle
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove

/-!
# The only shuffle with the box between its two red strands

Let the box kill what ends with a black strand at one of its edges. In a colour sequence with the
red colours in order a shuffle into the box and the other strands is then killed unless its part
of the box begins and ends with the two red colours of the box, with black colours between. So if
the content of the black colours between these two red colours is that of the box, one shuffle is
left, the one that takes exactly the block between them; and none, if it has fewer.

## Main results

* `FloerLinks.Webster.CupFirst.eq_middleMask_of_not_dead`: only that shuffle is left.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open Canon.KLR (leftPart rightPart)
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- The mask of a middle part. -/
def middleMask (p m q : ℕ) : List Bool :=
  List.replicate p false ++ List.replicate (m + 2) true ++ List.replicate q false

section Lists

variable {α : Type*}

/-- A selection that begins with a colour met once begins there. -/
theorem exists_mask_of_head {a : α} {rest : List α} (har : a ∉ rest) :
    ∀ {pre : List α}, a ∉ pre → ∀ {f : List Bool} {L : List α},
      f.length = (pre ++ a :: rest).length → leftPart f (pre ++ a :: rest) = a :: L →
      ∃ f', f = List.replicate pre.length false ++ true :: f' ∧ f'.length = rest.length ∧
        leftPart f' rest = L
  | [], _, [], _, hl, _ => by simp at hl
  | [], _, true :: f, _, hl, h => ⟨f, rfl, by simpa using hl, (List.cons.inj h).2⟩
  | [], _, false :: f, L, _, h => absurd ((leftPart_sublist f rest).subset
      (show a ∈ leftPart f rest from
        (show leftPart f rest = a :: L from h) ▸ List.mem_cons_self ..)) har
  | p :: pre, _, [], _, hl, _ => by simp at hl
  | p :: pre, hp, true :: f, _, _, h => absurd (List.cons.inj h).1.symm (by simp_all)
  | p :: pre, hp, false :: f, _, hl, h => by
    obtain ⟨f', rfl, h1, h2⟩ := exists_mask_of_head har (pre := pre) (by simp_all) (f := f)
      (by simpa using hl) h
    exact ⟨f', rfl, h1, h2⟩

/-- Nothing is selected only by a mask that is all false. -/
theorem eq_replicate_false_of_leftPart_eq_nil : ∀ {f : List Bool} {L : List α},
    f.length = L.length → leftPart f L = [] → f = List.replicate L.length false
  | [], [], _, _ => rfl
  | false :: f, _ :: L, hl, h => by
    rw [eq_replicate_false_of_leftPart_eq_nil (f := f) (L := L) (by simpa using hl) h]
    rfl
  | true :: _, _ :: _, _, h => by simp [leftPart] at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- A selection that ends with a colour met once ends there. -/
theorem exists_mask_of_last {b : α} {post : List α} (hbp : b ∉ post) :
    ∀ {mid : List α}, b ∉ mid → ∀ {f : List Bool} {L : List α},
      f.length = (mid ++ b :: post).length → leftPart f (mid ++ b :: post) = L ++ [b] →
      ∃ f', f = f' ++ true :: List.replicate post.length false ∧ f'.length = mid.length ∧
        leftPart f' mid = L
  | [], _, [], _, hl, _ => by simp at hl
  | [], _, true :: f, L, hl, h => by
    rcases L with _ | ⟨c, L⟩
    · exact ⟨[], by rw [eq_replicate_false_of_leftPart_eq_nil (L := post) (by simpa using hl)
        (List.cons.inj h).2]; rfl, rfl, rfl⟩
    · exact absurd ((leftPart_sublist f post).subset ((List.cons.inj h).2 ▸ by simp)) hbp
  | [], _, false :: f, L, _, h => absurd ((leftPart_sublist f post).subset
      ((show leftPart f post = L ++ [b] from h) ▸ by simp)) hbp
  | c :: mid, _, [], _, hl, _ => by simp at hl
  | c :: mid, hm, true :: f, L, hl, h => by
    rcases L with _ | ⟨d, L⟩
    · exact absurd (List.cons.inj h).1.symm (by simp_all)
    · obtain ⟨f', rfl, h1, h2⟩ := exists_mask_of_last hbp (mid := mid) (by simp_all) (f := f)
        (by simpa using hl) (List.cons.inj h).2
      refine ⟨true :: f', rfl, by simp [h1], ?_⟩
      rw [leftPart, h2, (List.cons.inj h).1]
  | c :: mid, hm, false :: f, L, hl, h => by
    obtain ⟨f', rfl, h1, h2⟩ := exists_mask_of_last hbp (mid := mid) (by simp_all) (f := f)
      (by simpa using hl) h
    exact ⟨false :: f', rfl, by simp [h1], h2⟩

/-- A selection is no longer than all, and then all. -/
theorem eq_replicate_true_of_length : ∀ {f : List Bool} {L : List α}, f.length = L.length →
    (leftPart f L).length ≤ L.length ∧
      ((leftPart f L).length = L.length → f = List.replicate L.length true)
  | [], [], _ => ⟨le_rfl, fun _ => rfl⟩
  | true :: f, i :: L, hl => by
    obtain ⟨h1, h2⟩ := eq_replicate_true_of_length (f := f) (L := L) (by simpa using hl)
    exact ⟨by simpa [leftPart] using h1, fun h => by
      rw [h2 (by simpa [leftPart] using h)]; rfl⟩
  | false :: f, i :: L, hl => by
    obtain ⟨h1, -⟩ := eq_replicate_true_of_length (f := f) (L := L) (by simpa using hl)
    exact ⟨by simpa [leftPart] using h1.trans (Nat.le_succ _), fun h => by
      simp [leftPart] at h; omega⟩
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

end Lists

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {μ g : I →₀ ℕ} {R : Submodule k (Canon.StendhalAlgebra P (boxLabels Lam j) g)}
  (hmul : ∀ r ∈ R, ∀ u, r * u ∈ R)
  (hedge : HasBlackEdges (R : Set (Canon.StendhalAlgebra P (boxLabels Lam j) g)))

include hmul hedge

/-- What factors through a black strand at an edge of the box is killed on coloured strands. -/
theorem mul_e_mem_boxKilledColours {z : Triple g 2}
    (hz : IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z)
    (x : RedAlgebra P (boxLabels Lam j) g) :
    x * Canon.KLR.e _ z.toSeq ∈ boxKilledColours P Lam j g R :=
  mem_boxKilledColours.2 fun b => by
    rw [← toSeq_mul_redUnit z, ← mul_assoc, cornerValue_mul]
    refine hmul _ ?_ _
    rw [show x * Canon.KLR.e _ z.toSeq = x * redUnit P _ g * Canon.KLR.e _ z.toSeq by
      rw [mul_assoc, redUnit_mul_toSeq], cornerValue_mul, cornerValue_e]
    exact hedge _ z hz

variable {s : Canon.KLR.Seq (embedContent (boxColour j) g 2 + embedContent (restColour j) μ l)}
  {Y : Submodule k (Canon.KLR.KLRAlgebra (extParams P Lam) (embedContent (restColour j) μ l))}

/-- **A shuffle that is not killed takes to the box the two red colours of the box and black
colours between them only.** -/
theorem exists_leftSeq_eq_of_not_dead
    (hs : (s.1.filterMap Sum.getRight?).Pairwise (· < ·))
    (f : Canon.KLR.Shuffle _ _ s)
    (hf : ¬ IsDeadShuffle
      ((boxKilledColours P Lam j g R).map (embedIso P g (redValue_boxColour j Lam)).toLinearMap)
      Y f) :
    ∃ M : List I, (M : Multiset I) = Finsupp.toMultiset g ∧
      f.leftSeq.1 = Sum.inr (j : ℕ) :: M.map Sum.inl ++ [Sum.inr ((j : ℕ) + 1)] := by
  obtain ⟨z, hz⟩ := exists_embedSeq_eq strictMono_boxColour f.leftSeq
    (hs.sublist ((leftPart_sublist f.1 s.1).filterMap _))
  have hdead : ¬ (IsBlackAt 0 z ∨ IsBlackAt (Canon.KLR.size g + 2 - 1) z) := fun h => hf <|
    Or.inl fun a => by
      obtain ⟨x, rfl⟩ := (embedIso P g (redValue_boxColour j Lam)).surjective a
      rw [← hz, embedSeq, ← embedIso_e P g (redValue_boxColour j Lam), ← map_mul]
      exact Submodule.mem_map_of_mem (mul_e_mem_boxKilledColours hmul hedge h x)
  have hzero : ∀ L : List (Option I), redCount L = 0 → ∃ M : List I, L = M.map some := fun L => by
    induction L with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons o L ih =>
      intro h
      rcases o with _ | i
      · simp [redCount] at h
      · obtain ⟨M, rfl⟩ := ih h
        exact ⟨i :: M, rfl⟩
  have hlen : z.1.length = Canon.KLR.size g + 2 := z.length_eq
  obtain ⟨L, hL⟩ : ∃ L, z.1 = none :: L ++ [none] := by
    rcases hz1 : z.1 with _ | ⟨o, L⟩
    · simp [hz1] at hlen
    obtain rfl | ⟨L, o', rfl⟩ := L.eq_nil_or_concat'
    · simp [hz1] at hlen
    obtain rfl : o = none := Option.eq_none_iff_forall_ne_some.2 fun i h => hdead (Or.inl ⟨i, by
      rw [hz1, h]; rfl⟩)
    obtain rfl : o' = none := Option.eq_none_iff_forall_ne_some.2 fun i h => hdead (Or.inr ⟨i, by
      rw [hz1] at hlen ⊢
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      rw [h, show Canon.KLR.size g + 2 - 1 = L.length + 1 by omega]
      simp⟩)
    exact ⟨L, rfl⟩
  have hcount : redCount L = 0 := by
    have h : redCount z.1 = 2 := z.redCount_eq
    have happ : ∀ A B : List (Option I), redCount (A ++ B) = redCount A + redCount B :=
      fun A B => by
        induction A with
        | nil => simp [redCount]
        | cons o A ih =>
          rcases o with _ | i
          · simp [redCount, ih]
            omega
          · simp [redCount, ih]
    rw [hL, happ] at h
    simp [redCount] at h
    omega
  obtain ⟨M, rfl⟩ := hzero L hcount
  have hcol : ∀ M : List I, colours 1 (M.map some ++ [none]) =
      M.map Sum.inl ++ [Sum.inr 1] := fun M => by
    induction M with
    | nil => rfl
    | cons i M ih => simp [colours, ih]
  refine ⟨M, ?_, ?_⟩
  · have h := z.2
    rw [hL] at h
    have h' := congrArg (Multiset.filterMap id) h
    simpa [← Multiset.cons_zero, Multiset.filterMap_add, List.filterMap_map, Function.comp_def,
      Multiset.filterMap_map] using h'
  · rw [← hz, embedSeq_val, hL, List.cons_append, colours, hcol, List.map_cons, List.map_append,
      List.map_map, strandColour_inr, List.map_cons, List.map_nil, strandColour_inr]
    rfl

/-- **Only the shuffle that takes the block between the two red colours is left**, and then that
block has at least the content of the box. -/
theorem eq_middleMask_of_not_dead {pre post : List (I ⊕ ℕ)} {mid : List I}
    (hs : (s.1.filterMap Sum.getRight?).Pairwise (· < ·))
    (hsplit : s.1 = pre ++ Sum.inr (j : ℕ) :: (mid.map Sum.inl ++ Sum.inr ((j : ℕ) + 1) :: post))
    (f : Canon.KLR.Shuffle _ _ s)
    (hf : ¬ IsDeadShuffle
      ((boxKilledColours P Lam j g R).map (embedIso P g (redValue_boxColour j Lam)).toLinearMap)
      Y f) :
    Canon.KLR.size g ≤ mid.length ∧
      (mid.length = Canon.KLR.size g → f.1 = middleMask pre.length mid.length post.length) := by
  obtain ⟨M, hM, hleft⟩ := exists_leftSeq_eq_of_not_dead hmul hedge hs f hf
  have hnd := hs
  rw [hsplit] at hnd
  simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.filterMap_map,
    List.pairwise_append, List.pairwise_cons] at hnd
  have hmem : ∀ {c : ℕ} {A : List (I ⊕ ℕ)}, Sum.inr c ∈ A → c ∈ A.filterMap Sum.getRight? :=
    fun h => List.mem_filterMap.2 ⟨_, h, rfl⟩
  have hj₁ : (Sum.inr (j : ℕ) : I ⊕ ℕ) ∉ pre := fun h => by
    have := hnd.2.2 _ (hmem h) _ (List.mem_cons_self ..)
    omega
  have hj₂ : (Sum.inr (j : ℕ) : I ⊕ ℕ) ∉ mid.map Sum.inl ++ Sum.inr ((j : ℕ) + 1) :: post :=
    fun h => by
    rcases List.mem_append.1 h with h | h
    · simp at h
    rcases List.mem_cons.1 h with h | h
    · simp at h
    · have := hnd.2.1.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (hmem h)))
      omega
  have hj₃ : (Sum.inr ((j : ℕ) + 1) : I ⊕ ℕ) ∉ post := fun h => by
    have := hnd.2.1.2.2.1.1 _ (hmem h)
    omega
  have hlen : f.1.length =
      (pre ++ Sum.inr (j : ℕ) :: (mid.map Sum.inl ++ Sum.inr ((j : ℕ) + 1) :: post)).length := by
    rw [← hsplit, s.length_eq]
    exact f.2.1
  obtain ⟨f₁, he₁, hl₁, hp₁⟩ := exists_mask_of_head hj₂ hj₁ hlen
    (L := M.map Sum.inl ++ [Sum.inr ((j : ℕ) + 1)]) (by rw [← hsplit]; exact hleft)
  obtain ⟨f₂, he₂, hl₂, hp₂⟩ := exists_mask_of_last hj₃ (by simp) hl₁ hp₁
  obtain ⟨hle, heq⟩ := eq_replicate_true_of_length hl₂
  rw [hp₂, List.length_map, List.length_map, ← Multiset.coe_card, hM] at hle heq
  refine ⟨hle, fun h => ?_⟩
  rw [he₁, he₂, heq h.symm, middleMask, List.replicate_succ', List.replicate_succ]
  simp [List.append_assoc]

end FloerLinks.Webster.CupFirst

end
