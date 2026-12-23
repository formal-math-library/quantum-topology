import Canon.Lemmas.ComplementaryLemmas.QuantumLink.BeadCharacter
import Canon.Lemmas.Diagram.BottomLinkingSymm
import Canon.Lemmas.Links3.Diagram.ClosureLinkingMatrix
import Canon.Lemmas.Links3.Hopf.BeadDecoration

/-!
# Linking numbers from the under- and overcrossings of a bottom tangle

The first leg of a crossing lies on the strand that passes under and the second leg on the one that
passes over.  The signed number of the crossings at which the component `i` of a bottom tangle
passes under the component `j` is the linking number of these components of the closure, and for
`i = j` it is the framing.
-/

open Diagram Diagram.Sliced
open scoped Manifold

namespace ComplementaryLemmas.QuantumLink

/-- The sum of the signs of the legs at which two components leave a crossing. -/
private theorem sum_legSign {ι : Type*} [DecidableEq ι] (i j : ι) (c : ℕ × ℕ) (odd : Bool)
    (out : ZMod 4 → Bool) (comp : ZMod 4 → ι) (ho2 : out 2 = !out 0) (ho3 : out 3 = !out 1)
    (hc2 : comp 2 = comp 0) (hc3 : comp 3 = comp 1) :
    (∑ a, if out a = true ∧ comp a = i then ∑ a', if out a' = true ∧ comp a' = j then
        legSign (Sum.inl (c, decide (a = 1 ∨ a = 3) == odd, odd, decide (a = 2 ∨ a = 3)))
          (Sum.inl (c, decide (a' = 1 ∨ a' = 3) == odd, odd, decide (a' = 2 ∨ a' = 3)))
        else 0 else 0) =
      if comp (if odd then 1 else 0) = j ∧ comp (if odd then 0 else 1) = i then
        if (out 0 == out 1) != odd then 1 else -1 else 0 := by
  have hfour : ∀ f : ZMod 4 → ℤ, ∑ a, f a = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have hleg : ∀ s a s' a', legSign (Sum.inl (c, s, odd, a)) (Sum.inl (c, s', odd, a')) =
      if s = false ∧ s' = true then (if odd then -1 else 1) * (if a = a' then 1 else -1)
      else 0 := by
    intro s a s' a'
    cases s <;> cases s' <;> simp [legSign]
  have h : ((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3)) = false) ∧
      (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) = true) ∧
      (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) = false) ∧
      (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) = true) ∧
      (decide ((0 : ZMod 4) = 2 ∨ (0 : ZMod 4) = 3) = false) ∧
      (decide ((1 : ZMod 4) = 2 ∨ (1 : ZMod 4) = 3) = false) ∧
      (decide ((2 : ZMod 4) = 2 ∨ (2 : ZMod 4) = 3) = true) ∧
      (decide ((3 : ZMod 4) = 2 ∨ (3 : ZMod 4) = 3) = true) := by decide
  simp only [hfour, ho2, ho3, hc2, hc3, hleg, h, apply_ite comp]
  generalize out 0 = p
  generalize out 1 = q
  generalize comp 0 = x
  generalize comp 1 = y
  rcases eq_or_ne i j with rfl | hij
  · by_cases hx : x = i <;> by_cases hy : y = i <;> cases odd <;> cases p <;> cases q <;>
      simp [hx, hy]
  · by_cases hx : x = i <;> by_cases hy : y = i <;> cases odd <;> cases p <;> cases q <;>
      simp [hx, hy, hij]

/-- The signed number of the crossings at which the component `i` of a bottom tangle passes under
the component `j`. -/
def legCount (w : List (List Elementary)) (i j : ℕ) : ℤ :=
  (((bottomPath w i).flatMap (beadAt w)).map fun b =>
    (((bottomPath w j).flatMap (beadAt w)).map (legSign b)).sum).sum

/-- The signed numbers of the undercrossings of the components of a bottom tangle are the entries of
the linking matrix of its closure. -/
theorem legCount_eq_linkingMatrix {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink w n K) (i j : Fin n) :
    legCount w i j = K.toLink.linkingMatrix K.framing i j := by
  have hlink := h.linkingMatrix_eq
  obtain ⟨hw, -, o, D, comp, par, L', hm, ⟨L'', hiso', hD'⟩, hiso, hd⟩ := h
  obtain ⟨place, hplace⟩ := exists_sum_beads_eq hw rfl o comp
    (fun d i hi => (hd d).1 i (Or.inl hi)) fun d => (hd d).2
  have hleg₁ : ∀ m b, legSign (Sum.inr m) b = 0 := fun _ _ => rfl
  have hleg₂ : ∀ b m, legSign b (Sum.inr m) = 0 := by
    rintro (⟨c, _ | _, inv, a⟩ | m') m <;> rfl
  have hleg₃ : ∀ c c' x x', c ≠ c' → legSign (Sum.inl (c, x)) (Sum.inl (c', x')) = 0 := by
    rintro c c' ⟨_ | _, inv, a⟩ ⟨_ | _, inv', a'⟩ hc <;> simp [legSign, hc.symm]
  rcases eq_or_ne i j with rfl | hij
  · -- each crossing of a component with itself is counted twice in the linking matrix of the tangle
    have h₁ := hplace beadPairSign (fun _ _ => rfl)
      (fun b m => by rcases b with ⟨_, _, _, _⟩ | _ <;> rfl)
      (fun c c' x x' hc => by simp [beadPairSign, hc]) i i
    have h₂ := hplace (fun b b' => legSign b b' + legSign b' b) (fun m b => by simp [hleg₁, hleg₂])
      (fun b m => by simp [hleg₁, hleg₂])
      (fun c c' x x' hc => by simp [hleg₃ _ _ _ _ hc, hleg₃ _ _ _ _ hc.symm]) i i
    have h₃ : ∀ c a a', beadPairSign (dartBead _ place (c, a)) (dartBead _ place (c, a')) =
        legSign (dartBead _ place (c, a)) (dartBead _ place (c, a')) +
          legSign (dartBead _ place (c, a')) (dartBead _ place (c, a)) := fun c a a' => by
      simp only [dartBead]
      generalize PD.isOver _ (c, a) = s
      generalize PD.isOver _ (c, a') = s'
      generalize decide (a = 2 ∨ a = 3) = p
      generalize decide (a' = 2 ∨ a' = 3) = p'
      cases s <;> cases s' <;> cases p <;> cases p' <;> simp [beadPairSign, legSign]
    simp only [h₃] at h₁
    have h₄ : (bottomBeads w n).getD i [] = (bottomPath w i).flatMap (beadAt w) := by
      simp [bottomBeads]
    rw [hlink, bottomLinkingMatrix, h₄, h₁, ← h₂]
    simp only [List.sum_map_add]
    rw [sum_map_sum_map_comm _ _ fun b b' => legSign b' b, ← two_mul]
    exact (Int.mul_ediv_cancel_left _ two_ne_zero).symm
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
      Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, hiso'.linkingNumber_eq,
      Knot.Link.linkingNumber_symm, ← hm.sum_sign_over_eq hD' hij.symm, legCount,
      hplace legSign hleg₁ hleg₂ hleg₃, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dartBead, PD.isOver_eq]
    exact sum_legSign i j _ _ (fun a => o.out (c, a)) (fun a => comp (c, a)) (o.out_opp (c, 0))
      (o.out_opp (c, 1)) (hm.1 (c, 0)).1 (hm.1 (c, 1)).1

section Slots

variable {w : List (List Elementary)} {n : ℕ}

/-- The beads of a bottom tangle, strand by strand. -/
private theorem bottomBeads_eq_ofFn (w : List (List Elementary)) (n : ℕ) :
    bottomBeads w n = List.ofFn fun i : Fin n => (bottomPath w i).flatMap (beadAt w) := by
  rw [bottomBeads, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
  rfl

/-- The beads of a bottom tangle with `n` components lie on `n` strands. -/
theorem lt_of_mem_beadSlots {s : ℕ × Bead} (hs : s ∈ Hopf.beadSlots (bottomBeads w n)) :
    s.1 < n := by
  rw [bottomBeads_eq_ofFn, Published3.Links.BeadDecoration.beadSlots_ofFn, List.mem_flatten] at hs
  obtain ⟨l, hl, hs⟩ := hs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
  exact i.isLt

/-- Every crossing of a bottom tangle has one second leg. -/
theorem countP_isLeg_of_mem_beadSlots (hw : IsBottomTangle w n) {i : ℕ} {c : ℕ × ℕ}
    {s inv a : Bool} (hb : (i, Sum.inl (c, s, inv, a)) ∈ Hopf.beadSlots (bottomBeads w n)) :
    (Hopf.beadSlots (bottomBeads w n)).countP (Published3.Links.BeadProduct.isLeg c true) = 1 := by
  rw [← Hopf.tangleBeads_eq_bottomBeads hw] at hb ⊢
  have h : Hopf.tangleBeads w n = List.ofFn fun i : Fin n => Published3.Links.BeadDecoration.code w
      (orbit w (w.length - 1, false, 2 * i.val + 1)) := by
    rw [Hopf.tangleBeads, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
    rfl
  rw [h] at hb ⊢
  exact ((Published3.Links.BeadDecoration.countP_isLeg_of_isBottomTangle hw
    (List.mem_append_right _ hb)).2 true).2

/-- The product over pairs of slots, strand by strand. -/
private theorem prod_beadSlots {M : Type*} [CommMonoid M] (c : Fin n → List Bead)
    (F : ℕ × Bead → M) :
    ((Hopf.beadSlots (List.ofFn c)).map F).prod = ∏ i, ((c i).map fun b => F (i, b)).prod := by
  rw [Published3.Links.BeadDecoration.beadSlots_ofFn, List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  simp [Function.comp_def]

/-- Products over lists and over a finite set may be exchanged. -/
private theorem prod_map_prod {M α ι : Type*} [CommMonoid M] [Fintype ι] (l : List α)
    (F : α → ι → M) : (l.map fun b => ∏ j, F b j).prod = ∏ j, (l.map fun b => F b j).prod := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, Finset.prod_mul_distrib]

/-- A product of powers of one unit. -/
private theorem prod_map_zpow {G α : Type*} [CommGroup G] (u : G) (l : List α) (f : α → ℤ) :
    (l.map fun b => u ^ f b).prod = u ^ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, zpow_add]

/-- **Numbers at the crossings.** The product over all crossings of the numbers `u i j`, for a
strand `i` that passes under a strand `j`, to the power of the sign is the product of the `u i j` to
the power of the linking numbers and framings. -/
theorem prod_zpow_legSign {M : Type*} [CommGroup M]
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n K) (u : ℕ → ℕ → M) :
    ((Hopf.beadSlots (bottomBeads w n)).map fun s => ((Hopf.beadSlots (bottomBeads w n)).map
        fun t => u s.1 t.1 ^ legSign s.2 t.2).prod).prod =
      ∏ i : Fin n, ∏ j : Fin n, u i j ^ K.toLink.linkingMatrix K.framing i j := by
  rw [bottomBeads_eq_ofFn, prod_beadSlots]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [prod_beadSlots, prod_map_prod, prod_map_zpow]
  exact Finset.prod_congr rfl fun j _ => congrArg (u i j ^ ·) (legCount_eq_linkingMatrix hw i j)

end Slots

end ComplementaryLemmas.QuantumLink
