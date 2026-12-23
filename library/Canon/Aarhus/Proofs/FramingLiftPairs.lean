/-
Chord diagrams on strands and the chord diagrams of their closures.
-/
import Canon.Aarhus.Proofs.ForestClosureChords
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet

/-!
# Chord diagrams on strands paired with their closures

Closing every strand of a chord diagram on strands to a circle of its own gives a chord diagram
on circles.  The pairs formed in this way span a subspace of the product of the space of Jacobi
diagrams on the strands and the space of chord diagrams on the circles.  The map `j_n` takes on
the first entry of such a pair the value of `ι_n` on the second, and the subspace is preserved by
stacking, by the connected sum with the chord diagrams on a circle, and by deframing.

## Main definitions and results

* `Aarhus.closurePairs m`: the subspace of these pairs.
* `Aarhus.jMap_of_mem_closurePairs`: the map `j_n` and the map `ι_n` on a pair.
* `Aarhus.connSum_mem_closurePairs`: connected sums preserve the pairs.
* `Aarhus.exists_mul_mem_closurePairs`: the stacking product of two pairs has a closure.
* `Aarhus.deframe_mem_closurePairs`: deframing preserves the pairs.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram

namespace Aarhus

variable {m : ℕ}

/-- A naming of the legs of a diagram without trivalent vertices gives two different legs the
same name exactly when they are the two ends of one chord. -/
def IsChordNaming (D : TangleDiagram (Fin m)) (c : D.L → ℕ) : Prop :=
  ∀ l l', l ≠ l' → (c l = c l' ↔ D.graph.pair (Sum.inr l) = Sum.inr l')

/-- The subspace spanned by the pairs of a chord diagram on `m` strands and the chord diagram on
`m` circles with the same Gauss code. -/
def closurePairs (m : ℕ) :
    Submodule ℂ (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) × ChordDiagram.Space ℂ m) :=
  Submodule.span ℂ {p | ∃ (D : TangleDiagram (Fin m)) (c : D.L → ℕ),
    IsEmpty D.V ∧ IsChordNaming D c ∧
      p = (TangleSpace.of ℂ _ D, ChordDiagram.Space.ofWords ℂ fun i => (D.legs i).map c)}

theorem of_mem_closurePairs (D : TangleDiagram (Fin m)) [hV : IsEmpty D.V] (c : D.L → ℕ)
    (hc : IsChordNaming D c) :
    (TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) D,
      ChordDiagram.Space.ofWords ℂ fun i => (D.legs i).map c) ∈ closurePairs m :=
  Submodule.subset_span ⟨D, c, hV, hc, rfl⟩

/-- A property that respects linear combinations holds on all pairs once it holds on the pairs
of diagrams. -/
theorem closurePairs_induction
    {P : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) → ChordDiagram.Space ℂ m → Prop}
    (h0 : P 0 0) (hadd : ∀ x X y Y, P x X → P y Y → P (x + y) (X + Y))
    (hsmul : ∀ (a : ℂ) x X, P x X → P (a • x) (a • X))
    (hof : ∀ (D : TangleDiagram (Fin m)) (_ : IsEmpty D.V) (c : D.L → ℕ), IsChordNaming D c →
      P (TangleSpace.of ℂ _ D) (ChordDiagram.Space.ofWords ℂ fun i => (D.legs i).map c))
    {x X} (h : (x, X) ∈ closurePairs m) : P x X := by
  suffices ∀ p ∈ closurePairs m, P p.1 p.2 from this _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨D, c, hV, hc, rfl⟩ := hp
    exact hof D hV c hc
  | zero => exact h0
  | add p q _ _ hp hq => exact hadd _ _ _ _ hp hq
  | smul a p _ hp => exact hsmul a _ _ hp

/-- The words of a diagram of chords form a Gauss code. -/
theorem isCode_map_legs (D : TangleDiagram (Fin m)) [IsEmpty D.V] {c : D.L → ℕ}
    (hc : IsChordNaming D c) : ChordDiagram.IsCode fun i => (D.legs i).map c := by
  classical
  intro i a ha
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨l', hl'⟩ : ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  have hne : l' ≠ l := fun h => D.graph.pair_ne (Sum.inr l) (by rw [hl', h])
  have hfib : (Finset.univ.filter fun x : D.L => c x = c l) = {l, l'} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxl : x = l
      · exact Or.inl hxl
      · refine Or.inr ?_
        have h := (hc l x (Ne.symm hxl)).1 hx.symm
        rw [hl'] at h
        exact (Sum.inr_injective h).symm
    · rintro (rfl | rfl)
      · rfl
      · exact ((hc l x hne.symm).2 hl').symm
  have hcount : ∀ i', ((D.legs i').map c).count (c l)
      = ((Finset.univ.filter fun x : D.L => c x = c l).filter fun x => x ∈ D.legs i').card := by
    intro i'
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((D.legs_nodup i').filter _)]
    congr 1
    ext x
    simp [and_comm]
  simp only [hcount]
  rw [← Finset.card_biUnion, show ((Finset.univ : Finset (Fin m)).biUnion fun i' =>
      (Finset.univ.filter fun x : D.L => c x = c l).filter fun x => x ∈ D.legs i')
        = Finset.univ.filter fun x : D.L => c x = c l by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => (D.legs_cover x).imp fun _ hi => ⟨h, hi⟩⟩,
    hfib, Finset.card_pair hne.symm]
  intro i' _ j' _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  exact D.legs_disjoint i' j' hij (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2

/-- **The map `j_n` of a pair**: it takes on the chord diagram on the strands the value of the map
`ι_n` on the chord diagram of the closure. -/
theorem jMap_of_mem_closurePairs (δ : ℂ) (n : ℕ) {x X} (h : (x, X) ∈ closurePairs m) :
    LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl) x
      = LMO.iota.withLoop ℂ δ n m X := by
  refine closurePairs_induction (P := fun x X =>
    LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) δ n (fun _ => Or.inl rfl) x
      = LMO.iota.withLoop ℂ δ n m X) ?_ ?_ ?_ ?_ h
  · rw [map_zero, map_zero]
  · intro x X y Y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x X hx
    rw [map_smul, map_smul, hx]
  · intro D hV c hc
    rw [LMO.jMap_of, ChordDiagram.Space.ofWords_of_isCode ℂ (isCode_map_legs D hc),
      LMO.jValue_eq_withLoop δ n D c hc]

/-- A naming of the chords of two diagrams gives one of the chords of their union, with odd names
for the first and even names for the second. -/
theorem naming_sum {V W L M : Type} (G : Diagram V L) (H : Diagram W M) {c : L → ℕ} {d : M → ℕ}
    (hc : ∀ l l', l ≠ l' → (c l = c l' ↔ G.pair (Sum.inr l) = Sum.inr l'))
    (hd : ∀ l l', l ≠ l' → (d l = d l' ↔ H.pair (Sum.inr l) = Sum.inr l'))
    (x y : L ⊕ M) (hxy : x ≠ y) :
    (Sum.elim (fun l => 2 * c l + 1) (fun l => 2 * d l) x
        = Sum.elim (fun l => 2 * c l + 1) (fun l => 2 * d l) y) ↔
      (G.sum H).pair (Sum.inr x) = Sum.inr y := by
  have hl : ∀ a, (G.sum H).pair (Sum.inr (Sum.inl a))
      = Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a))) :=
    fun a => Diagram.sum_pair_inl G H (Sum.inr a)
  have hr : ∀ a, (G.sum H).pair (Sum.inr (Sum.inr a))
      = Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr a))) :=
    fun a => Diagram.sum_pair_inr G H (Sum.inr a)
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [hl, hr, Sum.elim_inl, Sum.elim_inr]
  · rw [show 2 * c a + 1 = 2 * c b + 1 ↔ c a = c b by omega, hc a b fun h => hxy (congrArg _ h)]
    rcases G.pair (Sum.inr a) with ⟨v, s⟩ | l <;> simp [Diagram.sumEquiv]
  · refine iff_of_false (by omega) ?_
    rcases G.pair (Sum.inr a) with ⟨v, s⟩ | l <;> simp [Diagram.sumEquiv]
  · refine iff_of_false (by omega) ?_
    rcases H.pair (Sum.inr a) with ⟨v, s⟩ | l <;> simp [Diagram.sumEquiv]
  · rw [show 2 * d a = 2 * d b ↔ d a = d b by omega, hd a b fun h => hxy (congrArg _ h)]
    rcases H.pair (Sum.inr a) with ⟨v, s⟩ | l <;> simp [Diagram.sumEquiv]

/-- The stacking product of two pairs is again the first entry of a pair. -/
theorem exists_mul_mem_closurePairs {x X y Y} (hx : (x, X) ∈ closurePairs m)
    (hy : (y, Y) ∈ closurePairs m) : ∃ Z, (x * y, Z) ∈ closurePairs m := by
  refine closurePairs_induction (P := fun x _ => ∃ Z, (x * y, Z) ∈ closurePairs m) ?_ ?_ ?_ ?_ hx
  · exact ⟨0, by simp only [zero_mul]; exact (closurePairs m).zero_mem⟩
  · rintro x₁ _ x₂ _ ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩
    exact ⟨Z₁ + Z₂, by rw [add_mul, ← Prod.mk_add_mk]; exact add_mem h₁ h₂⟩
  · rintro a x₁ _ ⟨Z, h⟩
    exact ⟨a • Z, by rw [smul_mul_assoc, ← Prod.smul_mk]; exact Submodule.smul_mem _ a h⟩
  intro D hV c hc
  refine closurePairs_induction
    (P := fun y _ => ∃ Z, (TangleSpace.of ℂ _ D * y, Z) ∈ closurePairs m) ?_ ?_ ?_ ?_ hy
  · exact ⟨0, by simp only [mul_zero]; exact (closurePairs m).zero_mem⟩
  · rintro x₁ _ x₂ _ ⟨Z₁, h₁⟩ ⟨Z₂, h₂⟩
    exact ⟨Z₁ + Z₂, by rw [mul_add, ← Prod.mk_add_mk]; exact add_mem h₁ h₂⟩
  · rintro a x₁ _ ⟨Z, h⟩
    exact ⟨a • Z, by rw [mul_smul_comm, ← Prod.smul_mk]; exact Submodule.smul_mem _ a h⟩
  intro E hW d hd
  have : IsEmpty (D.stack E).V := inferInstanceAs (IsEmpty (D.V ⊕ E.V))
  refine ⟨ChordDiagram.Space.ofWords ℂ fun i =>
    ((D.stack E).legs i).map (Sum.elim (fun l => 2 * c l + 1) fun l => 2 * d l), ?_⟩
  rw [TangleSpace.of_mul_of_eq_of_stack]
  exact of_mem_closurePairs (D.stack E) _ fun l l' h => naming_sum D.graph E.graph hc hd l l' h

/-- **Connected sums**: joining a chord diagram on a circle to a strand and to the circle of its
closure carries pairs to pairs. -/
theorem connSum_mem_closurePairs (i : Fin m) (a : ChordDiagram.Space ℂ 1) {x X}
    (h : (x, X) ∈ closurePairs m) :
    (TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) (ofChordSpace ℂ a) x,
      ChordDiagram.Space.connectedSum i a X) ∈ closurePairs m := by
  set φ := ((TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)).flip x
    |>.comp (ofChordSpace ℂ)).prod ((ChordDiagram.Space.connectedSum i).flip X)
  suffices hφ : (closurePairs m).mkQ.comp φ = 0 from
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hφ a)
  refine ChordDiagram.Space.hom_ext fun A => (Submodule.Quotient.mk_eq_zero _).2 ?_
  obtain ⟨u, hu, rfl⟩ := A.exists_mk
  refine closurePairs_induction (P := fun x X =>
    (TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
        (ofChordSpace ℂ (ChordDiagram.Space.of ℂ (ChordDiagram.OnCircles.mk u hu))) x,
      ChordDiagram.Space.connectedSum i (ChordDiagram.Space.of ℂ (ChordDiagram.OnCircles.mk u hu)) X)
        ∈ closurePairs m) ?_ ?_ ?_ ?_ h
  · simp only [map_zero]
    exact (closurePairs m).zero_mem
  · intro x X y Y hx hy
    simp only [map_add, ← Prod.mk_add_mk]
    exact add_mem hx hy
  · intro r x X hx
    simp only [map_smul, ← Prod.smul_mk]
    exact Submodule.smul_mem _ r hx
  intro E hW d hd
  have hw := isCode_map_legs E hd
  rw [ofChordSpace_of_mk, TangleSpace.connSum_of_of,
    ChordDiagram.Space.ofWords_of_isCode ℂ hw, ChordDiagram.Space.connectedSum_of_mk i hu hw]
  have hu2 := count_eq_two_of_isCode hu
  have hf : ∀ l l' : Fin (u 0).length, l ≠ l' → ((u 0).get l = (u 0).get l' ↔
      (chordTangle (u 0) hu2).graph.pair (Sum.inr l) = Sum.inr l') := by
    intro l l' hne
    change _ ↔ chordFun (u 0) (Sum.inr l) = Sum.inr l'
    rw [show chordFun (u 0) (Sum.inr l) = Sum.inr (chordPartner (u 0) l) from rfl,
      Sum.inr.injEq, chordPartner_spec hu2]
    exact ⟨fun e => ⟨hne.symm, e.symm⟩, fun e => e.2.symm⟩
  set U := unionAt i (chordTangle (u 0) hu2) E
  have : IsEmpty U.V := inferInstanceAs (IsEmpty (Fin 0 ⊕ E.V))
  convert of_mem_closurePairs U
    (Sum.elim (fun l => 2 * (u 0).get l + 1) fun l => 2 * d l)
    (fun l l' h => naming_sum (chordTangle (u 0) hu2).graph E.graph hf hd l l' h) using 3
  funext t
  change ChordDiagram.prependAt (fun c => ((E.legs c).map d).map fun a => 2 * a) i
      ((u 0).map fun a => 2 * a + 1) t
    = ((if t = i then ((chordTangle (u 0) hu2).legs ()).map Sum.inl else [])
        ++ (E.legs t).map Sum.inr).map _
  rw [List.map_append, List.map_map]
  by_cases ht : t = i
  · subst ht
    rw [ChordDiagram.prependAt_self, if_pos rfl, List.map_map, List.map_map]
    congr 1
    change _ = (List.finRange (u 0).length).map _
    conv_lhs => rw [← List.map_get_finRange (u 0), List.map_map]
    rfl
  · rw [ChordDiagram.prependAt, Function.update_of_ne ht, if_neg ht, List.map_nil,
      List.nil_append, List.map_map]
    rfl

end Aarhus

/-! ### Deframing -/

namespace ChordDiagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-- Blocks of two equal letters next to each other may be put in another order. -/
theorem Space.ofWords_update_blocks_perm (v : Fin k → List ℕ) (c : Fin k) {F F' : List ℕ}
    (h : F.Perm F') (hF : F.Nodup) (P Q : List ℕ) :
    Space.ofWords R (Function.update v c (P ++ (F.flatMap fun a => [a, a]) ++ Q))
      = Space.ofWords R (Function.update v c (P ++ (F'.flatMap fun a => [a, a]) ++ Q)) := by
  induction h generalizing P with
  | nil => rfl
  | cons a _ ih =>
    have := ih (List.nodup_cons.1 hF).2 (P ++ [a, a])
    simpa [List.flatMap_cons, List.append_assoc] using this
  | swap a b l =>
    have := Space.ofWords_update_swap R v c P [b, b] [a, a] ((l.flatMap fun a => [a, a]) ++ Q)
      (by simp)
    simpa [List.flatMap_cons, List.append_assoc] using this
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hF P).trans (ih₂ (h₁.nodup_iff.1 hF) P)

/-- The chords made isolated may be moved to the start of their circle. -/
theorem Space.exists_ofWords_update_isolateAux (v : Fin k → List ℕ) (c : Fin k) (S : Finset ℕ) :
    ∀ (l : List ℕ) (seen : Finset ℕ), ∃ F : List ℕ, F.Nodup ∧
      (∀ a, a ∈ F ↔ a ∈ l ∧ a ∈ S ∧ a ∉ seen) ∧
      ∀ P : List ℕ, Space.ofWords R (Function.update v c (P ++ isolateAux S seen l))
        = Space.ofWords R
            (Function.update v c (P ++ (F.flatMap fun a => [a, a]) ++ l.filter (· ∉ S)))
  | [], seen => ⟨[], List.nodup_nil, by simp, fun P => by simp [isolateAux]⟩
  | x :: l, seen => by
    obtain ⟨F, hF, hmem, heq⟩ := Space.exists_ofWords_update_isolateAux v c S l (insert x seen)
    by_cases hxS : x ∈ S
    · by_cases hxs : x ∈ seen
      · refine ⟨F, hF, fun a => ?_, fun P => ?_⟩
        · rw [hmem, Finset.insert_eq_of_mem hxs, List.mem_cons]
          exact ⟨fun ⟨h, h'⟩ => ⟨Or.inr h, h'⟩, fun ⟨h, h'⟩ =>
            ⟨h.resolve_left fun e => h'.2 (e ▸ hxs), h'⟩⟩
        · rw [isolateAux_cons, if_pos hxS, if_pos hxs, List.nil_append, heq,
            List.filter_cons_of_neg (by simpa using hxS)]
      · refine ⟨x :: F, List.nodup_cons.2 ⟨fun h => ((hmem x).1 h).2.2 (Finset.mem_insert_self _ _),
          hF⟩, fun a => ?_, fun P => ?_⟩
        · rw [List.mem_cons, List.mem_cons, hmem, Finset.mem_insert]
          by_cases ha : a = x
          · subst ha
            simp [hxS, hxs]
          · simp [ha]
        · rw [isolateAux_cons, if_pos hxS, if_neg hxs, ← List.append_assoc, heq,
            List.filter_cons_of_neg (by simpa using hxS), List.flatMap_cons]
          simp [List.append_assoc]
    · refine ⟨F, hF, fun a => ?_, fun P => ?_⟩
      · rw [hmem, List.mem_cons, Finset.mem_insert]
        by_cases ha : a = x
        · subst ha
          simp [hxS]
        · simp [ha]
      · rw [isolateAux_cons, if_neg hxS, ← List.append_assoc, heq,
          List.filter_cons_of_pos (by simpa using hxS)]
        have := Space.ofWords_update_swap R v c P [x] (F.flatMap fun a => [a, a])
          (l.filter (· ∉ S)) fun a ha => by
            obtain ⟨b, hb, hab⟩ := List.mem_flatMap.1 ha
            obtain rfl : a = b := by simpa using hab
            rw [List.count_flatMap]
            have : ∀ b ∈ F, List.count a [b, b] = if b = a then 2 else 0 := fun b _ => by
              by_cases h : b = a <;> simp [h]
            rw [List.map_congr_left (f := List.count a ∘ fun a => [a, a])
              (g := fun b => if b = a then 2 else 0) this]
            clear this ha hab hmem heq
            induction F with
            | nil => simp at hb
            | cons y F ih =>
              obtain ⟨hy, hF'⟩ := List.nodup_cons.1 hF
              by_cases hya : y = a
              · subst hya
                rw [List.map_cons, List.sum_cons, if_pos rfl]
                have h0 : (F.map fun b => if b = y then 2 else 0).sum = 0 :=
                  List.sum_eq_zero fun z hz => by
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
                    exact if_neg fun (e : b = y) => hy (e ▸ hb)
                omega
              · rw [List.map_cons, List.sum_cons, if_neg hya, zero_add]
                exact ih hF' ((List.mem_cons.1 hb).resolve_left fun e => hya e.symm)
        simpa [List.append_assoc] using this

end ChordDiagram

namespace Aarhus

open Kontsevich.stringLinkIntegral

variable {m d : ℕ}

/-- The names of the chords of a chord diagram given by the lists of its feet. -/
def feetName (f : Fin d × Bool) : ℕ := f.1

theorem isChordNaming_feetName (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) :
    IsChordNaming (feetDiagram W hW) feetName := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ hne
  change (j : ℕ) = (j' : ℕ) ↔ (Sum.inr (j, !b) : HalfEdge (Fin 0) (Fin d × Bool)) = Sum.inr (j', b')
  constructor
  · intro h
    obtain rfl := Fin.val_injective h
    cases b <;> cases b' <;> first | rfl | exact absurd rfl hne
  · intro h
    exact congrArg (fun f : Fin d × Bool => (f.1 : ℕ)) (Sum.inr_injective h)

theorem ofFeet_mem_closurePairs {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    (ofFeet W, ChordDiagram.Space.ofWords ℂ fun i => (W i).map feetName) ∈ closurePairs m := by
  rw [ofFeet, dif_pos hW]
  have : IsEmpty (feetDiagram W hW).V := inferInstanceAs (IsEmpty (Fin 0))
  exact of_mem_closurePairs (feetDiagram W hW) feetName (isChordNaming_feetName W hW)

/-- Every diagram of chords is a chord diagram given by the lists of its feet, with the same
closure. -/
theorem exists_ofFeet_eq (D : TangleDiagram (Fin m)) [IsEmpty D.V] {c : D.L → ℕ}
    (hc : IsChordNaming D c) :
    ∃ (d : ℕ) (W : Fin m → List (Fin d × Bool)), IsFeetCode W ∧
      TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) D = ofFeet W ∧
      (ChordDiagram.Space.ofWords ℂ fun i => (D.legs i).map c)
        = ChordDiagram.Space.ofWords ℂ fun i => (W i).map feetName := by
  classical
  have hmate : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose p hp using hmate
  have hpp : ∀ l, p (p l) = l := fun l =>
    Sum.inr_injective (by rw [← hp, ← hp, D.graph.pair_pair])
  have hpne : ∀ l, p l ≠ l := fun l h => D.graph.pair_ne (Sum.inr l) (by rw [hp, h])
  set e := Fintype.equivFin D.L
  set R := {l : D.L // e l < e (p l)}
  set r := Fintype.equivFin R
  set g : Fin (Fintype.card R) × Bool → D.L :=
    fun f => if f.2 then p (r.symm f.1).1 else (r.symm f.1).1 with hg
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨j, b⟩ ⟨j', b'⟩ h
      have h1 := (r.symm j).2
      have h2 := (r.symm j').2
      cases b <;> cases b' <;> simp only [hg, if_true, if_false, Bool.false_eq_true] at h
      · obtain rfl : j = j' := r.symm.injective (Subtype.ext h)
        rfl
      · rw [h, hpp] at h1
        exact absurd h1 (lt_asymm h2)
      · rw [← h, hpp] at h2
        exact absurd h2 (lt_asymm h1)
      · obtain rfl : j = j' :=
          r.symm.injective (Subtype.ext (by rw [← hpp (r.symm j).1, h, hpp]))
        rfl
    · intro l
      rcases lt_trichotomy (e l) (e (p l)) with h | h | h
      · exact ⟨(r ⟨l, h⟩, false), by simp [hg]⟩
      · exact absurd (e.injective h).symm (hpne l)
      · exact ⟨(r ⟨p l, by rw [hpp]; exact h⟩, true), by simp [hg, hpp]⟩
  set G := Equiv.ofBijective g hbij
  have hGp : ∀ j b, p (g (j, b)) = g (j, !b) := fun j b => by cases b <;> simp [hg, hpp]
  set W : Fin m → List (Fin (Fintype.card R) × Bool) := fun i => (D.legs i).map G.symm
  have hW : IsFeetCode W := by
    refine ⟨fun i => (D.legs_nodup i).map G.symm.injective, fun i i' hii' x hx hx' => ?_,
      fun f => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hx'
      rw [G.symm.injective hab] at hb
      exact D.legs_disjoint i i' hii' ha hb
    · obtain ⟨i, hi⟩ := D.legs_cover (G f)
      exact ⟨i, List.mem_map.2 ⟨G f, hi, G.symm_apply_apply f⟩⟩
  refine ⟨_, W, hW, ?_, ?_⟩
  · rw [ofFeet, dif_pos hW]
    refine (TangleSpace.of_iso (Iso.of_pair (D := feetDiagram W hW) (E := D)
      (Equiv.equivOfIsEmpty (Fin 0) D.V) G ?_ fun i => SiteKind.SameLegs.of_eq _ ?_)).trans ?_
    · rintro (⟨v, -⟩ | ⟨j, b⟩)
      · exact v.elim0
      · change D.graph.pair (Sum.inr (g (j, b))) = Sum.inr (g (j, !b))
        rw [hp, hGp]
    · change D.legs i = ((D.legs i).map G.symm).map G
      rw [List.map_map]
      exact ((List.map_congr_left fun x _ => G.apply_symm_apply x).trans (List.map_id _)).symm
    · rfl
  · have hcg : ∀ f : Fin (Fintype.card R) × Bool, c (g f) = c (g (f.1, false)) := by
      rintro ⟨j, b⟩
      cases b
      · rfl
      · refine ((hc _ _ fun e => absurd (hbij.1 e) (by simp)).2 ?_).symm
        rw [hp, hGp]
        rfl
    rcases isEmpty_or_nonempty (Fin (Fintype.card R)) with hd | hd
    · have : IsEmpty D.L := G.symm.isEmpty
      have : ∀ i, D.legs i = [] := fun i =>
        List.eq_nil_iff_forall_not_mem.2 fun l => isEmptyElim l
      simp [W, this]
    refine Eq.trans (congrArg _ (funext fun i => ?_)) ((ChordDiagram.Space.ofWords_map_congr ℂ
      (fun i => (W i).map Prod.fst) (fun j => (j : ℕ)) (fun j => c (g (j, false))) ?_ ?_).trans
        (congrArg _ (funext fun i => ?_)))
    · simp only [W, List.map_map]
      refine List.map_congr_left fun l _ => ?_
      change c l = c (g ((G.symm l).1, false))
      rw [← hcg]
      exact congrArg c (G.apply_symm_apply l).symm
    · exact fun s t _ _ h => Fin.val_injective h
    · intro s t _ _ h
      by_contra hst
      have h' := (hc _ _ fun e => hst (Prod.mk.inj (hbij.1 e)).1).1 h
      rw [hp, Sum.inr.injEq, hGp] at h'
      exact absurd (Prod.mk.inj (hbij.1 h')).1 hst
    · simp only [List.map_map]
      rfl

open ChordDiagram in
/-- The closure of a chord diagram with some chords made isolated is the closure of the diagram
with these chords made isolated. -/
theorem ofWords_map_isolated {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {S : Finset (Fin d)} (hS : S ⊆ selfChords W) :
    (ChordDiagram.Space.ofWords ℂ fun i => (isolated W S i).map feetName)
      = ChordDiagram.Space.ofWords ℂ
          (isolate (fun i => (W i).map feetName) (S.image fun j : Fin d => (j : ℕ))) := by
  set T := S.image fun j : Fin d => (j : ℕ)
  have hT : ∀ j : Fin d, (j : ℕ) ∈ T ↔ j ∈ S := fun j => by
    simp [T, Fin.val_inj]
  refine eq_of_forall_update_eq (ChordDiagram.Space.ofWords ℂ)
    (fun l l' => ∃ i, l = isolateAux T ∅ ((W i).map feetName) ∧
      l' = (isolated W S i).map feetName) ?_ fun i => ⟨i, rfl, rfl⟩
  rintro v c _ _ ⟨i, rfl, rfl⟩
  obtain ⟨F, hF, hmem, heq⟩ :=
    ChordDiagram.Space.exists_ofWords_update_isolateAux ℂ v c T ((W i).map feetName) ∅
  set F₀ := ((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map feetName
  have hF₀ : F₀.Nodup := by
    refine List.Nodup.map_on (fun f hf g hg h => ?_) ((hW.1 i).filter _)
    have hf2 := (of_decide_eq_true (List.mem_filter.1 hf).2).2
    have hg2 := (of_decide_eq_true (List.mem_filter.1 hg).2).2
    exact Prod.ext (Fin.val_injective h) (hf2.trans hg2.symm)
  have hperm : F₀.Perm F := (List.perm_ext_iff_of_nodup hF₀ hF).2 fun a => by
    rw [hmem]
    constructor
    · intro ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact ⟨List.mem_map_of_mem (List.mem_filter.1 hf).1,
        (hT f.1).2 (of_decide_eq_true (List.mem_filter.1 hf).2).1, Finset.notMem_empty _⟩
    · rintro ⟨ha, haT, -⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      have hfS := (hT f.1).1 haT
      exact List.mem_map.2 ⟨(f.1, false), List.mem_filter.2
        ⟨mem_of_mem_selfChords hW (hS hfS) (b := f.2) hf false, decide_eq_true ⟨hfS, rfl⟩⟩, rfl⟩
  have hlist : (isolated W S i).map feetName
      = [] ++ (F₀.flatMap fun a => [a, a]) ++ ((W i).map feetName).filter (· ∉ T) := by
    rw [List.nil_append, isolated, List.map_append, List.flatMap_map, List.map_flatMap,
      List.filter_map]
    congr 2
    refine List.filter_congr fun f _ => ?_
    simp [feetName, hT]
  rw [hlist, ChordDiagram.Space.ofWords_update_blocks_perm ℂ v c hperm hF₀, ← heq,
    List.nil_append]

/-- The chords with both feet on one strand give the letters with both feet on one circle. -/
theorem selfLetters_map_feetName {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    ChordDiagram.selfLetters (fun i => (W i).map feetName)
      = (selfChords W).image fun j : Fin d => (j : ℕ) := by
  have hcount : ∀ i (j : Fin d), ((W i).map feetName).count (j : ℕ)
      = (if (j, false) ∈ W i then 1 else 0) + (if (j, true) ∈ W i then 1 else 0) := by
    intro i j
    suffices ∀ l : List (Fin d × Bool), l.Nodup → (l.map feetName).count (j : ℕ)
        = (if (j, false) ∈ l then 1 else 0) + (if (j, true) ∈ l then 1 else 0) from this _ (hW.1 i)
    intro l hnd
    induction l with
    | nil => simp
    | cons f l ih =>
      obtain ⟨hf, hl⟩ := List.nodup_cons.1 hnd
      rw [List.map_cons, List.count_cons, ih hl]
      obtain ⟨j', b⟩ := f
      by_cases hj : j' = j
      · subst hj
        cases b <;> simp [feetName, hf, add_comm]
      · simp [feetName, Fin.val_inj, hj, Ne.symm hj]
  ext a
  rw [ChordDiagram.mem_selfLetters, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨f, -, rfl⟩ := List.mem_map.1
      (List.count_pos_iff.1 (by omega : 0 < ((W i).map feetName).count a))
    change ((W i).map feetName).count (f.1 : ℕ) = 2 at hi
    rw [hcount] at hi
    refine ⟨f.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, ?_, ?_⟩, rfl⟩ <;>
      by_contra h <;> simp only [h, if_false] at hi <;> split_ifs at hi <;> omega
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, h1, h2⟩ := (Finset.mem_filter.1 hj).2
    exact ⟨i, by rw [hcount, if_pos h1, if_pos h2]⟩

open TangleSpace in
/-- **Deframing commutes with the closure**: the deframing of Jacobi diagrams on the strands and
that of chord diagrams on the circles carry pairs to pairs. -/
theorem deframe_mem_closurePairs {x X} (h : (x, X) ∈ closurePairs m) :
    (TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) x, ChordDiagram.deframe ℂ m X)
      ∈ closurePairs m := by
  refine closurePairs_induction (P := fun x X =>
    (TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) x, ChordDiagram.deframe ℂ m X)
      ∈ closurePairs m) ?_ ?_ ?_ ?_ h
  · simp only [map_zero]
    exact (closurePairs m).zero_mem
  · intro x X y Y hx hy
    simp only [map_add, ← Prod.mk_add_mk]
    exact add_mem hx hy
  · intro r x X hx
    simp only [map_smul, ← Prod.smul_mk]
    exact Submodule.smul_mem _ r hx
  intro D hV c hc
  obtain ⟨d, W, hW, e1, e2⟩ := exists_ofFeet_eq D hc
  have hcode : ChordDiagram.IsCode fun i => (W i).map feetName := by
    have : IsEmpty (feetDiagram W hW).V := inferInstanceAs (IsEmpty (Fin 0))
    exact isCode_map_legs (feetDiagram W hW) (isChordNaming_feetName W hW)
  have hinj : Function.Injective fun j : Fin d => (j : ℕ) := Fin.val_injective
  rw [e1, e2, deframe_ofFeet hW, deframed, ChordDiagram.Space.ofWords_of_isCode ℂ hcode,
    ChordDiagram.deframe_of, ChordDiagram.OnCircles.isolateSum_mk _ hcode,
    selfLetters_map_feetName hW, Finset.powerset_image,
    Finset.sum_image ((Finset.image_injective hinj).injOn), prod_mk_sum]
  refine Submodule.sum_mem _ fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [Finset.card_image_of_injective _ hinj, ← ofWords_map_isolated hW hS', ← Prod.smul_mk]
  exact Submodule.smul_mem _ _ (ofFeet_mem_closurePairs (isFeetCode_isolated hW hS'))

end Aarhus

end
