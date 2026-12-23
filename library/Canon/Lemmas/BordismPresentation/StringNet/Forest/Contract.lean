import Canon.Lemmas.BordismPresentation.StringNet.Forest.Keyed

/-!
# Joining two neighbouring legs of a keyed picture

Evaluating two neighbouring legs with opposite letters and different keys gives a picture again:
the two components are joined, and the keys are renamed by a map which identifies the two keys
alone.

## Main results

* `LetterPairing.IsForest.contract`: the first two legs are joined.
* `LetterPairing.IsForest.contractAt`: two neighbouring legs are joined.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z}

namespace LetterPairing

variable {P : LetterPairing o flip}

/-- A map of keys that identifies the keys `kx` and `ky` and no others. -/
structure Joins (σ : κ → κ) (s : Set κ) (kx ky : κ) : Prop where
  ne : kx ≠ ky
  eq : σ kx = σ ky
  eq_or : ∀ i ∈ s, ∀ j ∈ s, σ i = σ j → i = j ∨ (i = kx ∨ i = ky) ∧ (j = kx ∨ j = ky)

/-- A joining map is injective away from one of the joined keys. -/
theorem Joins.injOn {σ : κ → κ} {s t : Set κ} {kx ky k' : κ} (hj : Joins σ s kx ky) (ht : t ⊆ s)
    (hk : k' = kx ∨ k' = ky) (hkt : k' ∉ t) : Set.InjOn σ t := by
  intro i hi j hj' e
  rcases hj.eq_or i (ht hi) j (ht hj') e with rfl | ⟨h1, h2⟩
  · rfl
  · have := hj.ne
    rcases hk with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | rfl | exact absurd hi hkt | exact absurd hj' hkt

namespace IsForest

variable {nl : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}

/-- The first two legs, of different components, are joined. -/
theorem contract (hP : P.IsCyclic) :
    ∀ (n : ℕ) {l M : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L} {b : ι}
      {kx ky : κ} {σ : κ → κ},
      l.length ≤ n → P.IsForest nl f l L c → l = (b, kx) :: (flip b, ky) :: M →
      (∀ x ∈ nl, σ x.2 = x.2) → Joins σ {k | k ∈ l.map Prod.snd} kx ky →
      ∀ (e : L = [] ++ ([b, flip b] ++ M.map Prod.fst))
        (e' : M.map Prod.fst = [] ++ ([] ++ M.map Prod.fst)),
      P.IsForest nl f (M.map fun x => (x.1, σ x.2)) (M.map Prod.fst)
        (c ≫ inWord [] (M.map Prod.fst) e e' (P.counit b)) := by
  intro n
  induction n with
  | zero =>
    intro l M L c b kx ky σ hlen _ hl
    simp [hl] at hlen
  | succ n ih =>
    intro l M L c b kx ky σ hlen hF hl hfix hj e e'
    rcases hF.exists_turn hP with ⟨U, V, hnl, hl', -⟩ |
      ⟨a', k', M', L₀, L₁, c₀, U, V, hc₀, hk, hM, hl', q, q', g, g', rfl⟩
    · have hmem : ∀ z ∈ l, σ z.2 = z.2 := fun z hz => hfix z (by
        subst hnl hl'
        exact (List.perm_append_comm).mem_iff.1 hz)
      have hx := hmem (b, kx) (by simp [hl])
      have hy := hmem (flip b, ky) (by simp [hl])
      exact absurd (hx.symm.trans (hj.eq.trans hy)) hj.ne
    · obtain rfl := hc₀.letters_eq
      rcases U with _ | ⟨x, _ | ⟨y, U⟩⟩
      · obtain rfl : V = (flip a', k') :: (a', k') :: M' := hM.symm
        rw [hl, List.append_nil] at hl'
        simp only [List.cons.injEq, Prod.mk.injEq] at hl'
        exact absurd (hl'.1.2.trans hl'.2.1.2.symm) hj.ne
      · -- the first leg is an end of the front strand, which goes round
        simp only [List.singleton_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        rcases M' with _ | ⟨m, M'⟩
        · rw [hl] at hl'
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl'
          exact absurd (hl'.1.2.trans hl'.2.1.2.symm) hj.ne
        · rw [hl] at hl'
          simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hl'
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl'
          have hc₁ : P.IsForest nl f (M' ++ [(flip b, ky)]) _
              (P.turn [flip b] (M'.map Prod.fst) rfl rfl c₀) :=
            hc₀.turn (U := [(flip b, ky)]) (V := M') rfl rfl
          have hinj : Set.InjOn σ {i | i ∈ (M' ++ [(flip b, ky)]).map Prod.snd} := by
            refine hj.injOn (fun i hi => ?_) (.inl rfl) (fun hi => hk ?_)
            · simp only [hl, List.map_cons, List.map_append, List.mem_append, List.mem_cons,
                List.map_nil, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hi ⊢
              tauto
            · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
                List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hi ⊢
              tauto
          refine (hc₁.mapKey σ hfix hinj).congr (by simp [hj.eq]) (by simp) ?_
          rw [turn_castIso (h'' := by simp)]
          simp only [List.map_cons, List.map_nil]
          refine Eq.trans ?_ (P.turn_comp (U := [flip b])
            (V := b :: flip b :: M'.map Prod.fst) (V' := M'.map Prod.fst)
            (T := []) (A := [flip b]) (B := (M' ++ [(flip b, kx)]).map Prod.fst)
            (W := M'.map Prod.fst) (Y := [b, flip b]) (Y' := [])
            (M := [flip b] ++ M'.map Prod.fst) (k' := by simp) g g' rfl (by simp)
            (by simpa using q') (by simp) e e' (by simp) (by simp) (by simp) _ (P.counit b))
          rw [Category.assoc]
          congr 1
          refine (Category.comp_id c₀).symm.trans (congrArg (c₀ ≫ ·) ?_)
          refine Eq.symm ((inWord_lift [] (M'.map Prod.fst) (P.zag b) (by simp) (by simp) (by simp)
            (by simp) q q' _ _).trans ?_)
          simp
      · simp only [List.cons_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl, rfl⟩ := hM
        have h₀ : (U ++ V).map Prod.fst = U.map Prod.fst ++ V.map Prod.fst := List.map_append
        have h₂ : L = V.map Prod.fst ++ ([flip a', a'] ++ U.map Prod.fst) := by simpa using g'
        have hc := turn_unit_front hP a' (L := (V ++ U).map Prod.fst) q q' h₀
          (by simpa using g) h₂ List.map_append (by simp) h₂ c₀
        have hc' : P.IsForest nl f (V ++ U) ((V ++ U).map Prod.fst) _ :=
          hc₀.turn h₀ List.map_append
        simp only [List.map_cons] at hc ⊢
        erw [hc]
        rcases V with _ | ⟨x, _ | ⟨y, V⟩⟩
        · rw [hl, List.nil_append] at hl'
          simp only [List.cons.injEq, Prod.mk.injEq] at hl'
          exact absurd (hl'.1.2.trans hl'.2.1.2.symm) hj.ne
        · -- the second leg is an end of the front strand
          rw [hl] at hl'
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl'
          obtain ⟨rfl, ⟨hb, rfl⟩, rfl⟩ := hl'
          obtain rfl : b = a' := by
            have := congrArg flip hb
            rwa [P.flip_flip, P.flip_flip] at this
          have hinj : Set.InjOn σ {i | i ∈ ([(b, kx)] ++ U).map Prod.snd} := by
            refine hj.injOn (fun i hi => ?_) (.inr rfl) (fun hi => hk ?_)
            · simp only [hl, List.map_cons, List.map_append, List.mem_append, List.mem_cons,
                List.map_nil, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hi ⊢
              tauto
            · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
                List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hi ⊢
              tauto
          refine (hc'.mapKey σ hfix hinj).congr (by simp [hj.eq]) (by simp) ?_
          rw [Category.assoc]
          congr 1
          refine Eq.symm ((inWord_lift [] (U.map Prod.fst) (P.zig b) (by simp) (by simp) (by simp)
            (by simp) _ _ _ _).trans ?_)
          simp
        · rw [hl] at hl'
          simp only [List.cons_append, List.cons.injEq] at hl'
          obtain ⟨rfl, rfl, rfl⟩ := hl'
          have hkx : ∀ i ∈ ((b, kx) :: (flip b, ky) :: (V ++ U)).map Prod.snd, i ≠ k' := by
            rintro i hi rfl
            refine hk ?_
            simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hi ⊢
            tauto
          have h1 := ih (l := (b, kx) :: (flip b, ky) :: (V ++ U)) (M := V ++ U)
            (L := ((b, kx) :: (flip b, ky) :: V ++ U).map Prod.fst) (b := b) (kx := kx) (ky := ky)
            (σ := σ) (by simp [hl] at hlen ⊢; omega) hc' rfl hfix
            ⟨hj.ne, hj.eq, fun i hi j hj' => hj.eq_or i (by simp [hl] at hi ⊢; tauto) j
              (by simp [hl] at hj' ⊢; tauto)⟩ (by simp) (by simp)
          have hk' : σ k' ∉ (((V.map fun x => (x.1, σ x.2))) ++ U.map fun x => (x.1, σ x.2)).map
              Prod.snd := by
            intro hmem
            simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
              Function.comp] at hmem
            obtain ⟨i, hi, hiσ⟩ : ∃ i ∈ (V ++ U).map Prod.snd, σ i = σ k' := by
              rcases hmem with ⟨z, hz, hze⟩ | ⟨z, hz, hze⟩
              · exact ⟨z.2, List.mem_map_of_mem (List.mem_append_left _ hz), hze⟩
              · exact ⟨z.2, List.mem_map_of_mem (List.mem_append_right _ hz), hze⟩
            have hik : i ≠ k' := hkx i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
            rcases hj.eq_or i (by simp [hl] at hi ⊢; tauto) k' (by simp [hl]) hiσ with h |
                ⟨-, h | h⟩
            · exact hik h
            · exact hkx kx (by simp) h.symm
            · exact hkx ky (by simp) h.symm
          rw [List.map_append] at h1
          refine (h1.pairAt hP a' (k := σ k') hk'
            (L' := (V ++ (flip a', k') :: (a', k') :: U).map Prod.fst)
            (by simp [Function.comp_def]) (by simp [Function.comp_def])).congr
              (by simp) rfl ?_
          simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
          congr 1
          rw [inWord_swap (M := V.map Prod.fst) (eU := by simp) (eW := by simp)]
          refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
            (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [Function.comp_def, h₂]

/-- Two neighbouring legs of different components are joined. -/
theorem contractAt (hP : P.IsCyclic) {U W : List (ι × κ)} {L L' : List ι}
    {c : listObj o [] ⟶ listObj o L} {b : ι} {kx ky : κ} {σ : κ → κ}
    (hF : P.IsForest nl f (U ++ (b, kx) :: (flip b, ky) :: W) L c) (hfix : ∀ x ∈ nl, σ x.2 = x.2)
    (hj : Joins σ {k | k ∈ (U ++ (b, kx) :: (flip b, ky) :: W).map Prod.snd} kx ky)
    (h : L = U.map Prod.fst ++ ([b, flip b] ++ W.map Prod.fst))
    (h' : L' = U.map Prod.fst ++ ([] ++ W.map Prod.fst)) :
    P.IsForest nl f ((U ++ W).map fun x => (x.1, σ x.2)) L'
      (c ≫ inWord (U.map Prod.fst) (W.map Prod.fst) h h' (P.counit b)) := by
  have h1 : P.IsForest nl f (((b, kx) :: (flip b, ky) :: W) ++ U)
      (b :: flip b :: (W ++ U).map Prod.fst) _ :=
    hF.turn (U := U) (V := (b, kx) :: (flip b, ky) :: W) (by simpa using h) (by simp)
  have h2 := h1.contract hP (M := W ++ U) (b := b) (kx := kx) (ky := ky) (σ := σ) _ le_rfl
    (by simp) hfix
    ⟨hj.ne, hj.eq, fun i hi j hj' => hj.eq_or i (by simp at hi ⊢; tauto) j
      (by simp at hj' ⊢; tauto)⟩ rfl rfl
  rw [List.map_append] at h2
  have h3 := h2.turn (U := W.map fun x => (x.1, σ x.2)) (V := U.map fun x => (x.1, σ x.2))
    (L' := L') (by simp [Function.comp_def]) (by simpa [Function.comp_def] using h')
  refine h3.congr (by simp) rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, List.map_map, Function.comp_def]
  rw [← P.turn_comp (U := U.map Prod.fst) (V' := W.map Prod.fst) (A := U.map Prod.fst) (T := [])
      (W := W.map Prod.fst) (B := (W ++ U).map Prod.fst) (Y := [b, flip b]) (Y' := [])
      (M := L') (k := h) (k' := h') (l := by simp) (e := by simpa using h') (e' := by simp)
      (eA := by simp) (eB := by simp) (lV := by simp) (lV' := by simp) (l' := rfl)]
  exact hP _ _ _ _ _

end IsForest

end LetterPairing

end BordismPresentation.StringNets
