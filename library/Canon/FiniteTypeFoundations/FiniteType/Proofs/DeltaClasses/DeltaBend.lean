/-
Words between two sign words bent to words from the empty sign word.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaForms

/-!
# Bent words

Nested cups `v ++ bendSigns v` carry a word from `v` to `w` to a word from the empty sign word to
`w ++ bendSigns v`.  Nested caps bend it back, since the two nests cancel by zigzags; so bent words
that are equal as delta tangles come from words that differ by delta steps.  The nested cups have
the form with one name for each cup.

## Main results

* `FiniteTypeFoundations.DeltaTangle.hasForm_nested`.
* `FiniteTypeFoundations.eqvGen_deltaStep_of_bend_eq`.
-/

open TangleB Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations

/-- The signs of a word after it has been turned round. -/
def bendSigns (v : List Bool) : List Bool := (v.map not).reverse

/-- Nested cups from the empty word to `v ++ bendSigns v`. -/
def nestSlabs : List Bool → List (Slab RibbonCat.sig)
  | [] => []
  | s :: v => ⟨[], .cup s, []⟩ :: (nestSlabs v).map (Slab.addLeft [s] ∘ Slab.addRight [!s])

/-- Nested caps from `bendSigns v ++ v` to the empty word. -/
def unnestSlabs : List Bool → List (Slab RibbonCat.sig)
  | [] => []
  | s :: v => ⟨bendSigns v, .cap s, v⟩ :: unnestSlabs v

theorem isPath_nestSlabs : ∀ v, IsPath [] (nestSlabs v) (v ++ bendSigns v)
  | [] => rfl
  | s :: v => by
    refine ⟨rfl, ?_⟩
    simpa [Slab.tgt, Gen.cod, bendSigns, Slab.addLeft, Slab.addRight, List.append_assoc] using
      ((isPath_nestSlabs v).addRight [!s]).addLeft [s]

theorem isPath_unnestSlabs : ∀ v, IsPath (bendSigns v ++ v) (unnestSlabs v) []
  | [] => rfl
  | s :: v => ⟨by simp [Slab.src, Gen.dom, bendSigns],
    by simpa [Slab.tgt, Gen.cod] using isPath_unnestSlabs v⟩

/-- The nested cups cancel with the nested caps. -/
theorem steps_nest_unnest : ∀ v : List Bool,
    Steps ((nestSlabs v).map (Slab.addRight v) ++ (unnestSlabs v).map (Slab.addLeft v)) []
  | [] => .refl
  | s :: v => by
    let N := nestSlabs v
    let K := unnestSlabs v
    let A : Slab RibbonCat.sig := ⟨[], .cup s, s :: v⟩
    have e : (nestSlabs (s :: v)).map (Slab.addRight (s :: v)) ++
        (unnestSlabs (s :: v)).map (Slab.addLeft (s :: v)) =
        A :: ((N.map (Slab.addLeft [s])).map (Slab.addRight ((!s) :: s :: v)) ++
          [(⟨[], .cap s, v⟩ : Slab RibbonCat.sig)].map (Slab.addLeft (s :: (v ++ bendSigns v))) ++
          K.map (Slab.addLeft (s :: v))) := by
      simp [nestSlabs, unnestSlabs, N, K, A, List.map_map, Function.comp_def, Slab.addLeft,
        Slab.addRight, List.append_assoc]
    rw [e]
    have h1 := exchange_words (X := [s]) (Y := s :: (v ++ bendSigns v))
      (X' := (!s) :: s :: v) (Y' := v) (w := N.map (Slab.addLeft [s]))
      (w' := [(⟨[], .cap s, v⟩ : Slab RibbonCat.sig)])
      (by simpa using (isPath_nestSlabs v).addLeft [s])
      (by exact ⟨rfl, rfl⟩)
    have h2 : Steps [A, (⟨[s], .cap s, v⟩ : Slab RibbonCat.sig)] [] :=
      .single (by simpa [A] using Step.mk [] [] (Basic.zig (S := RibbonCat.sig) [] v s))
    have h3 : Steps ((N.map (Slab.addLeft [s])).map (Slab.addRight v) ++
        K.map (Slab.addLeft (s :: v))) [] := by
      have := (steps_nest_unnest v).map fun _ _ h => Step.addLeft [s] h
      have eN : (N.map (Slab.addRight v)).map (Slab.addLeft [s]) =
          (N.map (Slab.addLeft [s])).map (Slab.addRight v) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun _ _ => rfl
      have eK : (K.map (Slab.addLeft v)).map (Slab.addLeft [s]) =
          K.map (Slab.addLeft (s :: v)) := by
        rw [List.map_map]
        exact List.map_congr_left fun _ _ => rfl
      rw [List.map_append, eN, eK] at this
      exact this

    refine ((h1.append_right _).append_left [A]).trans ?_
    refine Relation.ReflTransGen.trans ?_ h3
    simpa [Slab.addLeft, List.append_assoc] using h2.append_right
      ((N.map (Slab.addLeft [s])).map (Slab.addRight v) ++ K.map (Slab.addLeft (s :: v)))

/-- A word from `v` to `w` bent to a word from the empty sign word. -/
def bend (v : List Bool) (W : List (Slab RibbonCat.sig)) : List (Slab RibbonCat.sig) :=
  nestSlabs v ++ W.map (Slab.addRight (bendSigns v))

/-- A word from the empty sign word bent back. -/
def unbend (v w : List Bool) (X : List (Slab RibbonCat.sig)) : List (Slab RibbonCat.sig) :=
  X.map (Slab.addRight v) ++ (unnestSlabs v).map (Slab.addLeft w)

variable {v w : List Bool}

theorem isPath_bend {W : List (Slab RibbonCat.sig)} (h : IsPath v W w) :
    IsPath [] (bend v W) (w ++ bendSigns v) :=
  (isPath_nestSlabs v).append (h.addRight _)

theorem isPath_unbend {X : List (Slab RibbonCat.sig)} (h : IsPath [] X (w ++ bendSigns v)) :
    IsPath v (unbend v w X) w := by
  have h2 := (isPath_unnestSlabs v).addLeft w
  rw [List.append_nil, ← List.append_assoc] at h2
  have h1 : IsPath v (X.map (Slab.addRight v)) (w ++ bendSigns v ++ v) := by
    simpa using h.addRight v
  exact h1.append h2

/-- Bending back respects delta steps. -/
theorem DeltaStep.unbend {X X' : List (Slab RibbonCat.sig)}
    (h : DeltaStep [] (w ++ bendSigns v) X X') :
    DeltaStep v w (unbend v w X) (unbend v w X') := by
  have h2 := (isPath_unnestSlabs v).addLeft w
  rw [List.append_nil, ← List.append_assoc] at h2
  cases h with
  | same p p' e =>
    refine .same (isPath_unbend p) (isPath_unbend p') ?_
    have q : IsPath v (X.map (Slab.addRight v)) (w ++ bendSigns v ++ v) := by
      simpa using p.addRight v
    have q' : IsPath v (X'.map (Slab.addRight v)) (w ++ bendSigns v ++ v) := by
      simpa using p'.addRight v
    have e' : RibbonCat.ofWord _ q = RibbonCat.ofWord _ q' := by
      have := congrArg (fun f => CategoryTheory.MonoidalCategory.whiskerRight f
        (RibbonCat.ofList v)) e
      exact (RibbonCat.ofWord_map_addRight v p _).trans
        (this.trans (RibbonCat.ofWord_map_addRight v p' _).symm)
    exact (RibbonCat.ofWord_append q h2).trans
      (((congrArg (fun f => CategoryTheory.CategoryStruct.comp f (RibbonCat.ofWord _ h2)) e')).trans
        (RibbonCat.ofWord_append q' h2).symm)
  | insert W₁ W₂ l s t u r h₁ h₂ =>
    have e : ∀ W, FiniteTypeFoundations.unbend v w (W₁ ++ W) =
        W₁.map (Slab.addRight v) ++ FiniteTypeFoundations.unbend v w W := fun W => by
      simp [FiniteTypeFoundations.unbend]
    rw [List.append_assoc, e, e]
    have h3 : IsPath (l ++ [s, t, u] ++ (r ++ v)) (FiniteTypeFoundations.unbend v w W₂) w := by
      rw [← List.append_assoc]
      exact (h₂.addRight v).append h2
    have := DeltaStep.insert (W₁.map (Slab.addRight v)) (FiniteTypeFoundations.unbend v w W₂) l s t u
      (r ++ v) (show IsPath v (W₁.map (Slab.addRight v)) (l ++ [s, t, u] ++ (r ++ v)) by
        simpa [List.append_assoc] using h₁.addRight v) h3
    simpa [FiniteTypeFoundations.unbend, borromeanSlabs, doubleCrossing, Slab.addRight,
      List.append_assoc] using this

/-- A word is what its bent word bends back to. -/
theorem deltaStep_unbend_bend {W : List (Slab RibbonCat.sig)} (h : IsPath v W w) :
    DeltaStep v w (unbend v w (bend v W)) W := by
  refine .same (isPath_unbend (isPath_bend h)) h (congrArg RibbonCat.proj.map ?_)
  refine homMk_eq_of_steps (S := RibbonCat.sig) (X := Obj.mk v) (Y := Obj.mk w) ?_ _ _
  have h1 := (exchange_words (X' := bendSigns v ++ v) h (isPath_unnestSlabs v)).append_left
    ((nestSlabs v).map (Slab.addRight v))
  have h2 := (steps_nest_unnest v).append_right (W.map (Slab.addRight []))
  have e : W.map (Slab.addRight ([] : List Bool)) = W :=
    (List.map_congr_left fun s _ => by simp [Slab.addRight]).trans (List.map_id W)
  rw [← List.append_assoc, ← List.append_assoc] at h1
  have eW : (W.map (Slab.addRight (bendSigns v))).map (Slab.addRight v) =
      W.map (Slab.addRight (bendSigns v ++ v)) := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => by simp [Slab.addRight]
  rw [e] at h1 h2
  simpa [unbend, bend, eW, List.append_assoc] using h1.trans h2

/-- Words whose bent words are one delta tangle differ by delta steps. -/
theorem eqvGen_deltaStep_of_bend_eq {W W' : List (Slab RibbonCat.sig)} (h : IsPath v W w)
    (h' : IsPath v W' w)
    (e : DeltaTangle.mk (bend v W) (isPath_bend h) =
      DeltaTangle.mk (bend v W') (isPath_bend h')) :
    Relation.EqvGen (DeltaStep v w) W W' := by
  have key : ∀ {X X' : List (Slab RibbonCat.sig)},
      Relation.EqvGen (DeltaStep [] (w ++ bendSigns v)) X X' →
        Relation.EqvGen (DeltaStep v w) (unbend v w X) (unbend v w X') := fun h => by
    induction h with
    | rel a b h => exact .rel _ _ h.unbend
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact (((Relation.EqvGen.rel _ _ (deltaStep_unbend_bend h)).symm).trans _ _ _
    (key (DeltaTangle.eqvGen_of_mk_eq e))).trans _ _ _
      (.rel _ _ (deltaStep_unbend_bend h'))

namespace DeltaTangle

variable {κ : Type*}

/-- The labelled ends of nested named cups. -/
def bendEnds (ns : List (κ × Bool)) : List (κ × Bool) :=
  (ns.map fun q => (q.1, !q.2)).reverse

/-- Nested cups with new names put at a place of the top. -/
theorem HasForm.nest {C : List κ} {Λ : (κ → κ → ℤ) → ℤ} :
    ∀ (ns : List (κ × Bool)) (A B : List (κ × Bool)) (x : DeltaTangle),
      HasForm x (A ++ B) C Λ → (ns.map Prod.fst).Nodup →
      (∀ q ∈ ns, q.1 ∉ formNames (A ++ B) C) →
      HasForm (push ((nestSlabs (ns.map Prod.snd)).map
          (Slab.addLeft (A.map Prod.snd) ∘ Slab.addRight (B.map Prod.snd))) x)
        (A ++ ns ++ bendEnds ns ++ B) C Λ
  | [], A, B, x, h, _, _ => by simpa [nestSlabs, bendEnds, push_nil] using h
  | (a, s) :: ns, A, B, x, h, hn, hf => by
    rw [List.map_cons, List.nodup_cons] at hn
    have htop : x.top = A.map Prod.snd ++ B.map Prod.snd := by rw [h.top_eq, List.map_append]
    have h1 := h.cup (l := A) (r := B) rfl (a := a) (hf _ List.mem_cons_self) s
    rw [cup_eq htop (by simp)] at h1
    have h2 := HasForm.nest ns (A ++ [(a, s)]) ((a, !s) :: B) _
      (by simpa using h1) hn.2 fun q hq hm => by
        have hne : q.1 ≠ a := fun e => hn.1 (List.mem_map.2 ⟨q, hq, e⟩)
        refine hf q (List.mem_cons_of_mem _ hq) ?_
        simp only [formNames, Set.mem_ofPred_eq, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto
    have hp : IsPath x.1 [(⟨A.map Prod.snd, .cup s, B.map Prod.snd⟩ : Slab RibbonCat.sig)]
        (A.map Prod.snd ++ s :: (!s) :: B.map Prod.snd) := ⟨htop, rfl⟩
    rw [push_push hp (by
      simpa [Slab.addLeft, Slab.addRight, List.append_assoc, List.map_map, Function.comp_def] using
        ((isPath_nestSlabs (ns.map Prod.snd)).addRight ((!s) :: B.map Prod.snd)).addLeft
          (A.map Prod.snd ++ [s]))] at h2
    simpa [nestSlabs, bendEnds, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight,
      List.append_assoc] using h2

/-- The form of nested cups with given names. -/
theorem hasForm_nested (ns : List (κ × Bool)) (hn : (ns.map Prod.fst).Nodup) :
    HasForm (mk (nestSlabs (ns.map Prod.snd)) (isPath_nestSlabs _))
      (ns ++ bendEnds ns) [] fun _ => 0 := by
  have := HasForm.nest ns [] [] empty hasForm_empty hn fun q _ hm => by simp [formNames] at hm
  have e : (nestSlabs (ns.map Prod.snd)).map (Slab.addLeft [] ∘ Slab.addRight []) =
      nestSlabs (ns.map Prod.snd) :=
    (List.map_congr_left fun s _ => by simp [Slab.addLeft, Slab.addRight]).trans (List.map_id _)
  simp only [List.map_nil, e] at this
  rw [show push (nestSlabs (ns.map Prod.snd)) empty = mk _ (isPath_nestSlabs _) from
    (push_mk (W := []) rfl (isPath_nestSlabs _)).trans (mk_congr rfl)] at this
  simpa using this

end DeltaTangle

end FiniteTypeFoundations

end
