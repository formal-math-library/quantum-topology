/-
Every planar tangle code is drawn, up to the names of its darts.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Slices
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# The sweep of a planar tangle code

A planar tangle code is taken apart from the outside, its end points standing on one line, first
those of the top line from left to right and then those of the bottom line from right to left
(`Diagram.Realization.sweepable_of_hasPotentials`).  Put together again it is drawn; the strands to
the end points of the bottom line are bent to the right and downwards.

## Main result

* `Checks.PlanarTangleCode.exists_isDrawn`: a planar tangle code is drawn, each crossing once.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

/-! ### The darts of a tangle code among the darts of crossings -/

/-- A pairing with directions extends to a larger finite set with evenly many points. -/
theorem exists_extend_pairing {D X : Type*} [Fintype D] [Fintype X] {f : D → X}
    (hf : Function.Injective f) (hX : Even (Fintype.card X)) {ε : D → D} (hε : ∀ d, ε (ε d) = d)
    {o : D → Bool} (ho : ∀ d, o (ε d) = !o d) :
    ∃ (edge : X → X) (out : X → Bool), (∀ x, edge (edge x) = x) ∧ (∀ x, out (edge x) = !out x) ∧
      (∀ d, edge (f d) = f (ε d)) ∧ ∀ d, out (f d) = o d := by
  classical
  have hD : Even (Fintype.card D) := by
    have h : Fintype.card {d // o d = true} = Fintype.card {d // ¬o d = true} :=
      Fintype.card_congr ⟨fun d => ⟨ε d, by simp [ho, d.2]⟩, fun d => ⟨ε d, by simp [ho, d.2]⟩,
        fun d => Subtype.ext (hε d), fun d => Subtype.ext (hε d)⟩
    have h' := Fintype.card_subtype_compl fun d => o d = true
    have h'' := Fintype.card_subtype_le fun d => o d = true
    exact ⟨Fintype.card {d // o d = true}, by omega⟩
  have hC : Even (Fintype.card ((range f)ᶜ : Set X)) := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hf]
    exact hX.tsub hD
  obtain ⟨m, hm⟩ := hC
  obtain ⟨e, he⟩ : ∃ e : D ⊕ (Fin m × Bool) ≃ X, ∀ d, e (inl d) = f d :=
    ⟨((Equiv.ofInjective f hf).sumCongr (Fintype.equivOfCardEq
      (by rw [hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_two]))).trans
      (Equiv.Set.sumCompl (range f)), fun d => rfl⟩
  refine ⟨fun x => e (Sum.map ε (fun q => (q.1, !q.2)) (e.symm x)),
    fun x => Sum.elim o Prod.snd (e.symm x), fun x => ?_, fun x => ?_, fun d => ?_, fun d => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with d | q <;> simp [hε]
  · obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with d | q <;> simp [ho]
  · simp [← he]
  · simp [← he]

/-- A relation between the members of a list and their successors, the last member being followed by
the first. -/
theorem chain_ofFn {α : Type*} {r : α → α → Prop} {m : ℕ} {f : Fin m → α}
    (h : ∀ j, r (f j) (f (finRotate m j))) : Cycle.Chain r (List.ofFn f : Cycle α) := by
  cases m with
  | zero => exact Cycle.Chain.nil _
  | succ m =>
    have e : List.ofFn f ++ [f 0] = List.ofFn (Fin.snoc f (f 0) : Fin (m + 2) → α) := by
      rw [List.ofFn_succ' (Fin.snoc f (f 0) : Fin (m + 2) → α), List.concat_eq_append,
        Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
    rw [List.ofFn_succ, Cycle.chain_coe_cons, ← List.cons_append, ← List.ofFn_succ, e,
      List.isChain_ofFn]
    intro i hi
    have hj := h ⟨i, by omega⟩
    rcases (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)).lt_or_eq with h1 | h1
    · have e1 : (⟨i, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨i, by omega⟩ := rfl
      have e2 : (⟨i + 1, hi⟩ : Fin (m + 2)) = Fin.castSucc ⟨i + 1, by omega⟩ := rfl
      rw [e1, e2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rwa [finRotate_of_lt h1] at hj
    · subst h1
      have e1 : (⟨i, by omega⟩ : Fin (i + 2)) = Fin.castSucc ⟨i, by omega⟩ := rfl
      have e2 : (⟨i + 1, hi⟩ : Fin (i + 2)) = Fin.last _ := rfl
      rw [e1, e2, Fin.snoc_castSucc, Fin.snoc_last]
      rwa [finRotate_last'] at hj

/-- Turning a cycle around exchanges successors and predecessors. -/
theorem rev_finRotate {m : ℕ} (j : Fin m) :
    Fin.rev (finRotate m j) = (finRotate m).symm (Fin.rev j) := by
  cases m with
  | zero => exact j.elim0
  | succ m =>
    rw [Equiv.eq_symm_apply, finRotate_apply, finRotate_apply, ← Fin.last_sub, ← Fin.last_sub,
      sub_add_eq_sub_sub, sub_add_cancel]

variable {a b : ℕ}

/-- The darts of a tangle code as darts of crossings: every end point becomes the first dart of a
further crossing. -/
def place (P : RawPD a b) : P.Dart → Fin (P.numCrossings + (a + b)) × ZMod 4 :=
  Sum.elim (fun x => (Fin.castAdd _ x.1, x.2))
    fun p => (Fin.natAdd _ (RawPD.boundaryEquiv a b p), 0)

/-- Different darts have different places. -/
theorem place_injective (P : RawPD a b) : Function.Injective (place P) := by
  rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
  · have h' := Prod.mk.inj h
    exact congrArg inl (Prod.ext (Fin.castAdd_injective _ _ h'.1) h'.2)
  · have := congrArg (fun x : Fin (P.numCrossings + (a + b)) × ZMod 4 => (x.1 : ℕ)) h
    simp [place] at this
    omega
  · have := congrArg (fun x : Fin (P.numCrossings + (a + b)) × ZMod 4 => (x.1 : ℕ)) h
    simp [place] at this
    omega
  · have h' := (Prod.mk.inj h).1
    rw [(RawPD.boundaryEquiv a b).injective (Fin.natAdd_injective _ _ h')]

/-- The end points on one line, first those of the top line from left to right and then those of
the bottom line from right to left. -/
def line (P : RawPD a b) : List (Fin (P.numCrossings + (a + b)) × ZMod 4) :=
  List.ofFn fun j => place P (inr ((RawPD.boundaryEquiv a b).symm (Fin.rev j)))

/-- The two parts of the line. -/
theorem line_eq (P : RawPD a b) : line P = (List.ofFn fun i => place P (inr (inr i))) ++
    (List.ofFn fun i => place P (inr (inl i))).reverse := by
  have hrev : ∀ {m : ℕ} (f : Fin m → Fin (P.numCrossings + (a + b)) × ZMod 4),
      List.ofFn (fun j => f (Fin.rev j)) = (List.ofFn f).reverse := fun f =>
    List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
      congr 1
      ext
      simp
      omega
  have e₁ : ∀ j : Fin b, (RawPD.boundaryEquiv a b).symm (Fin.natAdd a j) = inr (Fin.rev j) :=
    fun j => by simp [RawPD.boundaryEquiv]
  have e₂ : ∀ (i : Fin a) (h : a ≤ a + b),
      (RawPD.boundaryEquiv a b).symm (Fin.castLE h i) = inl i :=
    fun i _ => (Equiv.symm_apply_eq _).2 rfl
  refine (hrev fun j => place P (inr ((RawPD.boundaryEquiv a b).symm j))).trans ?_
  rw [List.ofFn_add, List.reverse_append]
  simp only [e₁, e₂]
  rw [hrev fun j => place P (inr (inr j)), List.reverse_reverse]

/-- **A planar tangle code is drawn**, its darts carrying their names and each crossing being used
once. -/
theorem exists_isDrawn {P : RawPD a b} (hP : P.IsPlanar) (o : P.Orientation)
    (front : Fin (P.numCrossings + (a + b)) × ZMod 4 → Bool) :
    ∃ (edge : Fin (P.numCrossings + (a + b)) × ZMod 4 → Fin (P.numCrossings + (a + b)) × ZMod 4)
      (out : Fin (P.numCrossings + (a + b)) × ZMod 4 → Bool)
      (cs : List (Fin (P.numCrossings + (a + b)))), (∀ x, edge (edge x) = x) ∧
      (∀ x, out (edge x) = !out x) ∧ (∀ d, edge (place P d) = place P (P.edge d)) ∧
      (∀ d, out (place P d) = o.out d) ∧ cs.Nodup ∧ (∀ c, c ∈ cs ↔ ∃ c', Fin.castAdd _ c' = c) ∧
      IsDrawn edge out front cs (List.ofFn fun i => place P (inr (inl i)))
        (List.ofFn fun i => place P (inr (inr i))) := by
  classical
  obtain ⟨edge, out, hee, hout, hedge, hout'⟩ := exists_extend_pairing (place_injective P)
    (by
      rw [Fintype.card_prod, ZMod.card]
      exact Even.mul_left (by decide) _) P.edge_edge o.out_edge
  have hne : ∀ x, edge x ≠ x := fun x h => by
    have := hout x
    rw [h] at this
    exact Bool.not_ne_self _ this.symm
  set A := (Finset.univ : Finset P.Crossing).image (Fin.castAdd (a + b)) with hA
  have hact : ∀ x, Diagram.Realization.Active A (line P) x ↔ ∃ d, place P d = x := by
    intro x
    constructor
    · rintro (h | h)
      · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
        exact ⟨inl (c, x.2), Prod.ext hc rfl⟩
      · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
        exact ⟨_, hj⟩
    · rintro ⟨⟨c, i⟩ | p, rfl⟩
      · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      · exact Or.inr (List.mem_ofFn.2 ⟨Fin.rev (RawPD.boundaryEquiv a b p), by simp⟩)
  have hstate : Diagram.Realization.IsState edge A (line P) := by
    refine ⟨List.nodup_ofFn.2 fun i j h => ?_, fun x hx h => ?_, fun x hx => ?_⟩
    · simpa using place_injective P h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
      have := place_injective P (a₁ := inl (c, 0)) (Prod.ext hc rfl)
      simp at this
    · obtain ⟨d, rfl⟩ := (hact x).1 hx
      exact (hact _).2 ⟨P.edge d, (hedge d).symm⟩
  have hpot : Diagram.Realization.HasPotentials edge A (line P) := by
    intro z hz hk
    obtain ⟨g, hg₁, hg₂⟩ := hP.exists_isFacePotential (z := fun d => z (place P d))
      ⟨fun d => (congrArg z (hedge d).symm).trans (hz _ ((hact _).2 ⟨d, rfl⟩)),
        fun c => hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
    have hg : ∀ d, Function.extend (place P) g 0 (place P d) = g d :=
      fun d => (place_injective P).extend_apply g 0 d
    have hg' : ∀ d, g (P.rotPerm d) = g (P.edge d) := fun d => by
      have := hg₁ (P.edge d)
      rwa [P.edge_edge] at this
    refine ⟨Function.extend (place P) g 0, fun ⟨c', i⟩ hx => ?_, chain_ofFn fun j => ?_,
      fun x hx => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      show Function.extend (place P) g 0 (place P (inl (c, i + 1))) =
        Function.extend (place P) g 0 (edge (place P (inl (c, i))))
      rw [hedge, hg, hg, ← hg', RawPD.rotPerm_apply_inl]
    · rw [hedge, hg, hg, ← hg', RawPD.rotPerm_apply_inr, Equiv.apply_symm_apply, rev_finRotate]
    · obtain ⟨d, rfl⟩ := (hact x).1 hx
      rw [hedge, hg, hg]
      exact hg₂ d
  obtain ⟨w, cs, M, hnd, hcs, hM, hs⟩ := FoamCat.exists_slice_of_sweepable (isOver := fun _ => true)
    hee (Diagram.Realization.sweepable_of_hasPotentials hee hne _ A (line P) le_rfl hstate hpot)
  refine ⟨edge, out, cs, hee, hout, hedge, hout', hnd, fun c => ?_, ?_⟩
  · rw [← List.mem_toFinset, hcs, hA]
    simp
  · have h := isDrawn_of_slice (front := front) hee hout hs (fun c hc i => ?_)
      ((List.ofFn fun i => place P (inr (inl i))).map edge)
    · rw [hM, line_eq, List.append_assoc] at h
      simpa [List.map_map, Function.comp_def, hee] using h.close hee hout
    · rw [← List.mem_toFinset, hcs] at hc
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hc
      exact (hout' (inl (c, i + 2))).trans ((o.out_opp (c, i)).trans
        (congrArg _ (hout' (inl (c, i))).symm))

end Checks.PlanarTangleCode
