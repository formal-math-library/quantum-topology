/-
Values of coloured graphs from their cuts to trees.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutEdges
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordTrees
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Values of coloured graphs from their cuts to trees

Let a linear map on the Drinfeld–Kohno Lie algebra of `n` strands be given for every assignment
of places to the strands.  A connected coloured graph that is cut to a tree with `n` legs gets
the value of the element of the tree at the places of its legs: that of its colour for a leg of
the graph, clasped with its other half for a leg of a cut.  If the value does not depend on the
cut, it respects renaming, changes its sign under AS and satisfies IHX.

## Main definitions

* `CutTree.IsCutValue`: a value of a cut to a tree.

## Main results

* `CutTree.exists_isCutValue`: every connected graph has one.
* `CutTree.exists_rule`: the rule on graphs.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {n : ℕ} {P Γ : Type} (φ : (Fin n → P) → DrinfeldKohnoLieAlgebra R n →ₗ[R] W)
  (site : Γ → P) (clasp : Fin n → P) {k : ℕ} {L M C : Type}

/-- The places of the numbered legs of a cut. -/
def cutPlaces (col : L → Γ) (e : L ⊕ C × Bool ≃ Fin n) (i : Fin n) : P :=
  match e.symm i with
  | Sum.inl l => site (col l)
  | Sum.inr cb => clasp (e (Sum.inr (cb.1, !cb.2)))

/-- `y` is the value of a cut of the coloured graph to a tree with `n` legs. -/
def IsCutValue [Fintype L] (G : Diagram (Fin k) L) (col : L → Γ) (y : W) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (D : Diagram (Fin k) (L ⊕ C × Bool))
    (e : L ⊕ C × Bool ≃ Fin n) (l : L ⊕ C × Bool),
    D.Connected ∧ ¬ D.HasCycle ∧ IsCut G D ∧
      y = φ (cutPlaces site clasp col e)
        (fromRoot (genFamily R) (e l) (D.word R e (Sum.inr l)))

/-- A bijection of half-edges that keeps the legs of the cuts carries cuts to cuts. -/
theorem IsCut.map {V V' : Type} {G : Diagram V L} {D : Diagram V (L ⊕ C × Bool)} (hG : IsCut G D)
    (ε : HalfEdge V L ≃ HalfEdge V' M)
    (ε' : HalfEdge V (L ⊕ C × Bool) ≃ HalfEdge V' (M ⊕ C × Bool))
    (hk : ∀ x, ε' (keep (C × Bool) x) = keep (C × Bool) (ε x))
    (hfix : ∀ cb, ε' (Sum.inr (Sum.inr cb)) = Sum.inr (Sum.inr cb)) :
    IsCut (G.map ε) (D.map ε') := by
  have hglue : ∀ y, glued (D.map ε') (ε' y) = ε' (glued D y) := by
    rintro (p | l | ⟨c, b⟩)
    · obtain ⟨z, hz⟩ : ∃ z, ε' (Sum.inl p) = keep (C × Bool) z :=
        ⟨ε (Sum.inl p), hk (Sum.inl p)⟩
      rw [hz, show glued D (Sum.inl p) = Sum.inl p from rfl, hz]
      rcases z with r | r <;> rfl
    · obtain ⟨z, hz⟩ : ∃ z, ε' (Sum.inr (Sum.inl l)) = keep (C × Bool) z :=
        ⟨ε (Sum.inr l), hk (Sum.inr l)⟩
      rw [hz, show glued D (Sum.inr (Sum.inl l)) = Sum.inr (Sum.inl l) from rfl, hz]
      rcases z with r | r <;> rfl
    · rw [hfix, show glued D (Sum.inr (Sum.inr (c, b))) = D.pair (Sum.inr (Sum.inr (c, !b))) from
        rfl]
      change (D.map ε').pair (Sum.inr (Sum.inr (c, !b))) = _
      rw [← hfix (c, !b), map_pair_apply]
  intro x
  obtain ⟨x₀, rfl⟩ := ε.surjective x
  rw [map_pair_apply, ← hk, ← hk, map_pair_apply, hglue, ← hG x₀]

/-- **Every connected graph has a value**, for `n = k + 2`. -/
theorem exists_isCutValue [Fintype L] (hn : n = k + 2) {G : Diagram (Fin k) L} (col : L → Γ)
    (hc : G.Connected) : ∃ y, IsCutValue φ site clasp G col y := by
  obtain ⟨C, D, hcD, hD, hcut⟩ := exists_isCut_tree G hc
  have hfin : Finite (L ⊕ C × Bool) := D.finite_legs
  have hC : Finite C := Finite.of_injective (fun c => (Sum.inr (c, false) : L ⊕ C × Bool))
    fun a b h => (Prod.ext_iff.mp (Sum.inr_injective h)).1
  let _ := Fintype.ofFinite C
  have hcard : Fintype.card (L ⊕ C × Bool) = n := by
    have := card_add_two_eq_card hcD hD
    rw [Fintype.card_fin] at this
    omega
  let e : L ⊕ C × Bool ≃ Fin n := (Fintype.equivFin _).trans (finCongr hcard)
  exact ⟨_, C, inferInstance, D, e, e.symm ⟨0, by omega⟩, hcD, hD, hcut, rfl⟩

/-- Renaming the vertices and the legs keeps the values. -/
theorem IsCutValue.rename [Fintype L] [Fintype M] {G : Diagram (Fin k) L}
    (f : Equiv.Perm (Fin k)) (u : L ≃ M) {col : M → Γ} {y : W}
    (h : IsCutValue φ site clasp G (col ∘ u) y) :
    IsCutValue φ site clasp (G.map (isoEquiv f u)) col y := by
  obtain ⟨C, hC, D, e, l, hcD, hD, hcut, rfl⟩ := h
  let u' : L ⊕ C × Bool ≃ M ⊕ C × Bool := Equiv.sumCongr u (Equiv.refl _)
  refine ⟨C, hC, D.map (isoEquiv f u'), u'.symm.trans e, u' l, hcD.map_isoEquiv f u',
    fun h => hD ((hasCycle_map_isoEquiv_iff D f u').mp h),
    hcut.map _ _ (fun x => by rcases x with p | l <;> rfl) (fun _ => rfl), ?_⟩
  have hplaces : cutPlaces site clasp col (u'.symm.trans e) =
      cutPlaces site clasp (col ∘ u) e := by
    funext i
    rcases hi : e.symm i with l | cb <;> simp [cutPlaces, u', hi]
  rw [hplaces]
  congr 2
  · simp
  · rw [word, word, show Fintype.card (HalfEdge (Fin k) (M ⊕ C × Bool)) =
      Fintype.card (HalfEdge (Fin k) (L ⊕ C × Bool)) from
        (Fintype.card_congr (isoEquiv f u')).symm]
    exact (lieWord_map_isoEquiv R D f u' e (u'.symm.trans e) (fun l => by simp) _
      (Sum.inr l)).symm

/-- **AS for values.** -/
theorem IsCutValue.conj_swap_slots [Fintype L] [DecidableEq L] {G : Diagram (Fin k) L}
    (v : Fin k) {i j : Fin 3} (hij : i ≠ j) {col : L → Γ} {y : W}
    (h : IsCutValue φ site clasp G col y) :
    IsCutValue φ site clasp (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col (-y) := by
  obtain ⟨C, hC, D, e, l, hcD, hD, hcut, rfl⟩ := h
  classical
  refine ⟨C, hC, D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))), e, l,
    hcD.conj_swap_slots v i j, fun h => hD ((hasCycle_conj_swap_slots_iff D v i j).mp h),
    hcut.map _ _ (fun x => ?_) (fun cb => ?_), ?_⟩
  · rcases x with p | l
    · simp only [Sum.map_inl, id_eq, Equiv.swap_apply_def, Sum.inl.injEq]
      split_ifs <;> rfl
    · simp only [Sum.map_inr, Equiv.swap_apply_def, reduceCtorEq, if_false]
  · simp [Equiv.swap_apply_def]
  · rw [fromRoot_word_conj_swap_slots hcD hD v hij l, map_neg]

/-- **IHX for values.** -/
theorem exists_isCutValue_ihx [Fintype L] [DecidableEq L] (hn : n = k + 2)
    {G : Diagram (Fin k) L} {v w : Fin k} (hvw : v ≠ w)
    (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hc : G.Connected) (col : L → Γ) :
    ∃ y₁ y₂, IsCutValue φ site clasp G col (y₁ + y₂) ∧
      IsCutValue φ site clasp
        (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col y₁ ∧
      IsCutValue φ site clasp
        (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col y₂ := by
  obtain ⟨C, D, hcD, hD, hcut, hpD⟩ :=
    exists_isCut_tree_keep G hc (p := (v, 0)) (q := (w, 0)) hvw hp
  have hfin : Finite (L ⊕ C × Bool) := D.finite_legs
  have hC : Finite C := Finite.of_injective (fun c => (Sum.inr (c, false) : L ⊕ C × Bool))
    fun a b h => (Prod.ext_iff.mp (Sum.inr_injective h)).1
  let _ := Fintype.ofFinite C
  classical
  have hcard : Fintype.card (L ⊕ C × Bool) = n := by
    have := card_add_two_eq_card hcD hD
    rw [Fintype.card_fin] at this
    omega
  let e : L ⊕ C × Bool ≃ Fin n := (Fintype.equivFin _).trans (finCongr hcard)
  let l : L ⊕ C × Bool := e.symm ⟨0, by omega⟩
  have hsub : ∀ j : Fin 3, j ≠ 0 → IsCutValue φ site clasp
      (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) col
      (φ (cutPlaces site clasp col e) (fromRoot (genFamily R) (e l)
        ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).word R e (Sum.inr l)))) := by
    intro j hj
    refine ⟨C, inferInstance, D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))), e, l,
      hcD.conj_swap_ihx hpD (by decide) hj,
      fun h => hD ((hasCycle_conj_swap_ihx_iff D hvw hpD hj).mp h),
      hcut.map _ _ (fun x => ?_) (fun cb => ?_), rfl⟩
    · rcases x with p | l
      · simp only [Sum.map_inl, id_eq, Equiv.swap_apply_def, Sum.inl.injEq]
        split_ifs <;> rfl
      · simp only [Sum.map_inr, Equiv.swap_apply_def, reduceCtorEq, if_false]
    · simp [Equiv.swap_apply_def]
  refine ⟨_, _, ?_, hsub 1 (by decide), hsub 2 (by decide)⟩
  rw [← map_add, ← fromRoot_word_ihx hcD hD hvw hpD l]
  exact ⟨C, inferInstance, D, e, l, hcD, hD, hcut, rfl⟩

/-- **The rule on graphs**: where values do not depend on the cut, they give a rule that respects
renaming, AS and IHX. -/
theorem exists_rule (hn : n = k + 2)
    (huniq : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Γ) (y y' : W),
      IsCutValue φ site clasp G col y → IsCutValue φ site clasp G col y' → y = y') :
    ∃ β : ∀ (L : Type) [Fintype L], Diagram (Fin k) L → (L → Γ) → W,
      (∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Γ), G.Connected →
        IsCutValue φ site clasp G col (β L G col)) ∧
      (∀ (L M : Type) [Fintype L] [Fintype M] (f : Equiv.Perm (Fin k)) (u : L ≃ M)
        (G : Diagram (Fin k) L) (col : M → Γ), G.Connected →
        β M (G.map (isoEquiv f u)) col = β L G (col ∘ u)) ∧
      (∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L) (col : L → Γ)
        (v : Fin k) (i j : Fin 3), i ≠ j → G.Connected →
        β L (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col + β L G col = 0) ∧
      (∀ (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin k) L) (col : L → Γ)
        (v w : Fin k), v ≠ w → G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → G.Connected →
        β L G col = β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
          β L (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col) := by
  classical
  let β : ∀ (L : Type) [Fintype L], Diagram (Fin k) L → (L → Γ) → W := fun L _ G col =>
    if h : ∃ y, IsCutValue φ site clasp G col y then h.choose else 0
  have hβ : ∀ (L : Type) [Fintype L] (G : Diagram (Fin k) L) (col : L → Γ) (y : W),
      IsCutValue φ site clasp G col y → β L G col = y := by
    intro L _ G col y hy
    have hex : ∃ y, IsCutValue φ site clasp G col y := ⟨y, hy⟩
    simp only [β, dif_pos hex]
    exact huniq L G col _ y hex.choose_spec hy
  refine ⟨β, fun L _ G col hc => ?_, fun L M _ _ f u G col hc => ?_,
    fun L _ _ G col v i j hij hc => ?_, fun L _ _ G col v w hvw hp hc => ?_⟩
  · obtain ⟨y, hy⟩ := exists_isCutValue φ site clasp hn col hc
    rwa [hβ L G col y hy]
  · obtain ⟨y, hy⟩ := exists_isCutValue φ site clasp hn (col ∘ u) hc
    rw [hβ L G _ y hy, hβ M _ col y (hy.rename φ site clasp f u)]
  · obtain ⟨y, hy⟩ := exists_isCutValue φ site clasp hn col hc
    rw [hβ L G col y hy, hβ L _ col (-y) (hy.conj_swap_slots φ site clasp v hij),
      neg_add_cancel]
  · obtain ⟨y₁, y₂, h, h₁, h₂⟩ := exists_isCutValue_ihx φ site clasp hn hvw hp hc col
    rw [hβ L G col _ h, hβ L _ col _ h₁, hβ L _ col _ h₂]

end FiniteTypeFoundations.CutTree
