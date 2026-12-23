/-
Trees with paired legs as cuts of graphs.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CutValues
import Canon.FiniteTypeFoundations.JacobiCategory.Parts

/-!
# Trees with paired legs as cuts of graphs

A tree with at least one vertex some of whose legs are paired is the cut of a connected graph
without struts.  So the value of a tree at any places is a value of a cut, or vanishes where the
places of a leg make it vanish.

## Main results

* `CutTree.exists_glue`: the graph of a tree with paired legs.
* `CutTree.mem_span_cutValue`: the value of a tree at any places.
-/

noncomputable section

namespace FiniteTypeFoundations.CutTree

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot

variable {V L M C : Type}

/-- In a connected graph with a vertex every leg is joined to a vertex. -/
theorem exists_pair_leg_eq_inl [Nonempty V] {D : Diagram V M} (hc : D.Connected) (m : M) :
    ∃ p, D.pair (Sum.inr m) = Sum.inl p := by
  rcases h : D.pair (Sum.inr m) with p | m'
  · exact ⟨p, rfl⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have key : ∀ a, D.Linked (Sum.inr m) a → a = Sum.inr m ∨ a = Sum.inr m' := by
    intro a ha
    induction ha with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, rfl⟩ := hbc
      rcases x with ⟨w, i⟩ | r
      · simp [vertexOf] at hx
        rcases ih with ih | ih <;> simp [ih] at hx
      · rcases ih with ih | ih <;> simp only [vertexOf, ih, Sum.inr.injEq] at hx
        · subst hx
          exact Or.inr (by rw [h]; rfl)
        · subst hx
          refine Or.inl ?_
          rw [← h, D.pair_pair]
          rfl
  rcases key _ (hc.2 _ (Sum.inl v)) with h' | h' <;> exact absurd h' Sum.inl_ne_inr

/-- The partner in the glued graph. -/
def gluePair (D : Diagram V (L ⊕ C × Bool)) (x : HalfEdge V L) : HalfEdge V L :=
  match glued D (D.pair (keep (C × Bool) x)) with
  | Sum.inl p => Sum.inl p
  | Sum.inr (Sum.inl l) => Sum.inr l
  | Sum.inr (Sum.inr _) => x

/-- **The graph of a tree with paired legs.** -/
theorem exists_glue [Nonempty V] {D : Diagram V (L ⊕ C × Bool)} (hc : D.Connected) :
    ∃ G : Diagram V L, IsCut G D ∧ G.Connected ∧
      ∀ l : L, ∃ p, G.pair (Sum.inr l) = Sum.inl p := by
  have hleg := exists_pair_leg_eq_inl hc
  have hkeep : ∀ x, keep (C × Bool) (gluePair D x) = glued D (D.pair (keep (C × Bool) x)) := by
    intro x
    rw [gluePair]
    rcases hp : D.pair (keep (C × Bool) x) with p | l | ⟨c, b⟩
    · rfl
    · rfl
    · obtain ⟨q, hq⟩ := hleg (Sum.inr (c, !b))
      simp [glued, hq]
  have hinj : Function.Injective (keep (C × Bool) : HalfEdge V L → _) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  have hne : ∀ x, gluePair D x ≠ x := fun x h => by
    have e := hkeep x
    rw [h] at e
    rcases hp : D.pair (keep (C × Bool) x) with p | l | ⟨c, b⟩
    · exact D.pair_ne _ (hp.trans (by rw [e, hp]; rfl))
    · exact D.pair_ne _ (hp.trans (by rw [e, hp]; rfl))
    · rw [hp] at e
      have e' := congrArg D.pair e
      rw [show glued D (Sum.inr (Sum.inr (c, b))) = D.pair (Sum.inr (Sum.inr (c, !b))) from rfl,
        D.pair_pair, hp] at e'
      simp at e'
  have hinv : Function.Involutive (gluePair D) := by
    intro x
    refine hinj ?_
    rw [hkeep, hkeep]
    rcases hp : D.pair (keep (C × Bool) x) with p | l | ⟨c, b⟩
    · rw [show glued D (Sum.inl p) = Sum.inl p from rfl, ← hp, D.pair_pair]
      rcases x with q | q <;> rfl
    · rw [show glued D (Sum.inr (Sum.inl l)) = Sum.inr (Sum.inl l) from rfl, ← hp, D.pair_pair]
      rcases x with q | q <;> rfl
    · rw [show glued D (Sum.inr (Sum.inr (c, b))) = D.pair (Sum.inr (Sum.inr (c, !b))) from rfl,
        D.pair_pair, show glued D (Sum.inr (Sum.inr (c, !b))) =
          D.pair (Sum.inr (Sum.inr (c, !!b))) from rfl, Bool.not_not, ← hp, D.pair_pair]
  let G : Diagram V L :=
    { pair := Function.Involutive.toPerm _ hinv
      pair_pair := hinv
      pair_ne := hne
      finite_vertices := D.finite_vertices
      finite_legs := by
        have := D.finite_legs
        exact Finite.of_injective (Sum.inl : L → L ⊕ C × Bool) Sum.inl_injective }
  refine ⟨G, hkeep, ?_, fun l => ?_⟩
  · -- a cut leg goes to the vertex at the other end of its edge
    let proj : V ⊕ (L ⊕ C × Bool) → V ⊕ L := fun a =>
      match a with
      | Sum.inl v => Sum.inl v
      | Sum.inr (Sum.inl l) => Sum.inr l
      | Sum.inr (Sum.inr cb) =>
        Sum.inl ((hleg (Sum.inr cb)).choose.1)
    have hk : ∀ y, proj (vertexOf (keep (C × Bool) y)) = vertexOf y := by
      rintro (⟨v, i⟩ | l) <;> rfl
    have hstep : ∀ z, G.Linked (proj (vertexOf z)) (proj (vertexOf (D.pair z))) := by
      have hcut : ∀ cb p, D.pair (Sum.inr (Sum.inr cb)) = Sum.inl p →
          proj (vertexOf (Sum.inr (Sum.inr cb))) = proj (vertexOf (Sum.inl p)) := by
        intro cb p h
        have := h.symm.trans (hleg (Sum.inr cb)).choose_spec
        simp only [vertexOf, proj, Sum.inl.inj this]
      have hedge : ∀ y, (∀ cb, D.pair (keep (C × Bool) y) ≠ Sum.inr (Sum.inr cb)) →
          G.Linked (proj (vertexOf (keep (C × Bool) y)))
            (proj (vertexOf (D.pair (keep (C × Bool) y)))) := by
        intro y hy
        have h := G.linked_pair y
        have e : keep (C × Bool) (G.pair y) = D.pair (keep (C × Bool) y) := by
          change keep (C × Bool) (gluePair D y) = _
          rw [hkeep]
          rcases hp : D.pair (keep (C × Bool) y) with p | l | cb
          · rfl
          · rfl
          · exact absurd hp (hy cb)
        rwa [← e, hk, hk]
      intro z
      rcases z with p | l | cb
      · rcases hp : D.pair (Sum.inl p) with q | l | cb
        · exact hp ▸ hedge (Sum.inl p) (by simp [hp])
        · exact hp ▸ hedge (Sum.inl p) (by simp [hp])
        · exact Linked.of_eq (hcut cb p (by rw [← hp, D.pair_pair])).symm
      · obtain ⟨q, hq⟩ := hleg (Sum.inl l)
        exact hedge (Sum.inr l) (by simp [hq])
      · obtain ⟨q, hq⟩ := hleg (Sum.inr cb)
        rw [hq]
        exact Linked.of_eq (hcut cb q hq)
    have hall : ∀ a b, D.Linked a b → G.Linked (proj a) (proj b) := by
      intro a b h
      induction h with
      | refl => exact Linked.refl _ _
      | tail _ hbc ih =>
        obtain ⟨z, rfl, rfl⟩ := hbc
        exact ih.trans (hstep z)
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨⟨Sum.inl v⟩, ?_⟩
    have hsurj : ∀ a, ∃ a', proj a' = a := by
      rintro (w | l)
      exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr (Sum.inl l), rfl⟩]
    intro a b
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    exact hall _ _ (hc.2 a' b')
  · obtain ⟨q, hq⟩ := hleg (Sum.inl l)
    exact ⟨q, hinj ((hkeep (Sum.inr l)).trans (by simp [hq, glued]))⟩

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {n : ℕ} {P Γ : Type} (φ : (Fin n → P) → DrinfeldKohnoLieAlgebra R n →ₗ[R] W)
  (site : Γ → P) (clasp : Fin n → P) {k : ℕ}

/-- **The value of a tree at any places** is a value of a cut of a connected graph without struts,
where a place that is neither a colour nor a clasp with a partner makes it vanish. -/
theorem mem_span_cutValue (hk : 0 < k) {D : Diagram (Fin k) (Fin n)} (hc : D.Connected)
    (hD : ¬ D.HasCycle) (pl : Fin n → P) (hclasp : Function.Injective clasp)
    (hne : ∀ γ j, site γ ≠ clasp j)
    (hsym : ∀ i j, pl i = clasp j → j ≠ i ∧ pl j = clasp i)
    (hdead : ∀ i, (∀ γ, pl i ≠ site γ) → (∀ j, pl i ≠ clasp j) →
      φ pl (fromRoot (genFamily R) i (D.word R id (Sum.inr i))) = 0) (i₀ : Fin n) :
    φ pl (fromRoot (genFamily R) i₀ (D.word R id (Sum.inr i₀))) ∈
      Submodule.span R {y | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m)) (col : Fin m → Γ),
        G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col ∧
        IsCutValue φ site clasp G col y} := by
  classical
  have hroot : ∀ i, fromRoot (genFamily R) i₀ (D.word R id (Sum.inr i₀)) =
      fromRoot (genFamily R) i (D.word R id (Sum.inr i)) := fun i =>
    lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc hD Function.injective_id i₀ i
  by_cases hbad : ∃ i, (∀ γ, pl i ≠ site γ) ∧ ∀ j, pl i ≠ clasp j
  · obtain ⟨i, h1, h2⟩ := hbad
    rw [hroot i, hdead i h1 h2]
    exact zero_mem _
  push Not at hbad
  let S : Finset (Fin n) := Finset.univ.filter fun i => ∃ γ, pl i = site γ
  let C' := {i : Fin n // ∃ j, i < j ∧ pl i = clasp j}
  let m := Fintype.card {i // i ∈ S}
  let eS : Fin m ≃ {i // i ∈ S} := (Fintype.equivFin _).symm
  have hS : ∀ i, i ∈ S ↔ ∃ γ, pl i = site γ := fun i => by simp [S]
  let toFun : Fin m ⊕ C' × Bool → Fin n := fun a =>
    match a with
    | Sum.inl a => (eS a).1
    | Sum.inr (c, false) => c.1
    | Sum.inr (c, true) => c.2.choose
  have hC : ∀ c : C', pl c.1 = clasp c.2.choose ∧ pl c.2.choose = clasp c.1 ∧
      c.1 < c.2.choose := fun c =>
    ⟨c.2.choose_spec.2, (hsym _ _ c.2.choose_spec.2).2, c.2.choose_spec.1⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro a b h
      have hs : ∀ (a : Fin m) (x : C' × Bool), toFun (Sum.inl a) ≠ toFun (Sum.inr x) := by
        rintro a ⟨c, b⟩ e
        obtain ⟨γ, hγ⟩ := (hS _).mp (eS a).2
        cases b
        · exact hne γ _ (hγ.symm.trans (by rw [show (eS a).1 = c.1 from e]; exact (hC c).1))
        · exact hne γ _
            (hγ.symm.trans (by rw [show (eS a).1 = c.2.choose from e]; exact (hC c).2.1))
      rcases a with a | ⟨c, x⟩ <;> rcases b with b | ⟨d, y⟩
      · exact congrArg Sum.inl (eS.injective (Subtype.ext h))
      · exact absurd h (hs a _)
      · exact absurd h.symm (hs b _)
      · cases x <;> cases y
        · exact congrArg Sum.inr (Prod.ext (Subtype.ext h) rfl)
        · exfalso
          have e0 : c.1 = d.2.choose := h
          have e1 : c.2.choose = d.1 :=
            hclasp ((hC c).1.symm.trans ((congrArg pl e0).trans (hC d).2.1))
          exact lt_asymm (lt_of_lt_of_eq (hC d).2.2 e0.symm)
            (lt_of_lt_of_eq (hC c).2.2 e1)
        · exfalso
          have e0 : d.1 = c.2.choose := h.symm
          have e1 : d.2.choose = c.1 :=
            hclasp ((hC d).1.symm.trans ((congrArg pl e0).trans (hC c).2.1))
          exact lt_asymm (lt_of_lt_of_eq (hC c).2.2 e0.symm)
            (lt_of_lt_of_eq (hC d).2.2 e1)
        · have h1 := (hC c).2.1
          rw [show c.2.choose = d.2.choose from h, (hC d).2.1] at h1
          exact congrArg Sum.inr (Prod.ext (Subtype.ext (hclasp h1).symm) rfl)
    · intro i
      by_cases hi : i ∈ S
      · exact ⟨Sum.inl (eS.symm ⟨i, hi⟩), by simp [toFun]⟩
      obtain ⟨j, hj⟩ := hbad i fun γ hγ => hi ((hS i).mpr ⟨γ, hγ⟩)
      obtain ⟨hji, hj'⟩ := hsym i j hj
      rcases lt_or_gt_of_ne hji with hlt | hlt
      · let c : C' := ⟨j, i, hlt, hj'⟩
        exact ⟨Sum.inr (c, true), hclasp ((hC c).1.symm.trans hj')⟩
      · exact ⟨Sum.inr (⟨i, j, hlt, hj⟩, false), rfl⟩
  let e : Fin m ⊕ C' × Bool ≃ Fin n := Equiv.ofBijective toFun hbij
  let D' := D.map (isoEquiv (Equiv.refl (Fin k)) e.symm)
  have hcD' : D'.Connected := hc.map_isoEquiv _ _
  have hD' : ¬ D'.HasCycle := fun h => hD ((hasCycle_map_isoEquiv_iff D _ _).mp h)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨G, hcut, hG, hleg⟩ := exists_glue hcD'
  have hcol : ∀ a : Fin m, ∃ γ, pl (eS a).1 = site γ := fun a => (hS _).mp (eS a).2
  choose col hcol using hcol
  refine Submodule.subset_span ⟨m, G, col, hG, fun a b h => ?_, C', inferInstance, D', e,
    e.symm i₀, hcD', hD', hcut, ?_⟩
  · obtain ⟨p, hp⟩ := hleg a
    exact absurd (hp.symm.trans h) Sum.inl_ne_inr
  · have hpl : cutPlaces site clasp col e = pl := by
      funext i
      obtain ⟨a, rfl⟩ := e.surjective i
      rw [cutPlaces, Equiv.symm_apply_apply]
      rcases a with a | ⟨c, b⟩
      · exact (hcol a).symm
      · cases b
        · exact (hC c).1.symm
        · exact (hC c).2.1.symm
    rw [hpl, Equiv.apply_symm_apply, word, word,
      show Fintype.card (HalfEdge (Fin k) (Fin m ⊕ C' × Bool)) =
        Fintype.card (HalfEdge (Fin k) (Fin n)) from
          (Fintype.card_congr (isoEquiv (Equiv.refl (Fin k)) e.symm)).symm]
    exact congrArg (fun w => φ pl (fromRoot (genFamily R) i₀ w))
      (lieWord_map_isoEquiv R D (Equiv.refl (Fin k)) e.symm id e (fun j => e.apply_symm_apply j) _
        (Sum.inr i₀)).symm

end FiniteTypeFoundations.CutTree
