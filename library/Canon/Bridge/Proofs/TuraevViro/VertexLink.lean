/-
The vertices of a truncated gluing as vertices of a gluing of tetrahedra, and their links.
-/
import Canon.Bridge.Proofs.TuraevViro.CuspEuler
import Canon.Lemmas.Topology.TetrahedralGluing.CornerCut
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedRoots
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap

/-!
# Vertex links of truncated gluings

A truncated gluing without its marks is a gluing of tetrahedra. Its end pairs are the vertices and
the ends of edges. With signs no edge is reversed, and the positive flags at a vertex make a
combinatorial map of a closed surface, so twice the ends of edges at a vertex are at most four more
than its corners. Cut at the marked vertices, the gluing has the truncated space as its space.

## Main results

* `Canon.TetrahedralGluing.hasNoReversedEdge_plain`
* `Canon.TetrahedralGluing.two_mul_card_ends_le`
* `Canon.TetrahedralGluing.exists_plainCutHomeomorph`
-/

noncomputable section

open Equiv Equiv.Perm Function

namespace Canon.TetrahedralGluing

variable (G : TetrahedralGluing)

/-- The gluing without its marks. -/
@[reducible]
def plain : _root_.TetrahedralGluing G.Tetrahedron where
  partner := G.partner
  vertexMap := G.vertexMap
  partner_partner := G.partner_partner
  partner_ne := G.partner_ne
  vertexMap_self := G.vertexMap_opposite
  vertexMap_partner f := (G.vertexMap_partner f).trans (Equiv.Perm.inv_def _).symm

/-- The vertices at marked corners. -/
def plainRoots : Set G.plain.EndPair :=
  G.plain.markRoots fun c ↦ G.IsIdealCorner c.1 c.2

/-- The marks do not change across faces. -/
theorem respectsGluing_plain : G.plain.RespectsGluing fun c ↦ G.IsIdealCorner c.1 c.2 :=
  fun t a c h ↦ (G.isIdealCorner_glue (t, a) c h.symm).symm

/-- A corner is at a root exactly when it is marked. -/
theorem cornerClass_mem_plainRoots_iff (x : G.Tetrahedron × Fin 4) :
    G.plain.cornerClass x ∈ G.plainRoots ↔ G.IsIdealCorner x.1 x.2 :=
  _root_.TetrahedralGluing.cornerClass_mem_markRoots_iff G.respectsGluing_plain x

/-- The vertex at the first end of an end pair. -/
def vertexOfEnd : G.plain.EndPair → G.Vertex :=
  Quot.lift (fun x ↦ G.vertex x.1 x.2.1) fun _ _ ⟨a, hi, _, h⟩ ↦ by
    subst h
    exact Quot.sound ⟨a, hi, rfl⟩

/-- Corners have one class exactly when they have one vertex. -/
theorem cornerClass_eq_iff (x y : G.Tetrahedron × Fin 4) :
    G.plain.cornerClass x = G.plain.cornerClass y ↔ G.vertex x.1 x.2 = G.vertex y.1 y.2 := by
  refine ⟨fun h ↦ congrArg G.vertexOfEnd h, fun h ↦ ?_⟩
  exact congrArg (Quot.lift G.plain.cornerClass fun a b ⟨i, hi, hb⟩ ↦
    (Quot.sound (show G.plain.PairGlued (a.1, a.2, a.2) (b.1, b.2, b.2) from
      ⟨i, hi, hi, by subst hb; rfl⟩) :)) h

/-- The corners at a vertex of the gluing. -/
def cornerAtEquiv (x : G.Tetrahedron × Fin 4) :
    G.plain.CornerAt (G.plain.cornerClass x) ≃
      {y : G.Tetrahedron × Fin 4 // G.vertex y.1 y.2 = G.vertex x.1 x.2} :=
  Equiv.subtypeEquivRight fun y ↦ G.cornerClass_eq_iff y x

/-- An order of the vertices with given first two. -/
theorem exists_order : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b := by
  decide +kernel

/-- The cell of a flag over `{2, 3}` depends on the first two vertices. -/
theorem cell_eq_of_firstTwo {t : G.Tetrahedron} {π π' : Perm (Fin 4)} (h₀ : π 0 = π' 0)
    (h₁ : π 1 = π' 1) : G.cell {2, 3} (t, π) = G.cell {2, 3} (t, π') := by
  have key : ∀ π π' : Perm (Fin 4), π 0 = π' 0 → π 1 = π' 1 →
      π' = π ∨ π' = π * Equiv.swap 2 3 := by decide +kernel
  rcases key π π' h₀ h₁ with rfl | rfl
  · rfl
  · rw [show (t, π * Equiv.swap 2 3) = G.move 2 (t, π) by rw [G.move_of_ne (by decide)]; rfl,
      G.cell_move (by simp)]

open Classical in
/-- The cell of an end pair with two ends. -/
def cellOfEnd : G.plain.EndPair → Option (G.Cell {2, 3}) :=
  Quot.lift
    (fun x ↦ if h : x.2.1 ≠ x.2.2 then
      some (G.cell {2, 3} (x.1, (exists_order _ _ h).choose)) else none)
    (by
      rintro ⟨t, i, j⟩ _ ⟨a, hi, hj, rfl⟩
      change a ≠ i at hi
      change a ≠ j at hj
      by_cases hij : i ≠ j
      · have hne : G.vertexMap (t, a) i ≠ G.vertexMap (t, a) j :=
          (G.vertexMap (t, a)).injective.ne hij
        simp only [dif_pos hij, dif_pos hne, Option.some.injEq]
        have key : ∀ i j a : Fin 4, i ≠ j → a ≠ i → a ≠ j →
            ∃ π : Perm (Fin 4), π 0 = i ∧ π 1 = j ∧ π 3 = a := by decide +kernel
        obtain ⟨π, rfl, rfl, rfl⟩ := key i j a hij hi hj
        rw [G.cell_eq_of_firstTwo (exists_order _ _ hij).choose_spec.1
            (exists_order _ _ hij).choose_spec.2,
          G.cell_eq_of_firstTwo (π' := G.vertexMap (t, π 3) * π)
            (exists_order _ _ hne).choose_spec.1 (exists_order _ _ hne).choose_spec.2,
          ← G.cell_move (j := 3) (by simp) (t, π), move_three]
      · rw [not_not] at hij
        simp [hij])

/-- The end pair of the first two vertices of a flag. -/
def endOfCell : G.Cell {2, 3} → G.plain.EndPair :=
  Cell.lift (fun x ↦ G.plain.endPair (x.1, x.2 0, x.2 1)) fun j hj x ↦ by
    rcases (show j = 2 ∨ j = 3 by simpa using hj) with rfl | rfl
    · rw [G.move_of_ne (by decide)]
      simp [Equiv.swap_apply_def]
    · rw [move_three]
      exact G.plain.endPair_map (x.2.injective.ne (by decide)) (x.2.injective.ne (by decide))

/-- The vertex at the first end of an end of an edge. -/
def endVertex : G.Cell {2, 3} → G.Vertex :=
  Cell.lift G.orderVertex fun j hj x ↦ G.orderVertex_move (by revert hj; revert j; decide) x

/-- Ends of edges are no vertices, and their cells are found again. -/
theorem cellOfEnd_endOfCell (C : G.Cell {2, 3}) :
    G.cellOfEnd (G.endOfCell C) = some C ∧ G.plain.tail (G.endOfCell C) ≠ G.endOfCell C := by
  obtain ⟨⟨t, π⟩, rfl⟩ := Quot.exists_rep C
  have h : π 0 ≠ π 1 := π.injective.ne (by decide)
  refine ⟨?_, fun e ↦ ?_⟩
  · refine (dif_pos h).trans (congrArg some ?_)
    exact G.cell_eq_of_firstTwo (exists_order _ _ h).choose_spec.1
      (exists_order _ _ h).choose_spec.2
  · exact h ((G.plain.isVertexPair_iff_of_eq (x := (t, π 0, π 0)) (y := (t, π 0, π 1)) e).1 rfl)

/-- The oriented edges from a vertex are the ends of edges there. -/
theorem card_edgeFrom (x : G.Tetrahedron × Fin 4) :
    Nat.card (G.plain.EdgeFrom (G.plain.cornerClass x)) =
      Nat.card {C : G.Cell {2, 3} // G.endVertex C = G.vertex x.1 x.2} := by
  have htail : ∀ C : G.Cell {2, 3},
      G.plain.tail (G.endOfCell C) = G.plain.cornerClass x ↔
        G.endVertex C = G.vertex x.1 x.2 := fun C ↦ by
    obtain ⟨⟨t, π⟩, rfl⟩ := Quot.exists_rep C
    exact G.cornerClass_eq_iff (t, π 0) x
  refine (Nat.card_eq_of_bijective
    (fun C ↦ (⟨G.endOfCell C.1, (htail C.1).2 C.2, fun e ↦
      (G.cellOfEnd_endOfCell C.1).2 (((htail C.1).2 C.2).trans e.symm)⟩ :
        G.plain.EdgeFrom (G.plain.cornerClass x))) ⟨fun C D h ↦ ?_, ?_⟩).symm
  · refine Subtype.ext (Option.some.inj ?_)
    rw [← (G.cellOfEnd_endOfCell C.1).1, ← (G.cellOfEnd_endOfCell D.1).1]
    exact congrArg (fun e ↦ G.cellOfEnd e.1) h
  · rintro ⟨e, ht, hne⟩
    obtain ⟨⟨t, i, j⟩, rfl⟩ := G.plain.exists_endPair e
    have hij : i ≠ j := by
      rintro rfl
      exact hne ht
    obtain ⟨π, rfl, rfl⟩ := exists_order i j hij
    exact ⟨⟨G.cell {2, 3} (t, π), (htail _).1 ht⟩, rfl⟩

variable {G} {σ : G.Tetrahedron → ℤˣ} (hσ : G.IsSigned σ)

include hσ in
/-- With signs no edge is glued to itself with its ends exchanged. -/
theorem hasNoReversedEdge_plain : G.plain.HasNoReversedEdge := by
  intro t i j hij h
  obtain ⟨π, rfl, rfl⟩ := exists_order i j hij
  have hC : G.cell {2, 3} (t, π) = G.cell {2, 3} (G.move 0 (t, π)) := by
    refine Option.some.inj ?_
    rw [← (G.cellOfEnd_endOfCell _).1, ← (G.cellOfEnd_endOfCell (G.cell {2, 3} (G.move 0 _))).1]
    refine congrArg G.cellOfEnd ?_
    show G.plain.endPair _ = G.plain.endPair _
    rw [G.move_of_ne (by decide)]
    simpa [Equiv.swap_apply_def] using h
  obtain ⟨p, hp⟩ := (G.ringEquiv hσ).surjective (t, π)
  rw [← hp, G.move_zero_ringEquiv hσ] at hC
  have := congrArg (fun C ↦ (G.edgeEndEquiv hσ C).2) hC
  change ((G.ringEquiv hσ).symm _).2.2 = ((G.ringEquiv hσ).symm _).2.2 at this
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  exact Bool.not_ne_self p.2.2 this.symm

/-- A move, as a permutation of the flags. -/
def movePerm (G : TetrahedralGluing) (j : Fin 4) : Perm G.Flag :=
  Involutive.toPerm (G.move j) (G.move_move j)

variable (σ) in
/-- The positive flags at a vertex. -/
abbrev PosFlag (c : G.Vertex) : Type :=
  {x : G.Flag // G.orderVertex x = c ∧ G.flagSign σ x = 1}

/-- Two moves that keep the first vertex carry positive flags at a vertex to such flags. -/
theorem movePair_mem_iff (hσ : G.IsSigned σ) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (c : G.Vertex) (x : G.Flag) :
    G.orderVertex ((G.movePerm j * G.movePerm k) x) = c ∧
        G.flagSign σ ((G.movePerm j * G.movePerm k) x) = 1 ↔
      G.orderVertex x = c ∧ G.flagSign σ x = 1 := by
  show G.orderVertex (G.move j (G.move k x)) = c ∧ G.flagSign σ (G.move j (G.move k x)) = 1 ↔ _
  simp [G.orderVertex_move hj, G.orderVertex_move hk, flagSign_move hσ]

/-- Two moves, as a permutation of the positive flags at a vertex. -/
def pairPerm (hσ : G.IsSigned σ) (c : G.Vertex) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) :
    Perm (G.PosFlag σ c) :=
  (G.movePerm j * G.movePerm k).subtypePerm fun x ↦ (movePair_mem_iff hσ hj hk c x)

@[simp]
theorem coe_pairPerm (hσ : G.IsSigned σ) (c : G.Vertex) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (x : G.PosFlag σ c) : (pairPerm hσ c hj hk x).1 = G.move j (G.move k x.1) := rfl

/-- The positive flag at a vertex next to a flag there. -/
def posRep (hσ : G.IsSigned σ) {k : Fin 4} (hk : k ≠ 0) {c : G.Vertex} (x : G.Flag)
    (hx : G.orderVertex x = c) : G.PosFlag σ c :=
  if h : G.flagSign σ x = 1 then ⟨x, hx, h⟩ else
    ⟨G.move k x, (G.orderVertex_move hk x).trans hx, by
      rw [flagSign_move hσ, (Int.units_eq_one_or _).resolve_left h, neg_neg]⟩

/-- The positive flag next to a positive flag is the flag. -/
theorem posRep_of_pos (hσ : G.IsSigned σ) {k : Fin 4} (hk : k ≠ 0) {c : G.Vertex}
    (x : G.PosFlag σ c) : posRep hσ hk x.1 x.2.1 = x :=
  dif_pos x.2.2

/-- The positive flag is the same for the flag and its neighbour. -/
theorem posRep_move (hσ : G.IsSigned σ) {k : Fin 4} (hk : k ≠ 0) {c : G.Vertex} (x : G.Flag)
    (hx : G.orderVertex x = c) (hy : G.orderVertex (G.move k x) = c) :
    posRep hσ hk (G.move k x) hy = posRep hσ hk x hx := by
  rcases Int.units_eq_one_or (G.flagSign σ x) with h | h <;>
    simp [posRep, flagSign_move hσ, h, move_move]

/-- The other moves shift the positive flag by two moves. -/
theorem posRep_move' (hσ : G.IsSigned σ) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) {c : G.Vertex}
    (x : G.Flag) (hx : G.orderVertex x = c) (hy : G.orderVertex (G.move j x) = c) :
    pairPerm hσ c hj hk (posRep hσ hk (G.move j x) hy) = posRep hσ hk x hx ∨
      pairPerm hσ c hj hk (posRep hσ hk x hx) = posRep hσ hk (G.move j x) hy := by
  rcases Int.units_eq_one_or (G.flagSign σ x) with h | h
  · left
    ext1
    simp [posRep, flagSign_move hσ, h, move_move]
  · right
    ext1
    simp [posRep, flagSign_move hσ, h, move_move]

/-- The orbits of two moves among the positive flags at a vertex are the cells over them there. -/
theorem card_orbits (hσ : G.IsSigned σ) (c : G.Vertex) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (g : G.Cell {j, k} → G.Vertex) (hg : ∀ x, g (G.cell {j, k} x) = G.orderVertex x) :
    Nat.card (Quotient (SameCycle.setoid (pairPerm hσ c hj hk))) =
      Nat.card {C : G.Cell {j, k} // g C = c} := by
  classical
  set r := pairPerm hσ c hj hk
  let toCell : G.PosFlag σ c → {C : G.Cell {j, k} // g C = c} := fun x ↦
    ⟨G.cell {j, k} x.1, (hg x.1).trans x.2.1⟩
  have hstep : ∀ x, toCell (r x) = toCell x := fun x ↦ Subtype.ext (by
    show G.cell {j, k} (G.move j (G.move k x.1)) = _
    rw [G.cell_move (by simp), G.cell_move (by simp)])
  have hzpow : ∀ (i : ℤ) x, toCell ((r ^ i) x) = toCell x := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [zpow_add_one, Perm.mul_apply, ih, hstep]
    | pred i ih =>
      intro x
      rw [zpow_sub_one, Perm.mul_apply, ih]
      conv_rhs => rw [← r.apply_symm_apply x, hstep]
      rfl
  refine Nat.card_eq_of_bijective
    (Quotient.lift toCell fun x y ⟨i, hi⟩ ↦ hi ▸ (hzpow i x).symm) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with | _ x => ?_
    induction q using Quotient.inductionOn with | _ y => ?_
    intro h
    let f : G.Flag → Option (Quotient (SameCycle.setoid r)) := fun z ↦
      if hz : G.orderVertex z = c then some ⟦posRep hσ hk z hz⟧ else none
    have hf : ∀ i ∈ ({j, k} : Finset (Fin 4)), ∀ z, f (G.move i z) = f z := by
      intro i hi z
      have hi0 : i ≠ 0 := by
        rcases Finset.mem_insert.1 hi with rfl | h
        exacts [hj, Finset.mem_singleton.1 h ▸ hk]
      by_cases hz : G.orderVertex z = c
      · have hz' := (G.orderVertex_move hi0 z).trans hz
        simp only [f, dif_pos hz, dif_pos hz', Option.some.injEq]
        refine Quotient.sound ?_
        rcases Finset.mem_insert.1 hi with rfl | h
        · rcases posRep_move' hσ hj hk z hz hz' with e | e
          · exact ⟨1, by simpa [r] using e⟩
          · exact (show SameCycle r _ _ from ⟨1, by simpa [r] using e⟩).symm
        · obtain rfl := Finset.mem_singleton.1 h
          rw [posRep_move hσ hk z hz hz']
      · simp only [f, dif_neg hz, dif_neg (fun h ↦ hz ((G.orderVertex_move hi0 z) ▸ h))]
    have := congrArg (fun C : {C : G.Cell {j, k} // g C = c} ↦ Cell.lift f hf C.1) h
    change f x.1 = f y.1 at this
    simpa only [f, dif_pos x.2.1, dif_pos y.2.1, posRep_of_pos, Option.some.injEq] using this
  · rintro ⟨C, hC⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep C
    refine ⟨⟦posRep hσ hk x ((hg x).symm.trans hC)⟧, Subtype.ext ?_⟩
    show G.cell {j, k} _ = G.cell {j, k} x
    unfold posRep
    split_ifs
    · rfl
    · exact G.cell_move (by simp) x

/-- The moves `1` and `3` commute. -/
theorem move_one_three_comm (x : G.Flag) : G.move 1 (G.move 3 x) = G.move 3 (G.move 1 x) := by
  obtain ⟨t, π⟩ := x
  simp [move_of_ne, move_three, mul_assoc, Equiv.swap_apply_def]

/-- The positive flags at a vertex as a combinatorial map: the rotation goes around an end of an
edge, and the involution passes to the other end of a side of a triangle of the link. -/
def linkMap (hσ : G.IsSigned σ) (c : G.Vertex) : CombinatorialMap :=
  haveI : Fintype (G.PosFlag σ c) := Fintype.ofFinite _
  haveI : DecidableEq (G.PosFlag σ c) := Classical.decEq _
  { Dart := G.PosFlag σ c
    rotation := pairPerm hσ c (j := 2) (k := 3) (by decide) (by decide)
    edgeFlip := pairPerm hσ c (j := 1) (k := 3) (by decide) (by decide)
    edgeFlip_edgeFlip := fun x ↦ Subtype.ext (by
      rw [coe_pairPerm, coe_pairPerm, ← move_one_three_comm, move_move, move_move])
    edgeFlip_ne := fun x e ↦ by
      have h := congrArg (fun y : G.PosFlag σ c ↦ G.move 1 y.1) e
      simp only [coe_pairPerm, move_move] at h
      refine G.partner_ne (x.1.1, x.1.2 3) ?_
      rw [← G.partner_move_three, h, G.move_of_ne (by decide)]
      simp [Equiv.swap_apply_def]
    connected := fun x y ↦ by
      classical
      set r := pairPerm hσ c (j := 2) (k := 3) (by decide) (by decide)
      set e := pairPerm hσ c (j := 1) (k := 3) (by decide) (by decide)
      let H := Subgroup.closure ({r, e} : Set (Perm (G.PosFlag σ c)))
      let s : Setoid (G.PosFlag σ c) :=
        { r := fun a b ↦ ∃ g ∈ H, g a = b
          iseqv := ⟨fun a ↦ ⟨1, H.one_mem, rfl⟩,
            fun ⟨g, hg, h⟩ ↦ ⟨g⁻¹, H.inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩,
            fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ ↦
              ⟨g' * g, H.mul_mem hg' hg, by rw [Perm.mul_apply, h, h']⟩⟩ }
      let f : G.Flag → Option (Quotient s) := fun z ↦
        if hz : G.orderVertex z = c then
          some ⟦posRep hσ (k := 3) (by decide) z hz⟧ else none
      have hf : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ z, f (G.move i z) = f z := by
        intro i hi z
        have hi0 : i ≠ 0 := by revert hi; revert i; decide
        by_cases hz : G.orderVertex z = c
        · have hz' := (G.orderVertex_move hi0 z).trans hz
          simp only [f, dif_pos hz, dif_pos hz', Option.some.injEq]
          refine Quotient.sound ?_
          by_cases h3 : i = 3
          · subst h3
            rw [posRep_move hσ (by decide) z hz hz']
          · have hmem : pairPerm hσ c hi0 (k := 3) (by decide) ∈ H := by
              rcases (show ∀ i : Fin 4, i ∈ ({1, 2, 3} : Finset (Fin 4)) → i ≠ 3 → i = 1 ∨ i = 2 by
                decide) i hi h3 with rfl | rfl
              · exact Subgroup.subset_closure (Or.inr rfl)
              · exact Subgroup.subset_closure (Or.inl rfl)
            rcases posRep_move' hσ hi0 (k := 3) (by decide) z hz hz' with h | h
            · exact ⟨_, hmem, h⟩
            · exact s.symm ⟨_, hmem, h⟩
        · simp only [f, dif_neg hz, dif_neg (fun h ↦ hz ((G.orderVertex_move hi0 z) ▸ h))]
      have hcell : G.cell {1, 2, 3} x.1 = G.cell {1, 2, 3} y.1 :=
        G.cellEquivVertex.injective (x.2.1.trans y.2.1.symm)
      have := congrArg (Cell.lift f hf) hcell
      change f x.1 = f y.1 at this
      simp only [f, dif_pos x.2.1, dif_pos y.2.1, posRep_of_pos, Option.some.injEq] at this
      exact Quotient.exact this }

include hσ in
/-- Twice the ends of edges at a vertex are at most four more than the corners there. -/
theorem two_mul_card_ends_le (x₀ : G.Tetrahedron × Fin 4) :
    2 * Nat.card {C : G.Cell {2, 3} // G.endVertex C = G.vertex x₀.1 x₀.2} ≤
      Nat.card {y : G.Tetrahedron × Fin 4 // G.vertex y.1 y.2 = G.vertex x₀.1 x₀.2} + 4 := by
  classical
  set c := G.vertex x₀.1 x₀.2
  set m := linkMap hσ c
  set F := Nat.card {y : G.Tetrahedron × Fin 4 // G.vertex y.1 y.2 = c}
  have hne : ¬ IsEmpty m.Dart := fun h ↦
    h.false (posRep hσ (k := 3) (by decide) (x₀.1, Equiv.swap 0 x₀.2)
      (congrArg (G.vertex x₀.1) (Equiv.swap_apply_left _ _)))
  have hinl : ∀ (r : Setoid m.Dart),
      Nat.card (Quotient r ⊕ PLift (IsEmpty m.Dart)) = Nat.card (Quotient r) := fun r ↦
    Nat.card_congr (@Equiv.sumEmpty _ _ ⟨fun h ↦ hne h.down⟩)
  have hV : Nat.card m.Vertex = Nat.card {C : G.Cell {2, 3} // G.endVertex C = c} :=
    (hinl _).trans (card_orbits hσ c (j := 2) (k := 3) (by decide) (by decide) G.endVertex
      fun _ ↦ rfl)
  have hface : m.facePerm = pairPerm hσ c (j := 2) (k := 1) (by decide) (by decide) :=
    Equiv.ext fun x ↦ Subtype.ext (by
      show G.move 2 (G.move 3 (G.move 1 (G.move 3 x.1))) = _
      rw [← move_one_three_comm, move_move]
      rfl)
  have hF : Nat.card m.Face = F := by
    refine (hinl _).trans ?_
    rw [hface]
    refine (card_orbits hσ c (j := 2) (k := 1) (by decide) (by decide)
      (Cell.lift G.orderVertex fun j hj ↦ G.orderVertex_move (by revert hj; revert j; decide))
      fun _ ↦ rfl).trans ?_
    have hJ : ({2, 1} : Finset (Fin 4)) = {1, 2} := by decide
    let e : G.Cell {2, 1} ≃ G.Tetrahedron × Fin 4 :=
      (Equiv.cast (congrArg G.Cell hJ)).trans G.cornerEquiv
    refine Nat.card_congr (Equiv.subtypeEquiv e fun C ↦ ?_)
    obtain ⟨z, rfl⟩ := Quot.exists_rep C
    have : ∀ J (h : J = ({1, 2} : Finset (Fin 4))),
        G.cornerEquiv (Equiv.cast (congrArg G.Cell h) (G.cell J z)) = (z.1, z.2 0) := by
      rintro _ rfl
      rfl
    show G.orderVertex z = c ↔ G.vertex (e (G.cell _ z)).1 (e (G.cell _ z)).2 = c
    rw [show e (G.cell _ z) = (z.1, z.2 0) from this _ hJ]
    rfl
  have hD : 2 * Nat.card m.Dart = 6 * F := by
    have h2 : Nat.card {z : G.Flag // G.orderVertex z = c} = 2 * Nat.card (G.PosFlag σ c) := by
      have e : G.PosFlag σ c × Bool ≃ {z : G.Flag // G.orderVertex z = c} :=
        { toFun := fun p ↦ if p.2 then ⟨p.1.1, p.1.2.1⟩
            else ⟨G.move 3 p.1.1, (G.orderVertex_move (by decide) _).trans p.1.2.1⟩
          invFun := fun z ↦ (posRep hσ (k := 3) (by decide) z.1 z.2,
            decide (G.flagSign σ z.1 = 1))
          left_inv := by
            rintro ⟨⟨z, hz, hs⟩, b⟩
            cases b <;> simp [posRep, flagSign_move hσ, hs, move_move]
          right_inv := by
            rintro ⟨z, hz⟩
            by_cases h : G.flagSign σ z = 1 <;> simp [posRep, h, move_move] }
      rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool, mul_comm]
    let e' : {z : G.Flag // G.orderVertex z = c} ≃
        Σ y : {y : G.Tetrahedron × Fin 4 // G.vertex y.1 y.2 = c},
          {π : Perm (Fin 4) // π 0 = y.1.2} :=
      { toFun := fun z ↦ ⟨⟨(z.1.1, z.1.2 0), z.2⟩, z.1.2, rfl⟩
        invFun := fun y ↦ ⟨(y.1.1.1, y.2.1), by
          show G.vertex y.1.1.1 (y.2.1 0) = c
          rw [y.2.2]; exact y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨⟨t, a⟩, h⟩, π, hπ⟩
          obtain rfl : π 0 = a := hπ
          rfl }
    have h6 : ∀ a : Fin 4, Nat.card {π : Perm (Fin 4) // π 0 = a} = 6 := fun a ↦ by
      rw [Nat.card_eq_fintype_card]; revert a; decide +kernel
    let : Fintype {y : G.Tetrahedron × Fin 4 // G.vertex y.1 y.2 = c} := Fintype.ofFinite _
    rw [show m.Dart = G.PosFlag σ c from rfl, ← h2, Nat.card_congr e', Nat.card_sigma,
      Finset.sum_congr rfl fun y _ ↦ h6 _, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  have hE : Nat.card m.Dart = 2 * Nat.card m.Edge := by
    rw [Nat.card_eq_fintype_card]; exact m.card_dart
  have hχ := m.eulerChar_le_two
  rw [CombinatorialMap.eulerChar, hV, hF] at hχ
  omega

variable (G) in
/-- Cut at the marked vertices the gluing has the truncated space as its space, each point keeping
its coordinates. -/
theorem exists_plainCutHomeomorph :
    ∃ e : {z : G.plain.space // G.plain.rootHeight G.plainRoots z ≤ 2 / 3} ≃ₜ G.GluedSpace,
      ∀ p, (e.symm (Quot.mk _ p)).1 = Quot.mk _ p.1 := by
  classical
  have := G.plain.t2Space_space
  have := G.compactSpace_gluedSpace
  have hle : ∀ p, G.plain.pieceHeight G.plainRoots p ≤ 2 / 3 ↔ G.IsUntruncated p.1 p.2 :=
    fun p ↦ (G.plain.pieceHeight_le_iff G.plainRoots p (by norm_num)).trans
      (forall_congr' fun a ↦ imp_congr_left (G.cornerClass_mem_plainRoots_iff (p.1, a)))
  let f : G.GluedSpace → {z : G.plain.space // G.plain.rootHeight G.plainRoots z ≤ 2 / 3} :=
    Quot.lift (fun p ↦ (⟨Quot.mk _ p.1, (hle p.1).2 p.2⟩ :
      {z : G.plain.space // G.plain.rootHeight G.plainRoots z ≤ 2 / 3})) fun p q ⟨i, hi, hq, hv⟩ ↦
      Subtype.ext (Quot.sound ⟨i, hi, hq.symm, hv⟩)
  let back : G.plain.space → Option G.GluedSpace :=
    Quot.lift (fun p ↦ if h : G.IsUntruncated p.1 p.2 then some (Quot.mk _ ⟨p, h⟩) else none)
      fun p q h ↦ by
        have hiff : G.IsUntruncated p.1 p.2 ↔ G.IsUntruncated q.1 q.2 := by
          rw [← hle, ← hle, G.plain.pieceHeight_eq_of_glued _ h]
        obtain ⟨a, ha, hq, hv⟩ := h
        by_cases hp : G.IsUntruncated p.1 p.2
        · simp only [dif_pos hp, dif_pos (hiff.1 hp)]
          refine congrArg some ?_
          exact Quot.sound ⟨a, ha, hq.symm, hv⟩
        · simp only [dif_neg hp, dif_neg (hp ∘ hiff.2)]
  have hback : ∀ x, back (f x).1 = some x := Quot.ind fun p ↦ dif_pos p.2
  have hbij : Bijective f := ⟨fun x y h ↦ Option.some.inj
    ((hback x).symm.trans ((congrArg (fun z ↦ back z.1) h).trans (hback y))), fun ⟨z, hz⟩ ↦ by
      obtain ⟨p, rfl⟩ := Quot.exists_rep z
      exact ⟨Quot.mk _ ⟨p, (hle p).1 hz⟩, rfl⟩⟩
  have hf : Continuous f := continuous_quot_lift _
    ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf).symm, fun _ ↦ rfl⟩

variable (G) in
/-- The cut plain gluing and the truncated space are homeomorphic. -/
theorem nonempty_plainCutHomeomorph :
    Nonempty ({z : G.plain.space // G.plain.rootHeight G.plainRoots z ≤ 2 / 3} ≃ₜ G.GluedSpace) :=
  let ⟨e, _⟩ := G.exists_plainCutHomeomorph
  ⟨e⟩

end Canon.TetrahedralGluing

end
