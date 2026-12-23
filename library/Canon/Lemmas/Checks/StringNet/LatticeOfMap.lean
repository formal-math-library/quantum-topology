/-
Every trivalent graph on an oriented surface with boundary is a lattice.
-/
import Canon.Lemmas.Checks.StringNet.LatticeSurface
import Canon.Lemmas.Combinatorics.InvolutionColouring
import Mathlib.Tactic.Abel

/-!
# The lattices of the trivalent graphs on surfaces

A trivalent graph on a closed oriented surface, with discs removed whose boundary circles run
through the graph, is a lattice with boundary: its edges can be given directions for which no vertex
is a source or a sink.

## Main results

* `Checks.SurfaceLattice.exists_of_combinatorialMap`: the lattice of a graph.
* `Checks.BoundaryLattice.exists_of_combinatorialMap`: the same for regular lattices.
-/

open StringNet
open StringNet.BoundaryLattice (endEdgeOf leavesOf)

namespace Checks

variable {V W E F F' : Type*} [Finite V] [Finite W]
  (M : CombinatorialMapB ((V ⊕ W) × Fin 3) (V ⊕ W) (E ⊕ W) F)

/-- The half-edges at a vertex of a trivalent graph follow each other in one of the two orders. -/
theorem exists_rot_eq (hv : ∀ d, M.vert d = d.1) (x : V ⊕ W) :
    ∃ b : Bool, ∀ i, M.rot (x, i) = (x, if b then i - 1 else i + 1) := by
  have h1 (i : Fin 3) : (M.rot (x, i)).1 = x := by
    rw [← hv, (M.vert_eq_iff _ (x, i)).2 ((Equiv.Perm.sameCycle_apply_left).2 (.refl _ _)), hv]
  have h2 : Function.Injective fun i : Fin 3 => (M.rot (x, i)).2 := fun i j h =>
    (Prod.mk.inj (M.rot.injective (Prod.ext ((h1 i).trans (h1 j).symm) h))).2
  have h3 (i : Fin 3) : (M.rot (x, i)).2 ≠ i := fun h => by
    have hf : Function.IsFixedPt M.rot (x, i) := Prod.ext (h1 i) h
    have := (M.vert_eq_iff (x, i) (x, i + 1)).1 (by rw [hv, hv])
    have := (Equiv.Perm.SameCycle.eq_of_left this hf)
    simp at this
  have key : ∀ f : Fin 3 → Fin 3, Function.Injective f → (∀ i, f i ≠ i) →
      ∃ b : Bool, ∀ i, f i = if b then i - 1 else i + 1 := by decide
  obtain ⟨b, hb⟩ := key _ h2 h3
  exact ⟨b, fun i => Prod.ext (h1 i) (hb i)⟩

/-- If the half-edges of two graphs correspond, so do their faces. -/
theorem face_eq_of_conj {D V₁ V₂ E₁ : Type*} [Finite D] {M : CombinatorialMapB D V₁ E₁ F}
    {M' : CombinatorialMapB D V₂ E₁ F'} (φ : Equiv.Perm D)
    (hr : ∀ d, M.rot (φ d) = φ (M'.rot d)) (he : ∀ d, M.edge (φ d) = M'.edge d) {d d' : D}
    (h : M'.face d = M'.face d') : M.face (φ d) = M.face (φ d') := by
  have hf (d : D) : M.flip (φ d) = φ (M'.flip d) := by
    have h := (M.edge_eq_iff (φ d) (φ (M'.flip d))).1 (by
      rw [he, he, M'.edge_eq_iff]
      exact .inr rfl)
    exact (h.resolve_left fun h => M'.flip_ne d (φ.injective h)).symm
  have : M.rot⁻¹ * M.flip = φ * (M'.rot⁻¹ * M'.flip) * φ⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext d
    simp only [Equiv.Perm.mul_apply, hf]
    rw [Equiv.Perm.inv_eq_iff_eq, hr]
    exact congrArg φ (M'.rot.apply_symm_apply _).symm
  rw [M.face_eq_iff, this]
  exact ((M'.face_eq_iff d d').1 h).conj

/-- If the half-edges of two graphs correspond, so do their faces. -/
theorem exists_faceEquiv {D V₁ V₂ E₁ : Type*} [Finite D] {M : CombinatorialMapB D V₁ E₁ F}
    {M' : CombinatorialMapB D V₂ E₁ F'} (φ : Equiv.Perm D)
    (hr : ∀ d, M.rot (φ d) = φ (M'.rot d)) (he : ∀ d, M.edge (φ d) = M'.edge d) :
    ∃ f : F' ≃ F, ∀ d, M.face (φ d) = f (M'.face d) := by
  have h {d d'} : M.face (φ d) = M.face (φ d') ↔ M'.face d = M'.face d' := by
    refine ⟨fun h => ?_, face_eq_of_conj φ hr he⟩
    have := face_eq_of_conj (M := M') (M' := M) φ.symm (fun d => by
      rw [Equiv.eq_symm_apply, ← hr, Equiv.apply_symm_apply]) (fun d => by
      rw [← he, Equiv.apply_symm_apply]) h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  let g : F' → D := Function.surjInv M'.face_surjective
  have hg (x) : M'.face (g x) = x := Function.surjInv_eq M'.face_surjective x
  refine ⟨.ofBijective (fun x => M.face (φ (g x))) ⟨fun x y e => ?_, fun y => ?_⟩,
    fun d => h.2 (hg _).symm⟩
  · rw [← hg x, ← hg y]
    exact h.1 e
  · obtain ⟨d, rfl⟩ := M.face_surjective y
    obtain ⟨d, rfl⟩ := φ.surjective d
    exact ⟨M'.face d, h.2 (hg _)⟩

/-- The half-edge at an end of a bulk edge, the legs at a bulk vertex being numbered by `π`. -/
def halfEdge (π : V → Equiv.Perm (Fin 3)) : V × Fin 3 ⊕ W → (V ⊕ W) × Fin 3 :=
  Sum.elim (fun x => (.inl x.1, π x.1 x.2)) fun w => (.inr w, 0)

omit [Finite V] [Finite W] in
/-- Different ends are different half-edges. -/
theorem halfEdge_injective (π : V → Equiv.Perm (Fin 3)) :
    Function.Injective (halfEdge (W := W) π) := by
  rintro (⟨v, i⟩ | w) (⟨v', i'⟩ | w') h
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := Sum.inl.inj h₁
    exact congrArg _ (Prod.ext rfl ((π v).injective h₂))
  · simp [halfEdge] at h
  · simp [halfEdge] at h
  · exact congrArg _ (Sum.inr.inj (Prod.mk.inj h).1)

variable (next : Equiv.Perm W) (hv : ∀ d, M.vert d = d.1)
  (hedge : ∀ w, (∃ e, M.edge (.inr w, 0) = .inl e) ∧ M.edge (.inr w, 1) = .inr w ∧
    M.edge (.inr (next w), 2) = .inr w)

include hv hedge

/-- The edges of a trivalent graph have directions for which no bulk vertex is a source or a sink,
so that the graph is a lattice. -/
theorem SurfaceLattice.exists_directions :
    ∃ (L : StringNet.SurfaceLattice V W E) (π : V → Equiv.Perm (Fin 3)), L.next = next ∧
      (∀ v i, M.rot (.inl v, π v i) = (.inl v, π v (if L.split v then i - 1 else i + 1))) ∧
      (∀ v i, M.edge (.inl v, π v i) = .inl (L.leg v i)) ∧
      ∀ w, M.edge (.inr w, 0) = .inl (L.boundaryLeg w) := by
  classical
  obtain ⟨c, hc, hc'⟩ := exists_colouring_involution_partial M.flip
    (Prod.map id (Equiv.swap 0 1)) M.flip_flip M.flip_ne fun x =>
      Prod.ext rfl (Equiv.swap_apply_self 0 1 x.2)
  have hc₀ (x) : c (x, 1) = !c (x, 0) := by simpa using hc' (x, 0) (by simp)
  choose b hb using fun v => exists_rot_eq M hv (.inl v)
  -- the edge that is alone at its end
  let s (v : V) : Fin 3 := if c (.inl v, 0) = c (.inl v, 2) then 1 else 0
  have hs (v : V) (i : Fin 3) :
      c (.inl v, i) = if i = s v then !c (.inl v, 2) else c (.inl v, 2) := by
    have h₁ := hc₀ (.inl v)
    by_cases h : c (.inl v, 0) = c (.inl v, 2)
    · fin_cases i <;> simp [s, h, h₁]
    · fin_cases i <;> simp [s, h₁, Bool.eq_not_of_ne h]
  let π (v : V) : Equiv.Perm (Fin 3) :=
    if b v = c (.inl v, 2) then Equiv.addLeft (s v) else Equiv.subLeft (s v)
  have hπ (v) (i) : c (.inl v, π v i) = if i = 0 then !c (.inl v, 2) else c (.inl v, 2) := by
    have h0 : π v 0 = s v := by
      dsimp only [π]
      split_ifs <;> simp
    rw [hs, ← h0]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hE (v) (i) : ∃ e, M.edge (.inl v, i) = .inl e := by
    rcases h : M.edge (.inl v, i) with e | w
    · exact ⟨e, rfl⟩
    obtain ⟨-, h₁, h₂⟩ := hedge w
    have h₃ := ((M.edge_eq_iff _ _).1 (h₁.trans h₂.symm)).resolve_left (by simp)
    rcases (M.edge_eq_iff _ _).1 (h₁.trans h.symm) with h₄ | h₄
    · simp at h₄
    · simpa using h₄.trans h₃.symm
  choose leg hleg using hE
  choose bleg hbleg using fun w => (hedge w).1
  let δ : V × Fin 3 ⊕ W → (V ⊕ W) × Fin 3 := halfEdge π
  have hδE (x) : M.edge (δ x) = .inl (endEdgeOf (fun v i => leg v (π v i)) bleg x) := by
    rcases x with ⟨v, i⟩ | w
    exacts [hleg _ _, hbleg _]
  have hδc (x) : c (δ x) = leavesOf (fun v => c (.inl v, 2)) (fun w => c (.inr w, 0)) x := by
    rcases x with ⟨v, i⟩ | w
    exacts [hπ _ _, rfl]
  have hsurj {d} {e} (h : M.edge d = .inl e) : ∃ x, δ x = d := by
    obtain ⟨v | w, i⟩ := d
    · exact ⟨.inl (v, (π v).symm i), by simp [δ, halfEdge]⟩
    obtain ⟨w, rfl⟩ := next.surjective w
    fin_cases i
    · exact ⟨.inr (next w), rfl⟩
    · exact absurd (h.symm.trans (hedge _).2.1) Sum.inl_ne_inr
    · exact absurd (h.symm.trans (hedge _).2.2) Sum.inl_ne_inr
  have hfin : Finite (E ⊕ W) := .of_surjective M.edge M.edge_surjective
  refine ⟨{ split := fun v => c (.inl v, 2), leg := fun v i => leg v (π v i), next := next
            boundarySplit := fun w => c (.inr w, 0), boundaryLeg := bleg
            finite_edge := .sum_left W
            existsUnique_end := fun e b => ?_ }, π, rfl, fun v i => ?_, fun v i => hleg _ _, hbleg⟩
  · obtain ⟨d, hd, hb⟩ : ∃ d, M.edge d = .inl e ∧ c d = b := by
      obtain ⟨d, hd⟩ := M.edge_surjective (.inl e)
      by_cases h : c d = b
      · exact ⟨d, hd, h⟩
      · exact ⟨M.flip d, ((M.edge_eq_iff _ _).2 (.inr (M.flip_flip d).symm)).trans hd,
          (hc d).trans (Bool.eq_not_of_ne (Ne.symm h)).symm⟩
    obtain ⟨x, rfl⟩ := hsurj hd
    refine ⟨x, ⟨Sum.inl.inj ((hδE x).symm.trans hd), (hδc x).symm.trans hb⟩, fun y ⟨h₁, h₂⟩ => ?_⟩
    rcases (M.edge_eq_iff (δ x) (δ y)).1 (hd.trans ((hδE y).trans (congrArg _ h₁)).symm) with h | h
    · exact halfEdge_injective π h
    · have := (hδc y).trans h₂
      rw [h, hc, hb] at this
      exact absurd this (Bool.not_ne_self b)
  · rw [hb]
    refine congrArg (Prod.mk _) ?_
    cases h : b v <;> cases h' : c (.inl v, 2) <;> simp [π, h, h'] <;> abel

/-- **Every trivalent graph is a lattice.** Let a trivalent graph on a closed oriented surface be
given, with bulk vertices `V` and boundary vertices `W`; at a boundary vertex there are, clockwise,
a bulk edge, the boundary edge that goes out and the one that comes in. Then the bulk edges have
directions for which the graph is a lattice; its plaquettes and the boundary circles are the faces
of the graph. -/
theorem SurfaceLattice.exists_of_combinatorialMap
    (hrot : ∀ w i, M.rot (.inr w, i) = (.inr w, i - 1)) :
    ∃ (L : StringNet.SurfaceLattice V W E) (π : V → Equiv.Perm (Fin 3))
      (f : L.Plaquette ⊕ Quotient (Equiv.Perm.SameCycle.setoid L.next) ≃ F), L.next = next ∧
      (∀ v i, M.rot (.inl v, π v i) = (.inl v, π v (if L.split v then i - 1 else i + 1))) ∧
      (∀ v i, M.edge (.inl v, π v i) = .inl (L.leg v i)) ∧
      (∀ w, M.edge (.inr w, 0) = .inl (L.boundaryLeg w)) ∧
      (∀ v i, M.face (.inl v, π v i) =
        f (.inl (L.plaquetteAt (.inl (L.leg v i, if i = 0 then !L.split v else L.split v))))) ∧
      (∀ w, M.face (.inr w, 0) =
        f (.inl (L.plaquetteAt (.inl (L.boundaryLeg w, L.boundarySplit w))))) ∧
      ∀ w, M.face (.inr w, 1) = f (.inl (L.plaquetteAt (.inr w))) ∧
        M.face (.inr w, 2) = f (.inr (Quotient.mk _ w)) := by
  obtain ⟨L, π, rfl, h₁, h₂, h₃⟩ := exists_directions M next hv hedge
  obtain ⟨M', -, k₁, k₂, k₃, k₄, k₅, k₆⟩ := SurfaceLattice.exists_combinatorialMap L
  let φ : Equiv.Perm ((V ⊕ W) × Fin 3) := Equiv.prodShear (.refl _) (Sum.elim π fun _ => .refl _)
  obtain ⟨f, hf⟩ := exists_faceEquiv (M := M) (M' := M') φ (by
    rintro ⟨v | w, i⟩
    · exact (h₁ v i).trans (congrArg φ (k₁ v i)).symm
    · exact (hrot w i).trans (congrArg φ (k₂ w i)).symm) (by
    rintro ⟨v | w, i⟩
    · exact (h₂ v i).trans (k₃ v i).symm
    · obtain ⟨w, rfl⟩ := L.next.surjective w
      fin_cases i
      · exact (h₃ _).trans (k₄ _).1.symm
      · exact (hedge _).2.1.trans (k₄ _).2.1.symm
      · exact (hedge _).2.2.trans (k₄ _).2.2.symm)
  exact ⟨L, π, f, rfl, h₁, h₂, h₃, fun v i => (hf (.inl v, i)).trans (congrArg f (k₅ v i)),
    fun w => (hf (.inr w, 0)).trans (congrArg f (k₆ w).1),
    fun w => ⟨(hf (.inr w, 1)).trans (congrArg f (k₆ w).2.1),
      (hf (.inr w, 2)).trans (congrArg f (k₆ w).2.2)⟩⟩

/-- **Every regular trivalent graph is a regular lattice**: the statement for all graphs, for one in
which no face is on both sides of a bulk edge. -/
theorem BoundaryLattice.exists_of_combinatorialMap
    (hrot : ∀ w i, M.rot (.inr w, i) = (.inr w, i - 1))
    (hreg : ∀ d e, M.edge d = .inl e → M.face (M.flip d) ≠ M.face d) :
    ∃ (L : StringNet.BoundaryLattice V W E) (π : V → Equiv.Perm (Fin 3))
      (f : L.Plaquette ⊕ Quotient (Equiv.Perm.SameCycle.setoid L.next) ≃ F), L.next = next ∧
      (∀ v i, M.rot (.inl v, π v i) = (.inl v, π v (if L.split v then i - 1 else i + 1))) ∧
      (∀ v i, M.edge (.inl v, π v i) = .inl (L.leg v i)) ∧
      (∀ w, M.edge (.inr w, 0) = .inl (L.boundaryLeg w)) ∧
      (∀ v i, M.face (.inl v, π v i) =
        f (.inl (L.plaquetteAt (.inl (L.leg v i, if i = 0 then !L.split v else L.split v))))) ∧
      (∀ w, M.face (.inr w, 0) =
        f (.inl (L.plaquetteAt (.inl (L.boundaryLeg w, L.boundarySplit w))))) ∧
      ∀ w, M.face (.inr w, 1) = f (.inl (L.plaquetteAt (.inr w))) ∧
        M.face (.inr w, 2) = f (.inr (Quotient.mk _ w)) := by
  obtain ⟨L, π, f, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    SurfaceLattice.exists_of_combinatorialMap M next hv hedge hrot
  have hE (x) : M.edge (halfEdge π x) = .inl (endEdgeOf L.leg L.boundaryLeg x) := by
    rcases x with ⟨v, i⟩ | w
    exacts [h₂ _ _, h₃ _]
  have hF (x) : M.face (halfEdge π x) = f (.inl (L.plaquetteAt (.inl
      (endEdgeOf L.leg L.boundaryLeg x, leavesOf L.split L.boundarySplit x)))) := by
    rcases x with ⟨v, i⟩ | w
    exacts [h₄ _ _, h₅ _]
  refine ⟨{ split := L.split, leg := L.leg, boundarySplit := L.boundarySplit
            boundaryLeg := L.boundaryLeg, next := L.next, finite_edge := L.finite_edge
            existsUnique_end := L.existsUnique_end
            left_ne_right := fun e h => ?_ }, π, f, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨x, ⟨rfl, hx⟩, -⟩ := L.existsUnique_end e true
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := L.existsUnique_end (endEdgeOf L.leg L.boundaryLeg x) false
  have hxy : M.face (halfEdge π y) = M.face (halfEdge π x) := by
    rw [hF, hF, hy, hx, hy']
    exact congrArg (fun p => f (.inl p)) (Quot.eqvGen_sound h).symm
  rcases (M.edge_eq_iff _ _).1 ((hE x).trans ((hE y).trans (congrArg _ hy)).symm) with h | h
  · rw [halfEdge_injective π h, hx] at hy'
    simp at hy'
  · exact hreg _ _ (hE x) (h ▸ hxy)

end Checks
