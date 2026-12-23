import Canon.CombinatorialMap.Basic
import Canon.StringNet.GappedBoundary.Model.Lattice
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases

/-!
# The surface of a lattice with boundary

A lattice with boundary is given by its incidences. Here it is shown to be a trivalent graph on an
oriented surface: with the cyclic order of the legs at every vertex it is a combinatorial map of a
closed surface, whose faces are the plaquettes and one disc for every boundary circle.

## Main results

* `Checks.SurfaceLattice.exists_combinatorialMap`: the closed surface of a lattice.
* `Checks.BoundaryLattice.exists_combinatorialMap`: the same for a regular lattice.
-/

open StringNet
open StringNet.BoundaryLattice (endEdgeOf leavesOf cornerSidesOf SidesMeetOf)
open StringNet.SurfaceLattice (cornerSides)

namespace Checks

variable {V W E : Type*}

namespace SurfaceLattice

variable (L : StringNet.SurfaceLattice V W E)

/-- The ends of the bulk edges: the edge at an end, and whether the edge leaves it. -/
theorem exists_ends : ∃ f : V × Fin 3 ⊕ W ≃ E × Bool, ∀ x,
    f x = (endEdgeOf L.leg L.boundaryLeg x, leavesOf L.split L.boundarySplit x) :=
  ⟨Equiv.ofBijective _ ⟨fun _ _ h =>
    (L.existsUnique_end _ _).unique ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩ ⟨rfl, rfl⟩,
    fun p => by
      obtain ⟨x, ⟨h₁, h₂⟩, -⟩ := L.existsUnique_end p.1 p.2
      exact ⟨x, Prod.ext h₁ h₂⟩⟩, fun _ => rfl⟩

/-- A function that a permutation of a finite set does not change is constant on its cycles. -/
theorem eq_of_sameCycle {α β : Type*} [Finite α] {σ : Equiv.Perm α} {f : α → β}
    (hf : ∀ a, f (σ a) = f a) {a b : α} (h : σ.SameCycle a b) : f a = f b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ← ih ⟨n, by simp⟩]

/-- **The surface of a lattice.** A lattice with boundary is a graph on a closed oriented surface
whose faces are the plaquettes and a disc for every boundary circle, a cycle of `next`. There are
three half-edges at every vertex. At a bulk vertex they are the legs, which follow each other
counterclockwise as drawn; at a boundary vertex they are the bulk edge, the boundary edge that
goes out and the one that comes in, in clockwise order. The plaquette of a side is the face on that
side. -/
theorem exists_combinatorialMap [Finite V] [Finite W] :
    ∃ M : CombinatorialMapB ((V ⊕ W) × Fin 3) (V ⊕ W) (E ⊕ W)
        (L.Plaquette ⊕ Quotient (Equiv.Perm.SameCycle.setoid L.next)),
      (∀ d, M.vert d = d.1) ∧
      (∀ v i, M.rot (.inl v, i) = (.inl v, if L.split v then i - 1 else i + 1)) ∧
      (∀ w i, M.rot (.inr w, i) = (.inr w, i - 1)) ∧
      (∀ v i, M.edge (.inl v, i) = .inl (L.leg v i)) ∧
      (∀ w, M.edge (.inr w, 0) = .inl (L.boundaryLeg w) ∧ M.edge (.inr w, 1) = .inr w ∧
        M.edge (.inr (L.next w), 2) = .inr w) ∧
      (∀ v i, M.face (.inl v, i) =
        .inl (L.plaquetteAt (.inl (L.leg v i, if i = 0 then !L.split v else L.split v)))) ∧
      ∀ w, M.face (.inr w, 0) = .inl (L.plaquetteAt (.inl (L.boundaryLeg w, L.boundarySplit w))) ∧
        M.face (.inr w, 1) = .inl (L.plaquetteAt (.inr w)) ∧
        M.face (.inr w, 2) = .inr (Quotient.mk _ w) := by
  obtain ⟨f, hf⟩ := exists_ends L
  -- the half-edges, as edges with a direction
  let cap : V × Fin 3 ⊕ W → (V ⊕ W) × Fin 3 :=
    Sum.elim (fun x => (.inl x.1, x.2)) fun w => (.inr w, 0)
  let g₀ : (V ⊕ W) × Fin 3 → (E ⊕ W) × Bool := fun d => match d with
    | (.inl v, i) => (.inl (f (.inl (v, i))).1, (f (.inl (v, i))).2)
    | (.inr w, 0) => (.inl (f (.inr w)).1, (f (.inr w)).2)
    | (.inr w, 1) => (.inr w, true)
    | (.inr w, 2) => (.inr (L.next.symm w), false)
  let g₁ : (E ⊕ W) × Bool → (V ⊕ W) × Fin 3 := fun p => match p with
    | (.inl e, b) => cap (f.symm (e, b))
    | (.inr w, true) => (.inr w, 1)
    | (.inr w, false) => (.inr (L.next w), 2)
  have hcap : ∀ x, g₀ (cap x) = (.inl (f x).1, (f x).2) := by rintro (⟨v, i⟩ | w) <;> rfl
  let g : (V ⊕ W) × Fin 3 ≃ (E ⊕ W) × Bool :=
    { toFun := g₀
      invFun := g₁
      left_inv := by
        rintro ⟨v | w, i⟩
        · simp [g₀, g₁, cap]
        · fin_cases i <;> simp [g₀, g₁, cap]
      right_inv := by
        rintro ⟨e | w, _ | _⟩
        · exact (hcap _).trans (by simp)
        · exact (hcap _).trans (by simp)
        · simp [g₀, g₁]
        · rfl }
  let flip : Equiv.Perm ((V ⊕ W) × Fin 3) :=
    (g.trans ((Equiv.refl _).prodCongr Equiv.boolNot)).trans g.symm
  let rot : Equiv.Perm ((V ⊕ W) × Fin 3) := Equiv.prodShear (Equiv.refl _) fun x =>
    Sum.elim (fun v => if L.split v then Equiv.subRight 1 else Equiv.addRight 1)
      (fun _ => Equiv.subRight 1) x
  -- the face on the left of an edge with a direction
  let F : (E ⊕ W) × Bool → L.Plaquette ⊕ Quotient (Equiv.Perm.SameCycle.setoid L.next) :=
    fun p => match p with
    | (.inl e, b) => .inl (L.plaquetteAt (.inl (e, b)))
    | (.inr w, true) => .inl (L.plaquetteAt (.inr w))
    | (.inr w, false) => .inr (Quotient.mk _ w)
  let S : Side W E → (E ⊕ W) × Bool := Sum.elim (fun p => (.inl p.1, p.2)) fun w => (.inr w, true)
  have hS : ∀ s, F (S s) = .inl (L.plaquetteAt s) := by rintro (⟨e, b⟩ | w) <;> rfl
  have hflip : ∀ d, g (flip d) = ((g d).1, !(g d).2) := fun d => g.apply_symm_apply _
  have hff : ∀ d, flip (flip d) = d := fun d => g.injective (by simp [hflip])
  have hg : ∀ v i, g (.inl v, i) = (.inl (L.leg v i), if i = 0 then !L.split v else L.split v) :=
    fun v i => by
      change (Sum.inl (f (.inl (v, i))).1, (f (.inl (v, i))).2) = _
      rw [hf]
      rfl
  have hg' : ∀ w, g (.inr w, 0) = (.inl (L.boundaryLeg w), L.boundarySplit w) := fun w => by
    change (Sum.inl (f (.inr w)).1, (f (.inr w)).2) = _
    rw [hf]
    rfl
  have hg₁ : ∀ w, g (.inr w, 1) = (.inr w, true) := fun _ => rfl
  have hg₂ : ∀ w, g (.inr w, 2) = (.inr (L.next.symm w), false) := fun _ => rfl
  have hrot : ∀ v i, rot⁻¹ (.inl v, i) = (.inl v, if L.split v then i + 1 else i - 1) :=
    fun v i => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      cases hs : L.split v <;> simp [rot, hs]
  have hrot' : ∀ w i, rot⁻¹ (.inr w, i) = (.inr w, i + 1) := fun w i => by
    rw [Equiv.Perm.inv_eq_iff_eq]
    simp [rot]
  -- the corners lie between a half-edge and the next one in clockwise order
  have hv : ∀ v, ∃ π : Equiv.Perm (Fin 3), ∀ i,
      (S (L.cornerSides (.inl (v, π i))).1 = g (flip (.inl v, i)) ∧
        S (L.cornerSides (.inl (v, π i))).2 = g (rot⁻¹ (.inl v, i))) ∨
      (S (L.cornerSides (.inl (v, π i))).2 = g (flip (.inl v, i)) ∧
        S (L.cornerSides (.inl (v, π i))).1 = g (rot⁻¹ (.inl v, i))) := fun v => by
    have n : (-1 : Fin 3) = 2 := by decide
    cases hs : L.split v
    · refine ⟨Equiv.addRight 1, fun i => ?_⟩
      fin_cases i <;> simp [hflip, hrot, hg, hs, S, cornerSides, cornerSidesOf, n]
    · refine ⟨Equiv.subRight 1, fun i => ?_⟩
      fin_cases i <;> simp [hflip, hrot, hg, hs, S, cornerSides, cornerSidesOf, n]
  have hw : ∀ w, S (L.cornerSides (.inr (w, L.boundarySplit w))).1 = g (rot⁻¹ (.inr w, 2)) ∧
      S (L.cornerSides (.inr (w, L.boundarySplit w))).2 = g (flip (.inr w, 2)) := fun w => by
    simp [hflip, hrot', S, cornerSides, cornerSidesOf, hg', hg₂]
  have hw' : ∀ w, S (L.cornerSides (.inr (w, !L.boundarySplit w))).1 = g (flip (.inr w, 0)) ∧
      S (L.cornerSides (.inr (w, !L.boundarySplit w))).2 = g (rot⁻¹ (.inr w, 0)) := fun w => by
    simp [hflip, hrot', S, cornerSides, cornerSidesOf, hg', hg₁]
  have hq : ∀ c, F (S (L.cornerSides c).1) = F (S (L.cornerSides c).2) := fun c => by
    rw [hS, hS]
    exact congrArg Sum.inl (Quot.sound ⟨c, rfl⟩)
  have hinv : ∀ x, F (g (rot⁻¹ x)) = F (g (flip x)) := by
    rintro ⟨v | w, i⟩
    · obtain ⟨π, hπ⟩ := hv v
      rcases hπ i with h | h <;> rw [← h.1, ← h.2]
      exacts [(hq _).symm, hq _]
    · match i with
      | 0 => rw [← (hw' w).1, ← (hw' w).2, hq]
      | 1 =>
        rw [hflip, hrot']
        exact congrArg Sum.inr (Quotient.sound ⟨1, L.next.apply_symm_apply w⟩)
      | 2 => rw [← (hw w).1, ← (hw w).2, hq]
  let P : Equiv.Perm ((V ⊕ W) × Fin 3) := rot⁻¹ * flip
  have hP : ∀ d, F (g (P d)) = F (g d) := fun d => by
    rw [Equiv.Perm.mul_apply, hinv, hff]
  -- half-edges with one face on the left are on one cycle
  have hcyc : ∀ x, P.SameCycle (flip x) (rot⁻¹ x) := fun x => ⟨1, by simp [P, hff]⟩
  have hside : ∀ s t, Relation.EqvGen
      (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) s t →
      P.SameCycle (g.symm (S s)) (g.symm (S t)) := fun s t h => by
    induction h with
    | rel s t h =>
      obtain ⟨c, hc⟩ := h
      have hc' : L.cornerSides c = (s, t) := hc
      rcases c with ⟨v, j⟩ | ⟨w, b⟩
      · obtain ⟨π, hπ⟩ := hv v
        obtain ⟨i, rfl⟩ := π.surjective j
        have h := hπ i
        rw [hc'] at h
        rcases h with h | h <;> rw [h.1, h.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exacts [hcyc _, (hcyc _).symm]
      · by_cases hb : L.boundarySplit w = b
        · have h := hw w
          rw [hb, hc'] at h
          rw [h.1, h.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (hcyc _).symm
        · have h := hw' w
          rw [← Bool.eq_not_of_ne (Ne.symm hb), hc'] at h
          rw [h.1, h.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hcyc _
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hhole : ∀ w w', L.next.SameCycle w w' →
      P.SameCycle (g.symm (.inr w, false)) (g.symm (.inr w', false)) := fun w w' h => by
    have step : ∀ u, P.SameCycle (g.symm (.inr (L.next u), false)) (g.symm (.inr u, false)) :=
      fun u => by
        have h := hcyc (.inr (L.next u), 1)
        have h₁ : flip (.inr (L.next u), 1) = g.symm (.inr (L.next u), false) := by
          rw [Equiv.eq_symm_apply, hflip, hg₁]
          rfl
        have h₂ : rot⁻¹ (.inr (L.next u), 1) = g.symm (.inr u, false) := by
          rw [Equiv.eq_symm_apply, hrot']
          exact (hg₂ _).trans (by rw [Equiv.symm_apply_apply])
        rwa [h₁, h₂] at h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact .refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih ⟨n, by simp⟩).trans (step _).symm
  have hrot₁ : ∀ d, (rot d).1 = d.1 := fun d => rfl
  refine ⟨{ rot := rot, flip := flip, vert := Prod.fst, edge := fun d => (g d).1
            face := fun d => F (g d), flip_flip := hff
            flip_ne := fun d h => ?_
            vert_surjective := fun x => ⟨(x, 0), rfl⟩
            edge_surjective := fun e => ⟨g.symm (e, true), by simp⟩
            face_surjective := ?_
            vert_eq_iff := fun d d' => ⟨fun h => ?_, fun h => ?_⟩
            edge_eq_iff := fun d d' => ⟨fun h => ?_, fun h => ?_⟩
            face_eq_iff := fun d d' => ⟨fun h => ?_, fun h => ?_⟩ },
    fun _ => rfl, fun v i => ?_, fun w i => ?_, fun v i => ?_, fun w => ⟨?_, rfl, ?_⟩,
    fun v i => ?_, fun w => ⟨?_, rfl, ?_⟩⟩
  · exact Bool.not_ne_self _ (Prod.mk.inj ((hflip d).symm.trans (congrArg g h))).2
  · rintro (p | h)
    · obtain ⟨s, rfl⟩ := Quot.exists_rep p
      exact ⟨g.symm (S s), (congrArg F (g.apply_symm_apply _)).trans (hS s)⟩
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep h
      exact ⟨g.symm (.inr w, false), congrArg F (g.apply_symm_apply (.inr w, false))⟩
  · obtain ⟨x, i⟩ := d
    obtain ⟨y, j⟩ := d'
    obtain rfl : x = y := h
    have step : ∀ i, rot.SameCycle (x, i) (x, i + 1) := fun i => by
      rcases x with v | w
      · cases hs : L.split v
        · exact ⟨1, by simp [rot, hs]⟩
        · exact ⟨-1, by simp [hrot, hs]⟩
      · exact ⟨-1, by simp [hrot']⟩
    obtain rfl | rfl | rfl := (by decide : ∀ i j : Fin 3, i = j ∨ i + 1 = j ∨ j + 1 = i) i j
    exacts [.refl _ _, step _, (step _).symm]
  · exact eq_of_sameCycle (f := Prod.fst) (fun _ => rfl) h
  · by_cases hb : (g d').2 = (g d).2
    · exact .inl (g.injective (Prod.ext h.symm hb))
    · refine .inr (g.injective ?_)
      rw [hflip]
      exact Prod.ext h.symm (Bool.eq_not_of_ne hb)
  · rcases h with rfl | rfl
    · rfl
    · rw [hflip]
  · have key : ∀ p p', F p = F p' → P.SameCycle (g.symm p) (g.symm p') := by
      have hs : ∀ p, (∃ s, p = S s) ∨ ∃ w, p = (.inr w, false) := by
        rintro ⟨e | w, b⟩
        · exact .inl ⟨.inl (e, b), rfl⟩
        · cases b
          exacts [.inr ⟨w, rfl⟩, .inl ⟨.inr w, rfl⟩]
      intro p p' h
      rcases hs p with ⟨s, rfl⟩ | ⟨w, rfl⟩ <;> rcases hs p' with ⟨t, rfl⟩ | ⟨w', rfl⟩
      · rw [hS, hS] at h
        exact hside s t (Quot.eqvGen_exact (Sum.inl.inj h))
      · exact absurd ((hS s).symm.trans h) Sum.inl_ne_inr
      · exact absurd (h.trans (hS t)) Sum.inr_ne_inl
      · exact hhole w w' (Quotient.exact (Sum.inr.inj h))
    simpa using key _ _ h
  · exact eq_of_sameCycle (f := fun d => F (g d)) hP h
  · cases hs : L.split v <;> simp [rot, hs]
  · rfl
  · exact congrArg Prod.fst (hg v i)
  · exact congrArg Prod.fst (hg' w)
  · exact (congrArg Prod.fst (hg₂ (L.next w))).trans (by rw [Equiv.symm_apply_apply])
  · exact congrArg F (hg v i)
  · exact congrArg F (hg' w)
  · exact congrArg Sum.inr (Quotient.sound ⟨1, L.next.apply_symm_apply w⟩)

end SurfaceLattice

/-- **The surface of a regular lattice**: the statement for all lattices, for one in which no
plaquette is on both sides of an edge. -/
theorem BoundaryLattice.exists_combinatorialMap (L : StringNet.BoundaryLattice V W E) [Finite V]
    [Finite W] :
    ∃ M : CombinatorialMapB ((V ⊕ W) × Fin 3) (V ⊕ W) (E ⊕ W)
        (L.Plaquette ⊕ Quotient (Equiv.Perm.SameCycle.setoid L.next)),
      (∀ d, M.vert d = d.1) ∧
      (∀ v i, M.rot (.inl v, i) = (.inl v, if L.split v then i - 1 else i + 1)) ∧
      (∀ w i, M.rot (.inr w, i) = (.inr w, i - 1)) ∧
      (∀ v i, M.edge (.inl v, i) = .inl (L.leg v i)) ∧
      (∀ w, M.edge (.inr w, 0) = .inl (L.boundaryLeg w) ∧ M.edge (.inr w, 1) = .inr w ∧
        M.edge (.inr (L.next w), 2) = .inr w) ∧
      (∀ v i, M.face (.inl v, i) =
        .inl (L.plaquetteAt (.inl (L.leg v i, if i = 0 then !L.split v else L.split v)))) ∧
      ∀ w, M.face (.inr w, 0) = .inl (L.plaquetteAt (.inl (L.boundaryLeg w, L.boundarySplit w))) ∧
        M.face (.inr w, 1) = .inl (L.plaquetteAt (.inr w)) ∧
        M.face (.inr w, 2) = .inr (Quotient.mk _ w) :=
  SurfaceLattice.exists_combinatorialMap
    { split := L.split, leg := L.leg, boundarySplit := L.boundarySplit
      boundaryLeg := L.boundaryLeg, next := L.next, finite_vertex := L.finite_vertex
      finite_boundaryVertex := L.finite_boundaryVertex, finite_edge := L.finite_edge
      existsUnique_end := L.existsUnique_end }

end Checks
