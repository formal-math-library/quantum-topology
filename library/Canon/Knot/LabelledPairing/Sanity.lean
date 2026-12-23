/-
Sphere faces, represented types and pairings: examples and values.
-/
import Canon.Knot.LabelledPairing
import Canon.Lemmas.LabelledGraph.Pairing
import Canon.Lemmas.LabelledGraph.Trefoil
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Examples of paired labelled graphs

* The loop at one vertex has two discs as faces on the sphere.
* Two crossed loops at one vertex have a single face, so they lie on a torus and not on the sphere.
* Two vertices of opposite signs joined by two edges have two discs as faces, and no type is
  represented: across a disc the sign of the vertex changes and the label does not.
* The standard diagram of the trefoil is a graph on the sphere with five faces.
* Two opposite vertices joined with a twist have faces that see two neighbouring intervals.
* The two ends of one edge, as the vertices of a graph with one label, are paired with the loop.
* A graph on a torus beside one on a sphere satisfies Euler's formula with separate faces, but
  its faces are not joined.
* Paired graphs on two spheres may have a type that no face represents, and paired graphs, the
  first on a torus, may have one without a Scharlemann cycle in the second.
-/

namespace Knot.LabelledGraph.PairingExamples

open Knot Knot.LabelledGraph

/-- The endpoints at which a corner starts and the corner itself determine each other. -/
theorem boundaryStep_ccwCorner {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (d : V × ZMod m) :
    Γ.boundaryStep (Γ.ccwCorner d) = Γ.cwCorner (Γ.partner d) := by
  have h : Γ.cornerEndpoint (Γ.ccwCorner d) = d := Γ.cornerEndpoint.apply_symm_apply d
  simp [boundaryStep, precedingCorner, h]

/-- A face map is constant along the boundary walks. -/
theorem face_boundaryStep {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} (h : Γ.IsFaceMap face) (c : V × ZMod m) :
    face (Γ.boundaryStep c) = face c := by
  obtain ⟨d, rfl⟩ : ∃ d, Γ.ccwCorner d = c :=
    ⟨Γ.cornerEndpoint c, Γ.cornerEndpoint.symm_apply_apply c⟩
  rw [boundaryStep_ccwCorner, h d]

/-- A face all of whose corners lie on one boundary walk has characteristic one. -/
theorem faceEuler_eq_one {V F : Type} {m : ℕ} (Γ : LabelledGraph V m) {face : V × ZMod m → F}
    {f : F} (c : V × ZMod m) (hc : face c = f)
    (h : ∀ c', face c' = f → Γ.boundaryStep.SameCycle c c') : Γ.faceEuler face f = 1 := by
  have he : Γ.boundaryWalks face f = {{x | Γ.boundaryStep.SameCycle c x}} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    ext x
    exact ⟨(h c' hc').trans, (h c' hc').symm.trans⟩
  simp [faceEuler, he]

/-- A face with a corner and finitely many corners has characteristic at most one. -/
theorem faceEuler_le_one {V F : Type} {m : ℕ} [Finite (V × ZMod m)] (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} (c : V × ZMod m) : Γ.faceEuler face (face c) ≤ 1 := by
  have : (Γ.boundaryWalks face (face c)).Nonempty := ⟨_, c, rfl, rfl⟩
  have := this.ncard_pos (Set.toFinite _)
  rw [faceEuler]
  omega

/-- A face of characteristic one has a single boundary walk. -/
theorem sameCycle_of_faceEuler {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} {f : F} (hf : Γ.faceEuler face f = 1) {c c' : V × ZMod m}
    (hc : face c = f) (hc' : face c' = f) : Γ.boundaryStep.SameCycle c c' := by
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.1
    (show (Γ.boundaryWalks face f).ncard = 1 by rw [faceEuler] at hf; omega)
  have h1 : {x | Γ.boundaryStep.SameCycle c x} ∈ Γ.boundaryWalks face f := ⟨c, hc, rfl⟩
  have h2 : {x | Γ.boundaryStep.SameCycle c' x} ∈ Γ.boundaryWalks face f := ⟨c', hc', rfl⟩
  rw [hS, Set.mem_singleton_iff] at h1 h2
  exact (Set.ext_iff.1 (h1.trans h2.symm) c').2 (Equiv.Perm.SameCycle.refl _ _)

/-- The two sides of a loop, united, are an annulus: their characteristic is zero. -/
theorem faceEuler_annulus (Γ : LabelledGraph Unit 2) (hp : ∀ d, Γ.partner d = (d.1, d.2 + 1))
    (hs : ∀ v, Γ.vertexSign v = 1) : Γ.faceEuler (fun _ => ()) () = 0 := by
  have hfix : ∀ c, Γ.boundaryStep c = c := fun c => by
    simp [boundaryStep, precedingCorner, cornerEndpoint, cwCorner, hp, hs]
  have hw : ∀ c : Unit × ZMod 2,
      {x | Γ.boundaryStep.SameCycle c x} = ({c} : Set (Unit × ZMod 2)) := fun c => by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => (Equiv.Perm.SameCycle.eq_of_left h (hfix c)).symm,
      fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩
  have he : Γ.boundaryWalks (fun _ => ()) () = {{((), 0)}, {((), 1)}} := by
    ext S
    simp only [boundaryWalks, hw, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, true_and,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨v, i⟩, rfl⟩
      fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [faceEuler, he, Set.ncard_pair (by simp)]
  norm_num

/-- On the sphere the loop bounds two discs. -/
theorem exists_isSphereFaceMap_loop : ∃ (Γ : LabelledGraph Unit 2),
    (∀ f, Γ.faceEuler (fun c => c.2) f = 1) ∧ Γ.IsSphereFaceMap (fun c => c.2) := by
  let Γ : LabelledGraph Unit 2 :=
    { partner :=
      { toFun := fun d => (d.1, d.2 + 1)
        invFun := fun d => (d.1, d.2 + 1)
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun _ => 1
      labelSign := fun i => if i = 0 then 1 else -1
      parity_rule := by decide }
  have he : ∀ f, Γ.faceEuler (fun c => c.2) f = 1 := fun f =>
    faceEuler_eq_one Γ ((), f) rfl fun c hc => by
      obtain rfl : c = ((), f) := Prod.ext rfl hc
      exact Equiv.Perm.SameCycle.refl _ _
  have h10 : Γ.SameRegion (fun c => c.2) ∅ 1 0 :=
    Relation.EqvGen.rel _ _ ⟨((), 1), by simp, rfl, rfl⟩
  refine ⟨Γ, he, ⟨inferInstance, by unfold IsFaceMap; decide, fun i => ⟨((), i), rfl⟩,
    fun ⟨_, i⟩ ⟨_, j⟩ => ?_, by simp [he, Nat.card_eq_fintype_card]⟩⟩
  fin_cases i <;> fin_cases j
  exacts [Relation.EqvGen.refl _, h10.symm, h10, Relation.EqvGen.refl _]

/-- Two crossed loops at a vertex have no faces on the sphere with one face. -/
theorem not_isSphereFaceMap_crossedLoops (Γ : LabelledGraph Unit 4) :
    ¬ Γ.IsSphereFaceMap (fun _ => ()) := by
  intro h
  have h1 : Γ.faceEuler (fun _ => ()) PUnit.unit ≤ 1 := faceEuler_le_one Γ ((), 0)
  have h2 := h.euler_formula
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_unit,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h2
  push_cast at h2
  omega

/-- The loop on the sphere does not have a face without corners. -/
theorem not_isSphereFaceMap_extraFace (Γ : LabelledGraph Unit 2) :
    ¬ Γ.IsSphereFaceMap (fun c => some c.2) := by
  intro h
  obtain ⟨c, hc⟩ := h.surjective none
  exact Option.some_ne_none _ hc

/-- The two sides of a loop are not one face of the sphere. -/
theorem not_isSphereFaceMap_oneFace (Γ : LabelledGraph Unit 2) :
    ¬ Γ.IsSphereFaceMap (fun _ => ()) := by
  intro h
  have h1 : Γ.faceEuler (fun _ => ()) PUnit.unit ≤ 1 := faceEuler_le_one Γ ((), 0)
  have h2 := h.euler_formula
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_unit,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h2
  push_cast at h2
  omega

/-- Infinitely many corners are not those of a graph on the sphere. -/
theorem not_isSphereFaceMap_infinite {V F : Type} {m : ℕ} [Fintype F] [Infinite V] [NeZero m]
    (Γ : LabelledGraph V m) (face : V × ZMod m → F) : ¬ Γ.IsSphereFaceMap face :=
  fun h => have := h.finite
    Finite.false (α := V) (have := Finite.prod_left (α := V) (ZMod m); this)

/-- A face map must agree along the edges, even where the count is right: three faces of the two
parallel edges, one of them meeting both boundary walks, are not those of a sphere. -/
theorem not_isSphereFaceMap_split (Γ : LabelledGraph Bool 2)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, i))
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) :
    ¬ Γ.IsSphereFaceMap (fun c => if c = (true, 0) ∨ c = (false, 1) then none else some c.1) := by
  intro h
  have := h.isFaceMap (true, 0)
  simp [ccwCorner, cwCorner, hp, hs] at this

/-- Two vertices of opposite signs joined by two edges bound two discs. -/
theorem isSphereFaceMap_bigon (Γ : LabelledGraph Bool 2)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, i))
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) :
    Γ.IsSphereFaceMap (fun c => c.2) := by
  have he : ∀ f, Γ.faceEuler (fun c => c.2) f = 1 := fun f =>
    faceEuler_eq_one Γ (true, f) rfl fun c hc => by
      obtain ⟨v, i⟩ := c
      obtain rfl : i = f := hc
      cases v
      · exact ⟨1, by simp [boundaryStep, precedingCorner, cornerEndpoint, cwCorner, hp, hs]⟩
      · exact Equiv.Perm.SameCycle.refl _ _
  have h10 : Γ.SameRegion (fun c => c.2) ∅ 1 0 :=
    Relation.EqvGen.rel _ _ ⟨(true, 1), by simp, by simp [ccwCorner, hs], by simp [cwCorner, hs]⟩
  refine ⟨inferInstance, fun ⟨v, i⟩ => ?_, fun i => ⟨(true, i), rfl⟩, fun ⟨_, i⟩ ⟨_, j⟩ => ?_,
    by simp [he, Nat.card_eq_fintype_card]⟩
  · cases v <;> simp [ccwCorner, cwCorner, hp, hs]
  · fin_cases i <;> fin_cases j
    exacts [Relation.EqvGen.refl _, h10.symm, h10, Relation.EqvGen.refl _]

/-- One disc with two boundary walks is not a face of the sphere: its corners would not be
joined through its boundary. -/
theorem not_isSphereFaceMap_twoWalks (Γ : LabelledGraph Bool 2)
    (hp : ∀ v i, Γ.partner (v, i) = (v, i + 1)) (hs : ∀ v, Γ.vertexSign v = 1) :
    ¬ Γ.IsSphereFaceMap (fun c => c.2) := by
  intro h
  have hfix : ∀ c, Γ.boundaryStep c = c := fun c => by
    simp [boundaryStep, precedingCorner, cornerEndpoint, cwCorner, hp, hs]
  have h2 := h.euler_formula
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_bool] at h2
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide)] at h2
  have h0 := faceEuler_le_one Γ (face := fun c => c.2) (true, (0 : ZMod 2))
  have h1 := faceEuler_le_one Γ (face := fun c => c.2) (true, (1 : ZMod 2))
  push_cast at h2
  dsimp only at h0 h1
  have h' := sameCycle_of_faceEuler Γ (f := (0 : ZMod 2))
    (show Γ.faceEuler (fun c => c.2) 0 = 1 by omega) (c := (true, 0)) (c' := (false, 0)) rfl rfl
  exact absurd (h'.eq_of_left (hfix _)) (by decide)

/-- When the vertices are joined by edges, the faces on the sphere are the discs bounded by the
walks, and the numbers of vertices, edges and faces satisfy Euler's formula. -/
theorem isSphereFaceMap_iff_of_connected {V F : Type} {m : ℕ} [Fintype F] [NeZero m] [Finite V]
    (Γ : LabelledGraph V m) (face : V × ZMod m → F)
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w) :
    Γ.IsSphereFaceMap face ↔ Function.Surjective face ∧
      (∀ c c', face c = face c' ↔ Γ.boundaryStep.SameCycle c c') ∧
        2 * Nat.card V + 2 * Fintype.card F = Nat.card (V × ZMod m) + 4 :=
  LabelledGraph.isSphereFaceMap_iff_of_connected hΓ

/-- The faces of a bicubic map on the sphere have three colours, different across each edge. -/
theorem exists_colour_bicubic {V F : Type} [Fintype F] (Γ : LabelledGraph V 3)
    (face : V × ZMod 3 → F) (h : Γ.IsSphereFaceMap face)
    (hΓ : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i j, Γ.partner (a, i) = (b, j)) v w)
    (hp : ∀ d, (Γ.partner d).2 = d.2) :
    ∃ colour : F → ZMod 3, ∀ d,
      colour (face (Γ.ccwCorner d)) ≠ colour (face (Γ.cwCorner d)) := by
  obtain ⟨colour, hc⟩ := h.exists_colour hΓ hp
  refine ⟨colour, fun ⟨v, i⟩ => ?_⟩
  rw [hc, hc]
  by_cases hv : Γ.vertexSign v = 1 <;> simp only [ccwCorner, cwCorner, hv, if_true, if_false]
  exacts [by revert i; decide, by revert i; decide]

/-- The standard diagram of the trefoil on the sphere: three crossings, six arcs and five regions.
The two regions outside the braid represent every type, and a bigon those with equal signs on the
opposite intervals that it sees. -/
theorem exists_trefoil : ∃ (Γ : LabelledGraph (ZMod 3) 4) (face : ZMod 3 × ZMod 4 → Bool ⊕ ZMod 3),
    (∀ v i, Γ.partner (v, i) = (if i = 2 ∨ i = 3 then v + 1 else v - 1, 3 - i)) ∧
      Γ.IsSphereFaceMap face ∧
        ∀ τ f, Γ.IsRepresentedBy face τ f ↔ f.isLeft ∨ τ 0 = τ 2 :=
  ⟨trefoil, trefoilFace, fun _ _ => rfl, isSphereFaceMap_trefoil, isRepresentedBy_trefoil_iff⟩

/-- Crossed loops on a torus beside two loops on a sphere: with all faces separate Euler's
formula holds, and only the faces are not joined. -/
theorem exists_formula_not_connected : ∃ (Γ : LabelledGraph Bool 4) (face : Bool × ZMod 4 → ZMod 4),
    Γ.IsFaceMap face ∧ Function.Surjective face ∧
      2 * (Nat.card Bool : ℤ) - Nat.card (Bool × ZMod 4) + 2 * ∑ f, Γ.faceEuler face f = 4 ∧
      ¬ Γ.IsSphereFaceMap face := by
  let Γ : LabelledGraph Bool 4 :=
    { partner :=
      { toFun := fun d => (d.1, if d.1 then d.2 + 2 else
          if d.2 = 0 ∨ d.2 = 2 then d.2 + 1 else d.2 - 1)
        invFun := fun d => (d.1, if d.1 then d.2 + 2 else
          if d.2 = 0 ∨ d.2 = 2 then d.2 + 1 else d.2 - 1)
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun _ => 1
      labelSign := fun i => if i = 0 ∨ i = 3 then 1 else -1
      parity_rule := by decide }
  let face : Bool × ZMod 4 → ZMod 4 := fun c => if c.1 then 3 else if c.2 = 3 then 1 else c.2
  have he : ∀ f, Γ.faceEuler face f = 1 := fun f => by
    refine faceEuler_eq_one Γ (decide (f = 3), if f = 3 then 0 else f) ?_ ?_
    · revert f; decide
    · revert f; decide +kernel
  refine ⟨Γ, face, by unfold IsFaceMap; decide, by unfold Function.Surjective; decide,
    by simp [he, Nat.card_eq_fintype_card], fun h => ?_⟩
  have key : ∀ a b, Γ.SameRegion face ∅ a b → decide (a = 3) = decide (b = 3) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨d, -, rfl, rfl⟩ := hr
      revert d
      decide
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact absurd (key _ _ (h.connected (true, 0) (false, 0))) (by decide)

/-- On the sphere both faces of the loop represent every type. -/
theorem isRepresentedBy_loop (Γ : LabelledGraph Unit 2) (τ : ZMod 2 → ℤˣ) (f : ZMod 2) :
    Γ.IsRepresentedBy (fun c => c.2) τ f := by
  refine ⟨faceEuler_eq_one Γ ((), f) rfl fun c hc => ?_, fun c c' hc hc' => ?_⟩
  · obtain rfl : c = ((), f) := Prod.ext rfl hc
    exact Equiv.Perm.SameCycle.refl _ _
  · obtain rfl : c = c' := Prod.ext rfl (hc.trans hc'.symm)
    rfl

/-- An annular face represents no type, though all its corners have one sign. -/
theorem not_isRepresentedBy_annulus (Γ : LabelledGraph Unit 2)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 1)) (hs : ∀ v, Γ.vertexSign v = 1) :
    ¬ Γ.IsRepresentedBy (fun _ => ()) (fun _ => 1) () :=
  fun h => by
    have h' := h.1
    rw [faceEuler_annulus Γ hp hs] at h'
    exact zero_ne_one h'

/-- The discs between two vertices of opposite signs joined by equal labels represent no type. -/
theorem not_isRepresentedBy_bigon (Γ : LabelledGraph Bool 2)
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) (τ : ZMod 2 → ℤˣ) (f : ZMod 2) :
    ¬ Γ.IsRepresentedBy (fun c => c.2) τ f := by
  intro h
  have h' := h.2 (true, f) (false, f) rfl rfl
  simp only [hs] at h'
  rcases Int.units_eq_one_or (τ f) with u | u <;> simp [u] at h'

/-- Between a positive and a negative vertex joined with a twist, the face `f` sees the interval
after the label `f` at one and the next interval at the other, and represents a type whose signs
differ there. -/
theorem isRepresentedBy_twistedTheta_iff (Γ : LabelledGraph Bool 3)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if v then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) (τ : ZMod 3 → ℤˣ) (f : ZMod 3) :
    Γ.IsRepresentedBy (fun c => if c.1 then c.2 else c.2 - 1) τ f ↔ τ (f + 1) = -τ f := by
  have hc : ∀ c : Bool × ZMod 3, (if c.1 then c.2 else c.2 - 1) = f →
      c = (true, f) ∨ c = (false, f + 1) := by revert f; decide
  have he : Γ.faceEuler (fun c => if c.1 then c.2 else c.2 - 1) f = 1 :=
    faceEuler_eq_one Γ (true, f) rfl fun c h => by
      rcases hc c h with rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · refine ⟨1, ?_⟩
        simp [boundaryStep, precedingCorner, cornerEndpoint, cwCorner, hp, hs]
  constructor
  · intro h
    have h' := h.2 (true, f) (false, f + 1) rfl (by simp)
    rw [hs, hs] at h'
    simpa [eq_comm, neg_eq_iff_eq_neg] using h'
  · intro h
    refine ⟨he, fun c c' h1 h2 => ?_⟩
    rcases hc c h1 with rfl | rfl <;> rcases hc c' h2 with rfl | rfl <;> simp [hs, h]

/-- A type and its negative are represented by the same faces. -/
theorem isRepresentedBy_neg {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) (τ : ZMod m → ℤˣ) (f : F) :
    Γ.IsRepresentedBy face (fun i => -τ i) f ↔ Γ.IsRepresentedBy face τ f := by
  simp [IsRepresentedBy]

/-- A loop and the graph of two vertices joined by one edge have the same edges. -/
theorem exists_pairing : ∃ (Γ : LabelledGraph Unit 2) (Γ' : LabelledGraph Bool 1),
    ∃ P : Pairing Γ Γ', Function.Injective P.label ∧ P.shift = 0 :=
  ⟨{ partner :=
      { toFun := fun d => (d.1, d.2 + 1)
        invFun := fun d => (d.1, d.2 + 1)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun _ => 1
     labelSign := fun i => if i = 0 then 1 else -1
     parity_rule := by decide },
   { partner :=
      { toFun := fun d => (!d.1, d.2)
        invFun := fun d => (!d.1, d.2)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun v => if v then 1 else -1
     labelSign := fun _ => 1
     parity_rule := by decide },
   { endpoint :=
      { toFun := fun d => (decide (d.2 = 0), 0)
        invFun := fun d => ((), if d.1 then 0 else 1)
        left_inv := by decide
        right_inv := by decide }
     endpoint_partner := by decide
     label := fun i => decide (i = 0)
     fst_endpoint := by decide
     vertexSign_label := by decide
     shift := 0
     periodic_label := fun i => by simp
     exists_nsmul_of_label_eq := fun i j h => ⟨0, by revert h; revert i j; decide⟩
     label' := fun _ => ()
     fst_endpoint_symm := by decide
     vertexSign_label' := by decide
     shift' := 0
     periodic_label' := fun _ => rfl
     exists_nsmul_of_label'_eq := fun i j _ => ⟨0, Subsingleton.elim _ _⟩ },
   by decide, rfl⟩

/-- A label has the sign of the vertex that it names: a loop whose label `0` is positive is paired
with a single edge in such a way that `0` names the end `true` exactly when that end is positive. -/
theorem exists_pairing_loop_iff (Γ : LabelledGraph Unit 2) (Γ' : LabelledGraph Bool 1)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 1)) (hp' : ∀ d, Γ'.partner d = (!d.1, d.2))
    (hv : ∀ v, Γ.vertexSign v = 1) (hl : Γ.labelSign 0 = 1) (hl' : ∀ j, Γ'.labelSign j = 1) :
    (∃ P : Pairing Γ Γ', P.label 0 = true) ↔ Γ'.vertexSign true = 1 := by
  constructor
  · rintro ⟨P, hP⟩
    rw [← hP, P.vertexSign_label, hl]
  · intro h
    have h1 := Γ.parity_rule ((), 0)
    have h2 := Γ'.parity_rule (true, 0)
    simp only [hp, hp', hv, hl, hl', h, one_mul, mul_one, zero_add, Bool.not_true] at h1 h2
    exact ⟨{
      endpoint :=
        { toFun := fun d => (decide (d.2 = 0), 0)
          invFun := fun d => ((), if d.1 then 0 else 1)
          left_inv := by decide
          right_inv := by decide }
      endpoint_partner := fun d => by
        rw [hp, hp']
        revert d
        decide
      label := fun i => decide (i = 0)
      fst_endpoint := fun _ => rfl
      vertexSign_label := fun i => by
        obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
        exacts [h.trans hl.symm, h2.trans h1.symm]
      shift := 0
      periodic_label := fun i => by simp
      exists_nsmul_of_label_eq := fun i j h => ⟨0, by revert h; revert i j; decide⟩
      label' := fun _ => ()
      fst_endpoint_symm := fun _ => rfl
      vertexSign_label' := fun j => by rw [hv, hl']
      shift' := 0
      periodic_label' := fun _ => rfl
      exists_nsmul_of_label'_eq := fun i j _ => ⟨0, Subsingleton.elim _ _⟩ }, rfl⟩

variable {V W : Type} {m n : ℕ} {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n}

/-- The parity rule: an edge joins vertices of one sign in one of the graphs exactly when it joins
vertices of opposite signs in the other. -/
theorem vertexSign_partner_eq_iff (P : Pairing Γ Γ') (d : V × ZMod m) :
    Γ.vertexSign (Γ.partner d).1 = Γ.vertexSign d.1 ↔
      Γ'.vertexSign (Γ'.partner (P.endpoint d)).1 = -Γ'.vertexSign (P.endpoint d).1 :=
  P.vertexSign_partner_eq_iff d

/-- Two boundary circles, one at a vertex of either graph, cross equally often seen from either. -/
theorem card_label_eq (P : Pairing Γ Γ') (v : V) (w : W) :
    Nat.card {i // P.label i = w} = Nat.card {j // P.label' j = v} :=
  P.card_label_eq v w

/-- If any two of the boundary circles cross `Δ` times, each vertex of either graph has `Δ`
endpoints for each vertex of the other, and `Δ` is the number of times that the labels repeat. -/
theorem eq_addOrderOf_mul_card [NeZero m] [NeZero n] (P : Pairing Γ Γ') :
    m = addOrderOf P.shift * Nat.card W ∧ n = addOrderOf P.shift * Nat.card V :=
  P.eq_addOrderOf_mul_card

/-- A function with the period of a pairing is a function of the labels. -/
theorem eq_of_label_eq (P : Pairing Γ Γ') {α : Type} {f : ZMod m → α}
    (hf : Function.Periodic f P.shift) {i j : ZMod m} (h : P.label i = P.label j) :
    f i = f j := by
  obtain ⟨k, rfl⟩ := P.exists_nsmul_of_label_eq i j h
  exact (hf.nsmul k i).symm

/-- The labels repeat after the shift. -/
theorem label_add_nsmul_shift (P : Pairing Γ Γ') (i : ZMod m) (k : ℕ) :
    P.label (i + k • P.shift) = P.label i :=
  P.periodic_label.nsmul k i

/-- The first graph labels the second: a position of the second graph names a vertex of the
first, so that has at most as many vertices as there are positions. -/
theorem card_le (P : Pairing Γ Γ') [NeZero m] [NeZero n] : Nat.card V ≤ n := by
  have hsurj : Function.Surjective P.label' := fun v =>
    ⟨(P.endpoint (v, 0)).2, by rw [← P.fst_endpoint_symm, Equiv.symm_apply_apply]⟩
  simpa using Nat.card_le_card_of_surjective _ hsurj

/-- A function with the period of the second graph's labels is a function of those labels. -/
theorem eq_of_label'_eq (P : Pairing Γ Γ') {α : Type} {f : ZMod n → α}
    (hf : Function.Periodic f P.shift') {i j : ZMod n} (h : P.label' i = P.label' j) :
    f i = f j := by
  obtain ⟨k, rfl⟩ := P.exists_nsmul_of_label'_eq i j h
  exact (hf.nsmul k i).symm

/-- Paired graphs on two spheres with a type that no face represents: the bigon of two opposite
vertices and the graph of two loops, where each loop is a Scharlemann cycle. -/
theorem exists_pairing_unrepresented : ∃ (Γ : LabelledGraph Bool 2) (Γ' : LabelledGraph (ZMod 2) 2)
    (P : Pairing Γ Γ'), Γ.IsSphereFaceMap (fun c => c.2) ∧ P.shift = 0 ∧
      ∀ τ f, ¬ Γ.IsRepresentedBy (fun c => c.2) τ f := by
  let Γ : LabelledGraph Bool 2 :=
    { partner :=
      { toFun := fun d => (!d.1, d.2)
        invFun := fun d => (!d.1, d.2)
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun v => if v then 1 else -1
      labelSign := fun _ => 1
      parity_rule := by decide }
  let Γ' : LabelledGraph (ZMod 2) 2 :=
    { partner :=
      { toFun := fun d => (d.1, d.2 + 1)
        invFun := fun d => (d.1, d.2 + 1)
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun _ => 1
      labelSign := fun j => if j = 0 then 1 else -1
      parity_rule := by decide }
  exact ⟨Γ, Γ',
    { endpoint :=
      { toFun := fun d => (d.2, if d.1 then 0 else 1)
        invFun := fun d => (decide (d.2 = 0), d.1)
        left_inv := by decide
        right_inv := by decide }
      endpoint_partner := by decide
      label := id
      fst_endpoint := by decide
      vertexSign_label := by decide
      shift := 0
      periodic_label := fun i => by simp
      exists_nsmul_of_label_eq := fun i j h => ⟨0, by simpa using h.symm⟩
      label' := fun j => decide (j = 0)
      fst_endpoint_symm := by decide
      vertexSign_label' := by decide
      shift' := 0
      periodic_label' := fun i => by simp
      exists_nsmul_of_label'_eq := fun i j h => ⟨0, by revert h; revert i j; decide⟩ },
    isSphereFaceMap_bigon Γ (fun _ _ => rfl) (fun _ => rfl), rfl,
    fun τ f => not_isRepresentedBy_bigon Γ (fun _ => rfl) τ f⟩

/-- The sphere cannot be left out: paired graphs, the first on a torus with its two boundary walks
as faces, both discs, the second in the plane, have a type that no face represents and no
Scharlemann cycle. -/
theorem exists_pairing_torus_without_scharlemann : ∃ (Γ : LabelledGraph Bool 4)
    (Γ' : LabelledGraph (ZMod 4) 2) (P : Pairing Γ Γ') (face : Bool × ZMod 4 → Bool)
    (τ : ZMod 4 → ℤˣ),
    Γ.IsFaceMap face ∧ (∀ f, Γ.faceEuler face f = 1) ∧ ¬ Γ.IsSphereFaceMap face ∧
      Function.Periodic τ P.shift ∧ (∀ f, ¬ Γ.IsRepresentedBy face τ f) ∧
      Γ'.CyclesSeparate (fun c => c.2) ∧
      (∀ c c' : ZMod 4 × ZMod 2, Γ'.SameRegion (fun c => c.2) ∅ c.2 c'.2) ∧
      ∀ (p : ℕ) (v : ZMod p → ZMod 4) (i : ZMod 2),
        ¬ Γ'.IsScharlemannCycle (fun c => c.2) Set.univ v i := by
  let π : ZMod 4 × ZMod 2 → ZMod 4 × ZMod 2 := fun d =>
    (if d.1 = 0 then (if d.2 = 0 then 2 else 3) else if d.1 = 1 then (if d.2 = 0 then 2 else 3)
      else if d.1 = 2 then (if d.2 = 0 then 0 else 1) else (if d.2 = 0 then 0 else 1),
     if d.1 = 0 ∨ d.1 = 2 then 0 else 1)
  let Γ : LabelledGraph Bool 4 :=
    { partner :=
      { toFun := fun d => (decide ((π (d.2, if d.1 then 0 else 1)).2 = 0),
          (π (d.2, if d.1 then 0 else 1)).1)
        invFun := fun d => (decide ((π (d.2, if d.1 then 0 else 1)).2 = 0),
          (π (d.2, if d.1 then 0 else 1)).1)
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun v => if v then 1 else -1
      labelSign := fun i => if i = 1 ∨ i = 2 then 1 else -1
      parity_rule := by decide }
  let Γ' : LabelledGraph (ZMod 4) 2 :=
    { partner :=
      { toFun := π
        invFun := π
        left_inv := by decide
        right_inv := by decide }
      partner_partner := by decide
      vertexSign := fun w => if w = 1 ∨ w = 2 then 1 else -1
      labelSign := fun j => if j = 0 then 1 else -1
      parity_rule := by decide }
  let face : Bool × ZMod 4 → Bool := fun c =>
    decide (c = (true, 0) ∨ c = (true, 1) ∨ c = (false, 2) ∨ c = (false, 1))
  have he : ∀ f, Γ.faceEuler face f = 1 := fun f =>
    faceEuler_eq_one Γ (if f then (true, 0) else (true, 2)) (by revert f; decide)
      (by revert f; decide +kernel)
  refine ⟨Γ, Γ',
    { endpoint :=
      { toFun := fun d => (d.2, if d.1 then 0 else 1)
        invFun := fun d => (decide (d.2 = 0), d.1)
        left_inv := by decide
        right_inv := by decide }
      endpoint_partner := by decide
      label := id
      fst_endpoint := by decide
      vertexSign_label := by decide
      shift := 0
      periodic_label := fun i => by simp
      exists_nsmul_of_label_eq := fun i j h => ⟨0, by simpa using h.symm⟩
      label' := fun j => decide (j = 0)
      fst_endpoint_symm := by decide
      vertexSign_label' := by decide
      shift' := 0
      periodic_label' := fun i => by simp
      exists_nsmul_of_label'_eq := fun i j h => ⟨0, by revert h; revert i j; decide⟩ },
    face, fun _ => -1, by unfold IsFaceMap; decide, he, fun h => ?_, fun _ => rfl, ?_,
    ⟨by unfold IsFaceMap; decide, ?_⟩, ?_, ?_⟩
  · have := h.euler_formula
    simp [he, Nat.card_eq_fintype_card] at this
  · rintro f ⟨-, h⟩
    have key : ∀ f : Bool, ∃ c c' : Bool × ZMod 4, face c = f ∧ face c' = f ∧
        Γ.vertexSign c.1 * -1 ≠ Γ.vertexSign c'.1 * -1 := by decide
    obtain ⟨c, c', hc, hc', hne⟩ := key f
    exact hne (h c c' hc hc')
  · intro p _ d hd
    let q : ZMod 4 → Prop := fun u => ∃ k, (d k).1 = u
    have hcov : ∀ k j, ∃ l, ((d k).1, j) = d l ∨ ((d k).1, j) = π (d l) := fun k j => by
      have hin : (π (d (k - 1))).1 = (d k).1 := by
        simpa [Γ'] using hd.2.1 (k - 1)
      have hne : π (d (k - 1)) ≠ d k := by simpa [Γ'] using hd.2.2 (k - 1)
      by_cases hj : (d k).2 = j
      · exact ⟨k, Or.inl (by rw [← hj])⟩
      · refine ⟨k - 1, Or.inr (Prod.ext hin.symm ?_)⟩
        have h2 : (π (d (k - 1))).2 ≠ (d k).2 := fun e => hne (Prod.ext hin e)
        have key : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → c = a := by decide
        exact key _ _ _ h2 hj
    have hstep : ∀ u, q u → ∀ j, q (π (u, j)).1 := by
      rintro u ⟨k, rfl⟩ j
      obtain ⟨l, e | e⟩ := hcov k j
      · exact ⟨l + 1, by rw [e]; exact (hd.2.1 l).symm⟩
      · refine ⟨l, ?_⟩
        rw [e, show π (π (d l)) = d l from Γ'.partner_partner (d l)]
    have hall : ∀ u, q u := by
      have h0 : q 0 := by
        have hu : q (d 0).1 := ⟨0, rfl⟩
        have key : ∀ u : ZMod 4, u = 0 ∨ ∃ i, (π (u, i)).1 = 0 ∨
            ∃ j, (π ((π (u, i)).1, j)).1 = 0 := by decide
        rcases key (d 0).1 with e | ⟨i, e | ⟨j, e⟩⟩
        · rwa [e] at hu
        · exact e ▸ hstep _ hu i
        · exact e ▸ hstep _ (hstep _ hu i) j
      intro u
      have key : ∀ u : ZMod 4, u = 0 ∨ ∃ i, (π (0, i)).1 = u ∨
          ∃ j, (π ((π (0, i)).1, j)).1 = u := by decide
      rcases key u with rfl | ⟨i, e | ⟨j, e⟩⟩
      · exact h0
      · exact e ▸ hstep _ h0 i
      · exact e ▸ hstep _ (hstep _ h0 i) j
    refine ⟨fun f => decide (f = 0), fun e => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · obtain ⟨k, hk⟩ := hall e.1
      obtain ⟨l, hl⟩ := hcov k e.2
      exact ⟨l, by rwa [hk] at hl⟩
    · have key : ∀ e : ZMod 4 × ZMod 2, decide ((Γ'.ccwCorner e).2 = 0) ≠
          decide ((Γ'.cwCorner e).2 = 0) := by decide
      exact key e
  · have h10 : Γ'.SameRegion (fun c => c.2) ∅ 1 0 :=
      Relation.EqvGen.rel _ _ ⟨(1, 1), by simp, rfl, rfl⟩
    rintro ⟨_, i⟩ ⟨_, j⟩
    fin_cases i <;> fin_cases j
    exacts [Relation.EqvGen.refl _, h10.symm, h10, Relation.EqvGen.refl _]
  · intro p v i h
    have h1 := h.2.2.2.2.2.1 0
    have h2 := h.2.2.2.2.2.1 1
    rw [zero_add] at h1
    have key : ∀ a b c : ZMod 4, ∀ i : ZMod 2,
        π (a, i + 1) = (b, i) → π (b, i + 1) = (c, i) → False := by decide
    exact key _ _ _ i h1 h2

end Knot.LabelledGraph.PairingExamples
