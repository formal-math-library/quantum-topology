/-
A planar algebra that sees the regions of planar arc diagrams.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.BarNatan.RegionRadial

/-!
# What a planar arc diagram lets see from its outer circle

An example of operations of planar arc diagrams that depend on the regions of the diagrams and
not only on their wiring diagrams.  An element of `BarNatan.Visible k` records, for a picture in
a disk with `k` marked points on its boundary, which pieces of the boundary border one region of
the picture, and which of them border a region that contains a mark.  A planar arc diagram acts
on such records by gluing the regions of the pictures placed into its holes to its own regions.

## Main definitions

* `BarNatan.Visible`: the records.
* `BarNatan.PlanarArcCode.visible`: the operation of a record of the regions of a planar arc
  diagram on them.
* `BarNatan.PlanarArcDiagram.visible`: the operation of a planar arc diagram on them.
* `BarNatan.visibleAlgebra`: the planar algebra that they form.

## Main results

* `BarNatan.PlanarArcCode.visible_iso`: the operation does not depend on the names of the
  closed arcs and of the regions.
* `BarNatan.PlanarArcCode.visible_radial`: radial diagrams act as identities.
* `BarNatan.PlanarArcCode.visible_subst`: placing diagrams into the holes of a diagram
  composes the operations.
-/

namespace BarNatan

/-- What a picture in a disk with `k` marked points on its boundary lets see from outside.  The
pieces of the boundary are labelled by `Option (Fin k)`: `some q` is the piece between the
marked points `q` and `q + 1`, counterclockwise, and `none` is the piece that carries the base
point, which is the piece `some (k - 1)` when `k` is positive.  The record tells which pieces
border one region of the picture, and which pieces border a region that contains a mark. -/
@[ext]
structure Visible (k : ℕ) where
  /-- Two pieces of the boundary border one region. -/
  rel : Option (Fin k) → Option (Fin k) → Prop
  /-- The region at a piece of the boundary contains a mark. -/
  mark : Option (Fin k) → Prop
  /-- Bordering one region is an equivalence relation. -/
  equiv : Equivalence rel
  /-- Pieces bordering one region see the same marks. -/
  mark_congr : ∀ a b, rel a b → (mark a ↔ mark b)
  /-- The base point lies on the piece after the last marked point. -/
  base : ∀ q : Fin k, (q : ℕ) + 1 = k → rel none (some q)

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The region of a diagram at a piece of its outer circle. -/
def outerRegion (D : PlanarArcCode ι ks k) : Option (Fin k) → Fin D.regions
  | none => D.base none
  | some q => D.region (Sum.inl q)

/-- The region of a diagram at the piece of the boundary of the hole `i` that meets the piece
`a` of the outer circle of a diagram placed into this hole. -/
def holeRegion (D : PlanarArcCode ι ks k) (i : ι) : Option (Fin (ks i)) → Fin D.regions
  | none => D.base (some i)
  | some p => D.region (Sum.inr ⟨i, finRotate (ks i) p⟩)

/-- One step between the regions of a diagram and the pieces of the boundaries of its holes: a
region borders a piece of the boundary of a hole, or two pieces of the boundary of one hole
border one region of the picture placed there. -/
inductive VisibleStep (D : PlanarArcCode ι ks k) (x : ∀ i, Visible (ks i)) :
    Fin D.regions ⊕ (Σ i, Option (Fin (ks i))) → Fin D.regions ⊕ (Σ i, Option (Fin (ks i))) → Prop
  | seam (i : ι) (a : Option (Fin (ks i))) :
      VisibleStep D x (Sum.inl (D.holeRegion i a)) (Sum.inr ⟨i, a⟩)
  | input (i : ι) (a b : Option (Fin (ks i))) :
      (x i).rel a b → VisibleStep D x (Sum.inr ⟨i, a⟩) (Sum.inr ⟨i, b⟩)

/-- The operation of a planar arc diagram on the records of what pictures let see: two pieces of
the outer circle border one region of the picture obtained by placing pictures into the holes
when their regions in the diagram are joined by a chain of steps, and a piece of the outer circle
sees a mark when its region is joined to a piece of the boundary of a hole that sees a mark. -/
def visible (D : PlanarArcCode ι ks k) (x : ∀ i, Visible (ks i)) : Visible k where
  rel a b := Relation.EqvGen (D.VisibleStep x) (Sum.inl (D.outerRegion a))
    (Sum.inl (D.outerRegion b))
  mark a := ∃ i b, (x i).mark b ∧
    Relation.EqvGen (D.VisibleStep x) (Sum.inl (D.outerRegion a)) (Sum.inr ⟨i, b⟩)
  equiv := ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩
  mark_congr a b h := by
    constructor
    · rintro ⟨i, c, hc, h1⟩
      exact ⟨i, c, hc, .trans _ _ _ (.symm _ _ h) h1⟩
    · rintro ⟨i, c, hc, h1⟩
      exact ⟨i, c, hc, .trans _ _ _ h h1⟩
  base q hq := by
    have h := D.region_base.1 q hq
    simp only [outerRegion, h]
    exact .refl _


/-- A map that sends the steps of one relation to chains of steps of another relation sends
chains to chains. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.EqvGen p (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen p (f a) (f b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A map that carries the steps of one relation to steps of another carries the generated
equivalence relation to the generated equivalence relation. -/
theorem eqvGen_of_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) :=
  eqvGen_map f (fun a b h => .rel _ _ (hf a b h)) h

/-- A function that is constant along the steps of a relation is constant along the generated
equivalence relation. -/
theorem eq_of_eqvGen_of_const {α β : Type*} {r : α → α → Prop} (f : α → β)
    (hf : ∀ a b, r a b → f a = f b) {a b : α} (h : Relation.EqvGen r a b) : f a = f b := by
  induction h with
  | rel a b h => exact hf a b h
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Renaming the regions renames the regions at the pieces of the outer circle. -/
theorem IsRenaming.outerRegion_eq {D D' : PlanarArcCode ι ks k}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    (r : D.IsRenaming D' eL eR) (a : Option (Fin k)) :
    D'.outerRegion a = eR (D.outerRegion a) := by
  cases a with
  | none => exact r.base none
  | some q => exact r.region (Sum.inl q)

/-- Renaming the regions renames the regions at the pieces of the boundaries of the holes. -/
theorem IsRenaming.holeRegion_eq {D D' : PlanarArcCode ι ks k}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    (r : D.IsRenaming D' eL eR) (i : ι) (a : Option (Fin (ks i))) :
    D'.holeRegion i a = eR (D.holeRegion i a) := by
  cases a with
  | none => exact r.base (some i)
  | some p => exact r.region (Sum.inr ⟨i, finRotate (ks i) p⟩)

/-- Renaming the regions carries the steps of one record to the steps of the other. -/
theorem IsRenaming.visibleStep {D D' : PlanarArcCode ι ks k}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    (r : D.IsRenaming D' eL eR) (x : ∀ i, Visible (ks i))
    (u v : Fin D.regions ⊕ (Σ i, Option (Fin (ks i)))) (h : D.VisibleStep x u v) :
    D'.VisibleStep x (Sum.map eR id u) (Sum.map eR id v) := by
  cases h with
  | seam i a =>
    rw [Sum.map_inl, ← r.holeRegion_eq i a]
    exact .seam i a
  | input i a b hab => exact .input i a b hab

/-- Renaming the regions back carries the steps of the second record to the steps of the
first. -/
theorem IsRenaming.visibleStep_symm {D D' : PlanarArcCode ι ks k}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    (r : D.IsRenaming D' eL eR) (x : ∀ i, Visible (ks i))
    (u v : Fin D'.regions ⊕ (Σ i, Option (Fin (ks i)))) (h : D'.VisibleStep x u v) :
    D.VisibleStep x (Sum.map eR.symm id u) (Sum.map eR.symm id v) := by
  cases h with
  | seam i a =>
    rw [Sum.map_inl, r.holeRegion_eq i a, Equiv.symm_apply_apply]
    exact .seam i a
  | input i a b hab => exact .input i a b hab

/-- The operation does not depend on the names of the closed arcs and of the regions. -/
theorem visible_iso {D D' : PlanarArcCode ι ks k} (h : D.Iso D') (x : ∀ i, Visible (ks i)) :
    D.visible x = D'.visible x := by
  obtain ⟨eL, eR, r⟩ := h
  have hto : ∀ u v, Relation.EqvGen (D.VisibleStep x) u v →
      Relation.EqvGen (D'.VisibleStep x) (Sum.map eR id u) (Sum.map eR id v) :=
    fun u v => eqvGen_of_map (Sum.map eR id) (r.visibleStep x)
  have hfrom : ∀ u v, Relation.EqvGen (D'.VisibleStep x) u v →
      Relation.EqvGen (D.VisibleStep x) (Sum.map eR.symm id u) (Sum.map eR.symm id v) :=
    fun u v => eqvGen_of_map (Sum.map eR.symm id) (r.visibleStep_symm x)
  ext a b
  · constructor
    · intro hab
      have h1 := hto _ _ hab
      rw [Sum.map_inl, Sum.map_inl, ← r.outerRegion_eq, ← r.outerRegion_eq] at h1
      exact h1
    · intro hab
      have h1 := hfrom _ _ hab
      rw [Sum.map_inl, Sum.map_inl, r.outerRegion_eq, r.outerRegion_eq, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h1
      exact h1
  · constructor
    · rintro ⟨i, c, hc, h1⟩
      have h2 := hto _ _ h1
      rw [Sum.map_inl, ← r.outerRegion_eq] at h2
      exact ⟨i, c, hc, h2⟩
    · rintro ⟨i, c, hc, h1⟩
      have h2 := hfrom _ _ h1
      rw [Sum.map_inl, r.outerRegion_eq, Equiv.symm_apply_apply] at h2
      exact ⟨i, c, hc, h2⟩

/-- The rotation of the marked points of a circle carries the last marked point to the first
one. -/
theorem finRotate_eq_of_val_add_one_eq : ∀ {k : ℕ} (p z : Fin k), (z : ℕ) = 0 →
    (p : ℕ) + 1 = k → finRotate k p = z
  | n + 1, p, z, hz, hp => by
    have h0 : z = 0 := Fin.ext hz
    have h1 : p = Fin.last n := Fin.ext (by simpa using hp)
    rw [h0, h1, finRotate_last]

/-- Only the last marked point of a circle is carried to the first one by the rotation. -/
theorem val_add_one_eq_of_finRotate_eq : ∀ {k : ℕ} (p z : Fin k), (z : ℕ) = 0 →
    finRotate k p = z → (p : ℕ) + 1 = k
  | n + 1, p, z, hz, hp => by
    have h0 : z = 0 := Fin.ext hz
    rw [h0, ← finRotate_last] at hp
    rw [(finRotate (n + 1)).injective hp]
    simp

/-- In a diagram with the radial wiring diagram, the region at a piece of the outer circle is
the region at the piece of the boundary of the hole that faces it. -/
theorem outerRegion_eq_holeRegion_of_radial {k : ℕ}
    (D : PlanarArcCode (Fin 1) (fun _ => k) k) (h : D.toArcDiagram = ArcDiagram.radial k)
    (a : Option (Fin k)) : D.outerRegion a = D.holeRegion 0 a := by
  have hpair : ∀ z, D.toArcDiagram.pair z = (ArcDiagram.radial k).pair z := fun z => by rw [h]
  have hsome : ∀ q : Fin k, D.region (Sum.inl q) = D.region (Sum.inr ⟨0, finRotate k q⟩) := by
    intro q
    have h1 := D.region_face (Sum.inl q)
    rw [hpair] at h1
    exact h1.symm
  cases a with
  | some q => exact hsome q
  | none =>
    show D.base none = D.base (some 0)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hloops : D.toArcDiagram.loops = 0 := by rw [h]; rfl
      have h3 := D.connected (fun r => decide (r = D.base none))
        (fun z => by
          rcases z with q | ⟨i, p⟩
          · exact q.elim0
          · exact p.elim0)
        (fun l => by
          have h4 := l.2
          omega) (D.base none) (D.base (some 0))
      simpa [eq_comm] using h3
    · have h1 := D.region_base.1 ⟨k - 1, by omega⟩ (by simp; omega)
      have h2 := D.region_base.2 0 ⟨0, hk⟩ rfl
      rw [← h1, hsome, ← h2,
        finRotate_eq_of_val_add_one_eq (k := k) ⟨k - 1, by omega⟩ ⟨0, hk⟩ rfl (by simp; omega)]

/-- For a diagram with the radial wiring diagram whose regions at the marked points are told
apart by the faces, two pieces of the boundary of the hole that border one region of the diagram
border one region in every record. -/
theorem rel_of_holeRegion_eq_of_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k)
    (hD : ∀ x y, D.region x = D.region y →
      (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm).SameCycle x y)
    (x : Visible k) (a b : Option (Fin k)) (hab : D.holeRegion 0 a = D.holeRegion 0 b) :
    x.rel a b := by
  have hnone : ∀ p : Fin k, D.base (some 0) = D.region (Sum.inr ⟨0, finRotate k p⟩) →
      x.rel none (some p) := by
    intro p hp
    rw [← D.region_base.2 0 ⟨0, p.pos⟩ rfl] at hp
    have h1 := eq_of_sameCycle_of_radial D h _ _ (hD _ _ hp)
    exact x.base p (val_add_one_eq_of_finRotate_eq p ⟨0, p.pos⟩ rfl h1.symm)
  cases a with
  | none =>
    cases b with
    | none => exact x.equiv.refl none
    | some p => exact hnone p hab
  | some p =>
    cases b with
    | none => exact x.equiv.symm (hnone p hab.symm)
    | some p' =>
      have h1 := eq_of_sameCycle_of_radial D h _ _ (hD _ _ hab)
      rw [(finRotate k).injective h1]
      exact x.equiv.refl _

/-- A diagram with the radial wiring diagram acts as the identity, given that two of its marked
points at which the same region lies are on one face. -/
theorem visible_radial_of_sameCycle {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k)
    (hD : ∀ x y, D.region x = D.region y →
      (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k * D.toArcDiagram.pairPerm).SameCycle x y)
    (x : Visible k) : D.visible (fun _ => x) = x := by
  classical
  have hseam : ∀ a : Option (Fin k), Relation.EqvGen (D.VisibleStep fun _ => x)
      (Sum.inl (D.outerRegion a)) (Sum.inr ⟨0, a⟩) := fun a => by
    rw [outerRegion_eq_holeRegion_of_radial D h a]
    exact .rel _ _ (VisibleStep.seam (D := D) (x := fun _ => x) (0 : Fin 1) a)
  let s : Setoid (Option (Fin k)) := ⟨x.rel, x.equiv⟩
  let ψ : Fin D.regions ⊕ (Σ _ : Fin 1, Option (Fin k)) → Quotient s := fun u =>
    match u with
    | Sum.inl r =>
      if hr : ∃ a, D.holeRegion 0 a = r then Quotient.mk s hr.choose else Quotient.mk s none
    | Sum.inr y => Quotient.mk s y.2
  have hψ_hole : ∀ a, ψ (Sum.inl (D.holeRegion 0 a)) = Quotient.mk s a := by
    intro a
    have hr : ∃ a', D.holeRegion 0 a' = D.holeRegion 0 a := ⟨a, rfl⟩
    show (if hr : ∃ a', D.holeRegion 0 a' = D.holeRegion 0 a then Quotient.mk s hr.choose
      else Quotient.mk s none) = _
    rw [dif_pos hr]
    exact Quotient.sound (rel_of_holeRegion_eq_of_radial D h hD x _ _ hr.choose_spec)
  have hψ_step : ∀ u v, D.VisibleStep (fun _ => x) u v → ψ u = ψ v := by
    intro u v huv
    cases huv with
    | seam i a =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hψ_hole a
    | input i a b hab => exact Quotient.sound hab
  have hψ : ∀ u v, Relation.EqvGen (D.VisibleStep fun _ => x) u v → ψ u = ψ v :=
    fun u v => eq_of_eqvGen_of_const ψ hψ_step
  have hψ_outer : ∀ a, ψ (Sum.inl (D.outerRegion a)) = Quotient.mk s a := fun a => by
    rw [outerRegion_eq_holeRegion_of_radial D h a]
    exact hψ_hole a
  ext a b
  · constructor
    · intro hab
      have h1 := hψ _ _ hab
      rw [hψ_outer, hψ_outer] at h1
      exact Quotient.exact h1
    · intro hab
      exact .trans _ _ _ (hseam a) (.trans _ _ _
        (.rel _ _ (VisibleStep.input (D := D) (x := fun _ => x) (0 : Fin 1) a b hab))
        (.symm _ _ (hseam b)))
  · constructor
    · rintro ⟨i, c, hc, h1⟩
      have h2 := hψ _ _ h1
      rw [hψ_outer] at h2
      have h3 : x.rel a c := Quotient.exact h2
      exact (x.mark_congr a c h3).2 hc
    · intro ha
      exact ⟨0, a, ha, hseam a⟩


/-- A diagram with the radial wiring diagram acts as the identity. -/
theorem visible_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (x : Visible k) : D.visible (fun _ => x) = x :=
  visible_radial_of_sameCycle D h
    (fun y z hyz => D.sameCycle_of_region_eq (ball_eq_of_radial D.toArcDiagram h y z) hyz) x

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The pieces of the boundaries of the holes of the result of placing diagrams into the holes
of a diagram, the holes being renamed along `τ`. -/
abbrev SubstInput (ls : ∀ i, κ i → ℕ) (τ : (Σ i, κ i) ≃ ι') : Type :=
  Σ c : ι', Option (Fin (ls (τ.symm c).1 (τ.symm c).2))

/-- One step between the regions of a diagram `D`, the regions of the diagrams `E i` placed into
its holes, and the pieces of the boundaries of the holes of the `E i`: a region of `D` and a
region of `E i` border the same piece of the boundary of the hole `i`; a region of `E i` borders
a piece of the boundary of one of its holes; or two pieces of the boundary of one hole border
one region of the picture placed there. -/
inductive SubstStep (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))
    (τ : (Σ i, κ i) ≃ ι') (x : ∀ i j, Visible (ls i j)) :
    SubstRegion D E ⊕ SubstInput ls τ → SubstRegion D E ⊕ SubstInput ls τ → Prop
  | seam (i : ι) (a : Option (Fin (ks i))) :
      SubstStep D E τ x (Sum.inl (Sum.inl (D.holeRegion i a)))
        (Sum.inl (Sum.inr ⟨i, (E i).outerRegion a⟩))
  | hole (c : ι') (b : Option (Fin (ls (τ.symm c).1 (τ.symm c).2))) :
      SubstStep D E τ x
        (Sum.inl (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).holeRegion (τ.symm c).2 b⟩))
        (Sum.inr ⟨c, b⟩)
  | input (c : ι') (b b' : Option (Fin (ls (τ.symm c).1 (τ.symm c).2))) :
      (x (τ.symm c).1 (τ.symm c).2).rel b b' → SubstStep D E τ x (Sum.inr ⟨c, b⟩) (Sum.inr ⟨c, b'⟩)

section Gluing

variable {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {J : SubstRegion D E → Fin F.regions}

/-- The region of the result at a piece of its outer circle is the region of `D` there. -/
theorem IsGluing.outerRegion_eq (g : IsGluing D E τ F J) (a : Option (Fin k)) :
    F.outerRegion a = J (Sum.inl (D.outerRegion a)) := by
  cases a with
  | none => exact g.base_outer
  | some q => exact g.region_outer q

/-- The region of the result at a piece of the boundary of one of its holes is the region there
of the diagram that has this hole. -/
theorem IsGluing.holeRegion_eq (g : IsGluing D E τ F J) (c : ι')
    (b : Option (Fin (ls (τ.symm c).1 (τ.symm c).2))) :
    F.holeRegion c b =
      J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).holeRegion (τ.symm c).2 b⟩) := by
  cases b with
  | none => exact g.base_hole c
  | some p => exact g.region_hole c _

/-- The region of `D` and the region of `E i` at one piece of the boundary of the hole `i` are
glued. -/
theorem IsGluing.seam_eq (g : IsGluing D E τ F J) (i : ι) (a : Option (Fin (ks i))) :
    J (Sum.inl (D.holeRegion i a)) = J (Sum.inr ⟨i, (E i).outerRegion a⟩) := by
  cases a with
  | none => exact g.seam_base i
  | some p =>
    have h := g.seam i (finRotate (ks i) p)
    have e : ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl (finRotate (ks i) p)) =
        Sum.inl p := by
      show Sum.inl ((finRotate (ks i)).symm (finRotate (ks i) p)) = Sum.inl p
      rw [Equiv.symm_apply_apply]
    rw [e] at h
    exact h

/-- Regions that are glued are joined by a chain of steps along the seams. -/
theorem IsGluing.eqvGen_of_eq (g : IsGluing D E τ F J) (x : ∀ i j, Visible (ls i j))
    {u v : SubstRegion D E} (huv : J u = J v) :
    Relation.EqvGen (SubstStep D E τ x) (Sum.inl u) (Sum.inl v) := by
  classical
  have key := g.exact
    (fun w => decide (Relation.EqvGen (SubstStep D E τ x) (Sum.inl u) (Sum.inl w))) ?_ ?_ u v huv
  · have hu : decide (Relation.EqvGen (SubstStep D E τ x) (Sum.inl u) (Sum.inl u)) = true :=
      decide_eq_true (.refl _)
    rw [key] at hu
    exact of_decide_eq_true hu
  · intro i p
    have hstep := SubstStep.seam (D := D) (E := E) (τ := τ) (x := x) i
      (some ((finRotate (ks i)).symm p))
    have e1 : D.holeRegion i (some ((finRotate (ks i)).symm p)) = D.region (Sum.inr ⟨i, p⟩) := by
      show D.region (Sum.inr ⟨i, finRotate (ks i) ((finRotate (ks i)).symm p)⟩) = _
      rw [Equiv.apply_symm_apply]
    have e2 : (E i).outerRegion (some ((finRotate (ks i)).symm p)) =
        (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p)) := rfl
    rw [e1, e2] at hstep
    exact decide_eq_decide.mpr ⟨fun h => .trans _ _ _ h (.rel _ _ hstep),
      fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ hstep))⟩
  · intro i
    have hstep := SubstStep.seam (D := D) (E := E) (τ := τ) (x := x) i none
    exact decide_eq_decide.mpr ⟨fun h => .trans _ _ _ h (.rel _ _ hstep),
      fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ hstep))⟩

/-- A chain of steps between the regions of `D` and of the `E i` and the pieces of the
boundaries of the holes gives a chain of steps of the result. -/
theorem IsGluing.visibleStep_of_substStep (g : IsGluing D E τ F J)
    (x : ∀ i j, Visible (ls i j)) {u v : SubstRegion D E ⊕ SubstInput ls τ}
    (h : Relation.EqvGen (SubstStep D E τ x) u v) :
    Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
      (Sum.map J id u) (Sum.map J id v) := by
  induction h with
  | rel u v hs =>
    cases hs with
    | seam i a =>
      show Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
        (Sum.inl (J (Sum.inl (D.holeRegion i a))))
        (Sum.inl (J (Sum.inr ⟨i, (E i).outerRegion a⟩)))
      rw [g.seam_eq]
      exact .refl _
    | hole c b =>
      show Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
        (Sum.inl (J (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).holeRegion (τ.symm c).2 b⟩)))
        (Sum.inr ⟨c, b⟩)
      rw [← g.holeRegion_eq]
      exact .rel _ _
        (VisibleStep.seam (D := F) (x := fun c => x (τ.symm c).1 (τ.symm c).2) c b)
    | input c b b' hr =>
      show Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
        (Sum.inr ⟨c, b⟩) (Sum.inr ⟨c, b'⟩)
      exact .rel _ _
        (VisibleStep.input (D := F) (x := fun c => x (τ.symm c).1 (τ.symm c).2) c b b' hr)
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A chain of steps of the result comes from a chain of steps between the regions of `D` and
of the `E i` and the pieces of the boundaries of the holes, for any regions glued to the regions
at its two ends. -/
theorem IsGluing.substStep_of_visibleStep (g : IsGluing D E τ F J)
    (x : ∀ i j, Visible (ls i j))
    {p q : Fin F.regions ⊕ SubstInput ls τ}
    (h : Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2) p q) :
    ∀ u v : SubstRegion D E ⊕ SubstInput ls τ, Sum.map J id u = p → Sum.map J id v = q →
      Relation.EqvGen (SubstStep D E τ x) u v := by
  induction h with
  | rel p q hs =>
    intro u v hu hv
    cases hs with
    | seam c b =>
      rcases u with u | u
      · rcases v with v | v
        · exact absurd hv (by simp)
        · have hu' : J u = F.holeRegion c b := Sum.inl.inj hu
          obtain rfl : v = ⟨c, b⟩ := Sum.inr.inj hv
          rw [g.holeRegion_eq] at hu'
          exact .trans _ _ _ (g.eqvGen_of_eq x hu') (.rel _ _ (SubstStep.hole c b))
      · exact absurd hu (by simp)
    | input c b b' hr =>
      rcases u with u | u
      · exact absurd hu (by simp)
      · rcases v with v | v
        · exact absurd hv (by simp)
        · obtain rfl : u = ⟨c, b⟩ := Sum.inr.inj hu
          obtain rfl : v = ⟨c, b'⟩ := Sum.inr.inj hv
          exact .rel _ _ (SubstStep.input c b b' hr)
  | refl p =>
    intro u v hu hv
    rcases u with u | u <;> rcases v with v | v
    · exact g.eqvGen_of_eq x (Sum.inl.inj (hu.trans hv.symm))
    · exact absurd (hu.trans hv.symm) (by simp)
    · exact absurd (hu.trans hv.symm) (by simp)
    · obtain rfl : u = v := Sum.inr.inj (hu.trans hv.symm)
      exact .refl _
  | symm p q _ ih =>
    intro u v hu hv
    exact .symm _ _ (ih v u hv hu)
  | trans p r q _ _ ih₁ ih₂ =>
    intro u v hu hv
    obtain ⟨w, hw⟩ : ∃ w : SubstRegion D E ⊕ SubstInput ls τ, Sum.map J id w = r := by
      rcases r with r | r
      · obtain ⟨w, hw⟩ := g.surjective r
        exact ⟨Sum.inl w, by simp [hw]⟩
      · exact ⟨Sum.inr r, rfl⟩
    exact .trans _ _ _ (ih₁ u w hu hw) (ih₂ w v hw hv)

end Gluing

/-- The piece `b` of the boundary of a hole of one of the diagrams placed into the holes, as a
piece of the boundary of a hole of the result. -/
def substInput (τ : (Σ i, κ i) ≃ ι') (s : Σ i, κ i) (b : Option (Fin (ls s.1 s.2))) :
    SubstInput ls τ :=
  ⟨τ s, cast (congrArg (fun s : Σ i, κ i => Option (Fin (ls s.1 s.2)))
    (τ.symm_apply_apply s).symm) b⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι']
  [DecidableEq ι'] in
/-- The pieces of the boundary of the hole `c` of the result are the pieces of the boundary of
the hole that is renamed to `c`. -/
theorem substInput_symm (τ : (Σ i, κ i) ≃ ι') (c : ι')
    (b : Option (Fin (ls (τ.symm c).1 (τ.symm c).2))) :
    substInput τ (τ.symm c) b = ⟨c, b⟩ :=
  Sigma.ext (τ.apply_symm_apply c) (cast_heq _ _)

/-- A region of `D` or a piece of the boundary of one of its holes, among the regions of `D`
and of the diagrams `E i`: the piece goes to the region of `E i` at it. -/
def substOuter (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))
    (τ : (Σ i, κ i) ≃ ι') :
    Fin D.regions ⊕ (Σ i, Option (Fin (ks i))) → SubstRegion D E ⊕ SubstInput ls τ
  | Sum.inl r => Sum.inl (Sum.inl r)
  | Sum.inr ⟨i, a⟩ => Sum.inl (Sum.inr ⟨i, (E i).outerRegion a⟩)

/-- A region of `E i` or a piece of the boundary of one of its holes, among the regions of `D`
and of the diagrams placed into its holes and the pieces of the boundaries of their holes. -/
def substInner (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))
    (τ : (Σ i, κ i) ≃ ι') (i : ι) :
    Fin (E i).regions ⊕ (Σ j, Option (Fin (ls i j))) → SubstRegion D E ⊕ SubstInput ls τ
  | Sum.inl r => Sum.inl (Sum.inr ⟨i, r⟩)
  | Sum.inr ⟨j, b⟩ => Sum.inr (substInput τ ⟨i, j⟩ b)

omit [Fintype ι'] [DecidableEq ι'] in
/-- A step of the diagram `E i` is a step between the regions of `D` and of the diagrams placed
into its holes and the pieces of the boundaries of their holes. -/
theorem substStep_substInner (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (x : ∀ i j, Visible (ls i j)) (i : ι)
    {p q : Fin (E i).regions ⊕ (Σ j, Option (Fin (ls i j)))}
    (h : (E i).VisibleStep (x i) p q) :
    SubstStep D E τ x (substInner D E τ i p) (substInner D E τ i q) := by
  have h1 : ∀ (s : Σ i, κ i) (b : Option (Fin (ls s.1 s.2))),
      SubstStep D E τ x (Sum.inl (Sum.inr ⟨s.1, (E s.1).holeRegion s.2 b⟩))
        (Sum.inr (substInput τ s b)) := by
    refine τ.symm.surjective.forall.mpr fun c b => ?_
    rw [substInput_symm]
    exact SubstStep.hole c b
  have h2 : ∀ (s : Σ i, κ i) (b b' : Option (Fin (ls s.1 s.2))), (x s.1 s.2).rel b b' →
      SubstStep D E τ x (Sum.inr (substInput τ s b)) (Sum.inr (substInput τ s b')) := by
    refine τ.symm.surjective.forall.mpr fun c b b' hr => ?_
    rw [substInput_symm, substInput_symm]
    exact SubstStep.input c b b' hr
  cases h with
  | seam j b => exact h1 ⟨i, j⟩ b
  | input j b b' hr => exact h2 ⟨i, j⟩ b b' hr

omit [Fintype ι'] [DecidableEq ι'] in
/-- A chain of steps of `D`, for the records of the diagrams `E i`, gives a chain of steps
between the regions of `D` and of the `E i` and the pieces of the boundaries of their holes. -/
theorem eqvGen_substOuter (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (x : ∀ i j, Visible (ls i j)) {p q : Fin D.regions ⊕ (Σ i, Option (Fin (ks i)))}
    (h : Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i)) p q) :
    Relation.EqvGen (SubstStep D E τ x) (substOuter D E τ p) (substOuter D E τ q) := by
  refine eqvGen_map _ (fun p q hs => ?_) h
  cases hs with
  | seam i a => exact .rel _ _ (SubstStep.seam i a)
  | input i a a' hr =>
    exact eqvGen_map (substInner D E τ i)
      (fun p q hs => .rel _ _ (substStep_substInner D E τ x i hs)) hr

/-- A region of `D`, a region of some `E i` or a piece of the boundary of a hole of some `E i`
is seen from `D` at a region of `D` or at a piece of the boundary of a hole of `D`: a region of
`D` at itself, and a region or piece of `E i` at the pieces of the outer circle of `E i` to whose
regions it is joined by a chain of steps of `E i`. -/
inductive SubstSeen (D : PlanarArcCode ι ks k) (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i))
    (τ : (Σ i, κ i) ≃ ι') (x : ∀ i j, Visible (ls i j)) :
    SubstRegion D E ⊕ SubstInput ls τ → Fin D.regions ⊕ (Σ i, Option (Fin (ks i))) → Prop
  | outer (r : Fin D.regions) : SubstSeen D E τ x (Sum.inl (Sum.inl r)) (Sum.inl r)
  | inner (i : ι) (r : Fin (E i).regions) (a : Option (Fin (ks i))) :
      Relation.EqvGen ((E i).VisibleStep (x i)) (Sum.inl r) (Sum.inl ((E i).outerRegion a)) →
      SubstSeen D E τ x (Sum.inl (Sum.inr ⟨i, r⟩)) (Sum.inr ⟨i, a⟩)
  | input (c : ι') (b : Option (Fin (ls (τ.symm c).1 (τ.symm c).2)))
      (a : Option (Fin (ks (τ.symm c).1))) :
      Relation.EqvGen ((E (τ.symm c).1).VisibleStep (x (τ.symm c).1))
        (Sum.inr ⟨(τ.symm c).2, b⟩) (Sum.inl ((E (τ.symm c).1).outerRegion a)) →
      SubstSeen D E τ x (Sum.inr ⟨c, b⟩) (Sum.inr ⟨(τ.symm c).1, a⟩)

section Seen

variable {D : PlanarArcCode ι ks k} {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {x : ∀ i j, Visible (ls i j)}

omit [Fintype ι'] [DecidableEq ι'] in
/-- A region of `D` is seen at itself only. -/
theorem SubstSeen.of_outer {r : Fin D.regions} {d : Fin D.regions ⊕ (Σ i, Option (Fin (ks i)))}
    (h : SubstSeen D E τ x (Sum.inl (Sum.inl r)) d) : d = Sum.inl r := by
  cases h
  rfl

omit [Fintype ι'] [DecidableEq ι'] in
/-- A region of `E i` is seen at pieces of the boundary of the hole `i` only. -/
theorem SubstSeen.of_inner {i : ι} {r : Fin (E i).regions}
    {d : Fin D.regions ⊕ (Σ i, Option (Fin (ks i)))}
    (h : SubstSeen D E τ x (Sum.inl (Sum.inr ⟨i, r⟩)) d) :
    ∃ a, d = Sum.inr ⟨i, a⟩ ∧
      Relation.EqvGen ((E i).VisibleStep (x i)) (Sum.inl r) (Sum.inl ((E i).outerRegion a)) := by
  cases h with
  | inner _ _ a h => exact ⟨a, rfl, h⟩

omit [Fintype ι'] [DecidableEq ι'] in
/-- A piece of the boundary of a hole of some `E i` is seen at pieces of the boundary of the
hole `i` only. -/
theorem SubstSeen.of_input {c : ι'} {b : Option (Fin (ls (τ.symm c).1 (τ.symm c).2))}
    {d : Fin D.regions ⊕ (Σ i, Option (Fin (ks i)))}
    (h : SubstSeen D E τ x (Sum.inr ⟨c, b⟩) d) :
    ∃ a, d = Sum.inr ⟨(τ.symm c).1, a⟩ ∧
      Relation.EqvGen ((E (τ.symm c).1).VisibleStep (x (τ.symm c).1))
        (Sum.inr ⟨(τ.symm c).2, b⟩) (Sum.inl ((E (τ.symm c).1).outerRegion a)) := by
  cases h with
  | input _ _ a h => exact ⟨a, rfl, h⟩

omit [Fintype ι'] [DecidableEq ι'] in
/-- Along a chain of steps between the regions of `D` and of the `E i` and the pieces of the
boundaries of their holes, what is seen from `D` at one end is seen at the other end, at a place
joined to the first by a chain of steps of `D` for the records of the `E i`. -/
theorem SubstSeen.chain {u v : SubstRegion D E ⊕ SubstInput ls τ}
    (h : Relation.EqvGen (SubstStep D E τ x) u v) :
    (∀ d, SubstSeen D E τ x u d → ∃ d', SubstSeen D E τ x v d' ∧
        Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i)) d d') ∧
      ∀ d, SubstSeen D E τ x v d → ∃ d', SubstSeen D E τ x u d' ∧
        Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i)) d d' := by
  induction h with
  | rel u v hs =>
    cases hs with
    | seam i a =>
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · obtain rfl := hd.of_outer
        exact ⟨Sum.inr ⟨i, a⟩, .inner i _ a (.refl _), .rel _ _ (VisibleStep.seam i a)⟩
      · obtain ⟨a', rfl, h'⟩ := hd.of_inner
        exact ⟨Sum.inl (D.holeRegion i a), .outer _,
          .trans _ _ _ (.rel _ _ (VisibleStep.input i a' a (.symm _ _ h')))
            (.symm _ _ (.rel _ _ (VisibleStep.seam i a)))⟩
    | hole c b =>
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · obtain ⟨a, rfl, h'⟩ := hd.of_inner
        exact ⟨_, .input c b a
          (.trans _ _ _ (.symm _ _ (.rel _ _ (VisibleStep.seam _ b))) h'), .refl _⟩
      · obtain ⟨a, rfl, h'⟩ := hd.of_input
        exact ⟨_, .inner _ _ a (.trans _ _ _ (.rel _ _ (VisibleStep.seam _ b)) h'), .refl _⟩
    | input c b b' hr =>
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · obtain ⟨a, rfl, h'⟩ := hd.of_input
        exact ⟨_, .input c b' a
          (.trans _ _ _ (.symm _ _ (.rel _ _ (VisibleStep.input _ b b' hr))) h'), .refl _⟩
      · obtain ⟨a, rfl, h'⟩ := hd.of_input
        exact ⟨_, .input c b a
          (.trans _ _ _ (.rel _ _ (VisibleStep.input _ b b' hr)) h'), .refl _⟩
  | refl u => exact ⟨fun d hd => ⟨d, hd, .refl _⟩, fun d hd => ⟨d, hd, .refl _⟩⟩
  | symm u v _ ih => exact ⟨ih.2, ih.1⟩
  | trans u v w _ _ ih₁ ih₂ =>
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · obtain ⟨d₁, h₁, e₁⟩ := ih₁.1 d hd
      obtain ⟨d₂, h₂, e₂⟩ := ih₂.1 d₁ h₁
      exact ⟨d₂, h₂, .trans _ _ _ e₁ e₂⟩
    · obtain ⟨d₁, h₁, e₁⟩ := ih₂.2 d hd
      obtain ⟨d₂, h₂, e₂⟩ := ih₁.2 d₁ h₁
      exact ⟨d₂, h₂, .trans _ _ _ e₁ e₂⟩

end Seen

/-- Placing diagrams into the holes of a diagram composes the operations. -/
theorem visible_subst {D : PlanarArcCode ι ks k}
    {E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F)
    (x : ∀ i j, Visible (ls i j)) :
    F.visible (fun c => x (τ.symm c).1 (τ.symm c).2) =
      D.visible fun i => (E i).visible (x i) := by
  obtain ⟨-, J, g⟩ := h
  apply Visible.ext
  · funext a b
    apply propext
    show Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
        (Sum.inl (F.outerRegion a)) (Sum.inl (F.outerRegion b)) ↔
      Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i))
        (Sum.inl (D.outerRegion a)) (Sum.inl (D.outerRegion b))
    rw [g.outerRegion_eq, g.outerRegion_eq]
    constructor
    · intro hF
      have hB := g.substStep_of_visibleStep x hF (Sum.inl (Sum.inl (D.outerRegion a)))
        (Sum.inl (Sum.inl (D.outerRegion b))) rfl rfl
      obtain ⟨d', hd', e⟩ := (SubstSeen.chain hB).1 _ (.outer _)
      obtain rfl := hd'.of_outer
      exact e
    · intro hD
      exact g.visibleStep_of_substStep x (eqvGen_substOuter D E τ x hD)
  · funext a
    apply propext
    show (∃ c b, (x (τ.symm c).1 (τ.symm c).2).mark b ∧
        Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
          (Sum.inl (F.outerRegion a)) (Sum.inr ⟨c, b⟩)) ↔
      ∃ i a', ((E i).visible (x i)).mark a' ∧
        Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i))
          (Sum.inl (D.outerRegion a)) (Sum.inr ⟨i, a'⟩)
    rw [g.outerRegion_eq]
    constructor
    · rintro ⟨c, b, hm, hF⟩
      have hB := g.substStep_of_visibleStep x hF (Sum.inl (Sum.inl (D.outerRegion a)))
        (Sum.inr ⟨c, b⟩) rfl rfl
      obtain ⟨d', hd', e⟩ := (SubstSeen.chain hB).1 _ (.outer _)
      obtain ⟨a', rfl, h'⟩ := hd'.of_input
      exact ⟨(τ.symm c).1, a', ⟨(τ.symm c).2, b, hm, .symm _ _ h'⟩, e⟩
    · rintro ⟨i, a', ⟨j, b, hm, hE⟩, hD⟩
      have key : ∀ (s : Σ i, κ i) (b : Option (Fin (ls s.1 s.2))) (a' : Option (Fin (ks s.1))),
          (x s.1 s.2).mark b →
          Relation.EqvGen ((E s.1).VisibleStep (x s.1)) (Sum.inl ((E s.1).outerRegion a'))
            (Sum.inr ⟨s.2, b⟩) →
          Relation.EqvGen (D.VisibleStep fun i => (E i).visible (x i))
            (Sum.inl (D.outerRegion a)) (Sum.inr ⟨s.1, a'⟩) →
          ∃ c b, (x (τ.symm c).1 (τ.symm c).2).mark b ∧
            Relation.EqvGen (F.VisibleStep fun c => x (τ.symm c).1 (τ.symm c).2)
              (Sum.inl (J (Sum.inl (D.outerRegion a)))) (Sum.inr ⟨c, b⟩) := by
        refine τ.symm.surjective.forall.mpr fun c b a' hm hE hD => ⟨c, b, hm, ?_⟩
        have h1 := eqvGen_substOuter D E τ x hD
        have h2 : Relation.EqvGen (SubstStep D E τ x)
            (Sum.inl (Sum.inr ⟨(τ.symm c).1, (E (τ.symm c).1).outerRegion a'⟩))
            (Sum.inr (substInput τ (τ.symm c) b)) :=
          eqvGen_map (substInner D E τ (τ.symm c).1)
            (fun p q hs => .rel _ _ (substStep_substInner D E τ x _ hs)) hE
        rw [substInput_symm] at h2
        exact g.visibleStep_of_substStep x (.trans _ _ _ h1 h2)
      exact key ⟨i, j⟩ b a' hm hE hD

end PlanarArcCode

namespace PlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The operation of a planar arc diagram on the records of what pictures let see from outside:
the operation of any record of its regions, which does not depend on the names of the closed
arcs and of the regions. -/
def visible (D : PlanarArcDiagram ι ks k) (x : ∀ i, Visible (ks i)) : Visible k :=
  Quot.lift (fun d : PlanarArcCode ι ks k => d.visible x)
    (fun _ _ h => PlanarArcCode.visible_iso h x) D

/-- The operation of the class of a record is the operation of the record. -/
@[simp]
theorem visible_mk (d : PlanarArcCode ι ks k) (x : ∀ i, Visible (ks i)) :
    (mk d).visible x = d.visible x :=
  rfl

/-- A planar arc diagram with the radial wiring diagram acts as the identity. -/
theorem visible_radial {k : ℕ} (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (h : D.toArcDiagram = ArcDiagram.radial k) (x : Visible k) : D.visible (fun _ => x) = x := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  exact d.visible_radial h x

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Placing planar arc diagrams into the holes of a planar arc diagram composes the
operations. -/
theorem visible_subst {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F)
    (x : ∀ i j, Visible (ls i j)) :
    F.visible (fun c => x (τ.symm c).1 (τ.symm c).2) =
      D.visible fun i => (E i).visible (x i) := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain rfl : (fun i => mk (e i)) = E := funext he
  exact PlanarArcCode.visible_subst h x

end PlanarArcDiagram

/-- The planar algebra of the records of what pictures let see from outside: its operations
depend on the regions of the planar arc diagrams, and not only on their wiring diagrams. -/
def visibleAlgebra : PlanarAlgebraB Visible where
  op D x := D.visible x
  op_radial _ D h x := D.visible_radial h x
  op_subst _ _ _ _ _ h x := PlanarArcDiagram.visible_subst h x

end BarNatan
