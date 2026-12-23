/-
Exchanges of tangle diagrams in a small disk that perform the same cobordisms.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Surface

/-!
# Exchanges that perform the same cobordisms

If two exchanges keep the same curves and take place at the same curves, they make the same
cobordism of every cobordism in the small disk.  A saddle in the disk joins all curves through the
disk, and exchanges that keep the same curves make the same cobordism of it.

## Main results

* `BarNatan.Exchange.SameCurves.surface_eq`: exchanges at the same curves.
* `BarNatan.Exchange.surface_eq_of_isJoined`: connected cobordisms in the disk.
-/

namespace BarNatan

open ArcDiagram

/-- A map of components that keeps the components of all curves keeps those of all ports. -/
theorem Cobordism.map_mk {k : ℕ} {O O' : Smoothing k} {C D : Cobordism O O'}
    {r : C.Component → D.Component} (hl : ∀ c, r (C.low c) = D.low c)
    (hh : ∀ c, r (C.high c) = D.high c) (x : Port O O') :
    r (Quotient.mk _ x) = Quotient.mk _ x := by
  rcases x with q | l | l
  · exact hl (O.endCurve q)
  · exact hl (Curves.closed l)
  · exact hh (Curves.closed l)

namespace Exchange

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  {E F : Exchange L L' X Y} {β : L.State} {β' : L'.State} {w : ∀ j, (E.context.piece j).State}
  {v : ∀ j, (F.context.piece j).State} {a : X.State} {a' : Y.State}
  (h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2)
  (h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2)
  (k : ∀ x, a (F.before.cross x) = activeState β v x.1 x.2)
  (k' : ∀ x, a' (F.after.cross x) = activeState β' v x.1 x.2)
  (C : Cobordism (L.smoothing β) (L'.smoothing β'))

/-- Exchanges at the same curves have the same components. -/
theorem SameCurves.exists_map (hs : E.SameCurves F) (hk : ∀ u v, E.Keeps u v → F.Keeps u v) :
    ∃ r : (E.surface h h' C).Component → (F.surface k k' C).Component,
      (∀ x, r (Quotient.mk _ x) = Quotient.mk _ x) ∧
      ∀ y, r (E.diskComponent h h' C y) = F.diskComponent k k' C y := by
  obtain ⟨r, r1, r2, r3⟩ := E.exists_desc h h' C (F.surface k k' C).low (F.surface k k' C).high
    (F.diskComponent k k' C) (fun o => low_eq_high_of_keeps k k' C (hk _ _ ⟨o, rfl, rfl⟩))
    (fun c => (congrArg (fun u => (F.surface k k' C).low (X.stateCurve a u)) (hs.before c)).trans
      (F.low_disk k k' C c))
    fun c => (congrArg (fun u => (F.surface k k' C).high (Y.stateCurve a' u)) (hs.after c)).trans
      (F.high_disk k k' C c)
  exact ⟨r, Cobordism.map_mk r1 r2, r3⟩

/-- **Exchanges at the same curves** that keep the same curves perform the same cobordisms. -/
theorem SameCurves.surface_eq (hs : E.SameCurves F) (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) :
    E.surface h h' C = F.surface k k' C := by
  classical
  obtain ⟨r, r1, r2⟩ := hs.exists_map h h' k k' C fun u v => (hk u v).1
  obtain ⟨r', r1', r2'⟩ := hs.symm.exists_map k k' h h' C fun u v => (hk u v).2
  refine Cobordism.ext_of_weight (fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩) (fun x => ?_)
    ((E.closed_surface h h' C).trans (F.closed_surface k k' C).symm)
  · exact Quotient.exact ((r1 x).symm.trans ((congrArg r (Quotient.sound hxy)).trans (r1 y)))
  · exact Quotient.exact ((r1' x).symm.trans ((congrArg r' (Quotient.sound hxy)).trans (r1' y)))
  · rw [E.weight_surface, F.weight_surface]
    refine Cobordism.weightIn_congr _ fun p => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun hp => ?_, fun hp => ?_⟩
    · exact (r2 _).symm.trans ((congrArg r hp).trans (r1 x))
    · exact (r2' _).symm.trans ((congrArg r' hp).trans (r1' x))

/-- Two tangle diagrams with the same ends are **joined** if their strands, identified at the ends,
are connected. -/
def _root_.BarNatan.OrientedTangleDiagram.IsJoined (L L' : OrientedTangleDiagram s₀) : Prop :=
  ∀ {Z : Type} (f : L.Strand → Z) (g : L'.Strand → Z),
    (∀ q, f (Curves.thru (Sum.inl q)) = g (Curves.thru (Sum.inl q))) →
      ∃ z, (∀ c, f c = z) ∧ ∀ c, g c = z

/-- Exchanges of joined tangle diagrams that keep the same curves have the same components for
connected cobordisms in the disk. -/
theorem exists_map_of_isJoined (hL : L.IsJoined L') (hk : ∀ u v, E.Keeps u v → F.Keeps u v) :
    ∃ r : (E.surface h h' C).Component → (F.surface k k' C).Component,
      ∀ x, r (Quotient.mk _ x) = Quotient.mk _ x := by
  have hk' : ∀ o, (F.surface k k' C).low (X.stateCurve a (E.before.rest o)) =
      (F.surface k k' C).high (Y.stateCurve a' (E.after.rest o)) := fun o =>
    low_eq_high_of_keeps k k' C (hk _ _ ⟨o, rfl, rfl⟩)
  obtain ⟨z, h1, h2⟩ := hL
    (fun c => (F.surface k k' C).low (X.stateCurve a (E.before.inner ⟨0, c⟩)))
    (fun c => (F.surface k k' C).high (Y.stateCurve a' (E.after.inner ⟨0, c⟩))) fun q =>
      (congrArg (fun u => (F.surface k k' C).low (X.stateCurve a u))
        (E.before.isGlued_rest.seam q).symm).trans ((hk' _).trans
          (congrArg (fun u => (F.surface k k' C).high (Y.stateCurve a' u))
            (E.after.isGlued_rest.seam q)))
  obtain ⟨r, r1, r2, -⟩ := E.exists_desc h h' C _ _ (fun _ => z) hk' h1 h2
  exact ⟨r, Cobordism.map_mk r1 r2⟩

/-- **Exchanges of joined tangle diagrams** that keep the same curves perform the same cobordisms,
if the cobordism in the disk is connected and its Euler characteristic is odd. -/
theorem surface_eq_of_isJoined (hL : L.IsJoined L') (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v)
    (hC : ∀ y y' : C.Component, y = y') (hw : C.weightIn Finset.univ = -1) :
    E.surface h h' C = F.surface k k' C := by
  classical
  obtain ⟨r, hr⟩ := exists_map_of_isJoined h h' k k' C hL fun u v => (hk u v).1
  obtain ⟨r', hr'⟩ := exists_map_of_isJoined k k' h h' C hL fun u v => (hk u v).2
  have key : ∀ (E : Exchange L L' X Y) {w : ∀ j, (E.context.piece j).State}
      (h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2)
      (h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2) (x),
      (E.surface h h' C).weight x = 0 ∨ (E.surface h h' C).weight x = -1 := by
    intro E w h h' x
    rw [E.weight_surface]
    by_cases hx : ∃ p, E.diskComponent h h' C (Quotient.mk _ p) = Quotient.mk _ x
    · obtain ⟨p, hp⟩ := hx
      refine Or.inr (Eq.trans (congrArg _ ?_) hw)
      exact Finset.filter_true_of_mem fun q _ =>
        (congrArg (E.diskComponent h h' C) (hC _ _)).trans hp
    · refine Or.inl (Eq.trans (congrArg _ ?_) C.weightIn_empty)
      exact Finset.filter_false_of_mem fun q _ hq => hx ⟨q, hq⟩
  have hrel : ∀ x y, (E.surface h h' C).rel.r x y ↔ (F.surface k k' C).rel.r x y := fun x y =>
    ⟨fun hxy => Quotient.exact ((hr x).symm.trans ((congrArg r (Quotient.sound hxy)).trans (hr y))),
      fun hxy => Quotient.exact
        ((hr' x).symm.trans ((congrArg r' (Quotient.sound hxy)).trans (hr' y)))⟩
  refine Cobordism.ext_of_weight hrel (fun x => ?_)
    ((E.closed_surface h h' C).trans (F.closed_surface k k' C).symm)
  have hcls : (E.surface h h' C).cls x = (F.surface k k' C).cls x := by
    ext y
    rw [Cobordism.mem_cls, Cobordism.mem_cls]
    exact hrel x y
  have h1 := key E h h' x
  have h2 := key F k k' x
  unfold Cobordism.weight partWeight at h1 h2 ⊢
  rw [hcls] at h1 ⊢
  omega

end Exchange

end BarNatan
