/-
Relabellings from maps of regions.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.BarNatan.TangleAct

/-!
# Relabellings from maps of regions

If a renumbering of the crossings, darts and closed curves carries the arcs of one record to those
of another, then to be a relabelling it is enough that some map of the regions carries the
regions at the marked points, at the base point and on the sides: the map is onto, as the
disk is connected, and the two records have equally many regions.

## Main results

* `BarNatan.TangleDiagram.surjective_of_covers`;
* `BarNatan.OrientedTangleDiagram.isRelabelling_of_map`;
* `BarNatan.OrientedTangleDiagram.IsRelabelling.symm`.
-/

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ} {α : Type*}

/-- Every region of a record is at the base point, at a marked point or on a side of a closed
curve; so a map onto the regions at these places is onto. -/
theorem surjective_of_covers (T : TangleDiagram k) (g : α → Fin T.regions)
    (hbase : T.base none ∈ Set.range g) (hregion : ∀ x, T.region x ∈ Set.range g)
    (hsides : ∀ l, ∀ a ∈ T.sides l, a ∈ Set.range g) : Function.Surjective g := by
  classical
  intro r
  by_contra hr
  let f : Fin T.regions → Bool := fun a => decide (a ∈ Set.range g)
  have hf' : ∀ a ∈ Set.range g, f a = true := fun a ha => decide_eq_true ha
  have hf := T.isRegions.2.2.2.1 f (fun x => by rw [hf' _ (hregion _), hf' _ (hregion _)])
    (fun l => by
    induction h : T.sides l using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      rw [hf' _ (hsides l a (h ▸ Sym2.mem_mk_left a b)),
        hf' _ (hsides l b (h ▸ Sym2.mem_mk_right a b))])
    r (T.base none)
  rw [hf' _ hbase] at hf
  exact hr (of_decide_eq_true hf)

end TangleDiagram

namespace TangleDiagram

/-- The relabelling of the marked points that undoes a relabelling. -/
theorem relabel_symm_relabel {k n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel e.symm (fun c => -r (e.symm c)) (relabel e r x) = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · show (Sum.inr ⟨e.symm (e c), p + r c + -r (e.symm (e c))⟩ : ArcEnd (Fin n) (fun _ => 4) k) =
      Sum.inr ⟨c, p⟩
    rw [e.symm_apply_apply, add_neg_cancel_right]

end TangleDiagram

namespace OrientedTangleDiagram

open TangleDiagram (relabel)

variable {s : List Bool} {X Y : OrientedTangleDiagram s}
  {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
  {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- **A map of regions that carries the places of a relabelling is a relabelling.** -/
theorem isRelabelling_of_map
    (hpair : ∀ x, Y.arcs.pair (relabel e r x) = relabel e r (X.arcs.pair x))
    (hover : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hstart : ∀ x, Y.start (relabel e r x) = X.start x) (g : Fin X.regions → Fin Y.regions)
    (hregion : ∀ x, Y.region (relabel e r x) = g (X.region x))
    (hbase : Y.base none = g (X.base none)) (hsides : ∀ l, Y.sides (π l) = (X.sides l).map g)
    (hleft : ∀ l, Y.left (π l) = g (X.left l)) : X.IsRelabelling Y e r π := by
  let φ := TangleDiagram.relabelEquiv (k := s.length) e r
  have hφ : ∀ x, φ x = relabel e r x := fun x => by rcases x with q | ⟨i, p⟩ <;> rfl
  have hrot : ∀ x, φ (ArcDiagram.rotPerm _ _ _ x) = ArcDiagram.rotPerm _ _ _ (φ x) := by
    rintro (q | ⟨i, p⟩)
    · rfl
    · show (Sum.inr ⟨e i, finRotate 4 p + r i⟩ : ArcEnd (Fin Y.numCrossings)
        (fun _ => 4) s.length) =
        Sum.inr ⟨e i, finRotate 4 (p + r i)⟩
      rw [finRotate_apply, finRotate_apply, add_right_comm]
  obtain ⟨hF, hP⟩ := ArcDiagram.numFaces_congr φ hrot fun x => by
    rw [hφ, hφ, hpair]
  have hcard : X.regions = Y.regions := by
    have hX := X.isRegions.2.2.2.2
    have hY := Y.isRegions.2.2.2.2
    have hl : X.arcs.loops = Y.arcs.loops := by simpa using Fintype.card_congr π
    omega
  have hg : Function.Surjective g := by
    refine Y.toTangleDiagram.surjective_of_covers g ⟨_, hbase.symm⟩ (fun y => ?_) fun l a ha => ?_
    · obtain ⟨x, rfl⟩ := φ.surjective y
      exact ⟨X.region x, by rw [hφ, hregion]⟩
    · obtain ⟨l, rfl⟩ := π.surjective l
      rw [hsides, Sym2.mem_map] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact ⟨b, rfl⟩
  exact ⟨hpair, hover, hstart,
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨hg, by simp [hcard]⟩),
    hregion, hbase, hsides, hleft⟩

/-- The inverse of a relabelling is a relabelling. -/
theorem IsRelabelling.symm (h : X.IsRelabelling Y e r π) :
    Y.IsRelabelling X e.symm (fun c => -r (e.symm c)) π.symm := by
  obtain ⟨hp, ho, hs, eR, hr, hb, hsd, hl⟩ := h
  have hinv := TangleDiagram.relabel_symm_relabel (k := s.length) e r
  have hsurj : ∀ y : ArcEnd (Fin Y.numCrossings) (fun _ => 4) s.length, ∃ x,
      y = relabel e r x := fun y => by
    obtain ⟨x, hx⟩ := (TangleDiagram.relabelEquiv (k := s.length) e r).surjective y
    refine ⟨x, hx.symm.trans ?_⟩
    rcases x with q | ⟨c, p⟩ <;> rfl
  refine ⟨fun y => ?_, fun c => ?_, fun y => ?_, eR.symm, fun y => ?_, ?_, fun l => ?_,
    fun l => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [hinv, hp, hinv]
  · have h2 := ho (e.symm c)
    rw [e.apply_symm_apply] at h2
    rw [h2]
    have key : ∀ (a : Bool) (u : Fin 4),
        a = ((a != decide (u = 1 ∨ u = 3)) != decide (-u = 1 ∨ -u = 3)) := by decide
    exact key _ _
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [hinv, hs]
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [hinv, hr, eR.symm_apply_apply]
  · rw [hb, eR.symm_apply_apply]
  · obtain ⟨l, rfl⟩ := π.surjective l
    rw [π.symm_apply_apply, hsd, Sym2.map_map]
    refine ((congrFun Sym2.map_id' (X.sides l)).symm.trans ?_)
    exact congrArg (fun f => Sym2.map f _) (funext fun a => (eR.symm_apply_apply a).symm)
  · obtain ⟨l, rfl⟩ := π.surjective l
    rw [π.symm_apply_apply, hl, eR.symm_apply_apply]

end OrientedTangleDiagram

end BarNatan
