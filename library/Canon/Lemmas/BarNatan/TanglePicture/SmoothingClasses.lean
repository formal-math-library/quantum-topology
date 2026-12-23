/-
Smoothings up to renaming of their loops are crossingless tangle diagrams.
-/
import Canon.Lemmas.BarNatan.TanglePicture.ClosedCurves

/-!
# Smoothings are crossingless tangle diagrams

A smoothing `BarNatan.Smoothing` records a crossingless curve in the disc: which ends its arcs join,
and the set of its closed curves.  Every crossingless tangle diagram has such a record, and every
smoothing is one.  Two diagrams have the same smoothings, up to renaming of the loops, exactly when
they have equally many closed curves and are isotopic in the plane once these are removed.

## Main results

* `BarNatan.TanglePicture.exists_equiv_smoothing`: smoothings and crossingless tangle diagrams.
-/

open Set Metric Topology

noncomputable section

namespace BarNatan

variable {k : ℕ} {D D' : TanglePicture k} {O O' : Smoothing k}

/-- Without crossings and closed curves, every region is the base region or lies beside an end. -/
theorem ArcDiagram.IsRegions.exists_elim_eq {A : ArcDiagram (Fin 0) (fun _ => 4) k} {m : ℕ}
    {r : ArcEnd (Fin 0) (fun _ => 4) k → Fin m} {b : Option (Fin 0) → Fin m}
    {s : Fin A.loops → Sym2 (Fin m)} (h : A.IsRegions m r b s) (hl : A.loops = 0) (u : Fin m) :
    ∃ z : Option (ArcEnd (Fin 0) (fun _ => 4) k), z.elim (b none) r = u := by
  classical
  have hz (z : Option (ArcEnd (Fin 0) (fun _ => 4) k)) :
      decide (∃ w : Option (ArcEnd (Fin 0) (fun _ => 4) k),
        w.elim (b none) r = z.elim (b none) r) = true := decide_eq_true ⟨z, rfl⟩
  have hu := h.2.2.2.1
    (fun v => decide (∃ w : Option (ArcEnd (Fin 0) (fun _ => 4) k), w.elim (b none) r = v))
    (fun x => (hz (some (A.pair x))).trans (hz (some x)).symm)
    (fun l => (Fin.cast hl l).elim0) u (b none)
  exact of_decide_eq_true (hu.trans (hz none))

/-- Records without crossings and closed curves whose arcs join the same ends are records of one
diagram. -/
theorem TangleDiagram.iso_of_pair_eq {T T' : TangleDiagram k} (h : T.numCrossings = 0)
    (h' : T'.numCrossings = 0) (hl : T.arcs.loops = 0) (hl' : T'.arcs.loops = 0) {p : Fin k → Fin k}
    (hp : ∀ q, T.arcs.pair (.inl q) = .inl (p q)) (hp' : ∀ q, T'.arcs.pair (.inl q) = .inl (p q)) :
    T.Iso T' := by
  obtain ⟨n, A, o, m, r, b, s, hr⟩ := T
  obtain ⟨n', A', o', m', r', b', s', hr'⟩ := T'
  obtain rfl : n = 0 := h
  obtain rfl : n' = 0 := h'
  obtain rfl : A = A' := by
    refine ArcDiagram.ext (fun x => ?_) (hl.trans hl'.symm)
    rcases x with q | ⟨i, -⟩
    exacts [(hp q).trans (hp' q).symm, i.elim0]
  have hk : ∀ x y, r x = r y ↔ r' x = r' y := by
    -- Ends lie beside one region exactly when they lie on one face, and the faces depend only on `A`.
    have key : ∀ E E' : PlanarArcCode (Fin 0) (fun _ => 4) k, E.toArcDiagram = E'.toArcDiagram →
        ∀ x y, E.region x = E.region y → E'.region x = E'.region y := by
      intro E E' h x y hxy
      apply E'.region_eq_of_sameCycle
      rw [← h]
      refine E.sameCycle_of_region_eq ?_ hxy
      rw [Subsingleton.elim (ArcDiagram.circle x) (ArcDiagram.circle y)]
    exact fun x y => ⟨key (.mk A m r b s hr) (.mk A m' r' b' s' hr') rfl x y,
      key (.mk A m' r' b' s' hr') (.mk A m r b s hr) rfl x y⟩
  have hb : ∀ _ : ArcEnd (Fin 0) (fun _ => 4) k, ∃ y, r y = b none ∧ r' y = b' none := by
    rintro (q | ⟨i, -⟩)
    · have hq : k - 1 + 1 = k := by
        have := q.isLt
        omega
      exact ⟨.inl ⟨k - 1, by omega⟩, hr.2.2.1.1 _ hq, hr'.2.2.1.1 _ hq⟩
    · exact i.elim0
  have hg : ∀ z w : Option (ArcEnd (Fin 0) (fun _ => 4) k),
      z.elim (b none) r = w.elim (b none) r ↔ z.elim (b' none) r' = w.elim (b' none) r' := by
    have hn : ∀ x, r x = b none ↔ r' x = b' none := fun x => by
      obtain ⟨y, hy, hy'⟩ := hb x
      rw [← hy, ← hy']
      exact hk x y
    rintro (_ | x) (_ | y)
    exacts [⟨fun _ => rfl, fun _ => rfl⟩, eq_comm.trans ((hn y).trans eq_comm), hn x, hk x y]
  choose c hc using ArcDiagram.IsRegions.exists_elim_eq hr hl
  have he : ∀ z : Option (ArcEnd (Fin 0) (fun _ => 4) k),
      (c (z.elim (b none) r)).elim (b' none) r' = z.elim (b' none) r' :=
    fun z => (hg _ _).1 (hc _)
  let eR : Fin m ≃ Fin m' := Equiv.ofBijective (fun u => (c u).elim (b' none) r')
    ⟨fun u v h => (hc u).symm.trans (((hg (c u) (c v)).2 h).trans (hc v)), fun v => by
      obtain ⟨z, hz⟩ := ArcDiagram.IsRegions.exists_elim_eq hr' hl' v
      exact ⟨z.elim (b none) r, (he z).trans hz⟩⟩
  have hx : ∀ x, relabel (k := k) (Equiv.refl (Fin 0)) (fun _ => 0) x = x := by
    rintro (q | ⟨i, -⟩)
    exacts [rfl, i.elim0]
  refine ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, eR, fun x => ?_, fun c => c.elim0, fun x => ?_,
    (he none).symm, fun l => (Fin.cast hl l).elim0⟩
  · rw [hx, hx]
  · rw [hx]
    exact (he (some x)).symm

namespace TanglePicture

/-- Every smoothing is that of a crossingless tangle diagram. -/
theorem exists_hasSmoothing_left (O : Smoothing k) : ∃ D : TanglePicture k, D.HasSmoothing O := by
  obtain ⟨c, hc⟩ := O.toArcDiagram_isDrawable.exists_planarArcCode
  have h : ∀ ks : Fin 0 → ℕ, ∃ c : PlanarArcCode (Fin 0) ks k,
      (∀ q, c.toArcDiagram.pair (.inl q) = .inl (O.pair q)) ∧
        c.toArcDiagram.loops = Fintype.card O.Loop := fun ks => by
    obtain rfl : ks = fun i => i.elim0 := Subsingleton.elim _ _
    exact ⟨c, fun q => by rw [hc]; rfl, by rw [hc]; rfl⟩
  obtain ⟨c, hc, hl⟩ := h fun _ => 4
  obtain ⟨P⟩ : Nonempty (TangleDiagram.ofOutside c fun i => i.elim0).Drawing :=
    PlanarArcDiagram.nonempty_drawing _
  exact ⟨P.picture, P.hasSmoothing_picture_iff.2 ⟨rfl, hc, ⟨Fintype.equivFinOfCardEq hl.symm⟩⟩⟩

/-- Every crossingless tangle diagram has a smoothing. -/
theorem exists_hasSmoothing (hD : D.crossings = ∅) : ∃ O : Smoothing k, D.HasSmoothing O := by
  obtain ⟨T, P, h⟩ := D.exists_drawing
  have : IsEmpty T.Crossing := by
    obtain ⟨ψ, -, -, -, -, hx, -⟩ := h
    exact range_eq_empty_iff.1 (image_eq_empty.1 (hx.trans hD))
  let O : Smoothing k := ⟨T.arcs.outerPair, T.arcs.outerPair_outerPair, T.arcs.outerPair_ne,
    T.isRegions.1.isCrossingless_outerPair, Fin T.arcs.loops⟩
  refine ⟨O, (P.hasSmoothing_picture_iff.2 ⟨?_, fun q => (T.arcs.inl_outerPair q).symm,
    ⟨Equiv.refl _⟩⟩).of_isotopic h⟩
  rw [← Fintype.card_fin T.numCrossings, Fintype.card_eq_zero]

/-- The smoothing of a crossingless tangle diagram is unique up to renaming of its loops. -/
theorem HasSmoothing.nonempty_iso (h : D.HasSmoothing O) (h' : D.HasSmoothing O') :
    Nonempty (O.Iso O') := by
  obtain ⟨T, P, hP⟩ := D.exists_drawing
  obtain ⟨-, hp, ⟨e⟩⟩ := P.hasSmoothing_picture_iff.1 (h.of_isotopic hP.symm)
  obtain ⟨-, hp', ⟨e'⟩⟩ := P.hasSmoothing_picture_iff.1 (h'.of_isotopic hP.symm)
  exact ⟨fun q => Sum.inl_injective ((hp q).symm.trans (hp' q)), e.trans e'.symm⟩

/-- Loops may be renamed. -/
theorem HasSmoothing.of_iso (h : D.HasSmoothing O) (e : O.Iso O') : D.HasSmoothing O' :=
  have ⟨h1, ⟨θ, h2, h3, h4⟩, ⟨i⟩⟩ := h
  ⟨h1, ⟨θ, h2, h3, fun q => e.pair_eq q ▸ h4 q⟩, ⟨e.loop.symm.trans i⟩⟩

/-- Crossingless tangle diagrams without closed curves are isotopic when their strands join the same
ends. -/
theorem HasSmoothing.isotopic [IsEmpty O.Loop] (h : D.HasSmoothing O) (h' : D'.HasSmoothing O) :
    D.Isotopic D' := by
  obtain ⟨T, P, hP⟩ := D.exists_drawing
  obtain ⟨T', P', hP'⟩ := D'.exists_drawing
  obtain ⟨hn, hp, ⟨e⟩⟩ := P.hasSmoothing_picture_iff.1 (h.of_isotopic hP.symm)
  obtain ⟨hn', hp', ⟨e'⟩⟩ := P'.hasSmoothing_picture_iff.1 (h'.of_isotopic hP'.symm)
  have hl : ∀ {n}, (O.Loop ≃ Fin n) → n = 0 := fun {n} e => by
    rw [← Fintype.card_fin n, ← Fintype.card_congr e, Fintype.card_eq_zero]
  exact hP.symm.trans ((P.isotopic_of_iso P'
    (TangleDiagram.iso_of_pair_eq hn hn' (hl e) (hl e') hp hp')).trans hP')

/-- A smoothing of a crossingless tangle diagram, and one of the diagram without some of its closed
curves. -/
theorem HasSmoothing.erase (h : D.HasSmoothing O) {S : Set (Set ℂ)} (hS : S ⊆ D.loops)
    (hp : ∀ q, O.pair q = O'.pair q) (e : O'.Loop ≃ ↥(D.loops \ S)) :
    (D.erase h.crossings_eq hS).HasSmoothing O' := by
  obtain ⟨h1, ⟨θ, h2, h3, h4⟩, -⟩ := h
  refine ⟨rfl, ⟨θ, h2, h3, fun q => ?_⟩, ⟨e.trans (Equiv.setCongr (loops_erase h1 hS).symm)⟩⟩
  have h5 := connectedComponentIn_nonempty_iff.1 ⟨_, h4 q⟩
  rw [← hp, connectedComponentIn_erase h1 hS h5 fun h6 => ?_]
  · exact h4 q
  · obtain ⟨K, hK, h6⟩ := h6
    simpa using loops_subset_ball h1 (hS hK) h6

/-- **The smoothings up to renaming of their loops are the crossingless tangle diagrams** up to
planar isotopy of the arcs and up to the positions of the closed curves. -/
theorem exists_equiv_smoothing : ∃ e : Quot (fun O O' : Smoothing k => Nonempty (O.Iso O')) ≃
    Quot (fun D D' : {D : TanglePicture k // D.crossings = ∅} =>
      (D.1.erase D.2 subset_rfl).Isotopic (D'.1.erase D'.2 subset_rfl) ∧
        Nonempty (D.1.loops ≃ D'.1.loops)),
    ∀ O D, e (Quot.mk _ O) = Quot.mk _ D ↔ D.1.HasSmoothing O := by
  refine Quot.exists_equiv_of_relation
    (ρ := fun (O : Smoothing k) (D : {D : TanglePicture k // D.crossings = ∅}) =>
      D.1.HasSmoothing O) (fun O => ?_) (fun D => exists_hasSmoothing D.2) ?_ ?_
  · obtain ⟨D, hD⟩ := exists_hasSmoothing_left O
    exact ⟨⟨D, hD.crossings_eq⟩, hD⟩
  · exact fun {O O' D} h => ⟨fun h' => h.nonempty_iso h', fun ⟨e⟩ => h.of_iso e⟩
  · intro O D D' h
    let E : Smoothing k → Smoothing k := fun O => ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing,
      Empty⟩
    have key : ∀ {D : TanglePicture k} {O : Smoothing k} (h : D.HasSmoothing O),
        (D.erase h.crossings_eq subset_rfl).HasSmoothing (E O) := fun {D O} h => by
      have : IsEmpty ↥(D.loops \ D.loops) := by
        rw [sdiff_self]
        exact isEmpty_coe_sort.2 rfl
      exact h.erase subset_rfl (fun _ => rfl) (Equiv.equivOfIsEmpty Empty _)
    obtain ⟨i⟩ := h.nonempty_loops
    constructor
    · intro h'
      have : IsEmpty (E O).Loop := inferInstanceAs (IsEmpty Empty)
      obtain ⟨i'⟩ := h'.nonempty_loops
      exact ⟨(key h).isotopic (key h'), ⟨i.symm.trans i'⟩⟩
    · rintro ⟨hi, ⟨e⟩⟩
      obtain ⟨O', h'⟩ := exists_hasSmoothing D'.2
      obtain ⟨i'⟩ := h'.nonempty_loops
      obtain ⟨a⟩ := ((key h).of_isotopic hi).nonempty_iso (key h')
      exact h'.of_iso ⟨fun q => (a.pair_eq q).symm, i'.trans (e.symm.trans i.symm)⟩

end TanglePicture

end BarNatan
