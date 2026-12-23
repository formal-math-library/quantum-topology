import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CompSearch
import Canon.Lemmas.BarNatan.CubeRetract

/-!
# Invariance of the Khovanov bracket under the first Reidemeister move, locally

The formal complex of a strand with a curl is homotopy equivalent to the formal complex of a
strand (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3, Figure 5), for
both kinds of curls and both directions of the strand
(`BarNatan.nonempty_homotopyEquiv_bracket_kink`).

The cube of a curl has two vertices, an arc with a loop and an arc, joined by a saddle.  The
homotopy equivalence is given by explicit cobordisms between these smoothings and the strand
(`BarNatan.kinkRetractBot`, `BarNatan.kinkRetractTop`); the identities they satisfy are composites
of explicit cobordisms, evaluated by the kernel, together with the relations `T` and `4Tu`.

The file starts with a tool shared by the local moves: cobordisms given by a labelling of their
ports and the genera of their components.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The cobordism in which two ports lie on the same component exactly when they carry the same
label, the component of the ports with label `l` having genus `g l`, without closed components. -/
def Cobordism.ofLabelGenus {O O' : Smoothing k} {L : Type} [DecidableEq L] (f : Port O O' → L)
    (g : L → ℕ) (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) : Cobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := h
  rel_pair' := h'
  genus := fun x => g (f x)
  genus_congr := fun _ _ hxy => congrArg g hxy
  closed := 0

/-- The component of a sheet through a port: the vertical lines lie on the curtain, and the
loops lie on the curtain or apart from it. -/
def kinkSheetLabel (O O' : Smoothing 2) (joined : Bool) : Port O O' → Bool
  | Sum.inl _ => true
  | Sum.inr _ => joined

/-- A cobordism between two smoothings with two boundary points: a curtain through the two
vertical lines, of genus `0`, which contains all the loops if `joined` is `true`; otherwise the
loops lie on one further component, of genus `g`. -/
def kinkSheet (O O' : Smoothing 2) (joined : Bool) (g : ℕ) : Cobordism O O' :=
  Cobordism.ofLabelGenus (kinkSheetLabel O O' joined) (fun b => if b then 0 else g) (fun _ => rfl)
    (fun _ => rfl)

open TangleDiagram

/-- The smoothing of the strand. -/
abbrev strandSmoothing : Smoothing 2 := strand.smoothing ![]

/-- The smoothing of the kink `b` that has a loop. -/
abbrev kinkLoop (b : Bool) : Smoothing 2 := (kink b).smoothing ![b]

/-- The smoothing of the kink `b` that has no loop. -/
abbrev kinkArc (b : Bool) : Smoothing 2 := (kink b).smoothing ![!b]

/-- The cobordism along the edge of the cube of the kink whose `0`-smoothing has a loop is the
saddle that merges the loop into the arc. -/
theorem cubeCob_kink_false :
    (kink false).cubeCob ![false] ![true] = kinkSheet (kinkLoop false) (kinkArc false) true 0 := by
  decide +kernel

/-- The cobordism along the edge of the cube of the kink whose `1`-smoothing has a loop is the
saddle that splits the loop off the arc. -/
theorem cubeCob_kink_true :
    (kink true).cubeCob ![false] ![true] = kinkSheet (kinkArc true) (kinkLoop true) true 0 := by
  decide +kernel

/-- The surface with four disks removed that yields the `4Tu` relation of the first Reidemeister
move for a kink whose loop is merged into the arc: a curtain (with the disk `2` removed), a disk
bounded by the bottom loop (with the disk `3` removed) and a disk bounded by the top loop (with
the disks `0` and `1` removed). -/
def kinkPunctured (b : Bool) : Cobordism ((kinkLoop b).addLoops 4) (kinkLoop b) :=
  Cobordism.ofLabel (L := Fin 3) (fun x => match x with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (Sum.inl _)) => 1
    | Sum.inr (Sum.inl (Sum.inr j)) => if j = 2 then 0 else if j = 3 then 1 else 2
    | Sum.inr (Sum.inr _) => 2) (fun _ => rfl) (fun _ => rfl)

/-- The surface with four disks removed that yields the `4Tu` relation of the first Reidemeister
move for a kink whose loop is split off the arc: a curtain (with the disk `2` removed), a disk
bounded by the bottom loop (with the disks `0` and `1` removed) and a disk bounded by the top loop
(with the disk `3` removed). -/
def kinkPunctured' (b : Bool) : Cobordism ((kinkLoop b).addLoops 4) (kinkLoop b) :=
  Cobordism.ofLabel (L := Fin 3) (fun x => match x with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (Sum.inl _)) => 1
    | Sum.inr (Sum.inl (Sum.inr j)) => if j = 2 then 0 else if j = 3 then 2 else 1
    | Sum.inr (Sum.inr _) => 2) (fun _ => rfl) (fun _ => rfl)

/-- The composites of cobordisms used for the kink whose `0`-smoothing has a loop. -/
theorem kink_false_comp :
    ((kinkSheet strandSmoothing (kinkLoop false) false 1).comp
        (kinkSheet (kinkLoop false) (kinkArc false) true 0) =
      (kinkSheet strandSmoothing (kinkLoop false) true 0).comp
        (kinkSheet (kinkLoop false) (kinkArc false) true 0)) ∧
    ((kinkSheet strandSmoothing (kinkLoop false) false 1).comp
        (kinkSheet (kinkLoop false) strandSmoothing false 0) =
      (Cobordism.id strandSmoothing).addClosed 1) ∧
    ((kinkSheet strandSmoothing (kinkLoop false) true 0).comp
        (kinkSheet (kinkLoop false) strandSmoothing false 0) = Cobordism.id strandSmoothing) ∧
    ((kinkSheet (kinkArc false) (kinkLoop false) false 0).comp
        (kinkSheet (kinkLoop false) (kinkArc false) true 0) = Cobordism.id (kinkArc false)) ∧
    ((Cobordism.tube (kinkLoop false) 0 1).comp (kinkPunctured false) =
      (kinkSheet (kinkLoop false) strandSmoothing false 0).comp
        (kinkSheet strandSmoothing (kinkLoop false) false 1)) ∧
    ((Cobordism.tube (kinkLoop false) 2 3).comp (kinkPunctured false) =
      (kinkSheet (kinkLoop false) (kinkArc false) true 0).comp
        (kinkSheet (kinkArc false) (kinkLoop false) false 0)) ∧
    ((Cobordism.tube (kinkLoop false) 0 2).comp (kinkPunctured false) =
      (kinkSheet (kinkLoop false) strandSmoothing false 0).comp
        (kinkSheet strandSmoothing (kinkLoop false) true 0)) ∧
    ((Cobordism.tube (kinkLoop false) 1 3).comp (kinkPunctured false) =
      Cobordism.id (kinkLoop false)) := by
  simp only [Cobordism.comp_eq_compSearch]
  decide +kernel

/-- The composites of cobordisms used for the kink whose `1`-smoothing has a loop. -/
theorem kink_true_comp :
    ((kinkSheet (kinkArc true) (kinkLoop true) true 0).comp
        (kinkSheet (kinkLoop true) strandSmoothing false 1) =
      (kinkSheet (kinkArc true) (kinkLoop true) true 0).comp
        (kinkSheet (kinkLoop true) strandSmoothing true 0)) ∧
    ((kinkSheet strandSmoothing (kinkLoop true) false 0).comp
        (kinkSheet (kinkLoop true) strandSmoothing false 1) =
      (Cobordism.id strandSmoothing).addClosed 1) ∧
    ((kinkSheet strandSmoothing (kinkLoop true) false 0).comp
        (kinkSheet (kinkLoop true) strandSmoothing true 0) = Cobordism.id strandSmoothing) ∧
    ((kinkSheet (kinkArc true) (kinkLoop true) true 0).comp
        (kinkSheet (kinkLoop true) (kinkArc true) false 0) = Cobordism.id (kinkArc true)) ∧
    ((Cobordism.tube (kinkLoop true) 0 1).comp (kinkPunctured' true) =
      (kinkSheet (kinkLoop true) strandSmoothing false 1).comp
        (kinkSheet strandSmoothing (kinkLoop true) false 0)) ∧
    ((Cobordism.tube (kinkLoop true) 2 3).comp (kinkPunctured' true) =
      (kinkSheet (kinkLoop true) (kinkArc true) false 0).comp
        (kinkSheet (kinkArc true) (kinkLoop true) true 0)) ∧
    ((Cobordism.tube (kinkLoop true) 0 2).comp (kinkPunctured' true) =
      (kinkSheet (kinkLoop true) strandSmoothing true 0).comp
        (kinkSheet strandSmoothing (kinkLoop true) false 0)) ∧
    ((Cobordism.tube (kinkLoop true) 1 3).comp (kinkPunctured' true) =
      Cobordism.id (kinkLoop true)) := by
  simp only [Cobordism.comp_eq_compSearch]
  decide +kernel

/-- The data of invariance under the first Reidemeister move for the kink whose `0`-smoothing has
a loop: `F` is a curtain with a torus, one disk removed, bounded by the loop, minus the saddle;
`G` is a curtain with a disk bounded by the loop; so is the homotopy. -/
noncomputable def kinkRetractBot :
    CubeRetractBot (X := fun s => Cob3l.of ((kink false).smoothing s)) (kink false).cubeEdgeMap
      (Cob3l.of strandSmoothing) where
  F := Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop false) false 1) -
    Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop false) true 0)
  G := Cob3l.homMk (kinkSheet (kinkLoop false) strandSmoothing false 0)
  k := Cob3l.homMk (kinkSheet (kinkArc false) (kinkLoop false) false 0)
  F_comp_edge := by
    change (_ - _) ≫ Cob3l.homMk ((kink false).cubeCob ![false] ![true]) = 0
    rw [cubeCob_kink_false, Preadditive.sub_comp, Cob3l.homMk_comp, Cob3l.homMk_comp,
      kink_false_comp.1, sub_self]
  F_comp_G := by
    rw [Preadditive.sub_comp, Cob3l.homMk_comp, Cob3l.homMk_comp, kink_false_comp.2.1,
      kink_false_comp.2.2.1, Cob3l.homMk_addClosed_one, Cob3l.homMk_id, add_sub_cancel_right]
  edge_comp_k := by
    change Cob3l.homMk ((kink false).cubeCob ![false] ![true]) ≫ _ + _ =
      𝟙 (Cob3l.of (kinkLoop false))
    have h := Cob3l.homMk_fourTu (kinkPunctured false)
    rw [kink_false_comp.2.2.2.2.1, kink_false_comp.2.2.2.2.2.1, kink_false_comp.2.2.2.2.2.2.1,
      kink_false_comp.2.2.2.2.2.2.2, Cob3l.homMk_id] at h
    rw [cubeCob_kink_false, Preadditive.comp_sub, Cob3l.homMk_comp, Cob3l.homMk_comp,
      Cob3l.homMk_comp]
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h]
    abel
  k_comp_edge := by
    change _ ≫ Cob3l.homMk ((kink false).cubeCob ![false] ![true]) =
      𝟙 (Cob3l.of (kinkArc false))
    rw [cubeCob_kink_false, Cob3l.homMk_comp, kink_false_comp.2.2.2.1]
    exact Cob3l.homMk_id _

/-- The data of invariance under the first Reidemeister move for the kink whose `1`-smoothing has
a loop: `F` is a curtain with a disk bounded by the loop; `G` is a curtain with a torus, one disk
removed, bounded by the loop, minus the saddle; the homotopy is a curtain with a disk bounded by
the loop. -/
noncomputable def kinkRetractTop :
    CubeRetractTop (X := fun s => Cob3l.of ((kink true).smoothing s)) (kink true).cubeEdgeMap
      (Cob3l.of strandSmoothing) where
  F := Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop true) false 0)
  G := Cob3l.homMk (kinkSheet (kinkLoop true) strandSmoothing false 1) -
    Cob3l.homMk (kinkSheet (kinkLoop true) strandSmoothing true 0)
  k := Cob3l.homMk (kinkSheet (kinkLoop true) (kinkArc true) false 0)
  edge_comp_G := by
    change Cob3l.homMk ((kink true).cubeCob ![false] ![true]) ≫ (_ - _) = 0
    rw [cubeCob_kink_true, Preadditive.comp_sub, Cob3l.homMk_comp, Cob3l.homMk_comp,
      kink_true_comp.1, sub_self]
  F_comp_G := by
    rw [Preadditive.comp_sub, Cob3l.homMk_comp, Cob3l.homMk_comp, kink_true_comp.2.1,
      kink_true_comp.2.2.1, Cob3l.homMk_addClosed_one, Cob3l.homMk_id, add_sub_cancel_right]
  edge_comp_k := by
    change Cob3l.homMk ((kink true).cubeCob ![false] ![true]) ≫ _ =
      𝟙 (Cob3l.of (kinkArc true))
    rw [cubeCob_kink_true, Cob3l.homMk_comp, kink_true_comp.2.2.2.1]
    exact Cob3l.homMk_id _
  k_comp_edge := by
    change _ ≫ Cob3l.homMk ((kink true).cubeCob ![false] ![true]) + _ =
      𝟙 (Cob3l.of (kinkLoop true))
    have h := Cob3l.homMk_fourTu (kinkPunctured' true)
    rw [kink_true_comp.2.2.2.2.1, kink_true_comp.2.2.2.2.2.1, kink_true_comp.2.2.2.2.2.2.1,
      kink_true_comp.2.2.2.2.2.2.2, Cob3l.homMk_id] at h
    rw [cubeCob_kink_true, Preadditive.sub_comp, Cob3l.homMk_comp, Cob3l.homMk_comp,
      Cob3l.homMk_comp]
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h]
    abel

/-- In a kink, the arc that leaves the crossing at the dart `2` comes back to it at the dart
`1`. -/
theorem kink_pair_dart_two (b : Bool) :
    (kink b).arcs.pair (Sum.inr ⟨(0 : Fin 1), 2⟩) = Sum.inr ⟨(0 : Fin 1), 1⟩ := by
  revert b
  decide +kernel

/-- However the strand of a kink is directed, its crossing is positive for the kink whose
`0`-smoothing has a loop and negative for the other kink. -/
theorem OrientedTangleDiagram.numNegative_of_kink {a c : Bool} (b : Bool)
    (L : OrientedTangleDiagram [a, c]) (hL : L.toTangleDiagram = TangleDiagram.kink b) :
    L.numNegative = if b then 1 else 0 := by
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  subst hL
  have e1 : st (Sum.inr ⟨(0 : Fin 1), 1⟩) = !st (Sum.inr ⟨(0 : Fin 1), 2⟩) := by
    rw [← kink_pair_dart_two b]
    exact h1 (Sum.inr ⟨(0 : Fin 1), 2⟩)
  have e2 : st (Sum.inr ⟨(0 : Fin 1), 2⟩) = !st (Sum.inr ⟨(0 : Fin 1), 0⟩) := h2 (0 : Fin 1) 0
  have e3 : st (Sum.inr ⟨(0 : Fin 1), 0⟩) = st (Sum.inr ⟨(0 : Fin 1), 1⟩) := by
    rw [e1, e2, Bool.not_not]
  have hs : ∀ c' : Fin 1,
      OrientedTangleDiagram.sign (⟨TangleDiagram.kink b, st, h1, h2, h3, lf, hlf⟩ : OrientedTangleDiagram [a, c]) c' =
        if b then -1 else 1 := by
    intro c'
    obtain rfl : c' = 0 := Subsingleton.elim _ _
    change (if (st (Sum.inr ⟨(0 : Fin 1), 0⟩) == st (Sum.inr ⟨(0 : Fin 1), 1⟩)) != b
      then (1 : ℤ) else -1) = _
    rw [e3]
    cases b <;> simp
  unfold OrientedTangleDiagram.numNegative
  cases b
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c' _ => ?_)
    rw [hs c']
    decide
  · refine (congrArg Finset.card (Finset.filter_true_of_mem ?_)).trans ?_
    · intro c' _
      exact (hs c').trans (if_pos rfl)
    · rfl

/-- **Invariance under the first Reidemeister move, locally.**  The formal complex of an oriented
strand with a curl is homotopy equivalent to the formal complex of the strand, for all orders of
the crossings and of the states. -/
theorem nonempty_homotopyEquiv_bracket_kink {a c : Bool} (b : Bool)
    (L L' : OrientedTangleDiagram [a, c]) (hL : L.toTangleDiagram = kink b)
    (hL' : L'.toTangleDiagram = strand) (lo : LinearOrder L.Crossing)
    (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv (bracket L' lo' so').obj (bracket L lo so).obj) := by
  have hn := OrientedTangleDiagram.numNegative_of_kink b L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero L' (congrArg TangleDiagram.numCrossings hL')
  have hc : IsCommCube L.cubeEdgeMap := TangleDiagram.isCommCube_cubeEdgeMap_of_numCrossings_le_one _
    (le_of_eq (congrArg TangleDiagram.numCrossings hL))
  have hc' : IsCommCube L'.cubeEdgeMap := TangleDiagram.isCommCube_cubeEdgeMap_of_numCrossings_le_one _
    ((congrArg TangleDiagram.numCrossings hL').le.trans zero_le_one)
  rw [bracket_obj_of_isCommCube L hc, bracket_obj_of_isCommCube L' hc', hn, hn']
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  cases b
  · exact ⟨kinkRetractBot.homotopyEquiv (ι₀ := Fin 0)
      (X₀ := fun s => Cob3l.of (strand.smoothing s)) (e₀ := strand.cubeEdgeMap) hc' hc lo' so'
      0 lo so ![]⟩
  · exact ⟨kinkRetractTop.homotopyEquiv (ι₀ := Fin 0)
      (X₀ := fun s => Cob3l.of (strand.smoothing s)) (e₀ := strand.cubeEdgeMap) hc' hc lo' so'
      0 lo so ![]⟩

end BarNatan
