/-
Placing oriented tangle diagrams into the holes of oriented planar arc diagrams in two stages.
-/
import Canon.Lemmas.BarNatan.RegionSubstReindex
import Canon.Lemmas.BarNatan.TangleActRegions

/-!
# Placing oriented tangle diagrams into holes in two stages

Let records `E i` of oriented planar arc diagrams be placed into the holes of a record `D`, with
result `F`, and let oriented tangle diagrams `T i j` be given for the holes of the `E i`.
Placing the `T i j` into the holes of `F` gives a record of the same oriented tangle diagram as
placing them into the holes of the `E i` and the results into the holes of `D`.

## Main results

* `BarNatan.OrientedTangleDiagram.ofOutside_reindex_iso`: two numberings of the holes of a
  record of an oriented planar arc diagram whose holes are small disks around crossings give
  records of one oriented tangle diagram.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.assoc`: placing oriented tangle diagrams into
  holes in two stages.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- Let `L` be a record of an oriented planar arc diagram whose holes, labelled by any finite
type, are small disks around crossings: the strand at the dart `p` of the crossing `x` is
directed away from the crossing iff `st x p`, and the strand through the darts `1` and `3` of
`x` passes over iff `odd x`.  Two numberings `ε₁` and `ε₂` of the crossings give records of one
oriented tangle diagram. -/
theorem ofOutside_reindex_iso {ι : Type} [Fintype ι] [DecidableEq ι] (st : ι → Fin 4 → Bool)
    (hst : ∀ x p, st x (p + 2) = !st x p) (odd : ι → Bool)
    (L : OrientedPlanarArcCode ι (fun x => dartString (st x)) s) {n₁ n₂ : ℕ} (ε₁ : ι ≃ Fin n₁)
    (ε₂ : ι ≃ Fin n₂) :
    (ofOutside (fun c => st (ε₁.symm c)) (fun _ p => hst _ p) (L.reindex ε₁)
        fun c => odd (ε₁.symm c)).Iso
      (ofOutside (fun c => st (ε₂.symm c)) (fun _ p => hst _ p) (L.reindex ε₂)
        fun c => odd (ε₂.symm c)) := by
  have hkey : ∀ x : ArcEnd (Fin n₁) (fun _ => 4) s.length,
      (reindexEndSymm (ks := fun _ : ι => 4) ε₂
        (TangleDiagram.relabel (ε₁.symm.trans ε₂) (fun _ => 0) x) :
          ArcEnd ι (fun _ => 4) s.length) = reindexEndSymm (ks := fun _ : ι => 4) ε₁ x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · show (Sum.inr ⟨ε₂.symm (ε₂ (ε₁.symm c)), p + 0⟩ : ArcEnd ι (fun _ => 4) s.length) =
        Sum.inr ⟨ε₁.symm c, p⟩
      rw [Equiv.symm_apply_apply, add_zero]
  have hkey' : ∀ y : ArcEnd ι (fun _ => 4) s.length,
      TangleDiagram.relabel (ε₁.symm.trans ε₂) (fun _ => 0)
        (reindexEnd (ks := fun _ : ι => 4) ε₁ y) = reindexEnd (ks := fun _ : ι => 4) ε₂ y := by
    rintro (q | ⟨x, p⟩)
    · rfl
    · show (Sum.inr ⟨ε₂ (ε₁.symm (ε₁ x)), p + 0⟩ : ArcEnd (Fin n₂) (fun _ => 4) s.length) =
        Sum.inr ⟨ε₂ x, p⟩
      rw [Equiv.symm_apply_apply, add_zero]
  refine ⟨ε₁.symm.trans ε₂, fun _ => 0, Equiv.refl _, Equiv.refl _, fun x => ?_, fun c => ?_,
    fun x => ?_, fun x => ?_, rfl, fun l => (congrFun Sym2.map_id' _).symm, fun _ => rfl⟩
  · exact (congrArg (fun w => reindexEnd (ks := fun _ : ι => 4) ε₂ (L.toArcDiagram.pair w))
      (hkey x)).trans (hkey' _).symm
  · show odd (ε₂.symm (ε₂ (ε₁.symm c))) = _
    rw [Equiv.symm_apply_apply, show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by
      decide, Bool.bne_false]
    rfl
  · rcases x with q | ⟨c, p⟩
    · rfl
    · show st (ε₂.symm (ε₂ (ε₁.symm c))) (p + 0) = st (ε₁.symm c) p
      rw [Equiv.symm_apply_apply, add_zero]
  · exact congrArg L.toPlanarArcCode.region (hkey x)

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

/-- **Placing oriented tangle diagrams into holes in two stages.**  Let `F` be a record of the
result of placing the records `E i` of oriented planar arc diagrams into the holes of `D`, its
holes numbered hole after hole of `D`, and let `T i j` be oriented tangle diagrams for the holes
of the `E i`.  If `V i` is a result of placing the `T i j` into the holes of `E i`, `U` is a
result of placing the `V i` into the holes of `D`, and `W` is a result of placing the `T i j`
into the holes of `F`, then `W` and `U` are records of one oriented tangle diagram. -/
theorem IsActOriented.assoc {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {e : Fin d → ℕ} {ts : ∀ i, Fin (e i) → List Bool}
    {E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i)}
    {F : OrientedPlanarArcCode (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s}
    {T : ∀ i j, OrientedTangleDiagram (ts i j)} {V : ∀ i, OrientedTangleDiagram (ss i)}
    {U W : OrientedTangleDiagram s} (hF : D.IsSubst E finSigmaFinEquiv F)
    (hV : ∀ i, (E i).IsActOriented (T i) (V i)) (hU : D.IsActOriented V U)
    (hW : F.IsActOriented
      (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) W) : W.Iso U := by
  choose FV hFV hVeq using hV
  obtain rfl : V = fun i => OrientedTangleDiagram.ofOutside _ _ (FV i) _ := funext hVeq
  obtain ⟨FU, hFU, rfl⟩ := hU
  obtain ⟨FW, hFW, rfl⟩ := hW
  have hFU' : D.IsSubst FV finSigmaFinEquiv FU := hFU
  have key := IsSubst.exists_iso_reindex_of_assoc (D := D) (E := E)
    (G := fun i j => (T i j).outside) (τF := finSigmaFinEquiv)
    (τH := fun _ => finSigmaFinEquiv) (τK := finSigmaFinEquiv) (τW := finSigmaFinEquiv)
    (F := F) (H := FV) (K := FU) (W := FW) hF hFV hFU' hFW
  obtain ⟨L, hLW, hLU⟩ := key
  have h2 := OrientedTangleDiagram.ofOutside_reindex_iso
    (fun (x : (p : (i : Fin d) × Fin (e i)) × Fin (T p.1 p.2).numCrossings) p =>
      (T x.1.1 x.1.2).start (Sum.inr ⟨x.2, p⟩))
    (fun x p => (T x.1.1 x.1.2).start_opp x.2 p) (fun x => (T x.1.1 x.1.2).oddOver x.2) L
    ((Equiv.sigmaCongrLeft' finSigmaFinEquiv).trans finSigmaFinEquiv)
    ((Equiv.sigmaAssoc fun i j => Fin (T i j).numCrossings).trans
        ((Equiv.sigmaCongrRight fun x => finSigmaFinEquiv).trans finSigmaFinEquiv))
  have h1 := OrientedTangleDiagram.ofOutside_iso
    (fun (c : Fin (∑ i : Fin (∑ i, e i),
        (T (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).numCrossings)) p =>
      (T (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).2).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩))
    (fun c p => (T (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).2).start_opp _ p)
    (fun c => (T (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).1).2).oddOver (finSigmaFinEquiv.symm c).2)
    hLW
  have h3 := OrientedTangleDiagram.ofOutside_iso
    (fun (c : Fin (∑ i : Fin d, ∑ j : Fin (e i), (T i j).numCrossings)) p =>
      (T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).2).1).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).2).2, p⟩))
    (fun c p => (T (finSigmaFinEquiv.symm c).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).2).1).start_opp _ p)
    (fun c => (T (finSigmaFinEquiv.symm c).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).2).1).oddOver
        (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm c).2).2)
    hLU
  exact (h1.trans h2).trans h3.symm

end OrientedPlanarArcCode

end BarNatan
