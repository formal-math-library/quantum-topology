/-
Records beside the empty one.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside
import Canon.Lemmas.BarNatan.Union.ProductNatural
import Canon.Lemmas.Knot.Beside.Union

/-!
# Records beside the empty one

A record without components has no crossings, no closed curves and one region.  A diagram is a union
of itself with such a record, which changes only the numbering of the components.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.unionEmpty`: a diagram as its union with the empty record.
* `Lasagna.DrawnRecord.exists_isPlanarIsotopy_unionEmpty`: nothing moves.
-/

noncomputable section

open BarNatan CategoryTheory
open scoped Manifold

namespace BarNatan.OrientedTangleDiagram

variable {X : OrientedTangleDiagram []} (Y : OrientedTangleDiagram []) (hn : X.numCrossings = 0)
  (hl : X.arcs.loops = 0) (hr : X.regions = 1)

/-- A diagram as its union with a record without crossings and closed curves that has one
region. -/
def unionEmpty : Union X Y Y :=
  haveI : IsEmpty (Fin X.numCrossings) := by rw [hn]; infer_instance
  haveI : IsEmpty (Fin X.arcs.loops) := by rw [hl]; infer_instance
  haveI : Subsingleton (Fin X.regions) := by rw [hr]; infer_instance
  haveI : IsEmpty (ArcEnd (Fin X.numCrossings) (fun _ => 4) ([] : List Bool).length) :=
    ⟨fun x => x.elim Fin.elim0 fun y => isEmptyElim y.1⟩
  { crossing := Equiv.emptySum _ _
    loop := Equiv.emptySum _ _
    regionLeft := fun _ => Y.base none
    regionRight := id
    regionLeft_injective := fun _ _ _ => Subsingleton.elim _ _
    regionRight_injective := Function.injective_id
    region_eq_iff := fun _ _ => ⟨fun e => ⟨Subsingleton.elim _ _, e.symm⟩, fun e => e.2.symm⟩
    region_surjective := fun c => Or.inr ⟨c, rfl⟩
    base_eq := rfl
    pair_left := fun x => isEmptyElim x
    pair_right := fun x => by
      have e : ∀ z, crossingPoint (Equiv.emptySum (Fin X.numCrossings) (Fin Y.numCrossings) ∘
          Sum.inr) z = z := fun z => by rcases z with q | ⟨c, p⟩ <;> rfl
      exact (congrArg Y.arcs.pair (e x)).trans (e _).symm
    oddOver_left := fun c => isEmptyElim c
    oddOver_right := fun _ => rfl
    start_left := fun x => isEmptyElim x
    start_right := fun x => by rcases x with q | ⟨c, p⟩ <;> rfl
    region_left := fun x => isEmptyElim x
    region_right := fun x => by rcases x with q | ⟨c, p⟩ <;> rfl
    sides_left := fun l => isEmptyElim l
    sides_right := fun l => (congrFun Sym2.map_id (Y.sides l)).symm
    left_left := fun l => isEmptyElim l
    left_right := fun _ => rfl }

theorem unionEmpty_crossing_inr (c : Fin Y.numCrossings) :
    (unionEmpty Y hn hl hr).crossing (Sum.inr c) = c :=
  rfl

theorem unionEmpty_loop_inr (l : Fin Y.arcs.loops) :
    (unionEmpty Y hn hl hr).loop (Sum.inr l) = l :=
  rfl

/-- The sign of this union is one. -/
theorem orientedSign_unionEmpty : (unionEmpty Y hn hl hr).orientedSign = 1 :=
  (unionEmpty Y hn hl hr).stateSign_of_empty hn (fun _ _ h => h) _ _

/-- The map of the renumbering that renames nothing is the identity. -/
theorem bracketMap_relabelEntry_refl (e : Fin Y.numCrossings ≃ Fin Y.numCrossings)
    (he : e = Equiv.refl _) (π : Fin Y.arcs.loops ≃ Fin Y.arcs.loops) (hπ : π = Equiv.refl _)
    (hf : IsChainMap Y Y (relabelEntry e (fun _ => 0) π)) {so : LinearOrder Y.State} :
    bracketMap Y Y so so (relabelEntry e (fun _ => 0) π) hf = 𝟙 _ := by
  subst he hπ
  have hd : relabelEntry (X := Y) (Y := Y) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) =
      cubeDelta fun u => Cob3l.of (Y.smoothing u) := by
    funext a a'
    by_cases ha : a = a'
    · subst ha
      exact (BarNatan.relabelEntry_refl a).trans (by simp [cubeDelta])
    · rw [relabelEntry, if_neg fun hc => ha (funext fun c => (hc c).symm)]
      simp [cubeDelta, ha]
  have key : ∀ (x : ∀ (a : Y.State) (b : Y.State),
      Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (Y.smoothing b)) (hx : IsChainMap Y Y x),
      x = (cubeDelta fun u => Cob3l.of (Y.smoothing u)) → bracketMap Y Y so so x hx = 𝟙 _ := by
    rintro x hx rfl
    exact bracketMap_cubeDelta ..
  exact key _ hf hd

end BarNatan.OrientedTangleDiagram

namespace Lasagna.DrawnRecord

variable {X Y : DrawnRecord}

/-- A record without components has no crossings. -/
theorem numCrossings_eq_zero (h : X.frame.n = 0) : X.diagram.numCrossings = 0 := by
  by_contra hc
  exact Fin.elim0 (h ▸ X.frame.comp (⟨0, Nat.pos_of_ne_zero hc⟩, 0))

/-- A record without components has no closed curves. -/
theorem loops_eq_zero (h : X.frame.n = 0) : X.diagram.arcs.loops = 0 := by
  by_contra hc
  exact Fin.elim0 (h ▸ (X.frame.loop ⟨0, Nat.pos_of_ne_zero hc⟩).1)

/-- A record without components has one region. -/
theorem regions_eq_one (h : X.frame.n = 0) : X.diagram.regions = 1 := by
  have : IsEmpty (Fin X.frame.n) := h ▸ Fin.isEmpty'
  obtain ⟨C, hC, hq, -⟩ := X.shows'
  have hall : ∀ r, C r = Set.univ := fun r => by
    obtain ⟨q, -, e⟩ := hq r
    rw [e, Set.iUnion_of_empty, Set.compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  have : Subsingleton (Fin X.diagram.regions) := ⟨fun r r' => hC ((hall r).trans (hall r').symm)⟩
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 this) (X.diagram.base none).pos

/-- Beside the empty record a record keeps its diagram up to the numbering of the components. -/
theorem exists_isPlanarIsotopy_unionEmpty (hX : X.frame.n = 0) (h : X.IsLeftOf Y) :
    ∃ I : Knot.LinkCobordism Y.link (X.beside Y (OrientedTangleDiagram.unionEmpty Y.diagram
        (numCrossings_eq_zero hX) (loops_eq_zero hX) (regions_eq_one hX)) h).link,
      (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ Y.link.carrier) ∧
        Knot.IsPlanarIsotopy Y.frame (X.beside Y (OrientedTangleDiagram.unionEmpty Y.diagram
          (numCrossings_eq_zero hX) (loops_eq_zero hX) (regions_eq_one hX)) h).frame I := by
  set v := OrientedTangleDiagram.unionEmpty Y.diagram (numCrossings_eq_zero hX) (loops_eq_zero hX)
    (regions_eq_one hX)
  let e : Fin Y.frame.n ≃ Fin (X.frame.n + Y.frame.n) :=
    { toFun := Fin.natAdd X.frame.n
      invFun := fun i => ⟨i.1, by have := i.2; omega⟩
      left_inv := fun i => Fin.ext (by simp [hX])
      right_inv := fun i => Fin.ext (by simp [hX]) }
  exact Knot.Frame.exists_isPlanarIsotopy_of_link_eq Y.frame (X.beside Y v h).frame e
    (fun i θ => Knot.Link.append_natAdd X.frame.link Y.frame.link
      (Knot.Frame.disjoint_of_apart h.apart) i θ)
    (fun d => (Knot.Frame.besideComp_inr v.toCodeUnion X.frame Y.frame d.1 d.2))
    (fun d => (Knot.Frame.besidePar_inr v.toCodeUnion X.frame Y.frame d.1 d.2))
    (fun j => Knot.Frame.beside_loop_inr v.toCodeUnion X.frame Y.frame h.apart j)

end Lasagna.DrawnRecord

end
