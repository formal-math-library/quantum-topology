/-
The value of a record beside the empty one.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.EmptyLink
import Canon.Lasagna.KhovanovTheory.Proofs.Split.FarUnion
import Canon.Lemmas.Knot.Cobordism.LevelHomotopy

/-!
# The unit of the product

A record without components drawn beside another changes only the numbering of the components.  So
the product with the class of the empty state is the value of the product cobordism.

## Main result

* `Lasagna.DrawnRecord.khProduct_khUnit`: the product with the class of the empty state.
-/

noncomputable section

open BarNatan CategoryTheory
open scoped Manifold TensorProduct

namespace Lasagna.DrawnRecord

variable (so : StateOrders) (k : Type) [CommRing k] [Module.Flat ℤ k]

omit [Module.Flat ℤ k] in
/-- The map of the renumbering that renames nothing is the identity. -/
theorem entriesMap_relabelEntry_refl (Y : OrientedTangleDiagram [])
    (e : Fin Y.numCrossings ≃ Fin Y.numCrossings) (he : e = Equiv.refl _)
    (π : Fin Y.arcs.loops ≃ Fin Y.arcs.loops) (hπ : π = Equiv.refl _)
    (hf : IsChainMap Y Y (relabelEntry e (fun _ => 0) π)) (r : ℤ) :
    entriesMap so hf r = LinearMap.id := by
  rw [entriesMap, OrientedTangleDiagram.bracketMap_relabelEntry_refl Y e he π hπ,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Beside the empty record a record keeps its diagram up to the numbering of the components. -/
theorem exists_value_unionEmpty_eq_id {X Y : DrawnRecord} (hX : X.frame.n = 0)
    (h : X.IsLeftOf Y) :
    ∃ I : Knot.LinkCobordism Y.link (X.beside Y (OrientedTangleDiagram.unionEmpty Y.diagram
        (numCrossings_eq_zero hX) (loops_eq_zero hX) (regions_eq_one hX)) h).link,
      (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ Y.link.carrier) ∧
        value so Y (X.beside Y _ h) I = fun _ => LinearMap.id := by
  obtain ⟨I, hI, hIso⟩ := exists_isPlanarIsotopy_unionEmpty hX h
  exact ⟨I, hI, (isIntegralValue_value so (Y := X.beside Y _ h) I).eq
    (ClarkMorrisonWalker.IsIntegralValue.of_isPlanarIsotopy_frames Y.shows'
      (X.beside Y _ h).shows' hIso)⟩

/-- **The empty record is a unit**: in a union with it the product with the class of the empty
state is the value of the cobordism in which nothing moves. -/
theorem khProduct_khUnit {X Y : DrawnRecord} (hX : X.frame.n = 0) {W : OrientedTangleDiagram []}
    (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y)
    {E : Knot.LinkCobordism Y.link (X.beside Y u h).link}
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier) (q : ℤ) (hq : 0 + q = q)
    (y : k ⊗[ℤ] khTotal so Y.diagram q) :
    khProduct so k u 0 q q hq (khUnit so k X.diagram (numCrossings_eq_zero hX)) y =
      (value so Y (X.beside Y u h) E q).baseChange k y := by
  set v := OrientedTangleDiagram.unionEmpty Y.diagram (numCrossings_eq_zero hX) (loops_eq_zero hX)
    (regions_eq_one hX)
  obtain ⟨I, hI, hval⟩ := exists_value_unionEmpty_eq_id so hX h
  set C := Knot.LinkCobordism.cylinder (X.beside Y v h).link
  have hc := productCommutes_change so k v u h 0 q q hq
    (khUnit so k X.diagram (numCrossings_eq_zero hX)) y
  rw [LinearMap.baseChange_id, LinearMap.baseChange_id, LinearMap.id_apply,
    LinearMap.id_apply] at hc
  have hcross : v.crossingOfEmpty (numCrossings_eq_zero hX) = Equiv.refl _ := Equiv.ext fun _ => rfl
  have hloop : v.loopOfEmpty (loops_eq_zero hX) = Equiv.refl _ := Equiv.ext fun _ => rfl
  rw [← hc, khProduct_of_empty so k v _ (loops_eq_zero hX),
    OrientedTangleDiagram.orientedSign_unionEmpty, Int.cast_one, one_smul,
    entriesMap_relabelEntry_refl so _ _ hcross _ hloop, LinearMap.baseChange_id]
  refine congrArg (fun g : khTotal so Y.diagram q →ₗ[ℤ] khTotal so W q => g.baseChange k y) ?_
  have hcar : (X.beside Y v h).link.carrier = Y.link.carrier := by
    obtain ⟨ε, hε, htop⟩ := I.top'
    exact Set.ext fun x => ((htop 2 (by linarith)).1 x).symm.trans (hI x 2)
  have hiso : (I.stack C).IsotopicB E := by
    refine Knot.LinkCobordism.isotopicB_of_homotopic_levels (I.stack C) E
      (H := fun _ _ => Y.link) (fun i => (Y.link.contDiff i).comp contDiff_snd) one_pos
      (fun _ _ _ _ => rfl) 0 0 (fun t x => ?_) (fun t x => hE x t)
      (fun _ _ i => ⟨i, fun _ => rfl⟩)
    show t ≤ 1 / 2 ∧ (x, 2 * t) ∈ I.carrier ∨
      1 / 2 ≤ t ∧ x ∈ (X.beside Y v h).link.carrier ↔ _
    rw [hI, hcar]
    exact ⟨fun hx => hx.elim And.right And.right,
      fun hx => (le_total t (1 / 2)).imp (⟨·, hx⟩) (⟨·, hx⟩)⟩
  refine Eq.trans ?_ (congrFun (value_eq_of_isotopicB (X' := X.beside Y u h) so hiso) q)
  exact ((value_stack so (Y := X.beside Y v h) (Z := X.beside Y u h) I C q).trans
    ((congrArg (_ ∘ₗ ·) (congrFun hval q)).trans (LinearMap.comp_id _))).symm

end Lasagna.DrawnRecord

end
