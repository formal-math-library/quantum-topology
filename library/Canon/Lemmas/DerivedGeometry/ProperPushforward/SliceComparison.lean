import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Comparing initial points of a map over different slices

Let `p : X ⟶ K` be a map, `z` and `z'` vertices of `K` joined by an edge, `w` initial among the
vertices of `X` under `z` and `w'` a vertex under `z'`.  Then an edge from the vertex of `w` to
that of `w'` makes the square of arrows commute in the homotopy category of `K`.

## Main results

* `DerivedGeometry.exists_edge_sliceVertices`: the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

/-- Equality of the classes of two edges passes to edges with the same simplices. -/
theorem homMk_eq_of_edge_eq {K : SSet.{u}} {a r r' : K _⦋0⦌} (hr : r = r') (s s' : Edge a r)
    (h : HomotopyCategory.homMk s.toTruncated = HomotopyCategory.homMk s'.toTruncated)
    (t t' : Edge a r') (ht : t.edge = s.edge) (ht' : t'.edge = s'.edge) :
    HomotopyCategory.homMk t.toTruncated = HomotopyCategory.homMk t'.toTruncated := by
  subst hr
  obtain rfl := SSet.Edge.ext ht
  obtain rfl := SSet.Edge.ext ht'
  exact h

/-- **Initial points over slices compare along edges.** -/
theorem exists_edge_sliceVertices {X K : SSet.{u}} [Quasicategory K] (p : X ⟶ K) {z z' : K _⦋0⦌}
    (b : Edge z z') {w : (pullback p (altSlice.forget (SSet.const z : Δ[0] ⟶ K))) _⦋0⦌}
    (hw : IsStronglyInitial w) {x x' : X _⦋0⦌}
    (hx : (pullback.fst p (altSlice.forget (SSet.const z : Δ[0] ⟶ K))).app _ w = x)
    (c : Edge z (p.app _ x)) (hc : c.edge =
      (slicePointEdge ((pullback.snd p (altSlice.forget (SSet.const z : Δ[0] ⟶ K))).app _ w)).edge)
    (c' : Edge z' (p.app _ x')) :
    ∃ ν : Edge x x', (HomotopyCategory.homMk (V := (truncation 2).obj K) b.toTruncated) ≫
        HomotopyCategory.homMk c'.toTruncated =
      HomotopyCategory.homMk c.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map p)).map
          (HomotopyCategory.homMk ν.toTruncated) := by
  subst hx
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk c'.toTruncated)
  refine Exists.imp (fun ν h => hd.symm.trans h) ?_
  let σz := altSlice.forget (SSet.const z : Δ[0] ⟶ K)
  let v := altSlice.edgeVertex z d
  have hv : σz.app _ v = p.app _ x' :=
    (slicePointEdge v).tgt_eq.symm.trans
      ((congrArg (K.δ 0) (slicePointEdge_edgeVertex d)).trans d.tgt_eq)
  let m := SSet.yonedaEquiv (pullback.lift (f := p) (g := σz) (SSet.yonedaEquiv.symm x')
    (SSet.yonedaEquiv.symm v) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv]))
  have hm₁ : (pullback.fst p σz).app _ m = x' := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hm₂ : (pullback.snd p σz).app _ m = v := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨e⟩ := hw.nonempty_edge m
  refine ⟨(e.map (pullback.fst p σz)).ofEq rfl hm₁, ?_⟩
  have hid : IsStronglyInitial (sliceIdentity z) := HomInitial.isStronglyInitial_identity z
  let σ := (e.map (pullback.snd p σz)).ofEq rfl hm₂
  obtain ⟨e₁⟩ := hid.nonempty_edge ((pullback.snd p σz).app _ w)
  obtain ⟨e₂⟩ := hid.nonempty_edge v
  obtain ⟨t⟩ := hid.nonempty_compStruct e₁ σ e₂
  have hz : σz.app _ (sliceIdentity z) = z := SSet.yonedaEquiv_const z
  have hw₁ : σz.app _ ((pullback.snd p σz).app _ w) =
      p.app _ ((pullback.fst p σz).app _ w) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) w) (pullback.condition (f := p) (g := σz))).symm
  have h₁ : HomotopyCategory.homMk c.toTruncated =
      HomotopyCategory.homMk (((e₁.map σz).ofEq hz hw₁)).toTruncated := by
    have h := homMk_slicePointEdge e₁ ((e₁.map σz).ofEq hz rfl) rfl
    exact homMk_eq_of_edge_eq hw₁ _ _ h _ _ hc rfl
  have h₂ : HomotopyCategory.homMk d.toTruncated =
      HomotopyCategory.homMk (((e₂.map σz).ofEq hz hv)).toTruncated := by
    have h := homMk_slicePointEdge e₂ ((e₂.map σz).ofEq hz rfl) rfl
    exact homMk_eq_of_edge_eq hv _ _ h _ _ (slicePointEdge_edgeVertex d).symm rfl
  rw [h₁, h₂]
  refine Eq.symm ((congrArg (HomotopyCategory.homMk _ ≫ ·)
    (SSet.Truncated.mapHomotopyCategory_homMk _ _)).trans ?_)
  have t' : Edge.CompStruct ((e₁.map σz).ofEq hz hw₁)
      (((e.map (pullback.fst p σz)).ofEq rfl hm₁).map p) ((e₂.map σz).ofEq hz hv) :=
    (t.map σz).ofEq rfl
      (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) (pullback.condition (f := p) (g := σz))).symm rfl
  exact HomotopyCategory.homMk_comp_homMk t'.toTruncated

end DerivedGeometry

end
