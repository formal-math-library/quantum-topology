/-
Composites of the operations of arc diagrams on dotted cobordisms, read on a given diagram.
-/
import Canon.Lemmas.BarNatan.DottedPlanarAssoc

/-!
# Composites of operations, with the slots named anew

The associativity of the operations of planar arc diagrams compares the composite of the
operations of `D` and of the `E i` with the operation of `(D.subst E).reindex e`.  In use the
composite diagram is given, with hole sizes that equal those of the substituted diagram only
propositionally.  Here the comparison is stated for such a given diagram, with the arcs compared
point by point.

## Main results

* `BarNatan.ShiftedDotted.castShift`: the categories with equally many boundary points.
* `BarNatan.ArcDiagram.shiftedDotOpComposeIso`: the composite of operations is the operation of
  the composite diagram, naturally.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The identity between the categories of shifted smoothings with equally many boundary
points. -/
noncomputable def ShiftedDotted.castShift {p q : ℕ} (h : p = q) :
    ShiftedDotted R p ⥤ ShiftedDotted R q :=
  h ▸ 𝟭 (ShiftedDotted R p)

namespace ArcDiagram

section Compose

variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}

/-- The marked points of a substituted diagram as marked points of a diagram whose holes are
named along a bijection and have the same sizes. -/
def joinEnd (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) : ArcEnd ι' ks' k :=
  Sum.map id (fun y => ⟨e y.1, Fin.cast ((congrArg (fun w : Σ i, κ i => ls w.1 w.2)
    (e.symm_apply_apply y.1)).symm.trans (h (e y.1))) y.2⟩) x

omit [Fintype ι'] [LinearOrder ι'] in
/-- A diagram is the reindexed substitution when its arcs and closed arcs are the same. -/
theorem eq_reindex_subst_of_joinEnd (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (e : (Σ i, κ i) ≃ ι')
    (T : ArcDiagram ι' (fun c => ls (e.symm c).1 (e.symm c).2) k)
    (hp : ∀ x, T.pair (joinEnd e (fun _ => rfl) x) =
      joinEnd e (fun _ => rfl) ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) : (D.subst E).reindex e = T := by
  refine eq_of_pair_eq (fun x => ?_) hl.symm
  have hj : ∀ y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k,
      reindexEnd e y = joinEnd e (fun _ => rfl) y := fun _ => rfl
  have h := hp (reindexEndSymm e x)
  rw [← hj (reindexEndSymm e x), reindexEnd_reindexEndSymm] at h
  exact h.symm

/-- **The composite of the operations of arc diagrams is the operation of the composite
diagram**, naturally in all morphisms of degree `0`, for any diagram `T` with the arcs and closed
arcs of the substitution, its holes named along `e`. -/
noncomputable def shiftedDotOpComposeIso (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) :
    sigmaComp (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) (Equiv.refl _)
        (fun i => (E i).shiftedDotOp (R := R) (hE i)) (D.shiftedDotOp (R := R) hD) ≅
      Functor.pi' (fun c => Pi.eval (fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2))
          (e.symm c) ⋙ ShiftedDotted.castShift R (h c)) ⋙ T.shiftedDotOp (R := R) hT := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  obtain rfl := eq_reindex_subst_of_joinEnd D E e T hp hl
  exact shiftedDotOpSubstIso R D E hD hE e hT ≪≫ NatIso.ofComponents (fun _ => Iso.refl _)
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)

end Compose

end ArcDiagram

end BarNatan
