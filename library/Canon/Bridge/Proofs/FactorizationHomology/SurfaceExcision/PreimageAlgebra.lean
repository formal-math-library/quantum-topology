/-
The algebras of preimages of intervals, from the inclusions of single intervals.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.UnionInvertible
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageMonoidal

/-!
# Algebras of preimages of intervals

The preimage of a disjoint union of intervals is the disjoint union of their preimages.  So a
symmetric monoidal functor on surfaces gives an algebra on `J` by the preimages under a function
`p` as soon as it inverts the inclusions of the preimages of one interval in another with the
same end points of `J`.

## Main results

* `FactorizationHomology.Mfld2Op.isAlgebra_preimage_of_forall_isBasic`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {G : (Mfld2Op.{u} s).1 ⟶ V}

/-- A symmetric monoidal functor on surfaces that inverts the inclusions of the preimages of
single intervals with the same end points gives an algebra on `J`. -/
theorem isAlgebra_preimage_of_forall_isBasic [hq : IsSymmetricMonoidal q]
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G) (M : Surface.{u} s) (J : Set ℝ) (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J)
    (h : ∀ (I I' : Set ℝ) (hI : IntervalOp.IsBasic J I) (hI' : IntervalOp.IsBasic J I')
      (hle : I ⊆ I'), (∀ x ∈ I', IsLeast J x ∨ IsGreatest J x → x ∈ I) →
      IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom
        (M.homOfLE (U := M.preimageOpens p hp ⟨I, hI.isDiscLike⟩)
          (V := M.preimageOpens p hp ⟨I', hI'.isDiscLike⟩) fun _ hx => hle hx)))))) :
    IntervalOp.IsAlgebra J q ((preimage M J p hp).1.1 ≫ G) := by
  refine ⟨hq, isSymMonFunctor_preimage_comp hG M J p hp, fun U U' hUU' => ?_⟩
  have hU := hUU'.isDiscLike_left
  have hU' := hUU'.isDiscLike_right
  have hsub := hUU'.subset
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := hUU'
  have hle : M.preimageOpens p hp ⟨_, hU⟩ ≤ M.preimageOpens p hp ⟨_, hU'⟩ := fun _ hx => hsub hx
  have hedge : G.app _ ((preimage M J p hp).1.1.app _
      (IntervalOp.inclEdge.{u} hU hU' hsub).edge) =
      G.app _ (OperadicNerve.edge (singleHom (M.homOfLE hle))) := by
    refine congrArg (G.app (op ⦋1⦌)) ?_
    refine (congrArg ((CoherentNerve.ofNerve _).app _)
      (CoherentNerve.mk₁_comp _ (preimage.functor M p hp))).trans (congrArg OperadicNerve.edge ?_)
    refine Subtype.ext (funext fun i => ?_)
    refine (M.preimageComponent_of_eq_some p hp (IntervalOp.Fam.homMk
      (X := IntervalOp.Fam.single.{u} hU) (Y := IntervalOp.Fam.single hU') some
      (IntervalOp.Fam.isAdmissible_some_single hU hU' hsub)) (i := i) (j := i) rfl).trans ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    rfl
  refine isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (G.app _ (OperadicNerve.edge (singleHom (M.homOfLE hle))))) hedge.symm ?_
  refine isInvertibleEdge_map_of_isDisjointUnion hG
    (Surface.isDisjointUnion_homOfLE M (fun i => M.preimageOpens p hp ⟨I i, (hI i).1.isDiscLike⟩)
      _ (fun i _ hx => mem_iUnion.2 ⟨i, hx⟩)
      (fun i j hij => ((hd hij).mono (hI i).2.2.1 (hI j).2.2.1).preimage p)
      fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (show p x ∈ ⋃ i, I i from hx)
        exact mem_iUnion.2 ⟨i, hi⟩)
    (Surface.isDisjointUnion_homOfLE M
      (fun i => M.preimageOpens p hp ⟨I' i, (hI i).2.1.isDiscLike⟩)
      _ (fun i _ hx => mem_iUnion.2 ⟨i, hx⟩) (fun i j hij => (hd hij).preimage p)
      fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (show p x ∈ ⋃ i, I' i from hx)
        exact mem_iUnion.2 ⟨i, hi⟩)
    (fun i => M.homOfLE fun _ hx => (hI i).2.2.1 hx) _
    (fun i => (M.homOfLE_comp _ _).trans (M.homOfLE_comp _ _).symm) fun i => ?_
  exact h _ _ (hI i).1 (hI i).2.1 (hI i).2.2.1 (hI i).2.2.2

end FactorizationHomology.Mfld2Op
