/-
A functor with descent along discs inverts an inclusion that it inverts piece by piece.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringMaps
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.UnionInvertible
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.OpensDiagram

/-!
# Inclusions inverted piece by piece

Let an open subset of a surface be the union of pairwise disjoint open pieces, possibly
infinitely many.  A symmetric monoidal functor with descent along discs inverts the inclusion of
an open subset `W₀` of it as soon as it inverts that of the trace of `W₀` on every piece: the
values at the finite unions of pieces have the value at the whole as colimit.

## Main results

* `FactorizationHomology.Bridge.isEquivalenceEdge_opensValues_iff`
* `FactorizationHomology.Bridge.HasDiscDescent.isInvertibleEdge_of_pieces`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat TopologicalSpace
open FactorizationHomology.Mfld2Op (singleHom)

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F : (Mfld2Op.{u} s).1 ⟶ V}

/-- The value of the underlying map of `F` at an inclusion of open subsets is an equivalence
exactly when `F` inverts the inclusion. -/
theorem isEquivalenceEdge_opensValues_iff (hF : F ≫ q = (Mfld2Op.{u} s).2) (N : Surface.{u} s)
    {W W' : Opens N} (h : W ≤ W') :
    IsEquivalenceEdge_o ((elementEdge (X := N.OpensOver)
      (a := (ULift.up W : ULift.{u + 1} (Opens N))) (b := (ULift.up W' : ULift.{u + 1} (Opens N)))
      (WithTop.coe_le_coe.2 h)).map (opensValues (underlyingMap F hF) N)) ↔
      IsInvertibleEdge
        (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE h))))) := by
  have hc := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q (NFin.pt 1)
  let e := ((elementEdge (X := N.OpensOver)
    (a := (ULift.up W : ULift.{u + 1} (Opens N))) (b := (ULift.up W' : ULift.{u + 1} (Opens N)))
    (WithTop.coe_le_coe.2 h)).map (opensValues (underlyingMap F hF) N)).edge
  have he : e.1 = F.app _ (OperadicNerve.edge (singleHom (N.homOfLE h))) :=
    congrArg (F.app (op ⦋1⦌)) (congrArg ((CoherentNerve.ofNerve _).app _)
      ((CoherentNerve.mk₁_comp (homOfLE (WithTop.coe_le_coe.2 h :
        ((ULift.up W : ULift.{u + 1} (Opens N)) : N.OpensOver) ≤
          (ULift.up W' : ULift.{u + 1} (Opens N)))) N.opensFunctor).trans
        (congrArg ComposableArrows.mk₁ (Subtype.ext rfl))))
  rw [← isInvertibleEdge_iff_isEquivalenceEdge]
  constructor
  · intro hi
    refine isInvertibleEdge_of_edge_eq ?_ (hi.map (underlying q).ι)
    exact he
  · intro hi
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl (hc.isInvertibleEdge_fibre e ?_)
    rw [he]
    exact isCoCartesianEdge_of_isEquivalenceEdge hc.1
      ((isInvertibleEdge_iff_isEquivalenceEdge _).1 hi)

/-- A symmetric monoidal functor with descent along discs inverts the inclusion of `W₀` in the
union `W` of disjoint pieces as soon as it inverts that of its trace on every piece. -/
theorem HasDiscDescent.isInvertibleEdge_of_pieces (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    {N : Surface.{u} s} {P : Opens N → Prop} {pts : Set N}
    (hdesc : HasDiscDescent (underlyingMap F hF.1) N P pts) {ι : Type u} (piece : ι → Opens N)
    (hdisj : Pairwise fun i j => Disjoint (piece i : Set N) (piece j)) (W W₀ : Opens N)
    (hW₀ : W₀ ≤ W) (hsub : ∀ i, piece i ≤ W) (hcover : (W : Set N) ⊆ ⋃ i, piece i)
    (hinv : ∀ i, IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge
      (singleHom (N.homOfLE (inf_le_left : piece i ⊓ W₀ ≤ piece i))))))) :
    IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE hW₀))))) := by
  classical
  have hc := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q (NFin.pt 1)
  let union : Finset ι → Opens N := fun t =>
    ⟨⋃ i ∈ t, (piece i : Set N), isOpen_biUnion fun i _ => (piece i).isOpen⟩
  have hmem : ∀ (t : Finset ι) (x : N), x ∈ union t ↔ ∃ i ∈ t, x ∈ piece i := fun t x =>
    ⟨fun hx => by simpa [union] using hx, fun ⟨i, hi, hx⟩ => mem_biUnion (x := i) hi hx⟩
  have huniq : ∀ {i j : ι} {x : N}, x ∈ piece i → x ∈ piece j → i = j := fun {i j x} hi hj =>
    hdisj.eq (not_disjoint_iff.2 ⟨x, hi, hj⟩)
  refine (isEquivalenceEdge_opensValues_iff hF.1 N hW₀).1
    (hdesc.isEquivalenceEdge_of_cover (T := ULift.{u + 1} (Finset ι)) (fun t => union t.down)
      (fun {t t'} a x hx => ?_) ((ULift.up W : ULift.{u + 1} (Opens N)) : N.OpensOver)
      (fun t => WithTop.coe_le_coe.2 fun x hx => ?_) (fun S hS _ hSW => ?_)
      (fun U _ ⟨t₀, ht₀⟩ => ?_) W₀ (WithTop.coe_le_coe.2 hW₀) fun t => ?_)
  · obtain ⟨i, hi, hx⟩ := (hmem _ _).1 hx
    exact (hmem _ _).2 ⟨i, (leOfHom a : t ≤ t') hi, hx⟩
  · obtain ⟨i, -, hx⟩ := (hmem _ _).1 hx
    exact hsub i hx
  · have := hS.to_subtype
    choose c hc using fun x : S => mem_iUnion.1 (hcover (hSW x.1 x.2 W rfl))
    exact ⟨⟨(finite_range c).toFinset⟩, fun x hx =>
      (hmem _ _).2 ⟨c ⟨x, hx⟩, (finite_range c).mem_toFinset.2 (mem_range_self _), hc ⟨x, hx⟩⟩⟩
  · have : Quiver.IsThin (ObjectProperty.FullSubcategory
        fun t : ULift.{u + 1} (Finset ι) => U ≤ union t.down) := fun _ _ =>
      ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    refine isWeakEquivalence_terminalFrom_nerve_of_choice
      (fun t => ⟨⟨t.obj.down ∩ t₀.down⟩, fun x hx => ?_⟩) ⟨t₀, ht₀⟩ (fun t => ?_) (fun t => ?_)
      fun {t t'} a => ?_
    · obtain ⟨i, hi, hxi⟩ := (hmem _ _).1 (t.property hx)
      obtain ⟨j, hj, hxj⟩ := (hmem _ _).1 (ht₀ hx)
      exact (hmem _ _).2 ⟨i, Finset.mem_inter.2 ⟨hi, huniq hxj hxi ▸ hj⟩, hxi⟩
    · exact ⟨ObjectProperty.homMk (homOfLE (show t.obj.down ∩ t₀.down ⊆ t.obj.down from
        Finset.inter_subset_left))⟩
    · exact ⟨ObjectProperty.homMk (homOfLE (show t.obj.down ∩ t₀.down ⊆ t₀.down from
        Finset.inter_subset_right))⟩
    · exact ⟨ObjectProperty.homMk (homOfLE (show t.obj.down ∩ t₀.down ⊆ t'.obj.down ∩ t₀.down from
        Finset.inter_subset_inter_right (leOfHom a.hom : t.obj ≤ t'.obj)))⟩
  · refine (isEquivalenceEdge_opensValues_iff hF.1 N (inf_le_left :
      union t.down ⊓ W₀ ≤ union t.down)).2 ?_
    let e := t.down.equivFin.symm
    have hd : Pairwise fun k l => Disjoint (piece (e k) : Set N) (piece (e l)) := fun k l hkl =>
      hdisj fun h => hkl (e.injective (Subtype.ext h))
    refine Mfld2Op.isInvertibleEdge_map_of_isDisjointUnion hF
      (Surface.isDisjointUnion_homOfLE N (fun k => piece (e k) ⊓ W₀) (union t.down ⊓ W₀)
        (fun k x hx => ⟨(hmem _ _).2 ⟨e k, (e k).2, hx.1⟩, hx.2⟩)
        (fun k l hkl => (hd hkl).mono (fun _ hx => hx.1) fun _ hx => hx.1) fun x hx => ?_)
      (Surface.isDisjointUnion_homOfLE N (fun k => piece (e k)) (union t.down)
        (fun k x hx => (hmem _ _).2 ⟨e k, (e k).2, hx⟩) hd fun x hx => ?_)
      (fun k => N.homOfLE (inf_le_left : piece (e k) ⊓ W₀ ≤ piece (e k))) _
      (fun k => (N.homOfLE_comp _ _).trans (N.homOfLE_comp _ _).symm) fun k => hinv _
    · obtain ⟨i, hi, hxi⟩ := (hmem _ _).1 hx.1
      refine mem_iUnion.2 ⟨e.symm ⟨i, hi⟩, ?_, hx.2⟩
      rw [Equiv.apply_symm_apply]
      exact hxi
    · obtain ⟨i, hi, hxi⟩ := (hmem _ _).1 hx
      refine mem_iUnion.2 ⟨e.symm ⟨i, hi⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hxi

end FactorizationHomology.Bridge

end
