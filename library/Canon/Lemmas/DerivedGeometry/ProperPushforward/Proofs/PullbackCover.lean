import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PullbackFinite
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing

/-!
# Pullbacks of coherent sheaves are bounded below with finite homology at a cover

If a map of prestacks whose affine opens are almost of finite type carries the members of a finite
affine cover of the source into affine opens of the target, the pullback of a coherent sheaf is
bounded below with finitely generated homology at a finite cover of the source by charts, with one
bound.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_initial_in_open`: dg points initial in affine opens;
* `DerivedGeometry.Prestack.exists_charts_pullback_finite`: the cover.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

/-- An affine open has a dg point over one of its points, with maps to all of them. -/
theorem exists_dgPoint_initial_in_open {k : Type u} [CommRing k] {Z : Prestack k}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {O : Set (Z.points _⦋0⦌)}
    (hO : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj O) (hOa : IsAffineSubprestack O) :
    ∃ y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌, IsAffineOpenPoint Z y.1.1 ∧ y.1.1 ∈ O ∧
      ∀ x ∈ O, Nonempty (Edge y.1.1 x) := by
  obtain ⟨a, ha⟩ := hOa
  have := pointSlice.quasicategory_base Z
  have : Quasicategory (InfinityCat.fullSubcomplex Z.points O : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex O
  obtain ⟨y, j, hj⟩ := (isEquivalence_dgPoints_fst hT Z).exists_edge_to_app a.1
  have haO : a.1 ∈ O := (vertex_mem_fullSubcomplex_iff _).1 a.2
  have hyO : y.1.1 ∈ O := hO.mem_of_edge j haO
  let e : Edge (X := (InfinityCat.fullSubcomplex Z.points O : SSet.{u + 1})) a
      ⟨y.1.1, (vertex_mem_fullSubcomplex_iff _).2 hyO⟩ :=
    Edge.mk ⟨j.edge, mem_fullSubcomplex_of_edge j haO hyO⟩
      (Subtype.ext j.src_eq) (Subtype.ext j.tgt_eq)
  have he : InfinityCat.IsInvertibleEdge e :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl (isInvertibleEdge_fullSubcomplex e.edge
      (isInvertibleEdge_of_edge_eq (f := j) rfl hj))
  obtain ⟨J⟩ := he.nonempty_invStruct
  have hy := ha.of_invStruct J
  refine ⟨y, ⟨O, hO, (vertex_mem_fullSubcomplex_iff _).2 hyO, hy⟩, hyO, fun x hx => ?_⟩
  obtain ⟨e⟩ := hy.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  exact ⟨e.map (InfinityCat.fullSubcomplex Z.points O).ι⟩

variable {k : Type u} [Field k] [CharZero k]

/-- **A finite cover by charts at which pullbacks of coherent sheaves are bounded below with
finite homology.** -/
theorem exists_charts_pullback_finite (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W X : Prestack k}
    (hW : ∀ y, IsAffineOpenPoint W y → animatedAlgebras.IsAlmostFiniteType (W.proj.app _ y))
    (hX : ∀ y, IsAffineOpenPoint X y → animatedAlgebras.IsAlmostFiniteType (X.proj.app _ y))
    (q : W ⟶ X) {κ : Type*} [Finite κ] {O : κ → Set (W.points _⦋0⦌)}
    {Q : κ → Set (X.points _⦋0⦌)}
    (hO : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.proj (O i) ∧ IsAffineSubprestack (O i))
    (hQ : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (Q i) ∧ IsAffineSubprestack (Q i))
    (hOQ : ∀ i, O i ⊆ q.hom.left.app _ ⁻¹' Q i)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) W.proj x) → ∃ i, x ∈ O i) :
    ∃ c : κ → AffineChart W,
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) W.proj x) →
        ∃ i, Nonempty (Edge (c i).1.1.1 x)) ∧
      ∀ F ∈ coherentObjects X, ∃ b : ℤ, ∀ i a,
        (∀ n < b, ((valueTuple W ((underlyingPullback q).app _ F) (c i).1).obj
          a).toDGModule.HomologyVanishes n) ∧
        ∀ n, ((valueTuple W ((underlyingPullback q).app _ F) (c i).1).obj
          a).toDGModule.HasFiniteHomology n := by
  choose y hy hyO hye using fun i => exists_dgPoint_initial_in_open hT (hO i).1 (hO i).2
  choose d hd hdQ hde using fun i => exists_dgPoint_initial_in_open hT (hQ i).1 (hQ i).2
  refine ⟨fun i => ⟨y i, hy i⟩, fun x hx => ?_, fun F hF => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i, hye i x hi⟩
  obtain ⟨⟨b, c, hbc⟩, hfin⟩ := hF
  refine ⟨b, fun i => ?_⟩
  obtain ⟨f⟩ := hde i _ (hOQ i (hyO i))
  obtain ⟨e, -⟩ := (isEquivalence_dgPoints_fst hT X).exists_edge_lift
    (x := d i) (x' := (dgPointsMap q).app _ (y i)) f (Edge.id _)
  have hR := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hX (d i) (hd i)
  have hS := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hW (y i) (hy i)
  have halg : (dgPoints.algebra X).app _ ((dgPointsMap q).app _ (y i)) =
      (dgPoints.algebra W).app _ (y i) :=
    congrArg (fun m : (dgPoints W : SSet.{u + 1}) ⟶ DGAlgebra k => m.app _ (y i))
      (dgPointsMap_algebra q)
  have hlow := homologyVanishes_valueTuple_of_edge_of_lt F e (algebraVertex_algebraOf _).symm
    (halg.trans (algebraVertex_algebraOf _).symm)
    (fun n => AffineChart.hasFiniteHomology_self hX ⟨d i, hd i⟩ n) (b := b)
    (fun a n hn => hbc (d i) (hd i) a n (Or.inl hn)) (fun a n => hfin (d i) (hd i) a n)
  have hfinite := hasFiniteHomology_valueTuple_of_edge F e (algebraVertex_algebraOf _).symm
    (halg.trans (algebraVertex_algebraOf _).symm)
    (fun n => AffineChart.hasFiniteHomology_self hX ⟨d i, hd i⟩ n)
    (fun n => AffineChart.hasFiniteHomology_self hW ⟨y i, hy i⟩ n) (b := b)
    (fun a n hn => hbc (d i) (hd i) a n (Or.inl hn)) (fun a n => hfin (d i) (hd i) a n)
  rw [valueTuple_pullback]
  exact fun a => ⟨hlow a, hfinite a⟩

end DerivedGeometry.Prestack

end
