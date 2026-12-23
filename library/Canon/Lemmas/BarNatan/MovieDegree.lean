/-
The morphism that a planar arc diagram induces from homogeneous morphisms in a hole is
homogeneous: the degrees of Bar-Natan's cobordisms add up under planar operations.
-/
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.MovieNoJunk
import Canon.Lemmas.BarNatan.PlanarDegree

/-!
# The degree of a morphism placed into a diagram

Bar-Natan's cobordisms are graded, and the operation of a planar arc diagram adds up degrees.
So a morphism in a small disk whose entries are homogeneous, between the smoothings with their
degree shifts, induces a morphism with homogeneous entries between the smoothings of the whole
diagrams, shifted by the same amount.  With the degrees of the entries of the elementary string
interactions (`0` for a Reidemeister move, `1` for a birth and for a death, `-1` for a saddle)
this gives the degree of the chain map of a movie of link diagrams: the Euler characteristic of
the surface that the movie sweeps out.

## Main results

* `BarNatan.ArcDiagram.coblMap_mem_homogeneous`: the operation of a planar arc diagram adds up
  the degrees of homogeneous morphisms.
* `BarNatan.grade_composite_withActive`: the degree shift of a state of a composite diagram.
* `BarNatan.OrientedPlanarArcCode.actEntry_mem_homogeneous`: the morphism that a planar arc
  diagram induces from a morphism in its hole `0` keeps the degree.
-/

open CategoryTheory

namespace BarNatan

/-- A homogeneous morphism is the class of a formal combination of cobordisms of its degree. -/
theorem Cob3l.exists_finsupp_of_mem_homogeneous {k : ℕ} {O O' : Smoothing k} {d : ℤ}
    {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ Cob3l.homogeneous O O' d) :
    ∃ x : Cobordism O O' →₀ ℤ, (∀ C ∈ x.support, C.degree = d) ∧
      (CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O)
        (Y := Cob3.freeOf O') x = f := by
  refine AddSubgroup.closure_induction (p := fun f _ => ∃ x : Cobordism O O' →₀ ℤ,
    (∀ C ∈ x.support, C.degree = d) ∧
      (CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O)
        (Y := Cob3.freeOf O') x = f) ?_ ?_ ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩
    refine ⟨Finsupp.single C 1, fun C' hC' => ?_, rfl⟩
    rw [Finsupp.support_single C one_ne_zero, Finset.mem_singleton] at hC'
    rw [hC', hC]
  · exact ⟨0, fun C hC => absurd hC (by simp), (Cob3l.quotient k).map_zero _ _⟩
  · rintro f g _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, fun C hC => ?_, (Cob3l.quotient k).map_add⟩
    rcases Finset.mem_union.1 (Finsupp.support_add hC) with h | h
    · exact hx C h
    · exact hy C h
  · rintro f _ ⟨x, hx, rfl⟩
    exact ⟨-x, fun C hC => hx C (by rwa [Finsupp.support_neg] at hC),
      (Cob3l.quotient k).map_neg⟩

/-- **The operation of a planar arc diagram adds up the degrees**: it composes, from homogeneous
morphisms in its holes, a homogeneous morphism whose degree is the sum of their degrees. -/
theorem ArcDiagram.coblMap_mem_homogeneous {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i)) (δ : ι → ℤ)
    (hf : ∀ i, f i ∈ Cob3l.homogeneous (O i) (O' i) (δ i)) :
    D.coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i)) f ∈
      Cob3l.homogeneous (D.smoothing O) (D.smoothing O') (∑ i, δ i) := by
  choose x hx hxf using fun i => Cob3l.exists_finsupp_of_mem_homogeneous (hf i)
  rw [← D.mapClass_eq_coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
    f x hxf]
  unfold ArcDiagram.mapClass
  refine sum_mem fun c hc => zsmul_mem (Cob3l.homMk_mem_homogeneous_of_eq _ ?_) _
  exact (D.degree_map hD c).trans
    (Finset.sum_congr rfl fun i _ => hx i (c i) (Fintype.mem_piFinset.1 hc i))

/-- An entry of the identity matrix of the cube of a tangle diagram is homogeneous of degree
`0`. -/
theorem cubeDelta_mem_homogeneous {k : ℕ} (T : TangleDiagram k) (s t : T.State) :
    cubeDelta (fun u => Cob3l.of (T.smoothing u)) s t ∈
      Cob3l.homogeneous (T.smoothing s) (T.smoothing t) 0 := by
  by_cases h : s = t
  · subst h
    rw [cubeDelta_self]
    exact Cob3l.id_mem_homogeneous _
  · rw [cubeDelta_of_ne _ h]
    exact zero_mem _

/-- The number of positive crossings of a composite oriented tangle diagram is the sum of the
numbers of positive crossings of its pieces. -/
theorem ArcDiagram.numPositive_wireActOriented {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) :
    (D.wireActOriented hD hO T).numPositive = ∑ i, (T i).numPositive := by
  unfold OrientedTangleDiagram.numPositive
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
    if (T i).sign j = 1 then 1 else 0)]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The number of positive crossings of a composite diagram: those of the diagram in the hole
`0` and those of the diagrams in the other holes. -/
theorem numPositive_composite_withActive :
    (D.composite (withActive L T) J ν hJ).numPositive =
      L.numPositive + ∑ l, (T l).numPositive :=
  (D.toPlanarArcCode.toArcDiagram.numPositive_wireActOriented D.toPlanarArcCode.isRegions.1
    D.oriented (withActive L T)).trans
    (Fin.sum_univ_succ (fun i => (withActive L T i).numPositive))

/-- The degree shift of a state of a composite diagram: that of its state in the hole `0`, plus
the heights of its states in the other holes and the numbers of positive crossings there, minus
twice the numbers of negative crossings there. -/
theorem grade_composite_withActive (a : (D.composite (withActive L T) J ν hJ).State) :
    LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a =
      LocalEquiv.grade L (pieceState (withActive L T) a 0) +
        ((∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) : ℕ) : ℤ) +
        ((∑ l, (T l).numPositive : ℕ) : ℤ) -
          2 * ((∑ l, (T l).numNegative : ℕ) : ℤ) := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  have h1 : cubeHeight a = @cubeHeight L.Crossing _ (pieceState (withActive L T) a 0) +
      ∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ) :=
    (D.toPlanarArcCode.toArcDiagram.cubeHeight_eq_sum_pieceState hD (pieces L T) a).trans
      (Fin.sum_univ_succ _)
  unfold LocalEquiv.grade
  rw [h1, numPositive_composite_withActive D T J ν hJ,
    D.numNegative_composite_withActive T J ν hJ]
  push_cast
  ring

/-- **The morphism induced by a planar arc diagram keeps the degree.**  If the entry of `f`
from a state `t` to a state `u` is homogeneous of the difference of the degree shifts of the two
smoothings plus `c`, then so are the entries that `D` induces between the states of the two
composite diagrams. -/
theorem OrientedPlanarArcCode.actEntry_mem_homogeneous (c : ℤ)
    (hf : ∀ t u, f t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u + c))
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' ∈ Cob3l.homogeneous _ _
      (LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a -
        LocalEquiv.grade (D.composite (withActive L' T) J' ν' hJ') a' + c) := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  by_cases hne : ∃ j : Fin d, pieceState (withActive L T) a j.succ ≠
      pieceState (withActive L' T) a' j.succ
  · obtain ⟨j, hj⟩ := hne
    rw [D.actEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' hj]
    exact zero_mem _
  · push Not at hne
    rw [D.actEntry_eq f T J ν hJ J' ν' hJ' a a']
    unfold wireActEntry
    refine zsmul_mem ?_ _
    have hA : Cob3l.homMk (Cobordism.ofRel
        (D.toPlanarArcCode.toArcDiagram.SameCurve (hD := hD) (pieces L T) ν a)) ∈
        Cob3l.homogeneous _ _ 0 := by
      rw [Cobordism.ofRel_eq_ofIso_ofRel _
        (D.toPlanarArcCode.toArcDiagram.existsUnique_sameCurve (pieces L T) ν a).1
        (D.toPlanarArcCode.toArcDiagram.existsUnique_sameCurve (pieces L T) ν a).2]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ (Cobordism.degree_ofIso _)
    have hC : Cob3l.homMk (Cobordism.ofRel fun y x =>
        D.toPlanarArcCode.toArcDiagram.SameCurve (hD := hD) (pieces L' T) ν' a' x y) ∈
        Cob3l.homogeneous _ _ 0 := by
      rw [Cobordism.ofRel_flip_eq_ofIso_symm (Smoothing.Iso.ofRel _
        (D.toPlanarArcCode.toArcDiagram.existsUnique_sameCurve (pieces L' T) ν' a').1
        (D.toPlanarArcCode.toArcDiagram.existsUnique_sameCurve (pieces L' T) ν' a').2)
        (fun l l' => (Smoothing.Iso.ofRel_loop_eq_iff _ _ _ l l').symm)]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ (Cobordism.degree_ofIso _)
    have hB := D.toPlanarArcCode.toArcDiagram.coblMap_mem_homogeneous hD
      (O := fun j => (pieces L T j).smoothing (pieceState (withActive L T) a j))
      (O' := fun j => (pieces L' T j).smoothing (pieceState (withActive L' T) a' j))
      (Fin.cases
        (motive := fun j =>
          Cob3l.of ((pieces L T j).smoothing (pieceState (withActive L T) a j)) ⟶
            Cob3l.of ((pieces L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
        (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
          (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ)))
      (Fin.cases (LocalEquiv.grade L (pieceState (withActive L T) a 0) -
        LocalEquiv.grade L' (pieceState (withActive L' T) a' 0) + c) (fun _ => 0))
      (fun j => Fin.cases (hf _ _)
        (fun l => cubeDelta_mem_homogeneous (T l).toTangleDiagram _ _) j)
    have key := Cob3l.comp_mem_homogeneous hA (Cob3l.comp_mem_homogeneous hB hC)
    have e1 := grade_composite_withActive D T J ν hJ a
    have e2 := grade_composite_withActive D T J' ν' hJ' a'
    have ht : (∑ l : Fin d, cubeHeight (pieceState (withActive L T) a l.succ)) =
        ∑ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) :=
      Finset.sum_congr rfl fun l _ => congrArg cubeHeight (hne l)
    have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
    have e : (0 : ℤ) + (∑ j : Fin (d + 1), (Fin.cases (motive := fun _ => ℤ)
        (LocalEquiv.grade L (pieceState (withActive L T) a 0) -
          LocalEquiv.grade L' (pieceState (withActive L' T) a' 0) + c) (fun _ => 0) j : ℤ) + 0) =
        LocalEquiv.grade (D.composite (withActive L T) J ν hJ) a -
          LocalEquiv.grade (D.composite (withActive L' T) J' ν' hJ') a' + c := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const_zero]
      linarith
    rw [e] at key
    exact key

end Act

end BarNatan
