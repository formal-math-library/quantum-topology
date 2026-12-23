import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.DerivedGeometry.CoherentAffine
import Canon.Lemmas.DerivedGeometry.IndCoherent.ClassicalSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.FurtherNotions.PerfectStacks.AffinePerfect
import Canon.Lemmas.FurtherNotions.PerfectStacks.PerfectNotFinite

/-!
# Ind-coherent sheaves on smooth affine schemes

On a smooth affine scheme over a field of characteristic zero the coherent sheaves are the perfect
ones, that is the compact ones.  So the quasi-coherent sheaves are their Ind-completion.

## Main results

* `DerivedGeometry.Prestack.mem_coherentObjects_iff_of_isStronglyInitial`: coherent sheaves on an
  affine scheme.
* `DerivedGeometry.Prestack.isIndCompletion_coherentSheavesIncl_of_smooth`: the Ind-completion.
* `DerivedGeometry.GroundSpectrum.isIndCompletion_coherentSheavesIncl`: the spectrum of the field.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

/-- An algebra without homology outside degree zero is coherent as a module over itself. -/
theorem isCoherent_self_of_homologyVanishes {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (h : ∀ n : ℤ, n ≠ 0 → (DGModule.self R.obj).HomologyVanishes n) :
    (DGModule.self R.obj).IsCoherent := by
  refine ⟨⟨0, 0, fun n hn => h n (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨{(1 : R.obj.carrier)}, fun z hz => ?_, fun (x : R.obj.carrier) hx =>
      AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x, hx.1, hx.2, (1 : R.obj.carrier), Finset.mem_singleton_self _, mul_one x⟩)⟩
    obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hz)
    exact ⟨SetLike.one_mem_graded R.obj.deg, DGAlgCat.d_unit R.obj⟩
  · exact ⟨∅, by simp, le_sup_of_le_right (h n hn)⟩

namespace Prestack

/-- On an affine scheme the coherent sheaves are those with a coherent module of global sections. -/
theorem mem_coherentObjects_iff_of_isStronglyInitial {k : Type u} [CommRing k] [Algebra ℚ k]
    {Z : Prestack k} {c : AffineChart Z} (hc : IsStronglyInitial c.1.1.1)
    (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    F ∈ coherentObjects Z ↔ ∀ a, ((valueTuple Z F c.1).obj a).toDGModule.IsCoherent := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine ⟨fun ⟨⟨b, d, hbd⟩, hf⟩ a =>
    ⟨⟨b, d, fun n hn => hbd _ c.2 a n hn⟩, hf _ c.2 a⟩, fun h => ?_⟩
  have hedge : ∀ z : AffineChart Z, ∃ f, IsChartMap c z f := fun z =>
    exists_isChartMap hT (hc.nonempty_edge _)
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := c.1) (R := c.algebra)
    (algebraVertex_algebraOf _).symm
  obtain ⟨b, d, hbd⟩ : ∃ b d : ℤ, ∀ n : ℤ, n < b ∨ d < n →
      ∀ a, ((valueTuple Z F c.1).obj a).toDGModule.HomologyVanishes n := by
    rw [hM] at h ⊢
    obtain ⟨b, d, hbd⟩ := (h (0 : Fin 1)).1
    exact ⟨b, d, fun n hn _ => hbd n hn⟩
  refine ⟨⟨b, d, fun y hy a n hn => ?_⟩, fun y hy a n => ?_⟩
  · obtain ⟨f, hf⟩ := hedge ⟨y, hy⟩
    exact homologyVanishes_of_flatEdge F hf.choose hf.isFlatMap hf.choose_spec (hbd n hn) a
  · obtain ⟨f, hf⟩ := hedge ⟨y, hy⟩
    exact hasFiniteHomology_of_flatEdge F hf.choose hf.isFlatMap hf.choose_spec
      (fun a => (h a).2 n) a

variable {k : Type u} [Field k] [Algebra ℚ k] {Z : Prestack k}

/-- On an affine scheme with a smooth discrete algebra the perfect sheaves are the coherent ones. -/
theorem isPerfectObject_iff_mem_coherentObjects {c : AffineChart Z}
    (hc : IsStronglyInitial c.1.1.1)
    (hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self c.algebra.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k c.algebra.1.zeroHomology) (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    IsPerfectObject Z F ↔ F ∈ coherentObjects Z := by
  have : CharZero k := algebraRat.charZero k
  have hself := isCoherent_self_of_homologyVanishes hdisc
  have := Algebra.FiniteType.isNoetherianRing k c.algebra.1.zeroHomology
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := c.1) (R := c.algebra)
    (algebraVertex_algebraOf _).symm
  refine ⟨fun h => (mem_coherentObjects_iff_of_isStronglyInitial hc F).2 ?_, fun h => ?_⟩
  · have hp : ∀ a, ((valueTuple Z F c.1).obj a).toDGModule.IsPerfect := h c.1
    rw [hM] at hp ⊢
    have : Fact (IsSemifree c.algebra.1) := ⟨c.algebra.2⟩
    exact fun a =>
      (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hself (hp a)).1
  · have hc' := (mem_coherentObjects_iff_of_isStronglyInitial hc F).1 h
    refine FurtherNotions.isPerfectObject_of_isStronglyInitial Z (isStronglyInitial_dgPoint_of_point
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Z hc) ?_
    change ∀ a, ((valueTuple Z F c.1).obj a).toDGModule.IsPerfect
    rw [hM] at hc' ⊢
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree c.algebra.2
    exact fun a => SemifreeModule.IsRetractOfFinite.isPerfect
      (isRetractOfFinite_of_isCoherent_of_smooth (fun d hd b hb => G.eq_zero_of_neg hd hb)
        hself.2 hdisc hsm (hc' a))

/-- So the quasi-coherent sheaves are the Ind-completion of the coherent ones. -/
theorem isIndCompletion_coherentSheavesIncl {c : AffineChart Z} (hc : IsStronglyInitial c.1.1.1)
    (hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self c.algebra.1.obj).HomologyVanishes n)
    (hsm : Algebra.Smooth k c.algebra.1.zeroHomology) :
    IsIndCompletion.{u} (coherentSheavesIncl Z) :=
  let ⟨_, h, hd, hp⟩ := FurtherNotions.isPerfectStack_of_isStronglyInitial hc
  h.isIndCompletion fun x =>
    (hd x).trans ((hp x).trans (isPerfectObject_iff_mem_coherentObjects hc hdisc hsm x))

/-- **The quasi-coherent sheaves on a smooth affine scheme are the Ind-completion of the coherent
ones.** -/
theorem isIndCompletion_coherentSheavesIncl_of_smooth {z : Z.points _⦋0⦌}
    (hz : IsStronglyInitial z) {A : CommAlgCat.{u} k} (hA : Algebra.Smooth k A)
    (h : Z.proj.app _ z = discreteVertex A) : IsIndCompletion.{u} (coherentSheavesIncl Z) := by
  have : CharZero k := algebraRat.charZero k
  have := animatedAlgebras.quasicategory k
  have := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  obtain ⟨c, e, he⟩ := exists_chart_of_isAffineOpenPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hz)
  obtain ⟨I⟩ := he.nonempty_invStruct
  refine isIndCompletion_coherentSheavesIncl (hz.of_invStruct I) (c.isTruncated_zero_iff.1
    ((animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map Z.proj) (he.map _)).1
      (h ▸ isTruncated_discreteVertex A))) (c.smooth_zeroHomology_iff.2 ?_)
  have : IsIso (pointMap (animatedAlgebras.piZero k) Z.proj e) :=
    isIso_homEquiv_of_isInvertibleEdge (he.map _)
  obtain ⟨i, -⟩ := exists_piZero_ofAlgebraFunctor_iso k
  have h' : pointRing (animatedAlgebras.piZero k) Z.proj z =
      nerveEquiv ((animatedAlgebras.piZero k).app _ (discreteVertex A)) :=
    congrArg (fun a => nerveEquiv ((animatedAlgebras.piZero k).app _ a)) h
  exact Algebra.Smooth.of_equiv (CommAlgCat.algEquivOfIso ((i A).symm ≪≫ eqToIso h'.symm ≪≫
    asIso (pointMap (animatedAlgebras.piZero k) Z.proj e)))

end Prestack

namespace GroundSpectrum

open Prestack

/-- **The quasi-coherent sheaves on the spectrum of a field are the Ind-completion of the coherent
ones.** -/
theorem isIndCompletion_coherentSheavesIncl (k : Type u) [Field k] [Algebra ℚ k] :
    IsIndCompletion.{u} (coherentSheavesIncl
      (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) := by
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    ⟨⟨1, 0, one_ne_zero_zeroHomology_groundSemifree⟩⟩
  have hs : Algebra.Smooth k (groundSemifree k).1.zeroHomology := Algebra.Smooth.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId k _)
      ⟨(algebraMap k _).injective, algebraMap_zeroHomology_groundSemifree_surjective⟩)
  refine Prestack.isIndCompletion_coherentSheavesIncl (c := specChart (groundSemifree k))
    (AffineOpenPoints.isStronglyInitial_identityPoint _)
    (fun n hn (x : (groundSemifree k).1.obj.carrier) hx => ?_) hs
  rw [show x = 0 from eq_zero_of_mem_groundDeg k hn hx.1]
  exact zero_mem _

end GroundSpectrum

end DerivedGeometry

end
