import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.ProductCharts
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CompactSmooth
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf

/-!
# Coherent sheaves on the square of a classical smooth scheme are dualisable

The square of a classical smooth scheme over a point is covered by affine opens with discrete
smooth algebras, so a coherent sheaf on it has perfect values there and is dualisable.  This is
the finiteness used for the diagonal in the computation of the dualising sheaf.

See more: Gaitsgory–Rozenblyum I.4, 1.3; Ben-Zvi–Francis–Nadler §3.1.

## Main results

* `DerivedGeometry.Prestack.hasAffineDiagonal_fibreProduct_self`: the square has affine diagonal.
* `DerivedGeometry.Prestack.isDualisable_of_mem_coherentObjects_fibreProduct`: coherent sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial SSet
  InfinityCat InfinityCat.Operators Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
set_option synthInstance.maxHeartbeats 100000 in
/-- An algebra with homology in degree zero only has finite homology over itself. -/
theorem DGModule.hasFiniteHomology_self_of_discrete {A : CommDGAlgCat.{u} k}
    (h : ∀ n : ℤ, n ≠ 0 → (DGModule.self A.obj).HomologyVanishes n) (n : ℤ) :
    (DGModule.self A.obj).HasFiniteHomology n := by
  refine DGModule.hasFiniteHomology_self ?_
  rcases eq_or_ne n 0 with rfl | hn
  · let l : A.homologyModule 0 ≃ₗ[A.homologyZero] A.homologyZero :=
      LinearEquiv.ofBijective
        { toFun := CommDGAlgCat.zeroDegreeClass A
          map_add' := map_add _
          map_smul' := fun r x => CommDGAlgCat.zeroDegreeClass_smul r x }
        CommDGAlgCat.zeroDegreeClass_bijective
    exact Module.Finite.equiv l.symm
  · have : Subsingleton (A.homologyModule n) := subsingleton_of_forall_eq 0 fun c => by
      obtain ⟨z, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective n c
      exact (CommDGAlgCat.toHomologyModule_eq_zero_iff z).2 (h n hn z.2)
    exact Module.Finite.of_finite

namespace Prestack

variable {X Y : Prestack k}

omit [CharZero k] in
/-- The self fibre product over a point has affine diagonal when the factor has. -/
theorem hasAffineDiagonal_fibreProduct_self (hY : InfinityCat.IsEquivalence Y.proj) (f : X ⟶ Y)
    (hdiag : HasAffineDiagonal X.proj) : HasAffineDiagonal (fibreProduct f f).proj := by
  have := animatedAlgebras.quasicategory k
  have hπ := trivialFibrations_pairs hY f
  have hπl := leftFibrations_of_trivialFibrations hπ
  have hW : leftFibrations (Limits.pullback.fst X.proj X.proj ≫ X.proj) :=
    leftFibrations_diagonalObj X.property
  have := quasicategory_of_leftFibrations hW
  exact (hasAffineDiagonal_iff (fibreProduct f f).property).2
    (isAffineMorphism_diagonal_comp hπl hW
      (isAffineMorphism_diagonal_of_affine (animatedAlgebras.hasPushouts k) hW hπl
        (isAffineMorphism_of_trivialFibrations hπ))
      ((hasAffineDiagonal_iff hW).1 (hdiag.pullback X.property X.property hdiag)))

/-- **Coherent sheaves on the square of a classical smooth scheme over a point are dualisable.** -/
theorem isDualisable_of_mem_coherentObjects_fibreProduct (hY : InfinityCat.IsEquivalence Y.proj)
    (f : X ⟶ Y) (hX : IsSchemeAlmostFiniteType X)
    (h : IsClassical X ∧ ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀),
        IsUnderlyingScheme X.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom)
    (hdiag : HasAffineDiagonal X.proj)
    {F : (QCoh (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ coherentObjects (fibreProduct f f)) :
    IsDualisable (qcohProj (fibreProduct f f)) F := by
  obtain ⟨ι, _, c, hc, hcov⟩ := exists_discrete_smooth_charts_fibreProduct
    (isEquivalence_toAnimated k) hY f hX h
  have hqc : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (fibreProduct f f).proj := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    choose P hP hmem hinit using fun i => (c i).2
    refine ⟨n, fun m => P (e.symm m), fun m => ⟨hP _, _, hinit (e.symm m)⟩, fun z hz => ?_⟩
    obtain ⟨i, ⟨d⟩⟩ := hcov z hz
    refine ⟨e i, ?_⟩
    show z ∈ P (e.symm (e i))
    rw [e.symm_apply_apply]
    exact (hP i).mem_of_edge d ((vertex_mem_fullSubcomplex_iff _).1 (hmem i))
  refine (PerfectStacks.isPerfectStack_of_affineCover _
    (hasAffineDiagonal_fibreProduct_self hY f hdiag) hqc (fun i => (c i).1) (fun i => (c i).2)
    hcov).2 F fun i => ?_
  suffices key : ∀ a, ((tupleOf ((underlyingEvaluation (fibreProduct f f) (c i).1).app _ F).1.1).obj
      a).IsRetractOfFinite from fun a => (key a).isPerfect
  refine forall_isRetractOfFinite_of_semifree (fun M hM => ?_)
    ((underlyingEvaluation (fibreProduct f f) (c i).1).app _ F) fun a =>
      ⟨hF.1.imp fun _ => Exists.imp fun _ hb n hn => hb _ (c i).2 a n hn, hF.2 _ (c i).2 a⟩
  obtain ⟨hdisc, hsm⟩ := hc i
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (c i).algebra.2
  exact isRetractOfFinite_of_isCoherent_of_smooth (fun e he a ha => G.eq_zero_of_neg he ha)
    (DGModule.hasFiniteHomology_self_of_discrete hdisc) hdisc hsm hM

end Prestack

end DerivedGeometry
