import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.DimensionZero
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusSheaf
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothOpens
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafRing
import Canon.Lemmas.FurtherNotions.DerivedSchemes.IncreasingOpens
import Canon.Lemmas.RingTheory.PuncturedLineSequence
import Mathlib.Algebra.Field.ULift

/-!
# A line bundle that is canonical on an increasing sequence of opens and not on the union

An open subscheme `U` of `Spec k` is smooth of dimension zero over `k`, with the structure sheaf as
canonical sheaf.  A line bundle on the union of an increasing sequence of affine opens that is
trivial on each of them but not on the union is canonical on each of them but not on the union.

## Main results

* `DerivedGeometry.Prestack.exists_monotone_not_isCanonicalSheafInDegree`: such a line bundle.
-/

universe u

open CategoryTheory Simplicial Opposite SSet FurtherNotions

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {x : ℕ → k} (V : Type u) [AddCommGroup V]
  [Module k V]

/-- **Line bundles on an increasing union of basic opens.**  A module that is trivial where one of
the elements is invertible gives a sheaf that is canonical of dimension zero on each basic open.
If it is canonical on the union, then the module has compatible trivialisations on the basic
opens. -/
theorem exists_sheaf_openLocus_of_module (hx : Monotone fun n => PrimeSpectrum.basicOpen (x n))
    (hV : ∀ (S N : Type u) [CommRing S] [AddCommGroup N] [Module S N] (φ : k →+* S) (u : V →+ N)
      (n : ℕ), φ.IsBaseChangeMap u → IsUnit (φ (x n)) → Nonempty (N ≃ₗ[S] S)) :
    ∃ F : (QCoh (openLocus (⨆ n, PrimeSpectrum.basicOpen (x n))) : SSet.{u + 1}) _⦋0⦌,
      (∀ n, IsCanonicalSheafInDegree (openLocus (PrimeSpectrum.basicOpen (x n))) 0 0
        ((underlyingPullback (openInclusion
          (le_iSup (fun n => PrimeSpectrum.basicOpen (x n)) n))).app _ F)) ∧
      (IsCanonicalSheafInDegree _ 0 0 F → ∃ (N : ℕ → RingModule k) (u : ∀ n, V →+ (N n).module)
        (v : ∀ n, N n ⟶ N 0) (θ : ∀ n, (N n).module ≃ₗ[(N n).ring] (N n).ring),
          (∀ n, IsLocalization.Away (x n) (N n).ring) ∧
          (∀ n, (algebraMap k (N n).ring).IsBaseChangeMap (u n)) ∧
          (∀ n a, (v n).map (u n a) = u 0 a) ∧
          ∀ n a, θ 0 ((v n).map a) = (v n).ring.hom (θ n a)) := by
  let U := ⨆ n, PrimeSpectrum.basicOpen (x n)
  have hU : ∀ R : CommAlgCat.{u} k, Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U ↔
      ∃ n, IsUnit (algebraMap k R (x n)) := fun R =>
    (range_comap_algebraMap_subset_iSup_iff hx).trans
      (exists_congr fun n => range_comap_algebraMap_subset_basicOpen_iff)
  obtain ⟨F, hvan, u, hnat, hu⟩ := exists_sheaf_algebraLocus_of_module
    (hP := range_comap_algebraMap_subset) V hU
  have hloc : ∀ {Y : Prestack k} {f : k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : AffineChart Y),
      IsLocalization.Away f y.algebra.1.zeroHomology →
        IsLocalization.Away f (sheafHomologyAt F 0 y.1).ring := fun F y hy => by
    rw [sheafHomologyIn_ring 0 (algebraVertex_algebraOf _).symm _]
    exact hy
  refine ⟨F, fun n => ?_, fun h => ?_⟩
  · let j := openInclusion (le_iSup (fun n => PrimeSpectrum.basicOpen (x n)) n)
    obtain ⟨c, ho, hc, hedge⟩ := exists_chart_algebraLocus (c := x n)
      (hP := range_comap_algebraMap_subset (U := (PrimeSpectrum.basicOpen (x n) : Set _)))
        fun R => range_comap_algebraMap_subset_basicOpen_iff.2
    let X := sheafHomologyAt ((underlyingPullback j).app _ F) 0 c.1
    have : IsLocalization.Away (x n) X.ring := hloc _ c hc
    have : Algebra.FormallyUnramified k X.ring := .of_isLocalization (Submonoid.powers (x n))
    refine ⟨isSmoothOfDimension_openLocus _, (hasCanonicalHomology_iff_of_isStronglyInitial
      (c.isStronglyInitial_of_forall fun w => hedge w
        (range_comap_algebraMap_subset_basicOpen_iff.1
          ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 w.1.1.2))) c.2).2 ?_⟩
    let y : AffineChart (openLocus U) :=
      ⟨(dgPointsMap j).app _ c.1, isAffineOpenPoint_algebraLocus ho⟩
    have hX := IsLocalization.Away.algebraMap_isUnit (S := X.ring) (x n)
    rw [show X = sheafHomologyAt F 0 y.1 from sheafHomologyAt_pullback j F 0 c.1] at hX
    rw [sheafHomologyAt_pullback]
    obtain ⟨θ⟩ := hV _ _ _ _ n (hu y) hX
    refine ⟨fun m hm => ?_, ⟨θ.trans (exteriorPower.zeroEquiv _ _).symm⟩⟩
    rw [sheafHomologyAt_pullback]
    exact hvan y m hm
  · obtain ⟨θ, hθ⟩ := h.exists_trivialisation
    choose c _ hc hedge using fun n => exists_chart_algebraLocus
      (hP := range_comap_algebraMap_subset (U := U)) fun R h => (hU R).2 ⟨n, h⟩
    have e : ∀ n, Nonempty (SSet.Edge (c n).1 (c 0).1) := fun n => hedge n (c 0).1 <| by
      have := hc 0
      have h₀ := (IsLocalization.Away.algebraMap_isUnit
        (S := (c 0).algebra.1.zeroHomology) (x 0)).map (c 0).piZeroEquiv
      rw [AlgEquiv.commutes] at h₀
      exact range_comap_algebraMap_subset_basicOpen_iff.1
        ((range_comap_algebraMap_subset_basicOpen_iff.2 h₀).trans (hx n.zero_le))
    exact ⟨fun n => sheafHomologyAt F 0 (c n).1, fun n => u (c n).1,
      fun n => restrictHomology F 0 (e n).some, fun n => θ (c n), fun n => hloc F (c n) (hc n),
      fun n => hu (c n), fun n => hnat _ _ _, fun n => hθ _ _ _⟩

end

open LineSequence in
/-- **A sheaf that is canonical on an increasing sequence of open subschemes and not on the
union**, of dimension zero: the line bundle on the punctured sequence of lines. -/
theorem exists_monotone_not_isCanonicalSheafInDegree :
    ∃ (k : Type u) (_ : CommRing k) (_ : Algebra ℚ k)
      (U : ℕ → TopologicalSpace.Opens (PrimeSpectrum k))
      (F : (QCoh (openLocus (⨆ n, U n)) : SSet.{u + 1}) _⦋0⦌), Monotone U ∧
        (∀ n, IsCanonicalSheafInDegree (openLocus (U n)) 0 0
          ((underlyingPullback (openInclusion (le_iSup U n))).app _ F)) ∧
        ¬ IsCanonicalSheafInDegree (openLocus (⨆ n, U n)) 0 0 F := by
  let K := ULift.{u} ℚ
  have hmono : Monotone fun n => PrimeSpectrum.basicOpen (coordinate K n) := fun m n hmn q hq h =>
    hq (Ideal.mem_of_dvd _ (coordinate_dvd_coordinate K hmn) h)
  let : Module (coordinateRing K) (oddIdeal K) := Submodule.module _
  obtain ⟨F, hF, h⟩ := exists_sheaf_openLocus_of_module (oddIdeal K) hmono
    fun _ _ _ _ _ _ _ _ hu hn => nonempty_linearEquiv hu hn
  refine ⟨coordinateRing K, _, _, _, F, hmono, hF, fun hF' => ?_⟩
  obtain ⟨N, u, v, θ, hN, hu, hv, hθ⟩ := h hF'
  refine false_of_linearEquivs (φ := fun n => algebraMap _ (N n).ring) (fun n => ?_)
    (fun n => (v n).ring.hom.comp_algebraMap) hu (v := fun n => (v n).map)
    (fun n => AddMonoidHom.ext (hv n)) θ hθ
  rw [show (algebraMap (coordinateRing K) (N n).ring).toAlgebra = (N n).ring.algebra from
    Algebra.algebra_ext _ _ fun _ => rfl]
  exact hN n

end DerivedGeometry.Prestack

end
