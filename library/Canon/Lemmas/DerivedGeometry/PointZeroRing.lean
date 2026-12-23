import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.Laft.UniquePoints
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.SmoothClassical
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.MonoLocal
import Mathlib.RingTheory.RingHom.Smooth

/-!
# The point over the zero ring

The point is laft.  Over the zero ring all animated algebras are final, so all are initial, the
point is an Artin stack, and all semifree algebras are quasi-smooth.

## Main results

* `DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_point`: the point is laft.
* `DerivedGeometry.Prestack.isArtinStack_point_of_subsingleton`: the point over the zero ring.
* `DerivedGeometry.isQuasiSmoothAlgebra_of_subsingleton`: its algebras are quasi-smooth.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

/-- A semifree algebra with smooth `H₀` and no higher homology is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_of_smooth_zeroHomology {R : CommDGAlgCat.{u} k} (hR : IsSemifree R)
    [Algebra.Smooth k R.zeroHomology]
    (hz : ∀ q : ℕ, 1 ≤ q → ∀ z ∈ R.obj.deg q, R.obj.d z = 0 →
      ∃ w ∈ R.obj.deg ((q : ℤ) + 1), R.obj.d w = z) :
    DG.IsQuasiSmoothAlgebra ⟨R, hR⟩ := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have hL := fun N [AddCommGroup N] [Module R.zeroHomology N] (d : ℕ) (hd : 1 ≤ d) =>
    Koszul.exists_linearDWith_eq_of_smooth G hz N hd
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := R)
  have : IsNoetherianRing R.zeroHomology := isNoetherianRing_of_surjective _ _
    (Presentation.classMap x).toRingHom hx
  refine Amplitude.isPerfectOfTorAmplitude_differentials G x hx
    (Amplitude.isExactAfterTensor G fun N _ _ d hd => hL N d (by omega))
    ⟨0, Fin.elim0, fun j => j.elim0, fun w hw hdw => ?_⟩
  obtain ⟨η, hη, hηw⟩ := hL R.zeroHomology 1 le_rfl w ((G.mem_linearPiece).1 hw)
    (by rw [G.linearDWith_self]; exact hdw)
  refine ⟨Fin.elim0, η, (G.mem_linearPiece).2 hη, ?_⟩
  rw [G.linearDWith_self] at hηw
  simp [hηw]

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- Restriction of families of points of the point is an equivalence. -/
theorem Prestack.isLocalAlong_pointObj {T T' : Over (animatedAlgebras k)} (g : T ⟶ T') :
    SSet.IsLocalAlong g (Prestack.point k).obj := by
  have : Mono (Prestack.point k).obj.hom := inferInstanceAs (Mono (𝟙 (animatedAlgebras k)))
  exact SSet.isLocalAlong_of_mono g (Prestack.point k).2 fun _ => ⟨Over.homMk T'.hom⟩

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The point is locally almost of finite type. -/
theorem Prestack.isLocallyAlmostOfFiniteType_point :
    Prestack.IsLocallyAlmostOfFiniteType (Prestack.point k) := by
  refine ⟨fun _ _ => Prestack.isLocalAlong_pointObj _, fun n J _ _ h x _ => ?_⟩
  exact InfinityCat.IsDiscreteLeftFibration.isWeakEquivalence_start
    (p := (Prestack.point k).proj) (fun _ σ _ hx => ⟨σ, ⟨rfl, hx.symm⟩, fun _ ht => ht.1⟩)
    (h ≫ (animatedAlgebras.truncated n).ι) (fun v => ⟨_, rfl, fun _ hy => hy⟩) _

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- Over the zero ring every animated algebra is strongly initial, all being final. -/
theorem animatedAlgebras.isStronglyInitial_of_subsingleton [Subsingleton k]
    (a : (animatedAlgebras k) _⦋0⦌) : IsStronglyInitial a := fun n σ _ =>
  isStronglyFinal_of_subsingleton_piZero (Module.subsingleton k _) n σ rfl

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The point over the zero ring is an Artin stack. -/
theorem Prestack.isArtinStack_point_of_subsingleton [Subsingleton k] :
    Prestack.IsArtinStack (Prestack.point k) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Prestack.point k).points := animatedAlgebras.quasicategory k
  obtain ⟨a, -⟩ := exists_isStronglyFinal_animatedAlgebras (k := k)
  refine ⟨⟨(Prestack.point k).2, fun _ _ _ => Prestack.isLocalAlong_pointObj _,
    fun _ _ _ _ _ _ _ => Prestack.isLocalAlong_pointObj _⟩, ?_, PUnit.{u + 2}, inferInstance,
    fun _ => a, fun _ => ?_, fun y p => ?_⟩
  · let q : (Prestack.point k).points ⟶ animatedAlgebras k := (Prestack.point k).proj
    have : ∀ n, IsIso ((diagonal q).app n) := fun n => by
      rw [isIso_iff_bijective]
      exact ⟨fun a b h => congrArg (fun p => p.1.1) h,
        fun p => ⟨p.1.1, Subtype.ext (Prod.ext rfl p.2)⟩⟩
    have := NatIso.isIso_of_isIso_app (diagonal q)
    have := quasicategory_of_iso (asIso (diagonal q))
    exact isAffineMorphism_of_iso (asIso (diagonal q))
  · exact Prestack.isSmoothPoint_of_isHomInitial _
      (animatedAlgebras.isStronglyInitial_of_subsingleton a).isHomInitial
  · have := Module.subsingleton k (pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj y)
    exact (p.isPrime.ne_top (Ideal.ext fun r => by simp [Subsingleton.elim r 0])).elim

omit [IsNoetherianRing k] in
/-- Over the zero ring every semifree algebra is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_of_subsingleton [Subsingleton k]
    {R : CommDGAlgCat.{u} k} (hR : IsSemifree R) : DG.IsQuasiSmoothAlgebra ⟨R, hR⟩ := by
  have : Subsingleton R.obj.carrier := Module.subsingleton k _
  have : Subsingleton R.zeroHomology := Module.subsingleton k _
  have hb : Function.Bijective (algebraMap k R.zeroHomology) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
  have : Algebra.Smooth k R.zeroHomology := RingHom.smooth_algebraMap.1
    (RingHom.smooth_def.2 ⟨RingHom.FormallySmooth.of_bijective hb,
      RingHom.FinitePresentation.of_bijective hb⟩)
  exact isQuasiSmoothAlgebra_of_smooth_zeroHomology hR fun q _ z _ _ =>
    ⟨0, zero_mem _, Subsingleton.elim _ _⟩

end DerivedGeometry

end
