import Canon.Lemmas.DerivedGeometry.EtaleLift.PushTests
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.SmoothResolution
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PushoutAmplitude
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.KoszulModel
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Pushouts of models of smooth algebras are quasi-smooth

A semifree algebra quasi-isomorphic to a smooth algebra in degree zero has a linear complex exact
in positive degrees with coefficients in every module.  So the cobase change of a cell extension
between such algebras along a map to a third is quasi-smooth, with `H₀` of finite type: it models
the derived tensor product of two smooth algebras over a third.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.1.

* `DerivedGeometry.exists_linearDWith_eq_of_model`: exactness for a model of a smooth algebra;
* `DerivedGeometry.CellExtension.finiteType_isQuasiSmoothAlgebra_push`: the pushout.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- `H₀` of a model of a smooth algebra is smooth. -/
theorem smooth_zeroHomology_of_model {A : CommDGAlgCat.{u} k} {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] {q : A ⟶ ofAlgebra k R} (hq : IsHomologyBijective q) :
    Algebra.Smooth k A.zeroHomology :=
  Algebra.Smooth.of_equiv (SupportConditions.zeroHomologyValueEquiv hq).symm

/-- **The linear complex of a model of a smooth algebra** is exact in positive degrees with
coefficients in every module. -/
theorem exists_linearDWith_eq_of_model {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {q : A ⟶ ofAlgebra k R}
    (hq : IsHomologyBijective q) (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ)
    (hd : 1 ≤ d) (x : G.Index →₀ N) (hx : ∀ i, G.degree i ≠ d → x i = 0)
    (hdx : G.linearDWith N x = 0) :
    ∃ η : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → η i = 0) ∧ G.linearDWith N η = x := by
  have := smooth_zeroHomology_of_model hq
  exact Koszul.exists_linearDWith_eq_of_smooth G (fun m hm z hz hdz =>
    mem_homogeneousBoundaries.1 (SupportConditions.mem_homogeneousBoundaries_of_map_eq_zero hq
      (mem_homogeneousCycles.2 ⟨hz, hdz⟩)
      (eq_zero_of_mem_degreeZeroDeg (k := k) (A := R) (n := (m : ℤ)) (by omega)
        (q.hom.map_mem hz)))) N hd x hx hdx

namespace CellExtension

variable {B B' : CommDGAlgCat.{u} k} (E : CellExtension B) (φ : B ⟶ B')
  {D P Q : Type u} [CommRing D] [Algebra k D] [Algebra.Smooth k D] [CommRing P] [Algebra k P]
  [Algebra.Smooth k P] [CommRing Q] [Algebra k Q] [Algebra.Smooth k Q]

/-- **Pushouts of models of smooth algebras are quasi-smooth**, with `H₀` of finite type. -/
theorem finiteType_isQuasiSmoothAlgebra_push (hB : IsSemifree B) (hB' : IsSemifree B')
    {qB : B ⟶ ofAlgebra k D} (hqB : IsHomologyBijective qB) {qE : E.total ⟶ ofAlgebra k P}
    (hqE : IsHomologyBijective qE) {qB' : B' ⟶ ofAlgebra k Q} (hqB' : IsHomologyBijective qB') :
    Algebra.FiniteType k (E.push φ).total.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra ⟨(E.push φ).total, isSemifree_total (E.push φ) hB'⟩ := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hB
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree hB'
  have := smooth_zeroHomology_of_model hqB
  have := smooth_zeroHomology_of_model hqE
  have := smooth_zeroHomology_of_model hqB'
  have hE : (mapZeroHomology E.incl).toRingHom.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k B.zeroHomology) (by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
      exact RingHom.finiteType_algebraMap.2 inferInstance)
  have hft : Algebra.FiniteType k (E.push φ).total.zeroHomology := by
    have h := mapZeroHomology_push_of_stableUnderBaseChange (E := E) φ
      RingHom.finiteType_isStableUnderBaseChange RingHom.finiteType_respectsIso G G'
      (E.generators G) ((E.push φ).generators G') hE
    refine RingHom.finiteType_algebraMap.1 ?_
    rw [← (mapZeroHomology (E.push φ).incl).comp_algebraMap]
    exact h.comp (RingHom.finiteType_algebraMap.2 inferInstance)
  have : IsNoetherianRing (E.push φ).total.zeroHomology :=
    Algebra.FiniteType.isNoetherianRing k _
  refine ⟨hft, (isQuasiSmoothAlgebra_iff ((E.push φ).generators G')).2
    ⟨E.isExactAfterTensor_push φ G G' ?_ ?_ ?_, E.isFiniteDegreeOne_push φ G G' ?_ ?_⟩⟩
  all_goals first
    | exact fun N _ _ => exists_linearDWith_eq_of_model G hqB N
    | exact fun N _ _ => exists_linearDWith_eq_of_model (E.generators G) hqE N
    | exact fun N _ _ => exists_linearDWith_eq_of_model G' hqB' N

end CellExtension

end DerivedGeometry
