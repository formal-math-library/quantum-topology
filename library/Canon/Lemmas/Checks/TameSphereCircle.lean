/-
The skein module of the product of the two-sphere and the circle, and the second clause of tameness.
-/
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleGroup
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.Charts
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.CyclicSummands
import Canon.Lemmas.Tame.CyclicSum
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tameness and the product of the two-sphere and the circle

The skein module of `S² × S¹` over `ℚ[A, A⁻¹]` is a direct sum of cyclic modules, as Hoste and
Przytycki found.  The theorem of Detcherry, Kalfagianni and Sikora fails for it: over `ℚ(A)` the
skein module is a line, but the fundamental group has infinitely many characters.  So tameness needs
its second clause.

## Main results

* `Skein.nonempty_skeinModule_sphereCircle_linearEquiv`
* `Skein.not_forall_card_characters_le_rank_of_isInternal`
-/

open CharacterVariety DirectSum FurtherTheory.SkeinFloer Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

variable (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
  (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))

/-- **The skein module of the product of the two-sphere and the circle** (Hoste–Przytycki), over a
ring in which `2` is invertible. -/
theorem nonempty_skeinModule_sphereCircle_linearEquiv {R : Type*} [CommRing R] (A : Rˣ)
    (h2 : IsUnit (2 : R)) :
    Nonempty (SkeinModule o R A ≃ₗ[R]
      R × ⨁ i : {i : ℕ // 1 ≤ i}, R ⧸ Ideal.span {1 - (A : R) ^ (2 * (i : ℕ) + 4)}) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_lensSkein_sameMeridian A h2
  obtain ⟨f⟩ := nonempty_lensSkein_linearEquiv_sphereCircle R A o
  exact ⟨(e.trans f).symm⟩

/-- Over `ℚ(A)` it is a line. -/
theorem rank_skeinModule_sphereCircle :
    Module.rank (RatFunc ℚ) (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      1 := by
  obtain ⟨e⟩ := nonempty_skeinModule_sphereCircle_linearEquiv o
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) two_ne_zero.isUnit
  have h : ∀ i : {i : ℕ // 1 ≤ i}, Subsingleton (RatFunc ℚ ⧸ Ideal.span
      {1 - ((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        (2 * (i : ℕ) + 4)}) := fun i =>
    Ideal.Quotient.subsingleton_iff.2 <| Ideal.span_singleton_eq_top.2 <| IsUnit.mk0 _ fun h0 => by
      rw [Units.val_mk0, sub_eq_zero, ← RatFunc.algebraMap_X, ← map_pow, ← map_one
        (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h0
      have h1 := congrArg (Polynomial.coeff · 0) (RatFunc.algebraMap_injective ℚ h0)
      simp at h1
  rw [e.rank_eq, rank_prod', Module.rank_self, rank_subsingleton', add_zero]

/-- The skein module over `ℚ[A, A⁻¹]`. -/
theorem nonempty_skeinModule_sphereCircle_linearEquiv_laurent :
    Nonempty (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≃ₗ[ℚ[T;T⁻¹]]
      ℚ[T;T⁻¹] × ⨁ i : {i : ℕ // 1 ≤ i}, ℚ[T;T⁻¹] ⧸
        Ideal.span {(1 - LaurentPolynomial.T (2 * (i : ℕ) + 4 : ℕ) : ℚ[T;T⁻¹])}) := by
  have h2 : IsUnit (2 : ℚ[T;T⁻¹]) :=
    map_ofNat (algebraMap ℚ ℚ[T;T⁻¹]) 2 ▸ (two_ne_zero (α := ℚ)).isUnit.map (algebraMap ℚ ℚ[T;T⁻¹])
  have h := nonempty_skeinModule_sphereCircle_linearEquiv o
    (LaurentPolynomial.isUnit_T 1 : IsUnit (LaurentPolynomial.T 1 : ℚ[T;T⁻¹])).unit h2
  have hT : ∀ n : ℕ, ((LaurentPolynomial.isUnit_T 1 :
      IsUnit (LaurentPolynomial.T 1 : ℚ[T;T⁻¹])).unit : ℚ[T;T⁻¹]) ^ n = LaurentPolynomial.T n :=
    fun n => by rw [IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
  have key : ∀ J : {i : ℕ // 1 ≤ i} → Ideal ℚ[T;T⁻¹], (∀ i, J i = Ideal.span {1 -
      ((LaurentPolynomial.isUnit_T 1 : IsUnit (LaurentPolynomial.T 1 : ℚ[T;T⁻¹])).unit :
        ℚ[T;T⁻¹]) ^ (2 * (i : ℕ) + 4)}) →
      Nonempty (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit ≃ₗ[ℚ[T;T⁻¹]]
        ℚ[T;T⁻¹] × ⨁ i, ℚ[T;T⁻¹] ⧸ J i) := fun J hJ => by
    obtain rfl : J = _ := funext hJ
    exact h
  exact key _ fun i => by rw [hT]

open scoped Classical in
/-- The skein module over `ℚ[A, A⁻¹]` is a direct sum of cyclic submodules. -/
theorem exists_isInternal_skeinModule_sphereCircle :
    ∃ g : Set (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      DirectSum.IsInternal fun x : g => Submodule.span ℚ[T;T⁻¹]
        {(x : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)} := by
  obtain ⟨e⟩ := nonempty_skeinModule_sphereCircle_linearEquiv_laurent o
  have h := exists_iSupIndep_span_singleton_prod
    (exists_iSupIndep_span_singleton_of_free (R := ℚ[T;T⁻¹]) (S := ℚ[T;T⁻¹]))
    (exists_iSupIndep_span_singleton_directSum fun i : {i : ℕ // 1 ≤ i} =>
      Ideal.span {(1 - LaurentPolynomial.T (2 * (i : ℕ) + 4 : ℕ) : ℚ[T;T⁻¹])})
  have h' := exists_iSupIndep_span_singleton_of_linearEquiv e.symm h
  exact exists_isInternal_span_singleton_iff.2 h'

/-- The fundamental group has infinitely many characters. -/
theorem card_characters_sphereCircle (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ENat.card (CharRing ℂ (FundamentalGroup _ x) →ₐ[ℂ] ℂ) = ⊤ := by
  obtain ⟨f⟩ := nonempty_fundamentalGroup_sphereCircle_mulEquiv x
  let e := (CharRing.mapEquiv ℂ f).trans (CharRing.equivPolynomial ℂ)
  have : Infinite (CharRing ℂ (FundamentalGroup _ x) →ₐ[ℂ] ℂ) :=
    .of_injective (fun z : ℂ => (Polynomial.aeval z).comp (e : _ →ₐ[ℂ] Polynomial ℂ))
      fun z w h => by simpa using AlgHom.congr_fun h (e.symm Polynomial.X)
  exact ENat.card_eq_top.2 this

open scoped Classical in
/-- **Tameness needs its second clause.**  The bound of Detcherry, Kalfagianni and Sikora for the
number of characters is false for the closed three-manifolds whose skein module over `ℚ[A, A⁻¹]` is
only a direct sum of cyclic submodules. -/
theorem not_forall_card_characters_le_rank_of_isInternal :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E], Module.finrank ℝ E = 3 →
      ∀ {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
        [BoundarylessManifold I M] [ConnectedSpace M] (o : Manifold.Orientation I M) (x : M),
        (∃ g : Set (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
          DirectSum.IsInternal fun y : g => Submodule.span ℚ[T;T⁻¹]
            {(y : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)}) →
        ENat.card (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ≤
          Cardinal.toENat (Module.rank (RatFunc ℚ)
            (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) := fun h => by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  let o := (Manifold.sphereOrientation 2).prod Surface.circleOrientation
  have h1 := h (by simp) o (Classical.arbitrary _) (exists_isInternal_skeinModule_sphereCircle o)
  rw [card_characters_sphereCircle, rank_skeinModule_sphereCircle] at h1
  simp at h1

end Skein
