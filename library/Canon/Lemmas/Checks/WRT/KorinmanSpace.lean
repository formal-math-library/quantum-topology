/-
The Witten–Reshetikhin–Turaev space of a Heegaard splitting as the quotient by the kernel of the
form with values in the ring of scalars, and the operators of skeins as the one family with the
stated values on links.
-/
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.WRT.SkeinOperator

/-!
# The space of a Heegaard splitting through the form with scalar values

The skein module of the 3-sphere is free of rank one on the empty link, so the class of a framed
link of the sphere is a scalar `⟨L⟩`.  This file proves that the library's space
`WRT.BHMVSpace s R A` is the quotient of the skein module of the first handlebody by the kernel of
the form `(L₁, L₂) ↦ ⟨L₁ ∪ L₂⟩` with values in the ring, and that the operators
`WRT.skeinOperator s R A x` are determined by their values on framed links.

## Main results

* `Checks.existsUnique_scalarForm`: there is exactly one bilinear form with the values
  `⟨L₁ ∪ L₂⟩` on framed links.
* `Checks.ker_eq_kernel_of_scalarForm`: its kernel is the kernel of the Hopf pairing.
* `Checks.exists_linearEquiv_quotient_scalarForm`: the space is the quotient by that kernel.
* `Checks.eq_skeinOperator_of_forall`: the operators form the only linear family in which the
  class of `L` sends the vector of `L'` to that of `i(L) ∪ L'`.
-/

open scoped Manifold ContDiff
open Skein WRT

noncomputable section

namespace Checks

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  {R : Type*} [CommRing R] {A : Rˣ}

/-- For every identification `ε` of the skein module of the sphere with the ring, there is exactly
one bilinear form on the skein modules of the two handlebodies whose value on two framed links is
the scalar `ε` of their union. -/
theorem existsUnique_scalarForm (ε : SkeinModule s.orientation R A ≃ₗ[R] R) :
    ∃! h : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R] R,
      ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
        (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
          h (SkeinModule.mk s.lowerOrientation R A L₁)
            (SkeinModule.mk s.upperOrientation R A L₂) =
            ε (SkeinModule.mk s.orientation R A L) := by
  refine ⟨(BHMVSpace.hopfPairing s R A).compr₂ ε.toLinearMap, fun L₁ L₂ L hL =>
    congrArg ε (s.isUnionPairing_hopfPairing R A L₁ L₂ L hL), fun h hh => ?_⟩
  have hP := (s.existsUnique_unionPairing R A).unique
    (y₁ := h.compr₂ ε.symm.toLinearMap) (fun L₁ L₂ L hL => (ε.symm_apply_eq).2 (hh L₁ L₂ L hL))
    (s.isUnionPairing_hopfPairing R A)
  refine LinearMap.ext₂ fun u v => ?_
  have := congrArg ε (LinearMap.congr_fun₂ hP u v)
  simpa using this

/-- The kernel of the form with scalar values is the kernel of the Hopf pairing with values in the
skein module of the sphere. -/
theorem ker_eq_kernel_of_scalarForm (ε : SkeinModule s.orientation R A ≃ₗ[R] R)
    {h : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R] R}
    (hh : ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
      (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
        h (SkeinModule.mk s.lowerOrientation R A L₁)
          (SkeinModule.mk s.upperOrientation R A L₂) =
          ε (SkeinModule.mk s.orientation R A L)) :
    LinearMap.ker h = BHMVSpace.kernel s R A := by
  have heq : h = (BHMVSpace.hopfPairing s R A).compr₂ ε.toLinearMap :=
    (existsUnique_scalarForm s ε).unique hh fun L₁ L₂ L hL =>
      congrArg ε (s.isUnionPairing_hopfPairing R A L₁ L₂ L hL)
  ext u
  rw [LinearMap.mem_ker, BHMVSpace.kernel, LinearMap.mem_ker, heq]
  constructor
  · intro hu
    refine LinearMap.ext fun v => ε.map_eq_zero_iff.1 ?_
    simpa using LinearMap.congr_fun hu v
  · intro hu
    refine LinearMap.ext fun v => ?_
    simp [hu]

/-- **The space of a Heegaard splitting is the skein module of the first handlebody modulo the
kernel of the form with scalar values.**  There are an identification `ε` of the skein module of
the sphere with the ring sending the empty link to `1`, a bilinear form `h` whose value on two
framed links is the scalar of their union, and a linear equivalence of `WRT.BHMVSpace s R A` with
the quotient by the kernel of `h` which keeps the classes of framed links. -/
theorem exists_linearEquiv_quotient_scalarForm :
    ∃ (ε : SkeinModule s.orientation R A ≃ₗ[R] R)
      (h : SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R] R)
      (e : BHMVSpace s R A ≃ₗ[R] SkeinModule s.lowerOrientation R A ⧸ LinearMap.ker h),
      ε (SkeinModule.mk s.orientation R A ∅) = 1 ∧
      (∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
        (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
          h (SkeinModule.mk s.lowerOrientation R A L₁)
            (SkeinModule.mk s.upperOrientation R A L₂) =
            ε (SkeinModule.mk s.orientation R A L)) ∧
      ∀ L : FramedLink (𝓡 3) s.lower,
        e (BHMVSpace.ofLink s R A L) =
          Submodule.Quotient.mk (SkeinModule.mk s.lowerOrientation R A L) := by
  obtain ⟨ε, -, -, hε, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  obtain ⟨h, hh, -⟩ := existsUnique_scalarForm s ε
  exact ⟨ε, h, Submodule.quotEquivOfEq _ _ (ker_eq_kernel_of_scalarForm s ε hh).symm, hε, hh,
    fun L => rfl⟩

/-- **The representation of the skein algebra is determined by its values on links.**  The
operators `WRT.skeinOperator s R A x` form the only linear family in which the class of a framed
link `L` of the thickened surface sends the vector of a framed link `L'` of the handlebody off the
collar to the vector of `i(L) ∪ L'`. -/
theorem eq_skeinOperator_of_forall (ρ : SkeinAlgebra oF R A →ₗ[R] Module.End R (BHMVSpace s R A))
    (hρ : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        ρ (SkeinModule.mk (thickenedOrientation oF) R A L) (BHMVSpace.ofLink s R A L') =
          BHMVSpace.ofLink s R A K) (x : SkeinAlgebra oF R A) :
    ρ x = skeinOperator s R A x := by
  have := s.compactSpace
  -- both sides are linear in `x` and in the skein of the handlebody
  have key : ((BHMVSpace.mk s R A).lcomp R (BHMVSpace s R A)).comp ρ =
      (BHMVSpace.collarAction s R A).compr₂ (BHMVSpace.mk s R A) := by
    refine SkeinModule.hom_ext _ R A fun L => SkeinModule.hom_ext _ R A fun L' => ?_
    obtain ⟨L'', hiso, hoff⟩ :=
      s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L'
    obtain ⟨K, hK⟩ :=
      s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar L hoff
    rw [SkeinModule.mk_eq_of_isotopic _ R A hiso]
    exact (hρ L L'' K hoff hK).trans (congrArg (BHMVSpace.mk s R A)
      (s.isCollarAction_collarAction R A L L'' K hoff hK).symm)
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
  exact LinearMap.congr_fun₂ key x u

end Checks
