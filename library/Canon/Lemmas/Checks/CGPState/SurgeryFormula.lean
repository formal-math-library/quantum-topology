/-
The renormalised invariant from a surgery presentation.
-/
import Canon.CGP.AdmissibleTripleValue
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.Kirby.SurgeryBetti
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The renormalised invariant from a surgery presentation

The first Betti number of the result of a surgery is the nullity of the linking matrix.  So the
invariant `Z` of a connected triple with a computable surgery presentation is
`η λ ^ m δ ^ (-σ) F'(L ∪ T)`, formula (5) of the source.

## Main statements

* `Checks.CGPState.toNat_bettiNumber_add_inertia`
* `Checks.CGPState.isAdmissibleTripleValue_of_presentation`
-/

open AlgebraicTopology CGP Metric Module QuantumGroup.UnrolledSl2 RibbonGraphB Set
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Checks.CGPState

section Surgery

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The first Betti number of the result of a surgery** is the nullity of the linking matrix. -/
theorem toNat_bettiNumber_add_inertia
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B = (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ)) :
    (bettiNumber 1 M).toNat + (B.posInertia + B.negInertia) = n := by
  have : BoundarylessManifold (𝓡∂ 3) M := ⟨fun y => hφ.isInteriorPoint y⟩
  let ψ := Manifold.OverEuclidean.diffeomorph 3 M ∞
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    o ψ
  have hφ' := hφ.comp_diffeomorph ψ ho'
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube Tb) : PathConnectedSpace L.complement)
  have := hφ'.1
  have : PathConnectedSpace (Manifold.OverEuclidean 3 M) :=
    hφ'.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty (Manifold.OverEuclidean 3 M) := inferInstance
  obtain ⟨e⟩ := hφ'.nonempty_linearEquiv_ker x
  have hs : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [hB, Matrix.map_apply, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.linkingMatrix_isSymm _).apply i j)
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun, hB, ← e.finrank_eq, finrank_characters, ← hB,
    ← toNat_bettiNumber_congr ψ.toHomeomorph] at h
  rw [hs.posInertia_add_negInertia, add_comm]
  exact h

end Surgery

/-- The scalars of the source satisfy `λ Δ₊ = (λ Δ₋)⁻¹`. -/
theorem lambda_mul_deltaPlus_mul_lambda_mul_deltaMinus {r : ℕ} (h4 : ¬ 4 ∣ r) :
    (lambda r * deltaPlus r) * (lambda r * deltaMinus r) = 1 := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h4 (dvd_zero 4)
  have hs := sqrt_level_ne_zero hr
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hm : lambda r * deltaMinus r =
      qPow r (3 / 2) * Complex.exp (Complex.I * (((r % 4 : ℕ) : ℂ) + 1) * Real.pi / 4) := by
    unfold lambda deltaMinus
    rw [if_neg h4]
    field_simp
  rw [lambda_mul_deltaPlus h4, hm, mul_mul_mul_comm, ← QPow.add, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]
  norm_num [QPow.zero]

/-- The two normalisations agree: with `b + p + s = n`, the factor `λ ^ b / (Δ₊ ^ p Δ₋ ^ s)` is
`λ ^ n δ ^ (-(p - s))`. -/
theorem lambda_pow_div_surgeryNormalization {r n b : ℕ} (h4 : ¬ 4 ∣ r)
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B = A.map Int.cast)
    (hb : b + (B.posInertia + B.negInertia) = n) :
    lambda r ^ b / surgeryNormalization r A =
      lambda r ^ n * (lambda r * deltaPlus r) ^ (-B.signature) := by
  have h1 := lambda_mul_deltaPlus_mul_lambda_mul_deltaMinus h4
  have hp := left_ne_zero_of_mul_eq_one h1
  have hm := right_ne_zero_of_mul_eq_one h1
  have h2 : (lambda r * deltaPlus r) ^ (-B.signature) * ((lambda r * deltaPlus r) ^ B.posInertia *
      (lambda r * deltaMinus r) ^ B.negInertia) = 1 := by
    rw [eq_inv_of_mul_eq_one_right h1, Matrix.signature, neg_sub, zpow_sub₀ hp, zpow_natCast,
      zpow_natCast, inv_pow]
    field_simp
  have h3 : lambda r ^ n = lambda r ^ b * (lambda r ^ B.posInertia * lambda r ^ B.negInertia) := by
    rw [← pow_add, ← pow_add, hb]
  rw [mul_pow, mul_pow] at h2
  rw [surgeryNormalization, ← hB, div_eq_iff (mul_ne_zero
    (pow_ne_zero _ (right_ne_zero_of_mul hp)) (pow_ne_zero _ (right_ne_zero_of_mul hm))), h3]
  linear_combination -(lambda r ^ b) * h2

section Formula

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- A connected triple with a value of `N` computed from a surgery presentation has the value
`η λ ^ b₁ N` of `Z`. -/
theorem isAdmissibleTripleValue_of_isSurgeryValue [ConnectedSpace X]
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) :
    IsAdmissibleTripleValue T w (eta r * lambda r ^ (bettiNumber 1 X).toNat * x) := by
  let f := Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) X ∞
  let T' := T.mapDiffeomorph f o.preserves_diffeomorphOpensTop
  have hsupp : ∀ y : X, y ∈ T.support ↔ f y ∈ T'.support := fun y => by
    rw [InManifold.mapDiffeomorph_support]
    exact (f.injective.mem_set_image).symm
  let κ : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun y => ⟨y.1.1, fun hy => y.2 ((hsupp _).1 hy)⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hf : IsTripleDiffeomorphism f T w T'
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ w) := by
    refine ⟨o.preserves_diffeomorphOpensTop, T.carries_mapDiffeomorph _ _,
      fun y hy h' => hy ((hsupp y).2 h'), ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact LinearMap.congr_fun (singularCohomologyB.map_id _ _ _) w
  have hfig : ManifoldFigure.map Subtype.val (ManifoldFigure.map f T.figure) = T.figure :=
    (ManifoldFigure.map_map _ _ _ (fun z _ => f.mdifferentiable (by simp) _)
      (fun z _ => (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans
      (ManifoldFigure.map_id _)
  refine ⟨h.1, ⟨h.2.1, fun y => ?_⟩, 1, fun _ => ⊤, fun _ => x, fun _ => isConnected_univ (α := X),
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _, fun _ =>
      ⟨o.restrictOpens ⊤, T', _, o.restrictOpens_preserves ⊤, ?_, ⟨κ, fun _ => rfl, rfl⟩,
        Or.inl ((hf.isSurgeryValue_iff x).2 h)⟩, ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact h.exists_loop_not_integral_or_projective.imp
      (fun ⟨y, γ, hγ⟩ => ⟨y, γ, mem_univ _, hγ⟩) fun ⟨z, hz, hp⟩ => ⟨z, hz, mem_univ _, hp⟩
  · refine (ManifoldFigure.IsSame.of_eq hfig).trans ?_
    rw [TopologicalSpace.Opens.coe_top, ManifoldFigure.part_univ]
    exact ManifoldFigure.IsSame.refl _
  · rw [pow_one, Fin.prod_univ_one]

/-- **Formula (5).**  Let `L` be a computable surgery presentation, with `n` components and a
linking matrix of signature `σ`, of the compatible triple `(X, T, w)`, `X` connected, and let `v`
be the value of `F'` on `L ∪ T` with Kirby colours on the components of `L`.  Then
`η λ ^ n δ ^ (-σ) v` is a value of `Z` on the triple. -/
theorem isAdmissibleTripleValue_of_presentation [ConnectedSpace X] (h4 : ¬ 4 ∣ r)
    {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hw : IsCompatible r T w) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin n → ℂ} {v : ℂ}
    (hP : IsComputablePresentation T w Tb φ Λ κ g)
    (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i))
    (hv : IsKirbyColouredValue r Λ κ α v) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B = (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ)) :
    IsAdmissibleTripleValue T w
      (eta r * lambda r ^ n * (lambda r * deltaPlus r) ^ (-B.signature) * v) := by
  have h := isAdmissibleTripleValue_of_isSurgeryValue
    ⟨h4, hw, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩
  have he := lambda_pow_div_surgeryNormalization h4 hB
    (toNat_bettiNumber_add_inertia hP.1.1.1 hB)
  rw [mul_assoc (eta r), ← he]
  convert h using 1
  ring

end Formula

end Checks.CGPState
