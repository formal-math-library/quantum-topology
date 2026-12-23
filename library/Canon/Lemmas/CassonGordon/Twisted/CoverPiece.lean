/-
Weighted signatures of a piece covering a manifold with boundary.
-/
import Canon.Lemmas.CassonGordon.Twisted.InvariantPart
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# Weighted signatures of a covering piece

Let the cover of a compact pair `(W, S)` lie equivariantly in a closed oriented 4-manifold, the
sum of the lifts of a chain `z` giving the orientation off `S`.  The intersection form of the
manifold on the classes supported in the piece, weighted by the weights of the trivial and of the
first character, has signatures given by that of the cup form of `(W, S)` on `z` and that of the
twisted intersection matrix.

## Main results

* `Knot.CassonGordon.IsCocycleCover.signatureOn_piece`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set QuadraticMap
open scoped ComplexConjugate unitInterval

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature (hermitianSignature)

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E]

variable [CompactSpace E] {G : Type} [AddCommGroup G] [Fintype G]
  [MulAction (Multiplicative G) E] [ContinuousConstSMul (Multiplicative G) E]
  {a : singularCochain W G 1} {p : C(E, W)} {b : E → G}
  {V : Type} [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [MulAction (Multiplicative G) V] [ContinuousConstSMul (Multiplicative G) V]
  {O : singularChain V 4 → V → Prop}

/-- **The weighted signatures of a covering piece.** -/
theorem IsCocycleCover.signatureOn_piece (hp : IsCocycleCover a p b) (hc : IsCoveringMap p)
    (hpt : ∀ (g : Multiplicative G) (e : E), p (g • e) = p e)
    (hbt : ∀ (g : Multiplicative G) (e : E), b (g • e) = Multiplicative.toAdd g + b e)
    (χc : Multiplicative G →* Circle) {χ : AddChar G ℂ}
    (hχc : ∀ g, (χc g : ℂ) = χ (Multiplicative.toAdd g)) {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1)
    {S N : Set W} (hS : IsClosed S) (hN : IsOpen N) (hSN : S ⊆ N) (H : C(I × N, N))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : W) ∈ S)
    (hfix : ∀ t (x : N), (x : W) ∈ S → H (t, x) = x)
    {nE nS : ℕ} (hfE : IsHomologyFinite E nE) (hfS : IsHomologyFinite (p ⁻¹' S : Set E) nS)
    [FiniteDimensional ℝ (relativeCohomology ℝ W ℝ S 2)] {z : singularChain W 4}
    (hzS : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ S 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ S 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    (φ : Fin k → singularCochain W ℂ 2)
    (hφ : ∀ i, φ i ∈ relativeTwistedCocycles (charMultiplier χ a) S 2)
    (hspan : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2, ∃ c : Fin k → ℂ,
      ψ - ∑ i, c i • φ i ∈ relativeTwistedCoboundaries (charMultiplier χ a) S 1)
    (hAφ : ∀ c : Fin k → ℂ, twistedCupValue (charMultiplier χ a) z (∑ i, c i • φ i)
      (∑ i, c i • φ i) = ∑ i, ∑ j, c i * A i j * conj (c j))
    (hO : IsOrientation O) (j : C(E, V)) (hj : Function.Injective j)
    (hjeq : ∀ (g : Multiplicative G) (e : E), j (g • e) = g • j e)
    (hjo : IsOpen (j '' (p ⁻¹' S)ᶜ))
    (hzO : ∀ x ∈ j '' (p ⁻¹' S)ᶜ, O (singularChainPush 4 j (hp.liftChain 4 z)) x)
    {q₀ q₁ : MonoidAlgebra ℚ (Multiplicative G)} (he₀ : q₀.mapDomain (·⁻¹) = q₀)
    (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₀ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₀))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 0))
    (hq₁ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    let ρ := cohomologyRep (Multiplicative G) V 2
    (B.weighted ρ q₀).signatureOn (classesIn (j '' (p ⁻¹' S)ᶜ) 2) =
        B.signatureOn (classesIn (j '' (p ⁻¹' S)ᶜ) 2) -
          2 * ((sigPos Q : ℤ) - sigNeg Q) ∧
      (B.weighted ρ q₁).signatureOn (classesIn (j '' (p ⁻¹' S)ᶜ) 2) =
        B.signatureOn (classesIn (j '' (p ⁻¹' S)ᶜ) 2) - 4 * hermitianSignature A := by
  intro B ρ
  classical
  obtain ⟨K, hK0, hK1, hK1S⟩ := exists_lift_deformation hc H h0 h1 hfix
  have hinv : ∀ g : Multiplicative G, MapsTo (g • ·) (p ⁻¹' S) (p ⁻¹' S) := fun g e he => by
    show p (g • e) ∈ S
    rwa [hpt]
  obtain ⟨L, hfg, hL, hgen⟩ := exists_fg_relativeCycles (m := 1) hfE hfS
  have := finiteDimensional_relativeCohomology_real hfg hL hgen
  set zE := hp.liftChain 4 z
  have hzE : singularChainBoundary E 4 zE ∈ singularChainsIn E (p ⁻¹' S) 3 := by
    rw [hp.singularChainBoundary_liftChain]
    exact hp.liftChain_mem_singularChainsIn hzS
  obtain ⟨QE, hQE⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2) hzE
  set P : LinearMap.BilinForm ℝ _ := QuadraticMap.associated (R := ℝ) QE
  have hP : LinearMap.BilinForm.IsSymm P := ⟨fun x y => (QuadraticForm.associated_isSymm ℝ QE).eq x y⟩
  have hPv : ∀ φ : relativeCocycles ℝ E ℝ (p ⁻¹' S) 2,
      P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) zE := fun φ => by
    show QuadraticMap.associated (R := ℝ) QE _ _ = _
    rw [QuadraticMap.associated_eq_self_apply, hQE]
    rfl
  have hzinv : ∀ g : Multiplicative G,
      singularChainPush 4 ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)) zE = zE := fun g =>
    hp.push_liftChain hpt hbt g z
  have hiso := apply_relativeRep hinv hzinv hP hPv
  have hbridge := fun {q : MonoidAlgebra ℚ (Multiplicative G)} (hq : q.mapDomain (·⁻¹) = q) =>
    Oriented.signatureOn_weighted_classesIn_eq_relative (X := E) (m := 1) hO (by norm_num) rfl
      even_two hfg hL hgen (hS.preimage p.continuous) hinv (hN.preimage p.continuous)
      (preimage_mono hSN) K hK0 hK1 hK1S j hj hjeq hjo hzE hzinv hzO hP hPv hq
  -- the unweighted form
  have h1' : P.signatureOn ⊤ = B.signatureOn (classesIn (j '' (p ⁻¹' S)ᶜ) 2) := by
    have h := hbridge (q := 1) (by simp [MonoidAlgebra.one_def])
    rw [LinearMap.BilinForm.weighted_one, map_one, map_one] at h
    exact h.symm
  -- the form of the base
  set PW : LinearMap.BilinForm ℝ _ := QuadraticMap.associated (R := ℝ) Q
  have hPW : ∀ φ : relativeCocycles ℝ W ℝ S 2,
      PW (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) z := fun φ => by
    show QuadraticMap.associated (R := ℝ) Q _ _ = _
    rw [QuadraticMap.associated_eq_self_apply, hQ]
  have hPWsig : PW.signatureOn ⊤ = (sigPos Q : ℤ) - sigNeg Q := by
    have hcomp : PW.toQuadraticMap.restrict ⊤ =
        Q.comp (Submodule.topEquiv : _ ≃ₗ[ℝ] _).toLinearMap :=
      QuadraticMap.ext fun x => QuadraticMap.associated_eq_self_apply ℝ Q x.1
    have hs : Function.Surjective (Submodule.topEquiv :
        (⊤ : Submodule ℝ (relativeCohomology ℝ W ℝ S 2)) ≃ₗ[ℝ] _).toLinearMap :=
      Submodule.topEquiv.surjective
    rw [LinearMap.BilinForm.signatureOn,
      QuadraticForm.sigPos_eq_of_comp_eq (q₁ := PW.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x),
      QuadraticForm.sigNeg_eq_of_comp_eq (q₁ := PW.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x)]
  have hz0 := hp.signatureOn_invariantPart hpt hbt χc hinv hPv hPW
  have hz1 := hp.signatureOn_eigenPart hpt hbt χc hχc hχ hinv hPv hA φ hφ hspan hAφ
  refine ⟨?_, ?_⟩
  · rw [hbridge he₀, hq₀ _ P _ hP hiso, h1', hz0, hPWsig]
  · rw [hbridge he₁, hq₁ _ P _ hP hiso, h1', hz1]
    ring

end Knot.CassonGordon
