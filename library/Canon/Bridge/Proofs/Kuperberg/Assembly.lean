/-
Kuperberg's invariant and the state sum of the representations: assembly.
-/
import Canon.Bridge.Proofs.Kuperberg.CodedValue
import Canon.Bridge.Proofs.Kuperberg.ModuleStateSum
import Canon.Bridge.Proofs.Kuperberg.UniverseTransport
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Other.Proofs.QuantumInvariant.Kuperberg.BarrettWestbury.Proofs

/-!
# Kuperberg's invariant is the state sum, given a code for every manifold

Over the other part of the library a Kuperberg invariant of a closed connected oriented manifold is unique
and is `dim H` times the state sum of the modules on every oriented triangulation.  A Heegaard
code gives such an invariant, so a manifold with a code has one value and one state sum
invariant, for the same orientation.

## Main results

* `Kuperberg.isValue_iff_eq_finrank_mul_isManifoldInvariant_of_codes`: the comparison.
-/

noncomputable section

open CategoryTheory Module Set Manifold
open scoped Manifold ContDiff

universe u v w

namespace Kuperberg

section Value

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]

/-- The state sum of the modules on every oriented triangulation is a Kuperberg invariant divided
by the dimension. -/
theorem stateSum_eq_inv_mul_of_isKuperbergInvariant [Canon.IsInvolutoryHopf k H]
    [NeZero (finrank k H : k)] {T : Canon.ClosedOrientedManifold 3} [ConnectedSpace T.carrier]
    {K : k} (hK : Canon.IsKuperbergInvariant k H T K) :
    letI := Canon.FinDimModule.pivotalCategory
      (Canon.InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
    ∀ [Canon.IsFiniteSemisimpleSpherical k (Canon.FinDimModule k H)] {m : ℕ}
      (J : Fin m → Canon.FinDimModule k H) (hJ : Canon.IsCompleteSimpleFamily k J) (r : ℕ)
      (S : Canon.OrientedSingularManifold (Fin r))
      (e : Canon.geometricRealization S.toAbstractSimplicialComplex ≃ₜ T.carrier),
      S.IsOrientedTriangulation e T.orientation →
        Canon.StateSum.stateSum k S J hJ = (finrank k H : k)⁻¹ * K := by
  intro _ m J hJ r S e he
  obtain ⟨hp, hC, hall⟩ :=
    Canon.isKuperbergInvariant_iff_eq_stateSum_proved.{u, v, 0} (k := k) (H := H)
  rw [(hall J hJ T ‹_› r S e he K).1 hK, inv_mul_cancel_left₀ (NeZero.ne (finrank k H : k))]

end Value

/-- The half-space chart of a manifold pulled back along a homeomorphism keeps it boundaryless. -/
theorem boundarylessManifold_pullback {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [BoundarylessManifold (𝓡∂ 3) M] {M₀ : Type}
    [TopologicalSpace M₀] (e : M₀ ≃ₜ M) :
    letI := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
    BoundarylessManifold (𝓡∂ 3) M₀ :=
  letI := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
  ⟨fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 3) (x := e x)⟩

/-- **Kuperberg's invariant is the state sum, given the codes.**  If every closed connected
oriented manifold has a Heegaard code, then for the same orientation Kuperberg's invariant is
`dim H` times the state sum invariant of the representations, and both are `1` and `(dim H)⁻¹`
on the sphere. -/
theorem isValue_iff_eq_finrank_mul_isManifoldInvariant_of_codes
    (hcodes : ∀ (T : Canon.ClosedOrientedManifold 3) [ConnectedSpace T.carrier],
      ∃ (g n : ℕ) (H₁ H₂ : Set T.carrier) (α β : Fin g → Circle → T.carrier)
        (lower upper : Fin g → List (Fin n)) (ε : Fin n → ℤˣ),
        Manifold3.IsHeegaardCode (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β lower
          upper ε) :
    ∃ s : Bool, ∀ (F : Type u) [Field F] [IsAlgClosed F] (H : Type v) [Ring H] [HopfAlgebra F H]
      [FiniteDimensional F H], Hopf.IsInvolutory F H → (Module.finrank F H : F) ≠ 0 →
      ∃ hg : Hopf.IsPivotalElem F (1 : H),
        letI := Hopf.FDRep.pivotalCategory hg
        IsSpherical (Hopf.FDRep F H) ∧
        (∀ o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (∀ z : F, IsValue F H o z ↔ z = 1) ∧
          ∀ z : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o z ↔
              z = (Module.finrank F H : F)⁻¹) ∧
        ∀ (M : Type w) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o o' : Manifold.Orientation (𝓡∂ 3) M), o.Reverses o' id →
          ∃ z : F,
            (∀ z' : F, StateSum.IsManifoldInvariant F (Hopf.FDRep F H) M
              (if s then o' else o) z' ↔ z' = z) ∧
            ∀ z' : F, IsValue F H o z' ↔ z' = (Module.finrank F H : F) * z := by
  refine ⟨false, fun F _ _ H _ _ _ hS hd => ⟨Hopf.isPivotalElem_one_iff.2 hS, ?_⟩⟩
  let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hS)
  have := Hopf.FDRep.isAdditiveSpherical_one hS
  have : Canon.IsInvolutoryHopf F H := ⟨hS⟩
  have : NeZero (finrank F H : F) := ⟨hd⟩
  refine ⟨inferInstance, fun o => ?_, ?_⟩
  · have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.connectedSpace
        (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ zero_le_one)
    obtain ⟨Λ, μ, hK, hV⟩ := exists_isValue_iff_eq hS o
      ((Manifold3.isHeegaardSplitting_hemispheres (by simp) (EuclideanSpace.single 0 1)
        (by simp)).isHeegaardCode_zero o Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (Fin.elim0 : Fin 0 → ℤˣ))
    have h1 : IsValue.codeValue (Module.finBasis F H) Λ μ [] [] (Fin.elim0 : Fin 0 → ℤˣ) = 1 := by
      simp [IsValue.codeValue, contraction, circleWeight]
    simp only [List.ofFn_zero, h1] at hV hK
    refine ⟨hV, fun z => Hopf.FDRep.isManifoldInvariant_iff_eq_euclidean hS o ?_ z⟩
    intro _ r J hJ m S e he
    exact (stateSum_eq_inv_mul_of_isKuperbergInvariant hK J hJ m S e he).trans (mul_one _)
  · intro M _ _ _ _ _ _ _ _ o o' _
    have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
    let M₀ := Shrink.{0} M
    let e : M₀ ≃ₜ M := (Shrink.homeomorph M).symm
    let _ := e.chartedSpacePullback (H := EuclideanHalfSpace 3)
    have := e.isManifold_pullback (𝓡∂ 3) ∞
    have := boundarylessManifold_pullback e
    have : T2Space M₀ := e.symm.t2Space
    have : CompactSpace M₀ := e.symm.compactSpace
    let o₀ := o.pullbackHomeomorph e
    let φ := (e.diffeomorphPullback (𝓡∂ 3) ∞).symm
    have hφ : o.Preserves o₀ φ := o.preserves_pullbackHomeomorph_symm (e := e)
    have : ConnectedSpace M₀ := φ.surjective.connectedSpace φ.continuous
    let N := Manifold.OverEuclidean 3 M₀
    have hc : ConnectedSpace N := ‹ConnectedSpace M₀›
    have : CompactSpace N := ‹CompactSpace M₀›
    have : T2Space N := ‹T2Space M₀›
    let T : Canon.ClosedOrientedManifold 3 :=
      { carrier := N, orientation := (Manifold.OverEuclidean.orientation 3 o₀).toOther }
    obtain ⟨g, n, H₁, H₂, α, β, lower, upper, ε, hcode⟩ := hcodes T
    obtain ⟨Λ, μ, hK, hV⟩ := exists_isValue_iff_eq hS (Manifold.OverEuclidean.orientation 3 o₀)
      hcode
    set K := IsValue.codeValue (Module.finBasis F H) Λ μ (List.ofFn lower) (List.ofFn upper) ε
    refine ⟨(Module.finrank F H : F)⁻¹ * K, fun z => ?_, fun z => ?_⟩
    · rw [if_neg Bool.false_ne_true, ← StateSum.isManifoldInvariant_pullback_iff e o z]
      refine Hopf.FDRep.isManifoldInvariant_iff_eq hS o₀ ?_ z
      intro _ r J hJ m S e he
      exact stateSum_eq_inv_mul_of_isKuperbergInvariant (T := T) hK J hJ m S e he
    · rw [mul_inv_cancel_left₀ hd, ← hV]
      let ψ := Manifold.OverEuclidean.diffeomorph 3 M₀ ∞
      have hψ : o₀.Preserves (Manifold.OverEuclidean.orientation 3 o₀) ψ :=
        Manifold.ModelChange.preserves_equiv _ _ o₀
      exact ⟨fun h => (h.map_diffeomorph φ hφ (by simp)).map_diffeomorph ψ hψ (by simp),
        fun h => (h.map_diffeomorph ψ.symm hψ.diffeomorph_symm (by simp)).map_diffeomorph φ.symm
          hφ.diffeomorph_symm (by simp)⟩

end Kuperberg

end
