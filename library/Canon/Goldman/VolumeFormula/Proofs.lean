/-
Witten's formula for the volume of the moduli space of flat connections: proof.
-/
import Canon.Goldman.VolumeFormula.Statements
import Canon.Lemmas.Goldman.Symplectic.QuotientTangentIdentification
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.WittenVolume.CentralLocus
import Canon.Lemmas.WittenVolume.CycleSign
import Canon.Lemmas.WittenVolume.DictionaryVolume
import Canon.Lemmas.WittenVolume.GroupSliceMass
import Canon.Lemmas.WittenVolume.LiouvilleExistence
import Canon.Lemmas.WittenVolume.LiouvilleTransfer

/-!
# Witten's volume formula: proof

Proof of `Goldman.liouvilleMeasure_univ_eq_wittenZeta`.
-/

open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator
open MeasureTheory LieGroup.ChartCalculus

noncomputable section

namespace Goldman

/-- **Witten's volume formula.**

Route: Witten, *On quantum gauge theories in two dimensions*, §4, in the finite dimensional form of
Liu, *Heat kernel and moduli space*: the push-forward of Haar measure under the product of
commutators is evaluated at the identity in two ways.  One is by characters: their averages over
products of commutators, from the orthogonality relations, are
`WittenVolume.MatrixIrrep.integral_trace_commutatorMap`, the expansion in characters is
`WittenVolume.tendsto_integral_approxUnit_commutatorMap`, and its sum is finite by
`WittenVolume.wittenZeta_lt_top`.  The other is by local slices for conjugation, where the Jacobian
is the Pfaffian of the cup product form (`Goldman.measure_univ_eq_wittenZeta_of_slices`,
`Goldman.IsLiouvilleMeasure.slice_image`). The results of Goldman and of Atiyah and Bott that the
classes form a manifold with the first cohomology as tangent spaces, and that the form has a
measure, are `Goldman.exists_isTangentIdentification_centralLocus` and
`Goldman.exists_isLiouvilleMeasure_centralLocus`.
Departures: approximate units of class functions take the place of the heat kernel, and the locus of
larger centralisers is excluded by showing that non-generating pairs carry no mass. -/
theorem liouvilleMeasure_univ_eq_wittenZeta_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let U := centralLocus π G
    let d := (2 * g - 2) * Module.finrank ℝ E
    (Finite (Subgroup.center G) ∧ Representation.wittenZeta G (2 * g - 2) < ⊤) ∧
    ((∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
        IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p ∧
          ∃ Θ : ∀ φ : U, groupCohomology.H1 (Rep.of
              ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ] TangentSpace (𝓡 d) (p φ),
            IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) ∧
      ∀ φ ∈ U, Module.finrank ℝ (groupCohomology.H1
        (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∀ c, IsFundamentalGroupCycle oS x c →
      ∃ ν, IsLiouvilleMeasure 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) c U ν ∧
        (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) ((4 * Real.pi ^ 2)⁻¹ • B) c U ν' → ν' = ν) ∧
        ν Set.univ < ⊤ ∧
        ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
          Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
            ^ (2 * g - 2) * (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ *
          Representation.wittenZeta G (2 * g - 2) := by
  intro π U d
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have hfin : Finite (Subgroup.center G) := WittenVolume.finite_center (E := E)
  have hzeta : Representation.wittenZeta G (2 * g - 2) < ⊤ :=
    WittenVolume.wittenZeta_lt_top (E := E) (by omega)
  obtain ⟨eπ⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b :=
    fun k a b => (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := fun a ha =>
    by_contra fun h => (hpos a h).ne' (ha a)
  obtain ⟨-, hH1⟩ := exists_isSmoothQuotient_centralLocus eπ Bc hB
    (fun a b => hsymm.eq a b) hnd (d := d) rfl
  have hM := exists_isTangentIdentification_centralLocus eπ Bc hB
    (fun a b => hsymm.eq a b) hnd (d := d) rfl
  refine ⟨⟨hfin, hzeta⟩, ⟨hM, hH1⟩, exists_isFundamentalGroupCycle oS hS, fun c hc => ?_⟩
  obtain ⟨n, ι, hι, hinj, -, 𝔤, h𝔤, b, bs, hbe, hbs, hBb, hO⟩ :=
    WittenVolume.exists_unitary_dictionary B hinv e he
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := Module.Finite.trans ℂ _
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_eq_handleSum oS hS (by omega) eπ
  set μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  obtain ⟨ec, hec, -, U₀, hU₀, hU₀0, himg, hU₀i, cH, hc0, hct, hμ, hvol⟩ :=
    WittenVolume.exists_coordChart_frameVolume hι hinj μ h𝔤 hbs hbe
  have hk : 0 < (4 * Real.pi ^ 2)⁻¹ := by positivity
  obtain ⟨ν, hν, huniq⟩ := exists_isLiouvilleMeasure_centralLocus eπ B hsymm hpos hinv hk c
    (fun h => hc.linearCombination_coboundary oS hS h)
    (show s ≠ 0 by rcases hs with rfl | rfl <;> norm_num) (hval c hc)
  have hsq : ENNReal.ofReal (√|(4 * Real.pi ^ 2)⁻¹| ^ d) =
      (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ := by
    rw [abs_of_pos hk, Real.sqrt_inv, show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity), inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hec0 : ec 0 = 1 := WittenVolume.expCoord_zero hinj hec
  have hval' := measure_univ_eq_wittenZeta_of_slices μ hι hinj
    (LieGroup.exists_nhds_one_forall_subgroup_eq_bot E G) h𝔤 bs hec hO hU₀ hU₀0 hU₀i himg hc0 hct
    hμ eπ hg (d := d) rfl ν hν.2.1 fun x₀ Sl ε hSl W hWB hW => by
      rw [← hsq]
      exact hν.slice_image hι hinj h𝔤 hbs hBb hO eπ ⟨s, hs, hval c hc⟩ _ hH1 Sl ε
        (fun u hu => (Sl.relator_τ u hu 0 Sl.zero_mem_Bw).trans hec0) hSl hWB hW
  refine ⟨ν, hν, huniq, ?_, by rw [hval', hvol]⟩
  rw [hval']
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc0)))) ?_) hzeta
  exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (by positivity))

end Goldman
