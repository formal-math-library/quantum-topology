/-
The symplectic volume of the moduli space of flat connections as the leading Verlinde asymptotic:
proof.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.CentralClasses
import Canon.Goldman.VerlindeAsymptotic.Proofs.Factors
import Canon.Goldman.VerlindeAsymptotic.Proofs.Moduli
import Canon.Goldman.VerlindeAsymptotic.Proofs.PairingForm
import Canon.Goldman.VerlindeAsymptotic.Statements
import Canon.Lemmas.LowDimensionalTopology.Complexification.Differential

/-!
# The symplectic volume as the leading term of the Verlinde numbers: proof

The volume of the space of flat connections is Witten's sum, and the Verlinde numbers grow like this
sum times a power of the level.  They are the dimensions of the spaces of sections of the powers of
the basic line bundle on the stack of bundles, whose Chern form over the moduli space is the
symplectic form.

## Main results

* `Goldman.symplecticVolume_eq_verlinde_leading_proved`: the theorem.
-/

open scoped Manifold ContDiff ENNReal TensorProduct DirectSum
open MeasureTheory CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions

noncomputable section

namespace Goldman

/-- **The symplectic volume of the moduli space of flat connections** is the leading coefficient of
the Verlinde numbers.

Route: the theorem of Narasimhan, Seshadri and Ramanathan, that the complex points of the moduli
space of semistable bundles are the classes of flat connections, is
`UnitaryBundles.exists_homeomorph`, over the quotient `BundleQuotient.Setting.exists_quotient`; the
Chern form of the basic line bundle is `ThetaMetric.exists_hasChernForm`; the line bundle, the
finiteness of its spaces of sections and the Verlinde formula for their dimensions are
`Goldman.exists_lineBundle`; sections over the semistable bundles extend by
`Goldman.existsUnique_mem_sections`; Witten's formula for the volume is
`LowDimensionalTopology.WittenAsymptotic.centralClasses_clauses`.  Departure: the leading coefficient is not
taken from the theorem of Riemann and Roch but computed from the Verlinde formula, in
`Goldman.exists_factors_fin`, and compared with Witten's sum.  Since that formula counts the
sections themselves, the vanishing theorem of Kumar and Narasimhan for the higher cohomology is not
used either. -/
theorem symplecticVolume_eq_verlinde_leading_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hsymm : B.IsSymm)
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    (hinv : ∀ h : G, B.comp (LieGroup.adRepresentation 𝓘(ℝ, E) G h)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h) = B)
    (he : ∀ i j, B (e i) (e j) = (Pi.single i 1 : Fin _ → ℝ) j)
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ)))
    (hX : Nonempty (analyticPoints X ≃ₜ S)) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let U := centralLocus π G
    let n := (g - 1) * Module.finrank ℝ E
    let m := 2 * g - 2
    let V := EuclideanSpace ℝ (Fin (2 * n))
    let R := Γ(Spec (CommRingCat.of ℂ), ⊤)
    let B' := (4 * Real.pi ^ 2)⁻¹ • B
    letI : TopologicalSpace (CharacterVariety.HomConj π G) := homConjTopology π G
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (_ : Algebra.FiniteType ℂ A)
      (ι : G →* WithConv (A →ₐ[ℂ] ℂ)) (δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ]
        HopfAlgebra.PointDerivation ℂ A)
      (b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)),
    let G' : Over (Spec (CommRingCat.of ℂ)) :=
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))
    let ss : ObjectProperty (Bun X G') := Bun.IsSemistable
    HopfAlgebra.IsComplexification ι ∧ HopfAlgebra.IsDifferential 𝓘(ℝ, E) ι δ ∧
      Submodule.span ℂ (Set.range δ) = ⊤ ∧ (∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ)) ∧
    ∃ (r : ℕ) (I : Fin r → ℕ) (C : ∀ j, QuantumGroup.CartanDatum (Fin (I j))),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
    ∃ (𝓜 : Over (Spec (CommRingCat.of ℂ))) (q : ss.ι ⋙ Bun.toBase ⟶ (Functor.const _).obj 𝓜)
      (Φ : analyticPoints 𝓜 ≃ₜ CharacterVariety.HomConj π G)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ChartedSpace V M)
      (_ : IsManifold 𝓘(ℝ, V) ∞ M) (p : U → M) (j : M → analyticPoints 𝓜)
      (w : ∀ y : M, TangentSpace 𝓘(ℝ, V) y [⋀^Fin 2]→L[ℝ] ℝ)
      (L : StackModule (Bun.toBase (C := X) (G := G'))) (h : ℕ → ℕ),
      IsModuliSpace ⟨𝓜, q⟩ ∧ IsProjectiveOverComplex 𝓜.hom ∧ IsIntegral 𝓜.left ∧
      (∀ p : 𝓜.left, IsIntegrallyClosed (𝓜.left.presheaf.stalk p)) ∧
      IsOpen (CharacterVariety.HomConj.mk '' U) ∧ Dense (CharacterVariety.HomConj.mk '' U) ∧
      (∀ φ : U, Φ (j (p φ)) = CharacterVariety.HomConj.mk φ.1) ∧
      IsPairingForm 𝓘(ℝ, E) 𝓘(ℝ, V) oS B' p w ∧
      Bun.IsBasicLineBundle X b L ∧ IsProductOfAmpleGenerators L ∧
      (r ≤ 1 → IsAmpleGenerator ss L) ∧
      (∀ k, Module.Finite R (L.tensorPow k).sections ∧
        Module.finrank R (L.tensorPow k).sections = h k ∧ h k = ∏ j, Verlinde.number (C j) k g) ∧
      (∃ k > 0, ∃ N, IsAmple N ∧ Nonempty (StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅
        (L.tensorPow k).pullback ss.ι)) ∧
      (∀ (k : ℕ) (N : 𝓜.left.Modules), N.IsInvertible →
        ∀ i : StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅ (L.tensorPow k).pullback ss.ι,
          (L.tensorPow k).IdentifiesSections ss.ι q.app (Cocone.w ⟨𝓜, q⟩) N i ∧
            HasChernForm 𝓘(ℝ, V) j N (k • w)) ∧
      Finite (Subgroup.center G) ∧ Representation.wittenZeta G m < ⊤ ∧
      (∃ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c) ∧
      ∀ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c →
        ∃ ν, (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' ↔ ν' = ν) ∧
          ν Set.univ < ⊤ ∧
          ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
            Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
              ^ m * (ENNReal.ofReal ((2 * Real.pi) ^ (2 * n)))⁻¹ *
            Representation.wittenZeta G m ∧
          (fun k : ℕ => h k - (ν Set.univ).toReal * (k : ℝ) ^ n) =O[Filter.atTop]
            fun k : ℕ => (k : ℝ) ^ ((n : ℤ) - 1) := by
  intro π U n m V R B'
  have he' : ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [he, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  obtain ⟨hopen, hdense, -, hfin, hzeta, hcyc, hν⟩ :=
    LowDimensionalTopology.WittenAsymptotic.centralClasses_clauses oS g x B e hS hg hsymm hpos
      (fun h Z W ↦ LinearMap.congr_fun₂ (hinv h) Z W) he'
  obtain ⟨M, i₁, i₂, i₃, i₄, p, w, hw⟩ :=
    exists_manifold_isPairingForm oS g x B hfin hS hg hsymm hpos hinv
  obtain ⟨A, j₁, j₂, j₃, ι, δ, b, hι, hδ, hspan, hb⟩ :=
    LowDimensionalTopology.Complexification.exists_complexification B
  obtain ⟨r, I, C, hC, hL, hO⟩ := exists_factors_fin B e H he' hB
  obtain ⟨𝓜, q, Φ, j, L, h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ :=
    exists_moduliSpace X hS hg hB hX hι hδ hspan hb hC hL hw
  refine ⟨A, j₁, j₂, j₃, ι, δ, b, hι, hδ, hspan, hb, r, I, C, hC, hL, 𝓜, q, Φ, M, i₁, i₂, i₃, i₄,
    p, j, w, L, h, h₁, h₂, h₃, h₄, hopen, hdense, h₅, hw, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hfin, hzeta,
    hcyc, fun c hc ↦ ?_⟩
  obtain ⟨ν, hν₁, hν₂, hν₃, hν₄⟩ := hν c hc
  exact ⟨ν, fun ν' ↦ ⟨hν₂ ν', fun h' ↦ h' ▸ hν₁⟩, hν₃, hν₄, hO g hg _ hν₄ h fun k ↦ (h₉ k).2.2⟩

end Goldman
