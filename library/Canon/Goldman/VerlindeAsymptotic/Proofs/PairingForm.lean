/-
The two-form of Atiyah, Bott and Goldman exists on every smooth quotient of the central locus.
-/
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.WittenVolume.CentralLocus
import Canon.StatementNotions.PairingForm

/-!
# The form of Atiyah, Bott and Goldman on the classes with central centraliser

On a smooth quotient of representations with minimal infinitesimal centraliser the tangent spaces
are first cohomology, and the cup product on the fundamental class gives the two-form.  For a
compact connected group with finite centre the classes with central centraliser have such a
quotient.

## Main results

* `Goldman.IsSmoothQuotient.exists_isPairingForm`
* `Goldman.exists_manifold_isPairingForm`
-/

open groupCohomology LieGroup.ChartCalculus StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} {x : S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The form of an orthogonal structure is a continuous form on the model space. -/
private theorem exists_continuousLinearMap (m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ a b, B a b = m.form a b) ∧
      (∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b) ∧
      (∀ a b, B a b = B b a) ∧ ∀ a, (∀ b, B a b = 0) → a = 0 := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := m.form
  refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ B), fun _ _ ↦ rfl, fun k a b ↦ ?_,
    m.isSymm.eq, m.nondegenerate.1⟩
  exact (congrArg₂ (fun X Y ↦ B X Y) (adRepresentation_apply k a)
    (adRepresentation_apply k b)).symm.trans (m.adjoint_invariant k a b)

/-- **The form exists on a smooth quotient** of representations with minimal infinitesimal
centraliser. -/
theorem IsSmoothQuotient.exists_isPairingForm [SecondCountableTopology G] {d : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p)
    (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (FundamentalGroup S x)ᵐᵒᵖ)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G) :
    ∃ w, IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS m.form p w := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨B, hBm, hB, hsym, hnd⟩ := exists_continuousLinearMap m
  have hsum (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ) :
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab = Finsupp.linearCombination ℤ f c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  choose Θ hΘ using hp.exists_linearEquiv_H1 e B hB hsym hnd hU
  obtain ⟨σ, -, hσ⟩ := hp.exists_symplecticOver Θ hΘ e B hB hsym hnd hU
    (fun h ↦ (hsum _ _).trans (hc₀.linearCombination_coboundary oS hS h)) hr
    fun f hf h₁ ↦ (hsum _ fun ab ↦ f ab.1 ab.2).trans (hval c₀ hc₀ f hf h₁)
  refine ⟨σ, ⟨g, hS⟩, ⟨m, rfl⟩, hp, fun c hc φ a b ha hb hsa hsb ↦ ?_⟩
  -- the velocities of the two curves are cocycles, whose classes are the two tangent vectors
  have key {a : ℝ → U} (ha : a 0 = φ) (hsa : IsSmoothCurve 𝓘(ℝ, E) fun t ↦ (a t).1) :
      ∃ u : cocycles₁ (adRep ℝ E φ.1),
        (u : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra 𝓘(ℝ, E) G) =
          velocity 𝓘(ℝ, E) (fun t ↦ (a t).1) ∧
        @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) =
          @id (EuclideanSpace ℝ (Fin d)) (Θ φ (H1π _ u)) := by
    obtain ⟨u, hu, hd⟩ := hΘ φ a 0 hsa.contMDiffAt ha (1 : ℝ)
    exact ⟨u, funext fun γ ↦ (hu γ).trans
      (velocity_eq_rightLogDeriv (c := fun t ↦ (a t).1) γ (hsa.contMDiffAt γ)).symm, hd⟩
  obtain ⟨u, hu, hda⟩ := key ha hsa
  obtain ⟨v, hv, hdb⟩ := key hb hsb
  rw [← hu, ← hv, cupPairing_eq_cupSum m.form B hBm]
  refine (congrArg₂ (fun X Y : EuclideanSpace ℝ (Fin d) ↦ σ (p φ) ![X, Y]) hda hdb).trans
    ((hσ φ u v).trans ?_)
  -- the cup product of two cocycles has the same value on all fundamental cycles
  have h₁ : B (cocycleValues φ.1 u 1) (chartAd 𝓘(ℝ, E) (φ.1 1) (cocycleValues φ.1 v 1)) = 0 := by
    rw [adCocycle_one (cocycleValues_mul u), map_zero, zero_apply]
  have hf := cup_cocycle hB (cocycleValues_mul u) (cocycleValues_mul v)
  refine (hsum _ _).trans (Eq.trans ?_ (hsum _ _).symm)
  exact (hval c₀ hc₀ (fun a b ↦ B (cocycleValues φ.1 u a)
    (chartAd 𝓘(ℝ, E) (φ.1 a) (cocycleValues φ.1 v b))) hf h₁).trans (hval c hc _ hf h₁).symm

variable (g x) in
/-- **The manifold of classes with central centraliser and its two-form.** -/
theorem exists_manifold_isPairingForm [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hfin : Finite (Subgroup.center G))
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hsymm : B.IsSymm)
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    (hinv : ∀ h : G, B.comp (LieGroup.adRepresentation 𝓘(ℝ, E) G h)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h) = B) :
    let V := EuclideanSpace ℝ (Fin (2 * ((g - 1) * Module.finrank ℝ E)))
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ChartedSpace V M)
      (_ : IsManifold 𝓘(ℝ, V) ∞ M) (p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M) (w : _),
      IsPairingForm 𝓘(ℝ, E) 𝓘(ℝ, V) oS ((4 * Real.pi ^ 2)⁻¹ • B) p w := by
  intro V
  have hc : (0 : ℝ) < (4 * Real.pi ^ 2)⁻¹ := by positivity
  have hpos' (X : GroupLieAlgebra 𝓘(ℝ, E) G) (hX : X ≠ 0) :
      ((4 * Real.pi ^ 2)⁻¹ • B) X X ≠ 0 := (mul_pos hc (hpos X hX)).ne'
  let m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G :=
    { form := (4 * Real.pi ^ 2)⁻¹ • B
      nondegenerate := ⟨fun X h ↦ by_contra fun hX ↦ hpos' X hX (h X),
        fun X h ↦ by_contra fun hX ↦ hpos' X hX (h X)⟩
      isSymm := hsymm.smul _
      adjoint_invariant := fun k X Y ↦ congrArg ((4 * Real.pi ^ 2)⁻¹ * ·)
        (LinearMap.congr_fun₂ (hinv k) X Y) }
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨C, -, hC, hsym, hnd⟩ := exists_continuousLinearMap m
  obtain ⟨⟨M, i₁, i₂, i₃, i₄, p, hp⟩, -⟩ := exists_isSmoothQuotient_centralLocus e C hC hsym hnd
    (d := 2 * ((g - 1) * Module.finrank ℝ E)) (by rw [← mul_assoc, Nat.mul_sub])
  obtain ⟨w, hw⟩ := hp.exists_isPairingForm oS centralLocus_subset_minimal hS (by omega) m
  exact ⟨M, i₁, i₂, i₃, i₄, p, w, hw⟩

end Goldman
