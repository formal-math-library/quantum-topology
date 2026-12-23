/-
Twists by exponentials of fixed vectors keep invariant sets of classes.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.GenericPowers
import Canon.Goldman.Ergodicity.Proofs.Compact.NullClasses
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Goldman.Ergodicity.Proofs.Compact.TwistPowers
import Canon.Lemmas.Goldman.Ergodicity.MappingClass
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Surface.DehnNielsenBaer.Proofs
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Twists by fixed vectors

For almost every class the powers of the square of the value of the curve `a i` fill the
one-parameter subgroups of the vectors that the value fixes.  So twisting along the curve by the
exponential of such a vector does not tell apart the representations outside one null set of
classes, for every set of classes that the squares of the automorphisms keep up to null sets.
Those squares are induced by orientation-preserving homeomorphisms.

## Main results

* `Goldman.CompactErgodicity.exists_null_forall_twist_mem_iff`: twists by fixed vectors.
* `Goldman.CompactErgodicity.preimage_comap_mul_self_eq`: sets kept by mapping classes.
* `Goldman.CompactErgodicity.map_comap_mul_self_eq`: measures kept by mapping classes.
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {x : S} {G : Type u} [Group G]

/-- Composition with the square of an automorphism is the action of a mapping class. -/
theorem exists_outAction_eq_comap_mul_self (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (β : MulAut (FundamentalGroup.Concat S x)) :
    ∃ f : S ≃ₜ S, oS.HomeomorphPreserves oS f ∧ ∀ y : HomConj (FundamentalGroup.Concat S x) G,
      outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) y =
        HomConj.comap (β * β) y := by
  obtain ⟨-, -, -, -, hidx, -, h⟩ :=
    Surface.range_orientationPreserving_toOuterMulAut_proved hg hS x
  obtain ⟨f, hf, hfβ⟩ := (h oS (QuotientGroup.mk (β⁻¹ * β⁻¹))).1
    (Subgroup.mul_self_mem_of_index_two hidx (QuotientGroup.mk β⁻¹))
  refine ⟨f, hf, fun y => ?_⟩
  induction y using Quotient.inductionOn with | _ φ => ?_
  show outAction _ (HomConj.mk φ) = HomConj.mk _
  rw [hfβ, outAction_mk, mul_inv_rev, inv_inv]

/-- A set that the mapping classes keep is kept by composition with squares of automorphisms. -/
theorem preimage_comap_mul_self_eq (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    {A : Set (HomConj (FundamentalGroup.Concat S x) G)}
    (hA : ∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
      outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) '' A = A)
    (β : MulAut (FundamentalGroup.Concat S x)) :
    HomConj.comap (β * β) ⁻¹' A = A := by
  obtain ⟨f, hf, hy⟩ := exists_outAction_eq_comap_mul_self (oS := oS) (G := G) hS hg β
  have hinj : Injective (HomConj.comap (G := G) (β * β)) :=
    LeftInverse.injective (g := HomConj.comap (β * β)⁻¹) fun y => by
      induction y using Quotient.inductionOn with | _ φ => ?_
      show HomConj.mk _ = HomConj.mk φ
      congr 1
      ext γ
      simp
  conv_lhs => rw [← hA f hf, show outAction (MappingClassGroup.toOuterMulAut x
    (MappingClassGroup.mk f)) = HomConj.comap (β * β) from funext hy]
  exact hinj.preimage_image A

/-- A measure that the mapping classes keep is kept by composition with squares of
automorphisms. -/
theorem map_comap_mul_self_eq [TopologicalSpace G] (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    {ν : letI := homConjTopology (FundamentalGroup.Concat S x) G
      @Measure (HomConj (FundamentalGroup.Concat S x) G)
        (borel (HomConj (FundamentalGroup.Concat S x) G))}
    (hν : letI := homConjTopology (FundamentalGroup.Concat S x) G
      letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
      ∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
        ν.map (outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f))) = ν)
    (β : MulAut (FundamentalGroup.Concat S x)) :
    letI := homConjTopology (FundamentalGroup.Concat S x) G
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    ν.map (HomConj.comap (β * β)) = ν := by
  obtain ⟨f, hf, hy⟩ := exists_outAction_eq_comap_mul_self (oS := oS) (G := G) hS hg β
  rw [← show outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) =
    HomConj.comap (β * β) from funext hy]
  exact hν f hf

end Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hBc hB hsym hpos hcyc hUW hUo hν hr hval in
/-- At almost every class the powers of the square of the value of `a i` fill the exponentials of
the vectors that it fixes. -/
theorem ae_forall_genValues_exp_mem_closure (hg : 2 ≤ g) {N : ℕ}
    {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin g) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ᵐ z ∂ν, ∀ φ : π →* G, HomConj.mk φ = z → ∀ X k,
      chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) X = X → ι k = NormedSpace.exp (repDeriv ι X) →
        k ∈ closure (range fun n : ℕ => (genValues e φ (.inl i) ^ 2) ^ n) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  borelize G
  obtain ⟨ex, hex, -, -, hexeq, -, -, -⟩ := exists_smooth_exponential (E := E) hι hinj
  set μ : Measure G := Measure.haar
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  refine (ae_forall_genValues e B hBc hB hsym hpos hcyc hUW hUo hν hr hval μ hg (.inl i)
    (P := fun a => ∀ X, chartAd 𝓘(ℝ, E) a X = X →
      ex X ∈ closure (range fun n : ℕ => (a ^ 2) ^ n))
    ((ae_forall_fixed_mem_closure_zpow hι hinj hu μ two_pos).mono fun a ha X hX => by
      have h := ha X hX 1 (ex X) (by rw [one_smul, hex])
      simp only [zpow_mul, zpow_natCast] at h
      rwa [closure_range_zpow_eq_pow] at h)
    fun k a ha X hX => ?_).mono fun z hz φ hφ X k hX hk => ?_
  · have hX' : chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) k⁻¹ X) = chartAd 𝓘(ℝ, E) k⁻¹ X := by
      conv_rhs => rw [← hX]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← ContinuousLinearMap.comp_apply,
        ← chartAd_mul]
      congr 2
      group
    have h := ha _ hX'
    rw [hexeq, inv_inv] at h
    have h' := map_mem_closure ((continuous_const_mul k).mul continuous_const (g := fun _ => k⁻¹))
      h (t := range fun n : ℕ => ((k * a * k⁻¹) ^ 2) ^ n)
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp only [conj_pow, Pi.mul_apply]⟩)
    simpa [mul_assoc] using h'
  · rw [show k = ex X from hinj (hk.trans (hex X).symm)]
    exact hz φ hφ X hX

include hBc hB hsym hpos hcyc hUW hUo hν hr hval in
/-- **Twists by fixed vectors.**  If the squares of automorphisms keep a measurable set `A` of
classes up to null sets, then there is a null set such that, outside it, twisting along `a i` by
the exponential of any vector fixed by the value of `a i` does not change membership in `A`. -/
theorem exists_null_forall_twist_mem_iff (hg : 2 ≤ g) (hfin : ν univ < ⊤)
    (hsq : letI := homConjTopology π G
      letI : MeasurableSpace (HomConj π G) := borel _
      ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
    {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin g) (A : Set (HomConj π G)) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∃ Z : Set (HomConj π G), ν Z = 0 ∧ ∀ (φ ψ : π →* G) (X : E) (k : G),
        chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) X = X →
        ι k = NormedSpace.exp (repDeriv ι X) →
        genValues e ψ = update (genValues e φ) (.inr i) (genValues e φ (.inr i) * k) →
        HomConj.mk φ ∉ Z → HomConj.mk ψ ∉ Z → (HomConj.mk ψ ∈ A ↔ HomConj.mk φ ∈ A) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have := secondCountableTopology_of_compact E G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  borelize G
  intro hA hAinv
  obtain ⟨τ, hτ⟩ := exists_dehnTwist e i
  obtain ⟨A', -, hAA', hA'⟩ := exists_ae_eq_twist_invariant e
    (genValues_comp_dehnTwist_pow e hτ 2) hfin (by rw [pow_two]; exact hsq τ) A hA
    (by rw [pow_two]; exact hAinv τ)
  have hgood := ae_forall_genValues_exp_mem_closure e B hBc hB hsym hpos hcyc hUW hUo hν hr hval
    hg hι hinj hu i
  refine ⟨{z | ¬(z ∈ A' ↔ z ∈ A)} ∪ {z | ¬∀ φ : π →* G, HomConj.mk φ = z → ∀ X k,
      chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) X = X → ι k = NormedSpace.exp (repDeriv ι X) →
        k ∈ closure (range fun n : ℕ => (genValues e φ (.inl i) ^ 2) ^ n)},
    measure_union_null (ae_iff.1 (eventuallyEq_set.1 hAA')) (ae_iff.1 hgood),
    fun φ ψ X k hX hk hψ hφZ hψZ => ?_⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hφZ hψZ
  exact hψZ.1.symm.trans ((hA' φ ψ k (hφZ.2 φ rfl X k hX hk) hψ).trans hφZ.1)

end Goldman.CompactErgodicity
