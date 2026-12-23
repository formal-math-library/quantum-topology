/-
Periods along the sequence of a gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Sequence
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.SingularSequence
import Canon.Lemmas.Manifold.CutAlongExact

/-!
# Periods along the sequence of a gluing

In the sequence of a gluing read by periods the first map is extension from the second piece and
the connecting map continues a form of the first piece over the seam and differentiates.  A class
of `(M₂, ∂₁M₂)` orthogonal to the smooth cycles whose seam part bounds in the first piece comes
from the connecting map, as a homomorphism from a subgroup to `ℝ` extends.

## Main results

* `BVBFV.BoundaryGluing.exists_connecting_eq`: the classes of the connecting map.
* `BVBFV.BoundaryGluing.map_id_eq_of_extension_succ`: extension on periods.
* `BVBFV.BoundaryGluing.exists_continuation`: the connecting map on periods.
-/

open scoped Manifold ContDiff
open Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology AlgebraicTopology Set Function
open SingularSubdivision

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.DeRhamPeriods

/-- The image of a smooth chain under a smooth map is smooth. -/
theorem push_mem_smoothChains {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H N] {f : M → N}
    (hf : ContMDiff I I ∞ f) {k : ℕ} {c : SChain M k} (hc : c ∈ smoothChains I M k) :
    push ⟨f, hf.continuous⟩ k c ∈ smoothChains I N k := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact (SmoothSimplex.map hf (⟨σ, hc hσ⟩ : SmoothSimplex I M k)).2

end Manifold.DeRhamPeriods

namespace BVBFV

variable {n : ℕ}

namespace PolarisedManifold

variable (P : PolarisedManifold n) {q : ℕ}

/-- The manifold is determined by periods relative to its `A`-part. -/
theorem isPeriodDetermined_aPart : IsPeriodDetermined (I := 𝓡∂ (n + 1))
    (tangentialZero (P.incl '' P.aPart)) (P.incl '' P.aPart) (univ : Set P.M) :=
  (isBoundaryEmbedding_incl P).isPeriodDetermined P.isClopen_aPart

/-- Classes relative to the `A`-part are equal when they agree on the smooth relative cycles. -/
theorem eq_of_evalChain_eq {x y : relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q}
    (h : ∀ z (hz : z ∈ relCycles (𝓡∂ (n + 1)) (P.incl '' P.aPart) univ q),
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P.M) q).symm z)
          (symm_mem_relativeCycles hz) x =
        relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P.M) q).symm z)
          (symm_mem_relativeCycles hz) y) : x = y := by
  refine sub_eq_zero.1 (P.isPeriodDetermined_aPart.eq_zero_of_hasPeriods_zero fun z hz => ?_)
  rw [map_sub, h z hz, sub_self, schainIntegral_zero]

/-- A form with zero pull-back to the `A`-part is tangentially zero there. -/
theorem mem_smoothFormsOn_aPart {ν : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡∂ (n + 1)) ν)
    (h0 : ∀ z ∈ P.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl ν z = 0) :
    ν ∈ smoothFormsOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' P.aPart)) univ q :=
  (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 P.aPart).1 ⟨hν, h0⟩

/-- The integral of the differential of a form with zero pull-back to the `A`-part over a smooth
chain is that over the part of its boundary outside the `A`-part. -/
theorem schainIntegral_extDeriv_aPart
    {ν : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡∂ (n + 1)) ν)
    (h0 : ∀ z ∈ P.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl ν z = 0)
    {c : SChain P.M (q + 1)} (hc : c ∈ smoothChains (𝓡∂ (n + 1)) P.M (q + 1))
    {b r : SChain P.M q} (hr : r ∈ smoothIn (𝓡∂ (n + 1)) (P.incl '' P.aPart) q)
    (e : sbdry P.M q c = b + r) :
    schainIntegral (𝓡∂ (n + 1)) (Manifold.extDeriv (𝓡∂ (n + 1)) ν) c =
      schainIntegral (𝓡∂ (n + 1)) ν b := by
  have hν' := P.mem_smoothFormsOn_aPart hν h0
  rw [schainIntegral_extDeriv isOpen_univ hν' hc fun _ _ => subset_univ _, e, map_add,
    integralVanishesOn_tangentialZero ((image_subset_range _ _).trans P.incl_spec.2.1.subset)
      q univ isOpen_univ ν hν' r (by rwa [univ_inter]), add_zero]

/-- The class of a closed form has its periods. -/
theorem hasPeriods_periodEquivA (α : P.closedA q) :
    HasPeriods (P.incl '' P.aPart)
      (α.1.1 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (periodEquivA P q (P.classA q α)) :=
  (isBoundaryEmbedding_incl P).hasPeriods_deRhamEquiv P.isClopen_aPart α

/-- The class of a closed form is the class with its periods. -/
theorem periodEquivA_eq (α : P.closedA q) {x : relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q}
    (hx : HasPeriods (P.incl '' P.aPart)
      (α.1.1 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) x) :
    periodEquivA P q (P.classA q α) = x :=
  ((isBoundaryEmbedding_incl P).deRhamEquiv_eq_iff P.isClopen_aPart α x).2 hx

end PolarisedManifold

namespace BoundaryGluing

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {q : ℕ}

/-- **A class of the second piece orthogonal to the cycles whose seam part bounds in the first**
comes from the connecting map. -/
theorem exists_connecting_eq
    (d : relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) (q + 1))
    (h : ∀ a (ha : a ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ (q + 1)) v,
      v ∈ relCycles (𝓡 n) (∅ : Set G.S) univ q →
      sbdry P₂.M q a - push G.seamMap₂ q v ∈ G.outerChains q →
      push G.seamMap₁ q v ∈ relBoundaries (𝓡∂ (n + 1)) (P₁.incl '' P₁.aPart) univ q →
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P₂.M) (q + 1)).symm a)
        (symm_mem_relativeCycles ha) d = 0) :
    ∃ c, relativeCohomology.map ℝ ℝ (q + 1) G.foldInr G.mapsTo_foldInr
      (relativeCohomology.connecting ℝ ℝ G.fstWithPart
        (Subtype.val ⁻¹' (P.incl '' P.aPart)) q c) = d := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  -- the cycles with their seam parts
  let D : Submodule ℤ (SChain P₂.M (q + 1) × SChain G.S q) :=
    (relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ (q + 1)).comap (LinearMap.fst ℤ _ _) ⊓
      (relCycles (𝓡 n) (∅ : Set G.S) univ q).comap (LinearMap.snd ℤ _ _) ⊓
      (G.outerChains q).comap (sbdry P₂.M q ∘ₗ LinearMap.fst ℤ _ _ -
        push G.seamMap₂ q ∘ₗ LinearMap.snd ℤ _ _)
  let g : D × SChain P₁.M (q + 1) × chainsIn (P₁.incl '' P₁.aPart) q →ₗ[ℤ] SChain P₁.M q :=
    push G.seamMap₁ q ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ D.subtype ∘ₗ LinearMap.fst ℤ _ _ +
      sbdry P₁.M q ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _ +
      (chainsIn (P₁.incl '' P₁.aPart) q).subtype ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _
  let f : D × SChain P₁.M (q + 1) × chainsIn (P₁.incl '' P₁.aPart) q →ₗ[ℤ] ℝ :=
    (Finsupp.linearCombination ℤ φ ∘ₗ
      (chainEquiv (TopCat.of P₂.M) (q + 1)).symm.toLinearMap) ∘ₗ
        LinearMap.fst ℤ _ _ ∘ₗ D.subtype ∘ₗ LinearMap.fst ℤ _ _
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ) g f fun
    ⟨⟨⟨a, v⟩, hav⟩, w, ⟨r, hr⟩⟩ hker => by
      obtain ⟨⟨ha, hv⟩, hout⟩ := hav
      have e' : push G.seamMap₁ q v + sbdry P₁.M q w + r = 0 := hker
      have hb : push G.seamMap₁ q v ∈
          relBoundaries (𝓡∂ (n + 1)) (P₁.incl '' P₁.aPart) univ q :=
        P₁.isPeriodDetermined_aPart.mem_relBoundaries_of_eq (G.push_seamMap₁_mem hv)
          (w := -w) (neg_mem hr) (by
            rw [map_neg]
            linear_combination (norm := abel) e')
      exact (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ (symm_mem_relativeCycles ha)
        ⟨φ, hφ⟩).symm.trans (h a ha v hv hout hb)
  have he' : ∀ a, a ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ (q + 1) →
      ∀ v, v ∈ relCycles (𝓡 n) (∅ : Set G.S) univ q →
      sbdry P₂.M q a - push G.seamMap₂ q v ∈ G.outerChains q → ∀ w, ∀ r ∈ chainsIn _ q,
      e (push G.seamMap₁ q v + sbdry P₁.M q w + r) =
        Finsupp.linearCombination ℤ φ ((chainEquiv (TopCat.of P₂.M) (q + 1)).symm a) :=
    fun a ha v hv hav w r hr =>
      LinearMap.congr_fun he (⟨(a, v), ⟨ha, hv⟩, hav⟩, w, ⟨r, hr⟩)
  have hz : ∀ w, ∀ r ∈ chainsIn (P₁.incl '' P₁.aPart) q, e (sbdry P₁.M q w + r) = 0 :=
    fun w r hr => by
      simpa using he' 0 (zero_mem _) 0 (zero_mem _) (by simp) w r hr
  set ψ : singularCochain P₁.M ℝ q :=
    cochainOfLinearMap (e ∘ₗ (chainEquiv (TopCat.of P₁.M) q).toLinearMap)
  have hψ : ψ ∈ relativeCocycles ℝ P₁.M ℝ (P₁.incl '' P₁.aPart) q := by
    refine mem_relativeCocycles_iff.2
      ⟨LinearMap.mem_ker.2 ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ hσ => ?_),
        funext fun τ => ?_⟩
    · show (e ∘ₗ (chainEquiv (TopCat.of P₁.M) q).toLinearMap) (Finsupp.single σ 1) = 0
      simpa using hz 0 _ (mem_singularChainsIn_iff_chainsIn.1
        (single_mem_singularChainsIn_of_forall_mem σ hσ 1))
    · rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        chainEquiv_singularChainBoundary]
      simpa using hz _ 0 (zero_mem _)
  obtain ⟨c, hc⟩ := ((G.exists_singularSequence ℝ ℝ).1 q).surjective
    (Submodule.Quotient.mk ⟨ψ, hψ⟩)
  refine ⟨c, P₂.eq_of_evalChain_eq fun a ha => ?_⟩
  obtain ⟨v, hv, hav⟩ := G.exists_seamBoundary ha
  rw [G.evalChain_connecting ha hv hav, hc]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ ⟨ψ, hψ⟩).trans
    (Eq.trans ?_ (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ ⟨φ, hφ⟩).symm)
  show Finsupp.linearCombination ℤ
    (cochainOfLinearMap (e ∘ₗ (chainEquiv (TopCat.of P₁.M) q).toLinearMap)) _ = _
  rw [linearCombination_cochainOfLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  simpa using he' a ha v hv hav 0 0 (zero_mem _)

/-- A class of `(M, ∂₁M ∪ M₁)` has on a relative cycle of `(M, ∂₁M)` completed in the first
piece the value on the cycle of the second piece. -/
theorem evalChain_completed {z : SChain P.M q}
    (hz : z ∈ relCycles (𝓡∂ (n + 1)) (P.incl '' P.aPart) univ q) {b : SChain P₂.M q}
    (hb : b ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ q) {w : SChain P₁.M q}
    (e : z = push G.foldInr q b - push G.foldInl q w)
    (c : relativeCohomology ℝ P.M ℝ G.fstWithPart q) :
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P.M) q).symm z)
        (symm_mem_relativeCycles hz)
        (relativeCohomology.map ℝ ℝ q (ContinuousMap.id P.M) G.mapsTo_id c) =
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P₂.M) q).symm b)
        (symm_mem_relativeCycles hb)
        (relativeCohomology.map ℝ ℝ q G.foldInr G.mapsTo_foldInr c) := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hw : ((chainEquiv (TopCat.of P.M) q).symm (push G.foldInl q w) : singularChain P.M q) ∈
      singularChainsIn P.M G.fstWithPart q :=
    mem_singularChainsIn_iff_chainsIn.2 (by
      rw [show chainEquiv (TopCat.of P.M) q ((chainEquiv (TopCat.of P.M) q).symm
        (push G.foldInl q w)) = push G.foldInl q w from LinearEquiv.apply_symm_apply _ _]
      exact push_mem_chainsIn (R := univ) (R' := G.fstWithPart)
        (fun x _ => Or.inr ⟨_, mem_range_self x, rfl⟩)
        fun _ _ => subset_univ _)
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans
    (Eq.trans ?_ (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).symm)
  refine (linearCombination_singularCochainMap_eq (R := ℝ) q (ContinuousMap.id P.M) φ _).trans
    (Eq.trans ?_ (linearCombination_singularCochainMap_eq (R := ℝ) q G.foldInr φ _).symm)
  rw [singularChainPush_symm, singularChainPush_symm, push_id, e, map_sub, map_sub,
    linearCombination_eq_zero_of_mem_relativeCochains (mem_relativeCocycles_iff.1 hφ).1 hw,
    sub_zero]

/-- The extension from the second piece differs from the class of a form by a class which has
on completed cycles the difference of the integrals. -/
theorem exists_difference (y : P₂.closedA q) (θ : P.closedA q)
    (hθ₁ : relativeCohomology.map ℝ ℝ q G.foldInl G.mapsTo_foldInl
      (periodEquivA P q (P.classA q θ)) = 0)
    {a : relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) q →ₗ[ℝ]
      relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q}
    (ha : ∀ c, a (relativeCohomology.map ℝ ℝ q G.foldInr G.mapsTo_foldInr c) =
      relativeCohomology.map ℝ ℝ q (ContinuousMap.id P.M) G.mapsTo_id c)
    (hrange : LinearMap.range a =
      LinearMap.ker (relativeCohomology.map ℝ ℝ q G.foldInl G.mapsTo_foldInl)) :
    ∃ c, a (periodEquivA P₂ q (P₂.classA q y)) - periodEquivA P q (P.classA q θ) =
        relativeCohomology.map ℝ ℝ q (ContinuousMap.id P.M) G.mapsTo_id c ∧
      ∀ z (_ : z ∈ relCycles (𝓡∂ (n + 1)) (P.incl '' P.aPart) univ q) b
        (hb : b ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ q) w,
        z = push G.foldInr q b - push G.foldInl q w →
        relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P₂.M) q).symm b)
            (symm_mem_relativeCycles hb)
            (relativeCohomology.map ℝ ℝ q G.foldInr G.mapsTo_foldInr c) =
          schainIntegral (𝓡∂ (n + 1)) y.1.1 b - schainIntegral (𝓡∂ (n + 1)) θ.1.1 z := by
  obtain ⟨cy, hcy⟩ := ((G.exists_singularSequence ℝ ℝ).2.1 q).surjective
    (periodEquivA P₂ q (P₂.classA q y))
  obtain ⟨x, hx⟩ : a (periodEquivA P₂ q (P₂.classA q y)) - periodEquivA P q (P.classA q θ) ∈
      LinearMap.range a := by
    have hy := LinearMap.mem_range_self a (periodEquivA P₂ q (P₂.classA q y))
    rw [hrange, LinearMap.mem_ker] at hy ⊢
    rw [map_sub, hy, hθ₁, sub_zero]
  obtain ⟨c, rfl⟩ := ((G.exists_singularSequence ℝ ℝ).2.1 q).surjective x
  rw [ha] at hx
  refine ⟨c, hx.symm, fun z hz b hb w e => ?_⟩
  have h₁ := G.evalChain_completed hz hb e cy
  have h₂ := G.evalChain_completed hz hb e c
  rw [← h₂, hx, map_sub, P.hasPeriods_periodEquivA θ z hz]
  congr 1
  rw [← hcy, ha, h₁, hcy]
  exact P₂.hasPeriods_periodEquivA y b hb

/-- **Extension of functions on periods.** -/
theorem map_id_eq_of_extension_zero (y : P₂.closedA 0) (θ : P.closedA 0)
    (hθ₁ : relativeCohomology.map ℝ ℝ 0 G.foldInl G.mapsTo_foldInl
      (periodEquivA P 0 (P.classA 0 θ)) = 0)
    (hy : y.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1)
    {a : relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) 0 →ₗ[ℝ]
      relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) 0}
    (ha : ∀ c, a (relativeCohomology.map ℝ ℝ 0 G.foldInr G.mapsTo_foldInr c) =
      relativeCohomology.map ℝ ℝ 0 (ContinuousMap.id P.M) G.mapsTo_id c)
    (hrange : LinearMap.range a =
      LinearMap.ker (relativeCohomology.map ℝ ℝ 0 G.foldInl G.mapsTo_foldInl)) :
    a (periodEquivA P₂ 0 (P₂.classA 0 y)) = periodEquivA P 0 (P.classA 0 θ) := by
  obtain ⟨c, hc, hev⟩ := G.exists_difference y θ hθ₁ ha hrange
  rw [← sub_eq_zero, hc]
  have h0 : relativeCohomology.map ℝ ℝ 0 G.foldInr G.mapsTo_foldInr c = 0 :=
    P₂.eq_of_evalChain_eq fun b hb => by
      have hz : push G.foldInr 0 b ∈ relCycles (𝓡∂ (n + 1)) (P.incl '' P.aPart) univ 0 :=
        mem_relCycles.2 ⟨⟨mem_smoothChains_zero _, fun _ _ => subset_univ _⟩, trivial⟩
      rw [map_zero, hev _ hz b hb 0 (by simp), hy,
        schainIntegral_push G.contMDiff_fold_inr _ (mem_relCycles.1 hb).1.1, sub_self]
  rw [((G.exists_singularSequence ℝ ℝ).2.1 0).injective (h0.trans (map_zero _).symm), map_zero]

/-- **Extension of forms on periods**: when a closed form `θ` relative to `∂₁M` is on the first
piece `-dν` and on the second `y - dμ`, with `ν` and `μ` vanishing on the `A`-parts and `ν` on
the seam, its class is the extension of the class of `y`. -/
theorem map_id_eq_of_extension_succ {l : ℕ} (y : P₂.closedA (l + 1)) (θ : P.closedA (l + 1))
    {ν : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    {μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡∂ (n + 1)) ν) (hμ : IsSmoothForm (𝓡∂ (n + 1)) μ)
    (hν0 : ∀ z ∈ P₁.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl ν z = 0)
    (hμ0 : ∀ z ∈ P₂.aPart, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0)
    (hνS : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) ν = 0)
    (hη : (0 : P₁.closedA (l + 1)).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 +
        Manifold.extDeriv (𝓡∂ (n + 1)) ν)
    (hζ : y.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 +
      Manifold.extDeriv (𝓡∂ (n + 1)) μ)
    (hθ₁ : relativeCohomology.map ℝ ℝ (l + 1) G.foldInl G.mapsTo_foldInl
      (periodEquivA P (l + 1) (P.classA (l + 1) θ)) = 0)
    {a : relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) (l + 1) →ₗ[ℝ]
      relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) (l + 1)}
    (ha : ∀ c, a (relativeCohomology.map ℝ ℝ (l + 1) G.foldInr G.mapsTo_foldInr c) =
      relativeCohomology.map ℝ ℝ (l + 1) (ContinuousMap.id P.M) G.mapsTo_id c)
    (hrange : LinearMap.range a =
      LinearMap.ker (relativeCohomology.map ℝ ℝ (l + 1) G.foldInl G.mapsTo_foldInl)) :
    a (periodEquivA P₂ (l + 1) (P₂.classA (l + 1) y)) =
      periodEquivA P (l + 1) (P.classA (l + 1) θ) := by
  obtain ⟨c, hc, hev⟩ := G.exists_difference y θ hθ₁ ha hrange
  obtain ⟨c', hc'⟩ := G.exists_connecting_eq
    (relativeCohomology.map ℝ ℝ (l + 1) G.foldInr G.mapsTo_foldInr c) fun b hb v hv hbv hbd => by
      obtain ⟨_, ⟨w, hw, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 hbd
      rw [univ_inter] at hr
      obtain ⟨hbs, hbc⟩ := mem_relCycles.1 hb
      have hout : push G.foldInr l (sbdry P₂.M l b - push G.seamMap₂ l v) ∈
          chainsIn (P.incl '' P.aPart) l :=
        push_mem_chainsIn (R := P₂.incl '' (P₂.aPart \ range G.seam₂))
          (by rintro _ ⟨z, hz, rfl⟩; exact G.fold_inr_mem_aPart z hz) hbv.2
      have hr' : push G.foldInl l r ∈ chainsIn (P.incl '' P.aPart) l :=
        push_mem_chainsIn G.mapsTo_foldInl hr.2
      have hseam : push G.foldInr l (push G.seamMap₂ l v) =
          push G.foldInl l (sbdry P₁.M l w) + push G.foldInl l r := by
        rw [← map_add, e, push_push, push_push,
          show G.foldInr.comp G.seamMap₂ = G.foldInl.comp G.seamMap₁ from
            ContinuousMap.ext fun y =>
              (congrFun G.fold_comp_seam₂ y).trans (congrFun G.fold_comp_seam₁ y).symm]
      have hz : push G.foldInr (l + 1) b - push G.foldInl (l + 1) w ∈
          relCycles (𝓡∂ (n + 1)) (P.incl '' P.aPart) univ (l + 1) := by
        refine mem_relCycles.2 ⟨⟨sub_mem (push_mem_smoothChains G.contMDiff_fold_inr hbs.1)
          (push_mem_smoothChains G.contMDiff_fold_inl hw.1), fun _ _ => subset_univ _⟩, ?_⟩
        show sbdry P.M l _ ∈ chainsIn _ l
        rw [map_sub, ← push_sbdry, ← push_sbdry,
          show push G.foldInr l (sbdry P₂.M l b) - push G.foldInl l (sbdry P₁.M l w) =
            push G.foldInr l (sbdry P₂.M l b - push G.seamMap₂ l v) + push G.foldInl l r by
              rw [map_sub, hseam]; abel]
        exact add_mem hout hr'
      have hd₂ : schainIntegral (𝓡∂ (n + 1)) (Manifold.extDeriv (𝓡∂ (n + 1)) μ) b = 0 := by
        rw [P₂.schainIntegral_extDeriv_aPart hμ hμ0 hbs.1 (b := 0)
          (r := sbdry P₂.M l b) ⟨sbdry_mem_smoothChains hbs.1, hbc⟩ (zero_add _).symm, map_zero]
      have hd₁ : schainIntegral (𝓡∂ (n + 1)) (Manifold.extDeriv (𝓡∂ (n + 1)) ν) w = 0 := by
        rw [P₁.schainIntegral_extDeriv_aPart hν hν0 hw.1 (b := push G.seamMap₁ l v) (r := -r)
          (neg_mem hr) (by rw [← e]; abel),
          schainIntegral_push G.contMDiff_incl_seam₁ ν (relCycles_le_smoothIn hv).1, hνS,
          schainIntegral_zero]
      have e₁ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 =
          -Manifold.extDeriv (𝓡∂ (n + 1)) ν := eq_neg_of_add_eq_zero_left hη.symm
      have e₂ := θ.1.2.1.pullback G.contMDiff_fold_inr
      rw [hev _ hz b hb w rfl, map_sub, schainIntegral_push G.contMDiff_fold_inr _ hbs.1,
        schainIntegral_push G.contMDiff_fold_inl _ hw.1, e₁, hζ,
        schainIntegral_add (P := fun _ _ => ⊤) isOpen_univ
          (fun x _ => ⟨e₂.contDiffWithinAt x, trivial⟩)
          (fun x _ => ⟨hμ.extDeriv.contDiffWithinAt x, trivial⟩) hbs.1 hbs.2, hd₂, add_zero,
        ← neg_one_smul ℝ (Manifold.extDeriv (𝓡∂ (n + 1)) ν), schainIntegral_smul, hd₁, mul_zero,
        sub_zero, sub_self]
  rw [← sub_eq_zero, hc, ← ((G.exists_singularSequence ℝ ℝ).2.1 (l + 1)).injective hc',
    relativeCohomology.map_id_connecting]

/-- **The connecting map on periods**: a closed form on the first piece continues over the seam
to a form on the second, and the connecting map takes its class to that of the differential. -/
theorem exists_continuation (α : P₁.closedA q) :
    ∃ (μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (β : P₂.closedA (q + 1)), IsSmoothForm (𝓡∂ (n + 1)) μ ∧
      (∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0) ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ =
        pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1 ∧
      β.1.1 = Manifold.extDeriv (𝓡∂ (n + 1)) μ ∧
      ∀ c, relativeCohomology.map ℝ ℝ q G.inlMap G.mapsTo_inlMap c =
          periodEquivA P₁ q (P₁.classA q α) →
        relativeCohomology.map ℝ ℝ (q + 1) G.foldInr G.mapsTo_foldInr
          (relativeCohomology.connecting ℝ ℝ G.fstWithPart
            (Subtype.val ⁻¹' (P.incl '' P.aPart)) q c) =
          periodEquivA P₂ (q + 1) (P₂.classA (q + 1) β) := by
  set s := pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1
  obtain ⟨μ, hμ, hμs, hμ0⟩ : ∃ μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) μ ∧ pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ = s ∧
      ∀ x ∈ P₂.incl '' (P₂.aPart \ range G.seam₂), μ x = 0 := by
    rcases isEmpty_or_nonempty G.S with hS | hS
    · exact ⟨0, (0 : P₂.closedA q).1.2.1, funext fun x => isEmptyElim x, fun _ _ => rfl⟩
    obtain ⟨ν, hν, hνW, -, hνm⟩ := G.isCutAlong.exists_extension
      (s := s) (α.1.2.1.pullback G.contMDiff_incl_seam₁)
      (W := (G.fold ⁻¹' (P.incl '' P.aPart))ᶜ)
      ((isClosed_image_aPart P).preimage G.contMDiff_fold.continuous).isOpen_compl
      fun x hx hxT => G.isCutAlong.notMem_copies (image_aPart_subset_boundary P hxT) hx
    refine ⟨pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr ν, hν.pullback ContMDiff.inr, ?_, ?_⟩
    · rw [← pullback_comp (g := Sum.inr) (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))
        (G.contMDiff_incl_seam₂.mdifferentiable (by simp))]
      exact hνm
    · rintro _ ⟨z, hz, rfl⟩
      ext w
      rw [pullback_inr_apply, hνW _ (not_not.2 (G.fold_inr_mem_aPart z hz))]
      rfl
  have hμA : ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ →
      pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0 := fun z hz hzs => by
    ext w
    rw [pullback_apply, hμ0 _ ⟨z, ⟨hz, hzs⟩, rfl⟩]
    rfl
  have hdμ : Manifold.extDeriv (𝓡∂ (n + 1)) μ ∈
      relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.aPart (q + 1) := by
    refine ⟨hμ.extDeriv, fun z hz => ?_⟩
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨y, rfl⟩ := hzs
      refine eq_zero_of_pullback (G.seam₂_spec.2.2.1 y) ?_
      rw [← pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
        (G.seam₂_spec.1.mdifferentiable (by simp)), ← extDeriv_pullback hμ G.contMDiff_incl_seam₂,
        hμs, extDeriv_pullback α.1.2.1 G.contMDiff_incl_seam₁, P₁.extDeriv_eq_zero α,
        pullback_zero]
      rfl
    · rw [← extDeriv_pullback hμ P₂.smooth_incl,
        extDeriv_congr_of_eventuallyEq (η' := (0 : (x : P₂.N) →
          TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ))
          (Filter.eventually_of_mem
            ((P₂.isClopen_aPart.diff G.seam₂_spec.2.2.2.1).isOpen.mem_nhds ⟨hz, hzs⟩)
            fun x hx => hμA x hx.1 hx.2)]
      exact extDeriv_zero_apply _
  refine ⟨μ, ⟨⟨_, hdμ⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hμ)⟩, hμ, hμA, hμs, rfl,
    fun c hc => ((P₂.periodEquivA_eq _ ?_).symm)⟩
  intro a ha
  obtain ⟨v, hv, hav⟩ := G.exists_seamBoundary ha
  have hvs := (relCycles_le_smoothIn hv).1
  obtain ⟨has, -⟩ := mem_relCycles.1 ha
  rw [G.evalChain_connecting ha hv hav, hc,
    P₁.hasPeriods_periodEquivA α _ (G.push_seamMap₁_mem hv),
    schainIntegral_push G.contMDiff_incl_seam₁ _ hvs,
    schainIntegral_extDeriv (P := fun _ _ => ⊤) isOpen_univ
      (fun x _ => ⟨hμ.contDiffWithinAt x, trivial⟩) has.1 has.2,
    show sbdry P₂.M q a = push G.seamMap₂ q v + (sbdry P₂.M q a - push G.seamMap₂ q v) by abel,
    map_add, schainIntegral_push G.contMDiff_incl_seam₂ _ hvs, hμs,
    schainIntegral_congr hav.2 (θ := 0) hμ0, schainIntegral_zero, add_zero]

end BoundaryGluing

end BVBFV
