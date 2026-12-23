/-
Metrics of scalar curvature at least -6 and less volume on manifolds containing a filled core.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.CuspCore
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.EmbeddedCore
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.SlopeBridge
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeMetric
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.VolumePullback
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Filled cores lose volume

If a closed oriented smooth 3-manifold is homeomorphic to the filling of a cusped hyperbolic
manifold of finite volume, it has a metric of scalar curvature at least `-6` and less volume.
A closed irreducible one without incompressible tori that contains a neighbourhood
of a compact core either is such a filling, or is a Dehn filling of the outer side of one of the
tori of the core along it.

## Main results

* `Manifold3.CompressibleTorus.exists_neg_six_le_scal_volume_lt_of_homeomorph`
* `Manifold3.CompressibleTorus.nonempty_cusps_of_not_compactSpace`
* `Manifold3.CompressibleTorus.exists_outer_filling_or_volume_lt`
-/

noncomputable section

open Bundle Set Topology Function Riemannian
open Hyperbolic (CompleteStructure UpperHalfSpace)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace Manifold3.CompressibleTorus

/-- A metric pulled back by a diffeomorphism keeps the scalar curvature and the volume. -/
theorem exists_metric_scal_volume_of_diffeomorph {M N : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N]
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (G : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)) {c : ℝ}
    (hG : ∀ x, c ≤ Global.scal G x) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x, c ≤ Global.scal g x) ∧ Riemannian.volume g = Riemannian.volume G := by
  obtain ⟨g, hg⟩ := exists_metric_isIsometry G φ
  refine ⟨g, fun x => ?_, hg.volume_eq⟩
  exact (hG (φ x)).trans_eq (Global.scal_comp_eq (Φ := φ.toHomeomorph.toOpenPartialHomeomorph)
    φ.contMDiff.contMDiffOn (fun y _ v w => hg y v w) (mem_univ x)).symm

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [cs₀ : ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} [ChartedSpace E3 X]
  [IsManifold (𝓡 3) ∞ X]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- **A filled manifold loses volume.** A closed oriented manifold homeomorphic to the model of
filling data of a hyperbolic manifold of finite volume has a metric with `R ≥ -6` and less volume. -/
theorem exists_neg_six_le_scal_volume_lt_of_homeomorph
    (hor : Manifold.IsOrientableB (𝓡 3) M) {k : ℕ} [Nonempty (Fin k)]
    (D : S.FillingData (Fin k)) (e : M ≃ₜ D.Model)
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (hvol : Riemannian.volume gH < ⊤) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x, -6 ≤ Global.scal g x) ∧ Riemannian.volume g < Riemannian.volume gH := by
  obtain ⟨o⟩ := hor
  obtain ⟨N, _, csN, hmN, oN, Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  have : ConnectedSpace N :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  let oN' : Canon.ManifoldOrientation (𝓡 3) N := oN.toOther
  have key : ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x),
      (∀ x, -6 ≤ Global.scal g x) ∧ Riemannian.volume g < Riemannian.volume gH := by
    obtain ⟨cs, hm, G, hscal, hlt⟩ :=
      D.exists_neg_six_le_scal_volume_lt (e.symm.trans Φ.toHomeomorph.symm) hp hg hvol
    obtain ⟨o'⟩ := @Manifold.isOrientable_of_isOrientable N _ _ E3 _ _ _ E3 _ (𝓡 3)
      csN inferInstance E3 _ _ _ E3 _ (𝓡 3) cs inferInstance (by simp) rfl ⟨oN⟩
    obtain ⟨Ψ⟩ := @Canon.nonempty_diffeomorph_of_homeomorph N N _ _ _ _ csN hmN _ _ _ _ cs hm
      oN' o'.toOther (Homeomorph.refl N)
    obtain ⟨g, hgs, hgv⟩ := @exists_metric_scal_volume_of_diffeomorph N N _ _ _ csN hmN _ _ _ cs hm
      Ψ G _ hscal
    exact ⟨g, hgs, hgv ▸ hlt⟩
  obtain ⟨G, hscal, hlt⟩ := key
  obtain ⟨g, hgs, hgv⟩ := exists_metric_scal_volume_of_diffeomorph Φ.symm G hscal
  exact ⟨g, hgs, hgv ▸ hlt⟩

omit [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X] in
/-- A manifold that is not compact has a cusp outside each compact core. -/
theorem nonempty_cusps_of_not_compactSpace {k : ℕ} (D : S.FillingData (Fin k))
    (hC : IsCompact (D.core 2)) (hX : ¬ CompactSpace X) : Nonempty (Fin k) := by
  by_contra h
  refine hX ⟨?_⟩
  convert hC
  exact (eq_univ_of_forall fun x i => absurd ⟨i⟩ h).symm

/-- **An embedded core is outside a filled side or the manifold loses volume.** If no collared torus
of the closed irreducible manifold is injective on fundamental groups, then either the
manifold is a Dehn filling of a closed set which lies beyond one of the tori of height two, so
holds only that torus of the core, or it has a metric with `R ≥ -6` and less volume. -/
theorem exists_outer_filling_or_volume_lt (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {k : ℕ} [Nonempty (Fin k)] (D : S.FillingData (Fin k)) (hC : IsCompact (D.core 2))
    {U : Set X} (hU : IsOpen U) (hCU : D.core 2 ⊆ U) {Ψ : C(U, M)} (hΨ : IsOpenEmbedding Ψ)
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (hvol : Riemannian.volume gH < ⊤) :
    (∃ (i : Fin k) (V : Set M) (j : C(V, M)) (c : Circle → V) (δ : ℝ), IsClosed V ∧ 0 < δ ∧
      frontier V ⊆ Ψ '' (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 2})) ∧
      (∀ q : Circle × Circle × Ici (1 : ℝ), |(q.2.2 : ℝ) - 2| < δ →
        ∃ hq : (D.chart i).E q ∈ U, Ψ ⟨(D.chart i).E q, hq⟩ ∈ V ↔ 2 ≤ (q.2.2 : ℝ)) ∧
      (Ψ '' (Subtype.val ⁻¹' D.core 2)) ∩ V ⊆
        Ψ '' (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 2})) ∧
      Manifold3.IsDehnFillingVia j (fun _ : Unit => Subtype.val ⁻¹'
        (Ψ '' (Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 2}))))
        (fun _ => c)) ∨
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x, -6 ≤ Global.scal g x) ∧ Riemannian.volume g < Riemannian.volume gH := by
  obtain ⟨e, -, hCc, he, hside, hdis, hlev, hfr, -, -⟩ := exists_torus_bounded_core S D hC
  refine (exists_isDehnFillingVia_of_isOpenEmbedding hirr hnt hU hCU hC hCc he hside hdis hfr
    hΨ).imp ?_ ?_
  · rintro ⟨i, V, j, c, δ, hV, hδ, hVfr, hVs, hint, hfill⟩
    have hl := hlev i
    obtain ⟨δ', hδ', hnear⟩ : ∃ δ' > 0, ∀ q : Circle × Circle × Ici (1 : ℝ),
        |(q.2.2 : ℝ) - 2| < δ' → ∃ p, |p.2.2| < δ ∧ e i p = (D.chart i).E q := by
      have hO : IsOpen (e i '' {p | |p.2.2| < δ}) :=
        (he i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
      obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
        (isCompact_univ (X := Circle × Circle)) (isCompact_singleton (x := Hyperbolic.rayTwo))
        (hO.preimage ((D.chart i).isClosedEmbedding.continuous.comp
          (Homeomorph.prodAssoc Circle Circle (Ici (1 : ℝ))).continuous)) (by
          rintro ⟨⟨a, b⟩, t⟩ ⟨-, rfl : t = Hyperbolic.rayTwo⟩
          obtain ⟨q, hq⟩ := hl.ge ⟨(a, b, Hyperbolic.rayTwo), rfl, rfl⟩
          exact ⟨_, (by simpa using hδ : |((q.1, q.2, (0 : ℝ)) : Circle × Circle × ℝ).2.2| < δ), hq⟩)
      obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
      exact ⟨δ', hδ', fun q hq => huv (show ((q.1, q.2.1), q.2.2) ∈ u ×ˢ v from
        ⟨hu (mem_univ _), hsub (by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq])⟩)⟩
    rw [hl] at hVfr hint hfill
    refine ⟨i, V, j, c, δ', hV, hδ', hVfr, fun q hq => ?_, hint, hfill⟩
    obtain ⟨p, hp, hpq⟩ := hnear q hq
    obtain ⟨hm, hiff⟩ := hVs p hp
    refine ⟨hpq ▸ hm, ?_⟩
    simp only [← hpq]
    rw [hiff]
    have h1 : p.2.2 ≤ 0 ↔ (q.2.2 : ℝ) ≤ 2 := by rw [← hside i, hpq, D.apply_mem_core_iff]
    have h2 : p.2.2 = 0 ↔ (q.2.2 : ℝ) = 2 := by
      constructor
      · intro h0
        obtain ⟨q', hq', hqq⟩ := hl.subset ⟨(p.1, p.2.1), rfl⟩
        rwa [← (D.chart i).isClosedEmbedding.injective (hqq.trans
          ((congrArg (fun t : ℝ => e i (p.1, p.2.1, t)) h0.symm).trans hpq))]
      · intro h0
        obtain ⟨p', hp'⟩ := hl.ge ⟨q, h0, rfl⟩
        exact (congrArg (fun r : Circle × Circle × ℝ => r.2.2)
          ((he i).injective (hpq.trans hp'.symm)))
    constructor
    · intro h
      by_contra h'
      exact (not_le.1 h').ne (h2.1 (le_antisymm (h1.2 (not_le.1 h').le) h))
    · intro h
      by_contra h'
      exact (not_le.1 h').ne (h2.2 (le_antisymm (h1.1 (not_le.1 h').le) h))
  rintro ⟨j, c, -, hj⟩
  obtain ⟨D', -, ⟨h⟩⟩ := exists_fillingData_model_homeomorph D rfl _
    (fun i => congrArg _ (hlev i)) hj
  exact exists_neg_six_le_scal_volume_lt_of_homeomorph hor D' h hp hg hvol

end Manifold3.CompressibleTorus
