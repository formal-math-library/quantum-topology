/-
The symmetric products of the surfaces of a deformation of a complex structure.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedFamily
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.ProductFamily

/-!
# The symmetric products of a deformation

For a deformation `D` of a complex structure on a compact surface and a parameter `t₀`, the
symmetric products of `D.At t` for `t` near `t₀` are diffeomorphic to that of `D.At t₀` by maps
that are the identity of the points off a closed set inside a given neighbourhood of the tuples
with a repeated point.  The pullbacks of their complex structures vary smoothly, so these maps
satisfy the hypotheses of `FloerAnalysis.exists_nearlySymmetric_family`.

## Main results

* `FloerAnalysis.Beltrami.Deformation.identify`: the identity between two deformed surfaces.
* `FloerAnalysis.Beltrami.Deformation.exists_product_family`: the diffeomorphisms.
-/

noncomputable section

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis.Beltrami.Deformation

variable {S : Type} {S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (D : Deformation S S')

/-- The identity between the surfaces at two parameters, a diffeomorphism of real surfaces. -/
def identify (t t' : ℝ) : D.At t ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.At t' :=
  (D.toBase t).trans (D.toBase t').symm

theorem toBase_identify (t t' : ℝ) (p : D.At t) : D.toBase t' (D.identify t t' p) = D.toBase t p :=
  rfl

/-- A smooth function with values in an interval around `t₀` that is the identity near `t₀`. -/
theorem exists_smooth_clamp (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (τ : ℝ → ℝ), 0 < ε ∧ ContDiff ℝ ∞ τ ∧ (∀ a, τ a ∈ Metric.ball t₀ δ) ∧
      ∀ a ∈ Metric.ball t₀ ε, τ a = a := by
  let χ : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨δ / 2, fun a => t₀ + χ a * (a - t₀), half_pos hδ,
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const)), fun a => ?_,
    fun a ha => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    by_cases ha : a ∈ Metric.ball t₀ δ
    · rw [Metric.mem_ball, Real.dist_eq] at ha
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt ha
    · rw [χ.zero_of_le_dist (not_lt.1 ha), zero_mul]
      exact hδ
  · beta_reduce
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ha), one_mul, add_sub_cancel]

variable [CompactSpace S] [Nonempty S] {d : ℕ}

/-- **The symmetric products of a deformation near a parameter.** -/
theorem exists_product_family (t₀ : ℝ) {V : Set (SymmetricProductSpace (D.At t₀) d)}
    (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → D.At t₀ | ¬ Injective p} ⊆ V) :
    ∃ (ε : ℝ) (τ : ℝ → ℝ) (W : Set (SymmetricProductSpace (D.At t₀) d))
      (Φ : ∀ a, SymmetricProductSpace (D.At t₀) d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
        SymmetricProductSpace (D.At (τ a)) d),
      0 < ε ∧ ContDiff ℝ ∞ τ ∧ (∀ a ∈ Metric.ball t₀ ε, τ a = a) ∧ IsClosed W ∧ W ⊆ V ∧
      (∀ a, ∀ p : Fin d → D.At t₀, SymmetricProductSpace.mk p ∉ W →
        Φ a (SymmetricProductSpace.mk p) =
          SymmetricProductSpace.mk fun k => D.identify t₀ (τ a) (p k)) ∧
      Continuous (fun q : ℝ × SymmetricProductSpace (D.At t₀) d =>
        SymmetricProductSpace.map (D.toBase (τ q.1)) (Φ q.1 q.2)) ∧
      (∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (D.toBase (τ a)) (Φ a x) =
        SymmetricProductSpace.map (D.toBase t₀) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))
        𝓘(ℝ, Fin d → ℂ) ∞ (fun q : ℝ × (Fin d → D.At t₀) => (Φ q.1).symm
          (SymmetricProductSpace.mk fun k => D.identify t₀ (τ q.1) (q.2 k))) ∧
      pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (D.At (τ t₀)) d)) =
        complexStructurePath (SymmetricProductSpace (D.At t₀) d) ∧
      ∀ x₀, ContDiffOn ℝ ∞
        (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients
          (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (D.At (τ b.1)) d)))
          x₀ b.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  classical
  obtain ⟨hX, hC⟩ :=
    SymFamily.IsComplexFamily.compactSpace_and_isCompact_repeated (S := D.At t₀) (d := d)
  obtain ⟨W₀, hW₀, hCW, hWV⟩ := normal_exists_closure_subset hC.isClosed hV fun x hx => by
    obtain ⟨p, rfl⟩ := mk_surjective x
    exact hdiag ⟨p, fun hp => hx (nodup_points_mk.2 hp), rfl⟩
  obtain ⟨s, T, U, φ, ht₀, hA, hφ⟩ := D.exists_isComplexFamily t₀
  set hA₀ := hA.comp_diffeomorph (D.toBase t₀) with hA₀def
  have hbased : ∀ t ∈ T, ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun p : D.At t => φ i t (D.toBase t p)) (D.toBase t ⁻¹' U i) := by
    intro t ht i
    obtain ⟨E, hE, hsub, hφi⟩ := hφ i
    have hmem : hE.slice t ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D.At t) :=
      IsManifold.subset_maximalAtlas ⟨E, hE, rfl⟩
    refine (((contMDiffOn_of_mem_maximalAtlas hmem).mdifferentiableOn (by simp)).mono ?_).congr
      fun p _ => ?_
    · exact fun p hp => hsub ⟨ht, hp⟩
    · rw [hφi]
      rfl
  have hb : hA₀.IsBasedAt t₀ := hbased t₀ ht₀
  obtain ⟨J, G, G', hG⟩ := hA₀.exists_isTrivialisation hb ht₀ hW₀ (d := d) fun x hx => hCW hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.isOpen_times t₀ hG.base_mem
  obtain ⟨ε, τ, hε, hτ, hτball, hτid⟩ := exists_smooth_clamp t₀ hδ
  have hτJ : ∀ a, τ a ∈ J := fun a => hball (hτball a)
  have hR : ∀ a, (hA₀.comp_diffeomorph (D.identify t₀ (τ a)).symm).IsBasedAt (τ a) :=
    fun a => hbased (τ a) (hG.times_subset (hτJ a))
  have hG'₀ : ∀ z, G' (t₀, z) = z := fun z => by
    conv_lhs => rw [← hG.apply_base z]
    exact hG.left_inv t₀ hG.base_mem z
  have hmap : ∀ (t : ℝ) (y : SymmetricProductSpace (D.At t₀) d),
      SymmetricProductSpace.map (D.toBase t) (SymmetricProductSpace.map (D.identify t₀ t) y) =
        SymmetricProductSpace.map (D.toBase t₀) y := fun t y => by
    rw [SymmetricProductSpace.map_map]
    rfl
  refine ⟨ε, τ, closure W₀, fun a => hG.toDiffeomorph (hτJ a) (hR a), hε, hτ, hτid,
    isClosed_closure, hWV,
    fun a p hp => hG.toDiffeomorph_mk (hτJ a) (hR a) fun h => hp (subset_closure h), ?_,
    fun a ha x => ?_, ?_, ?_, hG.contDiffOn_coefficients (fun a => D.identify t₀ (τ a)) hτ hτJ hR⟩
  · have hfun : (fun q : ℝ × SymmetricProductSpace (D.At t₀) d =>
        SymmetricProductSpace.map (D.toBase (τ q.1)) (hG.toDiffeomorph (hτJ q.1) (hR q.1) q.2)) =
        SymmetricProductSpace.map (D.toBase t₀) ∘ fun q : ℝ × SymmetricProductSpace (D.At t₀) d =>
          G' (τ q.1, q.2) := funext fun q => hmap _ _
    rw [hfun]
    refine (continuousOn_univ.1 ((continuousOn_map isOpen_univ
      (D.toBase t₀).continuous.continuousOn).mono fun y _ p _ => mem_univ p)).comp ?_
    exact continuous_iff_continuousAt.2 fun q =>
      (hG.continuousAt_inv (τ q.1, q.2) ⟨hτJ _, mem_univ _⟩).comp_of_eq
        ((hτ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt rfl
  · rw [SymFamily.IsComplexFamily.IsTrivialisation.toDiffeomorph_apply, hmap, ha, hG'₀]
  · refine (hG.contMDiff_comp_mk hτ hτJ).congr fun q => ?_
    show G (τ q.1, SymmetricProductSpace.map (D.identify t₀ (τ q.1)).symm
      (SymmetricProductSpace.mk fun k => D.identify t₀ (τ q.1) (q.2 k))) = _
    rw [SymmetricProductSpace.map_mk]
    refine congrArg (fun x => G (τ q.1, x)) (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
    exact (D.identify t₀ (τ q.1)).symm_apply_apply (q.2 k)
  · have key : ∀ (t : ℝ) (ht : t ∈ J)
        (hRt : (hA₀.comp_diffeomorph (D.identify t₀ t).symm).IsBasedAt t), t = t₀ →
        pullbackPath (hG.toDiffeomorph ht hRt)
            (complexStructurePath (SymmetricProductSpace (D.At t) d)) =
          complexStructurePath (SymmetricProductSpace (D.At t₀) d) := by
      rintro t ht hRt rfl
      exact hG.pullbackPath_toDiffeomorph_base hb hRt
    exact key _ (hτJ t₀) (hR t₀) (hτid t₀ (Metric.mem_ball_self hε))

end FloerAnalysis.Beltrami.Deformation
