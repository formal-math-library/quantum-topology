/-
Product coordinates along an annulus given by level sets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SmoothDiscChart
import Mathlib.Analysis.Complex.Circle

/-!
# The band of a level annulus

An annulus given in the interior as the part of the zero set of `G` where `H` is non-negative,
with `H` zero and an independent coordinate exactly on its rims, has product coordinates in which
`G` is linear and `H`, cut off at a positive height, depends on the point of the annulus alone.

## Main results

* `Canon.exists_annulusBand`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The set where a function has no critical point is a neighbourhood of its points in the
interior. -/
theorem eventually_mfderiv_ne_zero_of_subset_interior {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M)
    {G : M → ℝ} (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) {x : M} (hx : x ∈ O)
    (hd : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)) :
    ∀ᶠ y in 𝓝 x, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ) := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨e, he, hxe, heO, hc⟩ := exists_levelChart hO hG hx
    ⟨v, fun hb => absurd hb fun hb =>
      disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (hOi hx) hb, hv⟩
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  obtain ⟨hd, hsurj⟩ := exists_fderiv_chart he (f := G)
    (h := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) hy (hOi (heO hy))
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt (by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      simp [hc z hz])
  obtain ⟨w, hw⟩ := hsurj (EuclideanSpace.single 2 1)
  refine ⟨w, fun h => one_ne_zero (α := ℝ) ?_⟩
  rw [← h, hd w, hw, ContinuousLinearMap.fderiv]
  simp

/-- **The band of a level annulus.** -/
theorem exists_annulusBand [T2Space M] [SigmaCompactSpace M] {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) {G H : M → ℝ}
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    {φ : Circle × I → M} (hφ : Continuous φ) (hinj : Injective φ)
    (hrange : range φ = {x | x ∈ O ∧ G x = 0 ∧ 0 ≤ H x})
    (hdG : ∀ x ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hpair : ∀ x ∈ range φ, H x = 0 → x ∈ pairDomain O G H) :
    ∃ (ε δ : ℝ) (X : Set M) (d : Circle × I × Ioo (-1 : ℝ) 1 → M), 0 < ε ∧ 0 < δ ∧ IsOpen X ∧
      X ⊆ O ∧ (∀ y ∈ X, y ∈ pairDomain O G H ∨ δ < H y) ∧
      (∀ y ∈ X, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      IsEmbedding d ∧ range d = {y | y ∈ X ∧ |G y| < ε ∧ 0 ≤ H y} ∧
      (∀ p, G (d p) = ε * (p.2.2 : ℝ) ∧ min (H (d p)) δ = min (H (φ (p.1, p.2.1))) δ) ∧
      ∀ a : Circle × I, d (a.1, a.2, ⟨0, by norm_num⟩) = φ a := by
  classical
  set T : Set M := {y | y ∈ O ∧ G y = 0}
  have hD : IsCompact (range φ) := isCompact_range hφ
  have hmem : ∀ a, φ a ∈ O ∧ G (φ a) = 0 ∧ 0 ≤ H (φ a) := fun a => hrange.le ⟨a, rfl⟩
  obtain ⟨δ, X₀, Ψ, hδ, hX₀, hX₀O, hDX₀, hXA, hΨ, hΨp⟩ := exists_levelBand hO hOi hG hH hD
    (range_nonempty φ) (fun x hx => ⟨(hrange.le hx).1, (hrange.le hx).2.1⟩) hdG fun x hx =>
      (eq_or_lt_of_le (hrange.le hx).2.2).imp (fun h => hpair x hx h.symm) id
  let C : Set M := {y | ∃ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)}
  obtain ⟨R, hRd, hR, hDR⟩ : ∃ R : Set M, R ⊆ C ∧ IsOpen R ∧ range φ ⊆ R :=
    ⟨interior C, interior_subset, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2
      (eventually_mfderiv_ne_zero_of_subset_interior hO hOi hG (hrange.le hx).1 (hdG x hx))⟩
  set X := X₀ ∩ R
  have hX : IsOpen X := hX₀.inter hR
  have hΨX : IsOpenEmbedding fun y : X => Ψ y :=
    hΨ.comp (.of_comp (inclusion (inter_subset_left (s := X₀) (t := R)))
      hX₀.isOpenEmbedding_subtypeVal hX.isOpenEmbedding_subtypeVal)
  let φT : Circle × I → T := fun a => ⟨φ a, (hmem a).1, (hmem a).2.1⟩
  have hφT : IsClosedEmbedding φT :=
    (hφ.subtype_mk _).isClosedEmbedding fun a b h => hinj (congrArg Subtype.val h)
  have hfix : ∀ a, φ a ∈ X → Ψ (φ a) = (φT a, 0) := fun a ha => by
    obtain ⟨h1, h2, -⟩ := hΨp _ ha.1
    exact Prod.ext (Subtype.ext (h2 (hmem a).2.1)) (h1.trans (hmem a).2.1)
  obtain ⟨V, J, -, hJ, hDV, hJ0, hVJ⟩ := generalized_tube_lemma
    (isCompact_range hφT.continuous) (isCompact_singleton (x := (0 : ℝ))) hΨX.isOpen_range (by
      rintro ⟨_, t⟩ ⟨⟨a, rfl⟩, rfl : t = _⟩
      exact ⟨⟨φ a, hDX₀ ⟨a, rfl⟩, hDR ⟨a, rfl⟩⟩, hfix a ⟨hDX₀ ⟨a, rfl⟩, hDR ⟨a, rfl⟩⟩⟩)
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ _ (hJ0 rfl)
  let sc : Ioo (-1 : ℝ) 1 → ℝ := fun t => ε * t
  have hsc : IsEmbedding sc := ((Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal).isEmbedding
  have habs : ∀ t : Ioo (-1 : ℝ) 1, |ε * (t : ℝ)| < ε := fun t => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 t.2)
  have hlift : ∀ p : Circle × I × Ioo (-1 : ℝ) 1,
      (φT (p.1, p.2.1), sc p.2.2) ∈ range fun y : X => Ψ y := fun p =>
    hVJ ⟨hDV ⟨_, rfl⟩, hεJ (by simpa [sc] using habs p.2.2)⟩
  choose d hd using hlift
  have hde : IsEmbedding d := by
    refine hΨX.isEmbedding.of_comp_iff.1 ?_
    rw [show (fun y : X => Ψ y) ∘ d = Prod.map φT sc ∘ (Homeomorph.prodAssoc _ _ _).symm from
      funext hd]
    exact (hφT.isEmbedding.prodMap hsc).comp (Homeomorph.prodAssoc _ _ _).symm.isEmbedding
  have hval : ∀ p, G (d p) = ε * (p.2.2 : ℝ) ∧
      min (H (d p)) δ = min (H (φ (p.1, p.2.1))) δ := fun p => by
    obtain ⟨h1, -, h3⟩ := hΨp _ (d p).2.1
    rw [show Ψ (d p : M) = (φT (p.1, p.2.1), sc p.2.2) from hd p] at h1 h3
    exact ⟨h1.symm, h3.symm⟩
  refine ⟨ε, δ, X, fun p => (d p : M), hε, hδ, hX, fun y hy => hX₀O hy.1,
    fun y hy => hXA y hy.1, fun y hy => hRd hy.2, IsEmbedding.subtypeVal.comp hde, ?_, hval,
    fun a => ?_⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(d p).2, (hval p).1 ▸ habs _, ?_⟩
      have h : 0 ≤ min (H (d p)) δ := (hval p).2 ▸ le_min (hmem _).2.2 hδ.le
      exact (le_min_iff.1 h).1
    · rintro ⟨hy, hGy, hHy⟩
      obtain ⟨h1, -, h3⟩ := hΨp y hy.1
      have hmin : 0 ≤ min (H (Ψ y).1) δ := h3 ▸ le_min hHy hδ.le
      obtain ⟨a, ha⟩ := hrange.ge (show ((Ψ y).1 : M) ∈ {x | x ∈ O ∧ G x = 0 ∧ 0 ≤ H x} from
        ⟨(Ψ y).1.2.1, (Ψ y).1.2.2, (le_min_iff.1 hmin).1⟩)
      refine ⟨(a.1, a.2, ⟨G y / ε, abs_lt.1 (by rwa [abs_div, abs_of_pos hε, div_lt_one hε])⟩), ?_⟩
      refine congrArg Subtype.val (hΨX.injective (a₂ := ⟨y, hy⟩) ((hd _).trans ?_))
      refine Prod.ext (Subtype.ext ha) ?_
      show ε * (G y / ε) = (Ψ y).2
      rw [h1, mul_div_cancel₀ _ hε.ne']
  · refine congrArg Subtype.val (hΨX.injective (a₂ := ⟨φ a, hDX₀ ⟨a, rfl⟩, hDR ⟨a, rfl⟩⟩)
      ((hd _).trans ((hfix a ⟨hDX₀ ⟨a, rfl⟩, hDR ⟨a, rfl⟩⟩).trans ?_).symm))
    exact Prod.ext rfl (mul_zero ε).symm

end Canon

end
