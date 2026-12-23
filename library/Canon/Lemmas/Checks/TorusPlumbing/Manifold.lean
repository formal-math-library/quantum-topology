/-
The plumbing of two trivial disc bundles over the torus.
-/
import Canon.Lemmas.Checks.TorusPlumbing.Superlevel
import Canon.Lemmas.TopManifold.Plumbing

/-!
# The plumbing of `T² × D²` and `D² × T²`

Let `a` and `b` be the real parts of the coordinates of a point of the torus.  In `T² × T²` the
points with `0 ≤ min a b` in the first factor or in the second form the union of `D² × T²` and
`T² × D²`, which meet in `D² × D²`: the plumbing of the two trivial disc bundles.  It is a compact
orientable 4-manifold.

## Main definitions

* `Checks.torusPlumbing`: the manifold, as a subset of `T² × T²`.

## Main results

* `Checks.TorusPlumbing.isTopologicalManifold`, `Checks.TorusPlumbing.boundary_eq`,
  `Checks.TorusPlumbing.nonempty_orientation`.
-/

open Set Metric Topology AlgebraicTopology TopManifold TopManifold.Plumbing
open scoped Manifold

noncomputable section

namespace Checks

namespace TorusPlumbing

/-- The larger of the heights of two points of the torus. -/
def height (x : Torus × Torus) : ℝ := max (torusHeight x.1) (torusHeight x.2)

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  (continuous_torusHeight.comp continuous_fst).max (continuous_torusHeight.comp continuous_snd)

end TorusPlumbing

/-- The plumbing of `T² × D²` and `D² × T²`: the points of `T² × T²` of non-negative height. -/
def torusPlumbing : Set (Torus × Torus) := {x | 0 ≤ TorusPlumbing.height x}

namespace TorusPlumbing

instance : CompactSpace torusPlumbing :=
  isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_height).isCompact

/-- The smaller of two tame values is tame. -/
theorem min_tame {a b a' b' c : ℝ} (ha : a < a' ∨ (a = a' ∧ c < |a|))
    (hb : b < b' ∨ (b = b' ∧ c < |b|)) :
    min a b < min a' b' ∨ (min a b = min a' b' ∧ c < |min a b|) := by
  rcases ha with ha | ⟨rfl, ha⟩ <;> rcases hb with hb | ⟨rfl, hb⟩
  · exact Or.inl (min_lt_min ha hb)
  · rcases lt_or_ge a b with h | h
    · exact Or.inl (by rw [min_eq_left h.le]; exact lt_min ha h)
    · exact Or.inr ⟨by rw [min_eq_right h, min_eq_right (h.trans ha.le)], by rwa [min_eq_right h]⟩
  · rcases lt_or_ge b a with h | h
    · exact Or.inl (by rw [min_eq_right h.le]; exact lt_min h hb)
    · exact Or.inr ⟨by rw [min_eq_left h, min_eq_left (h.trans hb.le)], by rwa [min_eq_left h]⟩
  · refine Or.inr ⟨rfl, ?_⟩
    rcases min_choice a b with h | h <;> rwa [h]

/-- The larger of two tame values increases where it is small. -/
theorem max_lt_of_tame {a b a' b' c : ℝ} (ha : a < a' ∨ (a = a' ∧ c < |a|))
    (hb : b < b' ∨ (b = b' ∧ c < |b|)) (h : |max a b| < c) : max a b < max a' b' := by
  simpa using max_min_lt ha ha hb (by simpa using h)

/-- Near every point of the torus a chart makes the height tame, along a vector which is not zero
at its zeros. -/
theorem exists_tame_torusHeight (t : Torus) :
    ∃ C : OpenPartialHomeomorph Torus (ℝ × ℝ), t ∈ C.source ∧
      ∃ v : ℝ × ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C t ∈ U ∧ U ⊆ C.target ∧ ∃ c > 0,
        Tame (fun q => torusHeight (C.symm q)) v U c ∧ (torusHeight t = 0 → v ≠ 0) := by
  obtain ⟨u, w⟩ := t
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨e₁, hθ, he₁⟩ := isLocalHomeomorph_circleExp θ
  obtain ⟨e₂, hψ, he₂⟩ := isLocalHomeomorph_circleExp ψ
  obtain ⟨va, Ua, hUa, hθU, ca, hca, hTa, hva⟩ := exists_tame_cos θ
  obtain ⟨vb, Ub, hUb, hψU, cb, hcb, hTb, hvb⟩ := exists_tame_cos ψ
  have hp : (θ, ψ) ∈ (e₁.prod e₂).source := ⟨hθ, hψ⟩
  have himg : (e₁.prod e₂) (θ, ψ) = (Circle.exp θ, Circle.exp ψ) :=
    Prod.ext (congrFun he₁ θ).symm (congrFun he₂ ψ).symm
  have hC : (e₁.prod e₂).symm (Circle.exp θ, Circle.exp ψ) = (θ, ψ) := by
    rw [← himg, (e₁.prod e₂).left_inv hp]
  have hh : ∀ q : ℝ × ℝ, torusHeight ((e₁.prod e₂) q) = min (Real.cos q.1) (Real.cos q.2) :=
    fun q => by
      show torusHeight (e₁ q.1, e₂ q.2) = _
      rw [torusHeight, ← he₁, ← he₂]
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  refine ⟨(e₁.prod e₂).symm, himg ▸ (e₁.prod e₂).map_source hp, (va, vb),
    (e₁.prod e₂).source ∩ Ua ×ˢ Ub, (e₁.prod e₂).open_source.inter (hUa.prod hUb),
    hC.symm ▸ ⟨hp, hθU, hψU⟩, inter_subset_left, min ca cb, lt_min hca hcb, ?_, ?_⟩
  · intro q hq t ht hqt
    simp only [OpenPartialHomeomorph.symm_symm, hh]
    exact min_tame (hTa.mono (min_le_left _ _) q.1 hq.2.1 t ht hqt.2.1)
      (hTb.mono (min_le_right _ _) q.2 hq.2.2 t ht hqt.2.2)
  · intro h0 hv
    rw [← himg, hh] at h0
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    rcases min_choice (Real.cos θ) (Real.cos ψ) with hm | hm
    · exact hva (hm.symm.trans h0) h1
    · exact hvb (hm.symm.trans h0) h2

/-- Every point has a chart in which the height increases along a vector, if it vanishes there. -/
theorem hasRisingChart (x : Torus × Torus) :
    Superlevel.HasRisingChart ((ℝ × ℝ) × (ℝ × ℝ)) height x := by
  obtain ⟨s, t⟩ := x
  obtain ⟨C, hs, v, U, hU, hsU, hUC, c, hc, hT, hv⟩ := exists_tame_torusHeight s
  obtain ⟨D, ht, w, V, hV, htV, hVD, d, hd, hR, hw⟩ := exists_tame_torusHeight t
  refine ⟨C.prod D, ⟨hs, ht⟩, fun h0 => ⟨(v, w), fun hvw => ?_,
    (C.prod D).target ∩ (fun q => |height ((C.prod D).symm q)|) ⁻¹' Iio (min c d) ∩ U ×ˢ V,
    ((continuous_height.comp_continuousOn (C.prod D).symm.continuousOn).abs.isOpen_inter_preimage
      (C.prod D).open_target isOpen_Iio).inter (hU.prod hV), ⟨⟨(C.prod D).map_source ⟨hs, ht⟩, ?_⟩,
      hsU, htV⟩, fun q hq => hq.1.1, fun q hq r hr hqr => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hvw
    rcases max_choice (torusHeight s) (torusHeight t) with hm | hm
    · exact hv (hm.symm.trans h0) h1
    · exact hw (hm.symm.trans h0) h2
  · show |height ((C.prod D).symm ((C.prod D) (s, t)))| < min c d
    rw [(C.prod D).left_inv (x := (s, t)) ⟨hs, ht⟩, h0, abs_zero]
    exact lt_min hc hd
  · exact max_lt_of_tame (hT.mono (min_le_left _ _) q.1 hq.2.1 r hr hqr.2.1)
      (hR.mono (min_le_right _ _) q.2 hq.2.2 r hr hqr.2.2) hq.1.2

/-- The coordinates are four. -/
theorem finrank_model : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = 4 := by simp

/-- It is a 4-manifold. -/
theorem isTopologicalManifold : IsTopologicalManifold 4 torusPlumbing :=
  Superlevel.isTopologicalManifold finrank_model continuous_height hasRisingChart

/-- Its boundary is the zero set of the height. -/
theorem boundary_eq : boundary 4 torusPlumbing = {x | height x.1 = 0} :=
  Superlevel.boundary_eq finrank_model continuous_height hasRisingChart

/-- It is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 4 torusPlumbing) := by
  obtain ⟨ν⟩ : Nonempty (ROrientation ℤ 4 (Torus × Torus)) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation
      (I := ((𝓡 1).prod (𝓡 1)).prod ((𝓡 1).prod (𝓡 1))) (M := Torus × Torus)).1
      ⟨(Surface.circleOrientation.prod Surface.circleOrientation).prod
        (Surface.circleOrientation.prod Surface.circleOrientation)⟩
    rwa [show Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 4 by simp] at h
  exact Superlevel.nonempty_orientation finrank_model continuous_height hasRisingChart ν

end TorusPlumbing

end Checks

end
