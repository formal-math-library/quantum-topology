import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.PiecewiseLinear.PolygonImage

/-!
# Piecewise linear knots as piecewise linear embeddings of the circle

Purcell's Definition 0.1 takes for a knot a subset of the 3-sphere that is the image of the circle
under a piecewise linear embedding.  `Knot.IsPiecewiseLinearKnot` asks that the subset be a simple
closed polygon when it is read on the boundary of the cube.  The two agree.  The circle is `ℝ / ℤ`
with the piecewise linear structure of the interval `[0, 1]`.

## Main results

* `Checks.isPolygonal_iff_exists_embedding`: simple closed polygons of a normed space are the images
  of piecewise linear embeddings of the circle.
* `Checks.isPiecewiseLinearKnot_iff_exists_embedding`: the definition of the page.
-/

open Set Knot PiecewiseLinear

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset of a normed space is a simple closed polygon exactly when it is the image of the circle
`ℝ / ℤ` under a piecewise linear embedding: one that is given on the interval `[0, 1]` by finitely
many affine maps. -/
theorem isPolygonal_iff_exists_embedding {K : Set E} :
    IsPolygonal K ↔ ∃ f : AddCircle (1 : ℝ) → E, Topology.IsEmbedding f ∧
      IsAffineSelectionOn (fun t : ℝ => f t) (Icc 0 1) ∧ range f = K := by
  constructor
  · rintro ⟨n, v, hinj, rfl⟩
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hglue : ∀ i, polygonPath v (i, 1) = polygonPath v (i + 1, 0) := fun i => by
      simp [polygonPath]
    have hcont : ∀ i, ContinuousOn (fun s => polygonPath v (i, s)) (Icc 0 1) := fun i => by
      have : (fun s : ℝ => polygonPath v (i, s)) = fun s : ℝ => (1 - s) • v i + s • v (i + 1) := by
        funext s
        rw [polygonPath, AffineMap.lineMap_apply_module]
      rw [this]
      exact Continuous.continuousOn (by fun_prop)
    let γ : ℝ → E := fun u => chainCurve (polygonPath v) (((n + 1 : ℕ) : ℝ) * u)
    have hmaps : MapsTo (fun u : ℝ => ((n + 1 : ℕ) : ℝ) * u) (Icc 0 1)
        (Icc 0 ((n + 1 : ℕ) : ℝ)) := fun u hu =>
      ⟨mul_nonneg hN.le hu.1, by
        have := mul_le_mul_of_nonneg_left hu.2 hN.le
        rwa [mul_one] at this⟩
    have hγ : ContinuousOn γ (Icc 0 1) :=
      (continuousOn_chainCurve _ hcont hglue).comp (by fun_prop) hmaps
    have h01 : γ 0 = γ 1 := by
      simp only [γ, mul_zero, mul_one]
      exact chainCurve_zero_eq _
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let f : AddCircle (1 : ℝ) → E := AddCircle.liftIco 1 0 γ
    have hf : ∀ u ∈ Ico (0 : ℝ) 1, f (u : AddCircle (1 : ℝ)) = γ u := fun u hu =>
      AddCircle.liftIco_coe_apply (by rwa [zero_add])
    have hf1 : f ((1 : ℝ) : AddCircle (1 : ℝ)) = γ 1 := by
      have h0 := hf 0 ⟨le_rfl, one_pos⟩
      rw [AddCircle.coe_period, ← h01, ← h0]
      rfl
    have hfc : Continuous f := AddCircle.liftIco_zero_continuous h01 hγ
    have hfi : Function.Injective f := by
      intro x y hxy
      obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
      obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
      rw [hf a ha, hf b hb] at hxy
      have hmem : ∀ c ∈ Ico (0 : ℝ) 1,
          ((n + 1 : ℕ) : ℝ) * c ∈ Ico 0 ((n + 1 : ℕ) : ℝ) := fun c hc =>
        ⟨mul_nonneg hN.le hc.1, by
          have := mul_lt_mul_of_pos_left hc.2 hN
          rwa [mul_one] at this⟩
      rw [mul_left_cancel₀ hN.ne' (injOn_chainCurve _ hinj (hmem a ha) (hmem b hb) hxy)]
    refine ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, ?_⟩
    · classical
      refine ⟨Finset.univ.image fun i : Fin (n + 1) => (AffineMap.lineMap (v i) (v (i + 1))).comp
        (AffineMap.lineMap (-((i : ℕ) : ℝ)) (((n + 1 : ℕ) : ℝ) - (i : ℕ)) : ℝ →ᵃ[ℝ] ℝ),
        fun u hu => ?_⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1),
          ((n + 1 : ℕ) : ℝ) * u ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1) := by
        have hu' := hmaps hu
        rcases hu'.2.eq_or_lt with h | h
        · refine ⟨Fin.last n, ?_⟩
          simp only at h
          rw [h]
          simp
        · exact ⟨⟨⌊((n + 1 : ℕ) : ℝ) * u⌋₊, (Nat.floor_lt hu'.1).2 h⟩, Nat.floor_le hu'.1,
            (Nat.lt_floor_add_one _).le⟩
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have hfu : f (u : AddCircle (1 : ℝ)) = γ u := by
        rcases hu.2.eq_or_lt with h | h
        · rw [h, hf1]
        · exact hf u ⟨hu.1, h⟩
      show f (u : AddCircle (1 : ℝ)) = _
      rw [hfu]
      show chainCurve (polygonPath v) (((n + 1 : ℕ) : ℝ) * u) = _
      rw [chainCurve_eq_on_Icc _ hglue i hi, AffineMap.comp_apply, polygonPath]
      congr 1
      rw [AffineMap.lineMap_apply_ring']
      ring
    · rw [← image_chainCurve]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico y
        exact ⟨_, ⟨mul_nonneg hN.le ha.1, by
          have := mul_lt_mul_of_pos_left ha.2 hN
          rwa [mul_one] at this⟩, (hf a ha).symm⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨((t / ((n + 1 : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [hf _ ⟨div_nonneg ht.1 hN.le, (div_lt_one hN).2 ht.2⟩]
        show chainCurve _ _ = _
        rw [mul_div_cancel₀ _ hN.ne']
  · rintro ⟨f, hf, hA, rfl⟩
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hc : Continuous fun t : ℝ => f t := hf.continuous.comp (AddCircle.continuous_mk' 1)
    have himg : (fun t : ℝ => t) '' Icc ((![0, 1] : Fin 2 → ℝ) 0)
        ((![0, 1] : Fin 2 → ℝ) (Fin.last 1)) = Icc 0 1 := by simp
    obtain ⟨m, t, ht, h0, h1, haff⟩ := exists_subdivision_comp_affine_of_isAffineSelectionOn
      (n := 0) (![0, 1] : Fin 2 → ℝ) (by simp [Fin.strictMono_iff_lt_succ]) (fun t : ℝ => t)
      (fun i s _ => rfl) (f := fun t : ℝ => f t) hc.continuousOn (by rwa [himg])
    have h0' : t 0 = 0 := h0
    have h1' : t (Fin.last (m + 1)) = 1 := h1
    obtain ⟨hinj, hrange⟩ := closedPolygon_of_piecewise_affine t ht (fun u : ℝ => f u)
      (by
        rw [h0', h1', AddCircle.coe_period]
        rfl)
      (by
        rw [h0', h1']
        intro u hu w hw huw
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by rwa [zero_add])
          (by rwa [zero_add])).1 (hf.injective huw))
      haff (polygonPath fun j : Fin (m + 1) => f (t j.castSucc)) (fun _ _ => rfl)
    refine ⟨m, fun j => f (t j.castSucc), hinj, hrange.trans ?_⟩
    rw [h0', h1']
    refine subset_antisymm (fun x ⟨u, _, hu⟩ => ⟨u, hu⟩) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico y
    exact ⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩

/-- **The definition of the page.**  A subset of the 3-sphere is a piecewise linear knot exactly
when it is the image of the circle under a piecewise linear embedding into the 3-sphere. -/
theorem isPiecewiseLinearKnot_iff_exists_embedding
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsPiecewiseLinearKnot K ↔
      ∃ f : AddCircle (1 : ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Topology.IsEmbedding f ∧ IsAffineSelectionOn (fun t : ℝ => cubeProjection (f t)) (Icc 0 1) ∧
          range f = K := by
  have hc : Continuous cubeProjection := continuous_cubeNormalize_coe
  have hi : Function.Injective cubeProjection := injective_cubeNormalize_coe
  have he : Topology.IsEmbedding cubeProjection := (hc.isClosedEmbedding hi).isEmbedding
  rw [IsPiecewiseLinearKnot, isPolygonal_iff_exists_embedding]
  constructor
  · rintro ⟨g, hg, hA, hK⟩
    have hmem : ∀ x, ∃ y ∈ K, cubeProjection y = g x := fun x => hK.subset (mem_range_self x)
    choose f _ hf using hmem
    have hfg : cubeProjection ∘ f = g := funext hf
    have hfc : Continuous f := he.continuous_iff.2 (hfg ▸ hg.continuous)
    refine ⟨f, Topology.IsEmbedding.of_comp hfc hc (hfg ▸ hg), hA.congr fun t _ => hf t, ?_⟩
    refine hi.image_injective ?_
    rw [← range_comp, hfg, hK]
  · rintro ⟨f, hf, hA, rfl⟩
    exact ⟨cubeProjection ∘ f, he.comp hf, hA, range_comp _ _⟩

end Checks
