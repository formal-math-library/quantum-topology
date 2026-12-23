/-
Columns made vertical near the double.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ColumnCoords

/-!
# Straightened columns

A column which near the double is a graph over the level is moved, by a translation and a shear
depending on the level, to one which stands there over the insertion with its framings over one
direction; it still does not wind.

## Main definitions and results

* `DefectTQFT.FRS.straightenMap`: the move in coordinates.
* `DefectTQFT.FRS.IsColumnCoords.straighten`: the moved column.
-/

open CategoryTheory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The weight of the translation: the graph, cut off near the level of the side. -/
def straightenShift (κ : ℝ) (G : ℝ → ℝ) (above : Bool) (t : ℝ) : ℝ :=
  heightCutoff κ (2 * κ) (t - columnSide above) * G t

/-- The coefficient of the shear, cut off nearer the level of the side. -/
def straightenShear (κ : ℝ) (e : ℝ → ℝ) (above : Bool) (t : ℝ) : ℝ :=
  heightCutoff (κ / 4) (κ / 2) (t - columnSide above) * e t

/-- The translation along the segment and the shear, at each level. -/
def straightenMap (κ : ℝ) (G e : ℝ → ℝ) (above : Bool) (z : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((z.1.1 - columnSlot above * straightenShift κ G above z.2,
    z.1.2 - straightenShift κ G above z.2 + straightenShear κ e above z.2 *
      (z.1.1 - columnSlot above * straightenShift κ G above z.2)), z.2)

/-- The cut-offs between `0` and `1` do not grow away from the middle. -/
theorem heightCutoff_anti {a b x y : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : |x| ≤ |y|) :
    heightCutoff a b y ≤ heightCutoff a b x := by
  refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ (by nlinarith))
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x]

/-- Where a cut-off is `0` or `1` its derivative is `0`. -/
theorem deriv_heightCutoff_eq_zero {a b : ℝ} {x : ℝ}
    (h : heightCutoff a b x = 0 ∨ heightCutoff a b x = 1) : deriv (heightCutoff a b) x = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [h]
    exact Real.smoothTransition.nonneg _
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [h]
    exact Real.smoothTransition.le_one _

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  {h : X.carrier → ℝ} {K : Set X.carrier} {m : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
  {F : BulkFrame X b} {above : Bool} {f : ℝ → X.carrier × ℝ}
  {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {g τ : ℝ → ℝ}

/-- **A straightened column.** -/
theorem IsColumnCoords.straighten (hc : IsColumnCoords F Φ above f ν g τ)
    (hΦ : IsLevelCoord h K m Φ) {η κ aF : ℝ} {G e : ℝ → ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hG : ContDiff ℝ ∞ G) (he : ContDiff ℝ ∞ e)
    (hgraph : ∀ s ∈ Icc 0 η, g s = G (τ s) ∧
      derivWithin g (Icc 0 1) s = deriv G (τ s) * derivWithin τ (Icc 0 1) s ∧
      columnSide above * derivWithin τ (Icc 0 1) s < 0 ∧
      ∀ α β p : ℝ, ν s = levelDiff F Φ (columnPoint above (g s), τ s) ((α, β), p) →
        0 < columnSide above * (α - columnSlot above * (deriv G (τ s) * p)) ∧
        β - deriv G (τ s) * p + e (τ s) * (α - columnSlot above * (deriv G (τ s) * p)) =
          aF * (α - columnSlot above * (deriv G (τ s) * p)))
    (hκ : 0 < κ) (hzone : ∀ s ∈ Icc (0 : ℝ) 1, |τ s - columnSide above| ≤ 2 * κ → s ≤ η)
    {M : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, M ∘ levelChart F Φ =ᶠ[𝓝 (columnPoint above (g s), τ s)]
      levelChart F Φ ∘ straightenMap κ G e above) :
    ∃ g', IsColumnCoords F Φ above (fun s => M (f s))
        (fun s => (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (f s) (ν s) :
          EuclideanSpace ℝ (Fin 2) × ℝ)) g' τ ∧
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc 0 δ, g' s = 0 ∧ ∃ c : ℝ, 0 < columnSide above * c ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (f s) (ν s) :
          EuclideanSpace ℝ (Fin 2) × ℝ).1 = F.diff (0, 0) (c, aF * c) := by
  set σ := columnSide above
  set slot := columnSlot above
  have hσ : σ * σ = 1 := columnSide_mul_self above
  set ϑ : ℝ → ℝ := fun t => heightCutoff κ (2 * κ) (t - σ) with hϑdef
  have hϑs : ContDiff ℝ ∞ ϑ := (contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)
  have hϑd : ∀ {t}, ϑ t = 0 ∨ ϑ t = 1 → deriv ϑ t = 0 := fun {t} h => by
    rw [hϑdef, deriv_comp_sub_const (f := heightCutoff κ (2 * κ))]
    exact deriv_heightCutoff_eq_zero h
  set w : ℝ → ℝ := straightenShift κ G above
  set E : ℝ → ℝ := straightenShear κ e above
  have hws : ContDiff ℝ ∞ w := hϑs.mul hG
  have hEs : ContDiff ℝ ∞ E :=
    ((contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)).mul he
  have hwd : ∀ t, deriv w t = deriv ϑ t * G t + ϑ t * deriv G t := fun t =>
    deriv_fun_mul ((hϑs.differentiable (by simp)) t) ((hG.differentiable (by simp)) t)
  have hϑ1 : ∀ {t}, |t - σ| ≤ κ → ϑ t = 1 := fun {t} ht =>
    heightCutoff_of_abs_le hκ.le (by linarith) ht
  have hϑ0 : ∀ {t}, 2 * κ ≤ |t - σ| → ϑ t = 0 := fun {t} ht =>
    heightCutoff_of_le_abs hκ.le (by linarith) ht
  have hzone' : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → ϑ (τ s) ≠ 0 → s ∈ Icc 0 η := fun {s} hs hne =>
    ⟨hs.1, hzone s hs (le_of_lt (not_le.1 fun h => hne (hϑ0 h)))⟩
  set g' : ℝ → ℝ := fun s => g s * (1 - ϑ (τ s)) with hg'
  have hshift : ∀ s ∈ Icc (0 : ℝ) 1, g' s = g s - w (τ s) := fun s hs => by
    show g s * (1 - ϑ (τ s)) = g s - ϑ (τ s) * G (τ s)
    by_cases h : ϑ (τ s) = 0
    · rw [h]; ring
    · rw [(hgraph s (hzone' hs h)).1]; ring
  -- the shear is trivial off the vertical part
  have hEzero : ∀ {t}, κ / 2 < |t - σ| → E t = 0 ∧ deriv E t = 0 := fun {t} ht => by
    have hopen : IsOpen {y : ℝ | κ / 2 < |y - σ|} :=
      isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
    have he0 : E =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht] with y hy
      show heightCutoff (κ / 4) (κ / 2) (y - σ) * e y = 0
      rw [heightCutoff_of_le_abs (by positivity) (by linarith) hy.le, zero_mul]
    exact ⟨he0.self_of_nhds, by rw [he0.deriv_eq, deriv_const]⟩
  have hEg : ∀ s ∈ Icc (0 : ℝ) 1, g' s ≠ 0 → κ / 2 < |τ s - σ| := fun s _ hne => by
    by_contra hle
    exact hne (show g s * (1 - ϑ (τ s)) = 0 by
      rw [hϑ1 (by linarith [not_lt.1 hle]), sub_self, mul_zero])
  -- the points
  have hH : ∀ s ∈ Icc (0 : ℝ) 1, straightenMap κ G e above (columnPoint above (g s), τ s) =
      (columnPoint above (g' s), τ s) := fun s hs => by
    have h0 : E (τ s) * g' s = 0 := by
      by_cases h : g' s = 0
      · rw [h, mul_zero]
      · rw [(hEzero (hEg s hs h)).1, zero_mul]
    show ((slot * g s - slot * w (τ s), g s - w (τ s) + E (τ s) * (slot * g s - slot * w (τ s))),
      τ s) = ((slot * g' s, g' s), τ s)
    rw [← mul_sub, ← hshift s hs, show E (τ s) * (slot * g' s) = slot * (E (τ s) * g' s) by ring,
      h0, mul_zero, add_zero]
  have hg's : ContDiffOn ℝ ∞ g' (Icc 0 1) :=
    hc.place_smooth.mul (contDiffOn_const.sub (hϑs.comp_contDiffOn hc.level_smooth))
  have hϑI : ∀ t, 0 ≤ ϑ t ∧ ϑ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hg'm : ∀ s ∈ Icc (0 : ℝ) 1, g' s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := hc.mem_Icc hs
    obtain ⟨h3, h4⟩ := hϑI (τ s)
    exact ⟨mul_nonneg h1 (by linarith), mul_le_one₀ h2 (by linarith) (by linarith)⟩
  have hdomg : ∀ s ∈ Icc (0 : ℝ) 1, columnPoint above (g' s) ∈ F.dom := fun s hs =>
    F.rect_subset (columnPoint_mem above (hg'm s hs))
  -- the differential
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β p : ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (f s)
        (levelDiff F Φ (columnPoint above (g s), τ s) ((α, β), p)) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = levelDiff F Φ (columnPoint above (g' s), τ s)
        ((α - slot * (deriv w (τ s) * p),
          β - deriv w (τ s) * p + (E (τ s) * (α - slot * (deriv w (τ s) * p)) +
            deriv E (τ s) * p * (slot * g' s))), p) := fun s hs α β p => by
    set z : (ℝ × ℝ) × ℝ := (columnPoint above (g s), τ s) with hz
    have hsnd : HasFDerivAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) z :=
      hasFDerivAt_snd
    have hw₀ : HasDerivAt w (deriv w (τ s)) (Prod.snd z) :=
      ((hws.differentiable (by simp)) (τ s)).hasDerivAt
    have hE₀ : HasDerivAt E (deriv E (τ s)) (Prod.snd z) :=
      ((hEs.differentiable (by simp)) (τ s)).hasDerivAt
    have hw : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => w z.2)
        (deriv w (τ s) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) z := hw₀.comp_hasFDerivAt z hsnd
    have hE : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => E z.2)
        (deriv E (τ s) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) z := hE₀.comp_hasFDerivAt z hsnd
    have hd1 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1.1 - slot * w z.2) _ z :=
      (hasFDerivAt_fst.fst).sub (hw.const_mul slot)
    have hH' : HasFDerivAt (straightenMap κ G e above) _ z :=
      (hd1.prodMk (((hasFDerivAt_fst.snd).sub hw).add (hE.mul hd1))).prodMk hasFDerivAt_snd
    have hm := mfderiv_levelChart (F := F) (F' := F) (Φ := Φ) (Φ' := Φ) (z := z) (M := M)
      (M.mdifferentiable (by simp) _) hH' (hc.mem_dom hs)
      (by rw [hz, hH s hs]; exact hdomg s hs) (hM s hs) ((α, β), p)
    rw [hz, hH s hs, ← hc.eq s hs] at hm
    refine hm.trans (congrArg (levelDiff F Φ _) ?_)
    have h1 : slot * g s - slot * w (τ s) = slot * g' s := by rw [hshift s hs]; ring
    simp only [columnPoint, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show β - deriv w (τ s) * p + (E (τ s) * (α - slot * (deriv w (τ s) * p)) +
      (slot * g s - slot * w (τ s)) * (deriv E (τ s) * p)) = _
    rw [h1]
    ring
  have hcoord : ∀ s ∈ Icc (0 : ℝ) 1, ∃ α β p : ℝ,
      ν s = levelDiff F Φ (columnPoint above (g s), τ s) ((α, β), p) := fun s hs => by
    obtain ⟨⟨⟨α, β⟩, p⟩, hν⟩ := ((levelDiff F Φ
      (columnPoint above (g s), τ s)).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).1 (hΦ.injective_levelDiff
        (z := (columnPoint above (g s), τ s)) (hc.mem_dom hs)) (ν s)
    exact ⟨α, β, p, hν.symm⟩
  have hτ0 : τ 0 = σ := hc.level_zero
  have hmono' : MonotoneOn g' (Icc 0 1) := by
    have hanti : AntitoneOn (fun s => σ * τ s) (Icc 0 η) := by
      have hsub : Icc 0 η ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hη.2.le
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (continuousOn_const.mul (hc.level_smooth.continuousOn.mono hsub))
        (f' := fun s => σ * derivWithin τ (Icc 0 1) s) (fun s hs => ?_)
        fun s hs => ((hgraph s (interior_subset hs)).2.2.1).le
      exact ((((hc.level_smooth.differentiableOn (by simp)) s
        (hsub (interior_subset hs))).hasDerivWithinAt).mono
          (interior_subset.trans hsub)).const_mul σ
    intro s hs s' hs' hle
    have hg0 := hc.mem_Icc hs
    show g s * (1 - ϑ (τ s)) ≤ g s' * (1 - ϑ (τ s'))
    by_cases hϑ' : ϑ (τ s') = 0
    · rw [hϑ', sub_zero, mul_one]
      exact (mul_le_of_le_one_right hg0.1 (by linarith [(hϑI (τ s)).1])).trans (hc.mono hs hs' hle)
    have hsη' := hzone' hs' hϑ'
    have hsη : s ∈ Icc 0 η := ⟨hs.1, hle.trans hsη'.2⟩
    have hle1 : ∀ x ∈ Icc 0 η, |τ x - σ| = 1 - σ * τ x := fun x hx => by
      have h1 : σ * τ x ≤ σ * τ 0 := hanti (left_mem_Icc.2 hη.1.le) hx hx.1
      rw [hτ0, hσ] at h1
      calc |τ x - σ| = |σ| * |τ x - σ| := by rw [abs_columnSide above, _root_.one_mul]
        _ = |σ * τ x - 1| := by rw [← abs_mul, mul_sub, hσ]
        _ = 1 - σ * τ x := by rw [abs_of_nonpos (by linarith), neg_sub]
    have hϑle : ϑ (τ s') ≤ ϑ (τ s) := heightCutoff_anti hκ.le (by linarith) (by
      rw [hle1 s hsη, hle1 s' hsη']
      linarith [hanti hsη hsη' hle])
    exact mul_le_mul (hc.mono hs hs' hle) (by linarith) (by linarith [(hϑI (τ s)).2])
      (hc.mem_Icc hs').1
  have hframe : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ α β p : ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M (f s) (ν s) :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
          levelDiff F Φ (columnPoint above (g' s), τ s) ((α, β), p) →
      (g' s = 0 → 0 < σ * α) ∧
      (g' s ≠ 0 → 0 ≤ σ * (α - slot * β) ∧ (α = slot * β →
        0 < derivWithin g' (Icc 0 1) s * p - β * derivWithin τ (Icc 0 1) s)) := by
    intro s hs α' β' p' hν'
    have hsI := Ioo_subset_Icc_self hs
    obtain ⟨α, β, p, hν⟩ := hcoord s hsI
    rw [hν, hder s hsI] at hν'
    have hco := (hΦ.injective_levelDiff (z := (columnPoint above (g' s), τ s)) (hdomg s hsI)
      hν').symm
    simp only [Prod.ext_iff] at hco
    obtain ⟨⟨hα', hβ'⟩, hp'⟩ := hco
    obtain ⟨hz, hnz⟩ := hc.frame s hs α β p hν
    have hgd : derivWithin g (Icc 0 1) s = 0 → ϑ (τ s) ≠ 0 → deriv G (τ s) = 0 := fun h0 hϑ => by
      obtain ⟨-, hde, hq, -⟩ := hgraph s (hzone' hsI hϑ)
      rw [h0] at hde
      exact (mul_eq_zero.1 hde.symm).resolve_right fun h => by
        rw [h, mul_zero] at hq; exact lt_irrefl _ hq
    refine ⟨fun hg0 => ?_, fun hg0 => ?_⟩
    · rw [hα']
      rcases mul_eq_zero.1 (show g s * (1 - ϑ (τ s)) = 0 from hg0) with h | h
      · have hw0 : deriv w (τ s) = 0 := by
          by_cases hϑ : ϑ (τ s) = 0
          · rw [hwd, hϑ, hϑd (Or.inl hϑ)]; ring
          · have hmin : IsLocalMin g s := by
              refine eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun y hy => ?_
              show g s ≤ g y
              rw [h]
              exact (hc.mem_Icc (Ioo_subset_Icc_self hy)).1
            have hd0 : derivWithin g (Icc 0 1) s = 0 := by
              rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), hmin.deriv_eq_zero]
            rw [hwd, hgd hd0 hϑ, show G (τ s) = 0 from (hgraph s (hzone' hsI hϑ)).1.symm.trans h]
            ring
        rw [hw0, zero_mul, mul_zero, sub_zero]
        exact hz h
      · have hϑ1' : ϑ (τ s) = 1 := by linarith
        obtain ⟨-, -, -, hA⟩ := hgraph s (hzone' hsI (by rw [hϑ1']; exact one_ne_zero))
        rw [hwd, hϑ1', hϑd (Or.inr hϑ1'), zero_mul, zero_add, _root_.one_mul]
        exact (hA α β p hν).1
    · obtain ⟨hE0, hE0'⟩ := hEzero (hEg s hsI hg0)
      rw [hE0, hE0'] at hβ'
      have hgne : g s ≠ 0 := fun h => hg0 (by show g s * _ = 0; rw [h, zero_mul])
      obtain ⟨hside, hdet⟩ := hnz hgne
      have e1 : α' - slot * β' = α - slot * β := by rw [hα', hβ']; ring
      refine ⟨e1 ▸ hside, fun he' => ?_⟩
      have hαβ : α = slot * β := by linarith [e1, sub_eq_zero.2 he']
      have hd : derivWithin g' (Icc 0 1) s = derivWithin g (Icc 0 1) s * (1 - ϑ (τ s)) +
          g s * (-(deriv ϑ (τ s) * derivWithin τ (Icc 0 1) s)) := by
        have h1 := ((hc.place_smooth.differentiableOn (by simp)) s hsI).hasDerivWithinAt
        have h2 := ((hϑs.differentiable (by simp)) (τ s)).hasDerivAt.comp_hasDerivWithinAt s
          (((hc.level_smooth.differentiableOn (by simp)) s hsI).hasDerivWithinAt)
        exact (h1.mul (h2.const_sub 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one s hsI)
      have key : derivWithin g' (Icc 0 1) s * p' - β' * derivWithin τ (Icc 0 1) s =
          derivWithin g (Icc 0 1) s * p - β * derivWithin τ (Icc 0 1) s := by
        rw [hd, hp', hβ', hwd]
        by_cases hϑ : ϑ (τ s) = 0
        · rw [hϑ, hϑd (Or.inl hϑ)]; ring
        · obtain ⟨hgG, hde, -, -⟩ := hgraph s (hzone' hsI hϑ)
          rw [hde, hgG]
          ring
      rw [key]
      exact hdet hαβ
  refine ⟨g', ⟨hg's, hc.level_smooth, hmono', ?_, ?_, hτ0, fun s hs => ?_, hc.side, hframe⟩, ?_⟩
  · simp [hg', hc.zero]
  · show g 1 * (1 - ϑ (τ 1)) = 1
    have : ϑ (τ 1) = 0 := by
      by_contra h
      linarith [(hzone' (right_mem_Icc.2 zero_le_one) h).2, hη.2]
    rw [this, hc.one]
    ring
  · have h1 := (hM s hs).self_of_nhds
    simp only [Function.comp_apply] at h1
    show M (f s) = _
    rw [hc.eq s hs, h1, hH s hs]
  -- near the double
  obtain ⟨δ₀, hδ₀, hnear⟩ : ∃ δ₀ > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, s < δ₀ → |τ s - σ| < κ / 4 := by
    have hcont := hc.level_smooth.continuousOn 0 (left_mem_Icc.2 zero_le_one)
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨d, hd, h⟩ := hcont (κ / 4) (by positivity)
    refine ⟨d, hd, fun s hs hsd => ?_⟩
    have := h hs (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hsd)
    rwa [hτ0, Real.dist_eq] at this
  refine ⟨min (δ₀ / 2) η, ⟨lt_min (half_pos hδ₀) hη.1, (min_le_right _ _).trans_lt hη.2⟩,
    fun s hs => ?_⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((min_le_right _ _).trans hη.2.le)⟩
  have hsη : s ∈ Icc 0 η := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hτs := hnear s hsI (by linarith [hs.2.trans (min_le_left (δ₀ / 2) η)])
  have hϑ1' : ϑ (τ s) = 1 := hϑ1 (by linarith)
  have hg0 : g' s = 0 := by show g s * _ = 0; rw [hϑ1', sub_self, mul_zero]
  refine ⟨hg0, ?_⟩
  obtain ⟨α, β, p, hν⟩ := hcoord s hsI
  obtain ⟨-, -, -, hA⟩ := hgraph s hsη
  obtain ⟨hApos, hslope⟩ := hA α β p hν
  refine ⟨α - slot * (deriv G (τ s) * p), hApos, ?_⟩
  rw [hν, hder s hsI, hΦ.levelDiff_fst (hdomg s hsI), hg0]
  have hEe : E (τ s) = e (τ s) := by
    show heightCutoff (κ / 4) (κ / 2) (τ s - σ) * e (τ s) = _
    rw [heightCutoff_of_abs_le (by positivity) (by linarith) hτs.le, _root_.one_mul]
  rw [hEe, hwd, hϑ1', hϑd (Or.inr hϑ1'), ← hslope]
  simp [columnPoint]

end DefectTQFT.FRS

end
