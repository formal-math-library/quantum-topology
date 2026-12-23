/-
Adapted Morse functions on the two pieces of a gluing give one on the gluing.
-/
import Canon.Lemmas.Bordism.CutMorse

/-!
# Gluing adapted Morse functions

Let the bordism `X` be a gluing of `W₁` and `W₂` (`BordismB.IsGluing`), and let `F₁` and `F₂` be
Morse functions adapted to the collars (`BordismB.IsMorseOn`), with values in `[a, c]` on `W₁` and
in `[c, b]` on `W₂`.  Near the seam `F₁` is `c - s` and `F₂` is `c + s` in the collar
coordinate `s`, so that the function of `X` which is `F₁` on `W₁` and `F₂` on `W₂` is `c + s`
along the bicollar of the seam: it is smooth and has no critical point there.

## Main results

* `BordismB.IsGluing.exists_isMorseOn`: the two functions glue to an adapted Morse function of
  `X` with values in `[a, b]`, whose critical points are those of `F₁` and of `F₂`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {M N P : ClosedOrientedManifold 1}

/-- A real function on the product of the line with a manifold which is, near a point, an
affine function `c + s` of the coordinate `s` of the line has no critical point there. -/
theorem not_isCriticalPoint_of_eventuallyEq_add_fst {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {g : ℝ × Y → ℝ} {c : ℝ} {q : ℝ × Y}
    (hg : g =ᶠ[𝓝 q] fun q' => c + q'.1) :
    ¬ Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod J) g q := by
  rintro ⟨-, h0⟩
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q' : ℝ × Y => c + q'.1) q
      ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ F)) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c + t) q.1
        (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id _).const_add c).hasMFDerivAt
    exact h3.comp q (hasMFDerivAt_fst (x := q))
  have h4 := (h2.congr_of_eventuallyEq hg).mfderiv
  rw [h0] at h4
  have h5 := DFunLike.congr_fun h4 ((1 : ℝ), (0 : F))
  have h7 : ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ F))
      ((1 : ℝ), (0 : F)) = 1 := by
    simp
  have h9 : (0 : ℝ) = 1 := by
    rw [← h7]
    exact Eq.trans rfl h5
  exact zero_ne_one h9

/-- **Gluing adapted Morse functions.**  Let `X` be a gluing of the bordisms `W₁` and `W₂`
along `j₁` and `j₂`, let `F₁` be an adapted Morse function of `W₁` with values in `[a, c]` and
`F₂` one of `W₂` with values in `[c, b]`.  Then the function `F` of `X` with `F ∘ j₁ = F₁` and
`F ∘ j₂ = F₂` is an adapted Morse function with values in `[a, b]`, and its critical points are
the images of the critical points of `F₁` and of `F₂`. -/
theorem IsGluing.exists_isMorseOn {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    {F₁ : W₁.carrier → ℝ} {F₂ : W₂.carrier → ℝ} {a c b : ℝ} (h₁ : IsMorseOn W₁ F₁ a c)
    (h₂ : IsMorseOn W₂ F₂ c b) :
    ∃ F : X.carrier → ℝ, IsMorseOn X F a b ∧ (∀ w, F (j₁ w) = F₁ w) ∧ (∀ w, F (j₂ w) = F₂ w) ∧
      criticalSet X F = j₁ '' criticalSet W₁ F₁ ∪ j₂ '' criticalSet W₂ F₂ := by
  classical
  obtain ⟨ε₁, hε₁, hout₁⟩ := h₁.outCollar
  obtain ⟨ε₂, hε₂, hin₂⟩ := h₂.inCollar
  have hac : a < c := h₁.lt
  have hcb : c < b := h₂.lt
  have hzero : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  -- the glued function
  obtain ⟨F, hFdef⟩ : ∃ F : X.carrier → ℝ, F = fun x =>
      if hx : x ∈ range j₁ then F₁ hx.choose
      else if hx' : x ∈ range j₂ then F₂ hx'.choose else 0 := ⟨_, rfl⟩
  have hF₁ : ∀ w, F (j₁ w) = F₁ w := fun w => by
    have hx : j₁ w ∈ range j₁ := mem_range_self w
    rw [hFdef]
    simp only [dif_pos hx]
    rw [h.injective_left hx.choose_spec]
  have hF₂ : ∀ w, F (j₂ w) = F₂ w := fun w => by
    by_cases hx : j₂ w ∈ range j₁
    · obtain ⟨w₁, hw₁⟩ := hx
      obtain ⟨y, rfl, rfl⟩ := (h.eq_iff w₁ w).1 hw₁
      rw [← hw₁, hF₁, h₁.apply_outCollar_of_eq_zero hzero, h₂.apply_inCollar_of_eq_zero hzero]
    · have hx' : j₂ w ∈ range j₂ := mem_range_self w
      rw [hFdef]
      simp only [dif_neg hx, dif_pos hx']
      rw [h.injective_right hx'.choose_spec]
  have hcomp₁ : F ∘ j₁ = F₁ := funext hF₁
  have hcomp₂B : F ∘ j₂ = F₂ := funext hF₂
  -- the function along the bicollar of the seam
  have hbi : ∀ p : ℝ × N.carrier, |p.1| < min ε₁ ε₂ →
      F (bicollar W₁ W₂ j₁ j₂ p) = c + p.1 := by
    intro p hp
    have hp' := abs_lt.1 hp
    unfold bicollar
    split_ifs with hs
    · have hcoord : (Manifold.halfLineMk (-p.1) : EuclideanHalfSpace 1).1 0 = -p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      rw [hF₁, hout₁ _ (by
        show (Manifold.halfLineMk (-p.1) : EuclideanHalfSpace 1).1 0 < ε₁
        rw [hcoord]
        linarith [min_le_left ε₁ ε₂])]
      show c - (Manifold.halfLineMk (-p.1) : EuclideanHalfSpace 1).1 0 = c + p.1
      rw [hcoord]
      ring
    · have hcoord : (Manifold.halfLineMk p.1 : EuclideanHalfSpace 1).1 0 = p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      rw [hF₂, hin₂ _ (by
        show (Manifold.halfLineMk p.1 : EuclideanHalfSpace 1).1 0 < ε₂
        rw [hcoord]
        linarith [min_le_right ε₁ ε₂])]
      show c + (Manifold.halfLineMk p.1 : EuclideanHalfSpace 1).1 0 = c + p.1
      rw [hcoord]
  have hbi_ev : ∀ y : N.carrier, F ∘ bicollar W₁ W₂ j₁ j₂ =ᶠ[𝓝 ((0 : ℝ), y)]
      fun q => c + q.1 := by
    intro y
    have hopen : IsOpen {q : ℝ × N.carrier | |q.1| < min ε₁ ε₂} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hmem : ((0 : ℝ), y) ∈ {q : ℝ × N.carrier | |q.1| < min ε₁ ε₂} := by
      show |(0 : ℝ)| < min ε₁ ε₂
      rw [abs_zero]
      exact lt_min hε₁ hε₂
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact hbi q hq
  -- the seam
  have hseam₁ : ∀ w, w ∈ W₁.outCollar '' {p | p.1.1 0 = 0} →
      ∃ y : N.carrier, j₁ w = bicollar W₁ W₂ j₁ j₂ ((0 : ℝ), y) := by
    rintro w ⟨q, hq, rfl⟩
    refine ⟨q.2, ?_⟩
    have hq' : q = (Manifold.halfLineMk 0, q.2) :=
      Prod.ext (by
        rw [← Manifold.halfLineMk_coord q.1, show Manifold.halfLineCoord q.1 = 0 from hq]) rfl
    unfold bicollar
    rw [if_pos le_rfl, neg_zero, ← hq']
  have hseam₂ : ∀ w, w ∈ W₂.inCollar '' {p | p.1.1 0 = 0} →
      ∃ y : N.carrier, j₂ w = bicollar W₁ W₂ j₁ j₂ ((0 : ℝ), y) := by
    rintro w ⟨q, hq, rfl⟩
    have hq' : q = (Manifold.halfLineMk 0, q.2) :=
      Prod.ext (by
        rw [← Manifold.halfLineMk_coord q.1, show Manifold.halfLineCoord q.1 = 0 from hq]) rfl
    obtain ⟨y, hy⟩ := hseam₁ (W₁.outCollar (Manifold.halfLineMk 0, q.2)) ⟨_, hzero, rfl⟩
    refine ⟨y, ?_⟩
    rw [← hy, hq']
    exact ((h.eq_iff _ _).2 ⟨q.2, rfl, rfl⟩).symm
  -- smoothness
  have hsm_seam : ∀ y : N.carrier,
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F (bicollar W₁ W₂ j₁ j₂ ((0 : ℝ), y)) := by
    intro y
    refine (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt_comp_iff.1 ?_
    have hsm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × N.carrier => c + q.1) ((0 : ℝ), y) :=
      (contMDiffAt_const (c := c)).add contMDiffAt_fst
    exact hsm.congr_of_eventuallyEq (hbi_ev y)
  have hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := by
      rw [h.range_union]
      exact mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, hy⟩ := hseam₁ w hw
        rw [hy]
        exact hsm_seam y
      · refine (h.isLocalDiffeomorphAt_left w hw).contMDiffAt_comp_iff.1 ?_
        rw [hcomp₁]
        exact h₁.contMDiff w
    · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, hy⟩ := hseam₂ w hw
        rw [hy]
        exact hsm_seam y
      · refine (h.isLocalDiffeomorphAt_right w hw).contMDiffAt_comp_iff.1 ?_
        rw [hcomp₂B]
        exact h₂.contMDiff w
  have hFd : ∀ x, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) F x := fun x =>
    (hsm x).mdifferentiableAt (by simp)
  -- no critical point on the seam
  have hnot_seam : ∀ y : N.carrier,
      ¬ Manifold.IsCriticalPoint (𝓡∂ 2) F (bicollar W₁ W₂ j₁ j₂ ((0 : ℝ), y)) := by
    intro y hy
    obtain ⟨hd, h0⟩ := hy
    have hφd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) (bicollar W₁ W₂ j₁ j₂)
        ((0 : ℝ), y) := (h.isLocalDiffeomorphAt_bicollar y).mdifferentiableAt (by simp)
    have h3 : Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 1)) (F ∘ bicollar W₁ W₂ j₁ j₂)
        ((0 : ℝ), y) := by
      refine ⟨hd.comp _ hφd, ?_⟩
      rw [mfderiv_comp _ hd hφd, h0]
      exact ContinuousLinearMap.zero_comp _
    exact not_isCriticalPoint_of_eventuallyEq_add_fst (hbi_ev y) h3
  -- critical points off the seam
  have hcrit₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      (Manifold.IsCriticalPoint (𝓡∂ 2) F (j₁ w) ↔ Manifold.IsCriticalPoint (𝓡∂ 2) F₁ w) := by
    intro w hw
    have h3 := Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (h.isLocalDiffeomorphAt_left w hw) (hFd _)
    rw [hcomp₁] at h3
    exact h3.symm
  have hcrit₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      (Manifold.IsCriticalPoint (𝓡∂ 2) F (j₂ w) ↔ Manifold.IsCriticalPoint (𝓡∂ 2) F₂ w) := by
    intro w hw
    have h3 := Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (h.isLocalDiffeomorphAt_right w hw) (hFd _)
    rw [hcomp₂B] at h3
    exact h3.symm
  -- the collars of the gluing
  obtain ⟨δ₁, hδ₁, hjin⟩ := h.exists_inCollar
  obtain ⟨δ₂, hδ₂, hjout⟩ := h.exists_outCollar
  obtain ⟨η₁, hη₁, hin₁⟩ := h₁.inCollar
  obtain ⟨η₂, hη₂, hout₂⟩ := h₂.outCollar
  have hXin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < min δ₁ η₁ →
      F (X.inCollar p) = a + p.1.1 0 := fun p hp => by
    rw [← hjin p (hp.trans_le (min_le_left _ _)), hF₁, hin₁ p (hp.trans_le (min_le_right _ _))]
  have hXout : ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < min δ₂ η₂ →
      F (X.outCollar p) = b - p.1.1 0 := fun p hp => by
    rw [← hjout p (hp.trans_le (min_le_left _ _)), hF₂,
      hout₂ p (hp.trans_le (min_le_right _ _))]
  -- values off the boundary
  have hIoo : ∀ x, x ∉ (𝓡∂ 2).boundary X.carrier → F x ∈ Ioo a b := by
    intro x hxb
    rw [X.boundary_eq] at hxb
    have hx : x ∈ range j₁ ∪ range j₂ := by
      rw [h.range_union]
      exact mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hF₁]
      refine ⟨lt_of_le_of_ne (h₁.apply_mem_Icc w).1 fun ha => hxb (Or.inl ?_),
        (h₁.apply_mem_Icc w).2.trans_lt hcb⟩
      obtain ⟨p, hp, rfl⟩ := h₁.mem_image_inCollar_of_apply_eq ha.symm
      exact ⟨p, hp, (hjin p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₁)).symm⟩
    · rw [hF₂]
      refine ⟨hac.trans_le (h₂.apply_mem_Icc w).1,
        lt_of_le_of_ne (h₂.apply_mem_Icc w).2 fun hb => hxb (Or.inr ?_)⟩
      obtain ⟨p, hp, rfl⟩ := h₂.mem_image_outCollar_of_apply_eq hb
      exact ⟨p, hp, (hjout p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₂)).symm⟩
  have hint : ∀ x, F x ∈ Ioo a b → (𝓡∂ 2).IsInteriorPoint x := by
    intro x hx
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · exact hi
    · have hb' : x ∈ (𝓡∂ 2).boundary X.carrier := hb
      rw [X.boundary_eq] at hb'
      rcases hb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have h5 := hXin p (by rw [show p.1.1 0 = 0 from hp]; exact lt_min hδ₁ hη₁)
        rw [show p.1.1 0 = 0 from hp, add_zero] at h5
        exact absurd h5 hx.1.ne'
      · have h5 := hXout p (by rw [show p.1.1 0 = 0 from hp]; exact lt_min hδ₂ hη₂)
        rw [show p.1.1 0 = 0 from hp, sub_zero] at h5
        exact absurd h5 hx.2.ne
  have hsub₁ : ∀ w, w ∉ (𝓡∂ 2).boundary W₁.carrier →
      w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w hw hmem =>
    hw (by rw [W₁.boundary_eq]; exact Or.inr hmem)
  have hsub₂ : ∀ w, w ∉ (𝓡∂ 2).boundary W₂.carrier →
      w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw hmem =>
    hw (by rw [W₂.boundary_eq]; exact Or.inl hmem)
  -- the critical points
  have hset : criticalSet X F = j₁ '' criticalSet W₁ F₁ ∪ j₂ '' criticalSet W₂ F₂ := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ range j₁ ∪ range j₂ := by
        rw [h.range_union]
        exact mem_univ x
      rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
        · obtain ⟨y, hy⟩ := hseam₁ w hw
          exact absurd (hy ▸ hx) (hnot_seam y)
        · exact Or.inl ⟨w, (hcrit₁ w hw).1 hx, rfl⟩
      · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
        · obtain ⟨y, hy⟩ := hseam₂ w hw
          exact absurd (hy ▸ hx) (hnot_seam y)
        · exact Or.inr ⟨w, (hcrit₂ w hw).1 hx, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (hcrit₁ w (hsub₁ w (h₁.not_mem_boundary_of_mem_criticalSet hw))).2 hw
      · exact (hcrit₂ w (hsub₂ w (h₂.not_mem_boundary_of_mem_criticalSet hw))).2 hw
  refine ⟨F, ⟨hsm, hac.trans hcb, ⟨min δ₁ η₁, lt_min hδ₁ hη₁, hXin⟩,
    ⟨min δ₂ η₂, lt_min hδ₂ hη₂, hXout⟩, hIoo, ?_⟩, hF₁, hF₂, hset⟩
  intro x hx
  have hx' : x ∈ criticalSet X F := hx
  rw [hset] at hx'
  rcases hx' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · have hwb : w ∉ (𝓡∂ 2).boundary W₁.carrier := h₁.not_mem_boundary_of_mem_criticalSet hw
    have hwi : (𝓡∂ 2).IsInteriorPoint w :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint w).resolve_right hwb
    have hval : F (j₁ w) ∈ Ioo a b := by
      rw [hF₁]
      exact ⟨(h₁.mem_Ioo w hwb).1, (h₁.mem_Ioo w hwb).2.trans hcb⟩
    have h3 := Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (h.isLocalDiffeomorphAt_left w (hsub₁ w hwb)) (Eventually.of_forall fun y => hsm y) hwi
      (hint _ hval)
    rw [hcomp₁] at h3
    exact h3.1 (h₁.nondegenerate w hw)
  · have hwb : w ∉ (𝓡∂ 2).boundary W₂.carrier := h₂.not_mem_boundary_of_mem_criticalSet hw
    have hwi : (𝓡∂ 2).IsInteriorPoint w :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint w).resolve_right hwb
    have hval : F (j₂ w) ∈ Ioo a b := by
      rw [hF₂]
      exact ⟨hac.trans (h₂.mem_Ioo w hwb).1, (h₂.mem_Ioo w hwb).2⟩
    have h3 := Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (h.isLocalDiffeomorphAt_right w (hsub₂ w hwb)) (Eventually.of_forall fun y => hsm y) hwi
      (hint _ hval)
    rw [hcomp₂B] at h3
    exact h3.1 (h₂.nondegenerate w hw)

end BordismB
