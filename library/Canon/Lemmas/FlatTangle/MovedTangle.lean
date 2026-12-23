/-
Flat tangles moved by maps of the plane.
-/
import Canon.Lemmas.FlatTangle.SameEnds

/-!
# Flat tangles moved by maps of the plane

A smooth injective map of the plane with injective derivative, which fixes the points near the two
boundary lines, moves a flat tangle to a flat tangle.  Such a map is shrunk to the identity when it
moves points by a bounded amount only, so the two flat tangles lie in one connected component of the
space of flat tangles.  Hence two flat tangles without circles lie in one connected component
exactly when they join the same marked points.

## Main definitions

* `FlatTangle.shrink f l`: the map `f`, shrunk by the factor `l` towards the middle of the strip.
* `FlatTangleEmbedding.move p hf`: the flat tangle `p`, moved by `f`.

## Main results

* `FlatTangle.mem_connectedComponent_of_joins`: flat tangles without circles that join the same
  marked points lie in one connected component.
-/

open Set Filter Topology
open scoped ContDiff

namespace FlatTangle

/-- A smooth injective map of the plane with injective derivative, which fixes the points near the
boundary lines of the strip. -/
structure IsStripMap (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The map is injective. -/
  injective : Function.Injective f
  /-- The derivative is injective at every point. -/
  fderiv_injective : ∀ x, Function.Injective (fderiv ℝ f x)
  /-- The points near the boundary lines and beyond them are fixed. -/
  exists_apply_eq : ∃ δ > 0, ∀ x : ℝ × ℝ, x.2 ≤ δ ∨ 1 - δ ≤ x.2 → f x = x

namespace IsStripMap

variable {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f)
include hf

/-- The points outside the open strip are fixed. -/
theorem apply_eq {x : ℝ × ℝ} (hx : x.2 ∉ Ioo (0 : ℝ) 1) : f x = x := by
  obtain ⟨δ, hδ, h⟩ := hf.exists_apply_eq
  refine h x ?_
  by_contra h'
  rw [not_or, not_le, not_le] at h'
  exact hx ⟨hδ.trans h'.1, h'.2.trans_le (by linarith)⟩

/-- The open strip is mapped to itself. -/
theorem snd_mem {x : ℝ × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) : (f x).2 ∈ Ioo (0 : ℝ) 1 := by
  by_contra h
  rw [hf.injective (hf.apply_eq h)] at h
  exact h hx

/-- The closed strip is mapped to itself. -/
theorem snd_mem_Icc_iff {x : ℝ × ℝ} : (f x).2 ∈ Icc (0 : ℝ) 1 ↔ x.2 ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x.2 ∈ Ioo (0 : ℝ) 1
  · exact iff_of_true (Ioo_subset_Icc_self (hf.snd_mem hx)) (Ioo_subset_Icc_self hx)
  · rw [hf.apply_eq hx]

/-- A curve with nonvanishing velocity is mapped to one. -/
theorem deriv_ne_zero {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s : ℝ}
    (h : deriv (fun s => (γ s).1) s ≠ 0 ∨ deriv (fun s => (γ s).2) s ≠ 0) :
    deriv (fun s => (f (γ s)).1) s ≠ 0 ∨ deriv (fun s => (f (γ s)).2) s ≠ 0 := by
  have h₁ : HasDerivAt γ (deriv γ s) s := (hγ.differentiable (by simp) s).hasDerivAt
  have h₂ : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ s) (deriv γ s)) s :=
    ((hf.contDiff.differentiable (by simp) (γ s)).hasFDerivAt).comp_hasDerivAt s h₁
  have hfst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (h : HasDerivAt γ v s) : deriv (fun s => (γ s).1) s = v.1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).deriv
  have hsnd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (h : HasDerivAt γ v s) : deriv (fun s => (γ s).2) s = v.2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).deriv
  rw [hfst h₁, hsnd h₁] at h
  rw [hfst h₂, hsnd h₂]
  by_contra h'
  rw [not_or, not_not, not_not] at h'
  have h₃ : deriv γ s = 0 :=
    hf.fderiv_injective (γ s) ((Prod.ext h'.1 h'.2).trans (map_zero _).symm)
  rw [h₃] at h
  simp at h

end IsStripMap

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- A flat tangle, moved by a map of the plane. -/
def move {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f) : FlatTangleEmbedding m n where
  nA := p.nA
  nL := p.nL
  arc i s := f (p.arc i s)
  loop j s := f (p.loop j s)
  smooth_arc i := hf.contDiff.comp (p.smooth_arc i)
  smooth_loop j := hf.contDiff.comp (p.smooth_loop j)
  periodic j s := congrArg f (p.periodic j s)
  immersion_arc i s hs := hf.deriv_ne_zero (p.smooth_arc i) (p.immersion_arc i s hs)
  immersion_loop j s := hf.deriv_ne_zero (p.smooth_loop j) (p.immersion_loop j s)
  arc_inj i i' s hs s' hs' h := p.arc_inj i i' s hs s' hs' (hf.injective h)
  loop_inj j j' s s' h := p.loop_inj j j' s s' (hf.injective h)
  arc_ne_loop i j s hs s' h := p.arc_ne_loop i j s hs s' (hf.injective h)
  arc_mem i s hs := hf.snd_mem (p.arc_mem i s hs)
  loop_mem j s := hf.snd_mem (p.loop_mem j s)
  ends x := by
    have h {y : ℝ × ℝ} (hy : y ∈ markedPoints m n) : f y = y := hf.apply_eq fun h => by
      rcases snd_eq_of_mem_markedPoints hy with h₁ | h₁ <;> simp [h₁] at h
    simp only [h (p.arc_zero_mem _), h (p.arc_one_mem _)]
    exact p.ends x
  vertical i := by
    obtain ⟨δ, hδ, h⟩ := hf.exists_apply_eq
    obtain ⟨ε, hε, hv⟩ := p.vertical i
    have hend {x : ℝ × ℝ} (hx : x ∈ markedPoints m n) :
        ∀ᶠ y in 𝓝 x, y.2 ≤ δ ∨ 1 - δ ≤ y.2 := by
      rcases snd_eq_of_mem_markedPoints hx with h₁ | h₁
      · exact (continuous_snd.continuousAt.eventually_lt_const (h₁.trans_lt hδ)).mono
          fun y hy => Or.inl hy.le
      · exact (continuous_snd.continuousAt.eventually_const_lt
          ((sub_lt_self 1 hδ).trans_eq h₁.symm)).mono fun y hy => Or.inr hy.le
    have h₀ := (p.smooth_arc i).continuous.continuousAt.eventually (hend (p.arc_zero_mem i))
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (p.arc i (1 - s)).2 ≤ δ ∨ 1 - δ ≤ (p.arc i (1 - s)).2 := by
      have hc : ContinuousAt (fun s => p.arc i (1 - s)) 0 :=
        ((p.smooth_arc i).continuous.comp (continuous_const.sub continuous_id)).continuousAt
      refine hc.eventually (p := fun y : ℝ × ℝ => y.2 ≤ δ ∨ 1 - δ ≤ y.2) (hend ?_)
      show p.arc i (1 - 0) ∈ markedPoints m n
      rw [sub_zero]
      exact p.arc_one_mem i
    obtain ⟨ε', hε', h₂⟩ := Metric.eventually_nhds_iff.1 (h₀.and h₁)
    refine ⟨min ε (ε' / 2), lt_min hε (half_pos hε'), fun s hs => ?_⟩
    have hs' : dist s 0 < ε' := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_right _ _)]
    have h₃ : dist (0 : ℝ) 0 < ε' := by rwa [dist_self]
    have h₄ := (h₂ h₃).2
    rw [sub_zero] at h₄
    rw [h _ (h₂ hs').1, h _ (h₂ hs').2, h _ (h₂ h₃).1, h _ h₄]
    exact hv s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩

/-- The picture is moved. -/
theorem image_move {f : ℝ × ℝ → ℝ × ℝ} (hf : IsStripMap f) : (p.move hf).image = f '' p.image := by
  simp only [image, move, image_union, image_iUnion, image_image, ← range_comp]
  rfl

/-- A flat tangle is moved continuously. -/
theorem continuous_move {L : Type*} [TopologicalSpace L] {f : L → ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ l, IsStripMap (f l)) (hc : Continuous fun q : L × ℝ × ℝ => f q.1 q.2) :
    Continuous fun l => p.move (hf l) := by
  refine continuous_induced_rng.2 ?_
  have key {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) : Continuous fun l =>
      (⟨fun s : unitInterval => f l (γ s), (hf l).contDiff.continuous.comp
        (hγ.comp continuous_subtype_val)⟩ : C(unitInterval, ℝ × ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (hc.comp (continuous_fst.prodMk (hγ.comp (continuous_subtype_val.comp continuous_snd))))
  exact (continuous_sigmaMk (σ := fun k : ℕ × ℕ =>
    (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ)))
      (i := (p.nA, p.nL))).comp (Continuous.prodMk
        (continuous_pi fun i => key (p.smooth_arc i).continuous)
        (continuous_pi fun j => key (p.smooth_loop j).continuous))

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ} {f : ℝ × ℝ → ℝ × ℝ}

/-! ### Shrinking a map to the identity -/

/-- The map `f` of the plane, shrunk by the factor `l` towards the middle of the strip; for `l = 0`
this is the identity. -/
noncomputable def shrink (f : ℝ × ℝ → ℝ × ℝ) (l : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  x + l • (f ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2))) - ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2))))

/-- The last stage is the identity. -/
@[simp] theorem shrink_zero : shrink f 0 = id :=
  funext fun x => by simp [shrink]

/-- The first stage is the given map. -/
@[simp] theorem shrink_one : shrink f 1 = f :=
  funext fun x => by simp [shrink]

/-- For positive factors the map is conjugate to the given one. -/
theorem shrink_of_ne_zero {l : ℝ} (hl : l ≠ 0) (x : ℝ × ℝ) :
    shrink f l x = (0, 1 / 2) + l • (f ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2))) - (0, 1 / 2)) := by
  rw [shrink, sub_add_eq_sub_sub, smul_sub l (f _ - _), smul_inv_smul₀ hl]
  abel

/-- A map that moves points by a bounded amount is shrunk continuously. -/
theorem continuous_shrink (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x - x‖ ≤ C) :
    Continuous fun q : ℝ × ℝ × ℝ => shrink f q.1 q.2 := by
  refine continuous_snd.add (continuous_iff_continuousAt.2 fun q => ?_)
  rcases eq_or_ne q.1 0 with h | h
  · have h₁ : Tendsto (fun q' : ℝ × ℝ × ℝ => ‖q'.1‖ * C) (𝓝 q) (𝓝 0) := by
      have h₂ : Continuous fun q' : ℝ × ℝ × ℝ => ‖q'.1‖ * C := by fun_prop
      simpa [h] using h₂.tendsto q
    have h₂ := squeeze_zero_norm (fun q' : ℝ × ℝ × ℝ => (norm_smul_le q'.1 _).trans
      (mul_le_mul_of_nonneg_left (hC ((0, 1 / 2) + q'.1⁻¹ • (q'.2 - (0, 1 / 2))))
        (norm_nonneg _))) h₁
    simpa [ContinuousAt, h] using h₂
  · have h₁ : ContinuousAt (fun q' : ℝ × ℝ × ℝ => (0, 1 / 2) + q'.1⁻¹ • (q'.2 - (0, 1 / 2))) q :=
      continuousAt_const.add
        ((continuousAt_fst.inv₀ h).smul (continuousAt_snd.sub continuousAt_const))
    exact continuousAt_fst.smul ((hf.continuousAt.comp h₁).sub h₁)

/-- The stages fix the points near the boundary lines. -/
theorem IsStripMap.shrink (hf : IsStripMap f) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsStripMap (shrink f l) := by
  rcases hl.1.eq_or_lt with rfl | hl₀
  · rw [shrink_zero]
    exact ⟨contDiff_id, Function.injective_id, fun x => by simp [Function.injective_id], 1, one_pos,
      fun _ _ => rfl⟩
  have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2)) : ℝ × ℝ) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)
  have heq := funext (shrink_of_ne_zero (f := f) hl₀.ne')
  refine ⟨contDiff_id.add (((hf.contDiff.comp hz).sub hz).const_smul l), fun x y h => ?_,
    fun x => ?_, ?_⟩
  · rw [heq] at h
    have h₁ := hf.injective
      (sub_left_injective (smul_right_injective _ hl₀.ne' (add_right_injective _ h)))
    exact sub_left_injective
      (smul_right_injective _ (inv_ne_zero hl₀.ne') (add_right_injective _ h₁))
  · have h₁ : HasFDerivAt (fun x : ℝ × ℝ => ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2)) : ℝ × ℝ))
        (l⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (((hasFDerivAt_id x).sub_const _).const_smul l⁻¹).const_add _
    have h₂ : HasFDerivAt (FlatTangle.shrink f l) (l • (fderiv ℝ f _ ∘L _)) x := heq ▸
      (((((hf.contDiff.differentiable (by simp) _).hasFDerivAt).comp x h₁).sub_const
        ((0, 1 / 2) : ℝ × ℝ)).const_smul l).const_add ((0, 1 / 2) : ℝ × ℝ)
    intro v w h
    rw [h₂.fderiv] at h
    refine hf.fderiv_injective ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2))) ?_
    simpa [smul_smul, hl₀.ne'] using h
  · obtain ⟨δ, hδ, h⟩ := hf.exists_apply_eq
    refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, fun x hx => ?_⟩
    have h₁ : 1 ≤ l⁻¹ := one_le_inv_iff₀.2 ⟨hl₀, hl.2⟩
    have h₂ := h ((0, 1 / 2) + l⁻¹ • (x - (0, 1 / 2))) (by
      show 1 / 2 + l⁻¹ * (x.2 - 1 / 2) ≤ δ ∨ 1 - δ ≤ 1 / 2 + l⁻¹ * (x.2 - 1 / 2)
      rcases hx with hx | hx
      · exact Or.inl (by nlinarith [hx.trans (min_le_left _ _), hx.trans (min_le_right _ _)])
      · refine Or.inr ?_
        have h₃ := sub_le_comm.1 (show 1 - x.2 ≤ min δ (1 / 2) by linarith)
        nlinarith [min_le_left δ (1 / 2), min_le_right δ (1 / 2)])
    rw [FlatTangle.shrink, h₂, sub_self, smul_zero, add_zero]

/-- **A flat tangle is moved within its component** by a map of the plane that moves points by a
bounded amount. -/
theorem mem_connectedComponent_of_image (hf : IsStripMap f) {C : ℝ} (hC : ∀ x, ‖f x - x‖ ≤ C)
    {T T' : FlatTangle m n} (h : T'.carrier = f '' T.carrier) : T' ∈ connectedComponent T := by
  obtain ⟨p, hp⟩ := T.isFlatTangle
  let F (l : unitInterval) : FlatTangle m n := ⟨(p.move (hf.shrink l.2)).image, _, rfl⟩
  have hF : Continuous F := (continuous_coinduced_rng (f := fun p : FlatTangleEmbedding m n =>
    (⟨p.image, p, rfl⟩ : FlatTangle m n))).comp (p.continuous_move (fun l => hf.shrink l.2)
      ((continuous_shrink hf.contDiff.continuous hC).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have h₀ : F 0 = T := FlatTangle.ext <| by
    rw [← hp]
    exact (p.image_move _).trans (by simp)
  have h₁ : F 1 = T' := FlatTangle.ext <| by
    rw [h, ← hp]
    exact (p.image_move _).trans (by simp)
  exact (isPreconnected_range hF).subset_connectedComponent ⟨0, h₀⟩ ⟨1, h₁⟩

end FlatTangle

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- Two points, one of them marked, lie on one arc exactly when they lie in one component of the
picture. -/
theorem exists_mem_arc_iff {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n) :
    (∃ i, P ∈ p.arc i '' Icc 0 1 ∧ Q ∈ p.arc i '' Icc 0 1) ↔
      Q ∈ connectedComponentIn p.image P := by
  refine ⟨fun ⟨i, h₁, h₂⟩ => (isPreconnected_Icc.image _
    (p.smooth_arc i).continuous.continuousOn).subset_connectedComponentIn h₁
      (fun x hx => Or.inl (mem_iUnion_of_mem i hx)) h₂, fun h => ?_⟩
  obtain ⟨i, h₁ | h₁⟩ := (p.ends P).1 hP
  · have h₂ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact ⟨i, ⟨0, h₂, h₁⟩, p.connectedComponentIn_image_arc_subset i h₂ (h₁ ▸ h)⟩
  · have h₂ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    exact ⟨i, ⟨1, h₂, h₁⟩, p.connectedComponentIn_image_arc_subset i h₂ (h₁ ▸ h)⟩

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- **Flat tangles without circles that join the same marked points** lie in one connected component
of the space of flat tangles. -/
theorem mem_connectedComponent_of_joins {T T' : FlatTangle m n} (hT : HasNoCircles T.carrier)
    (hT' : HasNoCircles T'.carrier) (h : ∀ P ∈ markedPoints m n, ∀ Q ∈ markedPoints m n, P ≠ Q →
      (Q ∈ connectedComponentIn T'.carrier P ↔ Q ∈ connectedComponentIn T.carrier P)) :
    T' ∈ connectedComponent T := by
  obtain ⟨p, hp⟩ := T.isFlatTangle
  obtain ⟨q, hq⟩ := T'.isFlatTangle
  have hp' : p.arcs = T.carrier := by
    rw [FlatTangleEmbedding.arcs, ← p.sep_image_eq_iUnion_arc, hp]
    exact hT
  have hq' : q.arcs = T'.carrier := by
    rw [FlatTangleEmbedding.arcs, ← q.sep_image_eq_iUnion_arc, hq]
    exact hT'
  have hmem {p : FlatTangleEmbedding m n} {P : ℝ × ℝ} (hP : P ∈ markedPoints m n) : P ∈ p.image :=
    Or.inl ((p.mem_arcs_iff (snd_eq_of_mem_markedPoints hP)).2 hP)
  obtain ⟨φ, hφ, himage, r, s, t, hs, ht, hbox⟩ := p.exists_diffeo q fun P hP Q hQ => by
    rw [p.exists_mem_arc_iff hP, q.exists_mem_arc_iff hP]
    rcases eq_or_ne P Q with rfl | hPQ
    · exact iff_of_true (mem_connectedComponentIn (hmem hP)) (mem_connectedComponentIn (hmem hP))
    · rw [hp, hq]
      exact (h P hP Q hQ hPQ).symm
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hf : IsStripMap fun x => e.symm (φ (e x)) := by
    have h₁ : ContDiff ℝ ∞ fun x => e.symm (φ (e x)) := e.symm.contDiff.comp (hφ.1.comp e.contDiff)
    have h₂ : ContDiff ℝ ∞ fun x => e.symm (φ.symm (e x)) :=
      e.symm.contDiff.comp (hφ.2.1.comp e.contDiff)
    refine ⟨h₁, e.symm.injective.comp (φ.injective.comp e.injective), fun x => ?_,
      min s (1 - t), lt_min hs (sub_pos.2 ht), fun x hx => ?_⟩
    · have h₃ := ((h₂.differentiable (by simp) _).hasFDerivAt).comp x
        ((h₁.differentiable (by simp) x).hasFDerivAt)
      have h₄ : (fun x => e.symm (φ.symm (e x))) ∘ (fun x => e.symm (φ (e x))) = id :=
        funext fun x => by simp
      rw [h₄] at h₃
      exact Function.LeftInverse.injective fun v =>
        DFunLike.congr_fun (h₃.unique (hasFDerivAt_id x)) v
    · by_contra h₃
      have h₄ := hbox (e x) fun h₄ => h₃ (by rw [h₄, e.symm_apply_apply])
      have h₅ : s < x.2 ∧ x.2 < t := h₄.2
      rcases hx with hx | hx
      · linarith [min_le_left s (1 - t)]
      · linarith [min_le_right s (1 - t)]
  refine mem_connectedComponent_of_image hf (C := 2 * |r| + 1) (fun x => ?_) ?_
  · by_cases h₁ : φ (e x) = e x
    · rw [h₁, e.symm_apply_apply, sub_self, norm_zero]
      positivity
    obtain ⟨h₂, h₃, h₄⟩ := hbox _ h₁
    obtain ⟨h₅, h₆, h₇⟩ := hbox (φ (e x)) fun h₅ => h₁ (φ.injective h₅)
    have h₈ : |x.1| < r := h₂
    have h₉ : s < x.2 ∧ x.2 < t := ⟨h₃, h₄⟩
    refine norm_prod_le_iff.2 ⟨(norm_sub_le (φ (e x)).re x.1).trans ?_, ?_⟩
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [le_abs_self r]
    · show |(φ (e x)).im - x.2| ≤ 2 * |r| + 1
      exact abs_le.2 ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg r]⟩
  · have hIcc {p : FlatTangleEmbedding m n} {x : ℝ × ℝ} (hx : x ∈ p.arcs) :
        x.2 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact p.arc_snd_mem_Icc i hs
    have hthread {p : FlatTangleEmbedding m n} {x : ℝ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1) :
        e x ∈ thread p.arcs ↔ x ∈ p.arcs := mem_thread hx.1 hx.2
    rw [← hp', ← hq']
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨z, hz, h₁⟩ := himage.symm.subset ((hthread (hIcc hy)).2 hy)
      have h₂ : e.symm (φ (e (e.symm z))) = y := by rw [e.apply_symm_apply, h₁, e.symm_apply_apply]
      refine ⟨e.symm z, (hthread (hf.snd_mem_Icc_iff.1 ?_)).1 (by rwa [e.apply_symm_apply]), h₂⟩
      exact h₂ ▸ hIcc hy
    · rintro _ ⟨x, hx, rfl⟩
      refine (hthread (hf.snd_mem_Icc_iff.2 (hIcc hx))).1 ?_
      rw [e.apply_symm_apply]
      exact himage.subset ⟨e x, (hthread (hIcc hx)).2 hx, rfl⟩

end FlatTangle
