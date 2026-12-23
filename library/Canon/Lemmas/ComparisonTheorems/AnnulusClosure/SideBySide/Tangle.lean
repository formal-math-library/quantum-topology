/-
Two oriented tangles side by side.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wiring
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Two tangles side by side

A tangle with `m` strands and one with `n` strands are moved to the left and to the right part of a
wider rectangle by maps that change the first coordinate only. There they form a tangle with `m + n`
strands.

## Main results

* `ComparisonTheorems.AnnulusClosure.isSurfaceTangle_together`: two disjoint tangles form a tangle.
* `ComparisonTheorems.AnnulusClosure.IsParting.exists_tangle`: two tangles side by side.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open scoped ContDiff

/-- The map of three-space that takes the first coordinate `a` to `h a` and keeps the others. -/
def slide (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[h (p 0), p 1, p 2]

variable {h : ℝ → ℝ}

/-- A slide along a smooth function is smooth. -/
theorem contDiff_slide (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (slide h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The differential of a slide. -/
theorem fderiv_slide (hh : ContDiff ℝ ∞ h) (p u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (slide h) p u = !₂[deriv h (p 0) * u 0, u 1, u 2] := by
  have hd := ((contDiff_slide hh).differentiable (by simp) p).hasFDerivAt
  have key : ∀ i, fderiv ℝ (slide h) p u i = fderiv ℝ (fun q => slide h q i) p u := fun i =>
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd).fderiv u).symm
  ext i
  rw [key]
  have h0 := (hh.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  fin_cases i
  · exact DFunLike.congr_fun h0.fderiv u
  · exact DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.fderiv u
  · exact DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.fderiv u

/-- The framed curves `C` moved by the slide `h`. -/
def slid (h : ℝ → ℝ) (C : FramedCurves) : FramedCurves :=
  ⟨C.1, C.2.1, fun i => (fun t => slide h ((C.2.2.1 i).1 t),
      fun t => fderiv ℝ (slide h) ((C.2.2.1 i).1 t) ((C.2.2.1 i).2 t)),
    fun j => (fun t => slide h ((C.2.2.2 j).1 t),
      fun t => fderiv ℝ (slide h) ((C.2.2.2 j).1 t) ((C.2.2.2 j).2 t))⟩

/-- Two systems of framed curves together. -/
def together (C C' : FramedCurves) : FramedCurves :=
  ⟨C.1 + C'.1, C.2.1 + C'.2.1, Fin.append C.2.2.1 C'.2.2.1, Fin.append C.2.2.2 C'.2.2.2⟩

/-- The framed points of two systems together are those of the one and those of the other. -/
theorem points_together (C C' : FramedCurves) :
    (together C C').points = C.points ∪ C'.points := by
  ext q
  simp only [FramedCurves.points, together, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> induction i using Fin.addCases with
    | left i => exact .inl (by simp only [Fin.append_left] at hi; tauto)
    | right i => exact .inr (by simp only [Fin.append_right] at hi; tauto)
  · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | (⟨i, hi⟩ | ⟨i, hi⟩))
    · exact .inl ⟨Fin.castAdd _ i, by simpa only [Fin.append_left] using hi⟩
    · exact .inr ⟨Fin.castAdd _ i, by simpa only [Fin.append_left] using hi⟩
    · exact .inl ⟨Fin.natAdd _ i, by simpa only [Fin.append_right] using hi⟩
    · exact .inr ⟨Fin.natAdd _ i, by simpa only [Fin.append_right] using hi⟩

variable {F F' P P' Q Q' : Set ℂ} {C C' : FramedCurves}

/-- Every point of an arc carries framed points. -/
theorem exists_mem_points_arc (i : Fin C.1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ C.points, q.1 = (C.2.2.1 i).1 t :=
  ⟨_, .inl (mem_iUnion.2 ⟨i, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

/-- Every point of a closed curve carries framed points. -/
theorem exists_mem_points_circle (j : Fin C.2.1) (t : ℝ) :
    ∃ q ∈ C.points, q.1 = (C.2.2.2 j).1 t :=
  ⟨_, .inr (mem_iUnion.2 ⟨j, t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

/-- The values of `f` at two families put one after the other. -/
theorem range_comp_append {α β : Type*} {m n : ℕ} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    range (fun i => f (Fin.append a b i)) = range (fun i => f (a i)) ∪ range fun i => f (b i) := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, by simp only [Fin.append_left]⟩
    | right i => exact .inr ⟨i, by simp only [Fin.append_right]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd _ i, by simp only [Fin.append_left]⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd _ i, by simp only [Fin.append_right]⟩

/-- **Two disjoint tangles over a surface form a tangle.** -/
theorem isSurfaceTangle_together (hC : IsSurfaceTangle F P Q C) (hC' : IsSurfaceTangle F P' Q' C')
    (hd : ∀ q ∈ C.points, ∀ q' ∈ C'.points, q.1 ≠ q'.1) :
    IsSurfaceTangle F (P ∪ P') (Q ∪ Q') (together C C') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hC
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hC'
  have haa : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (C.2.2.1 i).1 t ≠ (C'.2.2.1 i').1 t' := fun i i' t ht t' ht' e => by
    obtain ⟨q, hq, h1⟩ := exists_mem_points_arc i ht
    obtain ⟨q', hq', h1'⟩ := exists_mem_points_arc i' ht'
    exact hd q hq q' hq' (by rw [h1, h1', e])
  have hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', (C.2.2.1 i).1 t ≠ (C'.2.2.2 j).1 t' :=
      fun i j t ht t' e => by
    obtain ⟨q, hq, h1⟩ := exists_mem_points_arc i ht
    obtain ⟨q', hq', h1'⟩ := exists_mem_points_circle j t'
    exact hd q hq q' hq' (by rw [h1, h1', e])
  have hca : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', (C'.2.2.1 i).1 t ≠ (C.2.2.2 j).1 t' :=
      fun i j t ht t' e => by
    obtain ⟨q, hq, h1⟩ := exists_mem_points_arc i ht
    obtain ⟨q', hq', h1'⟩ := exists_mem_points_circle j t'
    exact hd q' hq' q hq (by rw [h1, h1', e])
  have hcc : ∀ j j' t t', (C.2.2.2 j).1 t ≠ (C'.2.2.2 j').1 t' := fun j j' t t' e => by
    obtain ⟨q, hq, h1⟩ := exists_mem_points_circle j t
    obtain ⟨q', hq', h1'⟩ := exists_mem_points_circle j' t'
    exact hd q hq q' hq' (by rw [h1, h1', e])
  unfold together
  refine ⟨fun i => ?_, fun j => ?_, fun i i' => ?_, fun j j' => ?_, fun i j => ?_, fun i => ?_,
    fun j => ?_, ?_, ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using a1 i
    | right i => simpa only [Fin.append_right] using b1 i
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using a2 j
    | right j => simpa only [Fin.append_right] using b2 j
  · intro t ht t' ht' e
    induction i using Fin.addCases with
    | left i => induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left] at e
        exact (a3 i i' t ht t' ht' e).imp_left (congrArg _)
      | right i' =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e (haa i i' t ht t' ht')
    | right i => induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e.symm (haa i' i t' ht' t ht)
      | right i' =>
        simp only [Fin.append_right] at e
        exact (b3 i i' t ht t' ht' e).imp_left (congrArg _)
  · intro t ht t' ht' e
    induction j using Fin.addCases with
    | left j => induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at e
        exact (a4 j j' t ht t' ht' e).imp_left (congrArg _)
      | right j' =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e (hcc j j' t t')
    | right j => induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd e.symm (hcc j' j t' t)
      | right j' =>
        simp only [Fin.append_right] at e
        exact (b4 j j' t ht t' ht' e).imp_left (congrArg _)
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa only [Fin.append_left] using a5 i j
      | right j => simpa only [Fin.append_left, Fin.append_right] using hac i j
    | right i => induction j using Fin.addCases with
      | left j => simpa only [Fin.append_left, Fin.append_right] using hca i j
      | right j => simpa only [Fin.append_right] using b5 i j
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using a6 i
    | right i => simpa only [Fin.append_right] using b6 i
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using a7 j
    | right j => simpa only [Fin.append_right] using b7 j
  · rw [image_union, ← a8, ← b8]
    exact range_comp_append (fun c : (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → _) => c.1 0) _ _
  · rw [image_union, ← a9, ← b9]
    exact range_comp_append (fun c : (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → _) => c.1 1) _ _
  · induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using a10 i
    | right i => simpa only [Fin.append_right] using b10 i

/-- **A slide moves tangles to tangles.** -/
theorem isSurfaceTangle_slid (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (hC : IsSurfaceTangle F P Q C) (hm : MapsTo (slide h) (thickening F) (thickening F'))
    (hP : slide h '' (onPlane '' P) = onPlane '' P')
    (hQ : slide h '' (onPlane '' Q) = onPlane '' Q') : IsSurfaceTangle F' P' Q' (slid h C) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hC
  have hs := contDiff_slide hh
  have hi : Function.Injective (slide h) := fun p q e => by
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    ext i
    fin_cases i
    exacts [(strictMono_of_deriv_pos hd).injective e0, e1, e2]
  have hdi : ∀ p, Function.Injective (fderiv ℝ (slide h) p) := fun p =>
    (injective_iff_map_eq_zero _).2 fun u e => by
    rw [fderiv_slide hh] at e
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 e0).resolve_left (hd _).ne', e1, e2]
  have hf : ∀ {γ f : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun t => fderiv ℝ (slide h) (γ t) (f t) := fun hγ hf =>
    ((hs.fderiv_right le_rfl).comp hγ).clm_apply hf
  have hv : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ γ → ∀ t,
      deriv (fun t => slide h (γ t)) t = fderiv ℝ (slide h) (γ t) (deriv γ t) := fun hγ t =>
    ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  have hn : ∀ {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}, ContDiff ℝ ∞ γ →
      (deriv γ t ≠ 0 ∧ ∀ a : ℝ, f t ≠ a • deriv γ t) → deriv (fun t => slide h (γ t)) t ≠ 0 ∧
        ∀ a : ℝ, fderiv ℝ (slide h) (γ t) (f t) ≠ a • deriv (fun t => slide h (γ t)) t := by
    intro γ f t hγ ht
    rw [hv hγ]
    exact ⟨fun e => ht.1 (hdi _ (by rw [e, map_zero])),
      fun a e => ht.2 a (hdi _ (by rw [e, map_smul]))⟩
  have hV : ∀ p, fderiv ℝ (slide h) p vertical = vertical := fun p => by
    rw [fderiv_slide hh]
    ext i
    fin_cases i <;> simp [vertical]
  unfold slid
  refine ⟨fun i => ⟨hs.comp (a1 i).1, hf (a1 i).1 (a1 i).2.1, fun t ht => hn (a1 i).1
      ((a1 i).2.2 t ht)⟩, fun j => ⟨hs.comp (a2 j).1, hf (a2 j).1 (a2 j).2.1,
      fun t => congrArg (slide h) ((a2 j).2.2.1 t), fun t => ?_, fun t => hn (a2 j).1
        ((a2 j).2.2.2.2 t)⟩, fun i i' t ht t' ht' e => a3 i i' t ht t' ht' (hi e),
    fun j j' t ht t' ht' e => a4 j j' t ht t' ht' (hi e),
    fun i j t ht t' e => a5 i j t ht t' (hi e),
    fun i t ht => hm (a6 i t ht), fun j t => hm (a7 j t), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [(a2 j).2.2.1 t, (a2 j).2.2.2.1 t]
  · rw [← hP, ← a8, ← range_comp]
    rfl
  · rw [← hQ, ← a9, ← range_comp]
    rfl
  · exact (congrArg _ (a10 i).1).trans (hV _)
  · exact (congrArg _ (a10 i).2).trans (hV _)

/-- The framed points of a moved curve. -/
theorem framedPointsOn_slide (hh : ContDiff ℝ ∞ h) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (f : ℝ → EuclideanSpace ℝ (Fin 3)) (S : Set ℝ) :
    framedPointsOn (fun t => slide h (γ t)) (fun t => fderiv ℝ (slide h) (γ t) (f t)) S =
      pushPoints (slide h) '' framedPointsOn γ f S := by
  have hv : ∀ t, deriv (fun t => slide h (γ t)) t = fderiv ℝ (slide h) (γ t) (deriv γ t) :=
    fun t => (((contDiff_slide hh).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hv]⟩
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, hv]⟩

/-- The framed points of the moved tangle. -/
theorem points_slid (hh : ContDiff ℝ ∞ h) (hC : IsSurfaceTangle F P Q C) :
    (slid h C).points = pushPoints (slide h) '' C.points := by
  simp only [FramedCurves.points, image_union, image_iUnion]
  exact congrArg₂ _ (iUnion_congr fun i => framedPointsOn_slide hh (hC.1 i).1 _ _)
    (iUnion_congr fun j => framedPointsOn_slide hh (hC.2.1 j).1 _ _)

/-- The slides `h₁` and `h₂` bring a tangle with `m` strands and a further tangle side by side: they
keep the marked points, up to a shift by `m`, and part the tangles at `m + 1 / 2`. -/
structure IsParting (m : ℕ) (h₁ h₂ : ℝ → ℝ) : Prop where
  contDiff₁ : ContDiff ℝ ∞ h₁
  contDiff₂ : ContDiff ℝ ∞ h₂
  deriv₁ : ∀ t, 0 < deriv h₁ t
  deriv₂ : ∀ t, 0 < deriv h₂ t
  eq₁ : ∀ t ≤ (m : ℝ), h₁ t = t
  eq₂ : ∀ t, 1 ≤ t → h₂ t = m + t
  end₁ : h₁ (m + 1) = m + 1 / 2
  end₂ : h₂ 0 = m + 1 / 2

/-- Two such slides exist for every number of strands. -/
theorem exists_isParting (m : ℕ) : ∃ h₁ h₂, IsParting m h₁ h₂ := by
  have key : ∀ c : ℝ, ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ≤ c, h t = t) ∧
      h (c + 1) = c + 1 / 2 := fun c => by
    obtain ⟨h, h1, h2, h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue
      (f := fun t => t) (g := fun t => c + (t - c) / 2) contDiff_id (by fun_prop)
      (fun t => by simp) (fun t => by simp) (show c < c + 1 by linarith) (by linarith)
    exact ⟨h, h1, h2, h3, by rw [h4 _ le_rfl]; ring⟩
  obtain ⟨h₁, a1, a2, a3, a4⟩ := key m
  obtain ⟨g, b1, b2, b3, b4⟩ := key 0
  have hg : ∀ t, HasDerivAt (fun t => m + 1 - g (1 - t)) (deriv g (1 - t)) t := fun t => by
    have := ((b1.differentiable (by simp) (1 - t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)).const_sub ((m : ℝ) + 1)
    simpa using this
  refine ⟨h₁, fun t => m + 1 - g (1 - t), a1,
    contDiff_const.sub (b1.comp (contDiff_const.sub contDiff_id)), a2, fun t => ?_, a3,
    fun t ht => ?_, a4, ?_⟩
  · rw [(hg t).deriv]
    exact b2 _
  · rw [b3 _ (by linarith)]
    ring
  · rw [zero_add] at b4
    rw [sub_zero, b4]
    ring

namespace IsParting

variable {m n : ℕ} {h₁ h₂ : ℝ → ℝ} (hh : IsParting m h₁ h₂)
include hh

/-- The first slide keeps the first tangle to the left of `m + 1 / 2`. -/
theorem mem₁ {t : ℝ} (ht : t ∈ Ioo 0 ((m : ℝ) + 1)) : h₁ t ∈ Ioo 0 ((m : ℝ) + 1 / 2) := by
  have hs := strictMono_of_deriv_pos hh.deriv₁
  have h0 := hs ht.1
  rw [hh.eq₁ 0 m.cast_nonneg] at h0
  exact ⟨h0, hh.end₁ ▸ hs ht.2⟩

/-- The second slide takes the second tangle to the right of `m + 1 / 2`. -/
theorem mem₂ {t : ℝ} (ht : t ∈ Ioo 0 ((n : ℝ) + 1)) :
    h₂ t ∈ Ioo ((m : ℝ) + 1 / 2) (m + n + 1) := by
  have hs := strictMono_of_deriv_pos hh.deriv₂
  have h1 := hs ht.2
  rw [hh.eq₂ (n + 1) (by linarith [n.cast_nonneg (α := ℝ)]), ← add_assoc] at h1
  exact ⟨hh.end₂ ▸ hs ht.1, h1⟩

/-- **Two tangles side by side.** -/
theorem exists_tangle (T₁ : NTangle m) (T₂ : NTangle n) : ∃ T : NTangle (m + n),
    T.1.points = pushPoints (slide h₁) '' T₁.1.points ∪ pushPoints (slide h₂) '' T₂.1.points := by
  have e₁ : ∀ y : ℝ, slide h₁ '' (onPlane '' range fun j : Fin m => (⟨(j : ℝ) + 1, y⟩ : ℂ)) =
      onPlane '' range fun j : Fin m => (⟨(j : ℝ) + 1, y⟩ : ℂ) := fun y => by
    simp only [← range_comp]
    refine congrArg range (funext fun j => ?_)
    have : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2
    ext i
    fin_cases i <;> simp [slide, onPlane, hh.eq₁ _ this]
  have e₂ : ∀ y : ℝ, slide h₂ '' (onPlane '' range fun j : Fin n => (⟨(j : ℝ) + 1, y⟩ : ℂ)) =
      onPlane '' range fun j : Fin n => (⟨(m : ℝ) + j + 1, y⟩ : ℂ) := fun y => by
    simp only [← range_comp]
    refine congrArg range (funext fun j => ?_)
    have : (1 : ℝ) ≤ (j : ℕ) + 1 := by simp
    ext i
    fin_cases i <;> simp [slide, onPlane, hh.eq₂ _ this, add_assoc]
  have e : ∀ y : ℝ, (range fun j : Fin m => (⟨(j : ℝ) + 1, y⟩ : ℂ)) ∪
      (range fun j : Fin n => (⟨(m : ℝ) + j + 1, y⟩ : ℂ)) =
        range fun j : Fin (m + n) => (⟨(j : ℝ) + 1, y⟩ : ℂ) := fun y => by
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castAdd n j, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨Fin.natAdd m j, by simp⟩
    · rintro _ ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left j => exact .inl ⟨j, rfl⟩
      | right j => exact .inr ⟨j, by simp⟩
  have s₁ : IsSurfaceTangle (PlanarAlgebra.standardBox (m + n)) _ _ (slid h₁ T₁.1) :=
    isSurfaceTangle_slid hh.contDiff₁ hh.deriv₁ T₁.2 (fun p hp => by
      rw [mem_thickening_standardBox] at hp ⊢
      have := hh.mem₁ hp.1
      push_cast
      exact ⟨⟨this.1, this.2.trans (by linarith [n.cast_nonneg (α := ℝ)])⟩, hp.2⟩) (e₁ 1) (e₁ 0)
  have s₂ : IsSurfaceTangle (PlanarAlgebra.standardBox (m + n)) _ _ (slid h₂ T₂.1) :=
    isSurfaceTangle_slid hh.contDiff₂ hh.deriv₂ T₂.2 (fun p hp => by
      rw [mem_thickening_standardBox] at hp ⊢
      have := hh.mem₂ hp.1
      push_cast
      exact ⟨⟨lt_trans (by positivity) this.1, this.2⟩, hp.2⟩) (e₂ 1) (e₂ 0)
  have p₁ := points_slid hh.contDiff₁ T₁.2
  have p₂ := points_slid hh.contDiff₂ T₂.2
  refine ⟨⟨_, ?_⟩, (points_together _ _).trans (congrArg₂ _ p₁ p₂)⟩
  have h := isSurfaceTangle_together s₁ s₂ fun q hq q' hq' h => by
    rw [p₁] at hq
    rw [p₂] at hq'
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨q', hq', rfl⟩ := hq'
    have h0 : h₁ (q.1 0) = h₂ (q'.1 0) := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    linarith [(hh.mem₁ (mem_Ioo_of_mem_points hq)).2, (hh.mem₂ (mem_Ioo_of_mem_points hq')).1]
  rwa [e, e] at h

end IsParting

end ComparisonTheorems.AnnulusClosure
