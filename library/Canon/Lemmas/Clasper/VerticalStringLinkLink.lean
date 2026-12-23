/-
The link traced in the thickened manifold by a string link in vertical position.
-/
import Canon.Clasper.StringLink
import Canon.Clasper.StringLinkMonoid
import Canon.Lemmas.Clasper.VerticalLink

/-!
# The link of a string link in vertical position

A string link in vertical position over points `x 0, …, x (n - 1)` of the interior of a manifold
`S` is given by curves `t ↦ (σ i t, h i t)` in `S × ℝ` (`Clasper.VerticalStringLink`).  The parts
`0 ≤ t ≤ 1` of these curves lie in the thickened manifold `S × [0, 1]` and form a link there, made
of `n` arcs, the `i`-th of which runs from `(x i, 0)` to `(x i, 1)`: a string link in the sense
of `Clasper.StringLink`.  This file constructs that link.

## Main definitions and results

* `Clasper.VerticalStringLink.toStringLink`: the link of a string link in vertical position.
* `Clasper.VerticalStringLink.toStringLink_arc`: its `i`-th arc is
  `t ↦ (σ i t, h i t)`, `0 ≤ t ≤ 1`.
* `Clasper.VerticalStringLink.toStringLink_trivial`: the link of the trivial string link is the
  link of the vertical arcs over the points `x i`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

namespace VerticalStringLink

/-- Along the part `0 ≤ t ≤ 1` of a strand the height stays in `[0, 1]`. -/
theorem height_mem_Icc (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ.height i t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, γ.height_le_one i ht.2⟩
  rcases ht.1.eq_or_lt with rfl | h
  · exact (γ.height_of_nonpos i le_rfl).ge
  · exact (γ.height_pos i h).le

/-- Along the part `0 ≤ t ≤ 1` of a strand the height is `0` or `1` exactly at the two ends. -/
theorem height_eq_zero_or_one_iff (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (γ.height i t = 0 ∨ γ.height i t = 1) ↔ (t = 0 ∨ t = 1) := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨k0, k1⟩ := γ.height_mem_Ioo i (lt_of_le_of_ne ht.1 (Ne.symm hne.1))
      (lt_of_le_of_ne ht.2 hne.2)
    rcases h with h | h <;> linarith
  · rintro (rfl | rfl)
    · exact Or.inl (γ.height_of_nonpos i le_rfl)
    · exact Or.inr (γ.height_of_one_le i le_rfl)

/-- The part `0 ≤ t ≤ 1` of the `i`-th strand, as a map of the interval into the thickened
manifold `S × [0, 1]`. -/
def arcMap (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) : S × unitInterval :=
  (γ.strand i t, projIcc 0 1 zero_le_one (γ.height i t))

theorem arcMap_fst (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    (γ.arcMap i t).1 = γ.strand i t := rfl

theorem coe_arcMap_snd (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    ((γ.arcMap i t).2 : ℝ) = γ.height i t :=
  coe_projIcc_of_mem (γ.height_mem_Icc i t.2)

theorem contMDiff_arcMap (γ : VerticalStringLink I x) (i : Fin n) :
    ContMDiff (𝓡∂ 1) (I.prod (𝓡∂ 1)) ∞ (γ.arcMap i) :=
  ((γ.contMDiff_strand i).comp contMDiff_subtypeVal_Icc).prodMk
    (contMDiff_projIcc_comp (γ.contDiff_height i) fun _ ht => γ.height_mem_Icc i ht)

/-- The velocity of a strand in the thickened manifold vanishes nowhere. -/
theorem mfderiv_arcMap_ne_zero (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (γ.arcMap i) t ≠ 0 := by
  have hsm := γ.contMDiff_arcMap i
  rcases γ.velocity_ne_zero i t with hd | hd
  · intro h0
    apply hd
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
      (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
    have hstr : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ.strand i) (t : ℝ) :=
      (γ.contMDiff_strand i).mdifferentiableAt (by simp)
    have h1 : mfderiv (𝓡∂ 1) I ((Prod.fst : S × unitInterval → S) ∘ γ.arcMap i) t = 0 := by
      rw [mfderiv_comp t mdifferentiableAt_fst (hsm.mdifferentiableAt (by simp)), h0]
      exact ContinuousLinearMap.comp_zero _
    have h2 : mfderiv (𝓡∂ 1) I (γ.strand i ∘ (Subtype.val : unitInterval → ℝ)) t = 0 := h1
    rw [mfderiv_comp t hstr hval] at h2
    have h3 := congrArg (fun φ : TangentSpace (𝓡∂ 1) t →L[ℝ] TangentSpace I (γ.strand i t) =>
      φ 1) h2
    have h4 : mfderiv 𝓘(ℝ, ℝ) I (γ.strand i) (t : ℝ)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t 1) = 0 := h3
    rw [mfderiv_subtypeVal_Icc_one t] at h4
    exact ContinuousLinearMap.ext_ring h4
  · exact mfderiv_ne_zero_of_deriv_ne_zero (hsm.mdifferentiableAt (by simp))
      ((contMDiff_height (I := I) (S := S)).mdifferentiableAt (by simp)) (G := γ.height i)
      (fun s => γ.coe_arcMap_snd i s)
      ((γ.contDiff_height i).differentiable (by simp)).differentiableAt hd

/-- Distinct parameters of the strands have distinct images in the thickened manifold. -/
theorem arcMap_injective (γ : VerticalStringLink I x) {i i' : Fin n} {t t' : unitInterval}
    (h : γ.arcMap i t = γ.arcMap i' t') : i = i' ∧ t = t' := by
  have h1 : γ.strand i t = γ.strand i' t' := congrArg Prod.fst h
  have h2 : γ.height i t = γ.height i' t' := by
    rw [← γ.coe_arcMap_snd i t, ← γ.coe_arcMap_snd i' t', h]
  obtain ⟨hi, ht⟩ := γ.eq_of_eq h1 h2
  exact ⟨hi, Subtype.ext ht⟩

/-- A point of a strand lies on the boundary of the thickened manifold exactly at the two
ends. -/
theorem arcMap_mem_boundary_iff (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    γ.arcMap i t ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) ↔
      (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_prod]
  have hxi : γ.strand i t ∉ I.boundary S := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => h (γ.strand_mem_interior i t)
  have key : (γ.arcMap i t).2 ∈ (𝓡∂ 1).boundary unitInterval ↔ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := by
    rw [mem_boundary_unitInterval_iff, γ.coe_arcMap_snd i t]
    exact γ.height_eq_zero_or_one_iff i t.2
  constructor
  · rintro (h | h)
    · exact key.1 h.2
    · exact absurd h.1 hxi
  · intro h
    exact Or.inl ⟨mem_univ _, key.2 h⟩

/-- At its two ends a strand is not tangent to the boundary of the thickened manifold: a bump
function `ρ` at `x i` with support in the interior of `S` gives the function
`(y, s) ↦ ρ y * (s * (1 - s))`, which vanishes on the boundary and has non-zero derivative along
the strand at the ends, where the strand is the vertical arc over `x i`. -/
theorem exists_transverse_arcMap [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    ∃ f : S × unitInterval → ℝ, ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval), f q = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (γ.arcMap i s)) t ≠ 0 := by
  obtain ⟨ρ, hρ, hρ0, hne, -⟩ := exists_boundary_function_of_mem_interior (x i).2
  refine ⟨edgeFunction ρ, contMDiff_edgeFunction hρ,
    fun q hq => edgeFunction_eq_zero_of_mem_boundary hρ0 hq, ?_⟩
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  have hfun : (fun s : unitInterval => edgeFunction ρ (γ.arcMap i s)) =
      fun s : unitInterval =>
        (fun r : ℝ => ρ (γ.strand i r) * (γ.height i r * (1 - γ.height i r))) s := by
    funext s
    simp only [edgeFunction, Clasper.height, γ.coe_arcMap_snd i s, γ.arcMap_fst i s]
  rw [hfun]
  have hev : (fun r : ℝ => ρ (γ.strand i r) * (γ.height i r * (1 - γ.height i r))) =ᶠ[𝓝 (t : ℝ)]
      fun r => ρ (x i) * (r * (1 - r)) := by
    rcases ht with ht | ht
    · rw [ht]
      filter_upwards [gt_mem_nhds hε] with r hr
      obtain ⟨h1, h2⟩ := hcol i r (Or.inl hr.le)
      rw [h1, h2]
    · rw [ht]
      filter_upwards [lt_mem_nhds (show 1 - ε < 1 by linarith)] with r hr
      obtain ⟨h1, h2⟩ := hcol i r (Or.inr hr.le)
      rw [h1, h2]
  have hV : HasDerivAt (fun r : ℝ => ρ (x i) * (r * (1 - r)))
      (ρ (x i) * (1 * (1 - (t : ℝ)) + (t : ℝ) * (0 - 1))) (t : ℝ) :=
    ((hasDerivAt_id' (t : ℝ)).mul ((hasDerivAt_const (t : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id' (t : ℝ)))).const_mul (ρ (x i))
  have hG := hV.congr_of_eventuallyEq hev
  intro h0'
  have h2 := mfderiv_comp_subtypeVal_Icc_one t hG.differentiableAt
  rw [h0', hG.deriv] at h2
  have h3 : (0 : ℝ) = ρ (x i) * (1 * (1 - (t : ℝ)) + (t : ℝ) * (0 - 1)) := h2
  rcases ht with ht | ht
  · rw [ht] at h3
    exact hne (by linarith)
  · rw [ht] at h3
    exact hne (by linarith)

/-- The link traced in the thickened manifold `S × [0, 1]` by a string link `γ` in vertical
position: the `i`-th arc is the part `t ↦ (σ i t, h i t)`, `0 ≤ t ≤ 1`, of the `i`-th strand.  It
is a string link over the points `x i` in the sense of `Clasper.StringLink`: a link made of `n`
arcs and no circle, whose `i`-th arc runs from `(x i, 0)` to `(x i, 1)`. -/
def toStringLink [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    (γ : VerticalStringLink I x) : StringLink I (fun i => (x i : S)) where
  toLink := Link.noCircles
  arc := γ.arcMap
  arc_zero' i := by
    refine Prod.ext (γ.strand_of_nonpos i le_rfl) (Subtype.ext ?_)
    rw [γ.coe_arcMap_snd i 0]
    exact γ.height_of_nonpos i le_rfl
  arc_one' i := by
    refine Prod.ext (γ.strand_of_one_le i le_rfl) (Subtype.ext ?_)
    rw [γ.coe_arcMap_snd i 1]
    exact γ.height_of_one_le i le_rfl
  arc_contMDiff' := γ.contMDiff_arcMap
  arc_mfderiv_ne_zero' := γ.mfderiv_arcMap_ne_zero
  arc_injective' _ _ _ _ h := γ.arcMap_injective h
  arc_ne_circle' _ _ j := j.elim0
  arc_mem_boundary_iff' := γ.arcMap_mem_boundary_iff
  arc_transverse' := γ.exists_transverse_arcMap
  circle_mem_interior' j := j.elim0

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- The `i`-th arc of the link of a string link in vertical position is the part `0 ≤ t ≤ 1` of
its `i`-th strand. -/
theorem toStringLink_arc (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    γ.toStringLink.arc i t = (γ.strand i t, projIcc 0 1 zero_le_one (γ.height i t)) := rfl

/-- The height of the `i`-th arc of the link of a string link in vertical position. -/
theorem coe_toStringLink_arc_snd (γ : VerticalStringLink I x) (i : Fin n) (t : unitInterval) :
    ((γ.toStringLink.arc i t).2 : ℝ) = γ.height i t := γ.coe_arcMap_snd i t

/-- The arcs of the link of the trivial string link are the vertical arcs over the points
`x i`. -/
theorem toStringLink_trivial_arc (x : Fin n ↪ I.interior S) (i : Fin n) (t : unitInterval) :
    (trivial x).toStringLink.arc i t = ((x i : S), t) :=
  Prod.ext rfl (Subtype.ext ((trivial x).coe_toStringLink_arc_snd i t))

/-- The link of the trivial string link is the link of the vertical arcs over the points
`x i`. -/
theorem toStringLink_trivial (x : Fin n ↪ I.interior S) :
    (trivial x).toStringLink =
      verticalLink (fun i => (x i : S)) (fun _ _ h => x.injective (Subtype.ext h))
        fun i => (x i).2 :=
  Link.ext (fun i t => toStringLink_trivial_arc x i t) fun j => j.elim0

end VerticalStringLink

end Clasper
