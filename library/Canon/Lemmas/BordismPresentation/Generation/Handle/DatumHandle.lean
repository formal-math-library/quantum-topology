/-
Handle data of index zero and one give handles of index zero and one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.BordismPresentation.Generation.Handle.Extract
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Handles of index zero and one from a slab

A bordism of closed surfaces which is a slab with a Morse chart of index zero is a handle of index
zero, and one with a Morse chart of index one is a handle of index one along every pair of planes
whose closed unit discs are the feet.

## Main results

* `BordismPresentation.Handle.exists_isHandleDatum`: a small size exists.
* `BordismPresentation.Handle.IsHandleDatum.isZeroHandle`,
  `BordismPresentation.Handle.IsHandleDatum.isOneHandle`: the two indices.
* `BordismPresentation.Handle.IsHandleDatum.exists_solidCylinder`: the pieces of index one.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Manifold Function Metric BordismB

noncomputable section

namespace BordismPresentation.Handle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J₀ : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J₀ ∞ W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : W → ℝ} {X : (x : W) → TangentSpace J₀ x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}
  {χ : OpenPartialHomeomorph W (U × V)} {ρ : ℝ}

/-- A slab with a Morse chart has a size for which the region of the handle lies in the chart
and between the faces. -/
theorem exists_isHandleDatum (h : IsSlab J₀ J f X p a b e₀ e₁) (hχ : IsMorseChart J₀ f X p χ ρ) :
    ∃ η, IsHandleDatum J₀ J f X p a b e₀ e₁ χ ρ η := by
  set m := min ρ (min (f p - a) (b - f p)) with hm
  have hpos : 0 < m := lt_min hχ.pos (lt_min (sub_pos.2 h.lt_apply) (sub_pos.2 h.apply_lt))
  have h1 : m ≤ ρ := min_le_left _ _
  have h2 : m ≤ f p - a := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : m ≤ b - f p := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨m / 8, h, hχ, by linarith, by linarith, by linarith, by linarith⟩

end General

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'} {f : W.carrier → ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ (2 + 1)) x} {p : W.carrier} {a b ρ η : ℝ}

/-- **Index zero.**  A slab with a Morse chart of index zero is a handle of index zero. -/
theorem IsHandleDatum.isZeroHandle
    {χ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 3))}
    (D : IsHandleDatum (𝓡∂ (2 + 1)) (𝓡 2) f X p a b W.inCollar W.outCollar χ ρ η) :
    IsZeroHandle W := by
  obtain ⟨c, h, hc, hci, hc0, hh, hhi, hu, hm, -, -⟩ := D.exists_cylinder_handle
  let o : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hsurj : ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, q = (o, q.2) := fun q =>
    Prod.ext (Subtype.ext (Subsingleton.elim _ _)) rfl
  have hr : range (fun w => h (o, w)) = range h :=
    (range_comp_subset_range (fun w => (o, w)) h).antisymm fun _ ⟨q, hq⟩ =>
      ⟨q.2, by simp [← hsurj q, hq]⟩
  refine ⟨c, fun w => h (o, w), ⟨hc, hci, hc0⟩, hh.comp (continuous_const.prodMk continuous_id),
    fun v w e => congrArg Prod.snd (hhi e), ?_⟩
  rw [hr]
  refine ⟨disjoint_left.2 fun x hx ⟨q, hq⟩ => ?_, codisjoint_iff.2 hu⟩
  have h1 := hm q (hq ▸ hx)
  rw [Subsingleton.elim (q.1 : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h1
  exact zero_ne_one h1

/-- The cylinder and the solid cylinder of a slab with a Morse chart of index one, along a pair of
planes whose closed unit discs are the feet of the two halves of the contact set; each point of
the solid cylinder is the exit of its point of the region. -/
theorem IsHandleDatum.exists_solidCylinder
    {χ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))}
    (D : IsHandleDatum (𝓡∂ (2 + 1)) (𝓡 2) f X p a b W.inCollar W.outCollar χ ρ η)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ = 1)
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hfeet : ∀ i w, ‖w‖ ≤ 1 → IsFoot (𝓡∂ (2 + 1)) f X p a W.inCollar χ
      (regionParam η (if i then u else -u, w)) (d i w)) :
    ∃ (c : L.carrier × I → W.carrier)
      (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      IsEndCylinder W c ∧ Continuous h ∧ Injective h ∧ range c ∪ range h = univ ∧
      (∀ z, h (0, z) = c (d false z, 1)) ∧ (∀ z, h (1, z) = c (d true z, 1)) ∧
      (∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1) ∧
      ∀ q, IsExit (𝓡∂ (2 + 1)) f X p b χ η
        (regionParam η ((2 * (q.1 : ℝ) - 1) • u, (q.2 : EuclideanSpace ℝ (Fin 2)))) (h q) := by
  obtain ⟨c, h, hc, hci, hc0, hh, hhi, huniv, hm, hedge, hexit⟩ := D.exists_cylinder_handle
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  -- the interval as the ball of the line
  let ι : I → closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun t =>
    ⟨(2 * (t : ℝ) - 1) • u, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2])⟩
  have hιc : Continuous ι :=
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul
      continuous_const).subtype_mk _
  have hιn : ∀ t, ‖(ι t : EuclideanSpace ℝ (Fin 1))‖ = |2 * (t : ℝ) - 1| := fun t => by
    show ‖(2 * (t : ℝ) - 1) • u‖ = _
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hιi : Injective ι := fun s t e => Subtype.ext (by
    linarith [smul_left_injective ℝ hu0 (congrArg Subtype.val e)])
  have hιs : Surjective ι := fun x => by
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 finrank_euclideanSpace_fin x.1
    have hx := mem_closedBall_zero_iff.1 x.2
    rw [← hr, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_le] at hx
    refine ⟨⟨(r + 1) / 2, by constructor <;> linarith⟩, Subtype.ext ?_⟩
    show (2 * ((r + 1) / 2) - 1) • u = x.1
    rw [show 2 * ((r + 1) / 2) - 1 = r by ring, hr]
  let j : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Prod.map ι id
  have hj : Surjective j := hιs.prodMap surjective_id
  refine ⟨c, h ∘ j, ⟨hc, hci, hc0⟩, hh.comp (hιc.prodMap continuous_id),
    hhi.comp (hιi.prodMap injective_id), by rw [hj.range_comp]; exact huniv,
    fun z => ?_, fun z => ?_, fun q hq => ?_, fun q => hexit (j q)⟩
  · refine hedge (j (0, z)) _ (by simp [j, hιn]) ?_
    have := hfeet false z (mem_closedBall_zero_iff.1 z.2)
    simpa [j, ι] using this
  · refine hedge (j (1, z)) _ (by simp [j, hιn]; norm_num) ?_
    have := hfeet true z (mem_closedBall_zero_iff.1 z.2)
    simpa [j, ι, show (2 : ℝ) - 1 = 1 by norm_num] using this
  · have h1 := hm (j q) hq
    rw [show ((j q).1 : EuclideanSpace ℝ (Fin 1)) = (ι q.1 : EuclideanSpace ℝ (Fin 1)) from rfl,
      hιn, abs_eq zero_le_one] at h1
    rcases h1 with h1 | h1
    · exact .inr (Subtype.ext (show (q.1 : ℝ) = 1 by linarith))
    · exact .inl (Subtype.ext (show (q.1 : ℝ) = 0 by linarith))

/-- **Index one.**  A slab with a Morse chart of index one is a handle of index one along every
pair of planes whose closed unit discs are the feet of the two halves of the contact set. -/
theorem IsHandleDatum.isOneHandle
    {χ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))}
    (D : IsHandleDatum (𝓡∂ (2 + 1)) (𝓡 2) f X p a b W.inCollar W.outCollar χ ρ η)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ = 1)
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hd : IsDiscPair d)
    (hfeet : ∀ i w, ‖w‖ ≤ 1 → IsFoot (𝓡∂ (2 + 1)) f X p a W.inCollar χ
      (regionParam η (if i then u else -u, w)) (d i w)) :
    IsOneHandle W d :=
  let ⟨c, h, hc, hh, hhi, hu', h0, h1, hm, _⟩ := D.exists_solidCylinder hu hfeet
  ⟨hd, c, h, hc, hh, hhi, hu', h0, h1, hm⟩

end BordismPresentation.Handle
