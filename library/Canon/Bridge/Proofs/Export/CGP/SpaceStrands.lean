import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.Export.CGP.SpaceImages

/-!
# The ribbons of a graph in space near one of their points

Above one point a ribbon graph records one tangent direction, one colour and one normal up to
positive multiples and multiples of the tangent, and off the coupons the ribbon through a point is
a smooth curve with a smooth normal field.

## Main results

* `Export.SpaceStrands.smul_add_mem`, `Export.SpaceStrands.exists_normal_eq`
* `Export.SpaceStrands.exists_local_curve`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.SpaceStrands

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : InManifold C o₃}
  {z z' : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}

/-- The differential of a map of space read as the derivative. -/
theorem mfderiv_apply (f : ℝ × ℝ × ℝ → Space) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f p v : Space) = fderiv ℝ f p v := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- The graph of a drawing that records the element. -/
theorem exists_drawing_of_mem (hz : z ∈ T.strands) :
    ∃ P : InManifold.Drawing C o₃, P.graph = T := by
  obtain rfl | h := T.eq_void_or_exists_graph_eq
  · exact absurd hz (notMem_empty z)
  · exact h

/-- With an element the graph records its positive multiples and its shifts along the tangent. -/
theorem smul_add_mem (hz : z ∈ T.strands) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (⟨z.1, z.2.1, b • z.2.2.1 + c • z.2.1, z.2.2.2⟩ :
      Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
  obtain ⟨P, rfl⟩ := exists_drawing_of_mem hz
  obtain ⟨_, ⟨r, s, hs, a, ha, β, hβ, γ, rfl⟩, rfl⟩ := hz
  refine ⟨_, ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ,
    b * γ + c * (a * outward (P.diagram.graph.dir r)), rfl⟩, ?_⟩
  refine sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [mfderiv_apply]
  show fderiv ℝ P.chart _ _ = b • (_ : Space) + c • (_ : Space)
  rw [← map_smul, ← map_smul, ← map_add]
  refine congrArg _ ?_
  module

/-- The elements above one point differ by a positive multiple and a multiple of the tangent. -/
theorem exists_normal_eq (hz : z ∈ T.strands) (hz' : z' ∈ T.strands) (h : z'.1 = z.1) :
    z'.2.2.2 = z.2.2.2 ∧ (∃ a : ℝ, 0 < a ∧ (z'.2.1 : Space) = a • (z.2.1 : Space)) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ,
        (z'.2.2.1 : Space) = b • (z.2.2.1 : Space) + c • (z.2.1 : Space) := by
  obtain ⟨P, rfl⟩ := exists_drawing_of_mem hz
  obtain ⟨_, ⟨r, s, hs, a, ha, β, hβ, γ, rfl⟩, rfl⟩ := hz
  obtain ⟨_, ⟨r', s', hs', a', ha', β', hβ', γ', rfl⟩, rfl⟩ := hz'
  have hmem : ∀ (i : Fin P.diagram.graph.ribbons) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand i u ∈ P.nhd := fun i u hu =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨i, u, hu, rfl⟩))
  have hp := P.injOn_chart (hmem r' s' hs') (hmem r s hs) h
  obtain ⟨rfl, hss⟩ := P.diagram.strand_injective r' r s' s hs' hs hp
  have hv : deriv (P.diagram.strand r') s' = deriv (P.diagram.strand r') s ∧
      P.diagram.framing r' s' = P.diagram.framing r' s := by
    rcases hss with rfl | ⟨hann, hd⟩
    · exact ⟨rfl, rfl⟩
    obtain ⟨hper, hperf⟩ := P.diagram.annular_periodic r' hann
    have hperd : Periodic (deriv (P.diagram.strand r')) 1 := fun t => by
      rw [← deriv_comp_add_const (P.diagram.strand r') 1 t]
      exact congrArg (deriv · t) (funext hper)
    rcases abs_eq zero_le_one |>.1 hd with e | e
    · rw [show s' = s + 1 by linarith]
      exact ⟨hperd s, hperf s⟩
    · rw [show s = s' + 1 by linarith]
      exact ⟨(hperd s').symm, (hperf s').symm⟩
  have ho : outward (P.diagram.graph.dir r') ≠ 0 := by
    cases P.diagram.graph.dir r' <;> simp [outward]
  refine ⟨rfl, ⟨a' / a, div_pos ha' ha, ?_⟩, β' / β, div_pos hβ' hβ,
    (γ' - β' / β * γ) / (a * outward (P.diagram.graph.dir r')), ?_⟩
  · simp only [mfderiv_apply]
    show (fderiv ℝ P.chart _ _ : Space) = (a' / a) • fderiv ℝ P.chart _ _
    rw [← map_smul, hp, hv.1, smul_smul]
    congr 2
    field_simp
  · simp only [mfderiv_apply]
    show (fderiv ℝ P.chart _ _ : Space) = (β' / β) • fderiv ℝ P.chart _ _ +
      ((γ' - β' / β * γ) / (a * outward (P.diagram.graph.dir r'))) • fderiv ℝ P.chart _ _
    rw [← map_smul, ← map_smul, ← map_add, hp, hv.1, hv.2, smul_add, smul_smul, smul_smul,
      smul_smul, add_assoc, ← add_smul]
    congr 2
    · rw [div_mul_cancel₀ _ hβ.ne']
    · congr 1
      field_simp
      ring

/-- Off the coupons the ribbon through a point is a smooth curve with a smooth normal field. -/
theorem exists_local_curve (hz : z ∈ T.strands) (hc : ∀ w ∈ T.coupons, z.1 ∉ range w.1) :
    ∃ (p d N : ℝ → Space) (s₀ : ℝ), (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ p s ∧ ContDiffAt ℝ ∞ N s) ∧
      p s₀ = z.1 ∧ (∃ k : ℝ, k ≠ 0 ∧ deriv p s₀ = k • (z.2.1 : Space)) ∧
      ∀ᶠ s in 𝓝 s₀, (⟨p s, d s, N s, z.2.2.2⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
  obtain ⟨P, rfl⟩ := exists_drawing_of_mem hz
  obtain ⟨_, ⟨r, s₀, hs, a, ha, β, hβ, γ, rfl⟩, rfl⟩ := hz
  have hmem : ∀ (i : Fin P.diagram.graph.ribbons) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand i u ∈ P.nhd := fun i u hu =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨i, u, hu, rfl⟩))
  set σ := P.diagram.strand r
  set o := outward (P.diagram.graph.dir r)
  have ho : o ≠ 0 := by cases h : P.diagram.graph.dir r <;> simp [o, h, outward]
  have hσ : ContDiff ℝ ∞ σ := P.diagram.strand_contDiff r
  have hch : ContDiffAt ℝ ∞ P.chart (σ s₀) :=
    (P.contMDiffOn_chart.contDiffOn).contDiffAt (P.isOpen_nhd.mem_nhds (hmem r s₀ hs))
  have hnear : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ P.chart (σ s) :=
    (hσ.continuous.continuousAt.eventually (P.isOpen_nhd.mem_nhds (hmem r s₀ hs))).mono
      fun s h => (P.contMDiffOn_chart.contDiffOn).contDiffAt (P.isOpen_nhd.mem_nhds h)
  have hd' : ContDiff ℝ ∞ (deriv σ) := hσ.deriv'
  have hparam : ∀ᶠ s in 𝓝 s₀, ∃ s' ∈ Icc (0 : ℝ) 1,
      σ s' = σ s ∧ deriv σ s' = deriv σ s ∧
        P.diagram.framing r s' = P.diagram.framing r s := by
    cases hann : P.diagram.graph.annular r
    · have key : ∀ e, s₀ ≠ level e := by
        intro e he
        have hf := RibbonGraphB.Diagram.not_isFree_empty P.diagram (r, e)
        simp only [IsFree, hann, not_and, not_forall, not_not, true_imp_iff] at hf
        obtain ⟨c, top, hleg⟩ := hf
        obtain ⟨xs, -, hxs, hall⟩ := P.diagram.legs_attached c top
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hleg
        have hlen := hall.length_eq
        have hat := List.forall₂_iff_get.1 hall |>.2 i hi (hlen ▸ hi)
        simp only [List.get_eq_getElem, hget] at hat
        have hx := hxs _ (List.getElem_mem (hlen ▸ hi))
        have hq : ((xs[i]'(hlen ▸ hi)), level top) ∈ unitSquare :=
          ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
        refine hc (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque c),
          Arrow.mk (P.diagram.colouring.coupon c))
          ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩ ⟨⟨_, hq⟩, ?_⟩
        show P.chart (P.diagram.plaque c (_, level top)) = P.chart (σ s₀)
        rw [he]
        exact congrArg P.chart hat.1.symm
      have h0 : 0 < s₀ := hs.1.lt_of_ne fun h => key false (by simp [level, h.symm])
      have h1 : s₀ < 1 := hs.2.lt_of_ne fun h => key true (by simp [level, h])
      filter_upwards [isOpen_Ioo.mem_nhds (⟨h0, h1⟩ : s₀ ∈ Ioo (0 : ℝ) 1)] with s hs
      exact ⟨s, Ioo_subset_Icc_self hs, rfl, rfl, rfl⟩
    · obtain ⟨hper, hperf⟩ := P.diagram.annular_periodic r hann
      have hperd : Periodic (deriv σ) 1 := fun t => by
        rw [← deriv_comp_add_const σ 1 t]
        exact congrArg (deriv · t) (funext hper)
      refine Eventually.of_forall fun s => ⟨Int.fract s,
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_, ?_, ?_⟩ <;>
      · rw [Int.fract, ← mul_one ((⌊s⌋ : ℤ) : ℝ)]
        first
          | exact hper.sub_int_mul_eq ⌊s⌋
          | exact hperd.sub_int_mul_eq ⌊s⌋
          | exact hperf.sub_int_mul_eq ⌊s⌋
  refine ⟨fun s => P.chart (σ s), fun s => fderiv ℝ P.chart (σ s) ((a * o) • deriv σ s),
    fun s => fderiv ℝ P.chart (σ s) (β • P.diagram.framing r s + γ • deriv σ s), s₀,
    hnear.mono fun s h => ⟨h.comp s hσ.contDiffAt,
      ((h.fderiv_right (m := ∞) (by simp)).comp s hσ.contDiffAt).clm_apply
        (((P.diagram.framing_contDiff r).const_smul β).add (hd'.const_smul γ)).contDiffAt⟩, rfl,
    ⟨1 / (a * o), by simp [ha.ne', ho], ?_⟩, ?_⟩
  · have h := (hch.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
      ((hσ.differentiable (by simp)) s₀).hasDerivAt
    show deriv (P.chart ∘ σ) s₀ = (1 / (a * o)) •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (σ s₀) ((a * o) • deriv σ s₀) : Space)
    rw [h.deriv, mfderiv_apply, map_smul]
    show fderiv ℝ P.chart (σ s₀) (deriv σ s₀) =
      (1 / (a * o)) • (((a * o) • fderiv ℝ P.chart (σ s₀) (deriv σ s₀) : Space))
    rw [smul_smul, one_div_mul_cancel (mul_ne_zero ha.ne' ho), one_smul]
  · filter_upwards [hparam] with s ⟨s', hs', e1, e2, e3⟩
    refine ⟨_, ⟨r, s', hs', a, ha, β, hβ, γ, rfl⟩, sigma_tangent_ext (congrArg P.chart e1) ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (σ s') ((a * o) • deriv σ s') : Space) =
        fderiv ℝ P.chart (σ s) ((a * o) • deriv σ s)
      rw [mfderiv_apply, e1, e2]
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (σ s')
        (β • P.diagram.framing r s' + γ • deriv σ s') : Space) =
        fderiv ℝ P.chart (σ s) (β • P.diagram.framing r s + γ • deriv σ s)
      rw [mfderiv_apply, e1, e2, e3]

end Export.SpaceStrands

end
