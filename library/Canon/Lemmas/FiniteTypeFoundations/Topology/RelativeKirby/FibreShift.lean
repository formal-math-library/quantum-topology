/-
Homeomorphisms of a product with the line that move the graph of one increasing function to another.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifting along the fibres

Two functions on a compact family of intervals that increase on each interval and agree at its ends
and over the frontier of the family differ by a homeomorphism of the product with the line, which
moves points along the lines only and fixes what the first function does not reach.  A convex
combination of an increasing function and a line below it increases when the weight of the line
falls.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_fibreShift`
* `FiniteTypeFoundations.RelativeKirby.strictMonoOn_blend`
-/

open Set Filter Topology

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {Y : Type*} [TopologicalSpace Y]

/-- The graph of a function on the product, as a map of the product. -/
private def graph (g : Y × ℝ → ℝ) (q : Y × ℝ) : Y × ℝ := (q.1, g q)

variable {g h : Y × ℝ → ℝ} {C : Set Y} {a b : ℝ}

/-- The hypotheses on one of the two functions. -/
private def IsFamily (g : Y × ℝ → ℝ) (C : Set Y) (a b : ℝ) : Prop :=
  ContinuousOn g (C ×ˢ Icc a b) ∧ ∀ y ∈ C, StrictMonoOn (fun s => g (y, s)) (Icc a b)

private theorem IsFamily.injOn (hg : IsFamily g C a b) : InjOn (graph g) (C ×ˢ Icc a b) := by
  rintro ⟨y, s⟩ ⟨hy, hs⟩ ⟨y', s'⟩ ⟨-, hs'⟩ e
  obtain rfl : y = y' := congrArg Prod.fst e
  exact Prod.ext rfl ((hg.2 y hy).injOn hs hs' (congrArg Prod.snd e))

/-- The graph fills the intervals between the values at the ends. -/
private theorem IsFamily.mem_image (hg : IsFamily g C a b) (hab : a ≤ b) {y : Y} {z : ℝ}
    (hy : y ∈ C) : (y, z) ∈ graph g '' (C ×ˢ Icc a b) ↔ z ∈ Icc (g (y, a)) (g (y, b)) := by
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨⟨y', s⟩, ⟨hy', hs⟩, e⟩
    obtain rfl : y' = y := congrArg Prod.fst e
    rw [← show g (y', s) = z from congrArg Prod.snd e]
    exact ⟨(hg.2 y' hy').monotoneOn (left_mem_Icc.2 hab) hs hs.1,
      (hg.2 y' hy').monotoneOn hs (right_mem_Icc.2 hab) hs.2⟩
  · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab
      (hg.1.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hy, hs⟩) hz
    exact ⟨(y, s), ⟨hy, hs⟩, rfl⟩

open Classical in
/-- The shift from the first function to the second. -/
private def shiftTo (g h : Y × ℝ → ℝ) (C : Set Y) (a b : ℝ) (p : Y × ℝ) : Y × ℝ :=
  if hp : p ∈ graph g '' (C ×ˢ Icc a b) then graph h hp.choose else p

private theorem shiftTo_graph (hg : IsFamily g C a b) {q : Y × ℝ} (hq : q ∈ C ×ˢ Icc a b) :
    shiftTo g h C a b (graph g q) = graph h q := by
  have hp := mem_image_of_mem (graph g) hq
  rw [shiftTo, dif_pos hp, hg.injOn hp.choose_spec.1 hq hp.choose_spec.2]

variable [T2Space Y]

/-- The hypotheses on the pair. -/
private def Agree (g h : Y × ℝ → ℝ) (C : Set Y) (a b : ℝ) : Prop :=
  (∀ y ∈ C, h (y, a) = g (y, a) ∧ h (y, b) = g (y, b)) ∧
    ∀ y ∈ C, y ∈ closure Cᶜ → ∀ s ∈ Icc a b, h (y, s) = g (y, s)

private theorem continuous_shiftTo (hg : IsFamily g C a b) (hh : IsFamily h C a b) (hab : a ≤ b)
    (hC : IsCompact C) (he : Agree g h C a b) : Continuous (shiftTo g h C a b) := by
  let K : Set (Y × ℝ) := C ×ˢ Icc a b
  have hK : IsCompact K := hC.prod isCompact_Icc
  have hgc : ContinuousOn (graph g) K := continuousOn_fst.prodMk hg.1
  have hhc : ContinuousOn (graph h) K := continuousOn_fst.prodMk hh.1
  have hA : IsClosed (graph g '' K) := (hK.image_of_continuousOn hgc).isClosed
  have h1 : ContinuousOn (shiftTo g h C a b) (graph g '' K) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨graph g '' (K ∩ graph h ⁻¹' t), ?_, ?_⟩
    · obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hhc t ht
      rw [inter_comm, hue, inter_comm]
      exact ((hK.inter_right hu).image_of_continuousOn (hgc.mono inter_subset_left)).isClosed
    · ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨hp, q, hq, rfl⟩
        rw [mem_preimage, shiftTo_graph hg hq] at hp
        exact ⟨⟨q, ⟨hq, hp⟩, rfl⟩, q, hq, rfl⟩
      · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, -⟩
        exact ⟨by rw [mem_preimage, shiftTo_graph hg hq]; exact hqt, q, hq, rfl⟩
  have h2 : EqOn (shiftTo g h C a b) id (closure (graph g '' K)ᶜ) := by
    intro p hp
    by_cases hpA : p ∈ graph g '' K
    · obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ := hpA
      rw [shiftTo_graph hg ⟨hy, hs⟩]
      refine Prod.ext rfl (show h (y, s) = g (y, s) from ?_)
      by_cases hyc : y ∈ closure Cᶜ
      · exact he.2 y hy hyc s hs
      rcases hs.1.eq_or_lt with rfl | has
      · exact (he.1 y hy).1
      rcases hs.2.eq_or_lt with rfl | hsb
      · exact (he.1 y hy).2
      have hyi : y ∈ interior C := by rwa [closure_compl, notMem_compl_iff] at hyc
      have hend : ∀ c ∈ Icc a b, ContinuousAt (fun y => g (y, c)) y := fun c hc =>
        (hg.1.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hc⟩).continuousAt
          (mem_interior_iff_mem_nhds.1 hyi)
      have hev : ∀ᶠ q in 𝓝 (y, g (y, s)),
          q.1 ∈ C ∧ g (q.1, a) ≤ q.2 ∧ q.2 ≤ g (q.1, b) := by
        have hfst : Tendsto (Prod.fst : Y × ℝ → Y) (𝓝 (y, g (y, s))) (𝓝 y) := continuousAt_fst
        refine ((hfst.eventually (mem_interior_iff_mem_nhds.1 hyi)).and
          ((((hend a (left_mem_Icc.2 hab)).tendsto.comp hfst).eventually_lt continuousAt_snd
            ((hg.2 y hy) (left_mem_Icc.2 hab) hs has)).and
          (continuousAt_snd.tendsto.eventually_lt ((hend b (right_mem_Icc.2 hab)).tendsto.comp hfst)
            ((hg.2 y hy) hs (right_mem_Icc.2 hab) hsb)))).mono fun q hq =>
              ⟨hq.1, hq.2.1.le, hq.2.2.le⟩
      refine absurd hp ?_
      rw [show (graph g (y, s)) = (y, g (y, s)) from rfl, closure_compl, notMem_compl_iff]
      exact mem_interior_iff_mem_nhds.2 (hev.mono fun q hq => (hg.mem_image hab hq.1).2 hq.2)
    · exact dif_neg hpA
  refine continuousOn_univ.1 ?_
  refine (ContinuousOn.union_of_isClosed h1 (continuousOn_id.congr h2) hA isClosed_closure).mono ?_
  intro p _
  by_cases hpA : p ∈ graph g '' K
  exacts [Or.inl hpA, Or.inr (subset_closure hpA)]

omit [T2Space Y] in
private theorem shiftTo_shiftTo (hg : IsFamily g C a b) (hh : IsFamily h C a b) (hab : a ≤ b)
    (he : Agree g h C a b) (p : Y × ℝ) : shiftTo h g C a b (shiftTo g h C a b p) = p := by
  by_cases hp : p ∈ graph g '' (C ×ˢ Icc a b)
  · obtain ⟨q, hq, rfl⟩ := hp
    rw [shiftTo_graph hg hq, shiftTo_graph hh hq]
  · have hp' : p ∉ graph h '' (C ×ˢ Icc a b) := by
      obtain ⟨y, z⟩ := p
      intro hm
      have hy : y ∈ C := by
        obtain ⟨⟨y', s⟩, hq, e⟩ := hm
        obtain rfl : y' = y := congrArg Prod.fst e
        exact hq.1
      rw [hh.mem_image hab hy, (he.1 y hy).1, (he.1 y hy).2] at hm
      exact hp ((hg.mem_image hab hy).2 hm)
    rw [show shiftTo g h C a b p = p from dif_neg hp, show shiftTo h g C a b p = p from dif_neg hp']

/-- **Two families of increasing functions with the same ends differ by a shift along the
fibres**, supported in the region that the first fills. -/
theorem exists_fibreShift (hab : a ≤ b) (hC : IsCompact C) (hg : ContinuousOn g (C ×ˢ Icc a b))
    (hh : ContinuousOn h (C ×ˢ Icc a b))
    (hgm : ∀ y ∈ C, StrictMonoOn (fun s => g (y, s)) (Icc a b))
    (hhm : ∀ y ∈ C, StrictMonoOn (fun s => h (y, s)) (Icc a b))
    (hends : ∀ y ∈ C, h (y, a) = g (y, a) ∧ h (y, b) = g (y, b))
    (hfix : ∀ y ∈ C, y ∈ closure Cᶜ → ∀ s ∈ Icc a b, h (y, s) = g (y, s)) :
    ∃ Λ : Y × ℝ ≃ₜ Y × ℝ, (∀ p, (Λ p).1 = p.1) ∧
      (∀ y ∈ C, ∀ s ∈ Icc a b, Λ (y, g (y, s)) = (y, h (y, s))) ∧
      ∀ p, p ∉ (fun q => (q.1, g q)) '' (C ×ˢ Icc a b) → Λ p = p := by
  have hG : IsFamily g C a b := ⟨hg, hgm⟩
  have hH : IsFamily h C a b := ⟨hh, hhm⟩
  have he : Agree g h C a b := ⟨hends, hfix⟩
  have he' : Agree h g C a b := ⟨fun y hy => ⟨((hends y hy).1).symm, ((hends y hy).2).symm⟩,
    fun y hy hyc s hs => (hfix y hy hyc s hs).symm⟩
  refine ⟨{ toFun := shiftTo g h C a b
            invFun := shiftTo h g C a b
            left_inv := shiftTo_shiftTo hG hH hab he
            right_inv := shiftTo_shiftTo hH hG hab he'
            continuous_toFun := continuous_shiftTo hG hH hab hC he
            continuous_invFun := continuous_shiftTo hH hG hab hC he' }, fun p => ?_,
    fun y hy s hs => shiftTo_graph (q := (y, s)) (h := h) hG ⟨hy, hs⟩, fun p hp => dif_neg hp⟩
  show (shiftTo g h C a b p).1 = p.1
  by_cases hp : p ∈ graph g '' (C ×ˢ Icc a b)
  · obtain ⟨q, hq, rfl⟩ := hp
    rw [shiftTo_graph hG hq]
    rfl
  · rw [show shiftTo g h C a b p = p from dif_neg hp]

/-- **A blend of an increasing function with a line below it increases**, when the weight of the
line falls and is full until a point from which on the line is below. -/
theorem strictMonoOn_blend {f L u : ℝ → ℝ} {r : ℝ} {I : Set ℝ} (hf : StrictMonoOn f I)
    (hL : StrictMono L) (hu : AntitoneOn u I) (hu01 : ∀ s ∈ I, u s ∈ Icc (0 : ℝ) 1)
    (hfull : ∀ s ∈ I, s ≤ r → u s = 1) (hbelow : ∀ s ∈ I, r ≤ s → L s ≤ f s) :
    StrictMonoOn (fun s => (1 - u s) * f s + u s * L s) I := by
  intro s hs t ht hst
  show (1 - u s) * f s + u s * L s < (1 - u t) * f t + u t * L t
  obtain ⟨hs0, hs1⟩ := hu01 s hs
  obtain ⟨ht0, ht1⟩ := hu01 t ht
  have hLst := hL hst
  have hfst := hf hs ht hst
  have hu' := hu hs ht hst.le
  rcases le_total s r with hsr | hrs
  · rw [hfull s hs hsr]
    rcases le_total t r with htr | hrt
    · rw [hfull t ht htr]
      linarith
    · nlinarith [hbelow t ht hrt]
  · have h := hbelow s hs hrs
    rcases ht0.eq_or_lt with e | e
    · rw [← e]
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hLst e,
        mul_le_mul_of_nonneg_left hfst.le (sub_nonneg.2 ht1),
        mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 h)]

end FiniteTypeFoundations.RelativeKirby

end
