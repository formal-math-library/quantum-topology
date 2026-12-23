/-
The link along the theta graph, cut into turns and strands.
-/
import Canon.Lemmas.Clasper.ThetaLink

/-!
# The pieces of the link along the theta graph

In the disc of a node a component of `Clasper.sphereThetaLink` is the part in the disc of a
standard Borromean ring; in the half band next to it it is two graphs over the position along the
band, on the two sides of the middle line.

## Main definitions and results

* `Clasper.thetaStrands`: the two pieces in a half band, at slot `0`.
* `Clasper.exists_graph_thetaStrands`: they are two graphs on the two sides of the middle line.
* `Clasper.range_sphereThetaLink_eq_iUnion`: each component is the union of the pieces at the two
  ends of its edge.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Clasper

/-- The two strands of the curve along an edge next to a disc. -/
def thetaStrands : Set (ℝ × ℂ) :=
  halfTurn '' (Icc 0 (Real.pi / 3) ∪ Icc (5 * Real.pi / 3) (2 * Real.pi))

/-- The two strands are graphs over the position along the band, on the two sides of its middle
line, which start at the ends of the chord of the disc. -/
theorem exists_graph_thetaStrands :
    ∃ f g : Bool → ℝ → ℝ,
      (∀ b, ContinuousOn (f b) (Icc 2 (13 / 5)) ∧ ContinuousOn (g b) (Icc 2 (13 / 5))) ∧
      (∀ b, f b 2 = 0 ∧ g b 2 = if b then Real.sqrt 3 else -Real.sqrt 3) ∧
      (∀ b, ∀ s ∈ Icc (2 : ℝ) (13 / 5), |f b s| < 1) ∧
      (∀ s ∈ Icc (2 : ℝ) (13 / 5), g true s ∈ Ioo 0 (11 / 5) ∧ g false s ∈ Ioo (-(11 / 5)) 0) ∧
      thetaStrands = ⋃ b, (fun s => (f b s, (⟨s, g b s⟩ : ℂ))) '' Icc 2 (13 / 5) := by
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hsurj : SurjOn turnX (Icc 0 (Real.pi / 3)) (Icc 2 (13 / 5)) := by
    have hc : ContinuousOn turnX (Icc 0 (Real.pi / 3)) := fun t ht => by
      obtain ⟨d, -, hd⟩ := hasDerivAt_turnX_neg ht
      exact hd.continuousAt.continuousWithinAt
    have := intermediate_value_Icc' h0 hc
    rw [turnX_zero_and_pi_div_three.1, turnX_zero_and_pi_div_three.2] at this
    exact this
  have hcont : Continuous turnX :=
    Complex.continuous_re.comp (continuous_snd.comp contDiff_halfTurn.continuous)
  let e₀ : Icc (0 : ℝ) (Real.pi / 3) ≃ Icc (2 : ℝ) (13 / 5) :=
    Equiv.ofBijective (fun t => ⟨turnX t, turnX_mem t.2⟩)
      ⟨fun a b hab => Subtype.ext (turnX_strictAntiOn.injOn a.2 b.2 (congrArg Subtype.val hab)),
        fun y => by
          obtain ⟨t, ht, he⟩ := hsurj y.2
          exact ⟨⟨t, ht⟩, Subtype.ext he⟩⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := e₀)
    ((hcont.comp continuous_subtype_val).subtype_mk _)
  let inv : ℝ → ℝ := fun s => (e.symm (projIcc 2 (13 / 5) (by norm_num) s) : ℝ)
  have hinv : Continuous inv :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hmem : ∀ s, inv s ∈ Icc 0 (Real.pi / 3) := fun s => (e.symm _).2
  have hX : ∀ s ∈ Icc (2 : ℝ) (13 / 5), turnX (inv s) = s := fun s hs => by
    have := congrArg Subtype.val (e.apply_symm_apply (projIcc 2 (13 / 5) (by norm_num) s))
    rw [projIcc_of_mem _ hs] at this
    simp only [inv, projIcc_of_mem _ hs]
    exact this
  have hinvX : ∀ t ∈ Icc 0 (Real.pi / 3), inv (turnX t) = t := fun t ht =>
    turnX_strictAntiOn.injOn (hmem _) ht (hX _ (turnX_mem ht))
  have hH : Continuous turnH := continuous_fst.comp contDiff_halfTurn.continuous
  have hY : Continuous turnY :=
    Complex.continuous_im.comp (continuous_snd.comp contDiff_halfTurn.continuous)
  have h2 : inv 2 = Real.pi / 3 := by
    have := hinvX (Real.pi / 3) (right_mem_Icc.2 h0)
    rwa [turnX_zero_and_pi_div_three.2] at this
  refine ⟨fun b s => (if b then 1 else -1) * turnH (inv s),
    fun b s => (if b then 1 else -1) * turnY (inv s), fun b => ⟨?_, ?_⟩, fun b => ?_,
    fun b s _ => ?_, fun s _ => ?_, ?_⟩
  · exact (continuous_const.mul (hH.comp hinv)).continuousOn
  · exact (continuous_const.mul (hY.comp hinv)).continuousOn
  · obtain ⟨e1, e2⟩ : turnH (Real.pi / 3) = 0 ∧ turnY (Real.pi / 3) = Real.sqrt 3 := by
      have := halfTurn_eq_stdTube (t := Real.pi / 3) ⟨le_rfl, by linarith⟩
      obtain ⟨a1, -, a3⟩ := stdTube_coords (Real.pi / 3) 0
      constructor
      · rw [show turnH (Real.pi / 3) = _ from congrArg Prod.fst this, a1,
          show 3 * (Real.pi / 3) = Real.pi by ring, Real.sin_pi]
        simp
      · rw [show turnY (Real.pi / 3) = _ from congrArg (fun q : ℝ × ℂ => q.2.im) this, a3,
          Real.sin_pi_div_three]
        simp
        ring
    simp only [h2, e1, e2]
    cases b <;> simp
  · have := abs_turnH_le (inv s)
    cases b <;> simp <;> linarith
  · obtain ⟨a, b⟩ := turnY_mem (hmem s)
    exact ⟨⟨by simpa using a, by simpa using b⟩, ⟨by simpa using b, by simpa using a⟩⟩
  · ext p
    simp only [thetaStrands, mem_image, mem_union, mem_iUnion]
    constructor
    · rintro ⟨t, ht | ht, rfl⟩
      · refine ⟨true, turnX t, turnX_mem ht, ?_⟩
        simp [hinvX t ht, halfTurn]
      · have ht' : 2 * Real.pi - t ∈ Icc 0 (Real.pi / 3) :=
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨false, turnX (2 * Real.pi - t), turnX_mem ht', ?_⟩
        have e := halfTurn_two_pi_sub (2 * Real.pi - t)
        rw [sub_sub_cancel] at e
        simp [hinvX _ ht', e]
    · rintro ⟨b, s, hs, rfl⟩
      cases b
      · refine ⟨2 * Real.pi - inv s, Or.inr ⟨by linarith [(hmem s).2], by linarith [(hmem s).1]⟩,
          ?_⟩
        rw [halfTurn_two_pi_sub, hX s hs]
        simp
      · refine ⟨inv s, Or.inl (hmem s), ?_⟩
        simp [halfTurn, hX s hs]

/-- The half turn is the part of the Borromean ring in the disc followed by the two strands. -/
theorem image_halfTurn_eq_union :
    halfTurn '' Icc 0 (2 * Real.pi) =
      (fun t : ℝ => ((stdTube (t, 0)).1, (stdTube (t, 0)).2)) ''
        Icc (Real.pi / 3) (5 * Real.pi / 3) ∪ thetaStrands := by
  have hπ := Real.pi_pos
  have e : (fun t : ℝ => ((stdTube (t, 0)).1, (stdTube (t, 0)).2)) ''
      Icc (Real.pi / 3) (5 * Real.pi / 3) = halfTurn '' Icc (Real.pi / 3) (5 * Real.pi / 3) := by
    refine image_congr fun t ht => ?_
    simp [halfTurn_eq_stdTube ht]
  rw [e, thetaStrands, ← image_union]
  congr 1
  ext t
  simp only [mem_union, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total t (Real.pi / 3) with h | h
    · exact Or.inr (Or.inl ⟨h1, h⟩)
    rcases le_total t (5 * Real.pi / 3) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr ⟨h', h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

/-- Each component of the link along the theta graph is the union of the pieces at the two ends of
its edge. -/
theorem range_sphereThetaLink_eq_iUnion (i : Fin 3) :
    range (sphereThetaLink i) = ⋃ x ∈ {x | (thetaEnds x).1 = i},
      (modelToSphere ∘ thetaChart (endConstituent x)) '' (slotRot (endSlot x) ''
        ((fun t : ℝ => ((stdTube (t, 0)).1, (stdTube (t, 0)).2)) ''
          Icc (Real.pi / 3) (5 * Real.pi / 3) ∪ thetaStrands)) := by
  rw [range_sphereThetaLink, image_halfTurn_eq_union]
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hp⟩
    exact ⟨Sum.inr (Sum.inr ((if v then 1 else 0 : Fin 2), i)), rfl, hp⟩
  · rintro ⟨x, hx, hp⟩
    rcases x with l | d | ⟨v, k⟩
    · exact l.elim0
    · exact d.elim0
    · obtain rfl : k = i := hx
      obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then 1 else 0 : Fin 2) = v := by
        rcases Fin.exists_fin_two.1 ⟨(v : Fin 2), rfl⟩ with h | h
        · exact ⟨false, h.symm⟩
        · exact ⟨true, h.symm⟩
      exact ⟨b, hp⟩

end Clasper
