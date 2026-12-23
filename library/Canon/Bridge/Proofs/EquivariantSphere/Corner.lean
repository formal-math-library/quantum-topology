/-
What the corners between the marks of crossing chords cost.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Places
import Canon.Bridge.Proofs.SmithConjecture.Engine.Corner
import Canon.Bridge.Proofs.SmithConjecture.Engine.Separation

/-!
# Corners between marks

The cost of a corner grows with its arms and is proportional to them.  On a chord the marks next to
a crossing are at least the distance of the arcs away, and the arms to the ends are no longer than
the side of the triangle, so the corner between two marks costs at least the distance of the arcs
times the saving at the crossing.

## Main results

* `EquivariantSphere.exists_share_of_isMark`: marks are far from a crossing.
* `EquivariantSphere.isGainBound_of_saving`: a bound on the savings gives one on the gain.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} {F : Finset V} {X X' Z Z' p a b : V → ℝ}

variable [LinearOrder V] {K L : TetraComplex V} {P : K.Pattern} {Q : L.Pattern}
  {u w : Finset V × ℤ → ℝ} {x z : Finset V × ℤ} {d g : ℝ}

/-- A place has the coordinates of a point of the triangles at its edge. -/
theorem sum_place_eq_one (hu : IsPlacing P u) (hx : P.IsIncidence F x) :
    ∑ v ∈ F, place u x v = 1 := by
  rw [← Finset.sum_subset hx.2.2 fun v _ hv => (place_mem_cell hu hx.2.1).1 v hv]
  exact (place_mem_cell hu hx.2.1).2.2

/-- A mark other than the crossing is at least the share `d` of the way to an end. -/
theorem exists_share_of_isMark (hu : IsPlacing P u) (hsep : IsSeparated Q w d) (hd : 0 ≤ d)
    (hd₁ : d ≤ 1) (hx : P.IsIncidence F x) (hz : Q.IsIncidence F z)
    (hc : IsCrossing F (place u x) (place u (P.partner F x)) (place w z)
      (place w (Q.partner F z)) p)
    (hpos : 0 < saving F (place u x) (place u (P.partner F x)) (place w z)
      (place w (Q.partner F z)) p)
    (hm : IsMark Q w F (place u x) (place u (P.partner F x)) a) (hne : ∃ v ∈ F, a v ≠ p v) :
    ∃ X α, (X = place u x ∨ X = place u (P.partner F x)) ∧ d ≤ α ∧
      ∀ v ∈ F, a v = p v + α * (X v - p v) := by
  rcases hm with rfl | rfl | ⟨z', hz', ⟨α', α₀', α₁', eX'⟩, β', β₀', β₁', eZ'⟩
  · exact ⟨_, 1, Or.inl rfl, hd₁, fun v _ => by ring⟩
  · exact ⟨_, 1, Or.inr rfl, hd₁, fun v _ => by ring⟩
  have hc' := hc
  obtain ⟨⟨α, α₀, α₁, eX⟩, β, β₀, β₁, eZ⟩ := hc'
  have hαα : α' ≠ α := fun e => by
    obtain ⟨v, hv, hav⟩ := hne
    exact hav (by rw [eX' v hv, eX v hv, e])
  have hfar : z' ≠ z ∧ z' ≠ Q.partner F z := by
    by_contra hcon
    obtain ⟨γ, hγ⟩ : ∃ γ, ∀ v ∈ F,
        a v = (1 - γ) * place w z v + γ * place w (Q.partner F z) v := by
      rcases not_and_or.1 hcon with e | e <;> obtain rfl := not_not.1 e
      · exact ⟨β', eZ'⟩
      · refine ⟨1 - β', fun v hv => ?_⟩
        have := eZ' v hv
        rw [hz.partner_partner] at this
        linarith
    have hγβ : γ ≠ β := fun e => by
      obtain ⟨v, hv, hav⟩ := hne
      exact hav (by rw [hγ v hv, eZ v hv, e])
    refine hpos.not_ge (saving_nonpos_of_parallel hc (c := (α' - α) / (γ - β)) fun v hv => ?_)
    rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.2 hγβ)]
    linear_combination eZ v hv - hγ v hv + eX' v hv - eX v hv
  have hdist : d ≤ |α' - α| := by
    refine (hsep F z z' hz hz' hfar.1 hfar.2 β ⟨β₀.le, β₁.le⟩ β' ⟨β₀'.le, β₁'.le⟩).trans ?_
    rw [chordLength_congr (p := onArc Q w F z β) (q := onArc Q w F z' β') (p' := p) (q' := a)
      (fun v hv => (eZ v hv).symm) fun v hv => (eZ' v hv).symm]
    have e : faceVec F a - faceVec F p =
        (α' - α) • (faceVec F (place u (P.partner F x)) - faceVec F (place u x)) := by
      ext ⟨v, hv⟩
      simp [faceVec, eX' v hv, eX v hv]
      ring
    rw [chordLength_comm, chordLength_eq_norm, e, norm_smul, Real.norm_eq_abs, mul_div_assoc,
      ← chordLength_eq_norm]
    exact mul_le_of_le_one_right (abs_nonneg _) (chordLength_le_one
      (fun v _ => (place_mem_cell hu hx.partner.2.1).2.1 v)
      (fun v _ => (place_mem_cell hu hx.2.1).2.1 v) (sum_place_eq_one hu hx.partner)
      (sum_place_eq_one hu hx))
  rcases hαα.lt_or_gt with hl | hl
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hl)] at hdist
    refine ⟨_, (α - α') / α, Or.inl rfl, ?_, fun v hv => ?_⟩
    · rw [le_div_iff₀ α₀]
      nlinarith
    · rw [eX' v hv, eX v hv, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff α₀.ne']
      ring
  · rw [abs_of_pos (sub_pos.2 hl)] at hdist
    refine ⟨_, (α' - α) / (1 - α), Or.inr rfl, ?_, fun v hv => ?_⟩
    · rw [le_div_iff₀ (sub_pos.2 α₁)]
      nlinarith
    · rw [eX' v hv, eX v hv, div_mul_eq_mul_div, ← sub_eq_iff_eq_add',
        eq_div_iff (sub_pos.2 α₁).ne']
      ring

/-- **A bound on the savings gives a gain bound**: if the arcs of each pattern keep the distance
`d`, then a corner between marks costs at least `d` times the saving at the crossing. -/
theorem isGainBound_of_saving (hu : IsPlacing P u) (hw : IsPlacing Q w)
    (hP : IsSeparated P u d) (hQ : IsSeparated Q w d) (hd : 0 < d) (hd₁ : d ≤ 1) (hg : 0 < g)
    (h : ∀ F x z p, CrossAt P u Q w F x z p →
      g ≤ d * saving F (place u x) (place u (P.partner F x)) (place w z)
        (place w (Q.partner F z)) p) :
    IsGainBound P u Q w g := by
  intro F x z p hp a ha hap b hb hbp
  have hle := h F x z p hp
  obtain ⟨hx, hz, hc⟩ := hp
  have hpos := pos_of_mul_pos_right (hg.trans_le hle) hd.le
  obtain ⟨X, α, hX, hα, ea⟩ := exists_share_of_isMark hu hQ hd.le hd₁ hx hz hc hpos ha hap
  obtain ⟨Z, β, hZ, hβ, eb⟩ := exists_share_of_isMark hw hP hd.le hd₁ hz hx
    ⟨hc.mem_snd, hc.mem_fst⟩ (saving_swap.symm ▸ hpos) hb hbp
  refine hle.trans ((mul_le_mul_of_nonneg_left ?_ hd.le).trans
    (mul_cornerCost_le hd.le hα hβ ea eb))
  unfold saving
  rcases hX with rfl | rfl <;> rcases hZ with rfl | rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end EquivariantSphere

end
