import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkPieces
import Canon.Lemmas.DefectTQFT.Gray.Rigid.LineTrack

/-!
# Motions of straight diagrams keep the marks

A track of the plane that keeps finitely many vertical lines, run through in any piecewise affine
time along the last coordinate, is a homeomorphism of space. It keeps every picture whose marks
depend only on the position of the first coordinate among the lines.

## Main definitions and results

* `DefectTQFT.IsLineTrack.motion`: the homeomorphism of space.
* `DefectTQFT.IsLineTrack.mark_motion`, `DefectTQFT.IsLineTrack.keepsMarks_motion`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {g : ℝ × ℝ → ℝ × ℝ} {C : Set ℝ} {a b : ℝ} {T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
  {τ : ℝ → ℝ}

/-- The track `T` run through in the time `τ` along the last coordinate, as a map of space. -/
def motionMap (T : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ) (τ : ℝ → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(T ((q 0, q 1), τ (q 2))).1.1, (T ((q 0, q 1), τ (q 2))).1.2, q 2]

theorem isPiecewiseAffine_motionMap {S : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ} (hS : IsPiecewiseAffine S)
    (hτ : IsPiecewiseAffine τ) : IsPiecewiseAffine (motionMap S τ) := by
  have h : IsPiecewiseAffine fun q : Fin 3 → ℝ => (S ((q 0, q 1), τ (q 2))).1 :=
    IsPiecewiseAffine.fst.comp (hS.comp (((IsPiecewiseAffine.id.apply 0).prodMk
      (IsPiecewiseAffine.id.apply 1)).prodMk (hτ.comp (IsPiecewiseAffine.id.apply 2))))
  refine IsPiecewiseAffine.pi fun i => ?_
  fin_cases i
  · exact IsPiecewiseAffine.fst.comp h
  · exact IsPiecewiseAffine.snd.comp h
  · exact IsPiecewiseAffine.id.apply 2

/-- Inverse maps that keep time give inverse motions. -/
theorem motionMap_motionMap {S S' : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ} (ht : ∀ z, (S z).2 = z.2)
    (hi : ∀ z, S' (S z) = z) (q : Fin 3 → ℝ) : motionMap S' τ (motionMap S τ q) = q := by
  have e : ((((S ((q 0, q 1), τ (q 2))).1.1, (S ((q 0, q 1), τ (q 2))).1.2), τ (q 2)) :
      (ℝ × ℝ) × ℝ) = S ((q 0, q 1), τ (q 2)) := Prod.ext rfl (ht ((q 0, q 1), τ (q 2))).symm
  funext i
  fin_cases i <;> simp [motionMap, e, hi]

namespace IsLineTrack

/-- The inverse of a track keeps the time. -/
theorem time_symm (hT : IsLineTrack g C a b T) (z : (ℝ × ℝ) × ℝ) : (T.symm z).2 = z.2 := by
  rw [← hT.time (T.symm z), T.apply_symm_apply]

/-- A track run through in time along the last coordinate. -/
def motion (hT : IsLineTrack g C a b T) (hτ : IsPiecewiseAffine τ) :
    (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := motionMap T τ
  invFun := motionMap T.symm τ
  left_inv := motionMap_motionMap hT.time T.symm_apply_apply
  right_inv := motionMap_motionMap hT.time_symm T.apply_symm_apply
  continuous_toFun := (isPiecewiseAffine_motionMap hT.isPiecewiseAffine hτ).continuous
  continuous_invFun := (isPiecewiseAffine_motionMap hT.isPiecewiseAffine_symm hτ).continuous

variable (hT : IsLineTrack g C a b T) (hτ : IsPiecewiseAffine τ)

include hT

/-- Off the rectangle nothing moves. -/
theorem motion_outside {q : Fin 3 → ℝ} (hq : q 0 ∉ Ioo a b ∨ q 1 ∉ Ioo 0 1) :
    hT.motion hτ q = q := by
  funext i
  have := hT.outside (q 0, q 1) hq (τ (q 2))
  fin_cases i <;> simp [motion, motionMap, this]

/-- Before time zero nothing moves. -/
theorem motion_of_nonpos {q : Fin 3 → ℝ} (hq : τ (q 2) ≤ 0) : hT.motion hτ q = q := by
  funext i
  have := hT.start (q 0, q 1) (τ (q 2)) hq
  fin_cases i <;> simp [motion, motionMap, this]

/-- From time one on the final stage is reached. -/
theorem motion_of_one_le {q : Fin 3 → ℝ} (hq : 1 ≤ τ (q 2)) :
    hT.motion hτ q = ![(g (q 0, q 1)).1, (g (q 0, q 1)).2, q 2] := by
  have := hT.stop (q 0, q 1) (τ (q 2)) hq
  show motionMap T τ q = _
  simp [motionMap, this]

/-- The positions among the lines are kept. -/
theorem motion_compare {c : ℝ} (hc : c ∈ C) (q : Fin 3 → ℝ) :
    (hT.motion hτ q 0 < c ↔ q 0 < c) ∧ (c < hT.motion hτ q 0 ↔ c < q 0) := by
  let F : ℝ → ℝ := fun s => (T ((q 0, q 1), s)).1.1
  have hF : Continuous F := continuous_fst.comp (continuous_fst.comp
    (T.continuous.comp (continuous_const.prodMk continuous_id)))
  have hiff : ∀ s, F s = c ↔ q 0 = c := fun s => hT.apply_fst_eq_iff hc _ s
  have e₀ : F (min 0 (τ (q 2))) = q 0 := by
    simp only [F, hT.start _ _ (min_le_left 0 (τ (q 2)))]
  show (F (τ (q 2)) < c ↔ q 0 < c) ∧ (c < F (τ (q 2)) ↔ c < q 0)
  rcases lt_trichotomy (q 0) c with h | h | h
  · have : F (τ (q 2)) < c := by
      by_contra hn
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc (min_le_right 0 (τ (q 2))) hF.continuousOn
        (show c ∈ Icc (F (min 0 (τ (q 2)))) (F (τ (q 2))) from ⟨e₀ ▸ h.le, not_lt.1 hn⟩)
      exact h.ne ((hiff r).1 hr)
    exact ⟨iff_of_true this h, iff_of_false this.not_gt h.not_gt⟩
  · have := (hiff (τ (q 2))).2 h
    simp [this, h]
  · have : c < F (τ (q 2)) := by
      by_contra hn
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (min_le_right 0 (τ (q 2))) hF.continuousOn
        (show c ∈ Icc (F (τ (q 2))) (F (min 0 (τ (q 2)))) from ⟨not_lt.1 hn, e₀ ▸ h.le⟩)
      exact h.ne' ((hiff r).1 hr)
    exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩

variable {L : Fin 4 → Type u} {d : ℝ → Mark L}
  (hd : ∀ x x', (∀ c ∈ C, (x < c ↔ x' < c) ∧ (c < x ↔ c < x')) → d x = d x')

include hd in
/-- Marks which depend on the position among the lines only are kept. -/
theorem mark_motion (q : Fin 3 → ℝ) : d (hT.motion hτ q 0) = d (q 0) :=
  hd _ _ fun _ hc => hT.motion_compare hτ hc q

include hd in
/-- Such pictures keep their marks and orientations. -/
theorem keepsMarks_motion (hC : C.Finite)
    (hs : ∀ x, d x ∈ range Mark.bulk ∨ x ∈ C ∧ d x ∈ range Mark.surface)
    {X : Set (Fin 3 → ℝ)} (hX : MapsTo (hT.motion hτ) X X)
    (hvol : IsVolume X (markLabel fun q => d (q 0)) (markVolume (fun q => d (q 0)) fun _ => [])) :
    KeepsMarks (hT.motion hτ) X (fun q => d (q 0)) fun q => d (q 0) := by
  refine keepsMarks_of_pieces (isPiecewiseAffine_motionMap hT.isPiecewiseAffine hτ)
    (isPiecewiseAffine_motionMap hT.isPiecewiseAffine_symm hτ) hX
    (fun v _ => congrArg Mark.stratum (hT.mark_motion hτ hd v)) hvol
    (U := {q | b < q 0}) (isOpen_lt continuous_const (continuous_apply 0))
    ⟨fun _ => b + 1, show b < b + 1 by linarith⟩
    (fun q hq => hT.motion_outside hτ (.inl fun h => lt_asymm hq h.2))
    (κ := Unit) (g := fun _ _ => 0) (fun _ => IsPiecewiseAffine.const 0) (fun _ _ => ⟨(), rfl⟩) ?_
  intro _ σ k q hσ hq h0
  rcases k with _ | k
  · simp [markVolume] at h0
  have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  set p := ∑ b, ((k : ℝ) + 1)⁻¹ • q b with hp
  have hsame : d ((∑ b, ((k : ℝ) + 1)⁻¹ • hT.motion hτ (q b)) 0) = d (p 0) := by
    rw [← (hq _ he).2.2.2]
    exact hT.mark_motion hτ hd p
  have onLine : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
      (∑ b, w b • q b) 0 ∈ C ∧ ∃ x, d ((∑ b, w b • q b) 0) = .surface x := fun w hw => by
    rcases hs ((∑ b, w b • q b) 0) with ⟨u, hu⟩ | ⟨hc, x, hx⟩
    · refine absurd ?_ hσ
      have h := (hq w hw).2.2.1
      rw [← hu] at h
      exact (congrArg Sigma.fst h).symm
    · exact ⟨hc, x, hx.symm⟩
  obtain ⟨hcC, x, hx⟩ := onLine _ he
  simp only [markVolume, List.append_nil] at h0 ⊢
  rw [← hp] at h0 hx hcC ⊢
  rw [hsame]
  rw [hx] at h0 ⊢
  rcases k with _ | _ | _ | k <;>
    first | (simp [Mark.orientValue, List.ofFn_succ] at h0; done) | skip
  -- the tuple lies on the line of its barycentre
  have hc : ∀ w ∈ stdSimplex ℝ (Fin (2 + 1)), (∑ b, w b • q b) 0 = p 0 := by
    intro w hw
    have hconn : IsPreconnected
        ((fun w : Fin (2 + 1) → ℝ => (∑ b, w b • q b) 0) '' stdSimplex ℝ (Fin (2 + 1))) :=
      (convex_stdSimplex ℝ _).isPreconnected.image _ (Continuous.continuousOn (by fun_prop))
    have hsub : (fun w : Fin (2 + 1) → ℝ => (∑ b, w b • q b) 0) ''
        stdSimplex ℝ (Fin (2 + 1)) ⊆ C := by
      rintro _ ⟨v, hv, rfl⟩
      exact (onLine v hv).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Icc_infinite h) (hC.subset ((hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨_, he, rfl⟩).trans hsub))
    · exact (Icc_infinite h) (hC.subset ((hconn.Icc_subset ⟨_, he, rfl⟩ ⟨w, hw, rfl⟩).trans hsub))
  -- along it the middle coordinate moves increasingly
  let G : ℝ → ℝ → ℝ := fun v z => (T ((p 0, v), τ z)).1.2
  have hG : ∀ z, StrictMono fun v => G v z := by
    intro z
    have hout : ∀ v, v ∉ Ioo (0 : ℝ) 1 → G v z = v := fun v hv => by
      simp only [G, hT.outside (p 0, v) (.inr hv) (τ z)]
    refine (((continuous_snd.comp (continuous_fst.comp (T.continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)))) :
      Continuous fun v => G v z).strictMono_of_inj fun v v' e => ?_).resolve_right fun hanti => ?_
    · have hl := hT.lines (p 0) hcC
      have e' : T ((p 0, v), τ z) = T ((p 0, v'), τ z) :=
        Prod.ext (Prod.ext ((hl v _).trans (hl v' _).symm) e)
          ((hT.time _).trans (hT.time ((p 0, v'), τ z)).symm)
      exact congrArg (fun w => w.1.2) (T.injective e')
    · have : G 1 z < G 0 z := hanti zero_lt_one
      rw [hout 0 (by simp), hout 1 (by simp)] at this
      linarith
  have hz : ∀ v, hT.motion hτ v 2 = v 2 := fun v => by
    show motionMap T τ v 2 = v 2
    simp [motionMap]
  have hmove : ∀ v : Fin 3 → ℝ, v 0 = p 0 → hT.motion hτ v 1 = G (v 1) (v 2) := fun v hv => by
    show motionMap T τ v 1 = _
    simp [motionMap, G, hv]
  have haff : ∀ w ∈ stdSimplex ℝ (Fin (2 + 1)),
      G (∑ a, w a * q a 1) (∑ a, w a * q a 2) = ∑ a, w a * hT.motion hτ (q a) 1 := by
    intro w hw
    have h := congrFun ((hq w hw).2.2.2) 1
    rw [hmove _ (hc w hw)] at h
    simpa [Finset.sum_apply] using h
  have key := mul_pos_of_monotone_coord
    (β := ![(q 2 2 - q 0 2) - (q 1 2 - q 0 2), -(q 2 2 - q 0 2), q 1 2 - q 0 2]) (hG _) haff
    (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three]; ring)
  simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, Pi.sub_apply, hz,
    show (Fin.succ 0 : Fin 3) = 1 from rfl,
    show (Fin.succ 0 : Fin 2).succ = (2 : Fin 3) from rfl] at h0 ⊢
  have hne := right_ne_zero_of_mul h0
  have hxx : (((x.2 : ℤ) : ℝ)) * ((x.2 : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∀ F : Fin (0 + 1 + 1 + 1) → ℝ, ∑ a, F a = F 0 + F 1 + F 2 := Fin.sum_univ_three
  rw [hsum, hsum] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  have := key fun h => hne (by linarith)
  nlinarith

end IsLineTrack

end DefectTQFT

end
