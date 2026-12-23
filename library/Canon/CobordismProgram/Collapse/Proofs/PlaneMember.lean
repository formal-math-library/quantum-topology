import Canon.CobordismProgram.Collapse.Proofs.Foot
import Canon.CobordismProgram.Collapse.Proofs.Ladder
import Canon.CobordismProgram.Theta.Proofs.ThomDeformation
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStabilise

/-!
# Thom spaces to planes, compatibly with suspension

A point of the Thom space of the normal planes goes to the affine plane through the orthogonal
part of its stretched vector.  This carries raising to stabilising and scanning, exactly, and it
is joined to blowing up by the convex combinations of the two ways of stretching.

## Main definitions

* `CobordismProgram.Collapse.collapseAt`: the members along the interpolation.

## Main results

* `CobordismProgram.Collapse.isMember_collapseAt`
* `CobordismProgram.Collapse.collapseAt_zero`: it begins at blowing up.
* `CobordismProgram.Collapse.collapseAt_one_thomRaise`: its end commutes with suspension.
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Stages
  CobordismProgram.MadsenTillmann
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) {N : ℕ}

/-- The foot of a value and a vector: the part orthogonal to the plane of the combination of the
two stretched vectors. -/
def footAt (lam : ℝ) (y : PlaneValue (kind θ N) d) (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  ((1 - lam) • stretch 1 v + lam • footCoords v) -
    (euclideanPlaneMap θ N y).1 ((1 - lam) • stretch 1 v + lam • footCoords v)

/-- A foot is orthogonal to its plane. -/
theorem planeMap_footAt (lam : ℝ) (y : PlaneValue (kind θ N) d) (v : EuclideanSpace ℝ (Fin N)) :
    (euclideanPlaneMap θ N y).1 (footAt θ lam y v) = 0 := by
  rw [footAt, map_sub, grassmannian_apply_apply, sub_self]

/-- The pairing of a vector with its foot. -/
theorem inner_footAt (lam : ℝ) (y : PlaneValue (kind θ N) d) {v : EuclideanSpace ℝ (Fin N)}
    (hv : (euclideanPlaneMap θ N y).1 v = 0) :
    ⟪v, footAt θ lam y v⟫ = (1 - lam) * ⟪v, stretch 1 v⟫ + lam * ⟪v, footCoords v⟫ := by
  rw [footAt, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, (euclideanPlaneMap θ N y).2.1.isSelfAdjoint.star_eq,
    hv, inner_zero_left, sub_zero, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- The interpolated member of a point of the Thom space. -/
def collapseAt (lam : I) (x : ThomPlanes (euclideanPlaneMap θ N)) : Member (kind θ N) :=
  toMember (euclideanPlaneMap θ N)
    ((thomKey _ x).map fun a ↦ (a.1, footAt θ lam a.1 a.2))

/-- The base point gives the empty member. -/
theorem collapseAt_base (lam : I) : collapseAt θ (N := N) lam (thomBase _) = emptyMember _ :=
  rfl

variable {θ}

/-- Near the sphere the feet are long. -/
theorem exists_lt_norm_footAt (R : ℝ) : ∃ r < 1, ∀ (lam : I) (y : PlaneValue (kind θ N) d)
    (v : EuclideanSpace ℝ (Fin N)), (euclideanPlaneMap θ N y).1 v = 0 → ‖v‖ < 1 → r < ‖v‖ ^ 2 →
      R < ‖footAt θ lam y v‖ := by
  obtain ⟨c, hc, hcv⟩ := exists_one_sub_norm_sq_ge N R
  set S := 4 * (max R 0 + 1) ^ 2 with hS
  have hSpos : 0 < S := by positivity
  refine ⟨max (1 - c) (max (1 / 2) (1 - 1 / S)),
    max_lt (by linarith) (max_lt (by norm_num) (by linarith [div_pos one_pos hSpos])),
    fun lam y v hv hlt hr ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ : 1 - c < ‖v‖ ^ 2 ∧ 1 / 2 < ‖v‖ ^ 2 ∧ 1 - 1 / S < ‖v‖ ^ 2 :=
    ⟨(le_max_left _ _).trans_lt hr,
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr⟩
  have hv2 : ‖v‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
  have hb : R < ⟪v, footCoords v⟫ := not_le.1 fun h ↦ by linarith [hcv v hlt h]
  have ha : R < ⟪v, stretch 1 v⟫ := by
    rw [stretch, one_mul, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
      lt_div_iff₀ (Real.sqrt_pos.2 (by linarith))]
    have hsq : √(1 - ‖v‖ ^ 2) < 1 / (2 * (max R 0 + 1)) := by
      rw [Real.sqrt_lt' (by positivity), div_pow, one_pow,
        show (2 * (max R 0 + 1)) ^ 2 = S by rw [hS]; ring]
      linarith
    calc R * √(1 - ‖v‖ ^ 2) ≤ max R 0 * √(1 - ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max R 0 * (1 / (2 * (max R 0 + 1))) :=
          mul_le_mul_of_nonneg_left hsq.le (le_max_right _ _)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [le_max_right R 0]
      _ < ‖v‖ ^ 2 := hr₂
  have hin : R < ⟪v, footAt θ lam y v⟫ := by
    rw [inner_footAt θ _ y hv]
    nlinarith [lam.2.1, lam.2.2, mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 lam.2.2),
      mul_le_mul_of_nonneg_left hb.le lam.2.1]
  exact hin.trans_le ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hlt.le))

variable {P : Type} [TopologicalSpace P]

/-- The interpolated members form families of planes. -/
theorem isMember_collapseAt {f : P → ThomPlanes (euclideanPlaneMap θ N)} (hf : Continuous f)
    {τ : P → I} (hτ : Continuous τ) :
    (planeClass (kind θ N) d).IsMember fun p ↦ collapseAt θ (τ p) (f p) := by
  classical
  let L := euclideanPlaneMap θ N
  obtain ⟨a, ha, hkey⟩ := exists_thomData L
  have hr : Continuous fun s ↦ thomRadius L (f s) := (continuous_thomRadius L).comp hf
  let O : Set P := {s | thomRadius L (f s) < 1}
  let b : O → PlaneValue (kind θ N) d × EuclideanSpace ℝ (Fin N) := fun s ↦ a ⟨f s.1, s.2⟩
  have hb : Continuous b := ha.comp ((hf.comp continuous_subtype_val).subtype_mk _)
  have hspec : ∀ s : O, (L (b s).1).1 (b s).2 = 0 ∧ ‖(b s).2‖ = thomRadius L (f s) := fun s ↦
    (thomKey_spec L _).2.2 _ (hkey ⟨f s.1, s.2⟩)
  have hlt : ∀ s : O, ‖(b s).2‖ < 1 := fun s ↦ (hspec s).2 ▸ s.2
  let w : O → EuclideanSpace ℝ (Fin N) := fun s ↦ footAt θ (τ s.1) (b s).1 (b s).2
  have hw : Continuous w := by
    have hl : Continuous fun s : O ↦ ((τ s.1 : I) : ℝ) :=
      continuous_subtype_val.comp (hτ.comp continuous_subtype_val)
    have hu : Continuous fun s : O ↦ (1 - ((τ s.1 : I) : ℝ)) • stretch 1 (b s).2 +
        ((τ s.1 : I) : ℝ) • footCoords (b s).2 :=
      ((continuous_const.sub hl).smul (continuousOn_stretch.comp_continuous
        (continuous_const.prodMk (continuous_snd.comp hb)) fun s ↦ by
          show (1 : ℝ) * ‖(b s).2‖ ^ 2 < 1
          rw [one_mul]
          exact pow_lt_one₀ (norm_nonneg _) (hlt s) two_ne_zero)).add
        (hl.smul (continuous_footCoords (continuous_snd.comp hb) hlt))
    exact hu.sub
      ((continuous_subtype_val.comp (L.continuous.comp (continuous_fst.comp hb))).clm_apply hu)
  have heq : (fun p ↦ collapseAt θ (τ p) (f p)) = planeData L O (fun s ↦ (b s).1) w := by
    funext s
    by_cases hs : s ∈ O
    · rw [collapseAt, hkey ⟨f s, hs⟩, planeData, dif_pos hs]
      rfl
    · rw [collapseAt, Option.not_isSome_iff_eq_none.1 fun h ↦ hs ((thomKey_spec L _).1.2 h),
        planeData, dif_neg hs]
      rfl
  rw [heq]
  refine planeClass_isMember_planeData (isPlaneMap_planeMap θ _)
    (isOpen_lt hr continuous_const) (continuous_fst.comp hb) hw
    (fun s ↦ planeMap_footAt θ _ _ _) fun s hs R ↦ ?_
  obtain ⟨r, hr1, hrv⟩ := exists_lt_norm_footAt (θ := θ) (N := N) R
  have hs1 : thomRadius L (f s) = 1 := le_antisymm (thomKey_spec L _).2.1 (not_lt.1 hs)
  filter_upwards [continuous_const.continuousAt.eventually_lt (hr.pow 2).continuousAt
    (show r < thomRadius L (f s) ^ 2 by rw [hs1, one_pow]; exact hr1)] with s' hs' h
  exact hrv (τ s') _ _ (hspec ⟨s', h⟩).1 (hlt ⟨s', h⟩) (by rw [(hspec ⟨s', h⟩).2]; exact hs')

variable (θ)

/-- The interpolation begins at blowing up. -/
theorem collapseAt_zero (x : ThomPlanes (euclideanPlaneMap θ N)) :
    collapseAt θ 0 x = blowUp _ x := by
  rw [collapseAt, blowUp]
  rcases hk : thomKey (euclideanPlaneMap θ N) x with _ | a
  · rfl
  · have hn : (1 : ℝ) * ‖a.2‖ ^ 2 < 1 := by
      rw [one_mul]
      exact pow_lt_one₀ (norm_nonneg _) (norm_lt_one_of_mem_thomKey hk) two_ne_zero
    simp only [Option.map_some, expandData, hn, if_true]
    have h0 := ((thomKey_spec _ x).2.2 a hk).1
    congr 3
    simp [footAt, stretch, map_smul, h0]

/-- The end of the interpolation carries raising to stabilising and scanning. -/
theorem collapseAt_one_thomRaise (u : I) (x : ThomPlanes (euclideanPlaneMap θ N)) :
    collapseAt θ 1 (thomRaise θ N (u, x)) = stepMember θ N u (collapseAt θ 1 x) := by
  by_cases hu : (u : ℝ) ∈ Ioo 0 1
  · induction x using Quot.ind with
    | mk z =>
      rcases z with p | e
      · show toMember _ ((thomKey _ (thomMk _ (raiseDisc θ N (u, p)))).map _) =
          stepMember θ N u (toMember _ ((thomKey _ (thomMk _ p)).map _))
        rw [thomKey_thomMk, thomKey_thomMk]
        by_cases hp : ‖p.1.2‖ < 1
        · have hlt : ‖raiseVector u p.1.2‖ < 1 := by
            nlinarith [norm_raiseVector_sq u p.1.2, norm_nonneg (raiseVector u p.1.2),
              mul_pos (sub_sq_pos hu) (show 0 < 1 - ‖p.1.2‖ ^ 2 by
                nlinarith [norm_nonneg p.1.2])]
          simp only [hp, if_true, Option.map_some, raiseDisc, ContinuousMap.coe_mk, hlt, toMember,
            stepMember, stabilise, pushMember_planeMember, scan, if_pos hu,
            translate_planeMember _ _ _ (planeMap_planeValueSucc_axis p.1.1 (speed u))]
          congr 1
          simp only [footAt, Icc.coe_one, sub_self, zero_smul, zero_add, one_smul,
            footCoords_raiseVector _ hu, map_add, planeMap_planeValueSucc_axis p.1.1 (speed u),
            planeMap_planeValueSucc, projSucc_inclSucc, map_sub, add_zero]
          abel
        · have h := (norm_raiseVector_le u p.2.2).2 (.inl (le_antisymm p.2.2 (not_lt.1 hp)))
          simp [hp, raiseDisc, h, toMember, stepMember_emptyMember]
      · exact (stepMember_emptyMember θ N u).symm
  · rw [thomRaise_of_end]
    · exact (if_neg hu).symm
    · rcases eq_or_lt_of_le u.2.1 with h | h
      · exact .inl (Subtype.ext h.symm)
      · exact .inr (Subtype.ext (le_antisymm u.2.2 (not_lt.1 fun h' ↦ hu ⟨h, h'⟩)))

end CobordismProgram.Collapse
