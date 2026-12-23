import Canon.CobordismGeneral.Generation.Proofs.Models.BirthCritical
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.FoldData
import Canon.CobordismGeneral.Generation.Proofs.Models.MarkedData
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The critical points of the models of births and their classes

In a model of a birth of upper index `i + 1` with the standard frame and the vectors of the
framing for labels, the critical points of the last time on a member are on the axis of the
profile, one at each critical value over the box, and their data are those of a fold with the
second derivative of the profile there, with cubic term on the kernel its third derivative times
the cube of the value of the last vector.  So the signs of these derivatives decide the classes
of the families.

## Main results

* `IsProfileModel.isFoldData_of_criticalChart`: the data.
* `IsProfileModel.hasCriticalPointsIn_of_axis_zero`: only critical values with zero over the box
  in the directions before matter.
* `IsProfileModel.hasCriticalPointsIn_isBeforeBirths`,
  `hasCriticalPointsIn_isInFiltration_succ`, `hasCriticalPointsIn_of_forall_deriv_ne`: membership.
* `IsProfileModel.not_hasCriticalPointsIn_of_axis`,
  `not_hasCriticalPointsIn_isBeforeBirths_of_axis`,
  `not_hasCriticalPointsIn_isInFiltration_of_axis`: a critical value outside a class.
-/

open CategoryTheory Set Function Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j i m : ℕ} {P : Type} [TopologicalSpace P] {μ : ℝ × P → ℝ}

variable (B : C(P, FramingSpace (i + 1) (j + 2)))

/-- On the axis the last time is the profile. -/
theorem profileTimes_last_of_axis {q : Coord (j + 2) × P}
    (hfix : frameProjection (B q.2).1 q.1 = q.1)
    (hl : ∀ a : Fin i, (B q.2).1 a.castSucc ⬝ᵥ q.1 = 0) :
    profileTimes (timedRows B) (foldProfile j μ) (modelForm B i) q (Fin.last (j + 1)) =
      μ ((B q.2).1 (Fin.last i) ⬝ᵥ q.1, q.2) := by
  have e : profileTimes (timedRows B) (foldProfile j μ) (modelForm B i) q (Fin.last (j + 1)) =
      μ ((B q.2).1 (Fin.last i) ⬝ᵥ q.1, q.2) -
        ∑ a : Fin (i + 1), if (a : ℕ) < i then ((B q.2).1 a ⬝ᵥ q.1) ^ 2 else 0 :=
    profileTimes_last_of_fixed B i.succ_pos hfix
  rw [e, Fin.sum_univ_castSucc]
  simp [hl]

/-- On the axis the differential of the last time is that of the profile. -/
theorem foldModel_deriv_last_of_axis (hμ : IsSmoothAlongFibres μ univ) {q : Coord (j + 2) × P}
    (hfix : frameProjection (B q.2).1 q.1 = q.1)
    (hl : ∀ a : Fin i, (B q.2).1 a.castSucc ⬝ᵥ q.1 = 0) (v : Coord (j + 2)) :
    profileDeriv (timedRows B) (foldProfile j μ) (modelForm B i) q v (Fin.last (j + 1)) =
      (B q.2).1 (Fin.last i) ⬝ᵥ v *
        deriv (fun t ↦ μ (t, q.2)) ((B q.2).1 (Fin.last i) ⬝ᵥ q.1) := by
  have e : profileDeriv (timedRows B) (foldProfile j μ) (modelForm B i) q v (Fin.last (j + 1)) =
      (B q.2).1 (Fin.last i) ⬝ᵥ v *
          deriv (fun t ↦ μ (t, q.2)) ((B q.2).1 (Fin.last i) ⬝ᵥ q.1) +
        2 * modelBilin i (B q.2).1 q.1 v :=
    foldModel_deriv_last hμ B i.succ_pos q v
  rw [e, modelBilin_apply, hfix, sub_self, zero_dotProduct, Fin.sum_univ_castSucc]
  simp [hl]

/-- **The critical points are on the axis.** -/
theorem critical_foldModel (hμ : IsSmoothAlongFibres μ univ) {q : Coord (j + 2) × P}
    (hq : ∀ v, profileDeriv (timedRows B) (foldProfile j μ) (modelForm B i) q v
      (Fin.last (j + 1)) = 0) :
    frameProjection (B q.2).1 q.1 = q.1 ∧ (∀ a : Fin i, (B q.2).1 a.castSucc ⬝ᵥ q.1 = 0) ∧
      deriv (fun t ↦ μ (t, q.2)) ((B q.2).1 (Fin.last i) ⬝ᵥ q.1) = 0 := by
  obtain ⟨v, -, hv⟩ | ⟨hfix, hl⟩ := exists_moving_vector hμ B i.succ_pos q (i + 1)
  · exact absurd (hq v) hv
  have hl' : ∀ a : Fin i, (B q.2).1 a.castSucc ⬝ᵥ q.1 = 0 := fun a ↦
    hl a.castSucc a.castSucc.2 a.2
  refine ⟨hfix, hl', ?_⟩
  obtain ⟨v, -, hv⟩ := exists_framing_values (B q.2) (Pi.single (Fin.last i) 1)
  have e := foldModel_deriv_last_of_axis B hμ hfix hl' v
  rw [hq v, hv, Pi.single_eq_same, one_mul] at e
  exact e.symm

variable {k : Fin (j + 2) → ℕ} {D : MovingGrid P k} {o : Option (Fin m)} [T2Space P]
  (h : IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B i)
    (standardFrame (j + 1) P) o)
  (hμ : IsSmoothAlongFibres μ univ)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

namespace IsProfileModel

include h hμ

/-- **The data of a critical chart of a model of a birth.** It lies at a critical value of the
profile over the box, with the data of a fold. -/
theorem isFoldData_of_criticalChart
    (p : (h.family (framingLabel B).continuous.continuousOn g).family.total)
    {c : Coord (j + 2) → Ambient (j + 2)}
    (hc : IsFrameChart (fibre (h.family (framingLabel B).continuous.continuousOn g).family.total
      p.1.2) p.1.1 (value (h.family (framingLabel B).continuous.continuousOn g) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0)
    {l : Fin o.toList.length} {u : Coord (j + 2)}
    (hu : profileTimes (timedRows B) (foldProfile j μ) (modelForm B i) (u, g p.1.2) ∈
      D.span (g p.1.2))
    (he : (profilePatches (timedRows B) (foldProfile j μ) (modelForm B i) D
      (standardFrame (j + 1) P) o).point l (u, g p.1.2) = p.1.1) :
    (frameProjection (B (g p.1.2)).1 u = u ∧
        (∀ b : Fin i, (B (g p.1.2)).1 b.castSucc ⬝ᵥ u = 0) ∧
        deriv (fun t ↦ μ (t, g p.1.2)) ((B (g p.1.2)).1 (Fin.last i) ⬝ᵥ u) = 0) ∧
      IsFoldData (B (g p.1.2)).1
          (deriv (deriv fun t ↦ μ (t, g p.1.2)) ((B (g p.1.2)).1 (Fin.last i) ⬝ᵥ u))
          (criticalData c (value (h.family (framingLabel B).continuous.continuousOn g) p).2) ∧
      ∀ x, (∀ y, (criticalData c
          (value (h.family (framingLabel B).continuous.continuousOn g) p).2).hessian x y = 0) →
        (criticalData c (value (h.family (framingLabel B).continuous.continuousOn g) p).2).cubic x =
          ((B (g p.1.2)).1 (Fin.last i) ⬝ᵥ x) ^ 3 *
            iteratedDeriv 3 (fun t ↦ μ (t, g p.1.2)) ((B (g p.1.2)).1 (Fin.last i) ⬝ᵥ u) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.data_of_criticalChart (tag := fun _ ↦ framingLabel B)
    (fun _ ↦ (framingLabel B).continuous.continuousOn) g p hc hcrit hu he
  set s := g p.1.2
  have hrow : ∀ v, timedRows B s v (Fin.last j) = (B s).1 (Fin.last i) ⬝ᵥ v := fun v ↦
    timedRow_apply_row _ v (by simp only [Fin.val_last]; omega)
  refine ⟨critical_foldModel B hμ (q := (u, s)) h₁,
    ⟨(B s).2, fun x y ↦ ?_, fun b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
  · refine (h₃ x y).trans ?_
    rw [fderiv_fderiv_foldProfile hμ]
    simp only [hrow, frameMap_standardFrame, modelForm_apply, modelBilin_comm i _ y x]
    ring
  · refine (congrFun h₂ _).trans ?_
    simp only [framingLabel, ContinuousMap.coe_mk, dif_pos b.2, Fin.eta]
  · refine (h₄ x hx).trans ?_
    let f : ℝ → ℝ := fun t ↦ μ (t, s)
    have hf : ContDiff ℝ 3 f :=
      contDiff_iff_contDiffAt.2 fun t ↦ (hμ.1 (t, s) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    have e : (fun r : ℝ ↦ foldProfile j μ (timedRows B s u + r • timedRows B s
        (frameMap (standardFrame (j + 1) P (u, s)) x), s)) =
        fun r ↦ f ((B s).1 (Fin.last i) ⬝ᵥ u + (B s).1 (Fin.last i) ⬝ᵥ x * r) := funext fun r ↦ by
      simp only [foldProfile, Pi.add_apply, Pi.smul_apply, hrow, frameMap_standardFrame, f,
        smul_eq_mul, mul_comm r]
    rw [e, iteratedDeriv_comp_const_mul (f := fun z ↦ f ((B s).1 (Fin.last i) ⬝ᵥ u + z))
      (hf.comp (contDiff_const.add contDiff_id)), iteratedDeriv_comp_const_add]
    simp [f]

/-- **Membership from the critical values over the box with zero in front.** -/
theorem hasCriticalPointsIn_of_axis_zero {Q : CriticalData (j + 2) → Prop}
    (hQ : o.isSome → ∀ s X,
      (∀ r : Fin (j + 2), (r : ℕ) < j →
        (0 : ℝ) ∈ Ioo (D.lo r 0 (g s)) (D.hi r (Fin.last _) (g s))) →
      X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X = 0 → ∀ J : CriticalData (j + 2),
        IsFoldData (B (g s)).1 (deriv (deriv fun t ↦ μ (t, g s)) X) J →
        (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x =
          ((B (g s)).1 (Fin.last i) ⬝ᵥ x) ^ 3 * iteratedDeriv 3 (fun t ↦ μ (t, g s)) X) → Q J) :
    HasCriticalPointsIn Q (h.family (framingLabel B).continuous.continuousOn g) := by
  intro p c hc hcrit
  obtain ⟨l, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p.1).1 p.2
  obtain ⟨⟨hfix, hl, hd⟩, hJ, hcub⟩ := h.isFoldData_of_criticalChart B hμ g p hc hcrit hu he
  refine hQ ?_ p.1.2 _ (fun r hr ↦ ?_) ?_ ?_ hd _ hJ hcub
  · cases o with
    | none => exact absurd (show (l : ℕ) < 0 from l.2) (Nat.not_lt_zero _)
    | some b => rfl
  · have := hu r
    rw [show r = Fin.castSucc ⟨r, by omega⟩ from rfl] at this ⊢
    rwa [profileTimes_castSucc, timedRows_apply, timedRow_apply,
      show (if h : j + 1 ≤ r + (i + 1) then
          (B (g p.1.2)).1 ⟨r + (i + 1) - (j + 1), by omega⟩ ⬝ᵥ u else 0) = 0 by
        split_ifs with hc
        · exact hl ⟨r + (i + 1) - (j + 1), by omega⟩
        · rfl] at this
  · have := hu (Fin.last j).castSucc
    rwa [profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (i := Fin.last i) _ u (by simp only [Fin.val_last]; omega)] at this
  · have := hu (Fin.last (j + 1))
    rwa [profileTimes_last_of_axis B (q := (u, g p.1.2)) hfix hl] at this

/-- **Membership from the critical values over the box.** A class which holds the data of the
folds at the critical values of the profile over the box holds the family. -/
theorem hasCriticalPointsIn_of_axis {Q : CriticalData (j + 2) → Prop}
    (hQ : ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X = 0 → ∀ J : CriticalData (j + 2),
        IsFoldData (B (g s)).1 (deriv (deriv fun t ↦ μ (t, g s)) X) J →
        (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x =
          ((B (g s)).1 (Fin.last i) ⬝ᵥ x) ^ 3 * iteratedDeriv 3 (fun t ↦ μ (t, g s)) X) → Q J) :
    HasCriticalPointsIn Q (h.family (framingLabel B).continuous.continuousOn g) :=
  h.hasCriticalPointsIn_of_axis_zero B hμ g fun _ s X _ hX hT ↦ hQ s X hX hT

/-- Without critical values over the box every class holds the family. -/
theorem hasCriticalPointsIn_of_forall_deriv_ne {Q : CriticalData (j + 2) → Prop}
    (hd : ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X ≠ 0) :
    HasCriticalPointsIn Q (h.family (framingLabel B).continuous.continuousOn g) :=
  h.hasCriticalPointsIn_of_axis B hμ g fun s X hX hT hd' ↦ absurd hd' (hd s X hX hT)

/-- **Nondegenerate critical values over the box give the middle of the step.** -/
theorem hasCriticalPointsIn_isBeforeBirths
    (hd : ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X = 0 → deriv (deriv fun t ↦ μ (t, g s)) X ≠ 0) :
    HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths (i + 1))
      (h.family (framingLabel B).continuous.continuousOn g) :=
  h.hasCriticalPointsIn_of_axis B hμ g fun s X hX hT hd' _ hJ _ ↦
    (hd s X hX hT hd').lt_or_gt.elim (fun hc ↦ (hJ.isMorse_of_neg hc).isBeforeBirths le_rfl)
      fun hc ↦ (hJ.isMorse_of_pos hc).isBeforeBirths i.le_succ

/-- **Folds over the box give the end of the step.** -/
theorem hasCriticalPointsIn_isInFiltration_succ
    (hd : ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
        (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X = 0 → deriv (deriv fun t ↦ μ (t, g s)) X = 0 →
        0 < iteratedDeriv 3 (fun t ↦ μ (t, g s)) X) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (i + 2))
      (h.family (framingLabel B).continuous.continuousOn g) :=
  h.hasCriticalPointsIn_of_axis B hμ g fun s X hX hT hd' J hJ hcub ↦ by
    refine J.isInFiltration_succ.2 ?_
    rcases lt_trichotomy (deriv (deriv fun t ↦ μ (t, g s)) X) 0 with hc | hc | hc
    · exact Or.inl ⟨i + 1, le_rfl, hJ.isMorse_of_neg hc⟩
    · refine Or.inr ⟨i, i.lt_succ_self, hJ.isBirth hc fun v hv hl hpos ↦ ?_⟩
      rw [hcub v (hJ.hessian_eq_zero hc hv hl)]
      exact mul_pos (pow_pos hpos 3) (hd s X hX hT hd' hc)
    · exact Or.inl ⟨i, i.le_succ, hJ.isMorse_of_pos hc⟩

/-- **A critical value over the box outside a class.** When the times before the last two have
zero over the box, a critical value of the profile there whose data a class excludes keeps the
family out of it. -/
theorem not_hasCriticalPointsIn_of_axis {Q : CriticalData (j + 2) → Prop} (ho : o.isSome)
    {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hlow : ∀ r : Fin (j + 2), (r : ℕ) < j → (0 : ℝ) ∈ Ioo (D.lo r 0 (g s))
      (D.hi r (Fin.last _) (g s)))
    (hX : X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
      (D.hi (Fin.last j).castSucc (Fin.last _) (g s)))
    (hT : μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
      (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)))
    (hd : deriv (fun t ↦ μ (t, g s)) X = 0)
    (hQ : ∀ J : CriticalData (j + 2),
      IsFoldData (B (g s)).1 (deriv (deriv fun t ↦ μ (t, g s)) X) J → ¬ Q J) :
    ¬ HasCriticalPointsIn Q (h.family (framingLabel B).continuous.continuousOn g) := by
  intro hmem
  obtain ⟨u, hfix, hval⟩ := exists_framing_values (B (g s)) (Pi.single (Fin.last i) X)
  have hl : ∀ b : Fin i, (B (g s)).1 b.castSucc ⬝ᵥ u = 0 := fun b ↦ by
    rw [hval, Pi.single_eq_of_ne (Fin.castSucc_ne_last b)]
  have htop : (B (g s)).1 (Fin.last i) ⬝ᵥ u = X := by rw [hval, Pi.single_eq_same]
  have hu : profileTimes (timedRows B) (foldProfile j μ) (modelForm B i) (u, g s) ∈
      D.span (g s) := fun r ↦ by
    cases r using Fin.lastCases with
    | last =>
      rw [profileTimes_last_of_axis B (q := (u, g s)) hfix hl, htop]
      exact hT
    | cast r =>
      rw [profileTimes_castSucc, timedRows_apply]
      rcases (Nat.le_of_lt_succ r.2).lt_or_eq with hr | hr
      · have hz : timedRow (B (g s)).1 u r = 0 := by
          rw [timedRow_apply]
          split_ifs with hc
          · exact hl ⟨r + (i + 1) - (j + 1), by omega⟩
          · rfl
        exact hz ▸ hlow r.castSucc hr
      · obtain rfl : r = Fin.last j := Fin.ext hr
        rw [timedRow_apply_row (i := Fin.last i) _ u (by simp only [Fin.val_last]; omega), htop]
        exact hX
  have hcrit : ∀ v, profileDeriv (timedRows B) (foldProfile j μ) (modelForm B i) (u, g s) v
      (Fin.last (j + 1)) = 0 := fun v ↦ by
    rw [foldModel_deriv_last_of_axis B hμ (q := (u, g s)) hfix hl, htop, hd, mul_zero]
  have hpos : 0 < o.toList.length := by
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 ho
    simp
  obtain ⟨p, c, rfl, he, hc, hc₀⟩ := h.exists_criticalChart (tag := fun _ ↦ framingLabel B)
    (fun _ ↦ (framingLabel B).continuous.continuousOn) g ⟨0, hpos⟩ s hu hcrit
  obtain ⟨-, hJ, -⟩ := h.isFoldData_of_criticalChart B hμ g p hc hc₀ hu he
  exact hQ _ (htop ▸ hJ) (hmem p c hc hc₀)

/-- A degenerate critical value over the box keeps the family out of the middle of the step. -/
theorem not_hasCriticalPointsIn_isBeforeBirths_of_axis (ho : o.isSome)
    {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hlow : ∀ r : Fin (j + 2), (r : ℕ) < j → (0 : ℝ) ∈ Ioo (D.lo r 0 (g s))
      (D.hi r (Fin.last _) (g s)))
    (hX : X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
      (D.hi (Fin.last j).castSucc (Fin.last _) (g s)))
    (hT : μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
      (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)))
    (hd : deriv (fun t ↦ μ (t, g s)) X = 0) (hc : deriv (deriv fun t ↦ μ (t, g s)) X = 0) :
    ¬ HasCriticalPointsIn (fun J ↦ J.IsBeforeBirths (i + 1))
      (h.family (framingLabel B).continuous.continuousOn g) :=
  h.not_hasCriticalPointsIn_of_axis B hμ g ho hlow hX hT hd fun _ hJ ↦ hJ.not_isBeforeBirths hc

/-- A maximum or a degenerate critical value over the box keeps the family out of the filtration
at the upper index. -/
theorem not_hasCriticalPointsIn_isInFiltration_of_axis (ho : o.isSome)
    {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hlow : ∀ r : Fin (j + 2), (r : ℕ) < j → (0 : ℝ) ∈ Ioo (D.lo r 0 (g s))
      (D.hi r (Fin.last _) (g s)))
    (hX : X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
      (D.hi (Fin.last j).castSucc (Fin.last _) (g s)))
    (hT : μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
      (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)))
    (hd : deriv (fun t ↦ μ (t, g s)) X = 0) (hc : deriv (deriv fun t ↦ μ (t, g s)) X ≤ 0) :
    ¬ HasCriticalPointsIn (CriticalData.IsInFiltration (i + 1))
      (h.family (framingLabel B).continuous.continuousOn g) :=
  h.not_hasCriticalPointsIn_of_axis B hμ g ho hlow hX hT hd fun _ hJ ↦
    hc.lt_or_eq.elim hJ.not_isInFiltration fun hc₀ ⟨_, hl, hJ'⟩ ↦
      hJ.not_isBeforeBirths hc₀ (hl ▸ hJ'.isBeforeBirths)

end IsProfileModel

end CobordismGeneral.Generation
