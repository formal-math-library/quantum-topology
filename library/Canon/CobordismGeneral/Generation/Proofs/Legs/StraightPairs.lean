import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandard
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# The Morse points of families of straight births

At a centre of a family of straight data the lower times are zero, the time before the last is a
critical point of the fold between its ends and the last time is the critical value.  A Morse
point of the upper index is the lower critical point: there the rows read are the framing and the
slot is given by the sides of the intervals.

## Main results

* `CobordismGeneral.Generation.StraightData.exists_axis_of_isCentre`: the times of a centre.
* `CobordismGeneral.Generation.StraightData.readAt_framingRows`: the framing read at a Morse point.
* `CobordismGeneral.Generation.StraightData.vertexMap_slotAt`, `colour_slotAt`: its slot.
-/

open Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Local (Index vertexMap)
open CobordismLow.Sites (slot slot_eq_one_iff HasTwoCriticalPoints)

noncomputable section

namespace CobordismGeneral.Generation.StraightData

section Times

variable {P : Type} [TopologicalSpace P] [T2Space P] {j i m : ℕ} {k : Fin (j + 2) → ℕ}
  (X : StraightData P k m (i + 1)) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) (x : (X.family g).family.total)

/-- **The times of a centre**: zero in the lower directions, a critical point of the fold between
its ends, and the critical value. -/
theorem exists_axis_of_isCentre (hx : IsCentre (X.family g) x.1.1 x.1.2) :
    ∃ c ∈ Ioo (X.left (g x.1.2)) (X.right (g x.1.2)),
      deriv (fun t ↦ X.profile (t, g x.1.2)) c = 0 ∧
        (∀ r : Fin (j + 2), (r : ℕ) < j → x.1.1.2 r = 0) ∧
        x.1.1.2 (Fin.last j).castSucc = c ∧
        x.1.1.2 (Fin.last (j + 1)) = X.profile (c, g x.1.2) := by
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ x).1 hx
  obtain ⟨l, u, hu, he⟩ := (X.isProfileModel.isPlaced.mem_total_family_iff g x.1).1 x.2
  obtain ⟨⟨hfix, hl, hd⟩, -, -⟩ := X.isProfileModel.isFoldData_of_criticalChart X.framing
    X.straight.fold.smooth g x hc hcrit hu he
  have hT : ∀ r, x.1.1.2 r = profileTimes (timedRows X.framing) (foldProfile j X.profile)
      (modelForm X.framing i) (u, g x.1.2) r := fun r ↦ by
    rw [← he]
    rfl
  have hlast := (hT _).trans (profileTimes_last_of_axis X.framing (q := (u, g x.1.2)) hfix hl)
  have hpen : x.1.1.2 (Fin.last j).castSucc = (X.framing (g x.1.2)).1 (Fin.last i) ⬝ᵥ u := by
    rw [hT, profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (i := Fin.last i) _ u (by simp only [Fin.val_last]; omega)]
  refine ⟨_, X.straight.fold.mem_Ioo_of_mem_span fun r ↦ ?_, hd, fun r hr ↦ ?_, hpen, hlast⟩
  · match r with
    | 0 => exact hpen ▸ hT _ ▸ hu (Fin.last j).castSucc
    | 1 => exact hlast ▸ hT _ ▸ hu (Fin.last (j + 1))
  · obtain ⟨r, rfl⟩ : ∃ r' : Fin (j + 1), r'.castSucc = r := ⟨⟨r, by omega⟩, Fin.ext rfl⟩
    rw [hT, profileTimes_castSucc, timedRows_apply, timedRow_apply]
    split_ifs with h
    · exact hl ⟨(r : ℕ) + (i + 1) - (j + 1), by simp at hr; omega⟩
    · rfl

variable (hx : IsCentre (X.family g) x.1.1 x.1.2)
  (hM : IsCriticalIn (fun J ↦ J.IsMorse (i + 1)) (X.family g) x)
include hx hM

/-- **A Morse point of the upper index** is where the fold is concave. -/
theorem deriv_deriv_neg_of_isMorse :
    deriv (deriv fun t ↦ X.profile (t, g x.1.2)) (x.1.1.2 (Fin.last j).castSucc) < 0 := by
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ x).1 hx
  obtain ⟨l, u, hu, he⟩ := (X.isProfileModel.isPlaced.mem_total_family_iff g x.1).1 x.2
  obtain ⟨-, hJ, -⟩ := X.isProfileModel.isFoldData_of_criticalChart X.framing
    X.straight.fold.smooth g x hc hcrit hu he
  have e : x.1.1.2 (Fin.last j).castSucc = (X.framing (g x.1.2)).1 (Fin.last i) ⬝ᵥ u := by
    rw [← he]
    change profileTimes _ _ _ (u, g x.1.2) (Fin.last j).castSucc = _
    rw [profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (i := Fin.last i) _ u (by simp only [Fin.val_last]; omega)]
  rw [e]
  exact not_le.1 fun hle ↦
    hJ.not_isMorse_of_nonneg (isRegular_criticalData hc.contDiffAt_snd _) hle (hM c hc hcrit)

/-- **The framing is read at a Morse point** of the upper index. -/
theorem readAt_framingRows :
    readAt (fun J ↦ J.framingRows (i + 1)) (X.family g) x = (X.framing (g x.1.2)).1 := by
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ x).1 hx
  obtain ⟨l, u, hu, he⟩ := (X.isProfileModel.isPlaced.mem_total_family_iff g x.1).1 x.2
  obtain ⟨-, hJ, -⟩ := X.isProfileModel.isFoldData_of_criticalChart X.framing
    X.straight.fold.smooth g x hc hcrit hu he
  have hreg := isRegular_criticalData hc.contDiffAt_snd (value (X.family g) x).2
  rw [readAt_eq (isReadable_framingRows (i + 1)) hc hcrit]
  exact hJ.framingRows_of_neg hreg
    (not_le.1 fun hle ↦ hJ.not_isMorse_of_nonneg hreg hle (hM c hc hcrit))

/-- **It is the lower critical point.** -/
theorem time_eq_lowerCritical (h2 : HasTwoCriticalPoints X.profile X.left X.right) :
    x.1.1.2 (Fin.last j).castSucc = X.straight.fold.lowerCritical h2 (g x.1.2) := by
  obtain ⟨c, -, hd, -, hpen, -⟩ := X.exists_axis_of_isCentre g x hx
  have hneg := X.deriv_deriv_neg_of_isMorse g x hx hM
  set s := g x.1.2
  set f : ℝ → ℝ := fun t ↦ X.profile (t, s)
  obtain ⟨-, hab, -, e₁, e₂⟩ := X.straight.fold.critical_spec h2 s
  have hf : ContDiff ℝ 3 f := contDiff_iff_contDiffAt.2 fun t ↦
    (X.straight.fold.smooth.1 (t, s) trivial).of_le (WithTop.coe_le_coe.2 _root_.le_top)
  rcases Sites.eq_or_eq_of_deriv_eq_zero (X.straight.fold.contDiff s) (X.straight.fold.third s) hab
    e₁ e₂ hd with e | e
  · exact hpen.trans e
  · rw [hpen, e] at hneg
    set b := X.straight.fold.upperCritical h2 s
    set a' := X.straight.fold.lowerCritical h2 s
    have hmono : StrictMono (deriv (deriv f)) := strictMono_of_deriv_pos fun t ↦ by
      have h := X.straight.fold.third s t
      rwa [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    have hanti : StrictAntiOn (deriv f) (Icc a' b) :=
      strictAntiOn_of_deriv_neg (convex_Icc a' b)
        ((ContDiff.differentiable_deriv_two (hf.of_le (by norm_num))).continuous.continuousOn)
        fun t ht ↦ (hmono.monotone (interior_subset ht).2).trans_lt hneg
    exact absurd (hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
      (by rw [e₁, e₂]; exact lt_irrefl _)

end Times

section Slot

variable {P : Type} [TopologicalSpace P] [T2Space P] {j i : ℕ} {d : Index (j + 2)}
  (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card (i + 1))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
  (x : (Generation.family (L := op a)
    (X.family g : ((fieldBord (labelType (j + 2))).obj d).obj (op a))).total)
  (hx : IsCentre (X.family g) x.1.1 x.1.2)

/-- **The colour of the slot** of a centre is that of the data. -/
theorem colour_slotAt :
    Generation.colour (slotAt (X.family g : ((fieldBord (labelType (j + 2))).obj d).obj (op a)) x) =
      some X.colour := by
  have e : Tower.labelAt (X.family g).family x = X.colour := by
    obtain ⟨l, u, hu, he⟩ := (X.isProfileModel.isPlaced.mem_total_family_iff g x.1).1 x.2
    refine Tower.labelAt_eq ((CobordismLow.Patches.mem_piece_iff _ g
      (fun b ↦ (profilePatches (timedRows X.framing) (foldProfile j X.profile)
        (modelForm X.framing (i + 1 - 1)) X.grid (standardFrame (j + 1) P)
          (some X.colour)).label b = X.colour) _).2 ⟨l, u, ?_, hu, he⟩)
    exact List.mem_singleton.1 (List.get_mem _ _)
  change finSuccEquiv _ (Tower.labelAt (X.family g).family x).succ = _
  rw [finSuccEquiv_succ, e]

include hx in
/-- **The slot of a Morse point of the upper index** is the side map of the intervals. -/
theorem vertexMap_slotAt (hM : IsCriticalIn (fun J ↦ J.IsMorse (i + 1)) (X.family g) x)
    {h2 : HasTwoCriticalPoints X.profile X.left X.right}
    {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
    (hθ : X.IsSideMap h2 θ) (r : Fin (j + 2)) :
    vertexMap (slotAt (X.family g : ((fieldBord (labelType (j + 2))).obj d).obj (op a)) x) r =
      θ r := by
  obtain ⟨c, hc, -, hlow, hpen, hlast⟩ := X.exists_axis_of_isCentre g x hx
  have hcrit : c = X.straight.fold.lowerCritical h2 (g x.1.2) :=
    hpen.symm.trans (X.time_eq_lowerCritical g x hx hM h2)
  refine OrderHom.ext _ _ (funext fun v ↦ ?_)
  change slot ((Generation.family (L := op a)
    (X.family g : ((fieldBord (labelType (j + 2))).obj d).obj (op a))).intervals r)
      (x.1.1.2 r) x.1.2 v = θ r v
  have eq_of_one : ∀ e e' : Fin 2, (e = 1 ↔ e' = 1) → e = e' := by decide
  refine eq_of_one _ _ ?_
  rw [slot_eq_one_iff]
  change x.1.1.2 r < X.grid.lo r v (g x.1.2) ↔ _
  induction r using lastTwoCases with
  | top₁ => rw [hlast, hcrit, hθ.second v (g x.1.2)]
  | top₀ =>
    rw [hpen, hθ.first v (g x.1.2)]
    refine ⟨fun h ↦ (X.straight.fold.first (g x.1.2) v).resolve_left fun hh ↦ ?_,
      fun h ↦ hc.2.trans_le h⟩
    have := (lastTwoGrid X.grid).lo_lt_hi 0 v (g x.1.2)
    exact (hc.1.trans (h.trans (this.trans_le hh))).false
  | below r => rw [hlow _ r.2, hθ.lower _ r.2 v (g x.1.2)]

end Slot

end CobordismGeneral.Generation.StraightData
