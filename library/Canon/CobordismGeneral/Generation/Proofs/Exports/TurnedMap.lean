import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedModel
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthCritical
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap

/-!
# Maps into the minima given by turned corners

Faces of turned corners on the intervals of an index give a map of a diagram over it, with the
vector of the parameter as first row and a multiple of it as label.  All its critical points are
minima, so it lies in the bordisms of index zero whatever the label.

## Main definitions

* `CobordismGeneral.Generation.turnedLabel`: the label.
* `CobordismGeneral.Generation.turnedMap`: the map into the bordisms of index zero.

## Main results

* `CobordismGeneral.CriticalData.isMorse_zero_of_pos`: positive Hessians are minima.
* `CobordismGeneral.Generation.IsTurnedFace.hasCriticalPointsIn`: minima only.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral

open Generation

/-- A positive Hessian is that of a minimum, whatever the label. -/
theorem CriticalData.isMorse_zero_of_pos {n : ℕ} {J : CriticalData n}
    (h₀ : ∀ u, J.hessian 0 u = 0 ∧ J.hessian u 0 = 0)
    (h : ∀ u, u ≠ 0 → 0 < J.hessian u u) : J.IsMorse 0 :=
  ⟨Nat.zero_le n, 0,
    { idempotent := fun _ ↦ rfl
      symm := fun u w ↦ by simp
      finrank_range := by simp
      orth := fun u w ↦ by simpa using And.intro (h₀ w).1 (h₀ w).2
      neg := fun u hu ↦ absurd rfl hu },
    fun u _ hu ↦ h u hu, linearIndependent_empty_type⟩

namespace Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] (B : C(P, FramingSpace 1 (j + 2)))
  (c : C(P, ℝ))

/-- The vector times the turning, as label. -/
def turnedLabel : C(Coord (j + 2) × P, Fin (j + 2) → Coord (j + 2)) :=
  ⟨fun q ↦ c q.2 • framingLabel B q,
    (c.continuous.comp continuous_snd).smul (framingLabel B).continuous⟩

variable [T2Space P] {k : Fin (j + 2) → ℕ} {D : MovingGrid P k} {o : Option (Fin m)}

/-- The members of faces of turned corners have minima only. -/
theorem IsTurnedFace.hasCriticalPointsIn (h : IsTurnedFace D c o) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration 1)
      ((h.isBirthModel.isProfileModel_standardFrame B le_rfl (by omega)).family
        (turnedLabel B c).continuous.continuousOn g) := by
  let hm := h.isBirthModel.isProfileModel_standardFrame B le_rfl (show 1 ≤ j + 2 by omega)
  have hμ := h.isBirthModel.smooth
  refine hm.hasCriticalPointsIn (fun _ ↦ (turnedLabel B c).continuous.continuousOn) g
    fun i u p hu hcrit J _ hH _ ↦ ⟨0, rfl, Or.inl ⟨0, le_rfl, ?_⟩⟩
  have ho : o.isSome := by
    cases o
    · exact i.elim0
    · rfl
  have hrow : ∀ v, timedRow (B p).1 v (Fin.last j) = (B p).1 0 ⬝ᵥ v := fun v ↦
    timedRow_apply_row (B p).1 v (by simp)
  have hX : (B p).1 0 ⬝ᵥ u ∈ Ioo (D.lo (Fin.last j).castSucc 0 p)
      (D.hi (Fin.last j).castSucc (Fin.last _) p) := by
    have := hu (Fin.last j).castSucc
    rwa [profileTimes_castSucc, timedRows_apply, hrow] at this
  obtain ⟨v, hv, hv1⟩ := exists_framing_values (B p) fun _ ↦ 1
  have hd := hcrit v
  rw [foldModel_deriv_last hμ B le_rfl, modelBilin_comm, modelBilin_apply, hv, sub_self,
    zero_dotProduct] at hd
  simp only [Nat.sub_self, Nat.not_lt_zero, if_false, Finset.sum_const_zero, sub_zero, mul_zero,
    add_zero] at hd
  have hd' : deriv (fun x ↦ turnedProfile (c p) x) ((B p).1 0 ⬝ᵥ u) = 0 := by
    have e := hv1 0
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, e, one_mul] at hd
    exact hd
  obtain ⟨hc, -⟩ := h.eq_of_critical ho hX hd'
  have h2 : deriv (deriv fun x ↦ turnedProfile (c p) x) ((B p).1 0 ⬝ᵥ u) = 3 := by
    rw [show (deriv fun x ↦ turnedProfile (c p) x) =
      fun x ↦ 3 * (x - c p) * (1 + c p * (x - c p) / 2) from
        funext fun x ↦ (hasDerivAt_turnedProfile (c p) x).deriv, hc]
    have h' := (hasDerivAt_id' (c p)).sub_const (c p)
    exact ((h'.const_mul 3).mul (((h'.const_mul (c p)).div_const 2).const_add 1)).deriv.trans
      (by simp)
  have hF : ∀ v : Coord (j + 2), frameMap (standardFrame (j + 1) P (u, p)) v = v := fun v ↦ by
    rw [frameMap_apply]
    funext i
    simp [standardFrame, Pi.single_apply, Finset.sum_apply]
  have hH' : ∀ x y, J.hessian x y = 3 * (((B p).1 0 ⬝ᵥ x) * ((B p).1 0 ⬝ᵥ y)) +
      (modelBilin 0 (B p).1 x y + modelBilin 0 (B p).1 y x) := fun x y ↦ by
    rw [hH, hF, hF, fderiv_fderiv_foldProfile hμ, timedRows_apply, modelForm_apply, hrow, hrow,
      hrow, h2]
  refine CriticalData.isMorse_zero_of_pos (fun w ↦ by simp [hH']) fun w hw ↦ ?_
  rw [hH', modelBilin_apply]
  simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, sub_zero]
  have hperp : (B p).1 0 ⬝ᵥ (w - frameProjection (B p).1 w) = 0 := by
    rw [dotProduct_sub, sub_eq_zero, ← framingRows_apply, ← framingRows_apply,
      framingRows_frameProjection (B p).2]
  have hsq : (w - frameProjection (B p).1 w) ⬝ᵥ w =
      (w - frameProjection (B p).1 w) ⬝ᵥ (w - frameProjection (B p).1 w) := by
    rw [dotProduct_sub _ w, ← dotProduct_frameProjection, map_sub,
      frameProjection_idempotent (B p).2, sub_self, zero_dotProduct, sub_zero]
  rw [hsq]
  rcases eq_or_ne (w - frameProjection (B p).1 w) 0 with e | e
  · have hne : (B p).1 0 ⬝ᵥ w ≠ 0 := fun h0 ↦ hw <| by
      rw [sub_eq_zero.1 e, frameProjection_eq_zero_of_rows (funext fun l ↦ ?_)]
      rw [Subsingleton.elim l 0]
      exact h0
    rw [e, zero_dotProduct, add_zero, add_zero]
    exact mul_pos (by norm_num) (mul_self_pos.2 hne)
  · nlinarith [CriticalData.dotProduct_self_pos e, mul_self_nonneg ((B p).1 0 ⬝ᵥ w)]

variable {k : Fin (j + 2) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {X : Local.Diagram (j + 2)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    IsTurnedFace (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) c
      (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The map of turned corners, into the bordisms of index zero.** -/
def turnedMap : X ⋙ tensorRight S ⟶ (filtration (j + 1) 1).toDiagram :=
  Local.Sub.lift
    (profileMap (turnedLabel B c) ρ
      (fun x ↦ (hρ x).isBirthModel.isProfileModel_standardFrame B le_rfl (by omega)) Rd)
    (filtration (j + 1) 1)
    fun y ↦ (hρ y.1).hasCriticalPointsIn B c (Rd.read y.2)

end Generation

end CobordismGeneral
