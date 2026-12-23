import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionOne.Proofs.Open.Straighten

/-!
# Moving patches to standard positions, every dimension

The positions of patches are first shifted to the odd coordinates of `ℝ^∞` and then moved linearly
to the standard position of a point of a patch: the number of the patch and a bounded copy of the
point, in the even coordinates.  As soon as the linear motion has begun the even coordinates alone
determine the patch and the point, so no condition on the times is needed.  The moved point of
`ℝ^∞` depends only on the point, the stage and the coordinates, so no number of coordinates enters,
and the end depends only on the domains, the times and the frames.

## Main definitions

* `CobordismGeneral.Sites.markPosition`: standard positions; `movedPosition`.
* `CobordismGeneral.Sites.moved`: the patches over the parameters and the stages.

## Main results

* `CobordismGeneral.Sites.isPlaced_moved`: they are placed.
* `CobordismGeneral.Sites.point_moved`, `point_moved_zero`, `point_moved_one`: their points.
* `CobordismGeneral.Sites.labelled_moved_zero`, `labelled_moved_congr`:
  their labelled families at the ends and along maps of parameters.
-/

open Set Filter Function Canon.Bordism CobordismLow
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open CobordismLow.Patches (padCoords markPoint)
open CobordismGeneral.Generation (Coord)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismGeneral.Sites

variable {n : ℕ}

/-- A mark of `ℝ^(n+1)` written in the even coordinates. -/
def evenCoords (n K : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    if h : (j : ℕ) % 2 = 0 ∧ (j : ℕ) / 2 < n + 1 then ContinuousLinearMap.proj ⟨j / 2, h.2⟩ else 0

/-- The coordinate of the even slot of a mark. -/
theorem evenCoords_apply {K : ℕ} (z : Fin (n + 1) → ℝ) (r : Fin (n + 1)) (h : 2 * (r : ℕ) < K) :
    evenCoords n K z ⟨2 * r, h⟩ = z r := by
  simp [evenCoords, r.is_le]

/-- The standard position of a point of the patch with number `i`. -/
def markPosition (i : ℕ) (u : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j % 2 = 0 ∧ j / 2 < n + 1 then markPoint i u ⟨j / 2, h.2⟩ else 0

/-- The moved position in finitely many coordinates. -/
def movedCoords (N : ℕ) (i : ℕ) (z : (Fin N → ℝ) × (Fin n → ℝ) × ℝ × ℝ) :
    Fin (2 * N + 3 + 2 * (n + 1)) → ℝ :=
  (1 - z.2.2.2) • padCoords (2 * N + 3) _ (shiftCoords N z.2.2.1 z.1) +
    z.2.2.2 • evenCoords n _ (markPoint i z.2.1)

/-- The moved position in `ℝ^∞` of a position there. -/
def movedPosition (w : I) (e : ℕ → ℝ) (i : ℕ) (u : Fin n → ℝ) (j : ℕ) : ℝ :=
  (1 - moveStage w) * ((1 - shiftStage w) * e j +
      shiftStage w * if j % 2 = 1 then e (j / 2) else 0) +
    moveStage w * markPosition i u j

/-- A position with finitely many coordinates, read in `ℝ^∞`. -/
theorem inclLinear_fst {N : ℕ} (x : Fin N → ℝ) (t : Fin n → ℝ) (j : ℕ) :
    (inclLinear n N (x, t)).1 j = if h : j < N then x ⟨j, h⟩ else 0 := by
  by_cases h : j < N <;> simp [inclLinear, h]

/-- The moved point of the ambient space does not depend on the number of coordinates. -/
theorem inclLinear_movedCoords (N i : ℕ) (w : I) (x : Fin N → ℝ) (u t : Fin n → ℝ) :
    inclLinear n (2 * N + 3 + 2 * (n + 1)) (movedCoords N i (x, u, shiftStage w, moveStage w), t) =
      (movedPosition w (inclLinear n N (x, t)).1 i u, t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < 2 * N + 3 + 2 * (n + 1)
  · have hshift : padCoords (2 * N + 3) (2 * N + 3 + 2 * (n + 1)) (shiftCoords N (shiftStage w) x)
        ⟨j, hj⟩ =
        (1 - shiftStage w) * (if h : j < N then x ⟨j, h⟩ else 0) +
          shiftStage w *
            (if j % 2 = 1 then (if h : j / 2 < N then x ⟨j / 2, h⟩ else 0) else 0) := by
      by_cases h : j < 2 * N + 3
      · rw [Patches.padCoords_apply_of_lt _ _ h]
        by_cases h₁ : j < N <;> by_cases h₂ : j % 2 = 1 <;> by_cases h₃ : j / 2 < N <;>
          simp [shiftCoords, keepCoords, oddCoords, h₁, h₂, h₃]
      · rw [Patches.padCoords_apply_of_le _ _ (show 2 * N + 3 ≤ _ from not_lt.1 h)]
        simp [show ¬ j < N by omega, show ¬ j / 2 < N by omega]
    rw [inclLinear_fst, dif_pos hj]
    simp only [movedCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hshift, movedPosition,
      inclLinear_fst]
    congr 1
    by_cases h : j % 2 = 0 ∧ j / 2 < n + 1
    · simp [evenCoords, markPosition, h, Nat.lt_succ_iff.1 h.2]
    · have h' : ¬(j % 2 = 0 ∧ j / 2 ≤ n) := fun e ↦ h ⟨e.1, Nat.lt_succ_iff.2 e.2⟩
      simp [evenCoords, markPosition, dif_neg h']
  · rw [inclLinear_fst, dif_neg hj]
    simp [movedPosition, markPosition, inclLinear_fst, show ¬ j < N by omega,
      show ¬ j / 2 < N by omega, show ¬ j / 2 < n + 1 by omega]

variable {P : Type*} [TopologicalSpace P] {m : ℕ} (A : Patches P n m)
  (F : Fin A.num → (Fin n → ℝ) × P × I → Fin n → Fin n → ℝ)

/-- The patches moving to standard positions, with any moving frames. -/
abbrev moved : Patches (P × I) n m where
  num := A.num
  coords := 2 * A.coords + 3 + 2 * (n + 1)
  label := A.label
  dom i := {q | (q.1, q.2.1) ∈ A.dom i}
  param i q := (movedCoords A.coords i ((A.param i (q.1, q.2.1)).1, q.1, shiftStage q.2.2,
    moveStage q.2.2), A.time i (q.1, q.2.1))
  frame := F

/-- The moved point, read from the point. -/
theorem point_moved (i : Fin A.num) (u : Fin n → ℝ) (p : P) (w : I) :
    (moved A F).point i (u, p, w) =
      (movedPosition w (A.point i (u, p)).1 i u, (A.point i (u, p)).2) :=
  inclLinear_movedCoords A.coords i w _ u _

/-- The moved patches start at the given points. -/
theorem point_moved_zero (i : Fin A.num) (u : Fin n → ℝ) (p : P) :
    (moved A F).point i (u, p, 0) = A.point i (u, p) := by
  rw [point_moved]
  obtain ⟨h₁, h₂, -⟩ := DimensionOne.stage_zero_one
  exact Prod.ext (funext fun j ↦ by simp [movedPosition, h₁, h₂]) rfl

/-- The moved patches end at the standard positions, with the times they had. -/
theorem point_moved_one (i : Fin A.num) (u : Fin n → ℝ) (p : P) :
    (moved A F).point i (u, p, 1) = (markPosition i u, A.time i (u, p)) := by
  rw [point_moved]
  obtain ⟨-, -, h⟩ := DimensionOne.stage_zero_one
  exact Prod.ext (funext fun j ↦ by simp [movedPosition, h]) rfl

/-- Shifted positions and marks in one set of coordinates are smooth in all their arguments. -/
theorem contDiff_movedCoords (N i : ℕ) : ContDiff ℝ ∞ (movedCoords (n := n) N i) := by
  have h := Patches.contDiff_markPoint (n := n) i
  unfold movedCoords shiftCoords
  fun_prop

/-- The even slots of a position being moved hold the mark. -/
theorem movedCoords_even {N i : ℕ} {b : ℝ} (x : Fin N → ℝ) (u : Fin n → ℝ) (r : Fin (n + 1)) :
    movedCoords N i (x, u, 1, b) ⟨2 * r, by omega⟩ = b * markPoint i u r := by
  simp only [movedCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [evenCoords_apply]
  by_cases h : 2 * (r : ℕ) < 2 * N + 3
  · rw [Patches.padCoords_apply_of_lt _ _ (show ((⟨2 * r, _⟩ : Fin _) : ℕ) < _ from h)]
    simp [shiftCoords, oddCoords]
  · rw [Patches.padCoords_apply_of_le _ _ (show 2 * N + 3 ≤ _ from not_lt.1 h)]
    simp

variable {A F} {k : Fin n → ℕ} {D : MovingGrid P k}

/-- The moved positions of placed patches are bounded. -/
theorem isBounded_moved (hA : A.IsPlaced D) (i : Fin A.num) :
    Bornology.IsBounded (((moved A F).param i · |>.1) '' (moved A F).dom i) := by
  obtain ⟨C, hC⟩ := (hA.bounded i).exists_norm_le
  set S : Set ((Fin A.coords → ℝ) × (Fin (n + 1) → ℝ) × ℝ × ℝ) :=
    Metric.closedBall 0 C ×ˢ Metric.closedBall 0 (i + Real.pi) ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
  refine ((hS.image (f := fun z ↦
    (1 - z.2.2.2) • padCoords (2 * A.coords + 3) (2 * A.coords + 3 + 2 * (n + 1))
      (shiftCoords A.coords z.2.2.1 z.1) + z.2.2.2 • evenCoords n _ z.2.1)
    (by unfold shiftCoords; fun_prop)).isBounded).subset ?_
  rintro _ ⟨⟨u, p, w⟩, hq, rfl⟩
  refine ⟨((A.param i (u, p)).1, markPoint i u, shiftStage w, moveStage w), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · exact mem_closedBall_zero_iff.2 (hC _ ⟨(u, p), hq, rfl⟩)
  · exact mem_closedBall_zero_iff.2 (Patches.norm_markPoint_le _ u)
  · exact ⟨le_min (mul_nonneg zero_le_two w.2.1) zero_le_one, min_le_right _ _⟩
  · exact DimensionOne.moveStage_mem w

/-- The moved positions of placed patches are smooth along the fibres. -/
theorem isSmoothAlongFibres_moved (hA : A.IsPlaced D) (i : Fin A.num) :
    IsSmoothAlongFibres ((moved A F).param i) {q | (q.1, q.2.1) ∈ A.dom i} := by
  have hdom : IsOpen {q : (Fin n → ℝ) × P × I | (q.1, q.2.1) ∈ A.dom i} :=
    (hA.isOpen i).preimage (by fun_prop)
  have hx : IsSmoothAlongFibres (fun q : (Fin n → ℝ) × P × I ↦ A.param i (q.1, q.2.1))
      {q | (q.1, q.2.1) ∈ A.dom i} :=
    ((hA.smooth i).pullback (ContinuousMap.fst (β := I)).continuous).mono fun _ hq ↦ hq
  have hst : Continuous fun w : P × I ↦ (shiftStage w.2, moveStage w.2) := by
    unfold shiftStage moveStage
    fun_prop
  have h₃ : IsSmoothAlongFibres
      (fun q : (Fin n → ℝ) × P × I ↦ (q.1, (shiftStage q.2.2, moveStage q.2.2)))
      {q | (q.1, q.2.1) ∈ A.dom i} :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : (Fin n → ℝ) × ℝ × ℝ ↦ x) contDiff_id
      (φ := fun w : P × I ↦ (shiftStage w.2, moveStage w.2)) hst _
  exact (IsSmoothAlongFibres.comp_contDiff (contDiff_movedCoords A.coords i)
    ((hx.comp_left (ContinuousLinearMap.fst ℝ (Fin A.coords → ℝ) (Fin n → ℝ))).prodMk h₃)
    hdom).prodMk
      (hx.comp_left (ContinuousLinearMap.snd ℝ (Fin A.coords → ℝ) (Fin n → ℝ)))

/-- The moved patches have the time derivatives they had. -/
theorem deriv_moved_snd (hA : A.IsPlaced D) {i : Fin A.num} {q : (Fin n → ℝ) × P × I}
    (hq : (q.1, q.2.1) ∈ A.dom i) (v : Fin n → ℝ) :
    ((moved A F).deriv i q v).2 = (A.deriv i (q.1, q.2.1) v).2 :=
  congrArg (fun L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ ↦ L v)
    (((isSmoothAlongFibres_moved hA i).hasFDerivAt hq).snd.unique
      ((hA.smooth i).hasFDerivAt hq).snd)

/-- The moved patches are immersed. -/
theorem injective_deriv_moved (hA : A.IsPlaced D) {i : Fin A.num} {q : (Fin n → ℝ) × P × I}
    (hq : (q.1, q.2.1) ∈ A.dom i) : Function.Injective ((moved A F).deriv i q) := by
  obtain ⟨u, p, w⟩ := q
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hd := (hA.smooth i).hasFDerivAt (q := (u, p)) hq
  have hv₂ : (A.deriv i (u, p) v).2 = 0 := by
    rw [← deriv_moved_snd (F := F) (q := (u, p, w)) hA hq v, hv]; rfl
  have hg := ((isSmoothAlongFibres_moved (F := F) hA i).hasFDerivAt
    (q := (u, p, w)) hq).fst
  have hv₁ := congrArg Prod.fst hv
  change (fibreDeriv ((moved A F).param i) (u, p, w) v).1 = 0 at hv₁
  rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
  · let L : (Fin A.coords → ℝ) →L[ℝ] Fin (2 * A.coords + 3 + 2 * (n + 1)) → ℝ :=
      (padCoords (2 * A.coords + 3) _).comp
        ((1 - shiftStage w) • keepCoords A.coords + shiftStage w • oddCoords A.coords)
    have hL : HasFDerivAt (fun x : Fin n → ℝ ↦
        movedCoords A.coords i ((A.param i (x, p)).1, x, shiftStage w, moveStage w))
        (L.comp (((ContinuousLinearMap.fst ℝ _ _).comp (A.deriv i (u, p))))) u :=
      (L.hasFDerivAt.comp u hd.fst).congr_of_eventuallyEq (.of_forall fun x ↦ by
        simp [movedCoords, shiftCoords, ← hb, L])
    have h := (DFunLike.congr_fun (hL.unique hg) v).trans hv₁
    have hx₁ : (A.deriv i (u, p) v).1 = 0 :=
      DimensionOne.shiftCoords_injective _ (shiftStage w)
        (Patches.padCoords_injective (show 2 * A.coords + 3 ≤ 2 * A.coords + 3 + 2 * (n + 1) by
          omega)
          (show padCoords _ _ (shiftCoords A.coords (shiftStage w) (A.deriv i (u, p) v).1) =
            padCoords _ _ (shiftCoords A.coords (shiftStage w) 0) by
            simpa [shiftCoords, L] using h))
    exact (injective_iff_map_eq_zero _).1 (hA.injective_deriv hq) v (Prod.ext hx₁ hv₂)
  · refine (injective_iff_map_eq_zero _).1 (Patches.injective_fderiv_markPoint (i : ℕ) u) v
      (funext fun r ↦ ?_)
    have h₁ : HasFDerivAt (fun x : Fin n → ℝ ↦ moveStage w * markPoint (i : ℕ) x r)
        (moveStage w • ((ContinuousLinearMap.proj r).comp
          (fderiv ℝ (markPoint (i : ℕ)) u))) u :=
      (hasFDerivAt_pi'.1
        ((Patches.contDiff_markPoint (i : ℕ)).differentiable (by simp) u).hasFDerivAt
          r).const_mul _
    have h₂ := (hasFDerivAt_pi'.1 hg)
      (⟨2 * r, by omega⟩ : Fin (2 * A.coords + 3 + 2 * (n + 1)))
    have h₃ := (h₂.congr_of_eventuallyEq (.of_forall fun x ↦ by
      show moveStage w * markPoint (i : ℕ) x r = _
      change _ = movedCoords A.coords i (_, x, shiftStage w, moveStage w) _
      rw [DimensionOne.shiftStage_eq_one hb, movedCoords_even])).unique h₁
    have h := DFunLike.congr_fun h₃ v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 (h.symm.trans (congrFun hv₁ _))).resolve_left hb.ne'

/-- **The moved patches are placed**, given independent frames. -/
theorem isPlaced_moved [T2Space P] (hA : A.IsPlaced D)
    (hF : ∀ i, ContinuousOn (F i) {q | (q.1, q.2.1) ∈ A.dom i})
    (hFind : ∀ {i q}, (q.1, q.2.1) ∈ A.dom i → LinearIndependent ℝ (F i q)) :
    (moved A F).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩) := by
  let φ : C(P × I, P) := ⟨Prod.fst, continuous_fst⟩
  have hdom : ∀ i, IsOpen {q : (Fin n → ℝ) × P × I | (q.1, q.2.1) ∈ A.dom i} := fun i ↦
    (hA.isOpen i).preimage (by fun_prop)
  refine
    { isOpen := hdom
      smooth := isSmoothAlongFibres_moved hA
      continuousOn_frame := hF
      inj := ?_
      injective_deriv := fun hq ↦ injective_deriv_moved hA hq
      frame_indep := hFind
      mem_span := fun hq ↦ hA.mem_span hq
      proper := fun i L hL hLbox ↦ hA.isCompact_comap_time φ i hL fun q hq ↦ hLbox q hq
      bounded := isBounded_moved hA
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · rintro ⟨p, w⟩ i i' u u' hu hu' e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
    · refine hA.inj hu hu' (Prod.ext ?_ e₂)
      have h := e₁
      simp only [movedCoords, ← hb, sub_zero, one_smul, zero_smul, add_zero] at h
      exact DimensionOne.shiftCoords_injective _ _ (Patches.padCoords_injective (by omega) h)
    · have hmark : markPoint (i : ℕ) u = markPoint (i' : ℕ) u' := funext fun r ↦ by
        have h := congrFun e₁ (⟨2 * r, by omega⟩ : Fin (2 * A.coords + 3 + 2 * (n + 1)))
        simp only [DimensionOne.shiftStage_eq_one hb, movedCoords_even] at h
        exact mul_left_cancel₀ hb.ne' h
      obtain ⟨hi, hu₀⟩ := Patches.markPoint_eq_iff.1 hmark
      exact ⟨Fin.ext hi, hu₀⟩
  · obtain ⟨v, hv⟩ := hA.regular (i := i) (q := (q.1, q.2.1)) hq r j hj w
    exact ⟨v, fun r' hr ↦ by rw [deriv_moved_snd hA hq v]; exact hv r' hr⟩

section Labelled

variable [T2Space P] {a : SimplexCategory}
  (hM : (moved A F).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
  {tag : Fin A.num → (Fin n → ℝ) × P × I → Fin n → Coord n}
  (hc : ∀ i, ContinuousOn (tag i) ((moved A F).dom i))
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- At the start the labelled moving patches are the given ones. -/
theorem labelled_moved_zero (hA : A.IsPlaced D)
    {tag₀ : Fin A.num → (Fin n → ℝ) × P → Fin n → Coord n}
    (ha : ∀ i, ContinuousOn (tag₀ i) (A.dom i))
    (hframe : ∀ i u p, (u, p) ∈ A.dom i → F i (u, p, 0) = A.frame i (u, p))
    (htag : ∀ i u p, (u, p) ∈ A.dom i → tag i (u, p, 0) = tag₀ i (u, p)) :
    labelled hM hc (g.prodMk (ContinuousMap.const _ 0)) = labelled hA ha g := by
  symm
  exact labelled_congr_point hA ha g hM hc _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)
    rfl (fun i u s _ ↦ point_moved_zero A F i u (g s)) (fun i u s ↦ hframe i u (g s))
    fun i u s ↦ htag i u (g s)

/-- Data agreeing along a map of parameters, patch by patch, give agreeing moving families. -/
theorem labelled_moved_congr {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    {B : Patches Q n m} {G : Fin B.num → (Fin n → ℝ) × Q × I → Fin n → Fin n → ℝ}
    {D' : MovingGrid Q k} (hN : (moved B G).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    {tag' : Fin B.num → (Fin n → ℝ) × Q × I → Fin n → Coord n}
    (hd : ∀ i, ContinuousOn (tag' i) ((moved B G).dom i)) (f : C(Q, P))
    (w : C(Canon.TopologicalSimplex a.len, Q × I)) (e : Fin B.num ≃ Fin A.num)
    (hnum : ∀ i, (e i : ℕ) = i) (hlabel : ∀ i, A.label (e i) = B.label i)
    (hdom : ∀ i u q, (u, f q) ∈ A.dom (e i) ↔ (u, q) ∈ B.dom i) (hgrid : D.comap f = D')
    (hpoint : ∀ i u q, (u, q) ∈ B.dom i → A.point (e i) (u, f q) = B.point i (u, q))
    (hframe : ∀ i u q t, (u, q) ∈ B.dom i → F (e i) (u, f q, t) = G i (u, q, t))
    (htag : ∀ i u q t, (u, q) ∈ B.dom i → tag (e i) (u, f q, t) = tag' i (u, q, t)) :
    labelled hN hd w = labelled hM hc ((f.prodMap (ContinuousMap.id I)).comp w) := by
  subst hgrid
  exact labelled_congr_point hN hd w hM hc _ e hlabel (fun i u s ↦ hdom i u (w s).1) rfl
    (fun i u s hu ↦ (point_moved A F (e i) u (f (w s).1) (w s).2).trans
      (by rw [hpoint i u _ hu, hnum i]; exact (point_moved B G i u (w s).1 (w s).2).symm))
    (fun i u s ↦ hframe i u (w s).1 (w s).2) fun i u s ↦ htag i u (w s).1 (w s).2

end Labelled

end CobordismGeneral.Sites
