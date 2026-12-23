import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.FoldMotion

/-!
# Moving patches to standard positions

Patches whose first time is the first coordinate of their domain are moved, with domains, times and
intervals fixed and any moving frames, until their positions are the standard ones, which record the
number of the patch and the point of the plane.  The moved point of the ambient space depends only
on the point, that number, the stage and the coordinates, not on how many coordinates there are.

## Main definitions

* `CobordismLow.Patches.moved`: the patches over the parameters and the stages.

## Main results

* `CobordismLow.Patches.IsPlaced.moved`: they are placed.
* `CobordismLow.Patches.IsPlaced.labelled_moved_zero`, `labelled_moved_one`,
  `labelled_moved_congr`: its labelled families at the ends and along maps of parameters.
* `CobordismLow.Patches.point_moved`, `point_moved_zero`, `point_moved_one`: its points.
-/

open Set Filter Function Canon.Bordism
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open CobordismLow.Sites (movedCoords movedPosition movedVelocity)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Patches

variable {P : Type*} [TopologicalSpace P] {m : ℕ} (A : Patches P 2 m)
  (F : Fin A.num → (Fin 2 → ℝ) × P × I → Fin 2 → Fin 2 → ℝ)

/-- The patches moving to standard positions, the patch numbered `i` to those numbered `i`. -/
abbrev moved : Patches (P × I) 2 m where
  num := A.num
  coords := 2 * A.coords + 3
  label := A.label
  dom i := {q | (q.1, q.2.1) ∈ A.dom i}
  param i q := (movedCoords A.coords i q.2.2 (A.param i (q.1, q.2.1)).1 q.1, A.time i (q.1, q.2.1))
  frame := F

/-- The moved point, read from the point. -/
theorem point_moved (i : Fin A.num) (u : Fin 2 → ℝ) (p : P) (w : I) :
    (A.moved F).point i (u, p, w) =
      (movedPosition i w (A.point i (u, p)).1 u, (A.point i (u, p)).2) :=
  Sites.inclLinear_movedCoords A.coords i w _ u _

/-- The moved patches start at the given points. -/
theorem point_moved_zero (i : Fin A.num) (u : Fin 2 → ℝ) (p : P) :
    (A.moved F).point i (u, p, 0) = A.point i (u, p) :=
  Sites.inclLinear_movedCoords_zero A.coords i _ u _

/-- The moved patches end at the standard points. -/
theorem point_moved_one (i : Fin A.num) (u : Fin 2 → ℝ) (p : P) :
    (A.moved F).point i (u, p, 1) = inclLinear 2 3 (markPoint i u, A.time i (u, p)) :=
  Sites.inclLinear_movedCoords_one A.coords i _ u _

variable {A F} {k : Fin 2 → ℕ} {D : MovingGrid P k}

/-- The moved positions of placed patches are bounded. -/
theorem IsPlaced.isBounded_moved (hA : A.IsPlaced D) (i : Fin A.num) :
    Bornology.IsBounded ((fun q ↦ ((A.moved F).param i q).1) '' (A.moved F).dom i) := by
  obtain ⟨C, hC⟩ := (hA.bounded i).exists_norm_le
  set K := A.coords
  refine (Metric.isBounded_closedBall (x := (0 : Fin (2 * K + 3) → ℝ))
    (r := (‖keepCoords K‖ + ‖oddCoords K‖) * max C 0 +
      ‖padCoords 3 (2 * K + 3)‖ * (i + Real.pi))).subset ?_
  rintro _ ⟨⟨u, p, w⟩, hq, rfl⟩
  rw [mem_closedBall_zero_iff]
  set x := (A.param i (u, p)).1
  have hx : ‖x‖ ≤ max C 0 := (hC _ ⟨(u, p), hq, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hb₀, hb₁⟩ := DimensionOne.moveStage_mem w
  have ha₀ : 0 ≤ shiftStage w :=
    le_min (mul_nonneg zero_le_two w.2.1) zero_le_one
  have ha₁ : shiftStage w ≤ 1 := min_le_right _ _
  have hshift : ‖shiftCoords K (shiftStage w) x‖ ≤
      (‖keepCoords K‖ + ‖oddCoords K‖) * max C 0 := by
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ha₁)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
        (((keepCoords K).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans
        (((oddCoords K).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  show ‖movedCoords K i w x u‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hb₁)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hshift
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb₁).trans (((padCoords 3 _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_markPoint_le i u) (norm_nonneg _)))

/-- The moved patches are placed, given independent frames. -/
theorem IsPlaced.moved [T2Space P] (hA : A.IsPlaced D)
    (hfirst : ∀ i q, q ∈ A.dom i → A.time i q 0 = q.1 0)
    (hF : ∀ i, ContinuousOn (F i) {q | (q.1, q.2.1) ∈ A.dom i})
    (hFind : ∀ {i q}, (q.1, q.2.1) ∈ A.dom i → LinearIndependent ℝ (F i q)) :
    (A.moved F).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩) := by
  let φ : C(P × I, P) := ⟨Prod.fst, continuous_fst⟩
  have hdom : ∀ i, IsOpen {q : (Fin 2 → ℝ) × P × I | (q.1, q.2.1) ∈ A.dom i} := fun i ↦
    (hA.isOpen i).preimage (by fun_prop)
  have hx : ∀ i, IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × P × I ↦ A.param i (q.1, q.2.1))
      {q | (q.1, q.2.1) ∈ A.dom i} := fun i ↦
    ((hA.smooth i).pullback φ.continuous).mono fun _ hq ↦ hq
  have hsmooth : ∀ i, IsSmoothAlongFibres ((A.moved F).param i)
      {q | (q.1, q.2.1) ∈ A.dom i} := fun i ↦ by
    have hst : Continuous fun w : P × I ↦ (shiftStage w.2, moveStage w.2) := by
      unfold shiftStage moveStage
      fun_prop
    have h₃ : IsSmoothAlongFibres
        (fun q : (Fin 2 → ℝ) × P × I ↦ (q.1, (shiftStage q.2.2, moveStage q.2.2)))
        {q | (q.1, q.2.1) ∈ A.dom i} :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : (Fin 2 → ℝ) × ℝ × ℝ ↦ x) contDiff_id
        (φ := fun w : P × I ↦ (shiftStage w.2, moveStage w.2)) hst _
    exact (IsSmoothAlongFibres.comp_contDiff (g := fun z : (Fin A.coords → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ
        ↦ (1 - z.2.2.2) • shiftCoords A.coords z.2.2.1 z.1 +
          z.2.2.2 • padCoords 3 (2 * A.coords + 3) (markPoint i z.2.1))
      (Sites.contDiff_movedCoords A.coords i)
      (((hx i).comp_left (ContinuousLinearMap.fst ℝ (Fin A.coords → ℝ) (Fin 2 → ℝ))).prodMk h₃)
      (hdom i)).prodMk
        ((hx i).comp_left (ContinuousLinearMap.snd ℝ (Fin A.coords → ℝ) (Fin 2 → ℝ)))
  have htime : ∀ i q v, (q.1, q.2.1) ∈ A.dom i →
      ((A.moved F).deriv i q v).2 = (A.deriv i (q.1, q.2.1) v).2 := fun i q v hq ↦
    congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L v)
      (((hsmooth i).hasFDerivAt hq).snd.unique ((hA.smooth i).hasFDerivAt hq).snd)
  refine
    { isOpen := hdom
      smooth := hsmooth
      continuousOn_frame := hF
      inj := ?_
      injective_deriv := ?_
      frame_indep := hFind
      mem_span := fun hq ↦ hA.mem_span hq
      proper := fun i L hL hLbox ↦ hA.isCompact_comap_time φ i hL fun q hq ↦ hLbox q hq
      bounded := ?_
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · rintro ⟨p, w⟩ i i' u u' hu hu' e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have h₀ : u 0 = u' 0 :=
      (hfirst i (u, p) hu).symm.trans ((congrFun e₂ 0).trans (hfirst i' (u', p) hu'))
    rcases Sites.movedCoords_injective e₁ h₀ with h | h
    · exact ⟨Fin.ext h.1, h.2⟩
    · exact hA.inj hu hu' (Prod.ext h e₂)
  · rintro i ⟨u, p, w⟩ hq
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hd := (hA.smooth i).hasFDerivAt (q := (u, p)) hq
    have hnhds : {x : Fin 2 → ℝ | (x, p) ∈ A.dom i} ∈ 𝓝 u :=
      ((hA.isOpen i).preimage (Continuous.prodMk_left p)).mem_nhds hq
    have hv₂ : (A.deriv i (u, p) v).2 = 0 := by rw [← htime i (u, p, w) v hq, hv]; rfl
    have hv₀ : v 0 = 0 := by
      have h₁ := hasFDerivAt_pi'.1 hd.snd 0
      have h₂ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (A.param i (x, p)).2 0)
          (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) u :=
        (hasFDerivAt_apply 0 u).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun x hx ↦ hfirst i (x, p) hx)
      exact (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v) (h₂.unique h₁)).trans
        (congrFun hv₂ 0)
    have hv₁ : movedVelocity A.coords i w u ((A.deriv i (u, p) v).1, v) = 0 :=
      (congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin (2 * A.coords + 3) → ℝ ↦ L v)
        ((Sites.hasFDerivAt_movedCoords i w hd.fst).unique
          ((hsmooth i).hasFDerivAt (q := (u, p, w)) hq).fst)).trans
        (congrArg Prod.fst hv)
    rcases Sites.movedVelocity_injective hv₁ hv₀ with h | h
    · exact h
    · exact (injective_iff_map_eq_zero _).1 (hA.injective_deriv hq) v (Prod.ext h hv₂)
  · exact fun i ↦ hA.isBounded_moved (F := F) i
  · obtain ⟨v, hv⟩ := hA.regular (i := i) (q := (q.1, q.2.1)) hq r j hj w
    exact ⟨v, fun r' hr ↦ by rw [htime i q v hq]; exact hv r' hr⟩

section Labelled

variable {a : SimplexCategory} [T2Space P]
  (hM : (A.moved F).IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
  {tag : Fin A.num → (Fin 2 → ℝ) × P × I → ℝ × ℝ}
  (hc : ∀ i, ContinuousOn (tag i) ((A.moved F).dom i))
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- Unmoved, the labelled moving patches are those of the patches with the starting labels. -/
theorem IsPlaced.labelled_moved_zero (hA : A.IsPlaced D)
    {tag₀ : Fin A.num → (Fin 2 → ℝ) × P → ℝ × ℝ} (ha : ∀ i, ContinuousOn (tag₀ i) (A.dom i))
    (hframe : ∀ i u p, (u, p) ∈ A.dom i → F i (u, p, 0) = A.frame i (u, p))
    (htag : ∀ i u p, (u, p) ∈ A.dom i → tag i (u, p, 0) = tag₀ i (u, p)) :
    hM.labelled hc (g.prodMk (ContinuousMap.const _ 0)) = hA.labelled ha g := by
  symm
  refine hA.labelled_congr_point ha g hM hc _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl)
    rfl ?_ ?_ ?_
  · exact fun i u s _ ↦ A.point_moved_zero F i u (g s)
  · exact fun i u s ↦ hframe i u (g s)
  · exact fun i u s ↦ htag i u (g s)

/-- At the end the labelled moving patches are those of any patches at the standard points with the
final frames and labels. -/
theorem IsPlaced.labelled_moved_one {B : Patches P 2 m} (hB : B.IsPlaced D)
    {tag₁ : Fin B.num → (Fin 2 → ℝ) × P → ℝ × ℝ} (hb : ∀ i, ContinuousOn (tag₁ i) (B.dom i))
    (e : Fin A.num ≃ Fin B.num) (hlabel : ∀ i, B.label (e i) = A.label i)
    (hdom : ∀ i u p, (u, p) ∈ B.dom (e i) ↔ (u, p) ∈ A.dom i)
    (hpoint : ∀ i u p, (u, p) ∈ A.dom i →
      B.point (e i) (u, p) = inclLinear 2 3 (markPoint i u, A.time i (u, p)))
    (hframe : ∀ i u p, (u, p) ∈ A.dom i → B.frame (e i) (u, p) = F i (u, p, 1))
    (htag : ∀ i u p, (u, p) ∈ A.dom i → tag₁ (e i) (u, p) = tag i (u, p, 1)) :
    hM.labelled hc (g.prodMk (ContinuousMap.const _ 1)) = hB.labelled hb g :=
  hM.labelled_congr_point hc _ hB hb g e hlabel (fun i u s ↦ hdom i u (g s)) rfl
    (fun i u s hu ↦ (hpoint i u _ hu).trans (A.point_moved_one F i u (g s)).symm)
    (fun i u s ↦ hframe i u (g s)) fun i u s ↦ htag i u (g s)

/-- Patches with agreeing data along a map of parameters have agreeing moving families. -/
theorem IsPlaced.labelled_moved_congr {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    {B : Patches Q 2 m} {G : Fin B.num → (Fin 2 → ℝ) × Q × I → Fin 2 → Fin 2 → ℝ}
    {D' : MovingGrid Q k} (hN : (B.moved G).IsPlaced (D'.comap ⟨Prod.fst, continuous_fst⟩))
    {tag' : Fin B.num → (Fin 2 → ℝ) × Q × I → ℝ × ℝ}
    (hd : ∀ i, ContinuousOn (tag' i) ((B.moved G).dom i)) (f : C(Q, P))
    (w : C(Canon.TopologicalSimplex a.len, Q × I)) (e : Fin B.num ≃ Fin A.num)
    (hnum : ∀ i, (e i : ℕ) = i)
    (hlabel : ∀ i, A.label (e i) = B.label i)
    (hdom : ∀ i u q, (u, f q) ∈ A.dom (e i) ↔ (u, q) ∈ B.dom i) (hgrid : D.comap f = D')
    (hpoint : ∀ i u q, (u, q) ∈ B.dom i → A.point (e i) (u, f q) = B.point i (u, q))
    (hframe : ∀ i u q t, (u, q) ∈ B.dom i → F (e i) (u, f q, t) = G i (u, q, t))
    (htag : ∀ i u q t, (u, q) ∈ B.dom i → tag (e i) (u, f q, t) = tag' i (u, q, t)) :
    hN.labelled hd w = hM.labelled hc ((f.prodMap (ContinuousMap.id I)).comp w) := by
  subst hgrid
  exact hN.labelled_congr_point hd w hM hc _ e hlabel (fun i u s ↦ hdom i u (w s).1) rfl
    (fun i u s hu ↦ (A.point_moved F (e i) u (f (w s).1) (w s).2).trans
      (by rw [hpoint i u _ hu, hnum i]; exact (B.point_moved G i u (w s).1 (w s).2).symm))
    (fun i u s ↦ hframe i u (w s).1 (w s).2) fun i u s ↦ htag i u (w s).1 (w s).2

end Labelled

end CobordismLow.Patches
