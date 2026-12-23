import Canon.CobordismGeneral.Generation.Proofs.Star.Axis
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction

/-!
# The fold points of a patch with an axis function

When the time before the last is a coordinate of a patch of a whole family and the last time has a
fold along its axis, the points of a member which submerse onto no two last times are those of the
axis.  So the axis, the values of the last time along it and their derivatives are read off the
members alone, and these values form a fold curve.

## Main definitions

* `CobordismGeneral.Generation.axisLine`, `axisProfile`: the axis and the values along it.
* `CobordismGeneral.Generation.foldPoints`: the points submersing onto no two last times.

## Main results

* `CobordismGeneral.Sites.IsPatchOf.isFoldCurve_axisLine`: the fold curve.
* `CobordismGeneral.Sites.IsPatchOf.mem_foldPoints_iff`: the fold points are the axis.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (HasPositiveThird)
open CobordismGeneral.Sites (gridOf IsPatchOf)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j m N : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory}

/-- The axis of index `p`, over the parameters. -/
def axisLine {P : Type*} (p : Fin (j + 2)) (z : ℝ × P) : Fin (j + 2) → ℝ := Pi.single p z.1

/-- The values of a function along its axis. -/
def axisProfile {P : Type*} (p : Fin (j + 2)) (F : (Fin (j + 2) → ℝ) × P → ℝ) (z : ℝ × P) : ℝ :=
  axisRestriction (fun x ↦ F (x, z.2)) p z.1

/-- The axis is continuous. -/
theorem continuous_axisLine {P : Type*} [TopologicalSpace P] (p : Fin (j + 2)) :
    Continuous (axisLine (P := P) p) :=
  (continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp continuous_fst

/-- The points of a member which submerse onto no two last times. -/
def foldPoints {l : ℕ} (M : Set (Point (j + 2) l)) (s : Canon.TopologicalSimplex l) :
    Set (Bordism.Ambient (j + 2)) :=
  {e | (e, s) ∈ M ∧ ¬ SurjectsOntoTimesFrom (verticalTangent M (e, s)) (Fin.last j).castSucc}

variable {σ : BordismFamily (j + 2) m k a.len}
  {dom : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin (j + 2) → ℝ)}
  {F : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len → ℝ} {p : Fin (j + 2)}
  {q : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len}

/-- A time given by a function on a patch has its derivative. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.fibreDeriv_time
    (h : IsPatchOf σ.total univ dom φ) (hq : q ∈ dom)
    {r : Fin (j + 2)} {f : (Fin (j + 2) → ℝ) → ℝ} {f' : (Fin (j + 2) → ℝ) →L[ℝ] ℝ}
    (hf : ∀ x, (x, q.2) ∈ dom → (φ (x, q.2)).2 r = f x) (hf' : HasFDerivAt f f' q.1)
    (v : Fin (j + 2) → ℝ) : (fibreDeriv φ q v).2 r = f' v :=
  DFunLike.congr_fun ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (j + 2) → ℝ))).hasFDerivAt.comp q.1
        (h.smooth.hasFDerivAt (q := q) hq)).unique
    (hf'.congr_of_eventuallyEq (eventuallyEq_of_mem
      ((h.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) hf))) v

variable (h : IsPatchOf σ.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
  (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
  (hpen : ∀ q ∈ dom, (φ q).2 (Fin.last j).castSucc = q.1 p)
  (hlast : ∀ q ∈ dom, (φ q).2 (Fin.last (j + 1)) = F q)

include hF in
/-- The function is smooth in each member. -/
theorem contDiff_member (s : Canon.TopologicalSimplex a.len) :
    ContDiff ℝ ∞ fun x ↦ F (x, s) :=
  contDiff_iff_contDiffAt.2 fun x ↦ hF.1 (x, s) trivial

include hF in
/-- The values along the axis are smooth along fibres. -/
theorem isSmoothAlongFibres_axisProfile : IsSmoothAlongFibres (axisProfile p F) univ := by
  have h₁ := hF.comp_right isOpen_univ (ContinuousLinearMap.single ℝ (fun _ : Fin (j + 2) ↦ ℝ) p)
  exact h₁.mono fun _ _ ↦ trivial

include h hF hpen hlast in
/-- The derivatives of the two last times. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.fibreDeriv_lastTwo
    (hq : q ∈ dom) (v : Fin (j + 2) → ℝ) :
    (fibreDeriv φ q v).2 (Fin.last j).castSucc = v p ∧
      (fibreDeriv φ q v).2 (Fin.last (j + 1)) = fderiv ℝ (fun x ↦ F (x, q.2)) q.1 v :=
  ⟨h.fibreDeriv_time hq (f := fun x ↦ x p) (fun x hx ↦ hpen (x, q.2) hx)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt v,
    h.fibreDeriv_time hq (fun x hx ↦ hlast (x, q.2) hx)
      (((contDiff_member hF q.2).differentiable (by simp)) q.1).hasFDerivAt v⟩

include h hF hA hpen hlast

/-- **The values along the axis form a fold curve.** -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.isFoldCurve_axisLine :
    IsFoldCurve (lastTwoGrid (gridOf σ.intervals)) (axisProfile p F)
      (axisSet dom (axisLine p)) := by
  refine h.isFoldCurve_axisSet (continuous_axisLine p) (isSmoothAlongFibres_axisProfile hF)
    (fun s X ↦ (hA s).third X)
    (fun z hz ↦ (hpen _ hz).trans (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p z.1))
    (fun z hz ↦ hlast _ hz) fun z hz v ↦ ?_
  obtain ⟨h₀, h₁⟩ := h.fibreDeriv_lastTwo hF hpen hlast hz v
  rw [h₀, h₁]
  exact ((hA z.2).fderiv_single ((contDiff_member hF z.2).differentiable (by simp)) z.1 v).trans
    (mul_comm _ _)

/-- The member submerses onto the two last times exactly off the axis. -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.not_surjects_lastTwo_iff (hq : q ∈ dom) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2)))
      (Fin.last j).castSucc ↔ q.1 = Pi.single p (q.1 p) := by
  set f := fun x ↦ F (x, q.2)
  have hd := h.fibreDeriv_lastTwo hF hpen hlast hq
  refine ⟨fun hs ↦ ?_, fun e ↦ h.not_surjects_of_proportional hq
    (c := deriv (axisRestriction f p) (q.1 p)) (fun v ↦ ?_) le_rfl⟩
  · refine (hA q.2).eq_single ((contDiff_member hF q.2).of_le (WithTop.coe_le_coe.2 le_top))
      fun v hv ↦ ?_
    by_contra hv₁
    refine hs fun w ↦ ?_
    rw [h.verticalTangent_eq hq]
    set u : Fin (j + 2) → ℝ := Pi.single p (w (Fin.last j).castSucc)
    refine ⟨_, Submodule.mem_map_of_mem (LinearMap.mem_range_self _
      (u + ((w (Fin.last (j + 1)) - fderiv ℝ f q.1 u) / fderiv ℝ f q.1 v) • v)), fun r hr ↦ ?_⟩
    change (fibreDeriv φ q _).2 r = w r
    induction r using Fin.lastCases with
    | last =>
      rw [(hd _).2, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₁]
      ring
    | cast r =>
      obtain rfl : r = Fin.last j :=
        le_antisymm (Fin.le_last r) (Fin.castSucc_le_castSucc_iff.1 hr)
      rw [(hd _).1]
      simp [u, hv]
  · rw [(hd v).1, (hd v).2]
    conv_lhs => rw [e]
    exact ((hA q.2).fderiv_single ((contDiff_member hF q.2).differentiable (by simp)) _ v).trans
      (mul_comm _ _)

/-- **The fold points of a member are those of the axis.** -/
theorem _root_.CobordismGeneral.Sites.IsPatchOf.mem_foldPoints_iff {e : Bordism.Ambient (j + 2)}
    {s : Canon.TopologicalSimplex a.len} :
    e ∈ foldPoints σ.total s ↔ ∃ X, (X, s) ∈ axisSet dom (axisLine p) ∧
      (inclPoint N (φ (axisLine p (X, s), s), s)).1 = e := by
  refine ⟨fun ⟨hmem, hs⟩ ↦ ?_, ?_⟩
  · obtain ⟨⟨u, t⟩, hq, he⟩ : (e, s) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
      rw [h.image_eq]
      exact ⟨trivial, hmem⟩
    obtain rfl : t = s := by simpa [inclPoint_eq] using congrArg Prod.snd he
    rw [← he] at hs
    have e' : u = Pi.single p (u p) := (h.not_surjects_lastTwo_iff hF hA hpen hlast hq).1 hs
    have hax : axisLine p (u p, t) = u := e'.symm
    refine ⟨u p, by rw [mem_axisSet, hax]; exact hq, ?_⟩
    rw [hax]
    exact congrArg Prod.fst he
  · rintro ⟨X, hX, rfl⟩
    have e : axisLine p (X, s) = Pi.single p (axisLine p (X, s) p) := by
      simp only [axisLine, Pi.single_eq_same]
    obtain ⟨-, hm⟩ := h.mem_inter hX
    have hs := (h.not_surjects_lastTwo_iff hF hA hpen hlast hX).2 e
    simp only [inclPoint_eq] at hm hs ⊢
    exact ⟨hm, hs⟩

end CobordismGeneral.Generation
