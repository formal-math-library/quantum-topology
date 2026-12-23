import Canon.Export.Skein.PlusStated
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Export.Skein.VerticalLift
import Canon.Export.Surface.NormalColouring
import Canon.Lemmas.Export.Skein.VerticalLift
import Canon.Lemmas.Skein.HalfPlaneOpens
import Canon.Lemmas.Skein.HalfPlaneTriangle
import Canon.Skein.MullerBasis
import Mathlib.Tactic.FinCases

/-!
# The shifted U-turn

In the half-plane with the marked points `(0, 0)` and `(0, 1)` the U-turn between them is a simple
diagram. Slid along the boundary into the edges before its two marked points it becomes an arc
from `(0, -1 / 2)` to `(0, 1 / 2)` in the punctured half-plane.
-/

open Set Skein Skein.MarkedHalfPlane
open scoped Manifold ContDiff

noncomputable section

namespace Export.ShiftedUTurn

/-- The plane has dimension two. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

open Skein.HomotopicMulticurves (MarkedCurve MarkedCurve.domain IsMarkedCurve)

/-- The U-turn, constant outside the unit interval. -/
def coreFun (t : ℝ) : EuclideanHalfSpace 2 :=
  arch id (projIcc 0 1 zero_le_one t)

/-- The U-turn is a curve between the marked points. -/
theorem isMarkedCurve_coreFun :
    IsMarkedCurve (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) false coreFun := by
  have he : EqOn coreFun (arch id) (Icc 0 1) := fun t ht => by
    simp [coreFun, projIcc_of_mem _ ht]
  rw [compl_opens]
  refine ⟨fun h => absurd h (by simp), fun _ t => by simp [coreFun, projIcc_val],
    (contMDiffOn_arch contDiff_id).congr he, fun t ht => ?_, fun _ => ?_, ?_⟩
  · have h := mfderivWithin_arch_ne_zero (g := id) contDiff_id ht (Or.inr (by simp))
    have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) coreFun (Icc 0 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch id) (Icc 0 1) t :=
      mfderivWithin_congr he (he ht)
    exact fun h0 => h (e.symm.trans h0)
  · rw [he (left_mem_Icc.2 zero_le_one), he (right_mem_Icc.2 zero_le_one)]
    exact ⟨arch_mem_marks (Or.inl rfl) (Or.inl rfl), arch_mem_marks (Or.inr rfl) (Or.inr rfl)⟩
  · rintro t (h | h)
    · simp at h
    · rw [he (Ioo_subset_Icc_self h)]
      exact arch_mem_opens h

/-- The U-turn as a curve. -/
def core : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) :=
  ⟨(false, coreFun), isMarkedCurve_coreFun⟩

/-- The U-turn is injective on the unit interval. -/
theorem injOn_coreFun : InjOn coreFun (Icc 0 1) := fun s hs t ht e => by
  simp only [coreFun, projIcc_of_mem _ hs, projIcc_of_mem _ ht] at e
  exact injective_arch_id e

/-- The U-turn by itself is a simple multicurve. -/
theorem isSimpleMulticurve_core :
    IsSimpleMulticurve (Finset.univ.val.map fun _ : Fin 1 => core) := by
  classical
  have hX : ((Finset.univ : Finset (Fin 1)).val.map fun _ => core) = {core} := by simp
  rw [hX]
  have hsub : ∀ p, (multicurveStrands
      ({core} : Multiset (MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) _)) p).Subsingleton := by
    rintro p ⟨x, s⟩ ⟨hs, hx⟩ ⟨y, t⟩ ⟨ht, hy⟩
    have : Subsingleton ({core} : Multiset (MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) _)) :=
      Fintype.card_le_one_iff_subsingleton.1 (by simp)
    obtain rfl : x = y := Subsingleton.elim _ _
    have hxc : (x : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) _) = core :=
      Multiset.mem_singleton.1 (Multiset.coe_mem (x := x))
    simp only [hxc] at hs ht hx hy
    exact Prod.ext rfl (injOn_coreFun hs ht (hx.trans hy.symm))
  refine ⟨fun p => ⟨fun s hs s' hs' hne => absurd (hsub p hs hs') hne, fun _ => ?_⟩,
    fun p _ => hsub p, fun c hc => ?_⟩
  · exact (encard_le_one_iff_subsingleton.2 (hsub p)).trans one_le_two
  · rw [Multiset.mem_singleton] at hc
    subst hc
    exact ⟨fun h => absurd h.1 (by simp [core, MarkedCurve.loop]), fun h => zero_ne_one
      (injOn_coreFun (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h.2.2.1)⟩

/-- The U-turn leaves the boundary transversely. -/
theorem outward_core_ne_zero {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    (core.outward t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) coreFun (Icc 0 1) t :=
    (isMarkedCurve_coreFun.2.2.1).mdifferentiableOn (by simp) t hI
  have hder : HasDerivWithinAt (fun s : ℝ => (coreFun s).val 0) (1 - 2 * t) (Icc 0 1) t := by
    have a : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
      (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
    rw [show (1 : ℝ) * (1 - t) + t * -1 = 1 - 2 * t by ring] at a
    refine a.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
      simp [coreFun, projIcc_of_mem _ hs, arch_val_zero, max_eq_left this]
    · have : 0 ≤ t * (1 - t) := mul_nonneg hI.1 (by linarith [hI.2])
      simp [coreFun, projIcc_of_mem _ hI, arch_val_zero, max_eq_left this]
  have hu := uniqueDiffOn_Icc zero_lt_one t hI
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (coreFun u).val
  have hm : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) coreFun (Icc 0 1) t = fderivWithin ℝ F (Icc 0 1) t := by
    have h := hd.mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2)
    simp [writtenInExtChartAt, Function.comp_def] at h
    exact h
  have hF : DifferentiableWithinAt ℝ F (Icc 0 1) t := by
    have := hd.2
    simp [DifferentiableWithinAtProp, Function.comp_def] at this
    exact this
  have hv : (fderivWithin ℝ F (Icc 0 1) t (1 : ℝ)) 0 = 1 - 2 * t := by
    have h1 := ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt t
      hF.hasFDerivWithinAt).fderivWithin hu
    have h2 := hder.hasFDerivWithinAt.fderivWithin hu
    have h3 := DFunLike.congr_fun (h1.symm.trans h2) (1 : ℝ)
    simpa using h3
  have hne : (1 : ℝ) - 2 * t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  intro h0
  have key : ∀ w : EuclideanSpace ℝ (Fin 2), w = fderivWithin ℝ F (Icc 0 1) t (1 : ℝ) ∨
      w = -fderivWithin ℝ F (Icc 0 1) t (1 : ℝ) → w 0 ≠ 0 := by
    rintro w (rfl | rfl)
    · exact hv.trans_ne hne
    · rw [PiLp.neg_apply, hv]
      exact neg_ne_zero.2 hne
  refine key _ ?_ h0
  by_cases h1 : t = 1
  · right
    refine (if_pos h1).trans ?_
    exact congrArg Neg.neg (DFunLike.congr_fun hm (1 : ℝ))
  · left
    refine (if_neg h1).trans ?_
    exact DFunLike.congr_fun hm (1 : ℝ)

/-- The tangle of the U-turn, the end at `(0, 1)` above. -/
def tangle : MarkedTangle (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) :=
  uTurnOpens 0 2 (by norm_num)

/-- It is the tangle of a simple diagram. -/
theorem isSimpleDiagramTangle_tangle :
    IsSimpleDiagramTangle tangle (fun _ : Fin 1 => core.loop) fun _ => core.toFun := by
  refine ⟨⟨fun _ => core, fun _ => ⟨rfl, rfl⟩, isSimpleMulticurve_core,
    fun _ _ t ht => outward_core_ne_zero ht⟩,
    fun _ t => 0 + (2 - 0) * t, 1 / 2, by norm_num,
    fun _ => ⟨by fun_prop, fun h => absurd h (by simp [core, MarkedCurve.loop])⟩, ?_⟩
  rw [tangle, uTurnOpens, arcTangle_bands, iUnion_const]
  refine image_congr fun p hp => ?_
  obtain ⟨t, s⟩ := p
  have ht : t ∈ Icc (0 : ℝ) 1 := hp.1
  show _ = verticalBand coreFun _ _ (t, s)
  simp [verticalBand, coreFun, projIcc_of_mem _ ht]

/-- The slid U-turn as a curve in the half-plane. -/
def slid (t : ℝ) : EuclideanHalfSpace 2 :=
  arch (fun u => u - 1 / 2) (projIcc 0 1 zero_le_one t)

/-- The slid U-turn avoids the marked points. -/
theorem slid_mem_opens (t : ℝ) : slid t ∈ opens := by
  rw [mem_opens_iff]
  rintro ⟨h0, h1⟩
  have hp := (projIcc (0 : ℝ) 1 zero_le_one t).2
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hu
  simp only [slid, arch_val_zero, arch_val_one, ← hu] at h0 h1
  have hu0 : u * (1 - u) ≤ 0 := h0 ▸ le_max_left _ _
  rcases h1 with h1 | h1
  · have : u = 1 / 2 := by linarith
    rw [this] at hu0
    norm_num at hu0
  · linarith [hp.2]

/-- The slid U-turn in the punctured half-plane. -/
def shift (t : ℝ) : opens :=
  ⟨slid t, slid_mem_opens t⟩

/-- On the unit interval the slid U-turn is an arch. -/
theorem slid_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : slid t = arch (fun u => u - 1 / 2) t := by
  simp [slid, projIcc_of_mem _ ht]

/-- The slid U-turn is smooth. -/
theorem contMDiffOn_shift : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ shift (Icc 0 1) := fun t ht =>
  HalfPlaneOpens.contMDiffWithinAt_opens_of_coe
    (((contMDiffOn_arch (by fun_prop)).congr fun _ hs => slid_eq hs) t ht)

/-- The slid U-turn is immersed. -/
theorem mfderivWithin_shift_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) shift (Icc 0 1) t ≠ 0 := by
  intro h0
  have hd := contMDiffOn_shift.mdifferentiableOn (by simp) t ht
  have hi : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : opens → EuclideanHalfSpace 2)
      (shift t) := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hu := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hc := mfderiv_comp_mfderivWithin t hi hd hu
  rw [h0, ContinuousLinearMap.comp_zero] at hc
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) slid (Icc 0 1) t =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch fun u => u - 1 / 2) (Icc 0 1) t :=
    mfderivWithin_congr (fun s hs => slid_eq hs) (slid_eq ht)
  exact mfderivWithin_arch_ne_zero (g := fun u => u - 1 / 2) (by fun_prop) ht
    (Or.inr (by simp)) (e.symm.trans hc)

/-- The slid U-turn is injective. -/
theorem injOn_shift : InjOn shift (Icc 0 1) := fun s hs t ht e => by
  have h := congrArg (fun y : opens => (y : EuclideanHalfSpace 2).val 1) e
  simp only [shift, slid_eq hs, slid_eq ht, arch_val_one] at h
  linarith

/-- It meets the boundary exactly at its ends. -/
theorem shift_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shift t ∈ (𝓡∂ 2).boundary opens ↔ t = 0 ∨ t = 1 := by
  rw [HalfPlaneOpens.mem_boundary_opens_iff, ← arch_mem_boundary_iff (fun u => u - 1 / 2) ht,
    Manifold.mem_boundary_euclideanHalfSpace_iff, ← slid_eq ht]
  rfl

/-- The band over the slid U-turn is a boundary tangle. -/
theorem isTangleParam_shift : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary opens)
    (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand shift (fun t => 2 * t) (1 / 2)) :=
  isTangleParam_verticalArc _ contMDiffOn_shift (fun _ h => mfderivWithin_shift_ne_zero h)
    (by fun_prop) (by norm_num) injOn_shift (fun _ h => shift_mem_boundary_iff h)
    ((shift_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((shift_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
    (fun _ => by norm_num)

/-- The lifts of the slid U-turn, with the state `ε` on both ends. -/
def lifted (ε : ℤˣ) : StatedSurfaceTangle (𝓡∂ 2) opens :=
  arcTangle isTangleParam_shift ε ε

/-- They are vertical lifts of the slid U-turn. -/
theorem isVerticalLift_lifted (ε : ℤˣ) :
    IsVerticalLift (lifted ε) (fun _ : Fin 1 => false) fun _ => shift := by
  refine isVerticalLift_of_crossingless
    (fun _ => ⟨contMDiffOn_shift, fun _ h => mfderivWithin_shift_ne_zero h,
      fun h => absurd h (by simp)⟩)
    (fun i s hs j t ht e => ⟨Subsingleton.elim i j, Or.inl (injOn_shift hs ht e)⟩)
    (η := fun _ t => 2 * t) (r := 1 / 2) (by norm_num)
    (fun _ => ⟨by fun_prop, fun h => absurd h (by simp)⟩) ?_
  rw [lifted, arcTangle_bands, iUnion_const]
  rfl

/-- With the state `+` the lift is plus stated. -/
theorem isPlusStated_lifted : IsPlusStated (lifted 1) := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hp <;>
    fin_cases j <;> exact absurd h (by decide)

/-- With the state `-` it is not. -/
theorem not_isPlusStated_lifted : ¬ IsPlusStated (lifted (-1)) := fun h => by
  have : verticalBand shift (fun t => 2 * t) (1 / 2) (0, 0) ∈ (lifted (-1)).1.2 (-1) :=
    ⟨0, 0, by norm_num, Or.inl ⟨rfl, rfl⟩⟩
  rw [h] at this
  exact this

/-- Over the boundary, the lift has points over the two ends only. -/
theorem val_one_of_mem {ε : ℤˣ} {p : opens × ℝ} (hp : p ∈ (lifted ε).1.1)
    (hb : p.1 ∈ (𝓡∂ 2).boundary opens) :
    (p.1 : EuclideanHalfSpace 2).val 1 = -(1 / 2) ∧ p.2 ≤ 1 / 2 ∨
      (p.1 : EuclideanHalfSpace 2).val 1 = 1 / 2 ∧ 3 / 2 ≤ p.2 := by
  rw [lifted, arcTangle_bands] at hp
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hp
  simp only [verticalBand] at hb ⊢
  rcases (shift_mem_boundary_iff ht).1 hb with rfl | rfl
  · left
    refine ⟨?_, by linarith [hs.2]⟩
    show (slid 0).val 1 = _
    rw [slid_eq (left_mem_Icc.2 zero_le_one), arch_val_one]
    norm_num
  · right
    refine ⟨?_, by linarith [hs.1]⟩
    show (slid 1).val 1 = _
    rw [slid_eq (right_mem_Icc.2 zero_le_one), arch_val_one]
    norm_num

/-- The two ends lie on two boundary edges, so the lift is positively ordered. -/
theorem isPositivelyOrdered_lifted (ε : ℤˣ) (o : Manifold.Orientation (𝓡∂ 2) opens) :
    (lifted ε).IsPositivelyOrdered o := by
  rintro p hp q hq ⟨ψ, ⟨hψ, -, hinj, hbd⟩, x, hx, y, hy, hx0, hy0, hlt, ex, ey⟩
  exfalso
  have hpb : p.1 ∈ (𝓡∂ 2).boundary opens := ex ▸ (hbd x).2 hx0
  have hqb : q.1 ∈ (𝓡∂ 2).boundary opens := ey ▸ (hbd y).2 hy0
  by_cases heq : p.1 = q.1
  · rw [hinj hx hy (ex.trans (heq.trans ey.symm))] at hlt
    exact lt_irrefl _ hlt
  let f : ℝ → ℝ := fun s => (ψ (HalfPlaneBand.pt 0 s) : EuclideanHalfSpace 2).val 1
  have hpt : ∀ z : EuclideanHalfSpace 2, z.val 0 = 0 → HalfPlaneBand.pt 0 (z.val 1) = z := by
    intro z hz
    refine halfPlane_ext ?_ (HalfPlaneBand.pt_val_one _ _)
    rw [HalfPlaneBand.pt_val_zero, hz, max_self]
  have hf : Continuous f := by
    have hcpt : Continuous fun s : ℝ => HalfPlaneBand.pt 0 s := by
      refine (𝓡∂ 2).continuous_symm.comp ?_
      fun_prop
    exact ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp (hψ.continuous.comp hcpt))))
  have fx : f (x.val 1) = (p.1 : EuclideanHalfSpace 2).val 1 := by simp only [f, hpt x hx0, ex]
  have fy : f (y.val 1) = (q.1 : EuclideanHalfSpace 2).val 1 := by simp only [f, hpt y hy0, ey]
  have hz : ∀ s, f s ≠ 0 := fun s h => by
    have h0 : (ψ (HalfPlaneBand.pt 0 s) : EuclideanHalfSpace 2).val 0 = 0 :=
      (HalfPlaneOpens.mem_boundary_opens_iff _).1
        ((hbd _).2 (by simp [HalfPlaneBand.pt_val_zero]))
    exact (mem_opens_iff _).1 (ψ (HalfPlaneBand.pt 0 s)).2 ⟨h0, Or.inl h⟩
  have hext : ∀ a b : opens, a ∈ (𝓡∂ 2).boundary opens → b ∈ (𝓡∂ 2).boundary opens →
      (a : EuclideanHalfSpace 2).val 1 = (b : EuclideanHalfSpace 2).val 1 → a = b :=
    fun a b ha hb h => Subtype.ext (halfPlane_ext
      (((HalfPlaneOpens.mem_boundary_opens_iff a).1 ha).trans
        ((HalfPlaneOpens.mem_boundary_opens_iff b).1 hb).symm) h)
  rcases val_one_of_mem hp hpb with ⟨hp1, -⟩ | ⟨hp1, -⟩ <;>
    rcases val_one_of_mem hq hqb with ⟨hq1, -⟩ | ⟨hq1, -⟩
  · exact heq (hext _ _ hpb hqb (hp1.trans hq1.symm))
  · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (f := f) (a := x.val 1) (b := y.val 1)
      hf.continuousOn (show (0 : ℝ) ∈ uIcc (f (x.val 1)) (f (y.val 1)) by
        rw [fx, fy, hp1, hq1]; exact Set.mem_uIcc.2 (Or.inl ⟨by norm_num, by norm_num⟩))
    exact hz s hs
  · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (f := f) (a := x.val 1) (b := y.val 1)
      hf.continuousOn (show (0 : ℝ) ∈ uIcc (f (x.val 1)) (f (y.val 1)) by
        rw [fx, fy, hp1, hq1]; exact Set.mem_uIcc.2 (Or.inr ⟨by norm_num, by norm_num⟩))
    exact hz s hs
  · exact heq (hext _ _ hpb hqb (hp1.trans hq1.symm))

/-- The slid U-turn prolonged along the boundary line to the marked points. -/
def prolonged (t : ℝ) : EuclideanHalfSpace 2 :=
  HalfPlaneBand.pt (max ((3 * t - 1) * (2 - 3 * t)) 0)
    (9 / 4 * |t - 1 / 3| - 3 / 4 * |t - 2 / 3| - 1 / 4)

/-- A point of the side `k` of the triangle. -/
def sidePoint (k : Fin 3) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Surface.idealTriangle :=
  ⟨fun i => if i = k then 1 - u else if i = k + 1 then u else 0,
    ⟨fun i => by dsimp only; split_ifs <;> linarith [hu.1, hu.2],
      by fin_cases k <;> simp [Fin.sum_univ_three]⟩,
    fun i => by dsimp only; split_ifs <;> linarith [hu.1, hu.2]⟩

/-- A boundary point with second coordinate negative is on the side that ends at the first marked
point, one between the marked points on the side from the first to the second. -/
theorem isBoundaryTail_prolonged :
    IsBoundaryTail triangulation prolonged ∧
      IsBoundaryTail triangulation (fun t => prolonged (1 - t)) := by
  have hedge : ∀ k : Fin 3, triangulation.IsBoundaryEdge (triangulation.side () k) := fun k =>
    ⟨((), k), rfl, fun p hp => Prod.ext rfl hp⟩
  constructor
  · refine ⟨(), 2, fun t => 1 / (1 + 3 * t), hedge 2, ?_, fun t ht => ?_⟩
    · have : ContinuousAt (fun t : ℝ => 1 / (1 + 3 * t)) 0 := by
        refine continuousAt_const.div (by fun_prop) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · have hu : 1 / (1 + 3 * t) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by have := ht.1; positivity, ?_⟩
        rw [div_lt_one (by linarith [ht.1])]
        linarith [ht.1]
      set u := 1 / (1 + 3 * t) with hudef
      refine ⟨toPlane (sidePoint 2 hu), halfPlane_ext ?_ ?_, sidePoint 2 hu, ?_, ?_, rfl⟩
      · rw [toPlane_val_zero, prolonged, HalfPlaneBand.pt_val_zero]
        have h3 : (3 * t - 1) * (2 - 3 * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith [ht.2])
        simp [max_eq_right h3, toU, sidePoint, le_of_lt hu.1]
      · rw [toPlane_val_one, prolonged, HalfPlaneBand.pt_val_one,
          abs_of_nonpos (by linarith [ht.2] : t - 1 / 3 ≤ 0),
          abs_of_nonpos (by linarith [ht.2] : t - 2 / 3 ≤ 0)]
        simp [toW, sidePoint]
        rw [hudef]
        have : 1 + 3 * t ≠ 0 := by linarith [ht.1]
        field_simp
        ring
      all_goals simp [sidePoint, hudef]
  · refine ⟨(), 0, fun t => 1 - 3 * t / 2, hedge 0, ?_, fun t ht => ?_⟩
    · have : ContinuousAt (fun t : ℝ => 1 - 3 * t / 2) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · have hu : 1 - 3 * t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨toPlane (sidePoint 0 hu), halfPlane_ext ?_ ?_, sidePoint 0 hu, ?_, ?_, rfl⟩
      · show _ = (prolonged (1 - t)).val 0
        rw [toPlane_val_zero, prolonged, HalfPlaneBand.pt_val_zero]
        have h3 : (3 * (1 - t) - 1) * (2 - 3 * (1 - t)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
        simp [max_eq_right h3, toU, sidePoint]
      · show _ = (prolonged (1 - t)).val 1
        rw [toPlane_val_one, prolonged, HalfPlaneBand.pt_val_one,
          abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t - 1 / 3),
          abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t - 2 / 3)]
        simp [toW, sidePoint]
        ring
      all_goals simp [sidePoint]

/-- The slid U-turn is a shift of the U-turn off the marked points. -/
theorem isBoundaryShift_shift :
    IsBoundaryShift triangulation (fun _ : Fin 1 => core.loop) (fun _ => core.toFun)
      fun _ => shift := by
  refine ⟨fun _ h => core.2.2.2.2.2.1 h, fun _ => contMDiffOn_shift.continuousOn,
    fun i s hs j t ht e => ⟨Subsingleton.elim i j, Or.inl (injOn_shift hs ht e)⟩,
    fun _ h => absurd h (by simp [core, MarkedCurve.loop]), fun _ _ => ?_⟩
  let H : ℝ × ℝ → EuclideanHalfSpace 2 := fun p =>
    HalfPlaneBand.pt ((1 - p.1) * max (p.2 * (1 - p.2)) 0 +
        p.1 * max ((3 * p.2 - 1) * (2 - 3 * p.2)) 0)
      ((1 - p.1) * p.2 + p.1 * (9 / 4 * |p.2 - 1 / 3| - 3 / 4 * |p.2 - 2 / 3| - 1 / 4))
  refine ⟨prolonged, H, fun t ht => ?_, isBoundaryTail_prolonged.1, isBoundaryTail_prolonged.2,
    ?_, fun t ht => ?_, fun s hs => ?_⟩
  · have h0 : 0 ≤ (3 * t - 1) * (2 - 3 * t) :=
      mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    have hI : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show _ = slid (3 * t - 1)
    rw [slid_eq hI]
    refine halfPlane_ext ?_ ?_
    · rw [prolonged, HalfPlaneBand.pt_val_zero, arch_val_zero, max_eq_left h0, max_eq_left h0]
      ring_nf
      exact (max_eq_left (by nlinarith)).symm
    · rw [prolonged, HalfPlaneBand.pt_val_one, arch_val_one,
        abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - 1 / 3),
        abs_of_nonpos (by linarith [ht.2] : t - 2 / 3 ≤ 0)]
      ring
  · refine Continuous.continuousOn ((𝓡∂ 2).continuous_symm.comp ?_)
    fun_prop
  · refine ⟨halfPlane_ext ?_ ?_, halfPlane_ext ?_ ?_⟩
    · simp [H, core, MarkedCurve.toFun, coreFun, projIcc_of_mem _ ht, HalfPlaneBand.pt_val_zero,
        arch_val_zero]
    · simp [H, core, MarkedCurve.toFun, coreFun, projIcc_of_mem _ ht, HalfPlaneBand.pt_val_one,
        arch_val_one]
    · simp [H, prolonged, HalfPlaneBand.pt_val_zero]
    · simp [H, prolonged, HalfPlaneBand.pt_val_one]
  · have e0 : coreFun 0 = arch id 0 := by simp [coreFun]
    have e1 : coreFun 1 = arch id 1 := by simp [coreFun]
    refine ⟨halfPlane_ext ?_ ?_, halfPlane_ext ?_ ?_, fun t ht => ?_⟩
    · show _ = (coreFun 0).val 0
      rw [e0]; simp [H, HalfPlaneBand.pt_val_zero, arch_val_zero]
    · show _ = (coreFun 0).val 1
      rw [e0]; norm_num [H, HalfPlaneBand.pt_val_one, arch_val_one, abs_of_nonpos]
    · show _ = (coreFun 1).val 0
      rw [e1]; norm_num [H, HalfPlaneBand.pt_val_zero, arch_val_zero]
    · show _ = (coreFun 1).val 1
      rw [e1]; norm_num [H, HalfPlaneBand.pt_val_one, arch_val_one, abs_of_nonneg]
    · rw [mem_opens_iff]
      rintro ⟨h0, h1⟩
      simp only [H, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one] at h0 h1
      have hA : 0 < max (t * (1 - t)) 0 :=
        lt_max_of_lt_left (mul_pos ht.1 (by linarith [ht.2]))
      have hB : 0 ≤ max ((3 * t - 1) * (2 - 3 * t)) 0 := le_max_right _ _
      have hsum := le_max_left ((1 - s) * max (t * (1 - t)) 0 +
        s * max ((3 * t - 1) * (2 - 3 * t)) 0) 0
      rw [h0] at hsum
      have hs1 : s = 1 := by
        by_contra hne
        have : s < 1 := lt_of_le_of_ne hs.2 hne
        nlinarith [hs.1, mul_pos (by linarith : (0 : ℝ) < 1 - s) hA]
      subst hs1
      simp only [sub_self, zero_mul, zero_add, one_mul] at h0 h1
      have hB0 : (3 * t - 1) * (2 - 3 * t) ≤ 0 := by
        have := h0 ▸ le_max_left (max ((3 * t - 1) * (2 - 3 * t)) 0) 0
        exact (le_max_left _ _).trans this
      rcases abs_cases (t - 1 / 3) with ⟨e, c⟩ | ⟨e, c⟩ <;>
        rcases abs_cases (t - 2 / 3) with ⟨e', c'⟩ | ⟨e', c'⟩ <;>
        rw [e, e'] at h1 <;> rcases h1 with h1 | h1 <;> nlinarith [ht.1, ht.2, hB0]

end Export.ShiftedUTurn
