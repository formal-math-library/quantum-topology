import Canon.CobordismProgram.Strata.Proofs.Excision.TwoRegions
import Canon.CobordismProgram.Strata.Proofs.Excision.WallThin
import Canon.CobordismProgram.Strata.Proofs.WallShear.Local

/-!
# Cuts transverse to a wall, and excision for two regions along a wall

Over a cut of a direction a bordism with a wall meets the wall regularly: there the first
coordinate of `ℝ^∞` and the times from that direction on are jointly regular.  This is an open
condition at the points.  A side condition which fails over cuts only at critical points of the
wall allows excision for two open regions which between them hold all points, in any dimension.

## Main definitions

* `CobordismProgram.Excision.wallCut D i`: the condition at the points over a cut.

## Main results

* `CobordismProgram.Strata.eventually_surjectsOntoWallTimesFrom`.
* `CobordismProgram.Excision.isLocal_union_le_sideSub_of_wallThin`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub singleSub narrowSub)
open scoped Topology

noncomputable section

namespace CobordismProgram.Strata

variable {n : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Near a point at which the first coordinate and the times from a direction on are jointly
regular on the tangent space they are so at all points of the family. -/
theorem eventually_surjectsOntoWallTimesFrom {I : IntervalGrid k a.len}
    {M : Set (Point n a.len)} (hM : IsBordismFamily I M) {i : Fin n} {p : Point n a.len}
    (hp : p ∈ M) (hs : SurjectsOntoWallTimesFrom (verticalTangent M p) i) :
    ∀ᶠ q in 𝓝 p, q ∈ M → SurjectsOntoWallTimesFrom (verticalTangent M q) i := by
  obtain ⟨N₀, h⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := h (N₀ + 1) (Nat.le_succ _)
  set N := N₀ + 1
  obtain ⟨q₀, rfl⟩ := exists_inclPoint (hN p hp)
  let τ : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ × ({j // i ≤ j} → ℝ) :=
    ((ContinuousLinearMap.proj (0 : Fin N)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun j =>
        (ContinuousLinearMap.proj j.1).comp (ContinuousLinearMap.snd ℝ _ _))
  have h0 : ∀ v : (Fin N → ℝ) × (Fin n → ℝ), (inclLinear n N v).1 0 = v.1 0 := fun v ↦ by
    simp [inclLinear, N]
  have hτ : ∀ w, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {v | (v, q₀.2) ∈ inclPoint N ⁻¹' M} q₀.1), τ v = w := by
    classical
    intro w
    obtain ⟨v, hv, hv0, hvw⟩ := hs w.1 fun j => if h : i ≤ j then w.2 ⟨j, h⟩ else 0
    rw [verticalTangent_inclPoint hN] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨v', hv', Prod.ext ((h0 v').symm.trans hv0)
      (funext fun j => (hvw j.1 j.2).trans (dif_pos j.2))⟩
  obtain ⟨T, π, O, W, sec, -, hπ, hπτ, hO, hW, hqW, hsec, hval, huniq⟩ :=
    hfam.exists_graph_preserving_map (p := q₀) hp τ hτ
  let pr : Point n a.len → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len :=
    fun y => (projLinear n N y.1, y.2)
  have hpr : Continuous pr :=
    ((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd
  have hpq : pr (inclPoint N q₀) = q₀ := by
    change (projLinear n N (inclPoint N q₀).1, (inclPoint N q₀).2) = q₀
    rw [inclPoint_eq, projLinear_inclLinear]
  filter_upwards [(hW.preimage hpr).mem_nhds (show pr (inclPoint N q₀) ∈ W by rwa [hpq])]
    with q hqW' hq
  have hincl : inclPoint N (pr q) = q := inclPoint_projLinear (hN q hq)
  have hqT : pr q ∈ inclPoint N ⁻¹' M := by rwa [mem_preimage, hincl]
  obtain ⟨hqO, -⟩ := huniq _ hqW' hqT
  rw [← hincl, verticalTangent_inclPoint hN,
    span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hqW' hqT]
  have hd := hsec.hasFDerivAt hqO
  -- the section keeps the first coordinate and the times from the direction on
  have hkey : τ.comp (fibreDeriv sec (π (pr q).1, (pr q).2)) = τ.comp T.subtypeL := by
    have h₂ : HasFDerivAt (fun t : T => τ (sec (t, (pr q).2))) (τ.comp T.subtypeL)
        (π (pr q).1) := by
      refine (τ.comp T.subtypeL).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left _).continuousAt.eventually_mem (hO.mem_nhds hqO)]
        with t ht
      rw [← hπτ, (hval _ ht).2]
      rfl
    exact (τ.hasFDerivAt.comp _ hd).unique h₂
  intro c w
  obtain ⟨v, -, hv⟩ := hτ (c, fun j => w j.1)
  have hk := DFunLike.congr_fun hkey (π v)
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hπτ, hv] at hk
  exact ⟨inclLinear n N (fibreDeriv sec (π (pr q).1, (pr q).2) (π v)),
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _),
    (h0 _).trans (congrArg Prod.fst hk), fun j hj => congrFun (congrArg Prod.snd hk) ⟨j, hj⟩⟩

end CobordismProgram.Strata

namespace CobordismProgram.Excision

open CobordismLow
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom IsWallThinOver
  eventually_surjectsOntoWallTimesFrom verticalTangent_eq_of_isAlikeAt)

section WallCut

variable {n : ℕ} (D : FieldType n)

/-- Over a cut of the direction `i` a point of the wall is a regular point of the first coordinate
and the times from `i` on. -/
def wallCut (i : Fin n) : PointProperty D :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 →
    SurjectsOntoWallTimesFrom (verticalTangent x.family.total p.1) i

/-- Regularity along the wall over a cut is a condition at the points. -/
theorem isPointProperty_wallCut {n : ℕ} (D : FieldType n) (i : Fin n) :
    IsPointProperty (wallCut D i) := by
  obtain _ | n := n
  · exact i.elim0
  exact
    { congr := fun h ↦ by simp only [wallCut, verticalTangent_eq_of_isAlikeAt h, h.fst_eq]
      isOpen := fun x ↦ by
        simp only [wallCut, imp_iff_not_or, Set.ofPred_or]
        refine (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
          (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_)
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (eventually_surjectsOntoWallTimesFrom x.family.isBordismFamily_total p.2 hp)] with q hq
        exact hq q.2 }

end WallCut

variable {n : ℕ} {D : FieldType n} {P Q : PointProperty D}
  (hP : IsPointProperty P) (hQ : IsPointProperty Q) {S : Side D}
  (hcov : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌)
    (p : y.family.total), S.everywhere y p → P y p ∨ Q y p)

include hcov in
/-- **Excision for two regions along a wall.** When a side condition fails over cuts only at
critical points of the wall, the families with the side condition inside one of two regions which
between them hold all points include locally in all families with the side condition. -/
theorem isLocal_union_le_sideSub_of_wallThin
    (hcut : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (θ : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (p : θ.family.total),
        SurjectsOntoTimesFrom (verticalTangent θ.family.total p.1) i →
        (p.1.1.1 0 = 0 → SurjectsOntoWallTimesFrom (verticalTangent θ.family.total p.1) i) →
          S.overCut i θ p) :
    Local.IsLocal (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (Local.Sub.union (pointSub hP) (pointSub hQ)) (sideSub S))) :=
  isLocal_union_le_sideSub_of_singleSub hP hQ
    (isLocal_singleSub_le_sideSub_of_wallThin _ hcut (exists_nhds_or hP hQ hcov))

end CobordismProgram.Excision
