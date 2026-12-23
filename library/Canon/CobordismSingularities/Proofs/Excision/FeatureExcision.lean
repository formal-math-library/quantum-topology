import Canon.CobordismSingularities.Proofs.Excision.ThinNarrow
import Canon.CobordismSingularities.Proofs.Generic.Thinning

/-!
# Excision by general position through a feature

Let each member of a class of families have a feature of its positions so that the moves of the
times through the feature keep the class and give members whose linked points have equal features
and whose classes of features lie in allowed open sets.  Then the member deforms inside the class
to one whose members at single parameters are linked thin, and so the linked narrow families
include locally in the class.

## Main definitions

* `CobordismSingularities.Excision.halfLo θ`, `halfHi θ`: the walls of the half box.
* `CobordismSingularities.Excision.HasThinningFeature G R Z x`: a feature to deform a member by.

## Main results

* `CobordismSingularities.Excision.isLocal_linkedNarrowSub_inter_le_of_features`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Tower
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (memberOver atParam Move IsChartBound)
open CobordismLow.Stage (stageTower)
open CobordismSingularities.Generic (IsFeatureMove IsFeatureThinOver HasImmersedModels midWindow)

variable {n : ℕ} {D : FieldType n} (G : PartProperty D) (R : Linkage D)

/-- The lower walls of the box of a family trimmed by one half. -/
def halfLo {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (θ : BordismFamily n m k a.len) :
    C(Canon.TopologicalSimplex a.len, Fin n → ℝ) :=
  ⟨fun s j ↦ (trimGrid (halfScale a.len) θ.intervals j).lo 0 s,
    continuous_pi fun j ↦ (trimGrid (halfScale a.len) θ.intervals j).continuous_lo 0⟩

/-- The upper walls of the box of a family trimmed by one half. -/
def halfHi {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (θ : BordismFamily n m k a.len) :
    C(Canon.TopologicalSimplex a.len, Fin n → ℝ) :=
  ⟨fun s j ↦ (trimGrid (halfScale a.len) θ.intervals j).hi (Fin.last _) s,
    continuous_pi fun j ↦ (trimGrid (halfScale a.len) θ.intervals j).continuous_hi (Fin.last _)⟩

/-- The trimmed lower walls are inside the box. -/
theorem lt_halfLo {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (θ : BordismFamily n m k a.len)
    (s : Canon.TopologicalSimplex a.len) (j : Fin n) :
    (θ.intervals j).lo 0 s < halfLo θ s j := by
  change _ < (1 + 1 / 2) / 2 * (θ.intervals j).lo 0 s + (1 - 1 / 2) / 2 * (θ.intervals j).hi 0 s
  linarith [(θ.intervals j).lo_lt_hi 0 s]

/-- The trimmed upper walls are inside the box. -/
theorem halfHi_lt {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} (θ : BordismFamily n m k a.len)
    (s : Canon.TopologicalSimplex a.len) (j : Fin n) :
    halfHi θ s j < (θ.intervals j).hi (Fin.last _) s := by
  change (1 - 1 / 2) / 2 * (θ.intervals j).lo (Fin.last _) s +
    (1 + 1 / 2) / 2 * (θ.intervals j).hi (Fin.last _) s < _
  linarith [(θ.intervals j).lo_lt_hi (Fin.last _) s]

/-- A feature to deform a member of a class by: the members at all parameters have immersed
models over the window halfway between the half box and the edge, and the moves through the
feature carry the fields naturally, keep the class, and give, when they bring into the half box
only points of that window, members whose classes of features respect the linkage and lie in
allowed open sets. -/
def HasThinningFeature (Z : Local.Sub (fieldBord D)) {d : Local.Index n} {l : ℕ}
    (x : ((fieldBord D).obj d) _⦋l⦌) : Prop :=
  let xs : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  ∃ (N M : ℕ) (Φ : (Fin N → ℝ) → Fin M → ℝ), IsChartBound xs.1 N ∧ ContDiff ℝ ∞ Φ ∧
    (∀ s, HasImmersedModels Φ {v | inclPoint N (v, s) ∈ xs.1.total ∧
      v.2 ∈ midWindow xs.1 (halfLo xs.1) (halfHi xs.1) s}) ∧
    ∃ mv : ∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
        (F : Move n N (Canon.TopologicalSimplex a.len)), F.Fits (pullField u xs).1 →
          IsFeatureMove Φ (pullField u xs).1 F → StructuredFamily (fieldStructure D) _ _ a,
      (∀ {a c : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
        (F : Move n N (Canon.TopologicalSimplex a.len)) (h : F.Fits (pullField u xs).1)
        (hF : IsFeatureMove Φ (pullField u xs).1 F)
        (v : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)),
          pullField v (mv u F h hF) = mv (u.comp v) (F.pull v) (h.pull v) (hF.pull v)) ∧
      (∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex l))
        (F : Move n N (Canon.TopologicalSimplex a.len)) (h : F.Fits (pullField u xs).1)
        (hF : IsFeatureMove Φ (pullField u xs).1 F),
          (∀ q, F.change q = 0) → mv u F h hF = pullField u xs) ∧
      (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l))
        (F : Move n N (Canon.TopologicalSimplex a))
        (h : F.Fits (pullField (a := ⦋a⦌) u xs).1)
        (hF : IsFeatureMove Φ (pullField (a := ⦋a⦌) u xs).1 F),
          Z.Mem (mv (a := ⦋a⦌) u F h hF : ((fieldBord D).obj d) _⦋a⦌)) ∧
      ∀ (s : Canon.TopologicalSimplex l) (F : Move n N (Canon.TopologicalSimplex 0))
        (h : F.Fits (atParam xs s).1) (hF : IsFeatureMove Φ (atParam xs s).1 F),
        (∀ v t, inclPoint N (v, t) ∈ (atParam xs s).1.total →
          (v + F.change (v, t)).2 ∈ Icc (halfLo xs.1 s) (halfHi xs.1 s) →
            v.2 ∈ midWindow xs.1 (halfLo xs.1) (halfHi xs.1) s) →
        let y := mv (a := ⦋0⦌) (ContinuousMap.const _ s) F h hF
        y.family = h.moveFamily ∧ RespectsLinkage R y (fun e ↦ Φ (projLinear n N e).1) ∧
          HasAllowedClasses G y (fun e ↦ Φ (projLinear n N e).1)

variable {G R} (hG : IsPartProperty G)

/-- **Excision through features.** Inside a class whose members have features to deform them by,
the linked narrow families include locally in all members. -/
theorem isLocal_linkedNarrowSub_inter_le_of_features (hR : IsClosed R)
    {Z : Local.Sub (fieldBord D)} (hZ : IsExcisionClass Z)
    (hfeature : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), Z.Mem x →
      HasThinningFeature G R Z x) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (linkedNarrowSub R hG) Z)) := by
  refine isLocal_linkedNarrowSub_inter_le hG hR hZ fun {d l} x hx hbdry ↦ ?_
  obtain ⟨N, M, Φ, hN, hΦ, hmodel, mv, hmvnat, hmvzero, hkeep, hclass⟩ := hfeature x hx
  let xs : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
  let T := stageTower (linkedNarrowSub R hG) n
  have hTmargin : HasMargin T :=
    hasMargin_stageTower_of_windowMargin (hasWindowMargin_linkedNarrowSub hG hR)
  obtain ⟨Gm, hnat, hconst, hform, hend⟩ := Generic.exists_featureThinning xs hN Φ hΦ
    (halfLo xs.1) (halfHi xs.1) hmodel mv hmvnat hmvzero (lt_halfLo xs.1) (halfHi_lt xs.1)
    (fun y ↦ IsTrimmable T (d := d) y)
    (fun {a} y ↦ isOpen_isTrimmable hTmargin (l := a.len) y)
    (fun s F h hF hwin hth ↦ by
      obtain ⟨hfam, hlink, hcls⟩ := hclass s F h hF hwin
      refine (isLinkedThin_of_features (d := d) (mv (a := ⦋0⦌) (ContinuousMap.const _ s) F h hF)
        ?_ (hΦ.continuous.comp
          (continuous_fst.comp (projLinear n N).continuous)).continuousOn ?_ hlink hcls).isTrimmable
            hG hR
      · unfold halfMember
        rw [hfam]
        exact (hth _).interior_critical
      · unfold halfMember
        rw [hfam]
        exact (hth _).countable_feature)
    (fun s hs ↦ hbdry s hs)
  refine ⟨fun {a} w ↦ Gm ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
    fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (hnat _ _ (Canon.TopologicalSimplex.map α)),
    fun u ↦ hconst _ _ fun _ ↦ Or.inl rfl, fun {a} w ↦ ?_, fun {a} w hw t ↦ Or.inr ?_⟩
  · obtain ⟨F, h, hF, e⟩ := hform (a := ⦋a⦌) (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)
    exact (congrArg (fun z : ((fieldBord D).obj d) _⦋a⦌ ↦ Z.Mem z) e).mpr (hkeep _ F h hF)
  · change IsTrimmable T (d := d)
      (atParam (Gm ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)) t)
    unfold atParam
    rw [hnat]
    rcases hw t with h | h
    · have h' := hend (a := ⦋0⦌) ((ContinuousMap.snd.comp w).comp (ContinuousMap.const _ t))
        ((ContinuousMap.fst.comp w).comp (ContinuousMap.const _ t)) (fun _ ↦ h)
        (stdSimplex.vertex 0)
      unfold atParam at h'
      rw [hnat] at h'
      exact h'
    · rw [hconst _ _ fun _ ↦ Or.inr h]
      exact hbdry _ h

end CobordismSingularities.Excision
