import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Excision.Proofs.Margins.Tower
import Canon.TangleGeneral.Excision.Proofs.Top
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PointPieces
import Canon.TangleGeneral.Local.Proofs.Trimming.Trimmable

/-!
# Locality of pointwise conditions on members which move to thin position

Let open conditions on the points of the members of a cut model be kept by new intervals, and let
at every time the points of a member over it share one of them, as when they lie in one set of
an open cover.  If families move, fixed over the boundary, to members with any open property of
thin members, then the families whose points share one of the conditions include locally in all.
For pictures into a cell the conditions are to be free of crossings or upright, or to see one
zone of heights.

## Main definitions

* `HigherFusion.HasThinningMotions M`: families move to thin position.
* `HigherFusion.pointwiseSub Q a`: the families all whose points meet a condition.

## Main results

* `HigherFusion.isLocal_iUnion_pointwiseSub`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherBord
open TangleGeneral TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion

variable {n N : ℕ} (M : CutModel n N)

/-- In a cut model families move, fixed over the boundary, to members with any property which is
open in the parameter, holds over the boundary and holds for thin members. -/
def HasThinningMotions : Prop :=
  ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (M.diagram.obj d) _⦋l⦌)
    (R : (M.diagram.obj d) _⦋0⦌ → Prop),
    (∀ {a : ℕ} (y : (M.diagram.obj d) _⦋a⦌), IsOpen (Set.ofPred fun s : TopologicalSimplex a ↦
      R ((M.trimming.pullbacks d).pull (ContinuousMap.const (TopologicalSimplex 0) s) y))) →
    (∀ v : (M.diagram.obj d) _⦋0⦌,
      IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) → R v) →
    (∀ s : TopologicalSimplex l, (∃ i, s.1 i = 0) →
      R ((M.trimming.pullbacks d).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) →
    ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
        (M.diagram.obj d) _⦋a⦌,
      (∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
        (w : C(TopologicalSimplex b, I × TopologicalSimplex l)),
        (M.trimming.pullbacks d).pull u (Φ w) = Φ (w.comp u)) ∧
      (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (M.trimming.pullbacks d).pull u x) ∧
      (∀ s : TopologicalSimplex l,
        R (Φ (ContinuousMap.const (TopologicalSimplex 0) ((1 : I), s)))) ∧
      ∀ (t : I) (s : TopologicalSimplex l), (∃ i, s.1 i = 0) →
        Φ (ContinuousMap.const (TopologicalSimplex 0) (t, s)) =
          (M.trimming.pullbacks d).pull (ContinuousMap.const (TopologicalSimplex 0) s) x

variable {M} {ι : Type*}
  (Q : ι → ∀ {K : Fin N → ℕ}, M.Member K → Canon.Bordism.Ambient N → Prop)

/-- The conditions are read in every box containing the point. -/
abbrev IsReadInBoxes : Prop :=
  ∀ a {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K) e,
    e ∈ timesInside lo hi → (Q a (M.regrid lo hi μ) e ↔ Q a μ e)

/-- The conditions are open along families. -/
abbrev IsOpenAlongFamilies : Prop :=
  ∀ a {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌)
    (p : Canon.Bordism.Ambient N × TopologicalSimplex l),
    p.1 ∈ (M.base (v.1 p.2)).part 0 → Q a (v.1 p.2) p.1 →
      ∀ᶠ q in 𝓝 p, q.1 ∈ (M.base (v.1 q.2)).part 0 → Q a (v.1 q.2) q.1

variable {Q} (hQ : IsReadInBoxes Q)

variable (Q) in
/-- All points of a member meet a condition. -/
def MeetsAt (a : ι) {K : Fin N → ℕ} (μ : M.Member K) : Prop :=
  ∀ e ∈ (M.base μ).part 0, Q a μ e

include hQ in
/-- New intervals keep the members meeting a condition. -/
theorem MeetsAt.regrid {a : ι} {K K' : Fin N → ℕ} {μ : M.Member K} (h : MeetsAt Q a μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : MeetsAt Q a (M.regrid lo hi μ) := fun e he ↦ by
  rw [M.base_regrid] at he
  exact (hQ a lo hi μ e he.2).2 (h e he.1)

/-- The families all whose points meet a condition. -/
def pointwiseSub (a : ι) : Sub M.diagram :=
  M.memberSub (MeetsAt Q a) fun lo hi _ h ↦ MeetsAt.regrid hQ h lo hi

include hQ in
/-- A thin member at each time of which the points share a condition is trimmable into the last
stage over the families all whose points share one. -/
theorem isTrimmable_iUnion_pointwiseSub (hopen : IsOpenAlongFamilies Q)
    {d : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    (hcover : ∀ t : Fin N → ℝ, ∃ a, ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0,
      e.2 = t → Q a (v.1 (stdSimplex.vertex 0)) e) :
    M.trimming.IsTrimmable (lastStage (Sub.iUnion (pointwiseSub hQ))) v := by
  let s₀ : TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  refine isTrimmable_lastStage_of_nhds
    (isHereditary_iUnion_memberSub fun a {_ _} lo hi μ h ↦ MeetsAt.regrid hQ h lo hi) hthin
    fun t _ ↦ ?_
  obtain ⟨a, ha⟩ := hcover t
  let W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v)
  have hW : IsCompact W := isCompact_pointsOver_half v
  have hO : ∀ e ∈ W, e.2 = t → ∀ᶠ y in 𝓝 e, y ∈ W → Q a (v.1 s₀) y := fun e he het ↦ by
    have hc : Continuous fun y : Canon.Bordism.Ambient N ↦ (y, s₀) := by fun_prop
    exact (hc.continuousAt.eventually (hopen a v (e, s₀) he.1 (ha e he.1 het))).mono
      fun y hy hyW ↦ hy hyW.1
  let G : Set (Canon.Bordism.Ambient N) := interior {y | y ∈ W → Q a (v.1 s₀) y}
  refine ⟨(Prod.snd '' (W \ G))ᶜ, ((hW.diff isOpen_interior).image
    continuous_snd).isClosed.isOpen_compl.mem_nhds ?_, fun lo hi hsub hlo hhi d' L' u c hu hbox ↦
      ⟨a, fun s y hy ↦ ?_⟩⟩
  · rintro ⟨e, ⟨he, heG⟩, het⟩
    exact heG (mem_interior_iff_mem_nhds.2 (hO e he het))
  · have hsub' : Subsingleton (TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
      inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    have hy' := hy
    rw [hu.part_eq s, show c s = s₀ from Subsingleton.elim _ _] at hy'
    have hin : y.2 ∈ Icc lo hi :=
      ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (hy'.2 j).1.le,
        fun j ↦ (hy'.2 j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
    have hyW : y ∈ W := ⟨hy'.1, hlo.trans hin.1, hin.2.trans hhi⟩
    have hyG : y ∈ G := by_contra fun h ↦ hsub hin ⟨y, ⟨hyW, h⟩, rfl⟩
    have hs := hy'.2
    rw [hu.eq_regrid s, show c s = s₀ from Subsingleton.elim _ _]
    exact (hQ a _ _ _ y hs).2 (interior_subset hyG hyW)

include hQ in
/-- **Locality of pointwise conditions.** If families move to thin position and at each time the
points of a member share a condition, the families all whose points share one include locally in
all. -/
theorem isLocal_iUnion_pointwiseSub (hopen : IsOpenAlongFamilies Q)
    (hKan : ∀ d, SSet.KanComplex (M.diagram.obj d)) (hmove : HasThinningMotions M)
    (hcover : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌) (t : Fin N → ℝ),
      ∃ a, ∀ e ∈ (M.base (v.1 (stdSimplex.vertex 0))).part 0,
        e.2 = t → Q a (v.1 (stdSimplex.vertex 0)) e) :
    IsLocal (Sub.iUnion (pointwiseSub hQ)).ι := by
  have hY : IsHereditary (Sub.iUnion (pointwiseSub hQ)) 0 :=
    isHereditary_iUnion_memberSub fun a {_ _} lo hi μ h ↦ MeetsAt.regrid hQ h lo hi
  have hmargin : M.trimming.HasMargin (lastStage (Sub.iUnion (pointwiseSub hQ))) :=
    hasMargin_stageTower (hasWindowMargin_smallBase (Y := Sub.iUnion (pointwiseSub hQ)) Q hQ
      hopen (fun h ↦ h) fun a h ↦ ⟨a, h⟩)
  refine isLocal_ι_of_motions hY hmargin hKan fun {d l} x hx ↦ ?_
  exact hmove x (M.trimming.IsTrimmable (lastStage (Sub.iUnion (pointwiseSub hQ))))
    (fun y ↦ Local.Trimming.isOpen_isTrimmable hmargin y)
    (fun v hv ↦ isTrimmable_iUnion_pointwiseSub hQ hopen v hv (hcover v))
    fun _ hs ↦ Local.Trimming.isTrimmable_of_boundary
      (isLocalInParameter_stageTower isLocalInParameter_smallBase _) hmargin x hx hs

end HigherFusion

end
