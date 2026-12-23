import Canon.HigherFusion.Ribbon.Proofs.Bead.ChainMembers
import Canon.HigherFusion.Ribbon.Proofs.Bead.IntervalRamps

/-!
# Standard lines over configurations with chains

Over each configuration of points coloured by chains stand vertical lines through the standard
intervals with the standard heights of their chains.  These form families with beads, whose
configurations are the given ones.

## Main definitions

* `HigherFusion.Bead.standardHeight ν`, `HigherFusion.Bead.standardLines ν`: the heights and
  lines.

## Main results

* `HigherFusion.Bead.isBeadFamily_standardLines`, `HigherFusion.Bead.chainMember_standardLines`.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace union_eq_part)
open scoped Topology unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {c : ℕ} {K : Fin (2 + 1) → ℕ}

/-- Lines with equal heights over the points of a configuration are equal. -/
theorem lineMember_congr
    {μ : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)}
    {lo hi lo' hi' : Fin (K 2 + 1) → ℝ} {h h' : Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ}
    (hlo : lo = lo') (hhi : hi = hi')
    (heq : ∀ e ∈ μ.base.union, ∀ t ∈ Ioo (lo 0) (hi (Fin.last _)), h e t = h' e t) :
    lineMember μ lo hi h = lineMember μ lo' hi' h' := by
  subst hlo hhi
  refine TangMember.ext rfl (funext fun p ↦ ?_)
  by_cases hp : p ∈ lineSet μ lo hi
  · simp only [lineMember, if_pos hp, heq _ hp.1 _ hp.2]
  · simp only [lineMember, if_neg hp]

/-- The standard height over a point of a configuration: that of its chain. -/
def standardHeight (ν : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K))
    (e : Canon.Bordism.Ambient (2 + 0)) : ℝ → ℝ :=
  (ν.label e).elim 0 fun z ↦ chainHeight z.1.1.2.1

/-- **The standard lines over a configuration.** -/
def standardLines (ν : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)) :
    TangMember (beadPlane S) K :=
  lineMember ν (standardLo (K 2)) (standardHi (K 2)) (standardHeight ν)

/-- The standard heights are heights of the chains. -/
theorem isLineHeight_standardHeight
    {ν : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)}
    {e : Canon.Bordism.Ambient (2 + 0)} {z : PathSpace (chainPlane S c (SimplexCategory.mk (K 2)))}
    (hz : ν.label e = some z) :
    IsLineHeight c (standardLo (K 2)) (standardHi (K 2)) z.1.1.2.1 (standardHeight ν e) := by
  rw [standardHeight, hz, Option.elim_some]
  exact isLineHeight_chainHeight z.1.1.2.2

variable {P : Type} [TopologicalSpace P]
  {μ : P → TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)}

/-- The standard heights over a family are continuous. -/
theorem continuousOn_standardHeight (hμ : IsTangFamily μ) (lo hi : Fin (K 2 + 1) → C(P, ℝ)) :
    ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ ↦
      standardHeight (μ a.1.2) a.1.1 a.2) (lineDomain μ lo hi) := by
  obtain ⟨w, hw, hwv⟩ := hμ.exists_label
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous fun x : ZoneChain c (SimplexCategory.mk (K 2)) × ℝ ↦
      chainHeight x.1.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun n ↦ continuous_chainHeight n.1
  let pt : lineDomain μ lo hi → totalSet fun s ↦ (μ s).base := fun a ↦ ⟨a.1.1, a.2.1⟩
  have hpt : Continuous pt := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine (hg.comp ((continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
    (hw.comp hpt)))).prodMk (continuous_snd.comp continuous_subtype_val))).congr fun a ↦ ?_
  have hl : (μ a.1.1.2).label a.1.1.1 = some (w (pt a)) := (hwv (pt a)).1
  change chainHeight _ _ = standardHeight (μ a.1.1.2) a.1.1.1 a.1.2
  rw [standardHeight, hl, Option.elim_some]
  rfl

/-- **The standard lines over a family form a family with beads.** -/
theorem isBeadFamily_standardLines (hμ : IsTangFamily μ) :
    IsBeadFamily c fun s ↦ standardLines (μ s) :=
  isBeadFamily_lineMember (lo := fun j ↦ ContinuousMap.const P (standardLo (K 2) j))
    (hi := fun j ↦ ContinuousMap.const P (standardHi (K 2) j))
    hμ (fun j _ ↦ standardLo_lt_standardHi j) (fun _ ↦ monotone_standardLo)
    (fun _ ↦ monotone_standardHi) (continuousOn_standardHeight hμ _ _)
    fun _ _ _ hz ↦ isLineHeight_standardHeight hz

/-- They are vertical. -/
theorem isVerticalMember_standardLines
    (ν : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)) :
    IsVerticalMember (standardLines ν) :=
  isVerticalMember_lineMember

/-- **Their configurations are the given ones.** -/
theorem chainMember_standardLines (hμ : IsTangFamily μ) (s : P) :
    chainMember c (standardLines (μ s)) = μ s :=
  chainMember_lineMember hμ standardLo_lt_standardHi monotone_standardLo monotone_standardHi
    fun _ _ hz ↦ isLineHeight_standardHeight hz

variable {v : P → TangMember (beadPlane S) K}

/-- The height of a line is a height of the chain of its point. -/
theorem isLineHeight_of_label (h : IsBeadFamily c v) (hvert : ∀ s, IsVerticalMember (v s)) {s : P}
    {e : Canon.Bordism.Ambient (2 + 0)} {z : PathSpace (chainPlane S c (SimplexCategory.mk (K 2)))}
    (hz : (chainMember c (v s)).label e = some z) :
    e ∈ (chainMember c (v s)).base.union ∧
      IsLineHeight c ((v s).base.lo 2) ((v s).base.hi 2) z.1.1.2.1 (lineHeight (v s) e) := by
  have he : linePoint e (lastMiddle (v s)) ∈ (v s).base.union := by_contra fun he ↦ by
    simp only [chainMember, if_neg he] at hz
    cases hz
  have he' : e ∈ (chainMember c (v s)).base.union := mem_union_chainMember.2 he
  simp only [chainMember, if_pos he, dif_pos (monotone_lineZones h hvert he')] at hz
  obtain ⟨z₀, -, hz⟩ := Option.bind_eq_some_iff.1 hz
  obtain rfl := Option.some_injective _ hz
  exact ⟨he', isLineHeight_lineHeight h hvert he'⟩

/-- The heights of the lines are continuous. -/
theorem continuousOn_lineHeight (h : IsBeadFamily c v) (hvert : ∀ s, IsVerticalMember (v s)) :
    ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ ↦
        lineHeight (v a.1.2) a.1.1 a.2)
      {a | a.1 ∈ totalSet (fun s ↦ (chainMember c (v s)).base) ∧ (a.2, a.1.2) ∈ lastTimes v} := by
  obtain ⟨w, hw, hwv⟩ := exists_lineLabel h hvert
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw))).congr
    fun a ↦ ?_
  change _ = lineHeight (v a.1.1.2) a.1.1.1 a.1.2
  rw [lineHeight, hwv a, Option.elim_some]
  rfl

/-- Running maxima of continuous functions are continuous. -/
theorem continuousOn_runningMax {X : Type*} [TopologicalSpace X] {D : Set (X × ℝ)} {a : ℝ}
    {g : X → ℝ → ℝ} (hg : ContinuousOn (fun q : X × ℝ ↦ g q.1 q.2) D)
    (hD : ∀ q ∈ D, ∀ u ∈ Icc (min a q.2) q.2, (q.1, u) ∈ D) :
    ContinuousOn (fun q : X × ℝ ↦ runningMax a (g q.1) q.2) D := by
  let T : D → ℝ → ℝ := fun q u ↦ (1 - u) * min a q.1.2 + u * q.1.2
  have hT : ∀ q : D, T q '' Icc (0 : ℝ) 1 = Icc (min a q.1.2) q.1.2 := fun q ↦ by
    rw [← segment_eq_Icc (min_le_right a q.1.2), segment_eq_image]
    rfl
  have hc : Continuous fun x : D × Icc (0 : ℝ) 1 ↦ g x.1.1.1 (T x.1 x.2) :=
    hg.comp_continuous (f := fun x : D × Icc (0 : ℝ) 1 ↦ (x.1.1.1, T x.1 x.2)) (by fun_prop)
      fun x ↦ hD _ x.1.2 _ (hT x.1 ▸ mem_image_of_mem _ x.2.2)
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((isCompact_univ (X := Icc (0 : ℝ) 1)).continuous_sSup
    (f := fun (q : D) (u : Icc (0 : ℝ) 1) ↦ g q.1.1 (T q u)) hc).congr fun q ↦ ?_
  change _ = runningMax a (g q.1.1) q.1.2
  rw [runningMax, ← hT q, image_image, image_univ]
  congr 1
  ext y
  simp

end HigherFusion.Bead

end
