import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismSingularities.Proofs.Excision.BandRestrict
import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.ConfigKan

/-!
# Configurations with one collar width

A family trimmed by a scale below one lies over a compact part of its box, so each of its bands has
one width.  Hence the configurations whose top collar has one width over the whole box include
locally in all configurations: halving the intervals is local on both.

## Main definitions

* `CobordismSingularities.Excision.HasUniformBand Φ σ`: one width over the box.
* `CobordismSingularities.Excision.uniformCollarSub X`: configurations with one top collar width.

## Main results

* `CobordismSingularities.Excision.hasUniformBand_trim`: trimmed families have one width.
* `CobordismSingularities.Excision.isLocal_uniformCollarSub_le`: the inclusion is local.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)
open CobordismLow.Generic (atParam)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

section Generic

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {Φ : BandCondition D}

/-- A family has a band of one width over its box. -/
def HasUniformBand (Φ : BandCondition D) (σ : StructuredFamily (fieldStructure D) m k a) : Prop :=
  ∃ c, 0 < c ∧ ∀ q ∈ σ.family.intervals.box, Φ (atParam σ q.2) q.1 c

/-- A band of one width passes to restrictions when it survives restrictions of members. -/
theorem HasUniformBand.restrict {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')}
    (hΦ : ∀ {y : StructuredFamily (fieldStructure D) m k ⦋0⦌}
      {y' : StructuredFamily (fieldStructure D) m' k' ⦋0⦌}, IsPartRestriction y y'
        (ContinuousMap.id _) φ → ∀ (t : Fin n → ℝ) (w : ℝ),
          (t, stdSimplex.vertex 0) ∈ y'.family.intervals.box → Φ y t w → Φ y' t w)
    (h : IsPartRestriction σ τ u φ) (hσ : HasUniformBand Φ σ) : HasUniformBand Φ τ :=
  let ⟨c, hc, hcσ⟩ := hσ
  ⟨c, hc, fun q hq ↦ hΦ (h.atParam q.2) q.1 c hq (hcσ _ (h.box q hq))⟩

/-- **Trimmed families have one width.** Over the closed trimmed box finitely many of the widths
suffice. -/
theorem hasUniformBand_trim
    (hΦ : ∀ {y y' : StructuredFamily (fieldStructure D) m k ⦋0⦌}, IsPartRestriction y y'
      (ContinuousMap.id _) some → ∀ (t : Fin n → ℝ) (w : ℝ),
        (t, stdSimplex.vertex 0) ∈ y'.family.intervals.box → Φ y t w → Φ y' t w)
    (hmono : ∀ (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) t c c',
      c' ≤ c → Φ y t c → Φ y t c')
    {σ : StructuredFamily (fieldStructure D) m k a} (hσ : HasBands Φ σ) (r : Tower.Scale a.len)
    (hr : ∀ s, r.1 s < 1) : HasUniformBand Φ (Tower.trim r σ) := by
  obtain ⟨c, hc, hcT⟩ :=
    (Tower.isCompact_closedTimeBox (Tower.trimGrid r σ.family.intervals)).induction_on
    (p := fun S ↦ ∃ c, 0 < c ∧ ∀ q ∈ S, Φ (atParam σ q.2) q.1 c)
    ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
    (fun _ _ hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun q hq ↦ h q (hst hq)⟩)
    (fun _ _ ⟨c, hc, h⟩ ⟨c', hc', h'⟩ ↦ ⟨min c c', lt_min hc hc', fun q hq ↦ hq.elim
      (fun hs ↦ hmono _ _ _ _ (min_le_left _ _) (h q hs))
      fun ht ↦ hmono _ _ _ _ (min_le_right _ _) (h' q ht)⟩)
    fun q hq ↦
      let ⟨c, hc, hev⟩ := hσ q (Tower.closedTimeBox_trimGrid_subset_box r hr _ hq)
      ⟨_, nhdsWithin_le_nhds hev, c, hc, fun _ h ↦ h⟩
  refine ⟨c, hc, fun q hq ↦ ?_⟩
  exact hΦ ((isPartRestriction_trim r σ).atParam q.2) q.1 c hq
    (hcT q fun i ↦ ⟨(hq i).1.le, (hq i).2.le⟩)

end Generic

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The top collar survives restrictions of members. -/
theorem collarBand_restrict {m m' : ℕ} {K K' : Fin n → ℕ}
    {y : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌}
    {y' : StructuredFamily (fieldStructure (configType X)) m' K' ⦋0⦌} {φ : Fin m → Option (Fin m')}
    (h : IsPartRestriction y y' (ContinuousMap.id _) φ) (i : Fin (k + 1)) (t : Fin n → ℝ) (w : ℝ)
    (ht : (t, stdSimplex.vertex 0) ∈ y'.family.intervals.box) (hy : collarBand i y t w) :
    collarBand i y' t w := by
  intro γ v hv hvw
  have hiff := mem_strata_pullback_iff (σ := y) (τ := y') (c := ContinuousMap.id _)
    (S := fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
    (fun γ p ↦ (h.part γ p).trans ⟨fun ⟨hb, β, hφ, hp⟩ ↦
      ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hβ).2, hp⟩⟩)
    (fun p hp ↦ h.value_eq p.1 p.2 hp) γ
  rw [hiff]
  constructor
  · rintro ⟨-, β, hβ, hz⟩
    obtain ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := (hy β v hv hvw).1 hz
    refine ⟨zS, (hiff zS).2 ⟨?_, β, hβ, hS⟩, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    rw [show timeParam zS.1 = timeParam (memberPoint X t v).1 from
      (congrArg (fun p : Point n 0 ↦ timeParam p) h₁).symm]
    exact ht
  · rintro ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain ⟨-, β, hβ, hzS⟩ := (hiff zS).1 hS
    exact ⟨ht, β, hβ, (hy β v hv hvw).2 ⟨zS, hzS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩⟩

/-- The top collar passes to smaller widths. -/
theorem collarBand_mono (i : Fin (k + 1)) {m : ℕ} {K : Fin n → ℕ}
    (y : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌) (t : Fin n → ℝ) (c c' : ℝ)
    (hle : c' ≤ c) (h : collarBand i y t c) : collarBand i y t c' :=
  fun β v hv hvc ↦ h β v hv (hvc.trans_le hle)

variable (X) in
/-- The configurations whose top collar has one width over the box. -/
def uniformCollarSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.inter (configSub X) (Local.Sub.ofMem
    (fun {_ _} σ ↦ HasUniformBand (collarBand (Fin.last k))
      (σ : StructuredFamily (fieldStructure (configType X)) _ _ _))
    (fun f σ hσ ↦ hσ.restrict (fun h t w ↦ collarBand_restrict h _ t w)
      (isPartRestriction_simplicial f σ))
    fun a _ σ hσ ↦
      let ⟨_, _, h⟩ := exists_isPartRestriction_app a σ
      hσ.restrict (fun h t w ↦ collarBand_restrict h _ t w) h)

variable (X) in
/-- One width is kept by trimmings. -/
theorem isTrimClosed_uniformCollarSub : Tower.IsTrimClosed (uniformCollarSub X) :=
  fun r _ h ↦ ⟨isTrimClosed_configSub X r h.1,
    h.2.restrict (fun h t w ↦ collarBand_restrict h _ t w) (isPartRestriction_trim r _)⟩

variable (X) in
/-- The configurations with one width are configurations. -/
theorem uniformCollarSub_le : uniformCollarSub X ≤ configSub X :=
  fun _ _ _ h ↦ h.1

/-- A halved configuration has one width. -/
theorem mem_uniformCollarSub_halve {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord (configType X)).obj d).obj L} (h : (configSub X).Mem x) :
    (uniformCollarSub X).Mem (Tower.trim (Tower.halfScale L.unop.len) x) :=
  ⟨isTrimClosed_configSub X _ h,
    hasUniformBand_trim (fun h t w ↦ collarBand_restrict h _ t w) (collarBand_mono _)
      (((isConfig_iff _).1 h).2 _) _ fun _ ↦ one_half_lt_one⟩

variable (X) in
/-- **The configurations with one collar width include locally in all.** -/
theorem isLocal_uniformCollarSub_le :
    Local.IsLocal (Local.Sub.homOfLE (uniformCollarSub_le X)) :=
  Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE (uniformCollarSub_le X))
    (β := Tower.halve (configSub X) (uniformCollarSub X) fun h ↦ mem_uniformCollarSub_halve h)
    (Tower.isLocal_halve (isTrimClosed_uniformCollarSub X))
    (Tower.isLocal_halve (isTrimClosed_configSub X))

end CobordismSingularities.Excision
