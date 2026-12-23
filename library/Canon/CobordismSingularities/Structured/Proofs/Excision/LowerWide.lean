import Canon.CobordismSingularities.Proofs.Excision.LowerWide
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigKan

/-!
# Structured configurations without deepest stratum and their distance from its place

A structured configuration without deepest stratum has, after halving its box, a positive
distance from the wall where that stratum would lie: near each time and parameter a point within
the collar would stand over a point of the deepest stratum.  At distance more than `1` nothing is
recorded, so there forgetting the band is an isomorphism.

## Main definitions

* `CobordismSingularities.Structured.Excision.farBand X`: members off the wall, as a band.
* `CobordismSingularities.Structured.Excision.lowerBandSub X`: the configurations with a band
  without deepest stratum.

## Main results

* `CobordismSingularities.Structured.Excision.exists_above_halve`: halved members have a distance.
* `CobordismSingularities.Structured.Excision.isIso_forget_wide`: forgetting the band far from
  the wall.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold forgetWeight anyWeight aboveSub aboveIn
  mem_aboveSub BandCondition HasBands hasUniformBand_trim collarPoint)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- At one time all points of a member have top radial at least the width. -/
def farBand : BandCondition (configType X) := fun _ _ y t c ↦
  ∀ p : y.family.total, p.1.1.2 = t → c ≤ |coordPart n p.1.1.1 0|

/-- The configurations with a band without deepest stratum. -/
def lowerBandSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (bandedSub X) (anyWeight (ℝ × TopDatum X) (lowerSub X))

variable {X}

/-- **Without deepest stratum the collar is empty.** The points are off the wall as a band. -/
theorem hasBands_farBand {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ)
    (hcod : ∀ p : σ.family.total, codim (value σ p) ≤ k) : HasBands (farBand X) σ := by
  intro q hq
  obtain ⟨c, hc, hev⟩ := hσ.hasBands (Fin.last k) q hq
  refine ⟨c, hc, hev.mono fun z hz p ht ↦ not_lt.1 fun hlt ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  let y : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌ := atParam σ z.2
  have hcy : ∀ p : y.family.total, codim (value y p) ≤ k := fun p ↦
    hcod (DimensionOne.pullPoint (ContinuousMap.const _ z.2) σ.family p)
  let w : (ℕ → ℝ) × ConfigValue X := (foldedCoord p.1.1.1 (value y p), value y p)
  have hmem : memberPoint X z.1 w ∈ strata y β := by
    refine ⟨p.1, hβ, ?_⟩
    have hs : p.1.2 = stdSimplex.vertex 0 := @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
    simp only [memberPoint, w, ← ht, ← hs]
    rfl
  have hw0 : w.1 (radialCoord (k + 1) (Fin.last k : Fin (k + 1))) < c := by
    show fold _ _ (radialCoord (k + 1) (Fin.last k : Fin (k + 1))) < c
    rw [show radialCoord (k + 1) (Fin.last k : Fin (k + 1)) = 0 by simp [radialCoord], fold,
      if_pos (by have : codim (value y p) ≤ k := hcy p; omega)]
    exact hlt
  obtain ⟨_, ⟨_, ⟨q', hq', rfl⟩, R, hR, -⟩, -⟩ := (hz β w (hcy p) hw0).1 hmem
  have h' := hcy ⟨q', y.family.mem_total_of_mem_part hq'⟩
  have e : codim (value y ⟨q', y.family.mem_total_of_mem_part hq'⟩) = k + 1 :=
    (congrArg codim hR).trans rfl
  omega

/-- A configuration without deepest stratum has no point on the wall. -/
theorem coordPart_ne_zero {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ)
    (hcod : ∀ p : σ.family.total, codim (value σ p) ≤ k) (p : σ.family.total) :
    coordPart n p.1.1.1 0 ≠ 0 := by
  intro h0
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨c, hc, hev⟩ := hasBands_farBand hσ hcod (timeParam p.1)
    ((σ.family.isBordismFamily β).mem_box p.1 hβ)
  have h := hev.self_of_nhds ⟨(p.1.1, stdSimplex.vertex 0), mem_iUnion.2 ⟨β, hβ⟩⟩ rfl
  simp only [h0, abs_zero] at h
  exact absurd h (not_le.2 hc)

/-- **Halved members have a distance.** A halved configuration without deepest stratum stays
above a distance from the wall. -/
theorem exists_above_halve {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord (configType X)).obj d).obj L} (h : (lowerSub X).Mem x) :
    ∃ j, (aboveSub (configType X) j).Mem (Tower.trim (Tower.halfScale L.unop.len) x) := by
  obtain ⟨c, hc, hband⟩ := hasUniformBand_trim (Φ := farBand X)
    (fun {y y'} hr t w _ hy p ht ↦ hy ⟨_, hr.mem_total p.2⟩ ht)
    (fun _ _ _ _ hle hy p ht ↦ hle.trans (hy p ht))
    (hasBands_farBand h.1 h.2) (Tower.halfScale L.unop.len) fun _ ↦ one_half_lt_one
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc
  refine ⟨j, mem_aboveSub.2 fun p ↦ hj.trans_le ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  exact hband (timeParam p.1)
    (((StructuredFamily.family (Tower.trim (Tower.halfScale L.unop.len) x :
      StructuredFamily (fieldStructure (configType X)) _ _ _)).isBordismFamily β).mem_box p.1 hβ)
    ⟨(p.1.1, stdSimplex.vertex 0), mem_iUnion.2 ⟨β, hβ⟩⟩ rfl

variable (X)

/-- Forgetting the band keeps the distances. -/
theorem mapsInto_forget_wide : Local.Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X))
    (aboveIn (lowerBandSub X) 0) (aboveIn (lowerSub X) 0) :=
  fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Forgetting the band keeps the absence of the deepest stratum. -/
theorem mapsInto_forget_lower : Local.Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X))
    (lowerBandSub X) (lowerSub X) :=
  fun _ h ↦ h.2

variable {X} in
/-- A family far from the wall with nothing recorded has the band. -/
theorem isBand_of_far {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hfar : ∀ p : σ.family.total, 1 < |coordPart n p.1.1.1 0|)
    (hzero : ∀ p : σ.family.total, (value σ p).2 = (0, ⟨none⟩)) : IsBand σ := by
  have hnone : ∀ p : σ.family.total, (value σ p).2.2.get = none := fun p ↦ by rw [hzero p]
  refine ⟨?_, fun p ↦ ?_⟩
  · constructor
    · exact fun p _ hp ↦ absurd (hfar p) (not_lt.2 hp)
    · exact fun p _ _ _ hp ↦ absurd (hfar p) (not_lt.2 hp)
    · exact fun q₀ _ ↦ ⟨univ, isOpen_univ, mem_univ _, 1, one_pos,
        fun p _ _ _ hp ↦ absurd (hfar p) hp.not_gt⟩
    · exact fun p _ ↦ hnone p
    · exact continuous_of_const fun p _ ↦ absurd (hnone p.1) p.2
    · refine fun j ↦ ⟨⟨fun _ ↦ 0, continuousOn_const, ?_⟩, ?_⟩
      all_goals
        rintro w ⟨hw, r, hr, -⟩
        have h' := (hnone ⟨_, hw⟩).symm.trans hr
        simp at h'
    · refine fun i' q₀ _ ↦ ⟨univ, isOpen_univ, mem_univ _, 1, one_pos, fun p _ r hr ↦ ?_⟩
      have h' := (hnone p).symm.trans hr
      simp at h'
  · rw [hzero p]
    split_ifs
    · exact (max_eq_right (by linarith [hfar p])).symm
    · rfl

/-- **Far from the wall the band is absent.** Above the distance one forgetting the band is an
isomorphism. -/
theorem isIso_forget_wide : IsIso (Local.Sub.restrictMap
    (forgetWeight (configType X) (ℝ × TopDatum X)) _ _ (mapsInto_forget_wide X)) := by
  have hpt : ∀ d L, IsIso (((Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      _ _ (mapsInto_forget_wide X)).app d).app L) := fun d L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x x' e ↦ ?_, fun z ↦ ?_⟩
    · have he : (StructuredFamily.family
          (x.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _)) = StructuredFamily.family
          (x'.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _) :=
        congrArg (fun w ↦ Sigma.fst w.1) e
      have hzero : ∀ (y : ((aboveIn (lowerBandSub X) 0).toDiagram.obj d).obj L)
          (p : (StructuredFamily.family
            (y.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _)).total),
          (value (y.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _) p).2 =
            (0, ⟨none⟩) := by
        intro y p
        have hr : 1 < |coordPart n p.1.1.1 0| := by simpa using mem_aboveSub.1 y.2.1 p
        refine Prod.ext ((IsBand.weight y.2.2.1 p).trans ?_) (congrArg TopDatum.mk
          ((IsBand.collared y.2.2.1).off p (Or.inr fun hlt ↦ lt_asymm hr hlt)))
        split_ifs
        · exact max_eq_right (by linarith)
        · rfl
      exact Subtype.ext (StructuredFamily.eq_of_value_eq he fun p hp hp' ↦ Prod.ext
        (StructuredFamily.value_congr (congrArg Subtype.val e) hp hp' :)
        ((hzero x ⟨p, hp⟩).trans (hzero x' ⟨p, hp'⟩).symm))
    · let z' : StructuredFamily (fieldStructure (configType X)) _ _ _ := z.1
      let y : ((fieldBord (bandType X)).obj d).obj L := ⟨z'.1, ({
        value := fun p ↦ (value (D := configType X) z' p, (0, ⟨none⟩))
        continuous_value := (z'.2 : TangentField (configType X) _).continuous_value.prodMk
          continuous_const
        isAdmissible := fun p ↦
          ⟨(z'.2 : TangentField (configType X) _).isAdmissible p, trivial⟩ } :
        TangentField (bandType X) _)⟩
      have hy : (aboveIn (lowerBandSub X) 0).Mem y :=
        ⟨fun p ↦ z.2.1 p,
          isBand_of_far (fun p ↦ by simpa using mem_aboveSub.1 z.2.1 p) fun p ↦ rfl, z.2.2⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hd : ∀ d, IsIso ((Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      _ _ (mapsInto_forget_wide X)).app d) := fun d ↦ by
    have := hpt d
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.Structured.Excision
