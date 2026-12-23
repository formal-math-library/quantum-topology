import Canon.CobordismLow.Structured.Proofs.Tower.Tame
import Canon.Lemmas.CobordismLow.CW.Finite

/-!
# The values of a tame family lie over a compact set

A tame family is cut out of a family that continues beyond the closed box, so its total space lies
in a compact piece of that family.  Hence the images of its values in any Hausdorff space lie in a
compact set, and in a CW complex they lie in a finite subcomplex.

## Main results

* `CobordismLow.Tower.IsTame.exists_isCompact_value`: the compact set.
* `CobordismLow.Tower.IsTame.exists_cellUnion_value`: the finite subcomplex.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open Topology.RelCWComplex (cell)

namespace CobordismLow.Tower

variable {n m l : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}
  {Y : Type*} [TopologicalSpace Y]

/-- The times of the closed box of a grid. -/
def closedTimeBox (I : IntervalGrid k l) : Set ((Fin n → ℝ) × TopologicalSimplex l) :=
  {q | ∀ i, q.1 i ∈ Icc ((I i).lo 0 q.2) ((I i).hi (Fin.last _) q.2)}

/-- The closed box of a grid is compact. -/
theorem isCompact_closedTimeBox (I : IntervalGrid k l) : IsCompact (closedTimeBox I) := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  have hc : IsCompact ((univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) ×ˢ
      (univ : Set (TopologicalSimplex l))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  have hcont : Continuous fun q : (Fin n → ℝ) × TopologicalSimplex l =>
      ((fun i => (1 - q.1 i) * (I i).lo 0 q.2 + q.1 i * (I i).hi (Fin.last _) q.2, q.2) :
        (Fin n → ℝ) × TopologicalSimplex l) :=
    (continuous_pi fun i => ((continuous_const.sub ((continuous_apply i).comp continuous_fst)).mul
      (((I i).continuous_lo 0).comp continuous_snd)).add (((continuous_apply i).comp
      continuous_fst).mul (((I i).continuous_hi _).comp continuous_snd))).prodMk continuous_snd
  convert hc.image hcont using 1
  ext ⟨t, s⟩
  have hlt : ∀ i, (I i).lo 0 s < (I i).hi (Fin.last _) s := fun i =>
    ((I i).lo_lt_hi 0 s).trans_le ((I i).monotone_hi s (Fin.zero_le _))
  constructor
  · intro h
    refine ⟨(fun i => (t i - (I i).lo 0 s) / ((I i).hi (Fin.last _) s - (I i).lo 0 s), s),
      ⟨fun i _ => ⟨div_nonneg (sub_nonneg.2 (h i).1) (sub_pos.2 (hlt i)).le,
        (div_le_one (sub_pos.2 (hlt i))).2 (sub_le_sub_right (h i).2 _)⟩, trivial⟩, ?_⟩
    refine Prod.ext (funext fun i => ?_) rfl
    have := (sub_pos.2 (hlt i)).ne'
    field_simp
    ring
  · rintro ⟨⟨u, s'⟩, hu, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    intro i
    obtain ⟨h₀, h₁⟩ := hu.1 i trivial
    have := hlt i
    constructor <;> nlinarith

/-- Trimming by a scale below one puts the closed box inside the old box. -/
theorem closedTimeBox_trimGrid_subset_box (r : Scale l) (hr : ∀ s, r.1 s < 1)
    (I : IntervalGrid k l) : closedTimeBox (trimGrid r I) ⊆ I.box := fun q hq i => by
  obtain ⟨h₀, h₁⟩ := hq i
  have hlo := mul_pos (sub_pos.2 (hr q.2)) (sub_pos.2 ((I i).lo_lt_hi 0 q.2))
  have hhi := mul_pos (sub_pos.2 (hr q.2)) (sub_pos.2 ((I i).lo_lt_hi (Fin.last _) q.2))
  change (I i).lo 0 q.2 < q.1 i ∧ q.1 i < (I i).hi (Fin.last _) q.2
  simp only [trimGrid, trimIntervals] at h₀ h₁
  constructor <;> nlinarith

/-- The values of a tame family have images in a compact set. -/
theorem IsTame.exists_isCompact_value {x : StructuredFamily (fieldStructure D) m k a}
    (h : IsTame x) (f : C(D.Value, Y)) :
    ∃ K : Set Y, IsCompact K ∧ ∀ p, f (Opens.value x p) ∈ K := by
  obtain ⟨y, r, hr, rfl⟩ := h
  let T : Set (Point n a.len) := y.family.total ∩
    timeParam ⁻¹' closedTimeBox (trimGrid r y.family.intervals)
  have hT : IsCompact T := by
    rw [show T = ⋃ β, y.family.part β ∩
      timeParam ⁻¹' closedTimeBox (trimGrid r y.family.intervals) from iUnion_inter _ _]
    exact isCompact_iUnion fun β => (y.family.isBordismFamily β).proper _
      (isCompact_closedTimeBox _) fun q hq => closedTimeBox_trimGrid_subset_box r hr _ hq
  have hfy : Continuous fun p : y.family.total => f (Opens.value y p) :=
    f.continuous.comp (y.str : TangentField D y.family.total).continuous_value
  refine ⟨(fun p : y.family.total => f (Opens.value y p)) '' (Subtype.val ⁻¹' T), ?_, fun p => ?_⟩
  · refine (Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_).image hfy
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 inter_subset_left]
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨hbox, hp⟩ := mem_trim_part_iff.1 hβ
    exact ⟨⟨p.1, mem_iUnion.2 ⟨β, hp⟩⟩,
      ⟨mem_iUnion.2 ⟨β, hp⟩, fun i => ⟨(hbox i).1.le, (hbox i).2.le⟩⟩, rfl⟩

/-- In a CW complex the images of the values of a tame family lie in a finite subcomplex. -/
theorem IsTame.exists_cellUnion_value [T2Space Y] [CWComplex (univ : Set Y)]
    {x : StructuredFamily (fieldStructure D) m k a} (h : IsTame x) (f : C(D.Value, Y)) :
    ∃ S : Finset (Σ n, cell (univ : Set Y) n),
      IsClosedCells S ∧ ∀ p, f (Opens.value x p) ∈ cellUnion S := by
  obtain ⟨K, hK, hx⟩ := h.exists_isCompact_value f
  obtain ⟨S, hS, hKS⟩ := exists_isClosedCells_of_isCompact hK (subset_univ K)
  exact ⟨S, hS, fun p => hKS (hx p)⟩

end CobordismLow.Tower
