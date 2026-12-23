/-
Generic levels of a piecewise-linear map to the plane.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.Inside
import Canon.Lemmas.PL.GenericValues
import Canon.Lemmas.PL.SelectionAlgebra
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic levels

Let `p : ℝ³ × ℝ² → ℝ²` be a piecewise-linear map. At almost all of its levels the coordinates grow
along straight directions.

## Main results

* `KirbySiebenmann.exists_levels`: levels at which the hypersurfaces of
  `Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.Inside` have straight directions everywhere.
-/

open Set Topology Filter MeasureTheory

namespace KirbySiebenmann

/-- Almost every point of the plane is on none of countably many points and lines. -/
theorem ae_ae_forall_notMem {T : Set (AffineSubspace ℝ (ℝ × ℝ))} (hT : T.Countable)
    (h : ∀ L ∈ T, L ≠ ⊤) : ∀ᵐ b : ℝ, ∀ᵐ t : ℝ, ∀ L ∈ T, (b, t) ∉ L := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 : ∀ᵐ z : ℝ × ℝ, ∀ L ∈ T, z ∉ L := (ae_ball_iff hT).2 fun L hL =>
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_affineSubspace volume L (h L hL))
  exact Measure.ae_ae_of_ae_prod h1

/-- For a piecewise-linear map `p` there are a level `p₂ = b` near zero, a place `c` for the bend
and an end `p₁ = -N`, far from each other, such that straight directions exist everywhere. -/
theorem exists_levels {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} (hp : Continuous p)
    (hPL : ∀ x, PL.IsAffineSelectionAt id p x) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b c N : ℝ, |b| < ε ∧ C < c + N ∧
      (∀ x, (p x).2 = b → ∃ v, IsStraightAt (fun y => (p y).2) x v 1) ∧
      (∀ x, (p x).2 = b → x.2.1 = c →
        IsStraightPairAt (fun y => (p y).2) (fun y => y.2.1) x) ∧
      ∀ x, p x = (-N, b) → IsStraightPairAt (fun y => (p y).2) (fun y => (p y).1) x := by
  have hp1 (x) : PL.IsAffineSelectionAt id (fun y => (p y).1) x := (hPL x).linear (.fst ℝ ℝ ℝ)
  have hp2 (x) : PL.IsAffineSelectionAt id (fun y => (p y).2) x := (hPL x).linear (.snd ℝ ℝ ℝ)
  have hx1 (x) : PL.IsAffineSelectionAt id (fun y : (Fin 3 → ℝ) × ℝ × ℝ => y.2.1) x :=
    PL.isAffineSelectionAt_affine (ι := id)
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ))).toAffineMap
  obtain ⟨T₁, hT₁, hT₁', h1⟩ := PL.exists_countable_forall_exists_section
    (f := fun y => ((p y).2, y.2.1)) (by fun_prop) fun x => (hp2 x).prodMk (hx1 x)
  obtain ⟨T₂, hT₂, hT₂', h2⟩ := PL.exists_countable_forall_exists_section
    (f := fun y => ((p y).2, (p y).1)) (by fun_prop) fun x => (hp2 x).prodMk (hp1 x)
  obtain ⟨T₃, hT₃, hT₃', h3⟩ := PL.exists_countable_forall_exists_section
    (f := fun y => (p y).2) (by fun_prop) hp2
  have h3' : ∀ᵐ b : ℝ, ∀ L ∈ T₃, b ∉ L := (ae_ball_iff hT₃).2 fun L hL =>
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_affineSubspace volume L (hT₃' L hL))
  obtain ⟨b, ⟨hb₁, hb₂, hb₃⟩, hb⟩ := (Measure.dense_of_ae ((ae_ae_forall_notMem hT₁ hT₁').and
    ((ae_ae_forall_notMem hT₂ hT₂').and h3'))).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (neg_lt_self hε))
  obtain ⟨c, hc, -⟩ := (Measure.dense_of_ae hb₁).exists_mem_open isOpen_univ univ_nonempty
  obtain ⟨n, hn, hn'⟩ := (Measure.dense_of_ae hb₂).exists_mem_open (isOpen_Iio (a := c - C))
    nonempty_Iio
  refine ⟨b, c, -n, abs_lt.2 hb, by linarith [mem_Iio.1 hn'], fun x hx => ?_, fun x hx hx' => ?_,
    fun x hx => ?_⟩
  · obtain ⟨v, hv⟩ := h3 x (by rw [hx]; exact hb₃)
    refine ⟨v 1, ?_⟩
    filter_upwards [hv] with y hy
    rwa [← map_smul, smul_eq_mul, mul_one]
  · obtain ⟨v, hv⟩ := h1 x (by rw [hx, hx']; exact hc)
    exact isStraightPairAt_of_section hv
  · obtain ⟨v, hv⟩ := h2 x (by rw [hx, neg_neg]; exact hn)
    exact isStraightPairAt_of_section hv

end KirbySiebenmann
