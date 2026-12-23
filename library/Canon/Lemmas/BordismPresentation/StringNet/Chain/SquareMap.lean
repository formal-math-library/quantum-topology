import Canon.Lemmas.BordismPresentation.StringNet.Chain.ConeMap
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Subdivide

/-!
# The unit square as a polygon

The rim of the unit square is cut at equal times into the sides of any given polygon, and the square
is mapped onto the polygon so that each part of the rim runs along its side at constant speed.

## Main results

* `BordismPresentation.StringNets.IsNumbering.exists_squareMap`
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} {k : ι → ℕ} {n : ℕ}

/-- **The unit square as a polygon**: a homeomorphism of the plane that is a selection among
finitely many affine maps carries the square to the polygon. -/
theorem IsNumbering.exists_squareMap (hk : IsNumbering s next k n) (h : IsPolygon s next pos) :
    ∃ K : ℂ → ℂ, Continuous K ∧ Function.Bijective K ∧
      (∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ z, ∃ a ∈ A, K z = a z) ∧
      (∀ z, K z ∈ polygon s next pos ↔ z ∈ unitSquare) ∧
      (∀ z, K z ∈ openPolygon s next pos ↔ z ∈ openUnitSquare) ∧
      ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, K (rim ((k i + t) / n)) = sidePoint next pos i t := by
  classical
  have h4 : 0 < 4 := by norm_num
  have hn : 0 < n := by
    obtain ⟨i, hi⟩ := h.nonempty
    exact (Nat.zero_le _).trans_lt (hk.bijOn.mapsTo hi)
  have hk' := hk.subdivide h4
  have hP := h.subdivide h4
  have hsq := hk'.isPolygon hP.finite hn
  obtain ⟨c, hc⟩ := hsq.openPolygon_nonempty
  obtain ⟨c', hc'⟩ := hP.openPolygon_nonempty
  refine ⟨coneMap (s ×ˢ univ) (nextPart next) (rimMark (fun a => 4 * k a.1 + a.2.1) (4 * n)) c
      (partPoint next pos) c', hsq.continuous_coneMap hc,
    ⟨Function.LeftInverse.injective fun z => hsq.coneMap_coneMap hc hc' hP z,
      Function.RightInverse.surjective fun z => hP.coneMap_coneMap hc' hc hsq z⟩,
    ⟨hsq.finite.toFinset.image (sectorMap (nextPart next)
      (rimMark (fun a => 4 * k a.1 + a.2.1) (4 * n)) c (partPoint next pos) c'), fun z => ?_⟩,
    fun z => ?_, fun z => ?_, fun i hi t ht => ?_⟩
  · obtain ⟨i, hi, e⟩ := hsq.exists_coneMap_eq hc z
    exact ⟨_, Finset.mem_image.2 ⟨i, hsq.finite.mem_toFinset.2 hi, rfl⟩, e⟩
  · have := (hsq.coneMap_mem_iff hc hc' hP z).1
    rwa [IsPolygon.polygon_subdivide h4, (hk'.polygon_eq hn).1] at this
  · have := (hsq.coneMap_mem_iff hc hc' hP z).2
    rwa [IsPolygon.openPolygon_subdivide h4, (hk'.polygon_eq hn).2] at this
  · obtain ⟨w, y, hy, rfl⟩ : ∃ (w : Fin 4), ∃ y ∈ Icc (0 : ℝ) 1, t = ((w.1 : ℝ) + y) / (4 : ℕ) := by
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact ⟨⟨3, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
      · obtain ⟨r, v, hv, e⟩ := exists_part_time h4 ⟨ht.1, h1⟩
        exact ⟨r, v, Ico_subset_Icc_self hv, e⟩
    have hmem : (i, w) ∈ s ×ˢ (univ : Set (Fin 4)) := ⟨hi, trivial⟩
    have e : ((k i : ℝ) + ((w.1 : ℝ) + y) / (4 : ℕ)) / n =
        (((4 * k i + w.1 : ℕ) : ℝ) + y) / (4 * n : ℕ) := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp
      ring
    rw [e, ← hk'.sidePoint_rimMark hmem hy, hsq.coneMap_sidePoint hc hmem hy, sidePoint_nextPart]

/-- The corners `0`, `1` and `i` make a triangle. -/
theorem isPolygon_corners : IsPolygon (univ : Set (Fin 3)) (· + 1) ![0, 1, Complex.I] where
  finite := finite_univ
  nonempty := univ_nonempty
  mapsTo := mapsTo_univ _ _
  injOn_next := (add_left_injective 1).injOn
  injOn := by
    intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff]
  weak i _ j _ := by fin_cases i <;> fin_cases j <;> simp [sideHeight, cross]
  strict i _ := by
    fin_cases i
    exacts [⟨2, trivial, by simp [sideHeight, cross]⟩, ⟨0, trivial, by simp [sideHeight, cross]⟩,
      ⟨1, trivial, by simp [sideHeight, cross]⟩]

/-- The corners of the triangle in their order. -/
theorem isNumbering_corners : IsNumbering (univ : Set (Fin 3)) (· + 1) Fin.val 3 where
  bijOn := ⟨fun i _ => i.2, Fin.val_injective.injOn, fun i hi => ⟨⟨i, hi⟩, trivial, rfl⟩⟩
  mapsTo := mapsTo_univ _ _
  step i _ := by fin_cases i <;> rfl

end BordismPresentation.StringNets
