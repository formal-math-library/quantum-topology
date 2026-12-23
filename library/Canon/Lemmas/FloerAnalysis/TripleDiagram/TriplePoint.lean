/-
A straight circle of the torus through the common point of the meridian and the longitude.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Triangle.TorusTriple
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Mathlib.Tactic

/-!
# A triple point on the torus

The circle of slope two through the point of both angles `π` crosses the meridian and the longitude
there, so the three circles have a common point.  They cut the torus into the images of three
convex sets of the plane.

## Main definitions and results

* `FloerAnalysis.TriplePoint.steep`: the circle.
* `FloerAnalysis.TriplePoint.exists_marked`: marked points for the three circles.
-/

open Set HeegaardFloer TorusSphereMaps
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.TriplePoint

/-- The circle of slope two through the point of both angles `π`. -/
def steep : Fin (1 + 1 - 1) → Circle → AngleTorus :=
  fun _ u => AngleTorus.mk u (Circle.exp π * (u * u))

/-- The velocity of the circle. -/
theorem velocity_steep (i : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (steep i) s = 1 + 2 * Complex.I := by
  have h := AngleTorus.deriv_chartAt_of_eq_proj (c := steep i) (s := s)
    (φ := fun θ : ℝ => ((((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
      (((π + 2 * (s : ℂ).arg) + 2 * θ : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [AngleTorus.proj_ofReal_add, show π + 2 * (s : ℂ).arg + 2 * θ =
        π + (((s : ℂ).arg + θ) + ((s : ℂ).arg + θ)) by ring, one_mul]
      simp only [Circle.exp_add, Circle.exp_arg]
      rfl)
    (AngleTorus.hasDerivAt_affine _ _ 1 2 0)
  simpa [velocity] using h

/-- The circle is smoothly embedded. -/
theorem isSmoothEmbedding_steep (i : Fin (1 + 1 - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (steep i) :=
  Grid.isSmoothEmbedding_of_velocity (fun _ _ h => congrArg Prod.fst h)
    (AngleTorus.contMDiff_of_eq_proj
      (φ := fun θ : ℝ => ((0 + 1 * θ : ℝ) : ℂ) + ((π + 2 * θ : ℝ) : ℂ) * Complex.I)
      (fun θ => by
        rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, two_mul, Circle.exp_add, Circle.exp_add]
        rfl)
      (AngleTorus.contDiff_affine 0 π 1 2))
    fun s h => by
      rw [velocity_steep] at h
      simpa using congrArg Complex.re h

/-- The circle is transverse to the meridian. -/
theorem transverse_lower (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (steep j) t).im ≠ 0 := by
  rw [show velocity (lowerCircle i) s = 1 from AngleTorus.deriv_chartAt_fst _ s, velocity_steep]
  simp

/-- The circle is transverse to the longitude. -/
theorem transverse_upper (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (steep j) t).im ≠ 0 := by
  rw [show velocity (upperCircle i) s = Complex.I from AngleTorus.deriv_chartAt_snd _ s,
    velocity_steep]
  simp

/-- The affine form whose values in `2πℤ` give the circle. -/
def form (z : ℂ) : ℝ := z.im - 2 * z.re - π

/-- The points of the circle in the plane. -/
theorem proj_mem_range_steep (i : Fin (1 + 1 - 1)) (z : ℂ) :
    AngleTorus.proj z ∈ range (steep i) ↔ ∃ n : ℤ, form z = n * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : u = Circle.exp z.re := congrArg Prod.fst hu
    have h2 : Circle.exp π * (u * u) = Circle.exp z.im := congrArg Prod.snd hu
    rw [h1, ← Circle.exp_add, ← Circle.exp_add] at h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    exact ⟨-m, by simp only [form]; push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨Circle.exp z.re, Prod.ext rfl ?_⟩
    show Circle.exp π * (Circle.exp z.re * Circle.exp z.re) = Circle.exp z.im
    rw [← Circle.exp_add, ← Circle.exp_add]
    exact Circle.exp_eq_exp.2 ⟨-n, by simp only [form] at hn; push_cast; linarith⟩

/-- The strips between lifts of the circle are convex. -/
theorem convex_strip (n : ℤ) : Convex ℝ (form ⁻¹' Ioo (n * (2 * π)) ((n + 1) * (2 * π))) := by
  have hl : IsLinearMap ℝ fun z : ℂ => z.im - 2 * z.re :=
    ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩
  have e : form ⁻¹' Ioo (n * (2 * π)) ((n + 1) * (2 * π)) =
      {z : ℂ | n * (2 * π) + π < z.im - 2 * z.re} ∩
        {z | z.im - 2 * z.re < (n + 1) * (2 * π) + π} := by
    ext z
    simp only [form, mem_preimage, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact e ▸ (convex_halfSpace_gt hl _).inter (convex_halfSpace_lt hl _)

/-- The strips miss the circle. -/
theorem proj_notMem_of_mem_strip (i : Fin (1 + 1 - 1)) {n : ℤ} {z : ℂ}
    (hz : z ∈ form ⁻¹' Ioo (n * (2 * π)) ((n + 1) * (2 * π))) :
    AngleTorus.proj z ∉ range (steep i) := fun h => by
  obtain ⟨m, hm⟩ := (proj_mem_range_steep i z).1 h
  have hz' : form z ∈ Ioo _ _ := hz
  rw [hm] at hz'
  have h1 := lt_of_mul_lt_mul_right hz'.1 Real.two_pi_pos.le
  have h2 := lt_of_mul_lt_mul_right hz'.2 Real.two_pi_pos.le
  norm_cast at h1 h2
  omega

/-- A point of the plane off the lifts of the circle lies in one of the strips. -/
theorem exists_mem_strip {i : Fin (1 + 1 - 1)} {z : ℂ} (hz : AngleTorus.proj z ∉ range (steep i)) :
    ∃ n : ℤ, z ∈ form ⁻¹' Ioo (n * (2 * π)) ((n + 1) * (2 * π)) := by
  have hπ := Real.two_pi_pos
  refine ⟨⌊form z / (2 * π)⌋, lt_of_le_of_ne ((le_div_iff₀ hπ).1 (Int.floor_le _)) fun h =>
    hz ((proj_mem_range_steep i z).2 ⟨_, h.symm⟩), (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)⟩

/-- The torus without the circle is connected and holds the point `(1, 1)`. -/
theorem mem_component {p : AngleTorus} (hp : p ∉ ⋃ i, range (steep i)) :
    AngleTorus.mk 1 1 ∈ connectedComponentIn (⋃ i, range (steep i))ᶜ p := by
  have hU : ∀ {q}, q ∈ ⋃ i, range (steep i) ↔ q ∈ range (steep 0) := fun {q} =>
    mem_iUnion.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  have hS : (⋃ i, range (steep i))ᶜ =
      AngleTorus.proj '' (form ⁻¹' Ioo ((-1 : ℤ) * (2 * π)) (((-1 : ℤ) + 1) * (2 * π))) := by
    ext q
    constructor
    · intro hq
      have hq' : AngleTorus.proj (TorusTriple.lift q) ∉ range (steep 0) := by
        rw [TorusTriple.proj_lift]
        exact fun h => hq (hU.2 h)
      obtain ⟨n, h1, h2⟩ := exists_mem_strip hq'
      refine ⟨TorusTriple.lift q - ((n + 1) * (2 * π) : ℝ) * Complex.I, ?_, ?_⟩
      · have e : form (TorusTriple.lift q - ((n + 1) * (2 * π) : ℝ) * Complex.I) =
            form (TorusTriple.lift q) - (n + 1) * (2 * π) := by
          simp [form]
          ring
        rw [mem_preimage, e]
        constructor <;> push_cast <;> linarith
      · conv_rhs => rw [← TorusTriple.proj_lift q]
        exact Prod.ext (Circle.exp_eq_exp.2 ⟨0, by simp⟩)
          (Circle.exp_eq_exp.2 ⟨-(n + 1), by simp; ring⟩)
    · rintro ⟨z, hz, rfl⟩ h
      exact proj_notMem_of_mem_strip 0 hz (hU.1 h)
  have h1 : (AngleTorus.mk 1 1 : AngleTorus) ∈ (⋃ i, range (steep i))ᶜ := by
    rw [hS]
    refine ⟨0, ?_, Prod.ext Circle.exp_zero Circle.exp_zero⟩
    have hπ := Real.pi_pos
    simp only [form, mem_preimage, mem_Ioo, Complex.zero_im, Complex.zero_re]
    constructor <;> push_cast <;> linarith
  refine IsPreconnected.subset_connectedComponentIn ?_ hp subset_rfl h1
  rw [hS]
  exact (convex_strip (-1)).isPreconnected.image _ AngleTorus.continuous_proj.continuousOn

/-- Some finite set with the point `(1, 1)` lies off the three circles and meets all their
regions. -/
theorem exists_marked : ∃ B : Set AngleTorus, B.Finite ∧ AngleTorus.mk 1 1 ∈ B ∧
    Disjoint B (⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (steep k)) ∧
    ∀ p ∉ ⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (steep k), ∃ q ∈ B,
      q ∈ connectedComponentIn
        (⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (steep k))ᶜ p := by
  set C := ⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (steep k)
  have hπ := Real.pi_pos
  let K : ℤ → Set ℂ := fun n => ({z | -π < z.re} ∩ {z | z.re < π} ∩ ({z | -π < z.im} ∩
    {z | z.im < π})) ∩ form ⁻¹' Ioo (n * (2 * π)) ((n + 1) * (2 * π))
  have hexp : ∀ {t : ℝ}, -π < t → t < π → Circle.exp t ≠ Circle.exp π := fun h1 h2 h => by
    have := congrArg (fun u : Circle => (u : ℂ).arg) h
    simp only [Circle.arg_exp h1 h2.le, Circle.arg_exp (by linarith) le_rfl] at this
    exact h2.ne this
  have hKC : ∀ n, AngleTorus.proj '' K n ⊆ Cᶜ := by
    rintro n _ ⟨z, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩ h
    obtain ⟨k, (⟨u, hu⟩ | ⟨u, hu⟩) | h⟩ := mem_iUnion.1 h
    · exact hexp h3 h4 (congrArg Prod.snd hu).symm
    · exact hexp h1 h2 (congrArg Prod.fst hu).symm
    · exact proj_notMem_of_mem_strip k h5 h
  have hK : ∀ n, IsPreconnected (AngleTorus.proj '' K n) := fun n =>
    (((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).inter
        (convex_strip n)).isPreconnected.image _ AngleTorus.continuous_proj.continuousOn)
  let b : Fin 3 → ℂ := ![⟨-(3 * π / 4), 3 * π / 4⟩, 0, ⟨3 * π / 4, -(3 * π / 4)⟩]
  have hb : ∀ j : Fin 3, b j ∈ K (-(j : ℕ) : ℤ) := by
    intro j
    fin_cases j <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp [b, form] <;> linarith
  refine ⟨range (AngleTorus.proj ∘ b), finite_range _, ⟨1, ?_⟩, ?_, fun p hp => ?_⟩
  · exact Prod.ext Circle.exp_zero Circle.exp_zero
  · rw [disjoint_left]
    rintro _ ⟨j, rfl⟩
    exact hKC _ (mem_image_of_mem _ (hb j))
  · have hp' : ∀ i, AngleTorus.proj (TorusTriple.lift p) ∉ range (steep i) := fun i h =>
      hp (mem_iUnion.2 ⟨i, Or.inr (by rwa [TorusTriple.proj_lift] at h)⟩)
    obtain ⟨n, hn⟩ := exists_mem_strip (hp' 0)
    have h1 : (p.1 : ℂ).arg ≠ π := fun h => hp (mem_iUnion.2 ⟨0, Or.inl (Or.inr ⟨p.2, Prod.ext
      ((congrArg Circle.exp h).symm.trans (Circle.exp_arg p.1)) rfl⟩)⟩)
    have h2 : (p.2 : ℂ).arg ≠ π := fun h => hp (mem_iUnion.2 ⟨0, Or.inl (Or.inl ⟨p.1, Prod.ext rfl
      ((congrArg Circle.exp h).symm.trans (Circle.exp_arg p.2))⟩)⟩)
    have hmem : TorusTriple.lift p ∈ K n := ⟨⟨⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) h1⟩, Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) h2⟩, hn⟩
    have hn' : form (TorusTriple.lift p) ∈ Ioo _ _ := hn
    have hre := hmem.1.1
    have him := hmem.1.2
    simp only [form, mem_inter_iff, mem_ofPred_eq] at hn' hre him
    have hn0 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π)
      (by linarith [hn'.1, hre.1, him.2]) (by linarith)
    have hn3 : (-3 : ℝ) < n := lt_of_mul_lt_mul_right (a := 2 * π)
      (by linarith [hn'.2, hre.2, him.1]) (by linarith)
    norm_cast at hn0 hn3
    have hj : n = -((⟨n.natAbs, by omega⟩ : Fin 3) : ℕ) := by
      show n = -(n.natAbs : ℤ)
      omega
    refine ⟨_, mem_range_self ⟨n.natAbs, by omega⟩, (hK n).subset_connectedComponentIn
      ⟨_, hmem, TorusTriple.proj_lift p⟩ (hKC n) ⟨b ⟨n.natAbs, by omega⟩, ?_, rfl⟩⟩
    have := hb ⟨n.natAbs, by omega⟩
    rwa [← hj] at this

end FloerAnalysis.TriplePoint

end
