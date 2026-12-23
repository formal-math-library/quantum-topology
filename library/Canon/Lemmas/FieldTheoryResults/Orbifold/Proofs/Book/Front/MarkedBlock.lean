/-
A block that meets the first page in slots is the reading of the seam there.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Block
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thin

/-!
# Blocks at the seam of an open book

The chart `seamChart w a` puts the holed rectangle on the first page, the holes about the slots
`a, …, a + g - 1`, and the normal coordinate runs along the time of the book through the seam.  If
a block of a presented manifold is, on the rectangle, the surgery map on this piece of the first
page, then a diffeomorphism supported near it turns its germ into the reading of the book.

## Main definitions

* `FieldTheoryResults.Orbifold.seamChart w a`: the chart of space at the slots from `a` on.

## Main results

* `FieldTheoryResults.Orbifold.seamChart_of_mem_holedRect`: on the rectangle it is the first page.
* `FieldTheoryResults.Orbifold.exists_diffeomorph_seamChart`: the diffeomorphism.
* `FieldTheoryResults.Orbifold.exists_presentation_comp`: a presentation carried along a diffeomorphism.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Braid Braid.ClosedBraid
open DefectTQFT.SurgeryHQFT.OpenBook

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g n a : ℕ}

/-- The point of the page over a point of space, the hole `i` over the slot `a + i`. -/
def seamPage (a : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨x 0 + a, x 2⟩

/-- **The chart at the seam.**  The point `x` goes to the point `seamPage a x` of the page at the
time `x 1`, read in space on the turns that meet at the seam. -/
def seamChart (w : List (Fin (n - 1) × Bool)) (a : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  seamBook w (-(x 1), seamPage a x)

/-- A point of a hole's rim is a limit of points strictly inside. -/
theorem mem_closure_of_rim {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ holedRect g) {i : Fin g}
    (hi : (x 0 - (i : ℕ)) ^ 2 + (x 2) ^ 2 = 1 / 16) :
    x ∈ closure {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧ y 0 ∈ Ioo (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) ∧
      y 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        ∀ j : Fin g, 1 / 16 < (y 0 - (j : ℕ)) ^ 2 + (y 2) ^ 2} := by
  obtain ⟨h1, h0, h2, -⟩ := hx
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  set c : EuclideanSpace ℝ (Fin 3) := x - EuclideanSpace.single 0 ((i : ℕ) : ℝ)
  have htend : Tendsto (fun s : ℝ => x + s • c) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
  have hu0 : |x 0 - (i : ℕ)| ≤ 1 / 4 :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 2)]) (by norm_num)
  have hu2 : |x 2| ≤ 1 / 4 :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (x 0 - (i : ℕ))]) (by norm_num)
  have hb0 : |s * (x 0 - (i : ℕ))| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hs.1]
    exact (mul_le_mul hs.2.le hu0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb2 : |s * x 2| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hs.1]
    exact (mul_le_mul hs.2.le hu2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [abs_le] at hu0 hu2 hb0 hb2
  set y : EuclideanSpace ℝ (Fin 3) := x + s • c with hy
  have e0 : y 0 = x 0 + s * (x 0 - (i : ℕ)) := by simp [hy, c]
  have e1 : y 1 = 0 := by simp [hy, c, h1]
  have e2 : y 2 = x 2 + s * x 2 := by simp [hy, c]
  show y 1 = 0 ∧ _
  rw [mem_Ioo, mem_Ioo, e0, e2]
  refine ⟨e1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · rw [show (x 0 + s * (x 0 - (j : ℕ)) - (j : ℕ)) ^ 2 + (x 2 + s * x 2) ^ 2 =
      (1 + s) ^ 2 * ((x 0 - (j : ℕ)) ^ 2 + (x 2) ^ 2) by ring, hi]
    have h' := mul_pos hs.1 (show (0 : ℝ) < 2 + s by linarith [hs.1])
    linarith [show (1 + s) ^ 2 = 1 + s * (2 + s) by ring]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
    · have hd : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      have h' : (1 : ℝ) / 2 ≤ x 0 + s * (x 0 - (i : ℕ)) - (j : ℕ) := by linarith
      linarith [mul_self_le_mul_self (by norm_num) h', sq_nonneg (x 2 + s * x 2),
        sq (x 0 + s * (x 0 - (i : ℕ)) - (j : ℕ))]
    · have hd : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      have h' : (1 : ℝ) / 2 ≤ (j : ℕ) - (x 0 + s * (x 0 - (i : ℕ))) := by linarith
      linarith [mul_self_le_mul_self (by norm_num) h', sq_nonneg (x 2 + s * x 2),
        show (x 0 + s * (x 0 - (i : ℕ)) - (j : ℕ)) ^ 2 =
          ((j : ℕ) - (x 0 + s * (x 0 - (i : ℕ)))) * ((j : ℕ) - (x 0 + s * (x 0 - (i : ℕ)))) by ring]

/-- A point off the rims is a limit of points strictly inside. -/
theorem mem_closure_of_off_rims (hg : 0 < g) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ holedRect g)
    (hlt : ∀ i : Fin g, 1 / 16 < (x 0 - (i : ℕ)) ^ 2 + (x 2) ^ 2) :
    x ∈ closure {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧ y 0 ∈ Ioo (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) ∧
      y 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        ∀ j : Fin g, 1 / 16 < (y 0 - (j : ℕ)) ^ 2 + (y 2) ^ 2} := by
  obtain ⟨h1, ⟨h0, h0'⟩, ⟨h2, h2'⟩, -⟩ := hx
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hc : ∀ i : Fin 3, Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ((g : ℝ) / 2 - 1 / 2)
  have htend : Tendsto (fun s : ℝ => x + s • (c - x)) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  have hfar : ∀ᶠ y in 𝓝 x, ∀ i : Fin g, (1 / 16 : ℝ) < (y 0 - ((i : ℕ) : ℝ)) ^ 2 + (y 2) ^ 2 :=
    eventually_all.2 fun i => ((((hc 0).sub continuous_const).pow 2 |>.add
      ((hc 2).pow 2)).tendsto x).eventually (isOpen_Ioi.mem_nhds (hlt i))
  filter_upwards [htend.eventually hfar, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with s hs' hs
  have k0 : 0 ≤ (1 - s) * (x 0 + 1 / 2) := mul_nonneg (by linarith [hs.2]) (by linarith)
  have k0' : 0 ≤ (1 - s) * ((g : ℝ) - 1 / 2 - x 0) :=
    mul_nonneg (by linarith [hs.2]) (by linarith)
  have k2 : 0 ≤ (1 - s) * (x 2 + 1 / 2) := mul_nonneg (by linarith [hs.2]) (by linarith)
  have k2' : 0 ≤ (1 - s) * (1 / 2 - x 2) := mul_nonneg (by linarith [hs.2]) (by linarith)
  have hsg : 0 < s * (g : ℝ) := mul_pos hs.1 (by linarith)
  refine ⟨by simp [c, h1], ?_, ?_, hs'⟩ <;>
    simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.single_apply, if_true, Fin.reduceEq, if_false, mem_Ioo] <;>
    constructor <;> linarith [hs.1]

/-- The holed rectangle is the closure of its interior in its plane. -/
theorem holedRect_subset_closure (hg : 0 < g) :
    holedRect g ⊆ closure {x ∈ holedRect g | ∀ᶠ y in 𝓝 x, y 1 = 0 → y ∈ holedRect g} := by
  have hc : ∀ i : Fin 3, Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine fun x hx => closure_mono ?_ (?_ : x ∈ closure {y : EuclideanSpace ℝ (Fin 3) | y 1 = 0 ∧
    y 0 ∈ Ioo (-1 / 2 : ℝ) ((g : ℝ) - 1 / 2) ∧ y 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      ∀ j : Fin g, 1 / 16 < (y 0 - (j : ℕ)) ^ 2 + (y 2) ^ 2})
  · rintro y ⟨h1, h0, h2, hi⟩
    refine ⟨⟨h1, Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h2, fun i => (hi i).le⟩, ?_⟩
    filter_upwards [((hc 0).tendsto y).eventually (isOpen_Ioo.mem_nhds h0),
      ((hc 2).tendsto y).eventually (isOpen_Ioo.mem_nhds h2),
      eventually_all.2 fun i : Fin g => ((((hc 0).sub continuous_const).pow 2 |>.add
        ((hc 2).pow 2)).tendsto y).eventually (isOpen_Ioi.mem_nhds (hi i))] with z h0' h2' hi' hz
    exact ⟨hz, Ioo_subset_Icc_self h0', Ioo_subset_Icc_self h2', fun i => (hi' i).le⟩
  by_cases hrim : ∃ i : Fin g, (x 0 - (i : ℕ)) ^ 2 + (x 2) ^ 2 = 1 / 16
  · obtain ⟨i, hi⟩ := hrim
    exact mem_closure_of_rim hx hi
  · exact mem_closure_of_off_rims hg hx fun i =>
      lt_of_le_of_ne (hx.2.2.2 i) fun h => hrim ⟨i, h.symm⟩

/-- The rectangle lies in the safe part of the page, away from all slots. -/
theorem seamPage_safe (ha : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ holedRect g) :
    ((seamPage a x).re ≤ n - 1 / 2 ∧ -1 ≤ (seamPage a x).re ∧ |(seamPage a x).im| ≤ 1) ∧
      ∀ k : Fin n, 1 / 10 ≤ ‖seamPage a x - k.val‖ := by
  obtain ⟨-, ⟨h0, h0'⟩, ⟨h2, h2'⟩, hi⟩ := hx
  have hn : (a : ℝ) + g ≤ n := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨⟨?_, ?_, ?_⟩, fun k => ?_⟩
  · simp only [seamPage]; linarith
  · simp only [seamPage]; linarith
  · simp only [seamPage]; rw [abs_le]; constructor <;> linarith
  rcases lt_or_ge k.val a with hlt | hge
  · have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast hlt
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [seamPage, Complex.sub_re, Complex.natCast_re]
    linarith
  rcases lt_or_ge k.val (a + g) with hlt | hge'
  · have h := hi ⟨k.val - a, by omega⟩
    simp only [Nat.cast_sub hge] at h
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [seamPage, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, sub_zero]
    nlinarith
  · have : (a : ℝ) + g ≤ k.val := by exact_mod_cast hge'
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [seamPage, Complex.sub_re, Complex.natCast_re]
    rw [abs_of_neg (by linarith)]
    linarith

variable {w : List (Fin (n - 1) × Bool)}

/-- The rectangle lies in the interior of the page. -/
theorem seamPage_mem_pageInterior (ha : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect g) :
    seamPage a x ∈ pageInterior n := by
  obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := seamPage_safe ha hx
  exact ⟨norm_add_nine_lt_of_safe h₁ h₂ h₃, fun k => lt_of_lt_of_le (by norm_num) (h k)⟩

/-- **On the rectangle** the chart is the first page of the book. -/
theorem seamChart_of_mem_holedRect (ha : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect g) :
    seamChart w a x = cyl ((n : ℝ) - a - x 0, -(x 2)) 0 := by
  obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := seamPage_safe ha hx
  have hp := seamPage_mem_pageInterior (n := n) ha hx
  have e := book_eq_seamBook (w := w) (pageInterior_subset_page n hp) hp.1 (le_refl (0 : ℝ))
  rw [book_zero_of_safe w h₁ h₂ h₃ h] at e
  rw [seamChart, hx.1, ← Knot.stereoInv_injective e]
  simp [pagePos, seamPage]
  ring_nf

/-- The chart is smooth and preserves orientation over the interior of the page. -/
theorem contDiffAt_seamChart {x : EuclideanSpace ℝ (Fin 3)} (hx : seamPage a x ∈ pageInterior n) :
    ContDiffAt ℝ ∞ (seamChart w a) x ∧ ((Manifold.Orientation.euclidean 3)).PreservesAt
        (Manifold.Orientation.euclidean 3) (seamChart w a) x := by
  set A : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun y => (-(y 1), seamPage a y) with hA
  set A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := (-(EuclideanSpace.proj (1 : Fin 3))).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))) with hA'
  have hAd : HasFDerivAt A A' x := by
    have e : A = fun y => A' y + (0, (a : ℂ)) := funext fun y => by
      refine Prod.ext (by simp [A, A']) (Complex.ext ?_ ?_) <;> simp [A, A', seamPage]
    rw [e]
    exact A'.hasFDerivAt.add_const _
  have hAs : ContDiff ℝ ∞ A := by
    have e : A = fun y => A' y + (0, (a : ℂ)) := funext fun y => by
      refine Prod.ext (by simp [A, A']) (Complex.ext ?_ ?_) <;> simp [A, A', seamPage]
    rw [e]
    exact A'.contDiff.add contDiff_const
  have hS : ContDiffAt ℝ ∞ (seamBook w) (A x) := contDiffAt_seamBook hx
  have hC : ContDiffAt ℝ ∞ (seamChart w a) x := hS.comp x hAs.contDiffAt
  refine ⟨hC, Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
  set S := fderiv ℝ (seamBook w) (A x)
  have hD : fderiv ℝ (seamChart w a) x = S.comp A' :=
    (HasFDerivAt.comp x (hS.differentiableAt (by simp)).hasFDerivAt hAd).fderiv
  rw [hD]
  have hdet := det_seamBook_pos (w := w) (x := A x) hx
  set u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => S (Manifold3.realComplexBasis i) with hu
  have hlin : ∀ (s : ℝ) (c : ℂ), S (s, c) = s • u 0 + c.re • u 1 + c.im • u 2 := fun s c => by
    simp only [hu, ← map_smul, ← map_add, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
    refine congrArg S (Prod.ext (by simp) (Complex.ext ?_ ?_)) <;> simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] at hdet
  simp [LinearMap.toMatrix_apply, A', hlin]
  linear_combination hdet

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {X : Type v} [TopologicalSpace X] {x₀ : X} {G : Type u} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {f : C(M, X)}
  (P : Presentation φ w t d o f)

/-- Near the rectangle the reading of the seam is an oriented local diffeomorphism. -/
theorem exists_isOpen_seamReading (ha : a + g ≤ n) :
    ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ holedRect g ⊆ V ∧ ∀ x ∈ V,
      IsLocalDiffeomorphAt (𝓡 3) J ∞ (fun y => P.surgery (Knot.stereoInv (seamChart w a y))) x ∧
        ((Manifold.Orientation.euclidean 3)).PreservesAt o
            (fun y => P.surgery (Knot.stereoInv (seamChart w a y))) x := by
  have hpage : Continuous (seamPage a) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
        (continuous_const (y := (a : ℝ)))).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).congr fun y =>
      Complex.ext (by simp [seamPage]) (by simp [seamPage])
  set U : Set (EuclideanSpace ℝ (Fin 3)) := seamPage a ⁻¹' pageInterior n
  have hU : IsOpen U := (isOpen_pageInterior n).preimage hpage
  set F : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => Knot.stereoInv (seamChart w a y)
  have hF : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ F y ∧
      ((Manifold.Orientation.euclidean 3)).PreservesAt (Manifold.sphereOrientation 3) F y := fun y
          hy => by
    obtain ⟨hC, hCo⟩ := contDiffAt_seamChart (w := w) hy
    exact ⟨Knot.contMDiff_stereoInv.contMDiffAt.comp y hC.contMDiffAt,
      (Knot.preserves_stereoInv (seamChart w a y)).comp hCo
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        (hC.contMDiffAt.mdifferentiableAt (by simp))⟩
  refine ⟨U ∩ F ⁻¹' (P.link.toSphere.complement : Set _), ?_, fun x hx => ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hF y hy).1.continuousAt.continuousWithinAt) hU
      P.link.toSphere.complement.isOpen
  · exact seamPage_mem_pageInterior ha hx
  · show Knot.stereoInv (seamBook w (-(x 1), seamPage a x)) ∈ P.link.toSphere.complement
    have hp := seamPage_mem_pageInterior (n := n) ha hx
    rw [hx.1, ← book_eq_seamBook (pageInterior_subset_page n hp) hp.1 le_rfl]
    exact book_mem_complement P.isClosedBraidFrom (pageInterior_subset_page n hp) hp.2
      ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, h, r, s, -, hsm, ⟨oU, hUY, hUM⟩, -⟩ := P.isSurgeryMap
  have hσ : ∀ y ∈ U ∩ F ⁻¹' (P.link.toSphere.complement : Set _),
      ContMDiffAt (𝓡 3) J ∞ (P.surgery ∘ F) y ∧ ((Manifold.Orientation.euclidean 3)).PreservesAt o
          (P.surgery ∘ F) y :=
    fun y hy => by
    set z : P.link.toSphere.complement := ⟨_, hy.2⟩
    have hs : ContMDiffAt (𝓡 3) J ∞ P.surgery (F y) := contMDiffAt_subtype_iff.1 (hsm z)
    exact ⟨hs.comp y (hF y hy.1).1, Manifold.Orientation.PreservesAt.comp (g := P.surgery)
      (Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (hUY z) (hUM z)
        (hs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
      (hF y hy.1).2 (hs.mdifferentiableAt (by simp))
      ((hF y hy.1).1.mdifferentiableAt (by simp))⟩
  have hopen : IsOpen (U ∩ F ⁻¹' (P.link.toSphere.complement : Set _)) :=
    ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hF y hy).1.continuousAt.continuousWithinAt) hU
      P.link.toSphere.complement.isOpen
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hopen.mem_nhds hx) fun y hy => (hσ y hy).1)
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hσ x hx).2), (hσ x hx).2⟩

/-- **A block at the seam.**  If the block is the surgery map on the first page along the
rectangle, a diffeomorphism supported near the image of the rectangle, which preserves the
orientation, makes its germ the reading of the seam. -/
theorem exists_diffeomorph_seamChart [T2Space M] (hg : 0 < g) (ha : a + g ≤ n)
    {e : EuclideanSpace ℝ (Fin 3) → M}
    (he : IsBlock o g e)
    (heq : ∀ x ∈ holedRect g,
      e x = P.surgery (Knot.stereoInv (cyl ((n : ℝ) - a - x 0, -(x 2)) 0)))
    {O : Set M} (hO : IsOpen O) (heO : e '' holedRect g ⊆ O) :
    ∃ Φ : M ≃ₘ^∞⟮J, J⟯ M, o.Preserves o Φ ∧ (∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ y ∉ C, Φ y = y) ∧
      ∀ᶠ x in 𝓝ˢ (holedRect g), Φ (e x) = P.surgery (Knot.stereoInv (seamChart w a x)) := by
  obtain ⟨δ, hδ, hinj, hloc⟩ := he
  obtain ⟨V, hV, hRV, hread⟩ := exists_isOpen_seamReading P ha (g := g)
  exact exists_diffeomorph_germ_eq_of_plane o (isOpen_thickening.inter hV)
    (isCompact_holedRect g) (subset_inter (self_subset_thickening hδ _) hRV) (fun x hx => hx.1)
    (holedRect_subset_closure hg) (hinj.mono inter_subset_left) (fun x hx => hloc x hx.1)
    (fun x hx => hread x hx.2)
    (fun x hx => by rw [heq x hx, seamChart_of_mem_holedRect ha hx]) hO heO

/-- **A presentation carried along a diffeomorphism** that preserves the orientation: the word,
the labels and the tube stay, the surgery map is followed by the diffeomorphism. -/
theorem exists_presentation_comp {H' : Type*} [TopologicalSpace H']
    {J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {M' : Type} [TopologicalSpace M']
        [ChartedSpace H' M']
    [IsManifold J' ∞ M'] {o' : Manifold.Orientation J' M'} {f' : C(M', X)}
    (ψ : M ≃ₘ^∞⟮J, J'⟯ M') (hψ : o.Preserves o' ψ) (hf : ∀ y, f' (ψ y) = f y) :
    ∃ P' : Presentation φ w t d o' f', ∀ y, P'.surgery y = ψ (P.surgery y) := by
  refine ⟨{
    m := P.m, base := P.base, link := P.link, isClosedBraidFrom := P.isClosedBraidFrom
    radius := P.radius, radius_pos := P.radius_pos, radius_le := P.radius_le, tube := P.tube
    tube_apply := P.tube_apply, framing := P.framing
    surgery := fun y => ψ (P.surgery y)
    isSurgeryMap := P.isSurgeryMap.comp_diffeomorph ψ hψ
    toMap := P.toMap.comp ⟨ψ.symm, ψ.symm.continuous⟩
    homotopic := ?_
    quot := (⟨ψ, ψ.continuous⟩ : C(M, M')).comp P.quot
    quot_surjective := ψ.surjective.comp P.quot_surjective
    quot_eq_iff := fun a b => ψ.injective.eq_iff.trans (P.quot_eq_iff a b)
    quot_eq_book := fun y hy => congrArg ψ (P.quot_eq_book y hy)
    quot_hole_notMem := ?_
    exists_loop := fun a => ?_ }, fun y => rfl⟩
  · have e : f' = f.comp ⟨ψ.symm, ψ.symm.continuous⟩ := by
      ext y
      simp [← hf]
    rw [e]
    exact P.homotopic.comp (ContinuousMap.Homotopic.refl _)
  · rintro y k hk ⟨z, hz, e⟩
    exact P.quot_hole_notMem y k hk ⟨z, hz, ψ.injective e⟩
  · obtain ⟨p, hp, hp'⟩ := P.exists_loop a
    exact ⟨p, fun s => by simp [hp s], hp'⟩

end FieldTheoryResults.Orbifold

end
