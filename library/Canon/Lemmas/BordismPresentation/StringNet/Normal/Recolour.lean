import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualMargin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Heights
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Linear
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Value.Linear

/-!
# The normal form is linear in the colour of a vertex in a polygon

A compact part of an open polygon is inside the shrunk polygon and off the bands at all small
heights.  So the colour of a vertex there enters one reading alone, and linearly.

## Main results

* `BordismPresentation.StringNets.eventually_inner`: a compact part of a polygon at small heights.
* `BordismPresentation.StringNets.eventually_isNormalAt_recolour`: linearity.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

section Discs

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **A compact part of an open polygon at small heights**: it is inside the shrunk polygon, off
the bands and off the other shrunk polygons. -/
theorem eventually_inner (Δ : CellDecomposition σ M base) (f : F) {K : Set ℂ} (hK : IsCompact K)
    (hKo : K ⊆ openUnitSquare) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (1 / 4) ∧
      Δ.cell f '' K ⊆ faceDisc Δ η f '' openUnitSquare ∧
      (∀ d, Disjoint (bandDisc Δ η d '' unitSquare) (Δ.cell f '' K)) ∧
      ∀ f', f' ≠ f → Disjoint (faceDisc Δ η f' '' unitSquare) (Δ.cell f '' K) := by
  obtain ⟨δ₀, hδ₀, hmin⟩ := hK.exists_forall_le'
    (f := fun z : ℂ => min (min z.re (1 - z.re)) (min z.im (1 - z.im))) (a := 0)
    (by fun_prop : Continuous fun z : ℂ =>
      min (min z.re (1 - z.re)) (min z.im (1 - z.im))).continuousOn
    fun z hz => by
      obtain ⟨⟨a, b⟩, c, d⟩ := hKo hz
      exact lt_min (lt_min a (by linarith)) (lt_min c (by linarith))
  set δ := min δ₀ (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hshrunk : ∀ η ∈ Ioo (0 : ℝ) δ, Δ.cell f '' K ⊆ faceDisc Δ η f '' openUnitSquare := by
    intro η hη
    rw [faceDisc, image_comp]
    refine image_mono fun z hz => ?_
    rw [mem_shrunk_iff ⟨hη.1, by linarith [hη.2]⟩]
    have := (min_le_left δ₀ (1 / 4)).trans (hmin z hz)
    simp only [← hδdef, le_min_iff] at this
    obtain ⟨⟨a, b⟩, c, d⟩ := this
    exact ⟨⟨by linarith [hη.2], by linarith [hη.2]⟩, by linarith [hη.2], by linarith [hη.2]⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη.1, hη.2.trans_le hδ4⟩
  refine ⟨hη4, hshrunk η hη, fun d => disjoint_left.2 ?_,
    fun f' hf' => disjoint_left.2 ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hwK
    obtain ⟨η', h1, h2⟩ := exists_between hη.2
    have hin := hshrunk η' ⟨hη.1.trans h1, h2⟩ hwK
    have hv : η * (2 * w.im - 1) ∈ Icc (-η) η := by
      obtain ⟨-, c, e⟩ := hw
      exact ⟨by nlinarith [hη.1], by nlinarith [hη.1]⟩
    have hz := bandAffine_mem hη4 hw
    rw [bandDisc, Function.comp_apply] at hwK hin
    rw [bandAffine_apply] at hz hwK hin
    generalize η * (2 * w.im - 1) = v at hv hz hwK hin
    generalize 2 * η + (1 - 4 * η) * w.re = u at hz hwK hin
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h, h'⟩ := hz
      exact ⟨(abs_nonneg v).trans h.le, by linarith [abs_nonneg v, h']⟩
    have hin' : edgeKite Δ d ⟨u, v⟩ ∈ faceDisc Δ η' f '' unitSquare :=
      image_mono openUnitSquare_subset hin
    rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · have e := edgeKite_flip Δ d (v := -v) ⟨by linarith, by linarith [hv.1, hη4.2]⟩
        (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel, neg_neg] at e
      rw [← e] at hin'
      refine edgeKite_notMem_faceDisc Δ (by linarith [hη4.2]) (M.flip d) ?_ (by simpa using hv0)
        (show (⟨1 - u, -v⟩ : ℂ).im < η' by simp; linarith [hv.1]) f hin'
      obtain ⟨h, h'⟩ := hz
      exact ⟨by simpa using h', by simpa using h⟩
    · obtain ⟨y, hy, hye⟩ := hwK
      refine Δ.cell_notMem f y (hKo hy) (.inr (mem_iUnion.2 ⟨d, u, hu, ?_⟩))
      rw [hye, show (⟨u, 0⟩ : ℂ) = (u : ℂ) from rfl, edgeKite,
        edgeMap_real Δ (get_sideIndex d) hu]
    · exact edgeKite_notMem_faceDisc Δ (by linarith [hη4.2]) d hz hv0
        (show v < η' by linarith [hv.2]) f hin'
  · rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, hye⟩
    exact Δ.cell_disjoint f f' hf'.symm y (hKo hy) _
      (homothety_mem_openUnitSquare ⟨by linarith [hη4.2], by linarith [hη4.1]⟩ hw) hye

end Discs

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {G G' : GraphData C S} {h : ℂ → S}

/-- A reading of a polygon passes to a graph with the same values there. -/
theorem IsFaceValue.imp {ℓ : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj ℓ}
    (H : IsFaceValue G h ℓ c)
    (himp : ∀ L y, HasValue G h unitSquare L y → HasValue G' h unitSquare L y) :
    IsFaceValue G' h ℓ c := by
  obtain ⟨L, hL, e, hv⟩ := H
  exact ⟨L, hL, e, himp _ _ hv⟩

/-- A reading of a band passes to a graph with the same values there. -/
theorem IsBandValue.imp {B T : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)} (H : IsBandValue G h B T c)
    (himp : ∀ L y, HasValue G h unitSquare L y → HasValue G' h unitSquare L y) :
    IsBandValue G' h B T c := by
  obtain ⟨Lb, Lt, hL, h0, h1, hb, ht, hv⟩ := H
  exact ⟨Lb, Lt, hL, h0, h1, hb, ht, himp _ _ hv⟩

end Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

/-- **Linearity at a vertex in a polygon**: at small heights the normal forms of the recoloured
graphs satisfy every relation of the colours. -/
theorem eventually_isNormalAt_recolour (G : ColouredGraph C σ (range Δ.point)ᶜ)
    (v : Fin G.numVertices) {f : F} (hv : G.vertex v ∈ Δ.cell f '' openUnitSquare) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsNormalAt k Δ o G.toGraphData η z →
      ∀ {n : ℕ} (a : Fin n → k) (α : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))),
        ∑ i, a i • α i = 0 → ∃ z' : Fin n → _root_.StringNet.space k C M o base.1,
          (∀ i, IsNormalAt k Δ o (recolour G.toGraphData v (α i)) η (z' i)) ∧
            ∑ i, a i • z' i = 0 := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv
  filter_upwards [eventually_inner Δ f isCompact_singleton (singleton_subset_iff.2 hw)]
    with η ⟨hη, hin, hband, hface⟩ z hz n a α h0
  have hmem : G.vertex v ∈ Δ.cell f '' {w} := ⟨w, rfl, hwv⟩
  obtain ⟨T, B, c, φ, hb, hf, -⟩ := hz
  obtain ⟨L, hL, e, hL'⟩ := hf f
  obtain ⟨g, -, hg⟩ := exists_linear_value (k := k) G (isEmbeddedDisc_faceDisc Δ hη f) hL' v
    isPiece_unitSquare (image_mono openUnitSquare_subset (hin hmem))
  let g' := (Linear.rightComp k _ (castLine e)).comp g
  refine ⟨fun i => sidesClass o k base.1 T B c (Function.update φ f (g' (α i))), fun i =>
    ⟨T, B, c, _, fun d hd => (hb d hd).imp fun L y hy => hasValue_recolour_of_notMem hy v _
      fun hm => disjoint_left.1 (hband d) hm hmem, fun f' => ?_, rfl⟩, ?_⟩
  · rcases eq_or_ne f' f with rfl | hne
    · rw [Function.update_self]
      exact ⟨L, hL, e, by simpa [g', castLine] using hg (α i)⟩
    · rw [Function.update_of_ne hne]
      exact (hf f').imp fun L y hy => hasValue_recolour_of_notMem hy v _
        fun hm => disjoint_left.1 (hface f' hne) hm hmem
  · refine sum_sidesClass_of_face k base a c _ f (fun i j f' hne => by
      rw [Function.update_of_ne hne, Function.update_of_ne hne]) ?_
    simp only [Function.update_self, ← map_smul, ← map_sum, h0, map_zero]

end BordismPresentation.StringNets
