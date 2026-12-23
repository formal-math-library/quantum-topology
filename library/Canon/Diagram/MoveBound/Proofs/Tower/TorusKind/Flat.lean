/-
A flat surface of the coned space as a bounded polyhedron inside the manifold.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedAbsorption
import Canon.Lemmas.LowDimensionalTopology.Tower.FlatDiscs
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Flat surfaces in space

A flat surface of the coned gluing avoids the apexes, so it lies below some weight less than one
there.  The coned space cut off at such a weight is homeomorphic to the manifold along a collar,
and the surface goes to a polyhedron of bounded size inside it.

* `LowDimensionalTopology.Tower.exists_flatImage`: **the polyhedron**.
-/

open Set NormalSurfaces NormalSurface
open Port (IsPLManifoldSet topFaces mem_topFaces)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A flat disc misses the corners. -/
theorem discLevel_single_ne {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (hx : IsFlatCoordinates g x) {t : τ} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (i : Fin 4) :
    discLevel x t k (Pi.single i 1) ≠ j + 1 := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · have hval : discLevel x t ⟨k, hk7⟩ (Pi.single i 1) = edgeGaps x t ⟨k, hk⟩ i := by
      simp only [discLevel, hk, dif_pos, cornerLevel]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [hval]
    intro he
    rcases eq_or_ne (⟨k, hk⟩ : Fin 4) i with e | e
    · rw [← e, edgeGaps_self] at he
      push_cast at he
      linarith
    · have he' : edgeGaps x t ⟨k, hk⟩ i = j + 1 := by exact_mod_cast he
      rw [hx.edgeGaps_eq e] at he'
      have : j < triangles x t ⟨k, hk⟩ := hj
      omega
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    have hval : discLevel x t ⟨l.val + 4, hk7⟩ (Pi.single i 1) =
        if IsNearSide l i then -(x (t, i.castLE (by norm_num)) : ℝ)
          else x (t, i.castLE (by norm_num)) + x (t, ⟨l.val + 4, by omega⟩) + 1 := by
      simp only [discLevel, hk, dif_neg, not_false_iff, squareLevel, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, one_mul]
    rw [hval]
    have h1 : (0 : ℝ) ≤ x (t, i.castLE (by norm_num)) := Nat.cast_nonneg _
    have h2 : (j : ℝ) + 1 ≤ x (t, ⟨l.val + 4, by omega⟩) := by exact_mod_cast hj
    split_ifs <;> intro he <;> linarith

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- **A flat surface avoids the apexes.** -/
theorem exists_apexWeight_lt_of_flatSurface {x : Fin (conedTets hK).card × Fin 10 → ℕ}
    (hx : IsFlatCoordinates (conedGluing hK hX) x) :
    ∃ b, 0 < b ∧ b < 1 ∧ ∀ z ∈ flatSurface x (conedGluing hK hX), apexWeight hK hX z < b := by
  classical
  have hfam := isClosedFamily_conedTets hK hX
  have hcl : ∀ t, IsClosed (flatBand x t {0}) := fun t => by
    have hd : ∀ k : Fin 7, Continuous fun y : stdSimplex ℝ (Fin 4) => discLevel x t k y := by
      intro k
      obtain ⟨f, hf⟩ := exists_discLevel_affine (x := x) (t := t) k
      simp only [hf]
      exact f.continuous_of_finiteDimensional.comp continuous_subtype_val
    rw [show flatBand x t {0} = ⋃ (k : Fin 7), ⋃ j ∈ Finset.range (x (t, k.castLE (by norm_num))),
      (fun y : stdSimplex ℝ (Fin 4) => discLevel x t k y - ((j : ℝ) + 1)) ⁻¹' {0} by
        ext y; simp [flatBand]]
    exact isClosed_iUnion_of_finite fun k => Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
      fun j _ => isClosed_singleton.preimage ((hd k).sub continuous_const)
  have := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have hS : flatSurface x (conedGluing hK hX) = ⋃ t : Fin (conedTets hK).card,
      (fun y => Quot.mk _ ⟨t, y⟩) '' flatBand x t {0} := by
    simp only [flatSurface, flatBand_singleton, image_iUnion]
  have hScpt : IsCompact (flatSurface x (conedGluing hK hX)) := by
    rw [hS]
    exact isCompact_iUnion fun t => (hcl t).isCompact.image
      (continuous_quot_mk.comp (continuous_sigmaMk (i := t)))
  have hlt : ∀ z ∈ flatSurface x (conedGluing hK hX), apexWeight hK hX z < 1 := by
    intro z hz
    rw [hS, mem_iUnion] at hz
    obtain ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩ := hz
    show ∑ i, (y : Fin 4 → ℝ) i • (conedVertex hK hX t i).elim (1 : ℝ) (fun _ => 0) < 1
    by_cases hn : ∃ i, conedVertex hK hX t i = none
    · obtain ⟨i, hi⟩ := hn
      rw [Finset.sum_eq_single i (fun b _ hb => by
        cases h : conedVertex hK hX t b with
        | none => exact absurd (conedVertex_injective hK hX t (h.trans hi.symm)) hb
        | some a => simp) (by simp), hi]
      refine (mul_one _).trans_lt ((le_of_le_of_eq (Finset.single_le_sum (fun b _ => y.2.1 b)
        (Finset.mem_univ i)) y.2.2).lt_of_ne fun h1 => ?_)
      have hy1 : (y : Fin 4 → ℝ) = Pi.single i 1 := funext fun b => by
        rcases eq_or_ne b i with rfl | hb
        · rw [Pi.single_eq_same]
          exact h1
        · rw [Pi.single_eq_of_ne hb]
          have := Finset.add_le_sum (fun c _ => y.2.1 c) (Finset.mem_univ b) (Finset.mem_univ i) hb
          linarith [y.2.2, y.2.1 b, show (y : Fin 4 → ℝ) i = 1 from h1,
            show (y : Fin 4 → ℝ) b = y.1 b from rfl]
      exact discLevel_single_ne hx hj i (by rw [← hy1]; exact sub_eq_zero.1 hy)
    · refine lt_of_eq_of_lt (Finset.sum_eq_zero fun i _ => ?_) one_pos
      cases h : conedVertex hK hX t i with
      | none => exact absurd ⟨i, h⟩ hn
      | some a => simp
  rcases (flatSurface x (conedGluing hK hX)).eq_empty_or_nonempty with he | hne
  · exact ⟨1 / 2, one_half_pos, one_half_lt_one, fun z hz => absurd hz (he ▸ notMem_empty z)⟩
  have hcont : Continuous (apexWeight hK hX) := continuous_vertexSum hK hX _
  obtain ⟨z, hz, hmax⟩ := hScpt.exists_isMaxOn hne hcont.continuousOn
  have h1 : apexWeight hK hX z < 1 := hlt z hz
  refine ⟨(max (apexWeight hK hX z) 0 + 1) / 2, by positivity, ?_, fun w hw => ?_⟩
  · linarith [max_lt h1 one_pos]
  · have h2 : apexWeight hK hX w ≤ apexWeight hK hX z := hmax hw
    linarith [le_max_left (apexWeight hK hX z) 0, max_lt h1 one_pos]

/-- **A flat surface as a bounded polyhedron inside the manifold.**  With a collar of `P` and `L`
pieces, the coned space cut off above the surface and above a given level `b₀` is homeomorphic to
the manifold, the cut going to the frontier and the map being homotopic to the collapse; the
surface with numbers of at most `w` goes to a polyhedron of bounded size in the interior. -/
theorem exists_flatImage {P L w : ℕ}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hc : ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hcX : MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space)
    (hinv : LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hc0 : ∀ y ∈ frontier K.space, c (y, 0) = y)
    (htop : frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
      c '' (frontier K.space ×ˢ {1}))
    (hP : HasPiecesOn P c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
    (hL : HasPiecesOn L ci (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)))
    {x : Fin (conedTets hK).card × Fin 10 → ℕ} (hx : IsFlatCoordinates (conedGluing hK hX) x)
    (hw : ∀ t (k : Fin 7), x (t, k.castLE (by norm_num)) ≤ w) {b₀ : ℝ} (hb₀ : b₀ < 1) :
    ∃ b : ℝ, b₀ ≤ b ∧ 0 < b ∧ b < 1 ∧
      (∀ z ∈ flatSurface x (conedGluing hK hX), apexWeight hK hX z < b) ∧
      ∃ e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space,
        (∀ z, (e z : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔ apexWeight hK hX z = b) ∧
        (∃ H : ℝ × (conedGluing hK hX).space → EuclideanSpace ℝ (Fin 3),
          ContinuousOn H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) ∧
          MapsTo H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) K.space ∧
          ∀ z : {z // apexWeight hK hX z ≤ b}, H (0, z) = e z ∧
            H (1, z) = collapsePoint hK hX z) ∧
        Subtype.val '' (e '' (Subtype.val ⁻¹' flatSurface x (conedGluing hK hX))) ⊆
          interior K.space ∧
        IsPolyhedronWith ((conedTets hK).card * (7 * w *
            (6 * ((P * L + 1 + P) * ((complexVertices hK).card + 2)) ^ 2 + 128 * 200 ^ 12 + 2)
              ^ 12))
          (Subtype.val '' (e '' (Subtype.val ⁻¹' flatSurface x (conedGluing hK hX)))) := by
  classical
  obtain ⟨b₁, hb₁, hb₁1, hS₁⟩ := exists_apexWeight_lt_of_flatSurface hK hX hx
  set b := max b₁ b₀
  have hb : 0 < b := hb₁.trans_le (le_max_left _ _)
  have hb1 : b < 1 := max_lt hb₁1 hb₀
  have hS : ∀ z ∈ flatSurface x (conedGluing hK hX), apexWeight hK hX z < b := fun z hz =>
    (hS₁ z hz).trans_le (le_max_left _ _)
  obtain ⟨Θ, hc', hbij, hfr, hpieces, H, hH⟩ :=
    exists_conedAbsorption hK hX hc hcX hinv hc0 htop hP hL hb hb1
  have := (conedGluing hK hX).compactSpace_space
  have hcont : Continuous (apexWeight hK hX) := continuous_vertexSum hK hX _
  have hcpt : IsCompact {z | apexWeight hK hX z ≤ b} :=
    (isClosed_le hcont continuous_const).isCompact
  have : CompactSpace {z // apexWeight hK hX z ≤ b} := isCompact_iff_compactSpace.1 hcpt
  let e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Set.BijOn.equiv Θ hbij)
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hc') _)
  have he : ∀ z, (e z : EuclideanSpace ℝ (Fin 3)) = Θ z := fun z => rfl
  have himage : Subtype.val '' (e '' (Subtype.val ⁻¹' flatSurface x (conedGluing hK hX))) =
      Θ '' flatSurface x (conedGluing hK hX) := by
    rw [← image_comp, show Subtype.val ∘ e = Θ ∘ Subtype.val from funext he, image_comp,
      image_preimage_eq_of_subset (fun z hz => Subtype.range_coe ▸ (hS z hz).le)]
  refine ⟨b, le_max_right _ _, hb, hb1, hS, e, fun z => (he z).symm ▸ hfr z z.2,
    ⟨H, hH.1, hH.2.1, fun z => (he z).symm ▸ hH.2.2 z z.2⟩, ?_, ?_⟩
  · rw [himage, ← self_sdiff_frontier]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hbij.mapsTo (hS z hz).le, fun h => (hS z hz).ne ((hfr z (hS z hz).le).1 h)⟩
  rw [himage]
  choose g hgp hgc hg using hpieces
  have hband : ∀ t, ∀ y ∈ flatBand x t {0},
      apexWeight hK hX (Quot.mk _ ⟨t, y⟩) ≤ b := fun t y hy => (hS _ (by
        have : y ∈ (conedGluing hK hX).tetrahedronPart t (flatSurface x (conedGluing hK hX)) := by
          rw [hx.tetrahedronPart_flatSurface]; exact hy
        exact this)).le
  have hun : Θ '' flatSurface x (conedGluing hK hX) = ⋃ t ∈ (Finset.univ : Finset (Fin _)),
      g t '' (Subtype.val '' flatBand x t {0}) := by
    simp only [flatSurface, flatBand_singleton, Finset.mem_univ, iUnion_true, image_iUnion,
      image_image]
    refine iUnion_congr fun t => iUnion_congr fun k => iUnion_congr fun j => iUnion_congr fun hj =>
      image_congr fun y hy => hg t y (hband t y ?_)
    rw [flatBand_singleton]
    exact mem_iUnion₂.2 ⟨k, j, mem_iUnion.2 ⟨hj, hy⟩⟩
  rw [hun]
  refine (IsPolyhedronWith.biUnion_finset Finset.univ fun t _ =>
    isPolyhedronWith_image_flatBand (hw t) ((hgp t).mono_set (image_mono (hband t)))
      ((hgc t).mono (image_mono (hband t)))).mono ?_
  simp

end LowDimensionalTopology.Tower
