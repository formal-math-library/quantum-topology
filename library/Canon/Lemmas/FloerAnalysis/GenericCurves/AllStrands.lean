/-
The curves of the rigid discs are clean when those of the discs without constant strands are.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder
import Canon.Lemmas.FloerAnalysis.BP.AppendIndex
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanAppend
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemoveStrand
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Mathlib.Analysis.Complex.Hadamard

/-!
# Discs with constant strands

A holomorphic disc of index one with a constant strand `e` is a disc `u` of fewer circles with the
point `e` appended, and its index is that of `u` plus twice the number of times `u` meets `e`.  If
discs that are not constant have positive index, then `u` has index one and does not meet `e`.  So
the curve of the disc is smooth where that of `u` is, and by induction it is enough to know that the
curves of the discs without constant strands are.

## Main results

* `FloerAnalysis.GenericCurves.maslovIndex_appendDisc_succAbove`,
  `FloerAnalysis.GenericCurves.exists_maslovIndex_le_appendDisc`: the index with a constant point
  appended.
* `FloerAnalysis.GenericCurves.isCleanAt_of_subfamilies`
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology

open Complex.HadamardThreeLines HeegaardFloer.CurveFamily

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Some circles of a family are a family. -/
theorem isCurveFamily_subfamily {c : Fin d → Circle → S} (hc : IsCurveFamily c) {m : ℕ}
    {ι : Fin m → Fin d} (hι : Function.Injective ι) : IsCurveFamily (c ∘ ι) :=
  ⟨fun k => hc.injective (ι k), fun _ _ h => hc.disjoint (hι.ne h), fun k => hc.contMDiff (ι k),
    fun k => hc.velocity_ne_zero (ι k)⟩

/-- The ends of a Whitney disc lie in both sets. -/
theorem mem_inter_of_isWhitneyDisk {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk A B x y u) :
    x ∈ A ∩ B ∧ y ∈ A ∩ B := by
  have h₁ : I ∈ closedBall (0 : ℂ) 1 := by simp
  have h₂ : -I ∈ closedBall (0 : ℂ) 1 := by simp
  rw [← hu.1 ⟨-I, h₂⟩ rfl, ← hu.2.1 ⟨I, h₁⟩ rfl]
  exact ⟨⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩,
    hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩

variable [RiemannSurface S] [CompactSpace S] [Nonempty S]

/-- **The index with a constant point appended**, for circles in any order. -/
theorem maslovIndex_appendDisc_succAbove {a b : Fin (d + 1) → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {i j : Fin (d + 1)} {e : S} (hi : e ∈ range (a i))
    (hj : e ∈ range (b j)) {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a ∘ i.succAbove)) (torus (range ∘ b ∘ j.succAbove)) x y u)
    {μ μ' n : ℤ}
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ i.succAbove)
      (range ∘ b ∘ j.succAbove) x y u μ)
    (hμ' : HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (appendPoint (x, e))
      (appendPoint (y, e)) (BP.appendDisc u e) μ')
    (hn : HasWindingAt e u n) : μ' = μ + 2 * n := by
  have h {c : Fin (d + 1) → Circle → S} (k : Fin (d + 1)) :
      (Fin.cons (c k) (c ∘ k.succAbove) : Fin (d + 1) → Circle → S) = c ∘ k.cycleRange.symm :=
    funext (Fin.cases (by simp) (by simp))
  obtain ⟨hx, hy⟩ := mem_inter_of_isWhitneyDisk hu
  refine BP.maslovIndex_appendDisc (a₀ := a i) (b₀ := b j)
    (isCurveFamily_subfamily ha i.succAbove_right_injective)
    (isCurveFamily_subfamily hb j.succAbove_right_injective) (fun k l => hab _ _)
    (h i ▸ isCurveFamily_subfamily ha (Equiv.injective _))
    (h j ▸ isCurveFamily_subfamily hb (Equiv.injective _)) (h i ▸ h j ▸ fun k l => hab _ _)
    hi hj hx hy hu hμ ?_ hn
  exact FloerTheory.BorderedUniqueness.hasMaslovIndex_of_perm (π := i.cycleRange.symm)
    (ρ := j.cycleRange.symm) (fun k => by rw [h]; rfl) (fun k => by rw [h]; rfl) hμ'

section Append

variable {a b : Fin (d + 1) → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  {i j : Fin (d + 1)} {e : S} (hi : e ∈ range (a i)) (hj : e ∈ range (b j))
  {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (hu : IsWhitneyDisk (torus (range ∘ a ∘ i.succAbove)) (torus (range ∘ b ∘ j.succAbove)) x y u)
include ha hb hi hj hu

omit [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- A disc does not meet the points of the other circles on its boundary. -/
theorem notMem_points_of_norm_eq_one {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    e ∉ points (u z) := fun h => by
  obtain hz' | hz' := le_total 0 (z : ℂ).re
  · obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points (hu.2.2.1 z hz hz') h
    exact disjoint_left.1 (ha.disjoint (Fin.succAbove_ne i k)) hk hi
  · obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points (hu.2.2.2 z hz hz') h
    exact disjoint_left.1 (hb.disjoint (Fin.succAbove_ne j k)) hk hj

/-- **The index of a holomorphic disc with a constant point appended** is not smaller than that of
the disc, and it is equal only if the disc does not meet the point. -/
theorem exists_maslovIndex_le_appendDisc (hab : Crosses a b)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u) {μ' : ℤ}
    (hμ' : HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (appendPoint (x, e))
      (appendPoint (y, e)) (BP.appendDisc u e) μ') :
    ∃ μ ≤ μ', HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ i.succAbove)
      (range ∘ b ∘ j.succAbove) x y u μ ∧ (μ' < μ + 2 → μ = μ' ∧ ∀ z, e ∉ points (u z)) := by
  have hbd {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :=
    notMem_points_of_norm_eq_one ha hb hi hj hu hz
  have hmem (z : closedBall (0 : ℂ) 1) :
      u z ∈ SymmetricProductSpace.mk '' {p | ∃ k, p k = e} ↔ e ∈ points (u z) := by
    refine ⟨fun ⟨p, hp, h⟩ => h ▸ mem_points_mk.2 hp, fun h => ?_⟩
    obtain ⟨p, hp⟩ := mk_surjective (u z)
    exact ⟨p, mem_points_mk.1 (hp ▸ h), hp⟩
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    (isCurveFamily_subfamily ha i.succAbove_right_injective)
    (isCurveFamily_subfamily hb j.succAbove_right_injective) (ContinuousMap.HomotopicWith.refl u hu)
  obtain ⟨n, hn⟩ : ∃ n, HasWindingAt e u n := exists_hasWindingAt fun z hz p hp k hk => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine hbd (z := ⟨z, hz'⟩) hz ((hmem _).1 ⟨p, ⟨k, hk⟩, hp.trans ?_⟩)
    rw [diskExtension, dif_pos hz']
  have hn' : 0 ≤ n ∧ (n = 0 → ∀ z, e ∉ points (u z)) := by
    obtain ⟨G, hG, hGl, hGn⟩ := hn
    have := Polygon.nonneg_of_hasWinding isOpen_univ (subset_univ _)
      (J := fun _ => complexStructure (SymmetricProductSpace S d)) (fun _ _ _ _ v => rfl) hhol.1
      (fun z hz _ => hhol.2 z hz) (fun z hz => (hmem z).not.2 (hbd hz)) hG hGl hGn
    exact this.imp_right fun h h' z => (hmem z).not.1 (h h' z)
  have h := maslovIndex_appendDisc_succAbove ha hb hab hi hj hu hμ hμ' hn
  exact ⟨μ, by omega, hμ, fun h' => ⟨by omega, hn'.2 (by omega)⟩⟩

/-- A holomorphic disc of index one with a constant point appended: the disc has index one and does
not meet the point, if holomorphic discs that are not constant have positive index. -/
theorem hasMaslovIndex_one_of_appendDisc (hab : Crosses a b)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hpos : (∃ z z', u z ≠ u z') → ∀ μ, HasMaslovIndex SymmetricProductSpace.mk
      (range ∘ a ∘ i.succAbove) (range ∘ b ∘ j.succAbove) x y u μ → 0 < μ)
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (appendPoint (x, e))
      (appendPoint (y, e)) (BP.appendDisc u e) 1) :
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ i.succAbove) (range ∘ b ∘ j.succAbove)
      x y u 1 ∧ ∀ z, e ∉ points (u z) := by
  have hne : ∃ z z', u z ≠ u z' := by
    have hu' := BP.isWhitneyDisk_appendDisc (a' := range ∘ a) (b' := range ∘ b)
      (fun t ht => BP.appendPoint_mem_torus hi ht) (fun t ht => BP.appendPoint_mem_torus hj ht) hu
    obtain ⟨z, z', h⟩ := GLUA.exists_ne_of_isMaslovIndex ha hb hab
      (mem_inter_of_isWhitneyDisk hu').1 ⟨_, hu', rfl, hμ⟩ one_ne_zero hu' rfl
    exact ⟨z, z', fun h' => h (congrArg (fun t => appendPoint (t, e)) h')⟩
  obtain ⟨μ, -, hμ', h⟩ := exists_maslovIndex_le_appendDisc ha hb hi hj hu hab hhol hμ
  have h₁ := hpos hne μ hμ'
  obtain ⟨rfl, h₂⟩ := h (by omega)
  exact ⟨hμ', h₂⟩

end Append

omit [CompactSpace S] [Nonempty S] in
/-- The curve of a disc stays clean when a constant point is appended that the disc does not
meet. -/
theorem IsCleanAt.appendDisc {z : S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    (h : IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ₀) {e : S} (he : ∀ z, e ∉ points (u z))
    (hez : e ≠ z) : IsCleanAt z (fun ζ => stripForm (BP.appendDisc u e) (ζ.re, ζ.im)) ζ₀ := by
  have h₂ (ζ : ℂ) : stripForm (BP.appendDisc u e) (ζ.re, ζ.im) =
      appendPoint (stripForm u (ζ.re, ζ.im), e) := BP.diskExtension_appendDisc u e _
  simp only [h₂]
  refine h.append ?_ ?_ hez
  · refine ((StripDisc.continuousOn_stripForm u).continuousAt (x := (ζ₀.re, ζ₀.im))
      (prod_mem_nhds (Icc_mem_nhds hζ₀.1 hζ₀.2) univ_mem)).comp
        (f := fun ζ : ℂ => (ζ.re, ζ.im)) ?_
    exact (continuous_re.prodMk continuous_im).continuousAt
  · unfold stripForm diskExtension
    split_ifs
    · exact he _
    · exact he _

/-- **All rigid discs are clean** if those of the subfamilies that have no constant strand are. -/
theorem isCleanAt_of_subfamilies {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {z : S}
    (hz : z ∉ Manifold3.circleSet a ∪ Manifold3.circleSet b)
    (hpos : ∀ (m : ℕ) (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)),
      IsWhitneyDisk (torus (range ∘ a ∘ ι)) (torus (range ∘ b ∘ κ)) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) (complexStructurePath _) u → (∃ z z', u z ≠ u z') →
      ∀ μ, HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ ι) (range ∘ b ∘ κ) x y u μ →
        0 < μ)
    (hclean : ∀ (m : ℕ) (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)),
      IsWhitneyDisk (torus (range ∘ a ∘ ι)) (torus (range ∘ b ∘ κ)) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) (complexStructurePath _) u →
      HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ ι) (range ∘ b ∘ κ) x y u 1 →
      (∀ e ∈ points x, ∃ q ∈ strip, e ∉ points (stripForm u q)) →
      ∀ ζ₀ ∈ verticalStrip 0 1, IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ₀)
    {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) x y u 1) :
    ∀ ζ₀ ∈ verticalStrip 0 1, IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ₀ := by
  have h (m : ℕ) : ∀ (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)),
      IsWhitneyDisk (torus (range ∘ a ∘ ι)) (torus (range ∘ b ∘ κ)) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) (complexStructurePath _) u →
      HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ ι) (range ∘ b ∘ κ) x y u 1 →
      ∀ ζ₀ ∈ verticalStrip 0 1, IsCleanAt z (fun ζ => stripForm u (ζ.re, ζ.im)) ζ₀ := by
    induction m with
    | zero =>
      refine fun ι κ x y u hu hhol hμ => hclean 0 ι κ x y u hu hhol hμ fun e he => ?_
      rw [Multiset.card_eq_zero.1 (card_points x)] at he
      exact absurd he (Multiset.notMem_zero e)
    | succ m ih =>
      intro ι κ x y u hu hhol hμ ζ₀ hζ₀
      by_cases h : ∀ e ∈ points x, ∃ q ∈ strip, e ∉ points (stripForm u q)
      · exact hclean _ ι κ x y u hu hhol hμ h ζ₀ hζ₀
      push Not at h
      obtain ⟨e, -, he⟩ := h
      obtain ⟨i, j, hi, hj, x, y, u, rfl, rfl, rfl, hu', hhol'⟩ := exists_eq_appendDisc
        (isCurveFamily_subfamily ha ι.injective) (isCurveFamily_subfamily hb κ.injective) hu hhol he
      obtain ⟨hμ', he'⟩ := hasMaslovIndex_one_of_appendDisc (isCurveFamily_subfamily ha ι.injective)
        (isCurveFamily_subfamily hb κ.injective) hi hj hu' (fun _ _ => hab _ _) hhol'
          (hpos m ((Fin.succAboveEmb i).trans ι)
            ((Fin.succAboveEmb j).trans κ) x y u hu' hhol') hμ
      refine .appendDisc hζ₀ (ih ((Fin.succAboveEmb i).trans ι)
        ((Fin.succAboveEmb j).trans κ) x y u hu' hhol' hμ' ζ₀ hζ₀) he' ?_
      rintro rfl
      exact hz (Or.inl (mem_iUnion.2 ⟨ι i, hi⟩))
  exact h d (Function.Embedding.refl _) (Function.Embedding.refl _) x y u hu hhol hμ

end FloerAnalysis.GenericCurves
