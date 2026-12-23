/-
The crossings of the faces pushed to the barycentres in all tetrahedra at once.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Push
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.SystemChange
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.LegCoordinates

/-!
# Pushes at the faces of a system

The quarters of the four faces of a tetrahedron are disjoint.  So points of the faces, in their
quarters and the same for glued faces, are moved to the barycentres by pushes in thin layers
inside the quarters, which together are compatible diffeomorphisms of the tetrahedra.  On given
compact sets in the quarters they are translations by factors of the depth.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.faceVector`: the linear part of `faceDiffeo`.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.quarterRegion`: the quarter of a face.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_facePushes`
-/

open Set Filter Function Metric Topology
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The linear part of the coordinates at a face. -/
def faceVector (j : Fin 4) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight
      (vertex (j.succAbove 0) - vertex (j.succAbove 2)) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (vertex (j.succAbove 1) - vertex (j.succAbove 2)) -
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (leg j 1)

theorem faceDiffeo_eq_add (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    faceDiffeo j w = faceDiffeo j 0 + faceVector j w := by
  simp only [faceDiffeo_apply, inward, faceVector, Prod.fst_zero, Prod.snd_zero, zero_smul,
    sub_zero, add_zero, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply]
  module

/-- The points in the quarter of a face that are off the other faces. -/
def quarterRegion (j : Fin 4) : Set (ℝ × ℝ × ℝ) :=
  {p | (∀ m, 0 < bary p (j.succAbove m)) ∧ 0 < (legCoord j p).1 ∧ 0 < (legCoord j p).2.1}

theorem isOpen_quarterRegion (j : Fin 4) : IsOpen (quarterRegion j) := by
  show IsOpen ({p | ∀ m, 0 < bary p (j.succAbove m)} ∩
    ({p | 0 < (legCoord j p).1} ∩ {p | 0 < (legCoord j p).2.1}))
  refine IsOpen.inter ?_ ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_))
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun m =>
      isOpen_lt continuous_const ((continuous_apply _).comp continuous_bary)
  · exact (contDiff_legCoord j).continuous.fst
  · exact (contDiff_legCoord j).continuous.snd.fst

theorem eq_of_mem_quarterRegion {i j : Fin 4} {p : ℝ × ℝ × ℝ} (hi : p ∈ quarterRegion i)
    (hj : p ∈ quarterRegion j) : i = j :=
  (legPoint_injective hi.2.1 hi.2.2 hj.2.1 hj.2.2
    ((legPoint_legCoord i p).trans (legPoint_legCoord j p).symm)).1

/-- In the quarter of a face only its own coordinate can vanish. -/
theorem eq_of_bary_eq_zero {i j : Fin 4} {p : ℝ × ℝ × ℝ} (hp : p ∈ quarterRegion j)
    (h : bary p i = 0) : i = j := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  exacts [rfl, absurd h (hp.1 m).ne']

/-- The points of the plane of a face in its quarter. -/
def faceRegion (j : Fin 4) : Set (ℝ × ℝ) :=
  (fun x : ℝ × ℝ => faceDiffeo j (x.1, x.2, 0)) ⁻¹' quarterRegion j

theorem isOpen_faceRegion (j : Fin 4) : IsOpen (faceRegion j) :=
  (isOpen_quarterRegion j).preimage ((faceDiffeo j).continuous.comp (by fun_prop))

theorem zero_mem_faceRegion (j : Fin 4) : (0 : ℝ × ℝ) ∈ faceRegion j := by
  have e : faceDiffeo j ((0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2, 0) = legPoint j (1 / 3, 1 / 3, 0) := by
    rw [legPoint_barycentre, faceDiffeo_apply]
    refine bary_injective (funext fun i => ?_)
    rw [bary_leg_one]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · simp [bary_inward_face]
    · simp [bary_inward_face, faceWeights]
      fin_cases m <;> simp
  refine ⟨fun m => ?_, ?_, ?_⟩
  · rw [bary_faceDiffeo_succAbove]
    fin_cases m <;> simp [faceWeights]
  · show 0 < (legCoord j (faceDiffeo j ((0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2, 0))).1
    rw [e, legCoord_legPoint]
    norm_num
  · show 0 < (legCoord j (faceDiffeo j ((0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2, 0))).2.1
    rw [e, legCoord_legPoint]
    norm_num

theorem convex_faceRegion (j : Fin 4) : Convex ℝ (faceRegion j) := by
  have haff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      faceDiffeo j ((a • x + b • y).1, (a • x + b • y).2, 0) =
        a • faceDiffeo j (x.1, x.2, 0) + b • faceDiffeo j (y.1, y.2, 0) := fun x y a b hab => by
    rw [faceDiffeo_eq_add j (_, _, _), faceDiffeo_eq_add j (x.1, x.2, 0),
      faceDiffeo_eq_add j (y.1, y.2, 0),
      show (((a • x + b • y).1, (a • x + b • y).2, 0) : ℝ × ℝ × ℝ) =
        a • (x.1, x.2, 0) + b • (y.1, y.2, 0) by ext <;> simp, map_add, map_smul, map_smul,
      smul_add, smul_add]
    conv_lhs =>
      rw [show faceDiffeo j 0 = a • faceDiffeo j 0 + b • faceDiffeo j 0 by
        rw [← add_smul, hab, one_smul]]
    abel
  intro x hx y hy a b ha hb hab
  have hbary : ∀ p q : ℝ × ℝ × ℝ, ∀ i,
      bary (a • p + b • q) i = a * bary p i + b * bary q i := fun p q i => by
    fin_cases i <;> simp [bary] <;> linear_combination (-1 / 4 : ℝ) * hab
  have pos : ∀ s t : ℝ, 0 < s → 0 < t → 0 < a * s + b * t := fun s t hs ht => by
    rcases ha.eq_or_lt with h | h
    · rw [← h, show b = 1 by linarith]
      linarith
    · positivity
  refine ⟨fun m => ?_, ?_, ?_⟩ <;> simp only [haff x y a b hab]
  · rw [hbary]
    exact pos _ _ (hx.1 m) (hy.1 m)
  · have h := pos _ _ hx.2.1 hy.2.1
    simp only [legCoord] at h ⊢
    simp
    linarith
  · have h := pos _ _ hx.2.2 hy.2.2
    simp only [legCoord] at h ⊢
    simp
    linarith

/-- A positive function on a compact set exceeds all small numbers. -/
theorem eventually_lt_of_pos {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCompact A)
    {f : X → ℝ} (hf : ContinuousOn f A) (h : ∀ x ∈ A, 0 < f x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ A, δ < f x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hne hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h x₀ hx₀))] with δ hδ x hx
  exact lt_of_lt_of_le hδ (hmin hx)

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- **Moves of the four quarters together.** -/
theorem exists_compatible_of_quarterMoves
    {P : Fin T.card × Fin 4 →
      (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    (hPb : ∀ a q, bary (P a q) a.2 = bary q a.2)
    (hPout : ∀ a q, q ∉ quarterRegion a.2 → P a q = q)
    (hPmem : ∀ a q, q ∈ quarterRegion a.2 → P a q ∈ quarterRegion a.2)
    (hglue : ∀ a b, T.mate a = some b → ∀ q q', bary q a.2 = 0 → bary q' b.2 = 0 →
      (∀ i, bary q (a.2.succAbove i) = bary q' (b.2.succAbove i)) →
        ∀ i, bary (P a q) (a.2.succAbove i) = bary (P b q') (b.2.succAbove i)) :
    ∃ p : Fin T.card →
        (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      IsCompatible (T := T) (fun t => (p t).toHomeomorph) ∧
      (∀ t j q, q ∈ quarterRegion j → p t q = P (t, j) q) ∧
      ∀ t q, (∀ j, q ∉ quarterRegion j) → p t q = q := by
  let p : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    fun t => (((P (t, 0)).trans (P (t, 1))).trans (P (t, 2))).trans (P (t, 3))
  have hp : ∀ t q, p t q = P (t, 3) (P (t, 2) (P (t, 1) (P (t, 0) q))) := fun t q => rfl
  have hskip : ∀ t i j q, q ∈ quarterRegion j → i ≠ j → P (t, i) q = q := fun t i j q hq hij =>
    hPout (t, i) q fun h => hij (eq_of_mem_quarterRegion h hq)
  have hpj : ∀ t j q, q ∈ quarterRegion j → p t q = P (t, j) q := fun t j q hq => by
    have hm := hPmem (t, j) q hq
    rw [hp]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
    · rw [hskip t 1 0 _ hm (by decide), hskip t 2 0 _ hm (by decide),
        hskip t 3 0 _ hm (by decide)]
    · rw [hskip t 0 1 _ hq (by decide), hskip t 2 1 _ hm (by decide),
        hskip t 3 1 _ hm (by decide)]
    · rw [hskip t 0 2 _ hq (by decide), hskip t 1 2 _ hq (by decide),
        hskip t 3 2 _ hm (by decide)]
    · rw [hskip t 0 3 _ hq (by decide), hskip t 1 3 _ hq (by decide),
        hskip t 2 3 _ hq (by decide)]
  have hpout : ∀ t q, (∀ j, q ∉ quarterRegion j) → p t q = q := fun t q hq => by
    rw [hp, hPout (t, 0) q (hq 0), hPout (t, 1) q (hq 1), hPout (t, 2) q (hq 2),
      hPout (t, 3) q (hq 3)]
  have hcases : ∀ t q, (∃ j, q ∈ quarterRegion j ∧ p t q = P (t, j) q) ∨
      ((∀ j, q ∉ quarterRegion j) ∧ p t q = q) := fun t q => by
    by_cases h : ∃ j, q ∈ quarterRegion j
    · obtain ⟨j, hj⟩ := h
      exact Or.inl ⟨j, hj, hpj t j q hj⟩
    · exact Or.inr ⟨not_exists.1 h, hpout t q (not_exists.1 h)⟩
  have hclosed : ∀ j q, q ∈ quarterRegion j → (q ∈ closedTetrahedron ↔ 0 ≤ bary q j) :=
    fun j q hq => ⟨fun h => h.1 j, fun h => ⟨fun i => by
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
      exacts [h, (hq.1 m).le], sum_bary q⟩⟩
  have hcompat : IsCompatible (T := T) fun t => (p t).toHomeomorph := by
    refine ⟨fun t q => ?_, fun t q hq hqs => ?_, fun t i q hq => ?_, ?_⟩
    · show p t q ∈ closedTetrahedron ↔ _
      rcases hcases t q with ⟨j, hj, e⟩ | ⟨-, e⟩
      · rw [e, hclosed j _ (hPmem (t, j) q hj), hclosed j q hj, hPb]
      · rw [e]
    · refine hpout t q fun j hj => hqs ⟨hq, fun i i' hi hi' => ?_⟩
      rw [eq_of_bary_eq_zero hj hi, eq_of_bary_eq_zero hj hi']
    · show bary (p t q) i = 0 ↔ _
      rcases hcases t q with ⟨j, hj, e⟩ | ⟨-, e⟩
      · rw [e]
        rcases eq_or_ne i j with rfl | hij
        · rw [hPb (t, i)]
        · exact iff_of_false (fun h => hij (eq_of_bary_eq_zero (hPmem (t, j) q hj) h))
            fun h => hij (eq_of_bary_eq_zero hj h)
      · rw [e]
    intro a b hab q hq q' hq' hqa hqb he i
    show bary (p a.1 q) _ = bary (p b.1 q') _
    have hpa : ∀ (a : Fin T.card × Fin 4) q, bary q a.2 = 0 → p a.1 q = P a q := fun a q h0 => by
      rcases hcases a.1 q with ⟨j, hj, e⟩ | ⟨hn, e⟩
      · rw [e, ← eq_of_bary_eq_zero hj h0]
      · rw [e, hPout a q (hn a.2)]
    rw [hpa a q hqa, hpa b q' hqb]
    exact hglue a b hab q q' hqa hqb he i
  exact ⟨p, hcompat, hpj, hpout⟩

/-- **Pushes at all faces.** -/
theorem exists_facePushes {x : Fin T.card × Fin 4 → ℝ × ℝ} (hx : ∀ a, x a ∈ faceRegion a.2)
    (hpair : ∀ a b, T.mate a = some b → x a = x b) {K : Fin T.card → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ t, IsCompact (K t)) (hKo : ∀ t, K t ⊆ openTetrahedron)
    {Z : Fin T.card × Fin 4 → Set (ℝ × ℝ × ℝ)} (hZ : ∀ a, IsCompact (Z a))
    (hZq : ∀ a, Z a ⊆ quarterRegion a.2 ∩ closedTetrahedron)
    (hZx : ∀ a, ∀ q ∈ Z a, bary q a.2 = 0 → q = faceDiffeo a.2 ((x a).1, (x a).2, 0)) :
    ∃ (p : Fin T.card →
        (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (φ : Fin T.card × Fin 4 → ℝ → ℝ),
      IsCompatible (T := T) (fun t => (p t).symm.toHomeomorph) ∧ (∀ t, ∀ q ∈ K t, p t q = q) ∧
      (∀ a, x a = 0 → ∀ q, bary q a.2 = 0 → p a.1 q = q) ∧
      ∀ a, ContDiff ℝ ∞ (φ a) ∧ (∀ᶠ s in 𝓝 0, φ a s = 1) ∧
        ∀ q ∈ Z a, p a.1 q ∈ quarterRegion a.2 ∧
          (∀ᶠ y in 𝓝 q, p a.1 y =
            y - φ a (bary y a.2) • faceVector a.2 ((x a).1, (x a).2, 0)) ∧
          ((∀ᶠ y in 𝓝 q, p a.1 y = y) ∨ ∀ q' ∈ K a.1, bary q a.2 < bary q' a.2) := by
  classical
  -- tubes around the segments
  have hseg : ∀ x₀ : ℝ × ℝ, IsCompact (segment ℝ x₀ 0) := fun x₀ => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨r, hr, hrpos⟩ : ∃ r : ℝ,
      (∀ a, cthickening r (segment ℝ (x a) 0) ⊆ faceRegion a.2) ∧ 0 < r := by
    refine ((eventually_all.2 fun a => ?_).and self_mem_nhdsWithin :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), _ ∧ 0 < r).exists
    obtain ⟨e, he, hsub⟩ := (hseg (x a)).exists_cthickening_subset_open (isOpen_faceRegion a.2)
      ((convex_faceRegion a.2).segment_subset (hx a) (zero_mem_faceRegion a.2))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with r hr
    exact (cthickening_mono (le_of_lt (α := ℝ) hr) _).trans hsub
  have hmem : ∀ x₀ y : ℝ × ℝ, y ∈ segment ℝ x₀ 0 → y ∈ thickening r (segment ℝ x₀ 0) :=
    fun x₀ y hy => self_subset_thickening hrpos _ hy
  choose ρ hρ gg hgg using fun x₀ : ℝ × ℝ =>
    exists_push (O := thickening r (segment ℝ x₀ 0)) isOpen_thickening
      ((convex_segment x₀ 0).thickening r) (hmem x₀ 0 (right_mem_segment ℝ x₀ 0))
      (hmem x₀ x₀ (left_mem_segment ℝ x₀ 0))
  -- the thickness of the layers
  let Λ : Fin T.card × Fin 4 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun a q => (faceDiffeo a.2).symm q
  have hdepth : ∀ (a : Fin T.card × Fin 4) q, (Λ a q).2.2 = 4 * bary q a.2 := fun a q => rfl
  have hb4 : ∀ a : Fin T.card × Fin 4, Continuous fun q => 4 * bary q a.2 := fun a =>
    continuous_const.mul ((continuous_apply a.2).comp continuous_bary)
  have hdist : ∀ a, Continuous fun q => ‖((Λ a q).1, (Λ a q).2.1) - x a‖ := fun a => by
    have h1 : Continuous (Λ a) := (faceDiffeo a.2).symm.continuous
    exact ((h1.fst.prodMk h1.snd.fst).sub continuous_const).norm
  obtain ⟨δ, ⟨⟨htube, hKδ⟩, hZδ⟩, hδ⟩ : ∃ δ : ℝ, (((∀ a, ∀ z : ℝ × ℝ × ℝ,
      (z.1, z.2.1) ∈ cthickening r (segment ℝ (x a) 0) → |z.2.2| ≤ δ →
        faceDiffeo a.2 z ∈ quarterRegion a.2) ∧
      ∀ a : Fin T.card × Fin 4, ∀ q ∈ K a.1, δ < 4 * bary q a.2) ∧
      ∀ a, ∀ q ∈ Z a, ρ (x a) ≤ ‖((Λ a q).1, (Λ a q).2.1) - x a‖ → δ < 4 * bary q a.2) ∧
      0 < δ := by
    refine ((((eventually_all.2 fun a => ?_).and (eventually_all.2 fun a => ?_)).and
      (eventually_all.2 fun a => ?_)).and self_mem_nhdsWithin :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), _ ∧ 0 < δ).exists
    · have hopen : IsOpen ((fun z : (ℝ × ℝ) × ℝ => faceDiffeo a.2 (z.1.1, z.1.2, z.2)) ⁻¹'
          quarterRegion a.2) :=
        (isOpen_quarterRegion a.2).preimage ((faceDiffeo a.2).continuous.comp (by fun_prop))
      obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
        ((hseg (x a)).cthickening (r := r)) isCompact_singleton hopen
        (show cthickening r (segment ℝ (x a) 0) ×ˢ {(0 : ℝ)} ⊆ _ from fun z hz => by
          obtain ⟨h1, h2⟩ := hz
          obtain ⟨z1, z2⟩ := z
          obtain rfl : z2 = 0 := h2
          exact hr a h1)
      obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hV0 rfl))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with δ hδ z hz hzs
      have hb' : z.2.2 ∈ ball (0 : ℝ) e := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        exact lt_of_le_of_lt hzs hδ
      have hin : ((z.1, z.2.1), z.2.2) ∈ U ×ˢ V := mk_mem_prod (hU hz) (hball hb')
      have := hUV hin
      simp only [mem_preimage, Prod.mk.eta] at this
      exact this
    · exact eventually_lt_of_pos (f := fun q => 4 * bary q a.2) (hK a.1) (hb4 a).continuousOn
        fun q hq => mul_pos (by norm_num) (hKo a.1 hq a.2)
    · have hAc : IsCompact (Z a ∩ (fun q => ‖((Λ a q).1, (Λ a q).2.1) - x a‖) ⁻¹' Ici (ρ (x a))) :=
        (hZ a).inter_right (isClosed_Ici.preimage (hdist a))
      have hpos : ∀ q ∈ Z a ∩ (fun q => ‖((Λ a q).1, (Λ a q).2.1) - x a‖) ⁻¹' Ici (ρ (x a)),
          0 < 4 * bary q a.2 := by
        intro q hq
        refine mul_pos (by norm_num : (0 : ℝ) < 4) (lt_of_le_of_ne ((hZq a hq.1).2.1 a.2) ?_)
        intro h0
        have e : ρ (x a) ≤ ‖((Λ a q).1, (Λ a q).2.1) - x a‖ := hq.2
        have hΛx : Λ a q = ((x a).1, (x a).2, 0) := by
          rw [hZx a q hq.1 h0.symm]
          exact (faceDiffeo a.2).symm_apply_apply _
        rw [hΛx] at e
        simp only [Prod.mk.eta, sub_self, norm_zero] at e
        exact absurd e (not_le.2 (hρ (x a)))
      filter_upwards [eventually_lt_of_pos hAc (hb4 a).continuousOn hpos] with δ h q hq hq'
      exact h q ⟨hq, hq'⟩
  -- one push
  choose σ hσ using fun x₀ => hgg x₀ δ hδ
  let g : ℝ × ℝ → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    fun x₀ => gg x₀ δ hδ
  let P : Fin T.card × Fin 4 →
      (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    fun a => ((faceDiffeo a.2).symm.trans (g (x a))).trans (faceDiffeo a.2)
  have hP : ∀ a q, P a q = faceDiffeo a.2 (g (x a) (Λ a q)) := fun a q => rfl
  have hPb : ∀ a q, bary (P a q) a.2 = bary q a.2 := fun a q => by
    rw [hP, bary_faceDiffeo_self, (hσ (x a)).2.2.2.2.2.1, hdepth]
    ring
  have hPout : ∀ a q, q ∉ quarterRegion a.2 → P a q = q := fun a q hq => by
    rw [hP, (hσ (x a)).2.2.2.2.2.2.1 _ ?_]
    · exact (faceDiffeo a.2).apply_symm_apply q
    by_contra h
    rw [not_or, not_not, not_le] at h
    exact hq ((faceDiffeo a.2).apply_symm_apply q ▸
      htube a _ (thickening_subset_cthickening _ _ h.1) h.2.le)
  have hPmem : ∀ a q, q ∈ quarterRegion a.2 → P a q ∈ quarterRegion a.2 := fun a q hq => by
    by_contra h
    have e : P a q = q := (P a).injective (hPout a _ h)
    rw [e] at h
    exact h hq
  obtain ⟨p, hcompat, hpj, hpout⟩ := exists_compatible_of_quarterMoves (T := T) (P := P) hPb hPout
    hPmem fun a b hab q q' hqa hqb he i => by
      have hΛ : Λ a q = Λ b q' := by
        show (bary q (a.2.succAbove 0) + bary q a.2 / 3 - 1 / 3,
          bary q (a.2.succAbove 1) + bary q a.2 / 3 - 1 / 3, 4 * bary q a.2) = _
        rw [he 0, he 1, hqa, ← hqb]
        rfl
      rw [hP, hP, bary_faceDiffeo_succAbove, bary_faceDiffeo_succAbove, hΛ, hpair a b hab]
  refine ⟨p, fun a s => σ (x a) (4 * s), hcompat.symm, fun t q hq => ?_, fun a h₀ q hq => ?_,
    fun a => ?_⟩
  · by_cases h : ∃ j, q ∈ quarterRegion j
    · obtain ⟨j, hj⟩ := h
      rw [hpj t j q hj, hP, (hσ (x (t, j))).2.2.2.2.2.2.1 _ (Or.inr ?_)]
      · exact (faceDiffeo j).apply_symm_apply q
      rw [hdepth (t, j) q]
      exact (hKδ (t, j) q hq).le.trans (le_abs_self _)
    · exact hpout t q (not_exists.1 h)
  · have hid : P a q = q := by
      rw [hP, (hσ (x a)).2.2.2.2.1 h₀]
      exact (faceDiffeo a.2).apply_symm_apply q
    by_cases h : ∃ j, q ∈ quarterRegion j
    · obtain ⟨j, hj⟩ := h
      rw [hpj a.1 j q hj, ← eq_of_bary_eq_zero hj hq]
      exact hid
    · exact hpout a.1 q (not_exists.1 h)
  obtain ⟨hs, -, hs1, hs0, -, -, hsout, hsform⟩ := hσ (x a)
  have h4 : Continuous fun s : ℝ => 4 * s := by fun_prop
  refine ⟨hs.comp (by fun_prop), (h4.tendsto' 0 0 (mul_zero 4)).eventually hs1, fun q hq => ?_⟩
  have hqQ := (hZq a hq).1
  refine ⟨(hpj a.1 a.2 q hqQ).symm ▸ hPmem a q hqQ, ?_⟩
  have hev : ∀ᶠ y in 𝓝 q, y ∈ quarterRegion a.2 := (isOpen_quarterRegion a.2).mem_nhds hqQ
  have hbc := hb4 a
  by_cases hlow : δ < 4 * bary q a.2
  · have hid : ∀ᶠ y in 𝓝 q, p a.1 y = y ∧ σ (x a) (4 * bary y a.2) = 0 := by
      filter_upwards [hev, hbc.continuousAt.eventually (Ioi_mem_nhds hlow)] with y hy hy'
      have hy'' : δ ≤ |4 * bary y a.2| := (le_of_lt (α := ℝ) hy').trans (le_abs_self _)
      refine ⟨?_, hs0 _ hy''⟩
      rw [hpj a.1 a.2 y hy, hP, hsout _ (Or.inr (by rwa [hdepth]))]
      exact (faceDiffeo a.2).apply_symm_apply y
    exact ⟨hid.mono fun y hy => by simp [hy.1, hy.2],
      Or.inl (hid.mono fun y hy => hy.1)⟩
  · have hnear : ‖((Λ a q).1, (Λ a q).2.1) - x a‖ < ρ (x a) :=
      not_le.1 fun h => hlow (hZδ a q hq h)
    refine ⟨?_, Or.inr fun q' hq' => ?_⟩
    · filter_upwards [hev, (hdist a).continuousAt.eventually (Iio_mem_nhds hnear)] with y hy hy'
      show _ = y - σ (x a) (4 * bary y a.2) • _
      rw [hpj a.1 a.2 y hy, hP, hsform _ hy', faceDiffeo_eq_add, ← map_smul]
      conv_rhs =>
        arg 1
        rw [← (faceDiffeo a.2).apply_symm_apply y, faceDiffeo_eq_add]
      rw [add_sub_assoc, ← map_sub, hdepth]
      refine congrArg _ (congrArg _ ?_)
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Λ]
      exact hdepth a y
    · nlinarith [hKδ a q' hq']

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
