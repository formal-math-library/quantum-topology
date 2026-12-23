/-
Three manifolds with a common boundary, glued in pairs.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.SeamCollars
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Three manifolds with a common boundary

Let `U`, `V` and `F` be manifolds whose boundary is, with collars, the same closed manifold `Y`,
and let `PA = U ∪ F`, `PB = F ∪ V` and `P = U ∪ V` be glued along `Y`.  These are the three
boundaries in a composition of bounding manifolds: `PA` and `PB` bound the pieces, which are
glued along `F`, and `P` bounds the result.  This file provides the maps `PA → P` and `PB → P`
off `F` and the two-sided collars of `Y` in the three of them.

## Main results

* `BordismPresentation.Signature.exists_side_map`: the map off `F`.
* `BordismPresentation.Signature.isLocalDiffeomorph_seamBicollar`,
  `BordismPresentation.Signature.isOpenEmbedding_seamBicollar_of_isSeamGluing`: the two-sided
  collar of a seam with full collars.
* `BordismPresentation.Signature.seamBicollar_mem_range_right_iff`: its half in the second piece.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB Manifold

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Side

variable {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oU : Manifold.Orientation I U} {oPA : Manifold.Orientation I PA}
  {oP : Manifold.Orientation I P}

/-- A manifold `PA` covered by `U` and a set `R`, and a map `u` of `U` into `P`: off `R`
the map `u` transfers to an injective orientation-preserving local diffeomorphism `PA → P`. -/
theorem exists_side_map {S : Set U} {R : Set PA} {uA : U → PA} {u : U → P}
    (hcov : range uA ∪ R = univ) (hS : ∀ w, uA w ∈ R ↔ w ∈ S) (hi : Injective uA)
    (hui : Injective u)
    (hA : ∀ w, w ∉ S → IsLocalDiffeomorphAt I I ∞ uA w ∧ oU.PreservesAt oPA uA w)
    (hu : ∀ w, w ∉ S → IsLocalDiffeomorphAt I I ∞ u w ∧ oU.PreservesAt oP u w)
    (hne : Nonempty PA → Nonempty P) :
    ∃ jA : PA → P, (∀ w, jA (uA w) = u w) ∧
      (∀ x, x ∉ R → IsLocalDiffeomorphAt I I ∞ jA x ∧ oPA.PreservesAt oP jA x) ∧
      InjOn jA Rᶜ ∧ jA '' Rᶜ = u '' Sᶜ := by
  classical
  let jA : PA → P := fun x => if h : x ∈ range uA then u h.choose else (hne ⟨x⟩).some
  have hj : ∀ w, jA (uA w) = u w := fun w => by
    have hw : uA w ∈ range uA := mem_range_self w
    simp only [jA, dif_pos hw]
    exact congrArg u (hi hw.choose_spec)
  have hlift : ∀ x, x ∉ R → ∃ w, w ∉ S ∧ uA w = x := fun x hx => by
    obtain ⟨w, rfl⟩ := (hcov.symm ▸ mem_univ x : x ∈ range uA ∪ R).resolve_right hx
    exact ⟨w, mt (hS w).2 hx, rfl⟩
  refine ⟨jA, hj, fun x hx => ?_, fun x hx x' hx' hxx' => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hlift x hx
    have he : jA ∘ uA = u := funext hj
    have hl : IsLocalDiffeomorphAt I I ∞ jA (uA w) :=
      isLocalDiffeomorphAt_of_comp_right (hA w hw).1 (by rw [he]; exact (hu w hw).1)
    exact ⟨hl, (hA w hw).2.of_comp_right (by rw [he]; exact (hu w hw).2)
      (hl.mdifferentiableAt (by simp)) ((hA w hw).1.mdifferentiableAt (by simp))⟩
  · obtain ⟨w, -, rfl⟩ := hlift x hx
    obtain ⟨w', -, rfl⟩ := hlift x' hx'
    rw [hj, hj] at hxx'
    rw [hui hxx']
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hlift x hx
      exact ⟨w, hw, (hj w).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨uA w, mt (hS w).1 hw, hj w⟩

end Side

section Bicollar

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {oX : Manifold.Orientation I X} {u : U → X} {v : V → X}

omit [TopologicalSpace Y] in
/-- A collar point at positive height is off the face. -/
theorem notMem_face_of_pos {W : Type*} {c : EuclideanHalfSpace 1 × Y → W} (hc : Injective c)
    {t : ℝ} (ht : 0 < t) (y : Y) : c (halfLineMk t, y) ∉ c '' {p | p.1.1 0 = 0} := by
  rintro ⟨q, hq, hqe⟩
  obtain rfl := hc hqe
  exact ht.ne' ((halfLineCoord_mk_of_nonneg ht.le).symm.trans hq)

/-- At a non-negative height the two-sided collar of a gluing is the second collar. -/
theorem seamBicollar_of_nonneg (h : IsSeamGluing I J cU cV oU oV oX u v) {s : ℝ} (hs : 0 ≤ s)
    (y : Y) : seamBicollar cU cV u v (s, y) = v (cV (halfLineMk s, y)) := by
  have := h.seamBicollar_coord (halfLineMk s, y)
  rwa [halfLineCoord_mk_of_nonneg hs] at this

omit [TopologicalSpace Y] in
/-- At a non-positive height the two-sided collar of a gluing is the first collar. -/
theorem seamBicollar_of_nonpos_left {U' V' X' : Type*} (cU : EuclideanHalfSpace 1 × Y → U')
    (cV : EuclideanHalfSpace 1 × Y → V') (u : U' → X') (v : V' → X') {s : ℝ} (hs : s ≤ 0)
    (y : Y) : seamBicollar cU cV u v (s, y) = u (cU (halfLineMk (-s), y)) :=
  if_pos hs

/-- The two-sided collar of a seam made of full collars is a local diffeomorphism everywhere. -/
theorem isLocalDiffeomorph_seamBicollar (h : IsSeamGluing I J cU cV oU oV oX u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar cU cV u v) := by
  rintro ⟨s, y⟩
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 := isLocalDiffeomorphAt_prod_halfLineMk_sub (J := J) (a := 0) (p := (s, y)) hs
    have hpos : 0 < 0 - s := by linarith
    have h2 := (h.2.2.2.1 _ (notMem_face_of_pos hUi hpos y)).1
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h1.comp _ _ (g := cU) (hU _)).comp _ _ (g := u) h2) ?_
    filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
      (show ((s, y) : ℝ × Y) ∈ Iio 0 ×ˢ univ from ⟨hs, mem_univ y⟩)] with q hq
    show u (cU (halfLineMk (0 - q.1), q.2)) = seamBicollar cU cV u v q
    rw [zero_sub, seamBicollar_of_nonpos_left cU cV u v (le_of_lt hq.1)]
  · exact h.2.2.2.2.2.1 y
  · have h1 := isLocalDiffeomorphAt_prod_halfLineMk_add (J := J) (a := 0) (p := (s, y))
      (by simpa using hs)
    have hpos : 0 < 0 + s := by linarith
    have h2 := (h.2.2.2.2.1 _ (notMem_face_of_pos hVi hpos y)).1
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h1.comp _ _ (g := cV) (hV _)).comp _ _ (g := v) h2) ?_
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show ((s, y) : ℝ × Y) ∈ Ioi 0 ×ˢ univ from ⟨hs, mem_univ y⟩)] with q hq
    show v (cV (halfLineMk (0 + q.1), q.2)) = seamBicollar cU cV u v q
    rw [zero_add, seamBicollar_of_nonneg h (le_of_lt hq.1)]

/-- The two-sided collar lies in the second piece exactly at the non-negative heights. -/
theorem seamBicollar_mem_range_right_iff (h : IsSeamGluing I J cU cV oU oV oX u v)
    (hUi : Injective cU) (s : ℝ) (y : Y) :
    seamBicollar cU cV u v (s, y) ∈ range v ↔ 0 ≤ s := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun hs => ⟨_, (seamBicollar_of_nonneg h hs y).symm⟩⟩
  by_contra hs
  rw [seamBicollar_of_nonpos_left cU cV u v (not_le.1 hs).le] at hw
  obtain ⟨y', hy', -⟩ := (h.2.2.1.2 _ _).1 hw.symm
  exact notMem_face_of_pos hUi (neg_pos.2 (not_le.1 hs)) y
    ⟨(halfLineMk 0, y'), halfLineCoord_mk_of_nonneg le_rfl, hy'.symm⟩

/-- The two-sided collar of a seam made of full collars is injective. -/
theorem injective_seamBicollar (h : IsSeamGluing I J cU cV oU oV oX u v) (hUi : Injective cU)
    (hVi : Injective cV) : Injective (seamBicollar cU cV u v) := by
  rintro ⟨s, y⟩ ⟨s', y'⟩ he
  have hiff : (0 ≤ s) ↔ (0 ≤ s') := by
    rw [← seamBicollar_mem_range_right_iff h hUi s y, he,
      seamBicollar_mem_range_right_iff h hUi s' y']
  by_cases hs : 0 ≤ s
  · rw [seamBicollar_of_nonneg h hs, seamBicollar_of_nonneg h (hiff.1 hs)] at he
    have he' := hVi (h.2.1.2 he)
    refine Prod.ext ?_ (Prod.mk.inj he').2
    rw [← halfLineCoord_mk_of_nonneg hs, (Prod.mk.inj he').1,
      halfLineCoord_mk_of_nonneg (hiff.1 hs)]
  · have hs0 : 0 ≤ -s := by linarith [not_le.1 hs]
    have hs0' : 0 ≤ -s' := by linarith [not_le.1 (mt hiff.2 hs)]
    rw [seamBicollar_of_nonpos_left cU cV u v (by linarith),
      seamBicollar_of_nonpos_left cU cV u v (by linarith)] at he
    have he' := hUi (h.2.1.1 he)
    refine Prod.ext ?_ (Prod.mk.inj he').2
    have := congrArg halfLineCoord (Prod.mk.inj he').1
    rw [halfLineCoord_mk_of_nonneg hs0, halfLineCoord_mk_of_nonneg hs0'] at this
    exact neg_injective this

/-- The two-sided collar of a seam made of full collars is an open embedding. -/
theorem isOpenEmbedding_seamBicollar_of_isSeamGluing (h : IsSeamGluing I J cU cV oU oV oX u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV) :
    Topology.IsOpenEmbedding (seamBicollar cU cV u v) :=
  (isLocalDiffeomorph_seamBicollar h hU hUi hV hVi).isLocalHomeomorph.isOpenEmbedding_of_injective
    (injective_seamBicollar h hUi hVi)

end Bicollar

end BordismPresentation.Signature
