/-
The numbers of a marked link in normal position are determined by the link.
-/
import Canon.Export.Skein.NormalLink
import Canon.Lemmas.Skein.BandSystemPieces
import Canon.Lemmas.Skein.MiddleCurveHomotopy
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The numbers of a marked link in normal position

A marked link in normal position meets the edge `e` of an ideal triangulation in `n e` points.
The numbers `n e` do not depend on the parametrisation of the bands: two parametrisations have
the same bands, the middle curves of one band are homotopic, and each of them meets the edge in
the least number of parameters.

## Main result

* `Export.IsNormalLink.unique`: the link determines the numbers.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {B : Set S}
  {p q p' q' : ℕ} {c : Fin p → ℝ × ℝ → S × ℝ} {a : Fin q → ℝ × ℝ → S × ℝ} {σ : Fin q → ℝ × ℝ}
  {c' : Fin p' → ℝ × ℝ → S × ℝ} {a' : Fin q' → ℝ × ℝ → S × ℝ} {σ' : Fin q' → ℝ × ℝ}

/-- The parameters of a middle curve, one period for a closed curve, at which it lies in `A`. -/
def curveHits (x : Fin p ⊕ Fin q) (γ : ℝ → S) (A : Set S) : Set ℝ :=
  {t | t ∈ linkCurveDomain x ∧ (x.isLeft → t < 1 ∧ 0 ≤ t) ∧ γ t ∈ A}

/-- A middle curve that meets the set `A` in the least number of parameters meets it at most as
often as the middle curve of the same band in another parametrisation. -/
theorem encard_curveHits_le [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    (hP : Skein.IsMarkedLinkParam (𝓡∂ 2) B c a) (hP' : Skein.IsMarkedLinkParam (𝓡∂ 2) B c' a')
    (hσ : ∀ j, |(σ j).1| ≤ 1 ∧ |(σ j).2| ≤ 1 ∧ (a j (0, (σ j).1)).1 ∈ B ∧
      (a j (1, (σ j).2)).1 ∈ B)
    (hσ' : ∀ j, |(σ' j).1| ≤ 1 ∧ |(σ' j).2| ≤ 1 ∧ (a' j (0, (σ' j).1)).1 ∈ B ∧
      (a' j (1, (σ' j).2)).1 ∈ B)
    {x : Fin p ⊕ Fin q} {x' : Fin p' ⊕ Fin q'}
    (hx : Skein.systemPiece c a x = Skein.systemPiece c' a' x') (hr : x'.isRight = x.isRight)
    {A : Set S}
    (hmin : ∀ G : ℝ × ℝ → S, ContinuousOn G (Icc 0 1 ×ˢ linkCurveDomain x) →
      (∀ t ∈ linkCurveDomain x, G (0, t) = linkCurve c a σ x t) →
      (∀ u ∈ Icc (0 : ℝ) 1, (x.isLeft → ∀ t, G (u, t + 1) = G (u, t)) ∧
        (x.isRight → G (u, 0) = G (0, 0) ∧ G (u, 1) = G (0, 1))) →
      (curveHits x (linkCurve c a σ x) A).encard ≤ (curveHits x (fun t => G (1, t)) A).encard) :
    (curveHits x (linkCurve c a σ x) A).encard ≤
      (curveHits x' (linkCurve c' a' σ' x') A).encard := by
  cases x with
  | inl i =>
    cases x' with
    | inr j' => simp at hr
    | inl i' =>
      obtain ⟨κ, G, hκ, hG, hG0, hG1, hper⟩ := hP.1.1.exists_middle_homotopy hP'.1.1 hx
      refine (hmin (fun z => (G z).1) (continuous_fst.comp hG).continuousOn
        (fun t _ => congrArg Prod.fst (hG0 t)) fun u _ =>
          ⟨fun _ t => congrArg Prod.fst (hper u t), fun h => by simp at h⟩).trans ?_
      refine Set.encard_le_encard_of_injOn (f := fun t => Int.fract (κ * t)) ?_ ?_
      · rintro t ⟨-, -, ht⟩
        refine ⟨mem_univ _, fun _ => ⟨Int.fract_lt_one _, Int.fract_nonneg _⟩, ?_⟩
        have h1 := hP'.1.1.apply_add_int i' (Int.fract (κ * t)) 0 ⌊κ * t⌋
        rw [Int.fract_add_floor] at h1
        change (c' i' (Int.fract (κ * t), 0)).1 ∈ A
        simpa only [hG1, h1] using ht
      · rintro t ⟨-, ht, -⟩ s ⟨-, hs, -⟩ hts
        obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hts
        have ht' := ht rfl
        have hs' := hs rfl
        have hz0 : z = 0 := by
          have h1 : (z : ℝ) < 1 ∧ (-1 : ℝ) < z := by
            rcases hκ with rfl | rfl <;> constructor <;> linarith [ht'.1, ht'.2, hs'.1, hs'.2]
          have h2 : z < 1 ∧ -1 < z := by exact_mod_cast h1
          omega
        rw [hz0, Int.cast_zero, ← mul_sub] at hz
        rcases hκ with rfl | rfl <;> linarith
  | inr j =>
    cases x' with
    | inl i' => simp at hr
    | inr j' =>
      -- the marked points of the two ends correspond
      have hmem : ∀ (τ : ℝ × ℝ), |τ.1| ≤ 1 → |τ.2| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          (t, (1 - t) * τ.1 + t * τ.2) ∈ Skein.bandRect := by
        intro τ h1 h2 t ht
        refine ⟨ht, abs_le.1 ?_⟩
        calc |(1 - t) * τ.1 + t * τ.2| ≤ |(1 - t) * τ.1| + |t * τ.2| := abs_add_le _ _
          _ = (1 - t) * |τ.1| + t * |τ.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * 1 + t * 1 := by gcongr <;> linarith [ht.1, ht.2]
          _ = 1 := by ring
      have hl0 : ∀ τ : ℝ × ℝ, ((0 : ℝ), (1 - 0) * τ.1 + 0 * τ.2) = (0, τ.1) := fun τ => by simp
      have hl1 : ∀ τ : ℝ × ℝ, ((1 : ℝ), (1 - 1) * τ.1 + 1 * τ.2) = (1, τ.2) := fun τ => by simp
      have hend : ∀ r ∈ Skein.bandRect, (r.1 = 0 ∨ r.1 = 1) → (a j r).1 ∈ B →
          a j r = a' j' (0, (σ' j').1) ∨ a j r = a' j' (1, (σ' j').2) := by
        intro r hr hr1 hrB
        obtain ⟨r', hr', he⟩ : a j r ∈ a' j' '' Skein.bandRect :=
          hx.subset (mem_image_of_mem (a j) hr)
        have hb := (hP.1.2.2.2.2.1 j r hr).2 hr1
        rw [← he] at hb hrB ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hσ' j'
        rcases (hP'.1.2.2.2.2.1 j' r' hr').1 hb with h0 | h0
        · refine Or.inl (congrArg _ ((hP'.2.2.1 j' 0 (by simp)).unique ⟨hr', h0, hrB⟩
            ⟨hl0 (σ' j') ▸ hmem _ h1 h2 0 (by simp), rfl, h3⟩))
        · refine Or.inr (congrArg _ ((hP'.2.2.1 j' 1 (by simp)).unique ⟨hr', h0, hrB⟩
            ⟨hl1 (σ' j') ▸ hmem _ h1 h2 1 (by simp), rfl, h4⟩))
      obtain ⟨h1, h2, h3, h4⟩ := hσ j
      obtain ⟨h1', h2', -, -⟩ := hσ' j'
      have e0 := hend _ (hl0 (σ j) ▸ hmem _ h1 h2 0 (by simp)) (Or.inl rfl) h3
      have e1 := hend _ (hl1 (σ j) ▸ hmem _ h1 h2 1 (by simp)) (Or.inr rfl) h4
      have hne : a j (0, (σ j).1) ≠ a j (1, (σ j).2) := fun h => by
        have h5 := (hP.1.2.2.2.1 j j _ (hl0 (σ j) ▸ hmem _ h1 h2 0 (by simp)) _
          (hl1 (σ j) ▸ hmem _ h1 h2 1 (by simp)) h).2
        exact zero_ne_one (congrArg Prod.fst h5)
      have key : ∀ ρ : ℝ → ℝ, Continuous ρ → MapsTo ρ (Icc 0 1) (Icc 0 1) → Function.Injective ρ →
          a j (0, (σ j).1) = a' j' (ρ 0, (1 - ρ 0) * (σ' j').1 + ρ 0 * (σ' j').2) →
          a j (1, (σ j).2) = a' j' (ρ 1, (1 - ρ 1) * (σ' j').1 + ρ 1 * (σ' j').2) →
          (curveHits (p := p) (.inr j) (linkCurve c a σ (.inr j)) A).encard ≤
            (curveHits (p := p') (.inr j') (linkCurve c' a' σ' (.inr j')) A).encard := by
        intro ρ hρ hρm hρi k0 k1
        obtain ⟨G, hG, hG0, hG1, hGe⟩ := Skein.exists_rectangle_homotopy
          (ℓ := fun t => (t, (1 - t) * (σ j).1 + t * (σ j).2))
          (ℓ' := fun t => (ρ t, (1 - ρ t) * (σ' j').1 + ρ t * (σ' j').2))
          (hP.1.2.1 j).continuousOn (hP'.1.2.1 j').continuousOn
          (fun r hr r' hr' h => (hP'.1.2.2.2.1 j' j' r hr r' hr' h).2) hx.subset (by fun_prop)
          (by fun_prop) (fun t ht => hmem _ h1 h2 t ht) (fun t ht => hmem _ h1' h2' _ (hρm ht))
          (by rw [hl0]; exact k0) (by rw [hl1]; exact k1)
        have hG0' := hGe 0 (by simp)
        refine (hmin (fun z => (G z).1) (continuous_fst.comp_continuousOn hG)
          (fun t ht => congrArg Prod.fst (hG0 t ht)) fun u hu =>
            ⟨fun h => by simp at h, fun _ => ⟨congrArg Prod.fst ((hGe u hu).1.trans hG0'.1.symm),
              congrArg Prod.fst ((hGe u hu).2.trans hG0'.2.symm)⟩⟩).trans ?_
        refine Set.encard_le_encard_of_injOn (f := ρ) ?_ hρi.injOn
        rintro t ⟨ht, -, htA⟩
        refine ⟨hρm ht, fun h => by simp at h, ?_⟩
        change (a' j' (ρ t, (1 - ρ t) * (σ' j').1 + ρ t * (σ' j').2)).1 ∈ A
        simpa only [hG1 t ht] using htA
      rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
      · exact absurd (e0.trans e1.symm) hne
      · exact key id continuous_id (mapsTo_id _) Function.injective_id (by simpa using e0)
          (by simpa using e1)
      · exact key (fun t => 1 - t) (by fun_prop)
          (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun s t h => by simpa using h)
          (by simpa using e0) (by simpa using e1)
      · exact absurd (e0.trans e1.symm) hne

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The number of all parameters is the sum over the middle curves. -/
theorem encard_hits_eq (A : Set S) :
    {z : (Fin p ⊕ Fin q) × ℝ | z.2 ∈ linkCurveDomain z.1 ∧ (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧
      linkCurve c a σ z.1 z.2 ∈ A}.encard =
      ∑ᶠ x, (curveHits x (linkCurve c a σ x) A).encard := by
  have h : {z : (Fin p ⊕ Fin q) × ℝ | z.2 ∈ linkCurveDomain z.1 ∧
      (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧ linkCurve c a σ z.1 z.2 ∈ A} =
      ⋃ x, Prod.mk x '' curveHits x (linkCurve c a σ x) A := by
    refine Subset.antisymm (fun z hz => mem_iUnion.2 ⟨z.1, z.2, hz, rfl⟩)
      (iUnion_subset fun x => ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  rw [h, Set.encard_iUnion_of_finite fun x y hxy => ?_]
  · exact finsum_congr fun x => (Prod.mk_right_injective x).encard_image _
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ⟨s, -, hs⟩
    exact hxy (congrArg Prod.fst hs).symm

/-- A marked link in normal position with respect to an ideal triangulation determines the
numbers of points in which it meets the edges. -/
theorem IsNormalLink.unique [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}
    {Δ : Surface.IdealTriangulation S F E} {L : Skein.MarkedLink (𝓡∂ 2) B} {n n' : E → ℕ}
    (h : IsNormalLink Δ L n) (h' : IsNormalLink Δ L n') : n = n' := by
  obtain ⟨p, q, c, a, σ, hP, hL, -, -, hσ, -, -, -, -, hmin, hn⟩ := h
  obtain ⟨p', q', c', a', σ', hP', hL', -, -, hσ', -, -, -, -, hmin', hn'⟩ := h'
  obtain ⟨e, he⟩ := hP.1.exists_equiv_piece hP'.1 (hL.symm.trans hL')
  funext y
  have h1 : (n y : ℕ∞) = n' y := by
    rw [hn y, hn' y, encard_hits_eq, encard_hits_eq, ← finsum_comp_equiv e]
    exact finsum_congr fun x => le_antisymm
      (encard_curveHits_le hP hP' hσ hσ' (he x).1 (he x).2 fun G h1 h2 h3 => hmin x G h1 h2 h3 y)
      (encard_curveHits_le hP' hP hσ' hσ (he x).1.symm (he x).2.symm
        fun G h1 h2 h3 => hmin' (e x) G h1 h2 h3 y)
  exact_mod_cast h1

end Export
