/-
The disjoint union of two vertical gluings of bordisms between bordisms is a vertical gluing.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Disjoint unions of vertical gluings

The disjoint union of bordisms between bordisms interchanges with the vertical gluing: if `X` is
a vertical gluing of `W₁` and `W₂`, and `X'` is a vertical gluing of `W₁'` and `W₂'`, for the
same identification `k₁`, `k₂` of two stacked segments with one, then `X ⊔ X'` is a vertical
gluing of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`, by the disjoint unions of the maps.

## Main results

* `Unoriented.BordismB.cylinderSumDiffeomorph_cylinderMap`: the map `(u, x) ↦ (k u, x)` of the
  cylinder over a disjoint union is the disjoint union of the maps of the two cylinders.
* `Unoriented.BordismB.isGluing_cylinderMap_sum`: a pair `k₁`, `k₂` which presents the cylinders
  over `M` and over `M'` as gluings of two copies of themselves does so for the cylinder over
  `M ⊔ M'`.
* `Unoriented.BordismB.TwoBordism.IsVGluing.sum`: the disjoint union of two vertical gluings is
  a vertical gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m}

/-- The map `(u, x) ↦ (k u, x)` of the cylinder, at the point with coordinates `q`. -/
theorem cylinderMap_symm_apply (A : ClosedManifold m) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (q : Icc (0 : ℝ) 1 × A.carrier) :
    cylinderMap A k ((cylinderDiffeomorph A).symm q) = (cylinderDiffeomorph A).symm (k q.1, q.2) := by
  unfold cylinderMap
  rw [Diffeomorph.apply_symm_apply]

/-- The map `(u, x) ↦ (k u, x)` of the cylinder over a disjoint union `M ⊔ M'`, read in the
disjoint union of the cylinders over `M` and `M'`, is the disjoint union of the maps
`(u, x) ↦ (k u, x)` of the two cylinders. -/
theorem cylinderSumDiffeomorph_cylinderMap (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (c : (cylinder (M.sum M')).carrier) :
    cylinderSumDiffeomorph M M' (cylinderMap (M.sum M') k c) =
      Sum.map (cylinderMap M k) (cylinderMap M' k) (cylinderSumDiffeomorph M M' c) := by
  suffices h : ∀ q : Icc (0 : ℝ) 1 × (M.sum M').carrier,
      cylinderSumDiffeomorph M M' (cylinderMap (M.sum M') k
          ((cylinderDiffeomorph (M.sum M')).symm q)) =
        Sum.map (cylinderMap M k) (cylinderMap M' k)
          (cylinderSumDiffeomorph M M' ((cylinderDiffeomorph (M.sum M')).symm q)) by
    have h' := h ((cylinderDiffeomorph (M.sum M')) c)
    rwa [Diffeomorph.symm_apply_apply] at h'
  rintro ⟨u, x | x⟩
  · rw [cylinderMap_symm_apply]
    exact congrArg Sum.inl (cylinderMap_symm_apply M k (u, x)).symm
  · rw [cylinderMap_symm_apply]
    exact congrArg Sum.inr (cylinderMap_symm_apply M' k (u, x)).symm

/-- The cylinder over `M ⊔ M'`, read as the disjoint union of the cylinders over `M` and `M'`,
has the incoming collar of the disjoint union. -/
theorem cylinderSumDiffeomorph_symm_inCollar (p : EuclideanHalfSpace 1 × (M.sum M').carrier) :
    (cylinderSumDiffeomorph M M').symm (((cylinder M).sum (cylinder M')).inCollar p) =
      (cylinder (M.sum M')).inCollar p := by
  refine (cylinderSumDiffeomorph M M').injective
    (((cylinderSumDiffeomorph M M').apply_symm_apply _).trans ?_)
  obtain ⟨t, x | x⟩ := p <;> rfl

/-- The cylinder over `M ⊔ M'`, read as the disjoint union of the cylinders over `M` and `M'`,
has the outgoing collar of the disjoint union. -/
theorem cylinderSumDiffeomorph_symm_outCollar (p : EuclideanHalfSpace 1 × (M.sum M').carrier) :
    (cylinderSumDiffeomorph M M').symm (((cylinder M).sum (cylinder M')).outCollar p) =
      (cylinder (M.sum M')).outCollar p := by
  refine (cylinderSumDiffeomorph M M').injective
    (((cylinderSumDiffeomorph M M').apply_symm_apply _).trans ?_)
  obtain ⟨t, x | x⟩ := p <;> rfl

/-- A pair of maps `k₁`, `k₂` of the segment which presents the cylinder over `M` and the
cylinder over `M'` as gluings of two copies of themselves also presents the cylinder over
`M ⊔ M'` as a gluing of two copies of itself. -/
theorem isGluing_cylinderMap_sum {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (h : IsGluing (cylinder M) (cylinder M) (cylinder M) (cylinderMap M k₁) (cylinderMap M k₂))
    (h' : IsGluing (cylinder M') (cylinder M') (cylinder M') (cylinderMap M' k₁)
      (cylinderMap M' k₂)) :
    IsGluing (cylinder (M.sum M')) (cylinder (M.sum M')) (cylinder (M.sum M'))
      (cylinderMap (M.sum M') k₁) (cylinderMap (M.sum M') k₂) := by
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M').carrier, p.1.1 0 < ε →
      (cylinderSumDiffeomorph M M').symm (((cylinder M).sum (cylinder M')).inCollar p) =
        (cylinder (M.sum M')).inCollar p :=
    ⟨1, one_pos, fun p _ => cylinderSumDiffeomorph_symm_inCollar p⟩
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M').carrier, p.1.1 0 < ε →
      (cylinderSumDiffeomorph M M').symm (((cylinder M).sum (cylinder M')).outCollar p) =
        (cylinder (M.sum M')).outCollar p :=
    ⟨1, one_pos, fun p _ => cylinderSumDiffeomorph_symm_outCollar p⟩
  have h1 := ((h.sum h').of_equiv_source (cylinderSumDiffeomorph M M').symm hin hout
    (cylinderSumDiffeomorph M M').symm hin hout).of_equiv_target
      (cylinderSumDiffeomorph M M').symm hin hout
  have e₁ : (cylinderSumDiffeomorph M M').symm ∘
      (Sum.map (cylinderMap M k₁) (cylinderMap M' k₁) ∘ (cylinderSumDiffeomorph M M').symm.symm) =
      cylinderMap (M.sum M') k₁ := by
    funext c
    show (cylinderSumDiffeomorph M M').symm (Sum.map (cylinderMap M k₁) (cylinderMap M' k₁)
      (cylinderSumDiffeomorph M M' c)) = _
    rw [← cylinderSumDiffeomorph_cylinderMap, Diffeomorph.symm_apply_apply]
  have e₂ : (cylinderSumDiffeomorph M M').symm ∘
      (Sum.map (cylinderMap M k₂) (cylinderMap M' k₂) ∘ (cylinderSumDiffeomorph M M').symm.symm) =
      cylinderMap (M.sum M') k₂ := by
    funext c
    show (cylinderSumDiffeomorph M M').symm (Sum.map (cylinderMap M k₂) (cylinderMap M' k₂)
      (cylinderSumDiffeomorph M M' c)) = _
    rw [← cylinderSumDiffeomorph_cylinderMap, Diffeomorph.symm_apply_apply]
  exact (congrArg₂ (IsGluing (cylinder (M.sum M')) (cylinder (M.sum M')) (cylinder (M.sum M')))
    e₁ e₂).mp h1

namespace TwoBordism

variable {S T U : BordismB M N} {S' T' U' : BordismB M' N'}
  {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
  {W₁' : TwoBordism S' T'} {W₂' : TwoBordism T' U'} {X' : TwoBordism S' U'}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}

/-- Over the first summand of the middle bordism, the bicollar of a disjoint union of maps is
the bicollar of the first maps. -/
theorem verticalBicollar_sum_inl (p : ℝ × T.carrier) :
    verticalBicollar (W₁.sum W₁') (W₂.sum W₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂')
        (p.1, Sum.inl p.2) = Sum.inl (verticalBicollar W₁ W₂ j₁ j₂ p) := by
  unfold verticalBicollar
  split_ifs <;> rfl

/-- Over the second summand of the middle bordism, the bicollar of a disjoint union of maps is
the bicollar of the second maps. -/
theorem verticalBicollar_sum_inr (p : ℝ × T'.carrier) :
    verticalBicollar (W₁.sum W₁') (W₂.sum W₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂')
        (p.1, Sum.inr p.2) = Sum.inr (verticalBicollar W₁' W₂' j₁' j₂' p) := by
  unfold verticalBicollar
  split_ifs <;> rfl

/-- **Interchange of the disjoint union with the vertical gluing.**  If `X` is a vertical
gluing of `W₁` and `W₂`, and `X'` is a vertical gluing of `W₁'` and `W₂'`, for the same
identification `k₁`, `k₂` of two stacked segments with one, then `X ⊔ X'` is a vertical gluing
of `W₁ ⊔ W₁'` and `W₂ ⊔ W₂'`, by the disjoint unions of the maps. -/
theorem IsVGluing.sum (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : IsVGluing k₁ k₂ W₁' W₂' X' j₁' j₂') :
    IsVGluing k₁ k₂ (W₁.sum W₁') (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, he⟩, hl₁, hl₂, hb, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩,
    hkM, hkN, ε, hε, hin₁, hin₂, hout₁, hout₂⟩ := h
  obtain ⟨⟨hc₁', hc₂'⟩, ⟨hi₁', hi₂'⟩, ⟨hr', he'⟩, hl₁', hl₂', hb', ⟨εs', hεs', hsrc'⟩,
    ⟨εt', hεt', htgt'⟩, hkM', hkN', ε', hε', hin₁', hin₂', hout₁', hout₂'⟩ := h'
  refine ⟨⟨hc₁.sumMap hc₁', hc₂.sumMap hc₂'⟩,
    ⟨Sum.map_injective.2 ⟨hi₁, hi₁'⟩, Sum.map_injective.2 ⟨hi₂, hi₂'⟩⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ⟨min εs εs', lt_min hεs hεs', ?_⟩, ⟨min εt εt', lt_min hεt hεt', ?_⟩,
    isGluing_cylinderMap_sum hkM hkM', isGluing_cylinderMap_sum hkN hkN',
    min ε ε', lt_min hε hε', ?_, ?_, ?_, ?_⟩
  · rw [eq_univ_iff_forall]
    rintro (x | x)
    · rcases (eq_univ_iff_forall.1 hr x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inl a, rfl⟩
      · exact Or.inr ⟨Sum.inl b, rfl⟩
    · rcases (eq_univ_iff_forall.1 hr' x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inr a, rfl⟩
      · exact Or.inr ⟨Sum.inr b, rfl⟩
  · rintro (a | a) (b | b)
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (he a b).1 (Sum.inl_injective hab)
        exact ⟨Sum.inl y, rfl, rfl⟩
      · rintro ⟨y | y, ha, hb⟩
        · exact congrArg Sum.inl ((he a b).2 ⟨y, Sum.inl_injective ha, Sum.inl_injective hb⟩)
        · exact absurd ha Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inl_ne_inr
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd hb Sum.inr_ne_inl
        · exact absurd ha Sum.inl_ne_inr
    · constructor
      · intro hab
        exact absurd hab Sum.inr_ne_inl
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd ha Sum.inr_ne_inl
        · exact absurd hb Sum.inl_ne_inr
    · constructor
      · intro hab
        obtain ⟨y, rfl, rfl⟩ := (he' a b).1 (Sum.inr_injective hab)
        exact ⟨Sum.inr y, rfl, rfl⟩
      · rintro ⟨y | y, ha, hb⟩
        · exact absurd ha Sum.inr_ne_inl
        · exact congrArg Sum.inr ((he' a b).2 ⟨y, Sum.inr_injective ha, Sum.inr_injective hb⟩)
  · rintro (a | a) ha
    · refine isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl₁ a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, Sum.inl y), ht, rfl⟩
    · refine isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl₁' a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, Sum.inr y), ht, rfl⟩
  · rintro (b | b) hb₀
    · refine isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl₂ b fun h => hb₀ ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, Sum.inl y), ht, rfl⟩
    · refine isLocalDiffeomorphAt_sumMap_inr_iff.2 (hl₂' b fun h => hb₀ ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, Sum.inr y), ht, rfl⟩
  · rintro (q | q)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hfun : (fun p : ℝ × T.carrier => verticalBicollar (W₁.sum W₁') (W₂.sum W₂')
          (Sum.map j₁ j₁') (Sum.map j₂ j₂') (p.1, Sum.inl p.2)) =
          Sum.inl ∘ verticalBicollar W₁ W₂ j₁ j₂ := funext fun p => verticalBicollar_sum_inl p
      have h2 := isLocalDiffeomorphAt_inl_comp_iff (M' := X'.carrier).2 (hb q)
      rw [← hfun] at h2
      exact h2
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      have hfun : (fun p : ℝ × T'.carrier => verticalBicollar (W₁.sum W₁') (W₂.sum W₂')
          (Sum.map j₁ j₁') (Sum.map j₂ j₂') (p.1, Sum.inr p.2)) =
          Sum.inr ∘ verticalBicollar W₁' W₂' j₁' j₂' := funext fun p => verticalBicollar_sum_inr p
      have h2 := isLocalDiffeomorphAt_inr_comp_iff (M := X.carrier).2 (hb' q)
      rw [← hfun] at h2
      exact h2
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hsrc (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hsrc' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (htgt (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (htgt' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j₁ j₁' (Manifold.sumCollar W₁.inCollar W₁'.inCollar
        (p.1, cylinderSumDiffeomorph M M' p.2)) =
      Manifold.sumCollar X.inCollar X'.inCollar
        (p.1, cylinderSumDiffeomorph M M' (cylinderMap (M.sum M') k₁ p.2))
    rw [cylinderSumDiffeomorph_cylinderMap]
    rcases cylinderSumDiffeomorph M M' p.2 with c | c
    · exact congrArg Sum.inl (hin₁ (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin₁' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j₂ j₂' (Manifold.sumCollar W₂.inCollar W₂'.inCollar
        (p.1, cylinderSumDiffeomorph M M' p.2)) =
      Manifold.sumCollar X.inCollar X'.inCollar
        (p.1, cylinderSumDiffeomorph M M' (cylinderMap (M.sum M') k₂ p.2))
    rw [cylinderSumDiffeomorph_cylinderMap]
    rcases cylinderSumDiffeomorph M M' p.2 with c | c
    · exact congrArg Sum.inl (hin₂ (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin₂' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j₁ j₁' (Manifold.sumCollar W₁.outCollar W₁'.outCollar
        (p.1, cylinderSumDiffeomorph N N' p.2)) =
      Manifold.sumCollar X.outCollar X'.outCollar
        (p.1, cylinderSumDiffeomorph N N' (cylinderMap (N.sum N') k₁ p.2))
    rw [cylinderSumDiffeomorph_cylinderMap]
    rcases cylinderSumDiffeomorph N N' p.2 with c | c
    · exact congrArg Sum.inl (hout₁ (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout₁' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j₂ j₂' (Manifold.sumCollar W₂.outCollar W₂'.outCollar
        (p.1, cylinderSumDiffeomorph N N' p.2)) =
      Manifold.sumCollar X.outCollar X'.outCollar
        (p.1, cylinderSumDiffeomorph N N' (cylinderMap (N.sum N') k₂ p.2))
    rw [cylinderSumDiffeomorph_cylinderMap]
    rcases cylinderSumDiffeomorph N N' p.2 with c | c
    · exact congrArg Sum.inl (hout₂ (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout₂' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))

end TwoBordism

end BordismB

end

end Unoriented
