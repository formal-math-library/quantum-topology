/-
The disjoint union of two horizontal gluings of bordisms between bordisms is a horizontal gluing.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Disjoint unions of horizontal gluings

The disjoint union of bordisms between bordisms interchanges with the horizontal gluing: if `X`
is a horizontal gluing of `W` and `W'` along the cylinder over `N`, and `Y` is a horizontal
gluing of `V` and `V'` along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of
`W ⊔ V` and `W' ⊔ V'` along the cylinder over `N ⊔ N₂`, by the disjoint unions of the maps.

## Main results

* `Unoriented.BordismB.TwoBordism.IsHGluing.sum`: the disjoint union of two horizontal gluings
  is a horizontal gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P M₂ N₂ P₂ : ClosedManifold m}
  {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {R Q : BordismB M₂ N₂} {R' Q' : BordismB N₂ P₂} {C D : BordismB M₂ P₂}
  {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
  {V : TwoBordism R Q} {V' : TwoBordism R' Q'} {Y : TwoBordism C D}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
  {i : V.carrier → Y.carrier} {i' : V'.carrier → Y.carrier}

/-- Over the first summand of the middle side, the bicollar of a disjoint union of maps is the
bicollar of the first maps. -/
theorem horizontalBicollar_sum_inl (p : ℝ × (BordismB.cylinder N).carrier) :
    horizontalBicollar (W.sum V) (W'.sum V') (Sum.map j i) (Sum.map j' i')
        (p.1, (cylinderSumDiffeomorph N N₂).symm (Sum.inl p.2)) =
      Sum.inl (horizontalBicollar W W' j j' p) := by
  have e := (cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inl p.2)
  unfold horizontalBicollar
  split_ifs
  · exact congrArg (fun c => Sum.map j i (Manifold.sumCollar W.outCollar V.outCollar
      (Manifold.halfLineMk (-p.1), c))) e
  · exact congrArg (fun c => Sum.map j' i' (Manifold.sumCollar W'.inCollar V'.inCollar
      (Manifold.halfLineMk p.1, c))) e

/-- Over the second summand of the middle side, the bicollar of a disjoint union of maps is the
bicollar of the second maps. -/
theorem horizontalBicollar_sum_inr (p : ℝ × (BordismB.cylinder N₂).carrier) :
    horizontalBicollar (W.sum V) (W'.sum V') (Sum.map j i) (Sum.map j' i')
        (p.1, (cylinderSumDiffeomorph N N₂).symm (Sum.inr p.2)) =
      Sum.inr (horizontalBicollar V V' i i' p) := by
  have e := (cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inr p.2)
  unfold horizontalBicollar
  split_ifs
  · exact congrArg (fun c => Sum.map j i (Manifold.sumCollar W.outCollar V.outCollar
      (Manifold.halfLineMk (-p.1), c))) e
  · exact congrArg (fun c => Sum.map j' i' (Manifold.sumCollar W'.inCollar V'.inCollar
      (Manifold.halfLineMk p.1, c))) e

/-- The collar of the side over `N ⊔ N₂` of a disjoint union, at a point of the cylinder over
`N`, is the collar of the side over `N` of the first summand. -/
theorem sum_outCollar_symm_inl (t : EuclideanHalfSpace 1) (q : (BordismB.cylinder N).carrier) :
    (W.sum V).outCollar (t, (cylinderSumDiffeomorph N N₂).symm (Sum.inl q)) =
      Sum.inl (W.outCollar (t, q)) :=
  congrArg (fun c => Manifold.sumCollar W.outCollar V.outCollar (t, c))
    ((cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inl q))

/-- The collar of the side over `N ⊔ N₂` of a disjoint union, at a point of the cylinder over
`N₂`, is the collar of the side over `N₂` of the second summand. -/
theorem sum_outCollar_symm_inr (t : EuclideanHalfSpace 1) (q : (BordismB.cylinder N₂).carrier) :
    (W.sum V).outCollar (t, (cylinderSumDiffeomorph N N₂).symm (Sum.inr q)) =
      Sum.inr (V.outCollar (t, q)) :=
  congrArg (fun c => Manifold.sumCollar W.outCollar V.outCollar (t, c))
    ((cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inr q))

/-- The collar of the side over `N ⊔ N₂` of a disjoint union, at a point of the cylinder over
`N`, is the collar of the side over `N` of the first summand. -/
theorem sum_inCollar_symm_inl (t : EuclideanHalfSpace 1) (q : (BordismB.cylinder N).carrier) :
    (W'.sum V').inCollar (t, (cylinderSumDiffeomorph N N₂).symm (Sum.inl q)) =
      Sum.inl (W'.inCollar (t, q)) :=
  congrArg (fun c => Manifold.sumCollar W'.inCollar V'.inCollar (t, c))
    ((cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inl q))

/-- The collar of the side over `N ⊔ N₂` of a disjoint union, at a point of the cylinder over
`N₂`, is the collar of the side over `N₂` of the second summand. -/
theorem sum_inCollar_symm_inr (t : EuclideanHalfSpace 1) (q : (BordismB.cylinder N₂).carrier) :
    (W'.sum V').inCollar (t, (cylinderSumDiffeomorph N N₂).symm (Sum.inr q)) =
      Sum.inr (V'.inCollar (t, q)) :=
  congrArg (fun c => Manifold.sumCollar W'.inCollar V'.inCollar (t, c))
    ((cylinderSumDiffeomorph N N₂).apply_symm_apply (Sum.inr q))

/-- **Interchange of the disjoint union with the horizontal gluing.**  If `X` is a horizontal
gluing of `W` and `W'` along the cylinder over `N`, and `Y` is a horizontal gluing of `V` and
`V'` along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of `W ⊔ V` and
`W' ⊔ V'` along the cylinder over `N ⊔ N₂`, by the disjoint unions of the maps. -/
theorem IsHGluing.sum {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
    {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {c₁ : R.carrier → C.carrier} {c₂ : R'.carrier → C.carrier}
    {d₁ : Q.carrier → D.carrier} {d₂ : Q'.carrier → D.carrier}
    (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j') (h₂ : IsHGluing V V' Y c₁ c₂ d₁ d₂ i i') :
    IsHGluing (W.sum V) (W'.sum V') (X.sum Y) (Sum.map a₁ c₁) (Sum.map a₂ c₂) (Sum.map b₁ d₁)
      (Sum.map b₂ d₂) (Sum.map j i) (Sum.map j' i') := by
  obtain ⟨⟨hA, hB⟩, ⟨hc, hc'⟩, ⟨hi, hi'⟩, ⟨hr, he⟩, hl, hl', hb, ⟨ε, hε, hs, hs', ht, ht'⟩,
    ⟨εi, hεi, hin⟩, εo, hεo, hout⟩ := h
  obtain ⟨⟨hA₂, hB₂⟩, ⟨hd, hd'⟩, ⟨hk, hk'⟩, ⟨hr₂, he₂⟩, hm, hm', hb₂,
    ⟨δ, hδ, hs₂, hs₂', ht₂, ht₂'⟩, ⟨δi, hδi, hin₂⟩, δo, hδo, hout₂⟩ := h₂
  refine ⟨⟨hA.sum hA₂, hB.sum hB₂⟩, ⟨hc.sumMap hd, hc'.sumMap hd'⟩,
    ⟨Sum.map_injective.2 ⟨hi, hk⟩, Sum.map_injective.2 ⟨hi', hk'⟩⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ⟨min ε δ, lt_min hε hδ, ?_, ?_, ?_, ?_⟩, ⟨min εi δi, lt_min hεi hδi, ?_⟩,
    min εo δo, lt_min hεo hδo, ?_⟩
  · rw [eq_univ_iff_forall]
    rintro (x | x)
    · rcases (eq_univ_iff_forall.1 hr x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inl a, rfl⟩
      · exact Or.inr ⟨Sum.inl b, rfl⟩
    · rcases (eq_univ_iff_forall.1 hr₂ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inr a, rfl⟩
      · exact Or.inr ⟨Sum.inr b, rfl⟩
  · intro w w'
    constructor
    · intro hww
      rcases w with a | a <;> rcases w' with b | b
      · obtain ⟨y, rfl, rfl⟩ := (he a b).1 (Sum.inl_injective hww)
        exact ⟨(cylinderSumDiffeomorph N N₂).symm (Sum.inl y),
          (sum_outCollar_symm_inl _ y).symm, (sum_inCollar_symm_inl _ y).symm⟩
      · exact absurd hww Sum.inl_ne_inr
      · exact absurd hww Sum.inr_ne_inl
      · obtain ⟨y, rfl, rfl⟩ := (he₂ a b).1 (Sum.inr_injective hww)
        exact ⟨(cylinderSumDiffeomorph N N₂).symm (Sum.inr y),
          (sum_outCollar_symm_inr _ y).symm, (sum_inCollar_symm_inr _ y).symm⟩
    · rintro ⟨c, rfl, rfl⟩
      obtain ⟨q, rfl⟩ := (cylinderSumDiffeomorph N N₂).symm.surjective c
      rcases q with q | q
      · exact (congrArg (Sum.map j i) (sum_outCollar_symm_inl _ q)).trans
          ((congrArg Sum.inl ((he _ _).2 ⟨q, rfl, rfl⟩)).trans
            (congrArg (Sum.map j' i') (sum_inCollar_symm_inl _ q)).symm)
      · exact (congrArg (Sum.map j i) (sum_outCollar_symm_inr _ q)).trans
          ((congrArg Sum.inr ((he₂ _ _).2 ⟨q, rfl, rfl⟩)).trans
            (congrArg (Sum.map j' i') (sum_inCollar_symm_inr _ q)).symm)
  · rintro (a | a) ha
    · refine isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, (cylinderSumDiffeomorph N N₂).symm (Sum.inl y)), ht,
        sum_outCollar_symm_inl t y⟩
    · refine isLocalDiffeomorphAt_sumMap_inr_iff.2 (hm a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, (cylinderSumDiffeomorph N N₂).symm (Sum.inr y)), ht,
        sum_outCollar_symm_inr t y⟩
  · rintro (a | a) ha
    · refine isLocalDiffeomorphAt_sumMap_inl_iff.2 (hl' a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, (cylinderSumDiffeomorph N N₂).symm (Sum.inl y)), ht,
        sum_inCollar_symm_inl t y⟩
    · refine isLocalDiffeomorphAt_sumMap_inr_iff.2 (hm' a fun h => ha ?_)
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := h
      exact ⟨(t, (cylinderSumDiffeomorph N N₂).symm (Sum.inr y)), ht,
        sum_inCollar_symm_inr t y⟩
  · intro c
    obtain ⟨q, rfl⟩ := (cylinderSumDiffeomorph N N₂).symm.surjective c
    have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞
        (Prod.map id (cylinderSumDiffeomorph N N₂).symm :
          ℝ × ((BordismB.cylinder N).carrier ⊕ (BordismB.cylinder N₂).carrier) →
            ℝ × (BordismB.cylinder (N.sum N₂)).carrier) (0, q) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr
        (cylinderSumDiffeomorph N N₂).symm).isLocalDiffeomorph _
    have key : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (horizontalBicollar (W.sum V) (W'.sum V') (Sum.map j i) (Sum.map j' i') ∘
          Prod.map id (cylinderSumDiffeomorph N N₂).symm) (0, q) := by
      rcases q with q | q
      · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
        have hfun : (fun p : ℝ × (BordismB.cylinder N).carrier =>
            (horizontalBicollar (W.sum V) (W'.sum V') (Sum.map j i) (Sum.map j' i') ∘
              Prod.map id (cylinderSumDiffeomorph N N₂).symm) (p.1, Sum.inl p.2)) =
            Sum.inl ∘ horizontalBicollar W W' j j' :=
          funext fun p => horizontalBicollar_sum_inl p
        have h2 := isLocalDiffeomorphAt_inl_comp_iff (M' := Y.carrier).2 (hb q)
        rw [← hfun] at h2
        exact h2
      · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
        have hfun : (fun p : ℝ × (BordismB.cylinder N₂).carrier =>
            (horizontalBicollar (W.sum V) (W'.sum V') (Sum.map j i) (Sum.map j' i') ∘
              Prod.map id (cylinderSumDiffeomorph N N₂).symm) (p.1, Sum.inr p.2)) =
            Sum.inr ∘ horizontalBicollar V V' i i' :=
          funext fun p => horizontalBicollar_sum_inr p
        have h2 := isLocalDiffeomorphAt_inr_comp_iff (M := X.carrier).2 (hb₂ q)
        rw [← hfun] at h2
        exact h2
    exact Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := (Prod.map id (cylinderSumDiffeomorph N N₂).symm :
        ℝ × ((BordismB.cylinder N).carrier ⊕ (BordismB.cylinder N₂).carrier) →
          ℝ × (BordismB.cylinder (N.sum N₂)).carrier)) (w := (0, q)) hj key
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hs (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hs₂ (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hs' (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hs₂' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (ht (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ht₂ (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (ht' (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ht₂' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j i (Manifold.sumCollar W.inCollar V.inCollar
        (p.1, cylinderSumDiffeomorph M M₂ p.2)) =
      Manifold.sumCollar X.inCollar Y.inCollar (p.1, cylinderSumDiffeomorph M M₂ p.2)
    rcases cylinderSumDiffeomorph M M₂ p.2 with c | c
    · exact congrArg Sum.inl (hin (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin₂ (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Sum.map j' i' (Manifold.sumCollar W'.outCollar V'.outCollar
        (p.1, cylinderSumDiffeomorph P P₂ p.2)) =
      Manifold.sumCollar X.outCollar Y.outCollar (p.1, cylinderSumDiffeomorph P P₂ p.2)
    rcases cylinderSumDiffeomorph P P₂ p.2 with c | c
    · exact congrArg Sum.inl (hout (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout₂ (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))

end TwoBordism

end BordismB

end

end Unoriented
