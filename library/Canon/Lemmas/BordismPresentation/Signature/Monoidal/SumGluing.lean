/-
Disjoint unions of gluings of representatives of 2-morphisms.
-/
import Canon.Lemmas.Bordism.PieceCollar
import Canon.Lemmas.Bordism.TwoSumVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoSumGluing
import Canon.Lemmas.BordismPresentation.Signature.Stacked
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClassSum

/-!
# Disjoint unions of gluings

A disjoint union of two gluings of bounding 4-manifolds is a gluing along the disjoint union of
the pieces, and a disjoint union of two stacked gluings of representatives is a stacked gluing.

## Main results

* `BordismB.CSig.IsPieceGluing.sum`.
* `BordismPresentation.Signature.IsStackedGluing.sum`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.CSig

section Piece

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {A A' B B' X X' : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace B'] [TopologicalSpace X] [TopologicalSpace X'] [ChartedSpace H A]
  [ChartedSpace H A'] [ChartedSpace H B] [ChartedSpace H B'] [ChartedSpace H X]
  [ChartedSpace H X'] [IsManifold I ∞ A] [IsManifold I ∞ A'] [IsManifold I ∞ B]
  [IsManifold I ∞ B'] [IsManifold I ∞ X] [IsManifold I ∞ X']
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {c₁' : EuclideanHalfSpace 1 × F' → A'} {c₂' : EuclideanHalfSpace 1 × F' → B'}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {oA' : Manifold.Orientation I A'} {oB' : Manifold.Orientation I B'}
  {oX' : Manifold.Orientation I X'}
  {j₁ : A → X} {j₂ : B → X} {j₁' : A' → X'} {j₂' : B' → X'}

omit [IsManifold J ∞ F] [IsManifold J ∞ F'] in
/-- A disjoint union of gluings along pieces of the boundaries is such a gluing. -/
theorem IsPieceGluing.sum (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (h' : IsPieceGluing I J c₁' c₂' oA' oB' oX' j₁' j₂') :
    IsPieceGluing I J (Manifold.sumCollar c₁ c₁') (Manifold.sumCollar c₂ c₂') (oA.sum oA')
      (oB.sum oB') (oX.sum oX') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  obtain ⟨⟨hc₁', hc₂'⟩, ⟨hi₁', hi₂'⟩, ⟨hr', he'⟩, hl₁', hl₂', hb', hcol₁', hcol₂'⟩ := h'
  refine ⟨⟨hc₁.sumMap hc₁', hc₂.sumMap hc₂'⟩,
    ⟨Sum.map_injective.2 ⟨hi₁, hi₁'⟩, Sum.map_injective.2 ⟨hi₂, hi₂'⟩⟩,
    ⟨eq_univ_iff_forall.2 ?_, ?_⟩, ?_, ?_, ?_, hcol₁.sumCollar hcol₁', hcol₂.sumCollar hcol₂'⟩
  · rintro (x | x)
    · rcases hr.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inl a, rfl⟩
      · exact Or.inr ⟨Sum.inl b, rfl⟩
    · rcases hr'.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨Sum.inr a, rfl⟩
      · exact Or.inr ⟨Sum.inr b, rfl⟩
  · rintro (a | a) (b | b) <;>
      simp [Sum.exists, Manifold.sumCollar, he, he', Sum.map]
  · rintro (a | a) ha
    · have hl := hl₁ a fun h => ha ((inl_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 hl.1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff oA oA' oX oX' j₁ j₁' a).2 hl.2⟩
    · have hl := hl₁' a fun h => ha ((inr_mem_image_sumCollar_iff c₁ c₁' {t | t.1 0 = 0} a).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 hl.1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff oA oA' oX oX' j₁ j₁' a).2 hl.2⟩
  · rintro (b | b) hb₀
    · have hl := hl₂ b fun h => hb₀ ((inl_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inl_iff.2 hl.1,
        (Manifold.Orientation.preservesAt_sumMap_inl_iff oB oB' oX oX' j₂ j₂' b).2 hl.2⟩
    · have hl := hl₂' b fun h => hb₀ ((inr_mem_image_sumCollar_iff c₂ c₂' {t | t.1 0 = 0} b).2 h)
      exact ⟨isLocalDiffeomorphAt_sumMap_inr_iff.2 hl.1,
        (Manifold.Orientation.preservesAt_sumMap_inr_iff oB oB' oX oX' j₂ j₂' b).2 hl.2⟩
  · rintro (y | y) hy
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      rw [show (fun q : ℝ × F => seamBicollar (Manifold.sumCollar c₁ c₁')
          (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂') (q.1, Sum.inl q.2)) =
          Sum.inl ∘ seamBicollar c₁ c₂ j₁ j₂ from funext fun q => seamBicollar_sum_inl q]
      exact isLocalDiffeomorphAt_inl_comp_iff.2
        (hb y fun h => hy (J.boundary_disjointUnion.ge (Or.inl ⟨y, h, rfl⟩)))
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      rw [show (fun q : ℝ × F' => seamBicollar (Manifold.sumCollar c₁ c₁')
          (Manifold.sumCollar c₂ c₂') (Sum.map j₁ j₁') (Sum.map j₂ j₂') (q.1, Sum.inr q.2)) =
          Sum.inr ∘ seamBicollar c₁' c₂' j₁' j₂' from funext fun q => seamBicollar_sum_inr q]
      exact isLocalDiffeomorphAt_inr_comp_iff.2
        (hb' y fun h => hy (J.boundary_disjointUnion.ge (Or.inr ⟨y, h, rfl⟩)))

end Piece

end BordismB.CSig

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B A' B' : Obj} {f g h : Hom A B} {f' g' h' : Hom A' B'}

/-- **A disjoint union of stacked gluings is a stacked gluing.** -/
theorem IsStackedGluing.sum {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {x' : TwoHom f' g'} {y' : TwoHom g' h'} {z' : TwoHom f' h'}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) (hz' : IsStackedGluing x' y' z' j₁' j₂' i₁' i₂') :
    IsStackedGluing (x.sum x') (y.sum y') (z.sum z') (Sum.map j₁ j₁') (Sum.map j₂ j₂')
      (Sum.map i₁ i₁') (Sum.map i₂ i₂') := by
  obtain ⟨hb, hk, hp, hS, hT, hX₁, hX₂, hI, hO⟩ := hz
  obtain ⟨hb', hk', hp', hS', hT', hX₁', hX₂', hI', hO'⟩ := hz'
  refine ⟨?_, Unoriented.BordismB.TwoBordism.IsVGluing.sum hk hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ε', hε', hM₁', hM₂', hN₁', hN₂'⟩ := hk'
    exact hb.sum_of_sides hb' stackLeft stackRight
      ⟨ε, hε, fun t u p ht => ⟨hM₁ (t, (cylinderDiffeomorph A.manifold).symm (u, p)) ht,
          hM₂ (t, (cylinderDiffeomorph A.manifold).symm (u, p)) ht⟩,
        fun t u p ht => ⟨hN₁ (t, (cylinderDiffeomorph B.manifold).symm (u, p)) ht,
          hN₂ (t, (cylinderDiffeomorph B.manifold).symm (u, p)) ht⟩⟩
      ⟨ε', hε', fun t u p ht => ⟨hM₁' (t, (cylinderDiffeomorph A'.manifold).symm (u, p)) ht,
          hM₂' (t, (cylinderDiffeomorph A'.manifold).symm (u, p)) ht⟩,
        fun t u p ht => ⟨hN₁' (t, (cylinderDiffeomorph B'.manifold).symm (u, p)) ht,
          hN₂' (t, (cylinderDiffeomorph B'.manifold).symm (u, p)) ht⟩⟩
  · have e₁ : (x.sum x').collarTarget = Manifold.sumCollar x.collarTarget x'.collarTarget :=
      funext fun ⟨_, q⟩ => by rcases q with q | q <;> rfl
    have e₂ : (y.sum y').collarSource = Manifold.sumCollar y.collarSource y'.collarSource :=
      funext fun ⟨_, q⟩ => by rcases q with q | q <;> rfl
    rw [e₁, e₂]
    exact IsPieceGluing.sum hp hp'
  · rintro (p | p)
    · exact congrArg Sum.inl (hS p)
    · exact congrArg Sum.inr (hS' p)
  · rintro (p | p)
    · exact congrArg Sum.inl (hT p)
    · exact congrArg Sum.inr (hT' p)
  · rintro (p | p)
    · exact congrArg Sum.inl (hX₁ p)
    · exact congrArg Sum.inr (hX₁' p)
  · rintro (p | p)
    · exact congrArg Sum.inl (hX₂ p)
    · exact congrArg Sum.inr (hX₂' p)
  · rintro u (p | p)
    · exact ⟨congrArg Sum.inl (hI u p).1, congrArg Sum.inl (hI u p).2⟩
    · exact ⟨congrArg Sum.inr (hI' u p).1, congrArg Sum.inr (hI' u p).2⟩
  · rintro u (p | p)
    · exact ⟨congrArg Sum.inl (hO u p).1, congrArg Sum.inl (hO u p).2⟩
    · exact ⟨congrArg Sum.inr (hO' u p).1, congrArg Sum.inr (hO' u p).2⟩

end BordismPresentation.Signature

end
