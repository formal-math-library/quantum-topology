/-
The disjoint union of two horizontal gluings of bordisms between bordisms is a horizontal gluing.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.TwoSumGluing
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Disjoint unions of horizontal gluings

The disjoint union of bordisms between bordisms interchanges with the horizontal gluing: if `X`
is a horizontal gluing of `W` and `W'` along the cylinder over `N`, and `Y` is a horizontal
gluing of `V` and `V'` along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of
`W ⊔ V` and `W' ⊔ V'` along the cylinder over `N ⊔ N₂`, by the disjoint unions of the maps.

The side of a disjoint union over `N ⊔ N₂` is the cylinder over `N ⊔ N₂`, which is the disjoint
union of the two cylinders only up to the diffeomorphism `BordismB.cylinderSumDiffeomorph`; a
gluing along a face stays a gluing when the face is reparametrised by a diffeomorphism
(`BordismB.IsSeamGluing.comp_diffeomorph`).

## Main results

* `BordismB.IsSeamGluing.comp_diffeomorph`: reparametrising the face of a gluing.
* `BordismB.TwoBordism.IsHorizontalGluing.sum`: the disjoint union of two horizontal gluings is
  a horizontal gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [T2Space A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {j₁ : A → X} {j₂ : B → X}

omit [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] in
/-- The two-sided collar of a reparametrised face is the two-sided collar of the face, after the
reparametrisation. -/
theorem seamBicollar_comp_prodMap (e : F' → F) :
    seamBicollar (c₁ ∘ Prod.map id e) (c₂ ∘ Prod.map id e) j₁ j₂ =
      seamBicollar c₁ c₂ j₁ j₂ ∘ Prod.map id e := by
  funext p
  simp only [seamBicollar, Function.comp_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    id_eq]

/-- A gluing along a face stays a gluing when the face is reparametrised by a diffeomorphism
`e : F' ≃ F`: the collars `c₁ ∘ (id × e)` and `c₂ ∘ (id × e)` of `F'` present the same manifold
as glued from the same two pieces. -/
theorem IsSeamGluing.comp_diffeomorph (e : F' ≃ₘ^∞⟮J, J⟯ F)
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsSeamGluing I J (c₁ ∘ Prod.map id e) (c₂ ∘ Prod.map id e) oA oB oX j₁ j₂ := by
  obtain ⟨hc, hi, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  refine ⟨hc, hi, ⟨hr, fun a b => ?_⟩, fun a ha => ?_, fun b hb₀ => ?_, fun y => ?_,
    hcol₁.comp_prodMap e, hcol₂.comp_prodMap e⟩
  · rw [he a b]
    constructor
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨e.symm y, congrArg (fun q => c₁ (Manifold.halfLineMk 0, q))
          (e.apply_symm_apply y).symm,
        congrArg (fun q => c₂ (Manifold.halfLineMk 0, q)) (e.apply_symm_apply y).symm⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨e y, rfl, rfl⟩
  · exact hl₁ a fun h' => ha ((image_collar_comp e.toEquiv (c := c₁)).symm ▸ h')
  · exact hl₂ b fun h' => hb₀ ((image_collar_comp e.toEquiv (c := c₂)).symm ▸ h')
  · rw [seamBicollar_comp_prodMap]
    exact IsLocalDiffeomorphAt.comp I X
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e).isLocalDiffeomorph (0, y)) (hb (e y))

end Seam

namespace TwoBordism

variable {m : ℕ} {M N P M₂ N₂ P₂ : ClosedOrientedManifold m}
  {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {R Q : BordismB M₂ N₂} {R' Q' : BordismB N₂ P₂} {C D : BordismB M₂ P₂}
  {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
  {V : TwoBordism R Q} {V' : TwoBordism R' Q'} {Y : TwoBordism C D}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
  {i : V.carrier → Y.carrier} {i' : V'.carrier → Y.carrier}

/-- **Interchange of the disjoint union with the horizontal gluing.**  If `X` is a horizontal
gluing of `W` and `W'` along the cylinder over `N`, and `Y` is a horizontal gluing of `V` and
`V'` along the cylinder over `N₂`, then `X ⊔ Y` is a horizontal gluing of `W ⊔ V` and
`W' ⊔ V'` along the cylinder over `N ⊔ N₂`, by the disjoint unions of the maps. -/
theorem IsHorizontalGluing.sum {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
    {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {c₁ : R.carrier → C.carrier} {c₂ : R'.carrier → C.carrier}
    {d₁ : Q.carrier → D.carrier} {d₂ : Q'.carrier → D.carrier}
    (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h₂ : IsHorizontalGluing V V' Y c₁ c₂ d₁ d₂ i i') :
    IsHorizontalGluing (W.sum V) (W'.sum V') (X.sum Y) (Sum.map a₁ c₁) (Sum.map a₂ c₂)
      (Sum.map b₁ d₁) (Sum.map b₂ d₂) (Sum.map j i) (Sum.map j' i') := by
  obtain ⟨hA, hB, hs, ⟨εi, hεi, hin⟩, ⟨εo, hεo, hout⟩, ⟨ε, hε, hsrc⟩, ε', hε', htgt⟩ := h
  obtain ⟨hA₂, hB₂, hs₂, ⟨δi, hδi, hin₂⟩, ⟨δo, hδo, hout₂⟩, ⟨δ, hδ, hsrc₂⟩, δ', hδ', htgt₂⟩ :=
    h₂
  refine ⟨hA.sum hA₂, hB.sum hB₂, (hs.sum hs₂).comp_diffeomorph (cylinderSumDiffeomorph N N₂),
    ⟨min εi δi, lt_min hεi hδi, ?_⟩, ⟨min εo δo, lt_min hεo hδo, ?_⟩,
    ⟨min ε δ, lt_min hε hδ, fun t ht => ⟨?_, ?_⟩⟩,
    min ε' δ', lt_min hε' hδ', fun t ht => ⟨?_, ?_⟩⟩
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
  · rintro (p | p)
    · exact congrArg Sum.inl ((hsrc t (lt_of_lt_of_le ht (min_le_left _ _))).1 p)
    · exact congrArg Sum.inr ((hsrc₂ t (lt_of_lt_of_le ht (min_le_right _ _))).1 p)
  · rintro (p | p)
    · exact congrArg Sum.inl ((hsrc t (lt_of_lt_of_le ht (min_le_left _ _))).2 p)
    · exact congrArg Sum.inr ((hsrc₂ t (lt_of_lt_of_le ht (min_le_right _ _))).2 p)
  · rintro (p | p)
    · exact congrArg Sum.inl ((htgt t (lt_of_lt_of_le ht (min_le_left _ _))).1 p)
    · exact congrArg Sum.inr ((htgt₂ t (lt_of_lt_of_le ht (min_le_right _ _))).1 p)
  · rintro (p | p)
    · exact congrArg Sum.inl ((htgt t (lt_of_lt_of_le ht (min_le_left _ _))).2 p)
    · exact congrArg Sum.inr ((htgt₂ t (lt_of_lt_of_le ht (min_le_right _ _))).2 p)

end TwoBordism

end BordismB
