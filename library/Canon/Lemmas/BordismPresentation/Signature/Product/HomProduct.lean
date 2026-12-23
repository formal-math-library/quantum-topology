/-
Products as 1-morphisms of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.Product.Straighten
import Canon.Lemmas.CGP.GluingExists.Seam

/-!
# Products as 1-morphisms

A product surface `[0, 1] × Y` between two objects, whose outgoing end is read through `φ`, and a
diffeomorphism `Φ` of their bounding surfaces which extends `φ` and carries collar to collar near
the boundary give a 1-morphism: its bounding 3-manifold is the straightened product of the
segment and the bounding surface of the source.  Each of its components is the product of the
segment with a component of that surface, so it is componentwise.

## Main results

* `BordismB.exists_isProductBoundary_of_isGluing`: a manifold glued to a product over its boundary
  and to a reversed copy of itself is the boundary of its product with the segment.
* `BordismB.CSig.exists_isProductBoundary`: the closed-up surface of a product is the boundary of
  the product of the segment and the bounding surface.
* `BordismB.CSig.exists_hom_isProductOver`: the 1-morphism.
-/

open Set Function Filter Topology BordismPresentation.Signature
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- An interior point of a bordism is not a point of the outgoing end. -/
theorem notMem_image_outCollar_of_isInteriorPoint {m : ℕ} {M N : ClosedOrientedManifold m}
    {W : BordismB M N} {w : W.carrier} (hw : (𝓡∂ (m + 1)).IsInteriorPoint w) :
    w ∉ W.outCollar '' {p | p.1.1 0 = 0} := fun h =>
  ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw
    (show w ∈ (𝓡∂ (m + 1)).boundary W.carrier from W.boundary_eq.symm ▸ Or.inr h)

open ClosedOrientedManifold (empty)

section Gluing

variable {m : ℕ} {Y Y' : ClosedOrientedManifold m} {F : BordismB (empty m) Y}
  {F' : BordismB (empty m) Y'} {S : BordismB Y Y'} {φ : Y.carrier → Y'.carrier}
  {c : (Set.Icc (0 : ℝ) 1 × Y.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}

/-- **The boundary of a product is made of its two ends and its side.**  Let `F` and `F'` be
manifolds with boundary `Y` and `Y'`, and `S` a product between these boundaries.  If `Φ` is a
diffeomorphism from `F` to `F'` which carries collar to collar near the boundary, then every gluing
`F ∪ S ∪ -F'` is the boundary of `[0, 1] × F`. -/
theorem exists_isProductBoundary_of_isGluing
    (Φ : F.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ F'.carrier)
    (hΦ : F.orientation.Preserves F'.orientation Φ)
    (hΦ' : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (y : Y.carrier),
      halfLineCoord t < ε → Φ (F.outCollar (t, y)) = F'.outCollar (t, φ y))
    (hS : IsProduct S φ c) {G : BordismB (empty m) Y'} {K : BordismB (empty m) (empty m)}
    {a₁ : F.carrier → G.carrier} {a₂ : S.carrier → G.carrier} {cm : G.carrier → K.carrier}
    {iOut : F'.reverse.carrier → K.carrier} (hG : IsGluing F S G a₁ a₂)
    (hC : IsGluing G F'.reverse K cm iOut) :
    ∃ β₀ β₁ : ℝ × Y.carrier → K.carrier,
      IsProductBoundary F K (cm ∘ a₁) (fun p => iOut (Φ p)) (fun q => cm (a₂ (c q))) β₀ β₁ := by
  obtain ⟨ψ, hψ⟩ := productChart_exists_diffeomorph hS.collars_eq.1 hS.collars_eq.2
  obtain ⟨ε, hε, hΦε⟩ := hΦ'
  obtain ⟨δ, hδ, hGδ⟩ := hG.exists_outCollar
  have hΦend : ∀ y, Φ (F.outEnd y) = F'.outEnd (φ y) := fun y =>
    hΦε (halfLineMk 0) y (by simpa using hε)
  have hGend : ∀ y', G.outCollar (halfLineMk 0, y') = a₂ (S.outCollar (halfLineMk 0, y')) :=
    fun y' =>
      (hGδ (halfLineMk 0, y') (show halfLineCoord (halfLineMk 0) < δ by simpa using hδ)).symm
  have hin0 : ∀ y, cylinderInCollar Y.carrier (halfLineMk 0, y) = (0, y) := fun y =>
    Prod.ext (Subtype.ext (((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl)).trans Set.Icc.coe_zero.symm)) rfl
  have hout0 : ∀ y, cylinderOutCollar Y.carrier (halfLineMk 0, y) = (1, y) := fun y =>
    Prod.ext (Subtype.ext (((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl)).trans Set.Icc.coe_one.symm)) rfl
  have hSin0 : ∀ y, S.inCollar (halfLineMk 0, y) = c (0, y) := fun y => by
    rw [hS.collars_eq.1, hin0]
  have hSout0 : ∀ y, S.outCollar (halfLineMk 0, φ y) = c (1, y) := fun y => by
    rw [hS.collars_eq.2, hout0]
  have hinner : ∀ p : F.carrier, p ∉ range F.outEnd →
      (𝓡∂ (m + 1)).IsInteriorPoint p ∧ p ∉ F.outCollar '' {q | q.1.1 0 = 0} := by
    intro p hp
    refine ⟨?_, fun hm => hp (by rw [BordismB.image_outCollar_zero] at hm; exact hm)⟩
    rw [(𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => hp (boundary_eq_range_outEnd F ▸ (show p ∈ _ from hb))
  -- the second map on the outer piece, off its end
  have hout : ∀ p, p ∉ range F.outEnd →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (fun p => iOut (Φ p)) p ∧
        F.orientation.PreservesAt (-K.orientation) (fun p => iOut (Φ p)) p := by
    intro p hp
    have hne : Φ p ∉ F'.reverse.inCollar '' {q | q.1.1 0 = 0} := by
      rintro ⟨⟨t, y'⟩, ht, he⟩
      obtain rfl := (halfLine_coord_eq_zero_iff t).1 ht
      obtain ⟨y, rfl⟩ := productChart_surjective hS.collars_eq.1 hS.collars_eq.2 y'
      exact hp ⟨y, Φ.injective ((hΦend y).trans he)⟩
    have h1 := hC.isLocalDiffeomorphAt_right (Φ p) hne
    refine ⟨(Φ.isLocalDiffeomorph p).comp _ _ h1, ?_⟩
    have h2 : F'.orientation.PreservesAt (-K.orientation) iOut (Φ p) :=
      (hC.preservesAt_right (Φ p) hne).of_neg_left
    exact Manifold.Orientation.PreservesAt.comp (f := Φ) (g := iOut) h2 (hΦ p)
      (h1.mdifferentiableAt (by simp)) ((Φ.isLocalDiffeomorph p).mdifferentiableAt (by simp))
  -- the side off its two ends
  have hcm : ∀ g : G.carrier, (𝓡∂ (m + 1)).IsInteriorPoint g →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ cm g := fun g hg =>
    hC.isLocalDiffeomorphAt_left g (notMem_image_outCollar_of_isInteriorPoint hg)
  have hside : ∀ q : Icc (0 : ℝ) 1 × Y.carrier, q.1 ≠ 0 → q.1 ≠ 1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (fun q => cm (a₂ (c q))) q := by
    intro q h0 h1
    have hq : ((𝓡∂ 1).prod (𝓡 m)).IsInteriorPoint q := by
      refine (((𝓡∂ 1).prod (𝓡 m)).isInteriorPoint_iff_not_isBoundaryPoint q).2 fun hb => ?_
      have hb' : q ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (Icc (0 : ℝ) 1 × Y.carrier) := hb
      rw [ModelWithCorners.boundary_prod, boundary_Icc,
        ModelWithCorners.Boundaryless.boundary_eq_empty] at hb'
      rcases hb' with ⟨-, hb'⟩ | ⟨hb', -⟩
      · exact hb'
      · rcases hb' with hb' | hb'
        · exact h0 hb'
        · exact h1 hb'
    have hcq : (𝓡∂ (m + 1)).IsInteriorPoint (c q) :=
      ((c.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1 hq
    have hne : c q ∉ S.inCollar '' {p | p.1.1 0 = 0} := fun hm =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hcq
        (show c q ∈ (𝓡∂ (m + 1)).boundary S.carrier from S.boundary_eq.symm ▸ Or.inl hm)
    have ha := hG.isLocalDiffeomorphAt_right (c q) hne
    exact ((c.isLocalDiffeomorph q).comp _ _ ha).comp _ _
      (hcm _ ((ha.isInteriorPoint_iff (by simp)).1 hcq))
  -- the two seams
  have hb₀ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (cm ∘ bicollar F S a₁ a₂) := fun q => by
    have hb := hG.isLocalDiffeomorph_bicollar q
    exact hb.comp _ _ (hcm _ ((hb.isInteriorPoint_iff (by simp)).1
      (BoundarylessManifold.isInteriorPoint)))
  let β₁ : ℝ × Y.carrier → K.carrier := fun q =>
    if q.1 ≤ 0 then iOut (Φ (F.outCollar (halfLineMk (-q.1), q.2)))
    else cm (a₂ (c (cylinderOutCollar Y.carrier (halfLineMk q.1, q.2))))
  have hb₁ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₁ := by
    rintro ⟨a, y⟩
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h1 : F.outCollar (halfLineMk (0 - a), y) ∉ range F.outEnd :=
        IsProductBoundary.outCollar_notMem_range_outEnd (by linarith) y
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((IsLocalDiffeomorphAt.comp _ _
          (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_sub (a := 0) (p := (a, y)) ha)
          (F.isLocalDiffeomorph_outCollar _)).comp _ _ (hout _ h1).1) ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((a, y) : ℝ × Y.carrier).1 < 0 from ha)] with p hp
      simp [β₁, le_of_lt (show p.1 < 0 from hp)]
    · let ν : (ℝ × Y.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯
          (ℝ × Y'.carrier) :=
        (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr ψ
      have hν : ν ((0 : ℝ), y) = ((0 : ℝ), φ y) := Prod.ext (neg_zero (G := ℝ)) (congrFun hψ y)
      have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
          (bicollar G F'.reverse cm iOut ∘ ν) ((0 : ℝ), y) :=
        (ν.isLocalDiffeomorph _).comp _ _ (hν ▸ hC.isLocalDiffeomorphAt_bicollar (φ y))
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
      have hnear : ∀ᶠ p : ℝ × Y.carrier in 𝓝 ((0 : ℝ), y), |p.1| < min ε δ :=
        (isOpen_lt continuous_fst.abs continuous_const).mem_nhds
          (show |(0 : ℝ)| < min ε δ by simp [hε, hδ])
      filter_upwards [hnear] with p hp
      have hp' := abs_lt.1 hp
      have hpε := min_le_left ε δ
      have hpδ := min_le_right ε δ
      show bicollar G F'.reverse cm iOut (-p.1, ψ p.2) = β₁ p
      rw [hψ]
      rcases le_or_gt p.1 0 with hp0 | hp0
      · rw [hC.bicollar_of_nonneg (neg_nonneg.2 hp0)]
        simp only [β₁, if_pos hp0]
        exact congrArg iOut (hΦε _ _
          (by rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hp0)]; linarith)).symm
      · rw [bicollar_of_nonpos (by linarith : -p.1 ≤ 0), neg_neg]
        simp only [β₁, if_neg (not_le.2 hp0)]
        refine congrArg cm (((hGδ (halfLineMk p.1, φ p.2) (show halfLineCoord _ < δ by
          rw [Manifold.halfLineCoord_mk_of_nonneg hp0.le]; linarith)).symm).trans
          (congrArg a₂ (hS.collars_eq.2 _ _)))
    · have hu : (cylinderOutCollar Y.carrier (halfLineMk (0 + a), y)).1 ≠ 0 := fun he =>
        absurd (congrArg Subtype.val he)
          (by have := cylinderOutCollar_fst_gt (halfLineMk (0 + a), y)
              intro h
              rw [h, Set.Icc.coe_zero] at this
              linarith)
      have hu' : (cylinderOutCollar Y.carrier (halfLineMk (0 + a), y)).1 ≠ 1 :=
        fun he => by
        have h0 := (cylinderOutCollar_fst_eq_one_iff (halfLineMk (0 + a), y)).1
          (congrArg Subtype.val he)
        rw [zero_add, Manifold.halfLineCoord_mk_of_nonneg ha.le] at h0
        exact ha.ne' h0
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((IsLocalDiffeomorphAt.comp _ _
          (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (p := (a, y))
            (show -(0 : ℝ) < a by linarith))
          (isLocalDiffeomorph_cylinderOutCollar _)).comp _ _ (hside _ hu hu')) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (0 : ℝ) < ((a, y) : ℝ × Y.carrier).1 from ha)] with p hp
      simp [β₁, not_le.2 (show 0 < p.1 from hp)]
  -- where the top meets the side
  have htop : ∀ p q, iOut (Φ p) = cm (a₂ (c q)) ↔
      ∃ y, p = F.outEnd y ∧ q = (1, y) := by
    intro p q
    refine (eq_comm.trans (hC.eq_iff (a₂ (c q)) (Φ p))).trans ?_
    constructor
    · rintro ⟨y', h1, h2⟩
      obtain ⟨y, rfl⟩ := productChart_surjective hS.collars_eq.1 hS.collars_eq.2 y'
      rw [hGend, hSout0] at h1
      exact ⟨y, Φ.injective (h2.trans (hΦend y).symm), c.injective (hG.injective_right h1)⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨φ y, by rw [hGend, hSout0], hΦend y⟩
  refine ⟨cm ∘ bicollar F S a₁ a₂, β₁, ?_⟩
  exact
    { injective_in := hC.injective_left.comp hG.injective_left
      injective_top := hC.injective_right.comp Φ.injective
      injective_side := hC.injective_left.comp (hG.injective_right.comp c.injective)
      cover := fun k => by
        rcases (hC.range_union.symm ▸ mem_univ k : k ∈ range cm ∪ range iOut) with
          ⟨g, rfl⟩ | ⟨b, rfl⟩
        · rcases (hG.range_union.symm ▸ mem_univ g : g ∈ range a₁ ∪ range a₂) with
            ⟨p, rfl⟩ | ⟨s, rfl⟩
          · exact Or.inl ⟨p, rfl⟩
          · exact Or.inr (Or.inr ⟨c.symm s, by simp⟩)
        · obtain ⟨p, rfl⟩ := Φ.surjective b
          exact Or.inr (Or.inl ⟨p, rfl⟩)
      in_ne_top := fun p q he => by
        obtain ⟨y', h1, -⟩ := (hC.eq_iff _ _).1 he
        rw [hGend] at h1
        obtain ⟨y, -, h2⟩ := (hG.eq_iff _ _).1 h1
        exact S.inCollar_ne_outCollar _ _ h2.symm
      in_eq_side := fun p q => by
        show cm (a₁ p) = cm (a₂ (c q)) ↔ _
        rw [hC.injective_left.eq_iff, hG.eq_iff]
        constructor
        · rintro ⟨y, h1, h2⟩
          exact ⟨y, h1, c.injective (h2.trans (hSin0 y))⟩
        · rintro ⟨y, rfl, rfl⟩
          exact ⟨y, rfl, (hSin0 y).symm⟩
      top_eq_side := htop
      isLocalDiffeomorphAt_in := fun p hp =>
        (hG.isLocalDiffeomorphAt_left p (hinner p hp).2).comp _ _ (hcm _
          (((hG.isLocalDiffeomorphAt_left p (hinner p hp).2).isInteriorPoint_iff (by simp)).1
            (hinner p hp).1))
      isLocalDiffeomorphAt_top := fun p hp => (hout p hp).1
      preservesAt_in := fun p hp => by
        have h1 := hG.isLocalDiffeomorphAt_left p (hinner p hp).2
        have hg := (h1.isInteriorPoint_iff (by simp)).1 (hinner p hp).1
        exact Manifold.Orientation.PreservesAt.comp (f := a₁) (g := cm)
          (hC.preservesAt_left _ (notMem_image_outCollar_of_isInteriorPoint hg))
          (hG.preservesAt_left p (hinner p hp).2)
          ((hcm _ hg).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
      reversesAt_top := fun p hp => (hout p hp).2
      isLocalDiffeomorphAt_side := hside
      isLocalDiffeomorph_inSeam := hb₀
      isLocalDiffeomorph_outSeam := hb₁
      inSeam_neg := fun t y => by
        rw [comp_apply, bicollar_of_nonpos
          (neg_nonpos.2 (Manifold.halfLineCoord_nonneg t)), neg_neg, Manifold.halfLineMk_coord]
        rfl
      inSeam_pos := fun t y => by
        rw [comp_apply, hG.bicollar_of_nonneg (Manifold.halfLineCoord_nonneg t),
          Manifold.halfLineMk_coord, hS.collars_eq.1]
      outSeam_neg := fun t y => by
        simp [β₁, Manifold.halfLineCoord_nonneg t, Manifold.halfLineMk_coord]
      outSeam_pos := fun t y => by
        rcases (Manifold.halfLineCoord_nonneg t).eq_or_lt with h0 | h0
        · obtain rfl : t = halfLineMk 0 := by rw [h0, Manifold.halfLineMk_coord]
          simp only [β₁, ← h0, neg_zero, hout0, le_refl, if_true]
          exact (htop _ _).2 ⟨y, rfl, rfl⟩
        · simp [β₁, not_le.2 h0, Manifold.halfLineMk_coord] }

end Gluing

namespace CSig

variable {A B : Obj} {S : BordismB A.manifold B.manifold}
  {φ : A.manifold.carrier → B.manifold.carrier}
  {c : (Set.Icc (0 : ℝ) 1 × A.manifold.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- **The closed-up surface of a product is the boundary of a product.** -/
theorem exists_isProductBoundary
    (Φ : A.bounding.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ B.bounding.carrier)
    (hΦ : A.bounding.orientation.Preserves B.bounding.orientation Φ)
    (hΦ' : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (y : A.manifold.carrier),
      halfLineCoord t < ε → Φ (A.bounding.outCollar (t, y)) = B.bounding.outCollar (t, φ y))
    (hS : IsProduct S φ c) {K : BordismB (empty 1) (empty 1)}
    {iIn : A.bounding.carrier → K.carrier} {iS : S.carrier → K.carrier}
    {iOut : B.bounding.reverse.carrier → K.carrier}
    (hK : IsClosedUpSurface A.bounding S B.bounding K iIn iS iOut) :
    ∃ β₀ β₁ : ℝ × A.manifold.carrier → K.carrier,
      IsProductBoundary A.bounding K iIn (fun p => iOut (Φ p)) (fun q => iS (c q)) β₀ β₁ := by
  obtain ⟨G, a₁, a₂, cm, hG, hC, rfl, rfl⟩ := hK
  exact exists_isProductBoundary_of_isGluing Φ hΦ hΦ' hS hG hC

/-- **Products are 1-morphisms.**  Over a product surface whose outgoing end is read through `φ`
there is a 1-morphism which is a product over a diffeomorphism `Φ` of the bounding surfaces
extending `φ` and carrying collar to collar near the boundary. -/
theorem exists_hom_isProductOver
    (Φ : A.bounding.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ B.bounding.carrier)
    (hΦ : A.bounding.orientation.Preserves B.bounding.orientation Φ)
    (hΦ' : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (y : A.manifold.carrier),
      halfLineCoord t < ε → Φ (A.bounding.outCollar (t, y)) = B.bounding.outCollar (t, φ y))
    (hS : IsProduct S φ c) : ∃ h : Hom A B, h.bordism = S ∧ h.IsProductOver Φ := by
  obtain ⟨K, iIn, iS, iOut, hK⟩ := exists_isClosedUpSurface S
  obtain ⟨β₀, β₁, hP⟩ := exists_isProductBoundary Φ hΦ hΦ' hS hK
  obtain ⟨V, e, hd, h0, h1, hs⟩ := hP.exists_straightened
  have hcont_in : Continuous iIn := by
    obtain ⟨G, a₁, a₂, cm, hG, hC, rfl, -⟩ := hK
    exact hC.continuous_left.comp hG.continuous_left
  have hcont_top : Continuous fun p => iOut (Φ p) := by
    obtain ⟨G, a₁, a₂, cm, hG, hC, -, -⟩ := hK
    exact hC.continuous_right.comp Φ.continuous
  have hcont_side : Continuous fun q => iS (c q) := by
    obtain ⟨G, a₁, a₂, cm, hG, hC, -, rfl⟩ := hK
    exact hC.continuous_left.comp (hG.continuous_right.comp c.continuous)
  set i : K.carrier → V.carrier := fun k => V.targetCollar (halfLineMk 0, k)
  -- the projection of the boundary to the bounding surface
  set r : K.carrier → A.bounding.carrier := fun k => (e.symm (i k)).2
  have hcomp : IsComponentwise i := by
    have hside : ∀ u y, iS (c (u, y)) ∈ connectedComponent (iIn (A.bounding.outEnd y)) := by
      intro u y
      rw [show iIn (A.bounding.outEnd y) = iS (c (0, y)) from
        (hP.in_eq_side _ (0, y)).2 ⟨y, rfl, rfl⟩]
      have hsub := (hcont_side.comp (continuous_id.prodMk continuous_const :
        Continuous fun v : Icc (0 : ℝ) 1 => (v, y))).image_connectedComponent_subset 0
      exact hsub ⟨u, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, rfl⟩
    have key : ∀ k, k ∈ connectedComponent (iIn (r k)) := by
      intro k
      rcases hP.cover k with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨⟨u, y⟩, rfl⟩
      · have hrp : r (iIn p) = p := by simp [r, i, ← h0]
        rw [hrp]
        exact mem_connectedComponent
      · have hrp : r (iOut (Φ p)) = p := by simp [r, i, ← h1]
        rw [hrp]
        obtain ⟨y, hy⟩ := A.componentwise.1 p
        have e1 := hcont_top.image_connectedComponent_subset p ⟨_, hy, rfl⟩
        have e2 := hcont_in.image_connectedComponent_subset p ⟨_, hy, rfl⟩
        have e3 : iOut (Φ (A.bounding.outEnd y)) ∈
            connectedComponent (iIn (A.bounding.outEnd y)) := by
          rw [show iOut (Φ (A.bounding.outEnd y)) = iS (c (1, y)) from
            (hP.top_eq_side _ (1, y)).2 ⟨y, rfl, rfl⟩]
          exact hside 1 y
        show iOut (Φ p) ∈ _
        rw [connectedComponent_eq e2, connectedComponent_eq e3, ← connectedComponent_eq e1]
        exact mem_connectedComponent
      · have hrp : r (iS (c (u, y))) = A.bounding.outEnd y := by simp [r, i, ← hs]
        rw [hrp]
        exact hside u y
    refine ⟨fun w => ?_, fun x y hxy => ?_⟩
    · obtain ⟨⟨u, p⟩, rfl⟩ := e.surjective w
      refine ⟨iIn p, ?_⟩
      rw [show i (iIn p) = e (0, p) from (h0 p).symm]
      have hsub := (e.continuous.comp (continuous_id.prodMk continuous_const :
        Continuous fun v : Icc (0 : ℝ) 1 => (v, p))).image_connectedComponent_subset u
      exact hsub ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, rfl⟩
    · have h2 : r y ∈ connectedComponent (r x) :=
        (continuous_snd.comp e.symm.continuous).image_connectedComponent_subset (i x)
          ⟨i y, hxy, rfl⟩
      have h3 : iIn (r y) ∈ connectedComponent (iIn (r x)) :=
        hcont_in.image_connectedComponent_subset _ ⟨_, h2, rfl⟩
      rw [← connectedComponent_eq (key x), connectedComponent_eq h3]
      exact key y
  have hbd := boundary_eq_range_outEnd A.bounding
  exact ⟨⟨S, K, iIn, iS, iOut, hK, V, hcomp⟩, rfl,
    φ, c, e, hS, fun q hq => (hd q (by rwa [← hbd])).1, h0, h1, hs⟩

end CSig

end BordismB

end
