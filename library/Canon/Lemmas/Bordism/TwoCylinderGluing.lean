/-
The cylinder over a gluing of two bordisms, cut along the cylinder over the seam.
-/
import Canon.Bordism.TwoCylinder
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The cylinder over a gluing

Let the bordism `A` be a gluing of the bordisms `S` and `S'` along `N`, through the maps
`a₁ : S → A` and `a₂ : S' → A`.  The cylinder `[0, 1] × A` is then made of the cylinders
`[0, 1] × S` and `[0, 1] × S'`, through the maps `id × a₁` and `id × a₂`; the two pieces meet
along `[0, 1] × N`.  This file proves the properties of these two maps which make the cylinder
over `A` a horizontal gluing of the cylinders over `S` and `S'`.

## Main results

* `BordismB.IsGluing.prodMap_eq_prodMap_iff`: the two pieces meet exactly along `[0, 1] × N`.
* `BordismB.IsGluing.isLocalDiffeomorphAt_prodMap_left`, `preservesAt_prodMap_left` and the
  same on the right: off `[0, 1] × N` the two maps are orientation-preserving local
  diffeomorphisms.
* `BordismB.IsGluing.isLocalDiffeomorphAt_cylinder_bicollar`: the collars of the side
  `[0, 1] × N` in the two cylinders make a two-sided collar in the cylinder over `A`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N P}
  {A : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}

namespace TwoBordism

/-- The points of the side over `N` of the cylinder over a bordism `S` from `M` to `N` are the
points of `[0, 1] × S` whose second coordinate lies in the outgoing boundary of `S`. -/
theorem image_cylinder_outCollar (S : BordismB M N) :
    (cylinder S).outCollar '' {p | p.1.1 0 = 0} =
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ (S.outCollar '' {p | p.1.1 0 = 0}) :=
  image_sideCollar_comp (cylinderDiffeomorph N) S.outCollar

/-- The points of the side over `M` of the cylinder over a bordism `S` from `M` to `N` are the
points of `[0, 1] × S` whose second coordinate lies in the incoming boundary of `S`. -/
theorem image_cylinder_inCollar (S : BordismB M N) :
    (cylinder S).inCollar '' {p | p.1.1 0 = 0} =
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ (S.inCollar '' {p | p.1.1 0 = 0}) :=
  image_sideCollar_comp (cylinderDiffeomorph M) S.inCollar

end TwoBordism

namespace IsGluing

variable (h : IsGluing S S' A a₁ a₂)
include h

/-- In the cylinder over a gluing `A` of `S` and `S'`, the images of the cylinders over `S` and
over `S'` meet exactly along the side `[0, 1] × N`. -/
theorem prodMap_eq_prodMap_iff (q : Icc (0 : ℝ) 1 × S.carrier) (q' : Icc (0 : ℝ) 1 × S'.carrier) :
    Prod.map id a₁ q = Prod.map id a₂ q' ↔ ∃ y : (BordismB.cylinder N).carrier,
      q = (TwoBordism.cylinder S).outCollar (Manifold.halfLineMk 0, y) ∧
        q' = (TwoBordism.cylinder S').inCollar (Manifold.halfLineMk 0, y) := by
  constructor
  · intro hq
    have h1 : q.1 = q'.1 := congrArg Prod.fst hq
    have h2 : a₁ q.2 = a₂ q'.2 := congrArg Prod.snd hq
    obtain ⟨y, hy, hy'⟩ := (h.eq_iff q.2 q'.2).1 h2
    refine ⟨(cylinderDiffeomorph N).symm (q.1, y), ?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · show q.1 = ((cylinderDiffeomorph N) ((cylinderDiffeomorph N).symm (q.1, y))).1
        rw [Diffeomorph.apply_symm_apply]
      · show q.2 = S.outCollar (Manifold.halfLineMk 0,
          ((cylinderDiffeomorph N) ((cylinderDiffeomorph N).symm (q.1, y))).2)
        rw [Diffeomorph.apply_symm_apply]
        exact hy
    · refine Prod.ext ?_ ?_
      · show q'.1 = ((cylinderDiffeomorph N) ((cylinderDiffeomorph N).symm (q.1, y))).1
        rw [Diffeomorph.apply_symm_apply]
        exact h1.symm
      · show q'.2 = S'.inCollar (Manifold.halfLineMk 0,
          ((cylinderDiffeomorph N) ((cylinderDiffeomorph N).symm (q.1, y))).2)
        rw [Diffeomorph.apply_symm_apply]
        exact hy'
  · rintro ⟨y, rfl, rfl⟩
    refine Prod.ext rfl ?_
    exact (h.eq_iff _ _).2 ⟨(cylinderDiffeomorph N y).2, rfl, rfl⟩

/-- The images of the cylinders over `S` and over `S'` cover the cylinder over a gluing of `S`
and `S'`. -/
theorem range_prodMap_union :
    range (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) a₁) ∪
      range (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) a₂) = univ := by
  refine eq_univ_of_forall fun q => ?_
  have hq : q.2 ∈ range a₁ ∪ range a₂ := h.range_union ▸ mem_univ q.2
  rcases hq with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨(q.1, w), Prod.ext rfl hw⟩
  · exact Or.inr ⟨(q.1, w), Prod.ext rfl hw⟩

/-- Off the side `[0, 1] × N`, the map from the cylinder over `S` to the cylinder over a gluing
of `S` and `S'` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_left (q : Icc (0 : ℝ) 1 × S.carrier)
    (hq : q ∉ (TwoBordism.cylinder S).outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map id a₁) q := by
  have hq2 : q.2 ∉ S.outCollar '' {p | p.1.1 0 = 0} := fun hmem =>
    hq (by rw [TwoBordism.image_cylinder_outCollar]; exact ⟨mem_univ _, hmem⟩)
  exact IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph q.1)
    (h.isLocalDiffeomorphAt_left q.2 hq2)

/-- Off the side `[0, 1] × N`, the map from the cylinder over `S'` to the cylinder over a gluing
of `S` and `S'` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_right (q : Icc (0 : ℝ) 1 × S'.carrier)
    (hq : q ∉ (TwoBordism.cylinder S').inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map id a₂) q := by
  have hq2 : q.2 ∉ S'.inCollar '' {p | p.1.1 0 = 0} := fun hmem =>
    hq (by rw [TwoBordism.image_cylinder_inCollar]; exact ⟨mem_univ _, hmem⟩)
  exact IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph q.1)
    (h.isLocalDiffeomorphAt_right q.2 hq2)

/-- Off the side `[0, 1] × N`, the map from the cylinder over `S` to the cylinder over a gluing
of `S` and `S'` preserves the product orientations. -/
theorem preservesAt_prodMap_left (q : Icc (0 : ℝ) 1 × S.carrier)
    (hq : q ∉ (TwoBordism.cylinder S).outCollar '' {p | p.1.1 0 = 0}) :
    ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod A.orientation) (Prod.map id a₁) q := by
  have hq2 : q.2 ∉ S.outCollar '' {p | p.1.1 0 = 0} := fun hmem =>
    hq (by rw [TwoBordism.image_cylinder_outCollar]; exact ⟨mem_univ _, hmem⟩)
  exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
    (h.preservesAt_left q.2 hq2) mdifferentiableAt_id
    ((h.isLocalDiffeomorphAt_left q.2 hq2).mdifferentiableAt (by simp))

/-- Off the side `[0, 1] × N`, the map from the cylinder over `S'` to the cylinder over a gluing
of `S` and `S'` preserves the product orientations. -/
theorem preservesAt_prodMap_right (q : Icc (0 : ℝ) 1 × S'.carrier)
    (hq : q ∉ (TwoBordism.cylinder S').inCollar '' {p | p.1.1 0 = 0}) :
    ((Manifold.Orientation.icc 0 1).prod S'.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod A.orientation) (Prod.map id a₂) q := by
  have hq2 : q.2 ∉ S'.inCollar '' {p | p.1.1 0 = 0} := fun hmem =>
    hq (by rw [TwoBordism.image_cylinder_inCollar]; exact ⟨mem_univ _, hmem⟩)
  exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
    (h.preservesAt_right q.2 hq2) mdifferentiableAt_id
    ((h.isLocalDiffeomorphAt_right q.2 hq2).mdifferentiableAt (by simp))

/-- In the cylinder over a gluing of `S` and `S'`, the collar of the side `[0, 1] × N` of the
cylinder over `S` and the collar of the same side of the cylinder over `S'` make a two-sided
collar: the map which sends `(s, y)` to the point of the first collar at `(-s, y)` when `s ≤ 0`
and to the point of the second collar at `(s, y)` when `0 < s` is a local diffeomorphism at
the points `(0, y)`. -/
theorem isLocalDiffeomorphAt_cylinder_bicollar (y : (BordismB.cylinder N).carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun p : ℝ × (BordismB.cylinder N).carrier =>
        if p.1 ≤ 0 then
          Prod.map id a₁ ((TwoBordism.cylinder S).outCollar (Manifold.halfLineMk (-p.1), p.2))
        else Prod.map id a₂ ((TwoBordism.cylinder S').inCollar (Manifold.halfLineMk p.1, p.2)))
      (0, y) := by
  -- the chart of the side, then the rearrangement `ℝ × ([0, 1] × N) ≃ [0, 1] × (ℝ × N)`
  have hfun : (fun p : ℝ × (BordismB.cylinder N).carrier =>
      if p.1 ≤ 0 then
        Prod.map id a₁ ((TwoBordism.cylinder S).outCollar (Manifold.halfLineMk (-p.1), p.2))
      else Prod.map id a₂ ((TwoBordism.cylinder S').inCollar (Manifold.halfLineMk p.1, p.2))) =
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (bicollar S S' a₁ a₂) ∘
        prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 m) N.carrier) ∘
        Prod.map (id : ℝ → ℝ) (cylinderDiffeomorph N) := by
    funext p
    by_cases hp : p.1 ≤ 0
    · rw [if_pos hp]
      refine Prod.ext rfl ?_
      show a₁ (S.outCollar (Manifold.halfLineMk (-p.1), (cylinderDiffeomorph N p.2).2)) =
        bicollar S S' a₁ a₂ (p.1, (cylinderDiffeomorph N p.2).2)
      rw [bicollar, if_pos hp]
    · rw [if_neg hp]
      refine Prod.ext rfl ?_
      show a₂ (S'.inCollar (Manifold.halfLineMk p.1, (cylinderDiffeomorph N p.2).2)) =
        bicollar S S' a₁ a₂ (p.1, (cylinderDiffeomorph N p.2).2)
      rw [bicollar, if_neg hp]
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
      (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) ∞
      (Prod.map (id : ℝ → ℝ) (cylinderDiffeomorph N)) (0, y) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (cylinderDiffeomorph N).isLocalDiffeomorph (0, y)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (bicollar S S' a₁ a₂) ∘
        prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 m) N.carrier)
      (Prod.map (id : ℝ → ℝ) (cylinderDiffeomorph N) (0, y)) := by
    rw [Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
    exact IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _)
      (h.isLocalDiffeomorphAt_bicollar (cylinderDiffeomorph N y).2)
  rw [hfun]
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (Icc (0 : ℝ) 1 × A.carrier) h1 h2

/-- Near the boundary, the collar of the side over `M` of the cylinder over a gluing of `S` and
`S'` is the collar of the side over `M` of the cylinder over `S`. -/
theorem exists_cylinder_inCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      Prod.map id a₁ ((TwoBordism.cylinder S).inCollar p) = (TwoBordism.cylinder A).inCollar p := by
  obtain ⟨ε, hε, hcol⟩ := h.exists_inCollar
  exact ⟨ε, hε, fun p hp => Prod.ext rfl (hcol (p.1, (cylinderDiffeomorph M p.2).2) hp)⟩

/-- Near the boundary, the collar of the side over `P` of the cylinder over a gluing of `S` and
`S'` is the collar of the side over `P` of the cylinder over `S'`. -/
theorem exists_cylinder_outCollar : ∃ ε : ℝ, 0 < ε ∧
    ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
      Prod.map id a₂ ((TwoBordism.cylinder S').outCollar p) =
        (TwoBordism.cylinder A).outCollar p := by
  obtain ⟨ε, hε, hcol⟩ := h.exists_outCollar
  exact ⟨ε, hε, fun p hp => Prod.ext rfl (hcol (p.1, (cylinderDiffeomorph P p.2).2) hp)⟩

end IsGluing

end BordismB
