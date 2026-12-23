/-
The collars and the boundary of a space glued from two bordisms.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.Orientation.Inversion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Collars and boundary of a glued space

Let `W₁ : BordismB M N` and `W₂ : BordismB N P`, and let `X` be a smooth manifold with maps
`j₁ : W₁ → X` and `j₂ : W₂ → X` which are local diffeomorphisms away from the common boundary
`N`, identify exactly the two copies of `N`, and cover `X`.  Then the in-collar of `W₁` and the
out-collar of `W₂`, followed by `j₁` and `j₂`, have all the properties of the collars of a
bordism from `M` to `P` on `X`, and they cut out the boundary of `X` as soon as the points of
`N` are interior points of `X`.

These are the fields of the glued bordism, stated for an arbitrary `X`.
-/

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : Type*} {j₁ : W₁.carrier → X} {j₂ : W₂.carrier → X}

/-- If `j₁` and `j₂` only identify points of the common boundary, then the in-collar of `W₁` and
the out-collar of `W₂` have disjoint images in the glued space. -/
theorem disjoint_range_comp_collars
    (heq : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y)) :
    Disjoint (range fun p => j₁ (W₁.inCollar p)) (range fun p => j₂ (W₂.outCollar p)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨y, hy, -⟩ := (heq _ _).1 hq.symm
  exact W₁.inCollar_ne_outCollar _ _ hy

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- If `j₁` is a local diffeomorphism off the outgoing boundary of `W₁`, then the in-collar of
`W₁` followed by `j₁` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_inCollar
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ fun p => j₁ (W₁.inCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W₁.isLocalDiffeomorph_inCollar p)
    (h₁ _ (W₁.inCollar_notMem_image_outCollar p _))

/-- If `j₂` is a local diffeomorphism off the incoming boundary of `W₂`, then the out-collar of
`W₂` followed by `j₂` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_outCollar
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ fun p => j₂ (W₂.outCollar p) :=
  fun p => IsLocalDiffeomorphAt.comp _ _ (W₂.isLocalDiffeomorph_outCollar p)
    (h₂ _ (W₂.outCollar_notMem_image_inCollar p _))

/-- If `j₁` is an orientation-preserving local diffeomorphism off the outgoing boundary of `W₁`,
then the in-collar of `W₁` followed by `j₁` preserves orientation. -/
theorem preserves_comp_inCollar [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w)
    (ho₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} → W₁.orientation.PreservesAt o j₁ w) :
    (halfLine.prod M.orientation).Preserves o fun p => j₁ (W₁.inCollar p) := fun p =>
  have hw := W₁.inCollar_notMem_image_outCollar p {p | p.1.1 0 = 0}
  Manifold.Orientation.PreservesAt.comp (ho₁ _ hw) (W₁.preserves_inCollar p)
    ((h₁ _ hw).mdifferentiableAt (by simp))
    ((W₁.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))

/-- If `j₂` is an orientation-preserving local diffeomorphism off the incoming boundary of `W₂`,
then the out-collar of `W₂` followed by `j₂` reverses orientation. -/
theorem reverses_comp_outCollar [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w)
    (ho₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} → W₂.orientation.PreservesAt o j₂ w) :
    (halfLine.prod P.orientation).Reverses o fun p => j₂ (W₂.outCollar p) := fun p =>
  have hw := W₂.outCollar_notMem_image_inCollar p {p | p.1.1 0 = 0}
  Manifold.Orientation.PreservesAt.comp (ho₂ _ hw).neg (W₂.reverses_outCollar p)
    ((h₂ _ hw).mdifferentiableAt (by simp))
    ((W₂.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))

/-- The boundary of a space glued from two bordisms, in which the points of the common boundary
`N` are interior points, consists of the incoming boundary of `W₁` and the outgoing boundary of
`W₂`. -/
theorem boundary_eq_of_isInteriorPoint_seam (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w)
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w)
    (hseam : ∀ y : N.carrier,
      (𝓡∂ (m + 1)).IsInteriorPoint (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)))) :
    (𝓡∂ (m + 1)).boundary X =
      (fun p => j₁ (W₁.inCollar p)) '' {p | p.1.1 0 = 0} ∪
        (fun p => j₂ (W₂.outCollar p)) '' {p | p.1.1 0 = 0} := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hzero : (Manifold.halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  ext x
  have hx : x ∈ range j₁ ∪ range j₂ := hcov ▸ mem_univ x
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · -- a point of the seam is an interior point, and lies on neither end of `X`
      obtain ⟨⟨t, y⟩, hq, rfl⟩ := hw
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hq
      constructor
      · intro hx
        exact absurd hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hseam y))
      · rintro (⟨p, -, hp⟩ | ⟨p, -, hp⟩)
        · exact absurd (hj₁ hp) (W₁.inCollar_ne_outCollar _ _)
        · obtain ⟨y', -, hy'⟩ := (heq _ _).1 hp.symm
          exact absurd hy'.symm (W₂.inCollar_ne_outCollar _ _)
    · have hiff := (h₁ w hw).isBoundaryPoint_iff h1
      change (𝓡∂ (m + 1)).IsBoundaryPoint (j₁ w) ↔ _
      rw [← hiff]
      change w ∈ (𝓡∂ (m + 1)).boundary W₁.carrier ↔ _
      rw [W₁.boundary_eq]
      constructor
      · rintro (⟨p, hp, rfl⟩ | h)
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact absurd h hw
      · rintro (⟨p, hp, hpw⟩ | ⟨p, -, hpw⟩)
        · exact Or.inl ⟨p, hp, hj₁ hpw⟩
        · obtain ⟨y, hy, -⟩ := (heq _ _).1 hpw.symm
          exact absurd ⟨(Manifold.halfLineMk 0, y), hzero, hy.symm⟩ hw
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, hq, rfl⟩ := hw
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 hq
      have hs : j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) =
          j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := ((heq _ _).2 ⟨y, rfl, rfl⟩).symm
      constructor
      · intro hx
        rw [hs] at hx
        exact absurd hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hseam y))
      · rintro (⟨p, -, hp⟩ | ⟨p, -, hp⟩)
        · obtain ⟨y', hy', -⟩ := (heq _ _).1 hp
          exact absurd hy' (W₁.inCollar_ne_outCollar _ _)
        · exact absurd (hj₂ hp).symm (W₂.inCollar_ne_outCollar _ _)
    · have hiff := (h₂ w hw).isBoundaryPoint_iff h1
      change (𝓡∂ (m + 1)).IsBoundaryPoint (j₂ w) ↔ _
      rw [← hiff]
      change w ∈ (𝓡∂ (m + 1)).boundary W₂.carrier ↔ _
      rw [W₂.boundary_eq]
      constructor
      · rintro (h | ⟨p, hp, rfl⟩)
        · exact absurd h hw
        · exact Or.inr ⟨p, hp, rfl⟩
      · rintro (⟨p, -, hpw⟩ | ⟨p, hp, hpw⟩)
        · obtain ⟨y, -, hy⟩ := (heq _ _).1 hpw
          exact absurd ⟨(Manifold.halfLineMk 0, y), hzero, hy.symm⟩ hw
        · exact Or.inr ⟨p, hp, hj₂ hpw⟩

/-- A point of the common boundary `N` is an interior point of the glued space as soon as the
bicollar of `N` is a local diffeomorphism there. -/
theorem isInteriorPoint_seam_of_bicollar {y : N.carrier}
    (hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂)
      (0, y)) :
    (𝓡∂ (m + 1)).IsInteriorPoint (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := by
  have hb0 : j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = bicollar W₁ W₂ j₁ j₂ (0, y) := by
    simp [bicollar]
  rw [hb0]
  exact (hb.isInteriorPoint_iff (by simp)).1
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod (𝓡 m)))

/-- The boundary of a space glued from two bordisms along a smooth bicollar consists of the
incoming boundary of `W₁` and the outgoing boundary of `W₂`. -/
theorem boundary_eq_of_bicollar (hj₁ : Injective j₁) (hj₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w)
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w)
    (hb : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar W₁ W₂ j₁ j₂) (0, y)) :
    (𝓡∂ (m + 1)).boundary X =
      (fun p => j₁ (W₁.inCollar p)) '' {p | p.1.1 0 = 0} ∪
        (fun p => j₂ (W₂.outCollar p)) '' {p | p.1.1 0 = 0} :=
  boundary_eq_of_isInteriorPoint_seam hj₁ hj₂ hcov heq h₁ h₂
    fun y => isInteriorPoint_seam_of_bicollar (hb y)

end BordismB
