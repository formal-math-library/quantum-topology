import Canon.Lemmas.NormalSurfaces.SeifertBase.BaseCurves
import Canon.Other.Proofs.CharacterVariety.AssociatedSurface

/-!
# The group of the space of fibres of a Seifert piece

Over the complement of half discs round the exceptional points the group of a piece is, modulo
the fibre, free, and each half disc contributes a finite cyclic factor.  The data recorded here
are what is used about that: the universal property, the group over the outer region, and the
shape of the classes of paths that run along the edge past one half disc.

## Main definitions

* `Manifold3.BasePresentation`: the data.
-/

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X]

/-- The group of the space of fibres of `S` at `x` as a free product of a free group, over the
outer region, and finite cyclic groups, one for each half disc. -/
structure BasePresentation (S : Manifold3.SeifertFibration X) (x : X) where
  /-- The number of half discs. -/
  r : ℕ
  /-- The half plane in the space of fibres. -/
  j : HalfPlane → Quotient S.fibres
  /-- It is embedded. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- The exceptional points are those over the centres. -/
  exceptional_eq : exceptional S = range (j ∘ cone (r := r))
  /-- Exactly the points off the edge of the half plane lie under interior points. -/
  mem_baseInterior_iff : ∀ z : HalfPlane, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im
  /-- The base point lies over the outer region. -/
  outer_mem : S.fibreMk x ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ
  /-- The class of the fibre. -/
  fibre : FundamentalGroup X x
  /-- It is an orbit class. -/
  isOrbitClass : TorusFamily.IsOrbitClass S fibre
  /-- Its powers form a normal subgroup. -/
  normal : (Subgroup.zpowers fibre).Normal
  /-- It has infinite order. -/
  not_isOfFinOrder : ¬ IsOfFinOrder fibre
  /-- The rank of the free part. -/
  rank : ℕ
  /-- The free part. -/
  free : FreeGroup (Fin rank) →* FundamentalGroup X x ⧸ Subgroup.zpowers fibre
  /-- It is embedded. -/
  injective_free : Function.Injective free
  /-- It is what lies over the outer region. -/
  range_free : free.range = (Canon.CharacterVariety.pi1Image
    (S.fibreMk ⁻¹' (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ) ⟨x, outer_mem⟩
    (Path.refl x)).map (QuotientGroup.mk' (Subgroup.zpowers fibre))
  /-- The generators of the cyclic factors. -/
  rotation : Fin r → FundamentalGroup X x ⧸ Subgroup.zpowers fibre
  /-- Their orders. -/
  order : Fin r → ℕ
  /-- The orders are positive. -/
  order_pos : ∀ k, 0 < order k
  /-- The orders are those of the generators. -/
  rotation_pow : ∀ k, rotation k ^ order k = 1
  /-- The free part and the cyclic factors generate. -/
  closure_eq : Subgroup.closure (range free ∪ range rotation) = ⊤
  /-- The universal property. -/
  exists_hom : ∀ (G : Type) [Group G] (f : FreeGroup (Fin rank) →* G) (C : Fin r → G),
    (∀ k, C k ^ order k = 1) →
      ∃ φ : FundamentalGroup X x ⧸ Subgroup.zpowers fibre →* G,
        φ.comp free = f ∧ ∀ k, φ (rotation k) = C k
  /-- Past one half disc along the edge a path turns by one power of its generator. -/
  exists_eq_of_edge : ∀ (k : Fin r) (y y' : X) (p : Path x y) (l : Path y y') (p' : Path x y'),
    (∀ t, S.fibreMk (p t) ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ) →
    (∀ t, S.fibreMk (p' t) ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ) →
    (∀ (t : unitInterval) (z : HalfPlane),
      (z : ℂ) = (((k : ℕ) : ℝ) - 1 / 2 + t : ℝ) → S.fibreMk (l t) = j z) →
    ∃ (a b : FreeGroup (Fin rank)) (e : ℤ),
      QuotientGroup.mk' (Subgroup.zpowers fibre)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans l).trans p'.symm))) =
          free a * rotation k ^ e * free b

end Manifold3

end
