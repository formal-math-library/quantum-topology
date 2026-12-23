import Canon.Lemmas.FareySet.Holonomy

/-!
# Equivariance of the holonomy of diagonal exchanges

A family `Φ` of isomorphisms between the objects of the triangulations that is compatible with
composition is determined by its values at diagonal exchanges and re-indexings
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`). Hence it commutes with any
transformation of the triangulations that commutes with those values, and under an action of a
monoid it gives a representation on the object of each triangulation, as for the mapping class
group.

## Main results

* `FareySet.IdealTriangulation.holonomy_natural`: the commutation.
* `FareySet.IdealTriangulation.holonomy_mul`: the representation of a monoid.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

universe v w

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*} [Finite ι]
  {𝒞 : Type v} [Category.{w} 𝒞] {ob : IdealTriangulation G p cusp ι → 𝒞}
  {Φ : ∀ T T' : IdealTriangulation G p cusp ι, ob T ≅ ob T'}

/-- A transformation `F` of the triangulations with isomorphisms `e` that commute with the
holonomy of every diagonal exchange and every re-indexing commutes with every holonomy. -/
theorem holonomy_natural (hΦ : ∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'')
    {F : IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι}
    (e : ∀ T, ob T ≅ ob (F T))
    (hflip : ∀ T T' i, T.IsFlip T' i → Φ T T' ≪≫ e T' = e T ≪≫ Φ (F T) (F T'))
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι),
      Φ T (T.reindex α) ≪≫ e (T.reindex α) = e T ≪≫ Φ (F T) (F (T.reindex α)))
    (T T' : IdealTriangulation G p cusp ι) : Φ T T' ≪≫ e T' = e T ≪≫ Φ (F T) (F T') := by
  have comp : ∀ A B D : IdealTriangulation G p cusp ι,
      Φ A B ≪≫ e B = e A ≪≫ Φ (F A) (F B) → Φ B D ≪≫ e D = e B ≪≫ Φ (F B) (F D) →
      Φ A D ≪≫ e D = e A ≪≫ Φ (F A) (F D) := by
    intro A B D h h'
    rw [← hΦ A B D, Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc, hΦ]
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  have key : Φ T (T'.reindex α) ≪≫ e (T'.reindex α) = e T ≪≫ Φ (F T) (F (T'.reindex α)) := by
    generalize T'.reindex α = U at hα ⊢
    induction hα with
    | refl =>
      have := hre T 1
      rwa [reindex_one] at this
    | @tail A B _ hAB ih =>
      obtain ⟨i, hi⟩ := hAB
      exact comp _ _ _ ih (hflip A B i hi)
  refine comp _ _ _ key ?_
  have := hre (T'.reindex α) α⁻¹
  rwa [reindex_reindex, mul_inv_cancel, reindex_one] at this

/-- Under an action of a monoid `M` with compatible isomorphisms `e φ T : ob T ≅ ob (φ • T)` that
commute with the holonomies, `φ ↦ e φ T ≪≫ Φ (φ • T) T` is multiplicative. -/
theorem holonomy_mul (hΦ : ∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'') {M : Type*} [Monoid M]
    [MulAction M (IdealTriangulation G p cusp ι)]
    (e : ∀ (φ : M) (T : IdealTriangulation G p cusp ι), ob T ≅ ob (φ • T))
    (hflip : ∀ (φ : M) T T' i, T.IsFlip T' i →
      Φ T T' ≪≫ e φ T' = e φ T ≪≫ Φ (φ • T) (φ • T'))
    (hre : ∀ (φ : M) (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι),
      Φ T (T.reindex α) ≪≫ e φ (T.reindex α) = e φ T ≪≫ Φ (φ • T) (φ • T.reindex α))
    (φ ψ : M) (T : IdealTriangulation G p cusp ι)
    (hmul : e (φ * ψ) T ≪≫ eqToIso (congrArg ob (mul_smul φ ψ T)) = e ψ T ≪≫ e φ (ψ • T)) :
    e (φ * ψ) T ≪≫ Φ ((φ * ψ) • T) T =
      (e ψ T ≪≫ Φ (ψ • T) T) ≪≫ e φ T ≪≫ Φ (φ • T) T := by
  have nat := holonomy_natural hΦ (e φ) (hflip φ) (hre φ) (ψ • T) T
  have cast : ∀ (A B : IdealTriangulation G p cusp ι) (h : A = B),
      eqToIso (congrArg ob h) ≪≫ Φ B T = Φ A T := by
    rintro A B rfl
    simp
  calc e (φ * ψ) T ≪≫ Φ ((φ * ψ) • T) T
      = (e ψ T ≪≫ e φ (ψ • T)) ≪≫ Φ (φ • ψ • T) T := by
        rw [← hmul, Iso.trans_assoc, cast _ _ (mul_smul φ ψ T)]
    _ = e ψ T ≪≫ e φ (ψ • T) ≪≫ Φ (φ • ψ • T) (φ • T) ≪≫ Φ (φ • T) T := by
        rw [Iso.trans_assoc, hΦ]
    _ = (e ψ T ≪≫ Φ (ψ • T) T) ≪≫ e φ T ≪≫ Φ (φ • T) T := by
        rw [← Iso.trans_assoc (e φ (ψ • T)), ← nat]
        simp only [Iso.trans_assoc]

end IdealTriangulation

end FareySet
