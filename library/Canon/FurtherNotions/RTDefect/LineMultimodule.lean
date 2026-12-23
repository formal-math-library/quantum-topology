/-
The multimodules of lines on surfaces with more regions.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.RegionInclusion
import Canon.Lemmas.FurtherNotions.RTDefect.SignedAction

/-!
# Lines on surfaces with more regions

The multimodule of a line lies in the product of the regions around the line.  The objects on a
surface with more regions lie in the product of all of them, to which the multimodule is carried.

## Main definitions

* `FurtherNotions.RTDefect.IsLineMultimodule A s a`: multimodules over algebras with signs.
* `FurtherNotions.RTDefect.lineMultimodule x hR`: the multimodule of the line `x` among the regions `R`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

/-- The actions `a` make the object `M` a **multimodule** over the algebras `A i` with the signs
`s`: every algebra or, if its sign is negative, its opposite acts, and any two of the actions
commute with respect to the braiding.

See more: cmrss-reshetikhin-turaev-tqfts p.15
See more: crs-orbifolds-reshetikhin-turaev p.13
Convention: the commuting actions of the first page, which together are an action of the product of the algebras in their order; opposite algebras and commuting actions use the braiding itself. -/
def IsLineMultimodule {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {n : ℕ}
    (A : Fin n → Mon B) (s : Fin n → ℤˣ) {M : B} (a : ∀ i, (A i).X ⊗ M ⟶ M) : Prop :=
  (∀ i, IsSignedAction (A i) (s i) (a i)) ∧ ∀ i j, i < j → BraidCommute (a i) (a j)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

section Inclusion

variable {S R : Finset ι} (hR : S ⊆ R)

/-- By the universal property of the product of the regions in `S` there is a braided linear functor
to the product of more regions that respects the regions, and any two are related by exactly one
monoidal isomorphism that respects this. -/
theorem exists_regionInclusion :
    ∃ (F : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier) (_ : F.Braided)
      (σ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F ≅ regionFunctor E R (hR h)),
      (∀ i h, NatTrans.IsMonoidal (σ i h).hom) ∧ F.Additive ∧ F.Linear k ∧
        ∀ (G : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier) [G.Braided] [G.Additive]
          [G.Linear k] (τ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ G ≅ regionFunctor E R (hR h)),
          (∀ i h, NatTrans.IsMonoidal (τ i h).hom) → ∃! κ : G ≅ F, NatTrans.IsMonoidal κ.hom ∧
            ∀ i h X, κ.hom.app ((regionFunctor E S h).obj X) ≫ (σ i h).hom.app X =
              (τ i h).hom.app X := by
  obtain ⟨F, hF, σ, hσ, h₁, h₂⟩ := exists_inclusion E hR
  exact ⟨F, hF, σ, hσ, h₁, h₂, fun G _ _ _ τ hτ => existsUnique_iso_inclusion E hR τ hτ σ hσ⟩

/-- This functor. -/
def regionInclusion : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier :=
  (exists_regionInclusion @E hR).choose

instance : (regionInclusion E hR).Braided :=
  (exists_regionInclusion @E hR).choose_spec.choose

instance : (regionInclusion E hR).Additive :=
  (exists_regionInclusion @E hR).choose_spec.choose_spec.choose_spec.2.1

instance : (regionInclusion E hR).Linear k :=
  (exists_regionInclusion @E hR).choose_spec.choose_spec.choose_spec.2.2.1

/-- It respects the regions. -/
def regionInclusionIso (i : ι) (h : i ∈ S) :
    regionFunctor E S h ⋙ regionInclusion E hR ≅ regionFunctor E R (hR h) :=
  (exists_regionInclusion @E hR).choose_spec.choose_spec.choose i h

theorem isMonoidal_regionInclusionIso (i : ι) (h : i ∈ S) :
    NatTrans.IsMonoidal (regionInclusionIso E hR i h).hom :=
  (exists_regionInclusion @E hR).choose_spec.choose_spec.choose_spec.1 i h

variable {i j : ι} (hi : i ∈ S) (hj : j ∈ S)

/-- It carries the algebras of the walls to those of the same walls, by exactly one isomorphism that
respects the objects `X ⊠ Y`. -/
theorem exists_wallInclusionIso :
    ∃ ω : wallFunctor P E S hi hj ⋙ regionInclusion E hR ≅ wallFunctor P E R (hR hi) (hR hj),
      NatTrans.IsMonoidal ω.hom ∧ ∀ ψ, ψ = ω.hom ↔ ∀ X Y,
        (regionInclusion E hR).map ((wallFunctorIso P E S hi hj).inv.app (X, Y)) ≫
            ψ.app ((P i j).pairing.obj (X, Y)) =
          Functor.OplaxMonoidal.δ (regionInclusion E hR) _ _ ≫
            ((regionInclusionIso E hR i hi).hom.app X ⊗ₘ
              (regionInclusionIso E hR j hj).hom.app Y) ≫
            (wallFunctorIso P E R (hR hi) (hR hj)).inv.app (X, Y) :=
  exists_wallFunctor_monoidalIso P E hR (regionInclusion E hR) (regionInclusionIso E hR)
    (isMonoidal_regionInclusionIso E hR) hi hj

/-- This isomorphism. -/
def wallInclusionIso :
    wallFunctor P E S hi hj ⋙ regionInclusion E hR ≅ wallFunctor P E R (hR hi) (hR hj) :=
  (exists_wallInclusionIso P E hR hi hj).choose

/-- It is monoidal. -/
theorem isMonoidal_wallInclusionIso : NatTrans.IsMonoidal (wallInclusionIso P E hR hi hj).hom :=
  (exists_wallInclusionIso P E hR hi hj).choose_spec.1

end Inclusion

variable {P E} (x : LineLabel P E) {R : Finset ι} (hR : loopRegions x.region ⊆ R)

/-- The multimodule of a line on a surface with the regions `R`: an object of the product of these
regions with actions of the algebras of all walls at the line, any two of which commute. Without
further regions, as for one modular category, it is the multimodule that labels the line:
`FurtherNotions.RTDefect.exists_iso_lineMultimodule_self`.

The label gives a multimodule in the product of the regions around the line.  It is carried along
the braided functor that respects the regions.  Any other such functor gives an isomorphic
multimodule (`FurtherNotions.RTDefect.exists_iso_lineMultimodule`).

See more: cmrss-reshetikhin-turaev-tqfts p.15
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: several modular categories, as KMRS allow: the object and the algebras lie in the product of those of the regions R, where the label's own multimodule is carried by a functor unique up to one isomorphism; an algebra acts by its opposite if the sign of the wall is negative. -/
def lineMultimodule :
    {M : Σ M : (regionProduct E R).carrier, ∀ i, ((wallFunctor P E R (hR (x.wall i).2.1)
        (hR (x.wall i).2.2)).mapMon.obj ⟨(x.wall i).1.surface.obj⟩).X ⊗ M ⟶ M //
      IsLineMultimodule _ x.sign M.2} where
  val := ⟨(regionInclusion E hR).obj x.obj, fun i =>
    (wallInclusionIso P E hR (x.wall i).2.1 (x.wall i).2.2).inv.app _ ▷ _ ≫
      Functor.LaxMonoidal.μ (regionInclusion E hR) _ x.obj ≫ (regionInclusion E hR).map (x.act i)⟩
  property :=
    ⟨fun i => have := isMonoidal_wallInclusionIso P E hR (x.wall i).2.1 (x.wall i).2.2
      isSignedAction_image x _ i _, fun _ _ h => braidCommute_image x _ h _ _⟩

end FurtherNotions.RTDefect

end
