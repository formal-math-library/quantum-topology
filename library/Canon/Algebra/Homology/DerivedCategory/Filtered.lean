import Canon.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.CategoryTheory.Localization.Construction

universe v u

open CategoryTheory Limits Opposite

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A finite decreasing filtration `X(i) = F^i K` (`i ∈ ℤ̄`) of the complex `K = X(-∞)`:
transition maps `F^j ⟶ F^i` (`i ≤ j`) are monomorphisms, `F^i = K` for `i ≤ a` and `F^i = 0`
for `i ≥ b` (finite overall, not merely degreewise).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
def IsFiniteFiltration : ObjectProperty (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) := fun X ↦
  (∀ ⦃i j : ℤ∞⦄ (h : i ≤ j), Mono (X.map (homOfLE h).op)) ∧
    ∃ a b : ℤ, (∀ i : ℤ∞, i ≤ ((a : WithTop ℤ) : ℤ∞) →
        IsIso (X.map (homOfLE (bot_le : ⊥ ≤ i)).op)) ∧
      ∀ i : ℤ∞, ((b : WithTop ℤ) : ℤ∞) ≤ i → IsZero (X.obj (op i))

/-- The category of finitely filtered complexes (morphisms: filtration-preserving chain maps).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev Filtered := (IsFiniteFiltration C).FullSubcategory

variable {C}

/-- The subquotient `F^i / F^j` (`i ≤ j`), functorial in the filtration.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
noncomputable def subquotient {i j : ℤ∞} (h : i ≤ j) :
    (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
  { obj := fun X ↦ Arrow.mk (X.map (homOfLE h).op)
    map := fun f ↦ Arrow.homMk (f.app _) (f.app _) } ⋙ Limits.coker _

/-- The graded piece `Gr^p = F^p / F^{p+1}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
noncomputable def gr (p : ℤ) : (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
  subquotient (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))

variable (C)

/-- Filtered quasi-isomorphisms: every `Gr^p f` is a quasi-isomorphism.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
def Filtered.quasiIso : MorphismProperty (Filtered C) := fun _ _ f ↦
  ∀ p : ℤ, QuasiIso ((gr p).map f.hom)

/-- Filtered complexes whose underlying complex `F^{-∞}K` satisfies `P` (`P` = bounded below,
above, or bounded gives `DF⁺`, `DF⁻`, `DFᵇ`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
def Filtered.restrict (P : ObjectProperty (CochainComplex C ℤ)) : ObjectProperty (Filtered C) :=
  fun X ↦ P (X.obj.obj (op ⊥))

/-- A finite bifiltration: `X(i, j) = F^i K ∩ G^j K`, mono transition maps, intersection
(pullback) squares, `F^i = K` resp. `G^j = K` for `i ≤ a` resp. `j ≤ a`, zero if `i ≥ b` or `j ≥ b`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
def IsFiniteBifiltration : ObjectProperty (ℤ∞ᵒᵖ ⥤ ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) := fun X ↦
  (∀ ⦃i i' : ℤ∞⦄ (h : i ≤ i') (j : ℤ∞), Mono ((X.map (homOfLE h).op).app (op j))) ∧
  (∀ (i : ℤ∞) ⦃j j' : ℤ∞⦄ (h : j ≤ j'), Mono ((X.obj (op i)).map (homOfLE h).op)) ∧
  (∀ ⦃i i' : ℤ∞⦄ (h : i ≤ i') ⦃j j' : ℤ∞⦄ (h' : j ≤ j'),
    IsPullback ((X.map (homOfLE h).op).app (op j')) ((X.obj (op i')).map (homOfLE h').op)
      ((X.obj (op i)).map (homOfLE h').op) ((X.map (homOfLE h).op).app (op j))) ∧
  ∃ a b : ℤ, (∀ i j : ℤ∞, i ≤ ((a : WithTop ℤ) : ℤ∞) →
      IsIso ((X.map (homOfLE (bot_le : ⊥ ≤ i)).op).app (op j))) ∧
    (∀ i j : ℤ∞, j ≤ ((a : WithTop ℤ) : ℤ∞) →
      IsIso ((X.obj (op i)).map (homOfLE (bot_le : ⊥ ≤ j)).op)) ∧
    ∀ i j : ℤ∞, ((b : WithTop ℤ) : ℤ∞) ≤ i ∨ ((b : WithTop ℤ) : ℤ∞) ≤ j →
      IsZero ((X.obj (op i)).obj (op j))

/-- The category of finitely bifiltered complexes.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev Bifiltered := (IsFiniteBifiltration C).FullSubcategory

/-- Bifiltered quasi-isomorphisms: every `Gr_F^p Gr_G^q f`, i.e. the map induced on
`X(p,q) / (X(p+1,q) + X(p,q+1))`, is a quasi-isomorphism.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
def Bifiltered.quasiIso : MorphismProperty (Bifiltered C) := fun X Y f ↦ ∀ p q : ℤ,
  let h₁ : ((p : WithTop ℤ) : ℤ∞) ≤ (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) :=
    WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
  let h₂ : ((q : WithTop ℤ) : ℤ∞) ≤ (((q + 1 : ℤ) : WithTop ℤ) : ℤ∞) :=
    WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
  QuasiIso (cokernel.map
    (biprod.desc ((X.obj.map (homOfLE h₁).op).app _) ((X.obj.obj _).map (homOfLE h₂).op))
    (biprod.desc ((Y.obj.map (homOfLE h₁).op).app _) ((Y.obj.obj _).map (homOfLE h₂).op))
    (biprod.map ((f.hom.app _).app _) ((f.hom.app _).app _)) ((f.hom.app _).app _)
    (by
      apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
        exact congr_app (f.hom.naturality _) _
      · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
        exact (f.hom.app _).naturality _))

/-- Filtered homotopy: a homotopy `f.app i ≃ g.app i` on every `F^i`, compatible with the
inclusions (`f - g = dH + Hd`, `H` of degree `-1` respecting the filtration).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
def Filtered.Homotopic : HomRel (Filtered C) := fun ⦃X Y⦄ f g ↦
  ∃ H : ∀ i, Homotopy (f.hom.app i) (g.hom.app i), ∀ ⦃i j : ℤ∞⦄ (h : i ≤ j) (p q : ℤ),
    (X.obj.map (homOfLE h).op).f p ≫ (H (op i)).hom p q =
      (H (op j)).hom p q ≫ (Y.obj.map (homOfLE h).op).f q

/-- Injective filtered models: bounded below, all `F^i` with injective components, and the
filtration split in each degree; objects of filtered complexes up to filtered homotopy.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
def Filtered.injectiveModel :
    ObjectProperty (CategoryTheory.Quotient (Filtered.Homotopic C)) := fun X ↦
  CochainComplex.plus C (X.as.obj.obj (op ⊥)) ∧ (∀ i n, Injective ((X.as.obj.obj i).X n)) ∧
    ∀ ⦃i j : ℤ∞⦄ (h : i ≤ j) (n : ℤ), IsSplitMono ((X.as.obj.map (homOfLE h).op).f n)

/-- Bifiltered homotopy: a homotopy `f(i, j) ≃ g(i, j)` on every `X(i, j)`, compatible with both
families of inclusions (`f - g = dH + Hd`, `H` of degree `-1` respecting both filtrations).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
def Bifiltered.Homotopic : HomRel (Bifiltered C) := fun ⦃X Y⦄ f g ↦
  ∃ H : ∀ i j, Homotopy ((f.hom.app i).app j) ((g.hom.app i).app j),
    (∀ ⦃i i' : ℤ∞⦄ (h : i ≤ i') (j : ℤ∞ᵒᵖ) (p q : ℤ),
      ((X.obj.map (homOfLE h).op).app j).f p ≫ (H (op i) j).hom p q =
        (H (op i') j).hom p q ≫ ((Y.obj.map (homOfLE h).op).app j).f q) ∧
    ∀ (i : ℤ∞ᵒᵖ) ⦃j j' : ℤ∞⦄ (h : j ≤ j') (p q : ℤ),
      ((X.obj.obj i).map (homOfLE h).op).f p ≫ (H i (op j)).hom p q =
        (H i (op j')).hom p q ≫ ((Y.obj.obj i).map (homOfLE h).op).f q

/-- Injective bifiltered models: bounded below, every `X(i, j)` with injective components, and
both filtrations split in each degree; objects of bifiltered complexes up to bifiltered homotopy.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-con-injective-models-d-d-fa-d-f-2a. -/
def Bifiltered.injectiveModel :
    ObjectProperty (CategoryTheory.Quotient (Bifiltered.Homotopic C)) := fun X ↦
  CochainComplex.plus C ((X.as.obj.obj (op ⊥)).obj (op ⊥)) ∧
    (∀ i j n, Injective (((X.as.obj.obj i).obj j).X n)) ∧
    (∀ ⦃i i' : ℤ∞⦄ (h : i ≤ i') (j : ℤ∞ᵒᵖ) (n : ℤ),
      IsSplitMono (((X.as.obj.map (homOfLE h).op).app j).f n)) ∧
    ∀ (i : ℤ∞ᵒᵖ) ⦃j j' : ℤ∞⦄ (h : j ≤ j') (n : ℤ),
      IsSplitMono (((X.as.obj.obj i).map (homOfLE h).op).f n)

end CochainComplex

open CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The filtered derived category `DFA`: filtered complexes localised at filtered
quasi-isomorphisms.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev FilteredDerivedCategory := (Filtered.quasiIso C).Localization

/-- `DF^P A`, localising the filtered complexes whose underlying complex satisfies `P`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev FilteredDerivedCategory.OfBound (P : ObjectProperty (CochainComplex C ℤ)) :=
  ((Filtered.quasiIso C).inverseImage (Filtered.restrict C P).ι).Localization

/-- `DF⁺A`. See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev FilteredDerivedCategory.Plus := FilteredDerivedCategory.OfBound C (CochainComplex.plus C)

/-- `DF⁻A`. See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev FilteredDerivedCategory.Minus :=
  FilteredDerivedCategory.OfBound C (fun K ↦ ∃ n : ℤ, K.IsStrictlyLE n)

/-- `DFᵇA`. See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev FilteredDerivedCategory.Bounded :=
  FilteredDerivedCategory.OfBound C (CochainComplex.bounded C)

/-- The bifiltered derived category `DF²A`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.1, unnumbered.
Catalogue: rt-def-filtered-derived-category-2. -/
abbrev BifilteredDerivedCategory := (Bifiltered.quasiIso C).Localization

/-- An increasing map `φ : ℤ̄ → ℤ̄` continuous at `±∞` (continuity at points of `ℤ` is
automatic): `φ(-∞) = lim φ(n)` as `n → -∞`, `φ(+∞) = lim φ(n)` as `n → +∞`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.6).
Catalogue: rt-con-reindexing-functor-phi-dfa. -/
structure FilteredDerivedCategory.Reindexing where
  /-- The increasing map. -/
  toOrderHom : ℤ∞ →o ℤ∞
  /-- Continuity at `-∞`: `φ(-∞) = inf_n φ(n)`. -/
  continuous_bot : ∀ c : ℤ∞, toOrderHom ⊥ < c → ∃ n : ℤ, toOrderHom ((n : WithTop ℤ) : ℤ∞) < c
  /-- Continuity at `+∞`: `φ(+∞) = sup_n φ(n)`. -/
  continuous_top : ∀ c : ℤ∞, c < toOrderHom ⊤ → ∃ n : ℤ, c < toOrderHom ((n : WithTop ℤ) : ℤ∞)

namespace FilteredDerivedCategory

variable {C}

/-- The reindexed filtration `i ↦ F^{φ(i)} / F^{φ(+∞)}` of `F^{φ(-∞)} / F^{φ(+∞)}`, as the
cokernel of `F^{φ(+∞)} ⟶ F^{φ(i)}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.6).
Catalogue: rt-con-reindexing-functor-phi-dfa. -/
noncomputable def reindexDiagram (φ : Reindexing) :
    (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) ⥤ (ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) :=
  { obj := fun X ↦ Arrow.mk (X := (Functor.const _).obj (X.obj (op (φ.toOrderHom ⊤))))
        (Y := φ.toOrderHom.monotone.functor.op ⋙ X)
        { app := fun i ↦ X.map (homOfLE (φ.toOrderHom.monotone le_top)).op
          naturality := fun _ _ _ ↦ by
            dsimp; rw [Category.id_comp, ← X.map_comp]; rfl }
    map := fun f ↦ Arrow.homMk ((Functor.const _).map (f.app _)) (Functor.whiskerLeft _ f) } ⋙
    Limits.coker _

end FilteredDerivedCategory
