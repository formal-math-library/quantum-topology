import Canon.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

open SSet.modelCategoryQuillen in
/-- A level cofibration: every `fₙ : Xₙ → Yₙ` is a cofibration (monomorphism) of simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(2).
See more: Schwede, Symmetric spectra, Definition 5.41.
Catalogue: ht-def-levelwise-cofibration. -/
def levelCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Cofibration (Hom.app f n)

open SSet.modelCategoryQuillen in
/-- A level trivial cofibration: every `fₙ` is a trivial cofibration of simplicial sets, a
cofibration that is a weak equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(2).
See more: Schwede, Symmetric spectra, Definition 5.41.
Catalogue: ht-def-levelwise-cofibration. -/
def levelTrivialCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Cofibration (Hom.app f n) ∧ SSet.IsWeakEquivalence (Hom.app f n)

/-- A level acyclic cofibration: a level cofibration that is a level equivalence (every `fₙ` a
weak equivalence of simplicial sets).
See more: Schwede, Symmetric spectra, p. 100, unnumbered (between Proposition 5.44 and
Proposition 5.45).
Catalogue: ht-def-level-acyclic-cofibration-of-symmetric-spectra. -/
def levelAcyclicCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  levelCofibrations ⊓ fun _ _ f => ∀ n, SSet.IsWeakEquivalence (Hom.app f n)

namespace HalfSmashHom

variable {U V X Y Z : SSet.SymmetricSpectrum.{u}} {K : SSet.{u}}

/-- `X ∧ K₊ → Y → Z`, a map `H : X ∧ K₊ → Y` followed by a map `m : Y → Z` of spectra.
See more: Hovey–Shipley–Smith, Symmetric spectra, Construction 3.1.7.
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
def comp (H : HalfSmashHom X K Y) (m : Y ⟶ Z) : HalfSmashHom X K Z where
  app n := H.app n ≫ Hom.app m n
  base n := by rw [reassoc_of% (H.base n), Hom.base m n]
  act n γ := by rw [reassoc_of% (H.act n γ), Hom.act m n γ, Category.assoc]
  σ n := by
    rw [comp_whiskerRight, Category.assoc, ← Hom.σ m n, reassoc_of% (H.σ n)]

/-- `X ∧ K₊ → X → Y`, the projection followed by `f : X → Y`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Construction 3.1.7.
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
def ofHom (f : X ⟶ Y) (K : SSet.{u}) : HalfSmashHom X K Y where
  app n := fst _ _ ≫ Hom.app f n
  base n := by rw [whiskerRight_fst_assoc, Hom.base f n, toUnit_unique (fst _ _) (toUnit _)]
  act n γ := by rw [whiskerRight_fst_assoc, Hom.act f n γ, Category.assoc]
  σ n := by
    have e : fst (X.X n) K ▷ Δ[1] = lift (fst _ _ ≫ fst _ _) (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [whiskerRight_fst, whiskerRight_snd, lift_fst, lift_snd]
    rw [comp_whiskerRight, Category.assoc, ← Hom.σ f n, e, whiskerRight_fst_assoc, lift_fst_assoc]

/-- `H ∘ (f ∧ K₊) : U ∧ K₊ → X`, precomposition of `H : V ∧ K₊ → X` with `f : U → V`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.7.
Catalogue: ht-con-the-simplicial-corner-map-map-f-g-for-symmetric-spectra. -/
def precomp (f : U ⟶ V) (H : HalfSmashHom V K X) : HalfSmashHom U K X where
  app n := (Hom.app f n ▷ K) ≫ H.app n
  base n := by rw [← comp_whiskerRight_assoc, Hom.base f n, H.base n]
  act n γ := by
    rw [← comp_whiskerRight_assoc, Hom.act f n γ, comp_whiskerRight_assoc, H.act n γ,
      Category.assoc]
  σ n := by
    have e : ((Hom.app f n ▷ K) ▷ Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
        (fst _ _ ≫ snd _ _) = lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
          ((Hom.app f n ▷ Δ[1]) ▷ K) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [comp_lift, whiskerRight_fst_assoc, whiskerRight_fst, whiskerRight_snd,
          lift_fst, lift_snd, lift_whiskerRight, Category.assoc]
    rw [comp_whiskerRight, Category.assoc, H.σ n, ← comp_whiskerRight_assoc (U.σ n), Hom.σ f n,
      comp_whiskerRight_assoc, reassoc_of% e]

end HalfSmashHom

/-- The mapping cylinder `Mf` of `f : X → Y`: the pushout in `Sp^Σ` of `f` and
`X ∧ i₀ : X = X ∧ Δ[0]₊ → X ∧ Δ[1]₊`, with pushout maps `inr : Y → Mf` and
`cyl : X ∧ Δ[1]₊ → Mf`: every pair `b : Y → Z`, `c : X ∧ Δ[1]₊ → Z` with
`c ∘ (X ∧ i₀) = b ∘ f` factors through a unique `Mf → Z`. Levelwise it is the reduced cylinder.
See more: Hovey–Shipley–Smith, Symmetric spectra, Construction 3.1.7.
See more: Schwede, Symmetric spectra, p. 101, prose (proof of Proposition 5.50).
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
structure MappingCylinder {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) where
  /-- The cylinder spectrum `Mf`. -/
  spectrum : SSet.SymmetricSpectrum.{u}
  /-- The pushout map `inr : Y → Mf`. -/
  inr : Y ⟶ spectrum
  /-- The pushout map `cyl : X ∧ Δ[1]₊ → Mf`. -/
  cyl : HalfSmashHom X Δ[1] spectrum
  /-- The square commutes: `cyl ∘ (X ∧ i₀) = inr ∘ f`. -/
  w (n : ℕ) : ι₀ ≫ cyl.app n = Hom.app f n ≫ Hom.app inr n
  /-- The square is a pushout in `Sp^Σ`. -/
  isPushout (Z : SSet.SymmetricSpectrum.{u}) (g : Y ⟶ Z) (s : HalfSmashHom X Δ[1] Z)
    (h : ∀ n, ι₀ ≫ s.app n = Hom.app f n ≫ Hom.app g n) :
    ∃! m : spectrum ⟶ Z, inr ≫ m = g ∧ cyl.comp m = s

namespace MappingCylinder

variable {X Y : SSet.SymmetricSpectrum.{u}} {f : X ⟶ Y}

/-- The front inclusion `i = cyl ∘ (X ∧ i₁) : X → Mf`, the free end of the cylinder.
See more: Hovey–Shipley–Smith, Symmetric spectra, Construction 3.1.7.
See more: Schwede, Symmetric spectra, p. 101, prose (proof of Proposition 5.50).
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
noncomputable def incl (M : MappingCylinder f) : X ⟶ M.spectrum where
  app n := ι₁ ≫ M.cyl.app n
  base n := by
    rw [← ι₁_comp_assoc, M.cyl.base n, ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (𝟙 _),
      Category.id_comp]
  act n γ := by rw [← ι₁_comp_assoc, M.cyl.act n γ, Category.assoc]
  σ n := by
    have e : (ι₁ ▷ Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) =
        (ι₁ : X.X n ⊗ Δ[1] ⟶ _) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [ι₁, Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_lift,
          whiskerRight_fst_assoc, lift_fst, Category.comp_id, whiskerRight_snd, lift_fst_snd,
          lift_snd, comp_const]
    rw [comp_whiskerRight, Category.assoc, M.cyl.σ n, reassoc_of% e, ι₁_comp_assoc]

/-- The retraction `r : Mf → Y`, induced by `id_Y` and `X ∧ Δ[1]₊ → X → Y`; `f = r ∘ i`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Construction 3.1.7.
See more: Schwede, Symmetric spectra, p. 101, prose (proof of Proposition 5.50).
Catalogue: ht-con-mapping-cylinder-of-a-morphism-of-symmetric-spectra. -/
noncomputable def retraction (M : MappingCylinder f) : M.spectrum ⟶ Y :=
  (M.isPushout Y (𝟙 Y) (.ofHom f Δ[1]) fun n => by
    change ι₀ ≫ fst _ _ ≫ Hom.app f n = Hom.app f n ≫ 𝟙 _
    rw [ι₀_fst_assoc, Category.comp_id]).exists.choose

end MappingCylinder

/-- The free-spectrum prolongation `FP = ⋃ₙ Fₙ(P)` of a set `P` of maps of pointed simplicial
sets: the maps `Fₙ(f)` for `n ≥ 0` and `f ∈ P`; `FI∂ = F(I∂)` and `FIΛ = F(IΛ)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.2.
Catalogue: ht-con-the-generating-sets-i-i-and-their-free-spectrum-prolongation. -/
def freeProlongation [toSymmetricSequence.{u}.IsRightAdjoint]
    (P : MorphismProperty PointedSSet.{u}) :
    MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ g =>
  ∃ (n : ℕ) (A B : PointedSSet.{u}) (f : A ⟶ B), P f ∧ Arrow.mk ((free n).map f) = Arrow.mk g

/-- The mapping-space bifunctor action `Map(f, g) : Map(V, X) → Map(U, Y)`,
`H ↦ g ∘ H ∘ (f ∧ Δ[k]₊)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.7.
Catalogue: ht-con-the-simplicial-corner-map-map-f-g-for-symmetric-spectra. -/
def mappingSpaceMap {U V X Y : SSet.SymmetricSpectrum.{u}} (f : U ⟶ V) (g : X ⟶ Y) :
    mappingSpace V X ⟶ mappingSpace U Y :=
  Under.homMk
    { app _ := ↾fun H => (H.precomp f).comp g
      naturality _ _ θ := by
        ext H
        refine HalfSmashHom.ext (funext fun n => ?_)
        change (Hom.app f n ▷ _) ≫ ((V.X n ◁ SSet.stdSimplex.map θ.unop) ≫ H.app n) ≫
          Hom.app g n = (U.X n ◁ SSet.stdSimplex.map θ.unop) ≫ ((Hom.app f n ▷ _) ≫ H.app n) ≫
            Hom.app g n
        simp only [Category.assoc]
        rw [whisker_exchange_assoc] }
    (by
      ext k x
      refine HalfSmashHom.ext (funext fun n => ?_)
      change (Hom.app f n ▷ _) ≫ (toUnit _ ≫ X.base n) ≫ Hom.app g n = toUnit _ ≫ Y.base n
      rw [Category.assoc, Hom.base g n, ← Category.assoc, comp_toUnit])

/-- The mapping-space bifunctor `Map(−, −) : (Sp^Σ)ᵒᵖ ⥤ Sp^Σ ⥤ S∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.7.
Catalogue: ht-con-the-simplicial-corner-map-map-f-g-for-symmetric-spectra. -/
def mappingSpaceFunctor :
    SSet.SymmetricSpectrum.{u}ᵒᵖ ⥤ SSet.SymmetricSpectrum.{u} ⥤ PointedSSet.{u} where
  obj V :=
    { obj X := mappingSpace V.unop X
      map g := mappingSpaceMap (𝟙 _) g
      map_id _ := by
        ext k H; refine HalfSmashHom.ext (funext fun n => ?_)
        change (𝟙 _ ▷ _) ≫ H.app n ≫ 𝟙 _ = H.app n
        simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
      map_comp g g' := by
        ext k H; refine HalfSmashHom.ext (funext fun n => ?_)
        change (𝟙 _ ▷ _) ≫ H.app n ≫ Hom.app g n ≫ Hom.app g' n =
          (𝟙 _ ▷ _) ≫ ((𝟙 _ ▷ _) ≫ H.app n ≫ Hom.app g n) ≫ Hom.app g' n
        simp only [id_whiskerRight, Category.id_comp, Category.assoc] }
  map f :=
    { app X := mappingSpaceMap f.unop (𝟙 X)
      naturality _ _ g := by
        ext k H; refine HalfSmashHom.ext (funext fun n => ?_)
        change (_ ▷ _) ≫ ((𝟙 _ ▷ _) ≫ H.app n ≫ Hom.app g n) ≫ 𝟙 _ =
          (𝟙 _ ▷ _) ≫ ((_ ▷ _) ≫ H.app n ≫ 𝟙 _) ≫ Hom.app g n
        simp only [id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc] }
  map_id _ := by
    ext X k H; refine HalfSmashHom.ext (funext fun n => ?_)
    change (𝟙 _ ▷ _) ≫ H.app n ≫ 𝟙 _ = H.app n
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
  map_comp f f' := by
    ext X k H; refine HalfSmashHom.ext (funext fun n => ?_)
    change ((Hom.app f'.unop n ≫ Hom.app f.unop n) ▷ _) ≫ H.app n ≫ 𝟙 _ =
      (Hom.app f'.unop n ▷ _) ≫ ((Hom.app f.unop n ▷ _) ≫ H.app n ≫ 𝟙 _) ≫ 𝟙 _
    simp only [comp_whiskerRight, Category.comp_id, Category.assoc]

/-- The corner map `Map⟨f,g⟩ : Map(V, X) → Map(U, X) ×_{Map(U, Y)} Map(V, Y)` of `f : U → V` and
`g : X → Y`: the Leibniz pullback of `Map(−, −)`, in simplicial degree `k` the corner map
`C⟨f ∧ Δ[k]₊, g⟩` of Definition 3.3.6.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.7.
Catalogue: ht-con-the-simplicial-corner-map-map-f-g-for-symmetric-spectra. -/
noncomputable def mappingSpaceCorner {U V X Y : SSet.SymmetricSpectrum.{u}} (f : U ⟶ V)
    (g : X ⟶ Y) : Arrow PointedSSet.{u} :=
  (mappingSpaceFunctor.{u}.leibnizPullback.obj (op (Arrow.mk f))).obj (Arrow.mk g)

end SSet.SymmetricSpectrum

namespace PointedSSet

/-- `I∂`: the boundary inclusions `∂Δ[r]₊ → Δ[r]₊` of pointed simplicial sets, `r ≥ 0`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.2.
Catalogue: ht-con-the-generating-sets-i-i-and-their-free-spectrum-prolongation. -/
def boundaryInclusions : MorphismProperty PointedSSet.{u} :=
  .ofHoms fun r : ℕ => (disjointBasepoint SSet.{u}).map ∂Δ[r].ι

/-- `IΛ`: the horn inclusions `Λᵏ[r]₊ → Δ[r]₊`, `r > 0`, `0 ≤ k ≤ r` (indexed by `r = n + 1`).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.2.
Catalogue: ht-con-the-generating-sets-i-i-and-their-free-spectrum-prolongation. -/
def hornInclusions : MorphismProperty PointedSSet.{u} :=
  .ofHoms fun p : Σ n : ℕ, Fin (n + 2) => (disjointBasepoint SSet.{u}).map Λ[p.1 + 1, p.2].ι

end PointedSSet
