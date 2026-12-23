import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.Geometry.Manifold.StructuredManifold.StructuredSite

/-!
# The generating sets `S_Δ`, `S_Γ` and `S_StCart`

Simplicial presheaves on a product `S × Γ × Δ^ι` are localised at external products `Y_c ⊠ w` of
a representable presheaf on all factors but one with a fixed map of simplicial presheaves on the
remaining factor. This file holds the three sets of this kind: the remaining factor is a copy of
`Δ` (the set `S_Δ`, made of Segal maps and completeness maps), or `Γ` (the set `S_Γ`, made of
Segal's maps of Γ-spaces), or `S` itself (the set `S_StCart` of the source, made of the maps from
the Čech nerves of the covering families of `S`).
The last part takes for `S` the structured cartesian spaces of a site of structured manifolds,
covered by their good open covers (`Manifold.StructuredSite.goodOpenCovers`), which gives the
generating sets `Manifold.StructuredSite.generatingSets`.
-/

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory Opposite Simplicial

namespace SimplicialPresheaf

/-- The completeness map `x : E ⟶ Y_[0]` of Δ-spaces. Here `E` is the nerve of the groupoid with
two objects and exactly one morphism between any two of them, made a levelwise discrete Δ-space,
and `Y_[0]`, the representable Δ-space of `[0]`, is the point; `x` is the only map between
them. -/
def completenessMap : discrete.obj SSet.coherentIso ⟶ discrete.obj Δ[0] :=
  discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)

/-- The maps of Δ-spaces that cut out the complete Segal spaces: the Segal maps
`φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]` for all `a` and `b`, and the completeness map
`x : E ⟶ Y_[0]`. -/
def completeSegalMaps : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms (fun p : ℕ × ℕ => deltaSegalLocalizer p.1 p.2) ⊔
    MorphismProperty.ofHoms fun _ : Unit => completenessMap

/-- The Čech maps of a notion of cover `K` on a small category `S`: the maps
`i_{U,V} : c_U ⟶ Y_V` from the Čech nerve of a covering family `U` of `V` to the representable
presheaf of `V`, levelwise discrete, for every object `V` of `S` and every covering `U` of `V`
in `K`. A covering is given as a presieve, and its family is the family of all its arrows. -/
def cechMaps {S : Type} [SmallCategory S] (K : Precoverage S) :
    MorphismProperty (Sᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms fun p : Σ V : S, {R : Presieve V // R ∈ K.coverings V} =>
    Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2

end SimplicialPresheaf

namespace MultisimplicialPresheaf

variable (S : Type) [SmallCategory S] (ι : Type)

/-- The set `S_Δ` of maps of simplicial presheaves on `S × Γ × Δ^ι`: the external products
`Y_c ⊠ φ_{a,b}` and `Y_c ⊠ x`, for every direction `k : ι`, every object `c` of
`S × Γ × Δ^{ι ∖ {k}}` and all `a` and `b`. Here `Y_c` is the representable presheaf of `c`,
levelwise discrete; `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]` are the Segal maps and
`x : E ⟶ Y_[0]` is the completeness map of Δ-spaces, and this second factor is placed in the
`k`th copy of `Δ`. -/
def deltaGenerators :
    MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  ⨆ k : ι, MorphismProperty.externalProducts
    (P := ((𝟭 (Sᵒᵖ × FinPointed)).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤
        (Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ))
    (Q := (Prod.snd _ _ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) k).op :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ))
    (A := fun c : (Sᵒᵖ × FinPointed) × (↥({k}ᶜ : Set ι) → SimplexCategory)ᵒᵖ =>
      discreteCorepr c)
    (W := SimplicialPresheaf.completeSegalMaps)

/-- The set `S_Γ` of maps of simplicial presheaves on `S × Γ × Δ^ι`: the external products
`Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ`, for every object `c` of `S × Δ^ι` and all `κ` and `ℓ`. Here `Y_c`
is the representable presheaf of `c`, levelwise discrete; `t_{κ,ℓ} : Y_⟨κ⟩ ⊔_{Y_⟨0⟩} Y_⟨ℓ⟩ ⟶
Y_⟨κ+ℓ⟩` and `τ : ∅ ⟶ Y_⟨0⟩` are Segal's maps of Γ-spaces, and this second factor is placed in
the `Γ` coordinate. -/
def gammaGenerators :
    MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.externalProducts
    (P := ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _) :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ))
    (Q := (Prod.fst _ _ ⋙ Prod.snd _ _ :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ FinPointed))
    (A := fun c : Sᵒᵖ × (ι → SimplexCategory)ᵒᵖ => discreteCorepr c)
    (W := GammaObject.localizingMaps)

variable {S} in
/-- The set of maps of simplicial presheaves on `S × Γ × Δ^ι` of a notion of cover `K` on `S`:
the external products `Y_c ⊠ i_{U,V}`, for every object `c` of `Γ × Δ^ι`, every object `V` of `S`
and every covering `U` of `V` in `K`. Here `Y_c` is the representable presheaf of `c`, levelwise
discrete; `i_{U,V} : c_U ⟶ Y_V` is the map from the Čech nerve of `U` to the representable
presheaf of `V`, and this second factor is placed in the coordinate `S`. -/
def coverGenerators (K : Precoverage S) :
    MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.externalProducts
    (P := ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _) :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ FinPointed × (ι → SimplexCategory)ᵒᵖ))
    (Q := (Prod.fst _ _ ⋙ Prod.fst _ _ :
      (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ Sᵒᵖ))
    (A := fun c : FinPointed × (ι → SimplexCategory)ᵒᵖ => discreteCorepr c)
    (W := SimplicialPresheaf.cechMaps K)

variable {S} in
/-- The three sets `(S_Δ, S_Γ, S_StCart)` of maps of simplicial presheaves on
`S × Γ × Δ^ι`, for a small category `S` with a notion of cover `K` and a type `ι` of simplicial
directions.

* `S_Δ`, the first, consists of the external products `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ x`, for every
  direction `k : ι`, every object `c` of `S × Γ × Δ^{ι ∖ {k}}` and all `a` and `b`, the Segal
  map `φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]` or the completeness map `x : E ⟶ Y_[0]` being
  placed in the `k`th copy of `Δ`.
* `S_Γ`, the second, consists of the external products `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ`, for every
  object `c` of `S × Δ^ι` and all `κ` and `ℓ`, Segal's map
  `t_{κ,ℓ} : Y_⟨κ⟩ ⊔_{Y_⟨0⟩} Y_⟨ℓ⟩ ⟶ Y_⟨κ+ℓ⟩` or `τ : ∅ ⟶ Y_⟨0⟩` being placed in the coordinate
  `Γ`.
* `S_StCart`, the third, consists of the external products `Y_c ⊠ i_{U,V}`, for every object `c`
  of `Γ × Δ^ι`, every object `V` of `S` and every covering `U` of `V` in `K`, the map
  `i_{U,V} : c_U ⟶ Y_V` from the Čech nerve of `U` being placed in the coordinate `S`.

In each case `Y_c` is the representable presheaf of `c`, levelwise discrete. Simplicial
presheaves on `S × Γ × Δ^ι` are the functors from `(Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ`
to simplicial sets, `FinPointed` being the opposite of `Γ`. The category `S` is any small
category, `K` any precoverage on it and `ι` any type; the source has the structured cartesian
spaces with their good open covers for `S` and `K`, and `ι = {1, …, d}`. -/
def generatorTriple (K : Precoverage S) :
    MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ×
      MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ×
        MorphismProperty ((Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  (deltaGenerators S ι, gammaGenerators S ι, coverGenerators ι K)

end MultisimplicialPresheaf

end CategoryTheory


namespace Manifold.StructuredSite

open CategoryTheory Opposite

variable (S : StructuredSite)

/-- The good open covers of the structured cartesian spaces. A family of morphisms into `V` is
one when each member is an open embedding, that is a strongly cartesian morphism whose reduction
is an open embedding of manifolds, when the reductions of the members reach every point of the
reduction of `V`, and when the images of finitely many of them, at least one, have a common part
that is empty or is the image of an open embedding of a manifold diffeomorphic to some `ℝ^n`. -/
def goodOpenCovers : Precoverage S.StCart where
  coverings V := {R | (∀ ⦃U⦄ (f : U ⟶ V), R f →
      S.reduction.IsStronglyCartesian (S.reduction.map f.hom) f.hom ∧
        IsSmoothOpenEmbedding (S.reduction.map f.hom)) ∧
    (∀ x : S.reduction.obj V.obj, ∃ (U : S.StCart) (f : U ⟶ V), R f ∧
      x ∈ Set.range (S.reduction.map f.hom)) ∧
    ∀ (k : ℕ) (U : Fin (k + 1) → S.StCart) (f : ∀ i, U i ⟶ V), (∀ i, R (f i)) →
      (⋂ i, Set.range (S.reduction.map (f i).hom)) = ∅ ∨
        ∃ (W : SmallSmoothManifoldCat) (g : W ⟶ S.reduction.obj V.obj) (n : ℕ),
          IsEuclidean W n ∧ IsSmoothOpenEmbedding g ∧
            Set.range g = ⋂ i, Set.range (S.reduction.map (f i).hom)}

/-- The generating sets `(S_Δ, S_Γ, S_StCart)` of the smooth symmetric monoidal `d`-fold
categories: three sets of maps of simplicial presheaves on `StCart × Γ × Δ^{×d}`, where `StCart`
is the category of structured cartesian spaces of the site `S`, covered by its good open covers.

* `S_Δ`, the first, consists of the external products `Y_c ⊠ φ_{a,b}` and `Y_c ⊠ x`, for every
  direction `k`, every object `c` of `StCart × Γ` times the other copies of `Δ` and all `a` and
  `b`; the Segal map `φ_{a,b}` or the completeness map `x` is placed in the `k`th copy of `Δ`.
* `S_Γ`, the second, consists of the external products `Y_c ⊠ t_{κ,ℓ}` and `Y_c ⊠ τ`, for every
  object `c` of `StCart × Δ^{×d}` and all `κ` and `ℓ`; Segal's map `t_{κ,ℓ}` or `τ` is placed in
  the coordinate `Γ`.
* `S_StCart`, the third, consists of the external products `Y_c ⊠ i_{U,V}`, for every object `c`
  of `Γ × Δ^{×d}`, every `V` in `StCart` and every good open cover `U` of `V`; the map
  `i_{U,V} : c_U ⟶ Y_V` from the Čech nerve of `U` is placed in the coordinate `StCart`.

See more: grady-pavlov-extended-field-theories-local p.10
See more: grady-pavlov-extended-field-theories-local p.10
Convention: directions are numbered from `0`; simplicial presheaves are covariant functors on the opposite category, `FinPointed` being the opposite of `Γ`; `Y_c` is levelwise discrete; the Čech nerve is formed of fibre products of representable presheaves over `Y_V`, which are the representables of the nonempty intersections and empty for the empty ones; a member of a good open cover is any open embedding, not only an inclusion. -/
def generatingSets (d : ℕ) :
    MorphismProperty ((S.StCartᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ×
      MorphismProperty ((S.StCartᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ×
        MorphismProperty ((S.StCartᵒᵖ × FinPointed) × (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  MultisimplicialPresheaf.generatorTriple (Fin d) S.goodOpenCovers

end Manifold.StructuredSite

end
