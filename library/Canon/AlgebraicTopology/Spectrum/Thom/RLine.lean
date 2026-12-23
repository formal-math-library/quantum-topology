import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Op

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  AugmentedSimplexCategory SSet

noncomputable section

namespace SimplexCategory

/-- The join `[n] ↦ [n] ⋆ [0] = [n + 1]` (cone point last), `θ ↦ θ ⋆ 𝟙` (`tensorHomOf`).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines,
ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
def joinZero : SimplexCategory ⥤ SimplexCategory where
  obj n := tensorObjOf n ⦋0⦌
  map θ := tensorHomOf θ (𝟙 ⦋0⦌)
  map_id n := tensor_id (WithInitial.of n) (WithInitial.of ⦋0⦌)
  map_comp {m n p} θ θ' := by
    have h := tensorHom_comp_tensorHom (x₁ := .of m) (y₁ := .of n) (z₁ := .of p)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) (z₂ := .of ⦋0⦌) θ (𝟙 _) θ' (𝟙 _)
    rw [Category.id_comp] at h
    exact h.symm

end SimplexCategory

namespace SSet

/-- The *Joyal slice* `C_{/c}`: `n`-simplices are the maps `Δⁿ ⋆ Δ⁰ = Δⁿ⁺¹ ⟶ C` sending
the cone point to `c`, i.e. the `(n + 1)`-simplices of `C` with last vertex `c`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines,
ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
def overSlice (C : SSet.{w}) (c : C _⦋0⦌) :
    SSet.Subcomplex (SimplexCategory.joinZero.op ⋙ C) where
  obj n := {σ | C.map (inr' n.unop ⦋0⦌).op σ = c}
  map {n m} θ σ hσ := by
    have hσ' : C.map (inr' n.unop ⦋0⦌).op σ = c := hσ
    have h : inr' m.unop ⦋0⦌ ≫ SimplexCategory.joinZero.map θ.unop = inr' n.unop ⦋0⦌ :=
      (inr_comp_tensorHom (x₁ := .of m.unop) (y₁ := .of n.unop) (x₂ := .of ⦋0⦌)
        (y₂ := .of ⦋0⦌) θ.unop (𝟙 _)).trans (Category.id_comp _)
    have e : C.map (inr' m.unop ⦋0⦌).op (C.map (SimplexCategory.joinZero.map θ.unop).op σ) =
        C.map (inr' n.unop ⦋0⦌).op σ := by
      rw [← h]
      exact (C.map_comp_apply (SimplexCategory.joinZero.map θ.unop).op (inr' m.unop ⦋0⦌).op
        σ).symm
    exact e.trans hσ'

/-- The projection `C_{/c} ⟶ C`, restricting `Δⁿ ⋆ Δ⁰ ⟶ C` to `Δⁿ ⟶ Δⁿ ⋆ Δ⁰ ⟶ C`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines,
ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
def overSliceProj (C : SSet.{w}) (c : C _⦋0⦌) : (C.overSlice c : SSet.{w}) ⟶ C where
  app n := TypeCat.ofHom fun σ ↦ C.map (inl' n.unop ⦋0⦌).op σ.1
  naturality {n m} θ := by
    ext σ
    have h : inl' m.unop ⦋0⦌ ≫ SimplexCategory.joinZero.map θ.unop = θ.unop ≫ inl' n.unop ⦋0⦌ :=
      inl_comp_tensorHom (x₁ := .of m.unop) (y₁ := .of n.unop) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌)
        θ.unop (𝟙 _)
    have e : C.map (inl' m.unop ⦋0⦌).op (C.map (SimplexCategory.joinZero.map θ.unop).op σ.1) =
        C.map (θ.unop ≫ inl' n.unop ⦋0⦌).op σ.1 := by
      rw [← h]
      exact (C.map_comp_apply (SimplexCategory.joinZero.map θ.unop).op (inl' m.unop ⦋0⦌).op
        σ.1).symm
    exact e.trans (C.map_comp_apply (inl' n.unop ⦋0⦌).op θ.unop.op σ.1)

end SSet

namespace CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- `R`, the base point of the ∞-groupoid `R`-line (its degenerate edge is an equivalence).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.10.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial,
ht-def-r-triv-the-category-of-trivialized-r-lines. -/
def unitLine : (𝓜.lines : SSet) _⦋0⦌ := ⟨𝓜.unit, by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using (show 𝓜.IsLine 𝓜.unit from ⟨Iso.refl _⟩)
  · obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    unfold IsEquivalenceEdge
    have key : ∀ {A B : Arrow (Truncated.HomotopyCategory ((truncation 2).obj 𝓜.carrier))},
        A = B → IsIso B.hom → IsIso A.hom := by
      rintro _ _ rfl h; exact h
    refine key (Truncated.HomotopyCategory.congr_arrowMk_homMk
      (Edge.mk' (𝓜.carrier.map (SimplexCategory.σ 0).op 𝓜.unit)).toTruncated
      (Truncated.Edge.id (X := (truncation 2).obj 𝓜.carrier) 𝓜.unit) rfl) ?_
    dsimp only [Arrow.mk_hom]
    erw [Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj 𝓜.carrier) 𝓜.unit]
    exact IsIso.id _⟩

/-- A *bundle of `R`-modules* over a space `X`: a functor `f : X^op ⟶ R-mod`, a vertex of
`Fun(X^op, R-mod)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.3.
Catalogue: ht-def-bundle-of-r-modules-over-a-space. -/
abbrev Bundle (X : SSet) := X.op ⟶ 𝓜.carrier

variable {𝓜} in
/-- The fibre `f(x)` of a bundle of `R`-modules at a point `x` of `X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.3.
Catalogue: ht-def-bundle-of-r-modules-over-a-space. -/
def Bundle.fiber {X : SSet} (f : 𝓜.Bundle X) (x : X _⦋0⦌) : 𝓜.carrier _⦋0⦌ :=
  f.app _ (opObjEquiv.symm x)

variable {𝓜} in
/-- The transport `f(y) ⟶ f(x)` of a bundle of `R`-modules along a path `e : x ⟶ y` of `X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.3.
Catalogue: ht-def-bundle-of-r-modules-over-a-space. -/
def Bundle.transport {X : SSet} (f : 𝓜.Bundle X) (e : X _⦋1⦌) : 𝓜.carrier _⦋1⦌ :=
  f.app _ (opObjEquiv.symm e)

/-- A *bundle of `R`-lines* over `X`: a functor `X^op ⟶ R-line` to the ∞-groupoid of `R`-lines.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.3.
Catalogue: ht-def-bundle-of-r-lines-over-a-space. -/
abbrev LineBundle (X : SSet) := X.op ⟶ (𝓜.lines : SSet)

variable {𝓜} in
/-- The underlying bundle of `R`-modules `X^op ⟶ R-line ⟶ R-mod` of a bundle of `R`-lines.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 1.3.
Catalogue: ht-def-bundle-of-r-lines-over-a-space. -/
def LineBundle.toBundle {X : SSet} (f : 𝓜.LineBundle X) : X.op ⟶ 𝓜.carrier := f ≫ Subcomplex.ι _

/-- The ∞-category `RX-mod = Fun(X^op, R-mod)` of `R`-modules over `X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.10.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
abbrev bundles (X : SSet) : SSet := (ihom X.op).obj 𝓜.carrier

/-- The ∞-groupoid `RX-line = Fun(X^op, R-line)` of `R`-lines over `X`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.10.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
abbrev lineBundles (X : SSet) : SSet := (ihom X.op).obj (𝓜.lines : SSet)

/-- The inclusion `RX-line ⟶ RX-mod`, postcomposition with `R-line ⟶ R-mod`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.10.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
def lineBundlesι (X : SSet) : 𝓜.lineBundles X ⟶ 𝓜.bundles X := (ihom X.op).map 𝓜.lines.ι

/-- The *trivial bundle* `RX`: the constant functor `X^op ⟶ R-line` with value `R`, the image of
`R` under the constant-diagram functor `R-line ⟶ Fun(X^op, R-line)`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.10.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
def trivialBundle (X : SSet) : (𝓜.lineBundles X) _⦋0⦌ :=
  (curry (snd X.op (𝓜.lines : SSet))).app _ 𝓜.unitLine

/-- `R-triv = R-line_{/R}`, *trivialized `R`-lines*: `R`-lines `L` with an equivalence `L ⟶ R`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines. -/
abbrev trivializedLines : SSet := (SSet.overSlice (𝓜.lines : SSet) 𝓜.unitLine : SSet)

/-- The forgetful map `R-triv ⟶ R-line`, `(L, L ≃ R) ↦ L` (display (1.6)).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, §1, p. 4.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines. -/
def trivializedLinesForget : 𝓜.trivializedLines ⟶ (𝓜.lines : SSet) := overSliceProj _ _

/-- A *trivialization* of an `RX`-module `L`: an `RX`-module equivalence `L ⟶ RX`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
structure Trivialization (X : SSet) (L : (𝓜.bundles X) _⦋0⦌) where
  /-- The map `L ⟶ RX` of `RX`-modules. -/
  edge : Edge L ((𝓜.lineBundlesι X).app _ (𝓜.trivialBundle X))
  /-- It is an equivalence: invertible in the homotopy category of `RX`-mod. -/
  isEquivalence : IsEquivalenceEdge edge.edge

/-- `RX-triv = RX-line_{/RX}`: `n`-simplices are maps `Δⁿ ⋆ Δ⁰ ⟶ RX-line` sending `Δ⁰` to `RX`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
abbrev trivializedLineBundles (X : SSet) : SSet :=
  (SSet.overSlice (𝓜.lineBundles X) (𝓜.trivialBundle X) : SSet)

/-- The projection `ι_X : RX-triv ⟶ RX-line`, restricting `Δⁿ ⋆ Δ⁰ ⟶ RX-line` to `Δⁿ`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, Def. 2.12.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
def trivializedLineBundlesProj (X : SSet) : 𝓜.trivializedLineBundles X ⟶ 𝓜.lineBundles X :=
  overSliceProj _ _

end CoordinateFree.LSmashStructure.SAlgebra.ModInfinityCategory
