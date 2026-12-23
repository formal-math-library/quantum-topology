import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace SimplicialObject

/-- The Segal condition on a simplicial object `X`: for every `n`, the square with corner
`X_{n+1}`, the face `X_{n+1} → X_n` forgetting the last vertex, the last edge
`X_{n+1} → X_1` (`[1] → [n+1]`, `0 ↦ n`, `1 ↦ n+1`), vertex `n` of `X_n` and vertex `0` of `X_1`,
is a pullback. Equivalently, the maps `X_n → X_1 ×_{X_0} ⋯ ×_{X_0} X_1` are isomorphisms.
See more: Gaitsgory–Rozenblyum, vol. I, §0.1.2, unnumbered (p. 388).
Catalogue: ht-def-segal-object-3. -/
def IsSegal (X : SimplicialObject C) : Prop :=
  ∀ n : ℕ, IsPullback (X.δ (Fin.last (n + 1))) (X.map (SimplexCategory.mkOfSucc (Fin.last n)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)

end SimplicialObject

/-- A Segal object acting on `c`: a simplicial object `c_•` of `C` with an identification
`c_0 ≅ c`, satisfying the Segal condition.
See more: Gaitsgory–Rozenblyum, vol. I, §0.1.2, unnumbered (p. 388).
Catalogue: ht-def-segal-object-3. -/
structure SegalObject (c : C) where
  /-- The simplicial object `c_•`. -/
  obj : SimplicialObject C
  /-- The identification `c_0 ≅ c`. -/
  zeroIso : obj _⦋0⦌ ≅ c
  /-- The Segal condition. -/
  isSegal : obj.IsSegal

namespace SegalObject

variable {c : C} (R : SegalObject c)

/-- The source map `p_s : R → c` of `R = R_1`: vertex `0` of an edge.
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.3, unnumbered (p. 240).
Catalogue: ht-not-source-target-and-multiplication-maps-of-a-segal-object. -/
def src : R.obj _⦋1⦌ ⟶ c :=
  R.obj.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ R.zeroIso.hom

/-- The target map `p_t : R → c` of `R = R_1`: vertex `1` of an edge.
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.3, unnumbered (p. 240).
Catalogue: ht-not-source-target-and-multiplication-maps-of-a-segal-object. -/
def tgt : R.obj _⦋1⦌ ⟶ c :=
  R.obj.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op ≫ R.zeroIso.hom

/-- The multiplication `mult : R ×_{t,c,s} R → R`: the inverse of the Segal isomorphism
`R_2 ≅ R ×_{t,c,s} R` followed by the long edge `δ 1 : R_2 → R`.
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.3, unnumbered (p. 240).
Catalogue: ht-not-source-target-and-multiplication-maps-of-a-segal-object. -/
noncomputable def mult [HasPullback R.tgt R.src] : pullback R.tgt R.src ⟶ R.obj _⦋1⦌ :=
  ((R.isSegal 1).of_iso (fst' := R.obj.δ (n := 1) 2)
    (snd' := R.obj.map (SimplexCategory.mkOfSucc (n := 2) 1).op) (f' := R.tgt) (g' := R.src)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) R.zeroIso
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)).isoPullback.inv ≫ R.obj.δ 1

variable (K : CorrespondenceClasses C)

/-- The monad `M_R` as a 1-morphism `c → c` of correspondences: `c ←(p_s)— R —(p_t)→ c`, with
`p_s` horizontal and `p_t` vertical (GR: `p_t` schematic, `p_s` arbitrary).
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.4, unnumbered (p. 240).
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
def monadSpan (hs : K.horiz R.src) (ht : K.vert R.tgt) : Span K.horiz K.vert c c where
  apex := R.obj _⦋1⦌
  l := R.src
  r := R.tgt
  wl := hs
  wr := ht

/-- The unit of `M_R`: the degeneracy `c ≅ R_0 → R_1` as a morphism from the identity span.
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.4, unnumbered (p. 240).
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
def monadUnit (hs : K.horiz R.src) (ht : K.vert R.tgt) :
    (Span.id c : Span K.horiz K.vert c c) ⟶ R.monadSpan K hs ht where
  hom := R.zeroIso.inv ≫ R.obj.σ 0
  hom_l := by
    change (R.zeroIso.inv ≫ R.obj.σ 0) ≫ R.src = 𝟙 c
    rw [Category.assoc, src, SimplicialObject.σ, ← Functor.map_comp_assoc, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0) (𝟙 _), op_id,
      Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  hom_r := by
    change (R.zeroIso.inv ≫ R.obj.σ 0) ≫ R.tgt = 𝟙 c
    rw [Category.assoc, tgt, SimplicialObject.σ, ← Functor.map_comp_assoc, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) ≫ SimplexCategory.σ 0) (𝟙 _),
      op_id, Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The multiplication of `M_R`: `mult` as a morphism of spans `M_R ∘ M_R → M_R`, the composite
having apex `R ×_{t,c,s} R`.
See more: Gaitsgory–Rozenblyum, vol. I, §5.1.4, unnumbered (p. 240).
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
noncomputable def monadMul (hs : K.horiz R.src) (ht : K.vert R.tgt) :
    (R.monadSpan K hs ht).comp (R.monadSpan K hs ht) ⟶ R.monadSpan K hs ht :=
  haveI : HasPullback R.tgt R.src :=
    inferInstanceAs (HasPullback (R.monadSpan K hs ht).r (R.monadSpan K hs ht).l)
  { hom := R.mult
    hom_l := by
      change R.mult ≫ R.src = pullback.fst R.tgt R.src ≫ R.src
      rw [mult, Category.assoc, Iso.inv_comp_eq, IsPullback.isoPullback_hom_fst_assoc]
      simp only [src, SimplicialObject.δ, ← Functor.map_comp_assoc, ← op_comp]
      rfl
    hom_r := by
      change R.mult ≫ R.tgt = pullback.snd R.tgt R.src ≫ R.tgt
      rw [mult, Category.assoc, Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd_assoc]
      simp only [tgt, SimplicialObject.δ, ← Functor.map_comp_assoc, ← op_comp]
      rfl }

variable (Wₗ Wᵣ : MorphismProperty C) [HasFiniteProducts C]

/-- The multiplication of the algebra `c_1` in `Corr(C)`: the span
`c_1 × c_1 ← c_2 → c_1` whose left leg is the pair of inert edges `0 → 1`, `1 → 2` and whose
right leg is the active edge `0 → 2`.
See more: Gaitsgory–Rozenblyum, vol. I, §5.2, unnumbered (p. 284).
Catalogue: ht-con-associative-algebra-structure-on-c-1-in-corr-c-from-a-segal. -/
noncomputable def mulSpan
    (hl : Wₗ (prod.lift (R.obj.map (SimplexCategory.mkOfSucc (n := 2) 0).op)
      (R.obj.map (SimplexCategory.mkOfSucc (n := 2) 1).op)))
    (hr : Wᵣ (R.obj.δ (n := 1) 1)) : Span Wₗ Wᵣ (R.obj _⦋1⦌ ⨯ R.obj _⦋1⦌) (R.obj _⦋1⦌) where
  apex := R.obj _⦋2⦌
  l := prod.lift (R.obj.map (SimplexCategory.mkOfSucc 0).op)
    (R.obj.map (SimplexCategory.mkOfSucc 1).op)
  r := R.obj.δ 1
  wl := hl
  wr := hr

/-- The unit of the algebra `c_1` in `Corr(C)`: the span `pt ← c_0 → c_1` through the
degeneracy `s_0`.
See more: Gaitsgory–Rozenblyum, vol. I, §5.2, unnumbered (p. 284).
Catalogue: ht-con-associative-algebra-structure-on-c-1-in-corr-c-from-a-segal. -/
noncomputable def unitSpan (hl : Wₗ (terminal.from (R.obj _⦋0⦌))) (hr : Wᵣ (R.obj.σ (n := 0) 0)) :
    Span Wₗ Wᵣ (⊤_ C) (R.obj _⦋1⦌) where
  apex := R.obj _⦋0⦌
  l := terminal.from _
  r := R.obj.σ 0
  wl := hl
  wr := hr

/-- The action of the algebra `R` on `c` in correspondences, along which `IndCoh(R)` acts on
`IndCoh(c)` by pull-push: the span `c × R ←(p_s × id)— R —(p_t)→ c`.
See more: Gaitsgory–Rozenblyum, vol. I, §5.2.2, unnumbered (p. 241).
Catalogue: ht-con-convolution-algebra. -/
noncomputable def actionSpan (hl : Wₗ (prod.lift R.src (𝟙 (R.obj _⦋1⦌)))) (hr : Wᵣ R.tgt) :
    Span Wₗ Wᵣ (c ⨯ R.obj _⦋1⦌) c where
  apex := R.obj _⦋1⦌
  l := prod.lift R.src (𝟙 _)
  r := R.tgt
  wl := hl
  wr := hr

end SegalObject

end CategoryTheory
