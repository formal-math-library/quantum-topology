import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Algebra
import Canon.AlgebraicTopology.Quasicategory.Algebra.BimoduleOperad
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.CategoryTheory.InfinityTwo.Multicategory

/-!
# Left and right modules in planar operads

Following Gepner and Haugseng, §7.1: the multicategories `BM`, `LM` and `RM`, the shapes
`LM, RM ⊆ Simp(Δ¹)` over `Δᵒᵖ`, the left and right modules in a map to `N(Δᵒᵖ)`, and the modules
over a fixed associative algebra.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace CategoryTheory

/-- The multicategory `BM`: objects `l = a₋`, `m`, `r = a₊`; `BM(l,…,l; l)`, `BM(r,…,r; r)` and
`BM(l,…,l, m, r,…,r; m)` are points (the lists of `l`'s and `r`'s may be empty), every other
multimorphism set is empty.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.6.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
def BM.multicategory : Multicategory.{0} BM.Color where
  Hom Xs Y := (Multicategory.pairChains (Fin 2)).Hom (Xs.map BM.Color.bounds) (BM.Color.bounds Y)
  id X := (Multicategory.pairChains (Fin 2)).id (BM.Color.bounds X)
  comp {Ys Z Xss} f gs := by
    have h := (Multicategory.pairChains (Fin 2)).comp f (gs.map (List.map BM.Color.bounds)
      BM.Color.bounds (R' := (Multicategory.pairChains (Fin 2)).Hom) fun h => h)
    show (Multicategory.pairChains (Fin 2)).Hom (Xss.flatten.map BM.Color.bounds) _
    rw [List.map_flatten]
    exact h
  id_comp _ := proof_irrel_heq _ _
  comp_id _ := proof_irrel_heq _ _
  assoc _ _ _ := proof_irrel_heq _ _

/-- The full submulticategory of `BM` on the colours satisfying `P`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.6.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
def BM.fullSubmulticategory (P : BM.Color → Prop) : Multicategory.{0} {c : BM.Color // P c} where
  Hom Xs Y := BM.multicategory.Hom (Xs.map Subtype.val) Y.1
  id X := BM.multicategory.id X.1
  comp {Ys Z Xss} f gs := by
    have h := BM.multicategory.comp f (gs.map (List.map Subtype.val) Subtype.val
      (R' := BM.multicategory.Hom) fun h => h)
    show BM.multicategory.Hom (Xss.flatten.map Subtype.val) Z.1
    rw [List.map_flatten]
    exact h
  id_comp _ := proof_irrel_heq _ _
  comp_id _ := proof_irrel_heq _ _
  assoc _ _ _ := proof_irrel_heq _ _

/-- `LM`: the full submulticategory of `BM` on the objects `l` and `m`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.6.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
def BM.leftMulticategory : Multicategory.{0} {c : BM.Color // c ≠ .aPlus} :=
  BM.fullSubmulticategory (· ≠ .aPlus)

/-- `RM`: the full submulticategory of `BM` on the objects `r` and `m`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.6.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
def BM.rightMulticategory : Multicategory.{0} {c : BM.Color // c ≠ .aMinus} :=
  BM.fullSubmulticategory (· ≠ .aMinus)

end CategoryTheory

namespace SSet

/-- An object `(i₀, …, i_k)` of `BM = Simp(Δ¹)` is in `LM`: it is `(0,…,0,1)` or `(0,…,0)`, i.e.
every entry but the last is `0`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.3.
Catalogue: ht-def-left-module. -/
def IsPlanarLMObject : ObjectProperty (Functor.Elements (Δ[1] : SSet.{0})) := fun X =>
  ∀ j : Fin (X.1.unop.len + 1), j ≠ Fin.last _ → (stdSimplex.objEquiv X.2).toOrderHom j = 0

/-- `LM ⊆ BM`: the full subcategory of `Simp(Δ¹)` on `(0,…,0,1)` and `(0,…,0)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.3.
Catalogue: ht-def-left-module. -/
abbrev PlanarLM : Type := IsPlanarLMObject.FullSubcategory

/-- The restricted projection `LM → Δᵒᵖ`, `(i₀, …, i_k) ↦ [k]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.3.
Catalogue: ht-def-left-module. -/
def planarLMProj : (uliftFunctor.obj (nerve PlanarLM) : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (IsPlanarLMObject.ι ⋙ CategoryOfElements.π _))

/-- `LMod(M) = Alg_{LM}(M)`: the left modules in `ρ : M → Δᵒᵖ`, functors `LM → M` over `Δᵒᵖ`
carrying inert edges to inert edges.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.3.
Catalogue: ht-def-left-module. -/
def planarLeftModules {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace planarLMProj.{u} ρ).Subcomplex :=
  planarOperadAlgebras planarLMProj ρ

/-- An object `(i₀, …, i_k)` of `BM = Simp(Δ¹)` is in `RM`: it is `(0,1,…,1)` or `(1,…,1)`, i.e.
every entry but the first is `1`. Over [0] both (0) and (1) are in RM (Definition 7.2.1).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.4.
Catalogue: ht-def-right-module. -/
def IsPlanarRMObject : ObjectProperty (Functor.Elements (Δ[1] : SSet.{0})) := fun X =>
  ∀ j : Fin (X.1.unop.len + 1), j ≠ 0 → (stdSimplex.objEquiv X.2).toOrderHom j = 1

/-- `RM ⊆ BM`: the full subcategory of `Simp(Δ¹)` on `(0,1,…,1)` and `(1,…,1)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.4.
Catalogue: ht-def-right-module. -/
abbrev PlanarRM : Type := IsPlanarRMObject.FullSubcategory

/-- The restricted projection `RM → Δᵒᵖ`, `(i₀, …, i_k) ↦ [k]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.4.
Catalogue: ht-def-right-module. -/
def planarRMProj : (uliftFunctor.obj (nerve PlanarRM) : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (IsPlanarRMObject.ι ⋙ CategoryOfElements.π _))

/-- `RMod(M) = Alg_{RM}(M)`: the right modules in `ρ : M → Δᵒᵖ`. ρ is arbitrary; Gepner–Haugseng
Definition 7.1.4 requires M to be a generalized non-symmetric ∞-operad, so this is wider
than the source.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.4.
Catalogue: ht-def-right-module. -/
def planarRightModules {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace planarRMProj.{u} ρ).Subcomplex :=
  planarOperadAlgebras planarRMProj ρ

/-- `i : Δᵒᵖ ≅ {0}ᵒᵖ ↪ LM`, `[n] ↦ (0, …, 0)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
def planarLMAlgebraInclusion : SimplexCategoryᵒᵖ ⥤ PlanarLM where
  obj n := ⟨Functor.elementsMk _ n (stdSimplex.const 1 0 n), by
    unfold IsPlanarLMObject; intros; rfl⟩
  map f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ f rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `j : Δᵒᵖ ≅ {1}ᵒᵖ ↪ RM`, `[n] ↦ (1, …, 1)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
def planarRMAlgebraInclusion : SimplexCategoryᵒᵖ ⥤ PlanarRM where
  obj n := ⟨Functor.elementsMk _ n (stdSimplex.const 1 1 n), by
    unfold IsPlanarRMObject; intros; rfl⟩
  map f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ f rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `i^* : LMod(M) → Fun_{Δᵒᵖ}(Δᵒᵖ, M)`, restriction along `i`; a left module `N` is a left
`i^*N`-module.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
def planarLeftModuleRestriction {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u}) :
    (planarLeftModules ρ : SSet.{u}) ⟶ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) ρ :=
  (planarLeftModules ρ).ι ≫
    relativeFunctorSpace.precomp (uliftFunctor.map (nerveMap planarLMAlgebraInclusion)) rfl ρ

/-- `j^* : RMod(M) → Fun_{Δᵒᵖ}(Δᵒᵖ, M)`, restriction along `j`; a right module `N` is a right
`j^*N`-module.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
def planarRightModuleRestriction {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u}) :
    (planarRightModules ρ : SSet.{u}) ⟶ relativeFunctorSpace (𝟙 deltaOpNerve.{u}) ρ :=
  (planarRightModules ρ).ι ≫
    relativeFunctorSpace.precomp (uliftFunctor.map (nerveMap planarRMAlgebraInclusion)) rfl ρ

/-- `LMod_A(M)`: the fibre of `i^* : LMod(M) → Fun_{Δᵒᵖ}(Δᵒᵖ, M)` at the image of an associative
algebra `A`. It equals the fibre of `i^*` over `Alg(M)`, a subcomplex of `Fun_{Δᵒᵖ}(Δᵒᵖ, M)`
containing that image.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
abbrev planarLeftModulesOver {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (planarLeftModuleRestriction ρ) ((planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A)

/-- `RMod_A(M)`: the fibre of `j^* : RMod(M) → Fun_{Δᵒᵖ}(Δᵒᵖ, M)` at the image of an associative
algebra `A`. It equals the fibre of `j^*` over `Alg(M)`, a subcomplex of `Fun_{Δᵒᵖ}(Δᵒᵖ, M)`
containing that image.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 7.1.5.
Catalogue: ht-def-module-over-an-algebra. -/
abbrev planarRightModulesOver {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (planarRightModuleRestriction ρ) ((planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A)

end SSet
