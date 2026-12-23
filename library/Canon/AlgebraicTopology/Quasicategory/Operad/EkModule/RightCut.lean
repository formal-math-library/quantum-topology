import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.Tied
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.LMInert
import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject
/-!
# Right modules as reversed left modules

Reversing the order of the fibres identifies the ∞-operad `LM⊗` of left modules with the ∞-operad
`RM⊗` of right modules (`SSet.lmNerveIsoRM`). With it the map `N(Δ)ᵒᵖ × Δ¹ → LM⊗` becomes one to
`RM⊗`, over which the ∞-category `LM²` is formed (`SSet.lmSqTied`).

An edge of `RM⊗` is inert exactly when its image in the category of finite pointed sets is
(`SSet.RMCocartesian.isInertOver_rmProj_iff`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory

/-- Reversing the fibre orders twice gives back the map of `Assoc^⊗`.

See more: Lurie, Higher Algebra, Remark 4.1.1.7, pdf p. 456.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem Ass.reverse_map_reverse_map {m n : Assoc} (f : m ⟶ n) :
    Ass.reverse.map (Ass.reverse.map f) = f :=
  Ass.Hom.ext rfl (funext fun j => List.reverse_reverse (Ass.Hom.fibre f j))

/-- `rev : LM⊗ → RM⊗`: objects `(⟨n⟩, S)` kept, a map `g` of `LM⊗` goes to its reversal
`σ(g)` (each fibre read backwards), a map of `RM⊗` since its own reversal is `g`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def LM.revRM : LM ⥤ RM where
  obj y := ⟨y.n, y.col⟩
  map g := ⟨Ass.reverse.map g.toAss, ⟨g, (Ass.reverse_map_reverse_map g.toAss).symm⟩⟩
  map_id y := RM.Hom.ext (Ass.reverse.map_id (show Assoc from y.n))
  map_comp f g := RM.Hom.ext (Ass.reverse.map_comp f.toAss g.toAss)

/-- The inverse `rev⁻¹ : RM⊗ → LM⊗`: a map `f` of `RM⊗` goes to its reversal, a map of `LM⊗` by
the definition of `RM⊗`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def RM.revLM : RM ⥤ LM where
  obj x := x.toLM
  map {x y} f := ⟨Ass.reverse.map f.toAss, fun j => by
    obtain ⟨g, hg⟩ := f.reverse_mem
    exact hg ▸ g.coloring j⟩
  map_id x := LM.Hom.ext (Ass.reverse.map_id (show Assoc from x.n))
  map_comp f g := LM.Hom.ext (Ass.reverse.map_comp f.toAss g.toAss)

/-- `rev⁻¹ ∘ rev` is the identity on maps of `LM⊗`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem RM.revLM_map_revRM_map {x y : LM} (g : x ⟶ y) : RM.revLM.map (LM.revRM.map g) = g :=
  LM.Hom.ext (Ass.reverse_map_reverse_map g.toAss)

/-- `rev ∘ rev⁻¹` is the identity on maps of `RM⊗`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem LM.revRM_map_revLM_map {x y : RM} (f : x ⟶ y) : LM.revRM.map (RM.revLM.map f) = f :=
  RM.Hom.ext (Ass.reverse_map_reverse_map f.toAss)

/-- `rev` is an isomorphism of categories: `rev ⋙ rev⁻¹ = 𝟭`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem LM.revRM_comp_revLM : LM.revRM ⋙ RM.revLM = 𝟭 LM :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq (RM.revLM_map_revRM_map g)

/-- `rev` is an isomorphism of categories: `rev⁻¹ ⋙ rev = 𝟭`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem RM.revLM_comp_revRM : RM.revLM ⋙ LM.revRM = 𝟭 RM :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (LM.revRM_map_revLM_map f)

/-- `rev` lies over the reversal `σ` of `Assoc^⊗`: `rev ⋙ (RM⊗ → Assoc⊗) = (LM⊗ → Assoc⊗) ⋙ σ`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem LM.revRM_comp_toAss : LM.revRM ⋙ RM.toAss = LM.toAss ⋙ Ass.reverse := rfl

/-- On `Assoc⊗ ⊆ LM⊗`, `rev` is `σ` followed by `Assoc⊗ ⊆ RM⊗`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem Ass.toLM_comp_revRM : Ass.toLM ⋙ LM.revRM = Ass.reverse ⋙ Ass.toRM := rfl

end CategoryTheory

namespace SSet

open CategoryTheory

/-- `rev : LM⊗ → RM⊗` on nerves.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def lmRevRM : lmNerve.{u} ⟶ rmNerve.{u} := uliftFunctor.map (nerveMap LM.revRM)

/-- `rev⁻¹ : RM⊗ → LM⊗` on nerves.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def rmRevLM : rmNerve.{u} ⟶ lmNerve.{u} := uliftFunctor.map (nerveMap RM.revLM)

/-- `rev : N(LM⊗) ≅ N(RM⊗)`, an isomorphism of simplicial sets.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def lmNerveIsoRM : lmNerve.{u} ≅ rmNerve.{u} where
  hom := lmRevRM
  inv := rmRevLM
  hom_inv_id := by
    change uliftFunctor.map (nerveMap (LM.revRM ⋙ RM.revLM)) = _
    rw [LM.revRM_comp_revLM]
    rfl
  inv_hom_id := by
    change uliftFunctor.map (nerveMap (RM.revLM ⋙ LM.revRM)) = _
    rw [RM.revLM_comp_revRM]
    rfl

/-- `rev` lies over `N(Fin∗)`: `rev ≫ (RM⊗ → N(Fin∗)) = (LM⊗ → N(Fin∗))`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmRevRM_comp_rmProj : lmRevRM.{u} ≫ rmProj = lmProj := rfl

/-- `r : RM⊗ → Assoc⊗`, the nerve of the forgetful functor `(⟨n⟩, S) ↦ ⟨n⟩`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def EkModule.rmToAss : rmNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap RM.toAss)

/-- `r` lies over `N(Fin∗)`: `r ≫ (Assoc⊗ → N(Fin∗)) = (RM⊗ → N(Fin∗))`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem EkModule.rmToAss_comp_assProj : EkModule.rmToAss.{u} ≫ assProj = rmProj := rfl

/-- `r` is a retraction of `Assoc⊗ ⊆ RM⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem EkModule.assToRM_comp_rmToAss : assToRM.{u} ≫ EkModule.rmToAss = 𝟙 _ := rfl

/-- `rev × id : N(Δᵒᵖ × [1]) → N(Δᵒᵖ × [1])`, from the reversal `[n] ↦ [n]`, `i ↦ n - i` of `Δ`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def deltaOpArrowRev : deltaOpArrowNerve.{u} ⟶ deltaOpArrowNerve.{u} :=
  nerveMap (AsSmall.down ⋙ SimplexCategory.rev.op.prod (𝟭 (Fin 2)) ⋙ AsSmall.up)

/-- `γ' = rev ∘ γ ∘ (rev × id) : N(Δ)ᵒᵖ × Δ¹ → RM⊗`, the right-module form of the `γ` of Remark
4.2.2.8 (on `{0}` it is `RCut`, on `{1}` it is `rev ∘ Cut ∘ rev`).

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def rcutGammaNerve : deltaOpArrowNerve.{u} ⟶ rmNerve.{u} :=
  deltaOpArrowRev ≫ lcutGammaNerve ≫ lmRevRM

/-- The map `m : N(Δ)ᵒᵖ × Δ¹ → RM⊗` over which `LM²` is formed, read as `γ'` on the product of
simplicial sets.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def rmSqMap : deltaOpNerve.{u} ⊗ Δ[1] ⟶ rmNerve.{u} :=
  deltaOpProdToArrow ≫ rcutGammaNerve

/-- The end `{1}` of `γ'` followed by `RM⊗ → Assoc⊗`, as functors on `Δᵒᵖ`: `σ ∘ Cut ∘ rev`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rcutGamma_end_one_functor :
    (𝟭 SimplexCategoryᵒᵖ).prod' ((Functor.const _).obj (1 : Fin 2)) ⋙
      SimplexCategory.rev.op.prod (𝟭 (Fin 2)) ⋙ lcutGammaFunctor ⋙ LM.revRM ⋙ RM.toAss =
    SimplexCategory.rev.op ⋙ SimplexCategory.cutFunctor ⋙ Ass.reverse := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  change Ass.reverse.map ((lcutGammaFunctor.map ((SimplexCategory.rev.op.map f, 𝟙 (1 : Fin 2)) :
    ((SimplexCategory.rev.op.obj a, (1 : Fin 2)) : SimplexCategoryᵒᵖ × Fin 2) ⟶
      (SimplexCategory.rev.op.obj b, 1))).toAss) =
    Ass.reverse.map (SimplexCategory.cutFunctor.map (SimplexCategory.rev.op.map f))
  congr 1
  simp only [lcutGammaFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id,
    Category.comp_id]
  rfl

/-- The end `{1}` of `r ∘ m` is `σ ∘ Cut ∘ rev : N(Δ)ᵒᵖ → Assoc⊗`, not `Cut`: the two agree up to
the relabelling `i ↦ n + 1 - i` of `⟨n⟩`, which the print's ⸤isomorphic⸥ leaves implicit.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_end_one :
    lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ rmSqMap ≫ EkModule.rmToAss =
      deltaOpRev ≫ cutNerve ≫ assReverse :=
  congrArg (fun F => uliftFunctor.map (nerveMap F)) rcutGamma_end_one_functor

section Tied

variable {C E S : SSet.{u}}

/-- `LM² = X_{x/}` with the print's `m` (`γ'`, `rmSqMap`) and `r` (`EkModule.rmToAss`), where
`X = (N(Δ)ᵒᵖ × Δ¹) ×_{RM⊗} (RM⊗ ×_{Assoc⊗} E₁⊗)`; `E₁⊗`, the equivalence `e : E₁⊗ → Assoc⊗`
and the vertex `x` over `([0], 0)` stay parameters.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev lmSqTied (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    SSet.{u} :=
  lmSq rmSqMap EkModule.rmToAss e x

/-- The projection `LM² → X → RM⊗ ×_{Assoc⊗} E₁⊗ → E₁⊗` with `m`, `r` tied.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev lmSqTied.toE (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    lmSqTied e x ⟶ E :=
  lmSq.toE rmSqMap EkModule.rmToAss e x

/-- The image of `LM²` in `LM⊗` through which its inert morphisms are read: `LM² → N(Δ)ᵒᵖ × Δ¹`,
then `m`, then `rev⁻¹ : RM⊗ → LM⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def lmSqToLM (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    lmSqTied e x ⟶ lmNerve.{u} :=
  lmSq.proj rmSqMap EkModule.rmToAss e x ≫ rmSqMap ≫ rmRevLM

/-- `RMod²(C)` with `m`, `r`, `φ : LM² → LM⊗`, `LM⊗ → N(Fin∗)` and `E₁⊗ → N(Fin∗)` the print's:
`SSet.rmodSq` at `rmSqMap`, `EkModule.rmToAss`, `lmSqToLM`, `lmProj` and `e ≫ assProj`. The
hypotheses on `q` (a coCartesian `S`-family) are not carried, as in `SSet.rmodSq`.

See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev rmodSqTied (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex})
    (q : C ⟶ E ⊗ S) : (familyFunctorSpace (lmSq.toE rmSqMap EkModule.rmToAss e x) q).Subcomplex :=
  rmodSq rmSqMap EkModule.rmToAss e x (lmSqToLM e x) lmProj q (e ≫ assProj)

/-- The square of `X`: `LM² → E₁⊗ → Assoc⊗` is `LM² → N(Δ)ᵒᵖ × Δ¹ → RM⊗ → Assoc⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqTied.toE_comp (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex}) :
    lmSqTied.toE e x ≫ e = lmSq.proj rmSqMap EkModule.rmToAss e x ≫ rmSqMap ≫ EkModule.rmToAss := by
  have key : ∀ {Y : SSet.{u}} (U : Y ⟶ pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)),
      (U ≫ pullback.snd _ _ ≫ pullback.snd EkModule.rmToAss e) ≫ e =
        (U ≫ pullback.fst _ _) ≫ rmSqMap ≫ EkModule.rmToAss := by
    intro Y U
    simp only [Category.assoc]
    rw [← pullback.condition (f := EkModule.rmToAss) (g := e),
      pullback.condition_assoc (f := rmSqMap) (g := pullback.fst EkModule.rmToAss e)]
  exact key _

/-- On `LM² ×_{Δ¹} {1}`: a simplex of `LM²` over `(τ, 1)` goes, by
`LM² → E₁⊗ → Assoc⊗`, to `σ(Cut(rev τ))`; so the restriction of `LM² → E₁⊗` to the end `{1}`
lies over `σ ∘ Cut ∘ rev`, which is `Cut` up to the relabelling `i ↦ n + 1 - i`; no comparison
with `Assoc²` is made.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqTied.toE_end_one (e : E ⟶ assNerve.{u})
    (x : {x : (pullback rmSqMap.{u} (pullback.fst EkModule.rmToAss e)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e)).app _ x = lmSqInitialVertex})
    {n : SimplexCategoryᵒᵖ} (σ : (lmSqTied e x).obj n) (τ : deltaOpNerve.{u}.obj n)
    (hσ : (lmSq.proj rmSqMap EkModule.rmToAss e x).app n σ =
      (lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1))).app n τ) :
    e.app n ((lmSqTied.toE e x).app n σ) = (deltaOpRev ≫ cutNerve ≫ assReverse).app n τ := by
  calc e.app n ((lmSqTied.toE e x).app n σ) = (lmSqTied.toE e x ≫ e).app n σ := rfl
    _ = (rmSqMap ≫ EkModule.rmToAss).app n ((lmSq.proj rmSqMap EkModule.rmToAss e x).app n σ) :=
      congrArg (fun f => f.app n σ) (lmSqTied.toE_comp e x)
    _ = (lift (𝟙 deltaOpNerve.{u}) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ rmSqMap ≫
        EkModule.rmToAss).app n τ := congrArg ((rmSqMap ≫ EkModule.rmToAss).app n) hσ
    _ = (deltaOpRev ≫ cutNerve ≫ assReverse).app n τ :=
      congrArg (fun f => f.app n τ) rmSqMap_end_one

end Tied

namespace RMCocartesian

open SSet.LMCocartesian

/-- A map of `RM⊗` over an inert map of `Fin∗` is strongly coCartesian over `Fin∗`: carried by
`rev⁻¹` to such a map of `LM⊗`.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_of_inert {x y : RM} (f : x ⟶ y)
    (hf : FinPointed.inert ((RM.toAss ⋙ Ass.toFinPointed).map f)) :
    (RM.toAss ⋙ Ass.toFinPointed).IsStronglyCocartesian
      ((RM.toAss ⋙ Ass.toFinPointed).map f) f := by
  refine (isStronglyCocartesian_iff _ f).2 fun {z} g β hβ => ?_
  obtain ⟨h, ⟨h1, h2⟩, huniq⟩ := (isStronglyCocartesian_iff _ _).1
    (LMCocartesian.isStronglyCocartesian_of_inert (RM.revLM.map f) hf) (RM.revLM.map g) β hβ
  refine ⟨LM.revRM.map h, ⟨?_, h2⟩, fun h' ⟨h'1, h'2⟩ => ?_⟩
  · have := congrArg LM.revRM.map h1
    rw [Functor.map_comp, LM.revRM_map_revLM_map, LM.revRM_map_revLM_map] at this
    exact this
  · have := huniq (RM.revLM.map h') ⟨by rw [← Functor.map_comp, h'1], h'2⟩
    rw [← this, LM.revRM_map_revLM_map]

/-- An edge of `N(RM⊗)` at a map over an inert map of `Fin∗` is `N(RM⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_rmEdge {x y : RM} (f : x ⟶ y)
    (hf : FinPointed.inert ((RM.toAss ⋙ Ass.toFinPointed).map f)) :
    IsCocartesianEdge rmProj.{0} (ULift.up (ComposableArrows.mk₁ f)) := by
  have h := isCocartesianEdge_uliftMap _ _
    (isCocartesianEdge_nerveMap _ f (isStronglyCocartesian_of_inert f hf))
  exact h

/-- Every edge of `N(RM⊗)` over an inert map of `Fin∗` is coCartesian.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_rmProj (e : rmNerve.{0} _⦋1⦌)
    (he : FinPointed.inert (rmProj.{0}.app _ e).down.hom) :
    IsCocartesianEdge rmProj.{0} e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_rmEdge f he

/-- An edge of `N(RM⊗)` is inert in the ∞-operad `RM⊗` exactly when its image in `Fin∗` is inert.

See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_rmProj_iff (e : rmNerve.{0} _⦋1⦌) :
    IsInertOver rmProj.{0} e ↔ FinPointed.inert (rmProj.{0}.app _ e).down.hom :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_rmProj e h⟩⟩

end RMCocartesian

end SSet
