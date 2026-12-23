import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.Tied

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.EkModuleTiedSanity

variable {C E S : SSet.{u}}

/-- The map `Assoc² → LM⊗` lies over `E₁⊗ → Assoc⊗ → N(Fin∗)`: `Assoc² → LM⊗ → N(Fin∗)` equals
`Assoc² → E₁⊗ → Assoc⊗ → N(Fin∗)`, so inertness in `Assoc²` is read over the same `Fin∗` as the
∞-operad `E₁⊗`. Fails for a free `φ`, `pLM`, `pE` as `SSet.algSq` takes them.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem assocSqToLM_lmProj (e : E ⟶ assNerve.{u}) :
    assocSqToLM e ≫ lmProj = pullback.snd cutNerve e ≫ e ≫ assProj := by
  have h0 : assToLM.{u} ≫ lmToAss.{u} = 𝟙 _ := rfl
  have h : assToLM.{u} ≫ lmProj.{u} = assProj := by
    rw [lmProj, ← Category.assoc, h0, Category.id_comp]
  rw [assocSqToLM, Category.assoc, Category.assoc, h, ← Category.assoc, pullback.condition,
    Category.assoc]

/-- The edge of `Assoc²`, at `E₁⊗ = Assoc⊗` and `e = 𝟙`, over an edge `d` of `N(Δ)ᵒᵖ`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def assocSqEdge (d : deltaOpNerve.{u} _⦋1⦌) : (assocSq cutNerve.{u} (𝟙 assNerve.{u})) _⦋1⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm d) (yonedaEquiv.symm d ≫ cutNerve)
    (Category.comp_id _).symm)

/-- The image in `LM⊗` of the edge of `Assoc²` over `d` is `Cut(d)` in `Assoc⊗ ⊆ LM⊗`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem assocSqToLM_assocSqEdge (d : deltaOpNerve.{u} _⦋1⦌) :
    (assocSqToLM (𝟙 assNerve.{u})).app _ (assocSqEdge d) = (cutNerve ≫ assToLM).app _ d := by
  rw [assocSqEdge, ← yonedaEquiv_comp, assocSqToLM, pullback.lift_fst_assoc, yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- The edge `[2] → [1]` of `N(Δ)ᵒᵖ` of a face `δᵢ : [1] → [2]`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev faceEdge (i : Fin 3) : deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ i).op)

/-- The image in `Fin∗` of the edge of `Assoc²` over the inner face `δ₁ : [1] → [2]` is not inert:
`Cut(δ₁) : ⟨2⟩ → ⟨1⟩` sends both points to `1`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_inert_inner_face :
    ¬ FinPointed.inert (lmProj.{u}.app _ ((assocSqToLM (𝟙 assNerve.{u})).app _
      (assocSqEdge (faceEdge 1)))).down.hom := by
  rw [assocSqToLM_assocSqEdge]
  change ¬ ∀ j, ∃! i, (Ass.toFinPointed.map (LM.toAss.map (Ass.toLM.map
    (SimplexCategory.cutFunctor.map (SimplexCategory.δ (1 : Fin 3)).op)))).hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- Non-example (Notation 5.1.4.1): the edge of `Assoc²` over the inner face `δ₁ : [1] → [2]` is not
inert: its image `Cut(δ₁) : ⟨2⟩ → ⟨1⟩` in `LM⊗` sends both points to `1`. Fails if every edge of
`Assoc²` counted as inert, or if `Assoc² → LM⊗` were read as constant.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isInertVia_inner_face :
    ¬ IsInertVia (assocSqToLM (𝟙 assNerve.{u})) lmProj (assocSqEdge (faceEdge 1)) :=
  fun h => not_inert_inner_face h.1

/-- The edge of `Assoc²` over the outer face `δ₂ : [1] → [2]` lies over an inert map of `Fin∗`:
`Cut(δ₂) : ⟨2⟩ → ⟨1⟩` sends `1 ↦ 1`, `2 ↦ ∗`. Fails if `Cut` were replaced by a map sending the
face to an active map.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inert_outer_face :
    FinPointed.inert (lmProj.{u}.app _ ((assocSqToLM (𝟙 assNerve.{u})).app _
      (assocSqEdge (faceEdge 2)))).down.hom := by
  rw [assocSqToLM_assocSqEdge]
  change ∀ j, ∃! i, (Ass.toFinPointed.map (LM.toAss.map (Ass.toLM.map
    (SimplexCategory.cutFunctor.map (SimplexCategory.δ (2 : Fin 3)).op)))).hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- Separation from the standing `SSet.algSq`: it admits, for `φ : Assoc² → LM⊗`, the constant
map at the colour `a`; under it the inner face `δ₁` lies over an inert map of `Fin∗` (an
identity), under the print's `Assoc² → Assoc⊗ ⊆ LM⊗` it does not. So the standing text reads
inertness of edges differently for an admissible choice of its free arguments.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem separates_from_algSq :
    FinPointed.inert (lmProj.{u}.app _
      ((toUnit _ ≫ const (lmVertex (LM.ofColor .a)) :
        assocSq cutNerve.{u} (𝟙 assNerve.{u}) ⟶ lmNerve.{u}).app _
          (assocSqEdge (faceEdge 1)))).down.hom ∧
    ¬ FinPointed.inert (lmProj.{u}.app _ ((assocSqToLM (𝟙 assNerve.{u})).app _
      (assocSqEdge (faceEdge 1)))).down.hom := by
  refine ⟨?_, not_inert_inner_face⟩
  change ∀ j, ∃! i, (Ass.toFinPointed.map (LM.toAss.map (𝟙 (LM.ofColor .a)))).hom.toFun i =
    some j
  simp only [ExistsUnique]
  decide

/-- Bridge: the tied `Alg²(C)` is the standing `SSet.algSq` at the print's `Cut`, `φ`, `LM⊗`,
`pLM` and `pE = E₁⊗ → Assoc⊗ → N(Fin∗)`.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem algSqTied_eq_algSq (e : E ⟶ assNerve.{u}) (q : C ⟶ E ⊗ S) :
    algSqTied e q = algSq cutNerve e (assocSqToLM e) lmProj q (e ≫ assProj) :=
  rfl

/-- A vertex of `Alg²(C)` carries every inert morphism `f` of `Assoc²` to a morphism of `C⊗` whose
image in `Fin∗`, read through `C⊗ → E₁⊗ → Assoc⊗ → N(Fin∗)`, is inert: the fibres `C⊗_s` are
∞-operads over `E₁⊗ → Assoc⊗ → N(Fin∗)`, not over a free `pE`.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem algSqTied_inert (e : E ⟶ assNerve.{u}) (q : C ⟶ E ⊗ S)
    {v : (familyFunctorSpace (pullback.snd cutNerve.{u} e) q) _⦋0⦌}
    (hv : v ∈ (algSqTied e q).obj (op ⦋0⦌)) (f : (assocSq cutNerve.{u} e) _⦋1⦌)
    (hf : IsInertVia (assocSqToLM e) lmProj f) :
    FinPointed.inert ((e ≫ assProj).app _ ((q ≫ fst E S).app _
      ((homOfVertex ((pullback.fst _ _ : familyFunctorSpace (pullback.snd cutNerve e) q ⟶
        (ihom (assocSq cutNerve e)).obj C).app _ v)).app _ f))).down.hom := by
  dsimp only [algSqTied, algSq, familyAlgebras] at hv
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  obtain ⟨f', hf', hin, -⟩ := hB v hvB f hf
  rw [← hf']
  exact hin

/-- The comparison `N(Δ)ᵒᵖ × Δ¹ → N(Δᵒᵖ × [1])` is injective on `n`-simplices: the chain of
`Δᵒᵖ × [1]` remembers both the chain of `Δᵒᵖ` and the map `[n] → [1]`. Fails if the `Δ¹` factor
were dropped or read as constant.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpProdToArrow_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (deltaOpProdToArrow.{u}.app n) := by
  rintro ⟨⟨x⟩, y⟩ ⟨⟨x'⟩, y'⟩ h
  have h1 : x = x' := congrArg (fun F => F ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _) h
  have h2 : (SimplexCategory.toCat.map (stdSimplex.objEquiv y)).toFunctor =
      (SimplexCategory.toCat.map (stdSimplex.objEquiv y')).toFunctor :=
    congrArg (fun F => F ⋙ AsSmall.down ⋙ CategoryTheory.Prod.snd _ _) h
  have h3 : stdSimplex.objEquiv y = stdSimplex.objEquiv y' := by
    ext i : 3
    exact congrArg (fun F => F.obj i) h2
  rw [h1, stdSimplex.objEquiv.injective h3]

/-- The comparison `N(Δ)ᵒᵖ × Δ¹ → N(Δᵒᵖ × [1])` is surjective on `n`-simplices: a chain of
`Δᵒᵖ × [1]` is a chain of `Δᵒᵖ` paired with a monotone map `[n] → [1]`. With injectivity, the
comparison is a bijection on simplices, so `N(Δ)ᵒᵖ × Δ¹` and `N(Δᵒᵖ × [1])` are identified as the
print identifies them.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpProdToArrow_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (deltaOpProdToArrow.{u}.app n) := by
  intro F
  refine ⟨(ULift.up (F ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun i => (AsSmall.down.obj (F.obj i)).2,
      fun i j h => leOfHom (AsSmall.down.map (F.map (homOfLE h))).2⟩)), rfl⟩

/-- The comparison `N(Δ)ᵒᵖ × Δ¹ → N(Δᵒᵖ × [1])` is an isomorphism of simplicial sets.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpProdToArrow_isIso : IsIso deltaOpProdToArrow.{u} := by
  have : ∀ n, IsIso (deltaOpProdToArrow.{u}.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨deltaOpProdToArrow_injective n, deltaOpProdToArrow_surjective n⟩
  exact NatIso.isIso_of_isIso_app _

/-- The vertex `([0], 0)` of `N(Δ)ᵒᵖ × Δ¹` over which `SSet.lmSq` takes its base point goes to the
object `([0], 0)` of `Δᵒᵖ × [1]`, the source of `LCut([0]) → Cut([0])` under `γ`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpProdToArrow_initial :
    AsSmall.down.obj ((deltaOpProdToArrow.{u}.app _ lmSqInitialVertex).obj 0) =
      (op ⦋0⦌, (0 : Fin 2)) :=
  rfl

end SSet.EkModuleTiedSanity
