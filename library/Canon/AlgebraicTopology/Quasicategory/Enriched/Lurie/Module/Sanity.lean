import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.FoundationalLemmas.PlanarModules.ConstantOperad
import Canon.Lemmas.FoundationalLemmas.PlanarModules.EndomorphismOperators
import Canon.Lemmas.FoundationalLemmas.PlanarModules.ModuleMorphisms
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModuleCategory
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModuleQuasicategory
import Canon.Lemmas.FoundationalLemmas.PlanarModules.RightModules
import Canon.Lemmas.SSet.ArrowTriangle
import Canon.Lemmas.SSet.ArrowVertex
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveCocartesianLift

/-!
# Properties of bimodule operads and of planar module objects

Examples, non-examples and laws for the multicategories `BM`, `LM` and `RM`, and for right
module objects and their categories.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- `(l, l, m, r) → m` is a multimorphism of `BM`. Excludes the order `r⋯r m l⋯l`.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.multicategory_hom_aMinus_aMinus_m_aPlus :
    BM.multicategory.Hom [.aMinus, .aMinus, .m, .aPlus] .m := by
  simp [BM.multicategory, Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds]

/-- `(m, l) → m` and `(m, m) → m` are not multimorphisms of `BM`. Excludes the
order `r⋯r m l⋯l` and an unordered reading of the sources.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.multicategory_not_hom_m_aMinus :
    ¬ BM.multicategory.Hom [.m, .aMinus] .m ∧ ¬ BM.multicategory.Hom [.m, .m] .m := by
  simp [BM.multicategory, Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds]

/-- The empty list maps to `l` and to `r` but not to `m`.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.multicategory_hom_nil :
    BM.multicategory.Hom [] .aMinus ∧ BM.multicategory.Hom [] .aPlus ∧
      ¬ BM.multicategory.Hom [] .m := by
  simp [BM.multicategory, Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds]

/-- In the full submulticategory on all of `BM`, `(l, m, r) → m` is a multimorphism and
`(m, m) → m` is not.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.fullSubmulticategory_true :
    (BM.fullSubmulticategory fun _ => True).Hom
        [⟨.aMinus, trivial⟩, ⟨.m, trivial⟩, ⟨.aPlus, trivial⟩] ⟨.m, trivial⟩ ∧
      ¬ (BM.fullSubmulticategory fun _ => True).Hom [⟨.m, trivial⟩, ⟨.m, trivial⟩]
        ⟨.m, trivial⟩ := by
  simp [BM.fullSubmulticategory, BM.multicategory, Multicategory.pairChains,
    Multicategory.IsPairChain, BM.Color.bounds]

/-- `LM` has objects `l`, `m` and the multimorphism `(l, m) → m`. Excludes `LM` on `{m, r}`.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.leftMulticategory_hom :
    ∃ l m, BM.leftMulticategory.Hom [l, m] m ∧ l.1 = .aMinus ∧ m.1 = .m :=
  ⟨⟨.aMinus, by decide⟩, ⟨.m, by decide⟩, by
    simp [BM.leftMulticategory, BM.fullSubmulticategory, BM.multicategory,
      Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds], rfl, rfl⟩

/-- `RM` has objects `m`, `r` and the multimorphism `(m, r) → m`. Excludes `RM` on `{l, m}`.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.rightMulticategory_hom :
    ∃ m r, BM.rightMulticategory.Hom [m, r] m ∧ m.1 = .m ∧ r.1 = .aPlus :=
  ⟨⟨.m, by decide⟩, ⟨.aPlus, by decide⟩, by
    simp [BM.rightMulticategory, BM.fullSubmulticategory, BM.multicategory,
      Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds], rfl, rfl⟩

/-- `(l, m) → m` is a multimorphism of `LM` and `(m, l) → m` is not.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.leftMulticategory_hom_aMinus_m :
    BM.leftMulticategory.Hom [⟨.aMinus, by decide⟩, ⟨.m, by decide⟩] ⟨.m, by decide⟩ ∧
      ¬ BM.leftMulticategory.Hom [⟨.m, by decide⟩, ⟨.aMinus, by decide⟩] ⟨.m, by decide⟩ := by
  simp [BM.leftMulticategory, BM.fullSubmulticategory, BM.multicategory,
    Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds]

/-- `(m, r) → m` is a multimorphism of `RM` and `(r, m) → m` is not.
Catalogue: ht-def-the-multicategory-bm-and-its-submulticategories-lm-rm. -/
theorem BM.rightMulticategory_hom_m_aPlus :
    BM.rightMulticategory.Hom [⟨.m, by decide⟩, ⟨.aPlus, by decide⟩] ⟨.m, by decide⟩ ∧
      ¬ BM.rightMulticategory.Hom [⟨.aPlus, by decide⟩, ⟨.m, by decide⟩] ⟨.m, by decide⟩ := by
  simp [BM.rightMulticategory, BM.fullSubmulticategory, BM.multicategory,
    Multicategory.pairChains, Multicategory.IsPairChain, BM.Color.bounds]

end CategoryTheory

namespace SSet

/-- The simplex `(0, …, 0, 1, …, 1)` of `Δ¹` over `[n]` with its first `k` entries `0`. -/
def stepSimplex (n k : ℕ) : Functor.Elements (Δ[1] : SSet.{0}) :=
  Functor.elementsMk _ (op ⦋n⦌) (stdSimplex.objMk ⟨fun j => if j.val < k then 0 else 1,
    fun a b h => by
      dsimp only
      split_ifs <;> first | decide | (exfalso; have := Fin.le_def.1 h; omega)⟩)

/-- The vertex of `N(LM)` at an object. -/
abbrev vtxLM (X : PlanarLM) : (uliftFunctor.obj (nerve PlanarLM) : SSet.{u}) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ X)

/-- The vertex of `N(RM)` at an object. -/
abbrev vtxRM (X : PlanarRM) : (uliftFunctor.obj (nerve PlanarRM) : SSet.{u}) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ X)

/-- The vertex of `N(Simp(Δ¹))` at an object. -/
abbrev vtxBM (X : Functor.Elements (Δ[1] : SSet.{0})) :
    (uliftFunctor.obj (nerve (Functor.Elements (Δ[1] : SSet.{0}))) : SSet.{u}) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ X)

/-- The vertex of `Fun_S(A, C)` named by `F : A → C` over `S`. -/
def modVertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    (relativeFunctorSpace f p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The vertex named by `F` names `F`. -/
theorem toHom_modVertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C)
    (hF : F ≫ p = f) : relativeFunctorSpace.toHom (modVertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, modVertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Restriction along `g` precomposes the named functor with `g`. -/
theorem toHom_modPrecomp {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst ((ihom A').map q) _).app _
        ((relativeFunctorSpace.precomp g h q).app _ v) =
      ((MonoidalClosed.pre g).app C).app _ ((pullback.fst ((ihom A).map q) _).app _ v) :=
    congrArg (fun φ : relativeFunctorSpace f q ⟶ (ihom A').obj C => φ.app (op ⦋0⦌) v)
      (pullback.lift_fst _ _ _)
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- Every edge is `𝟙`-coCartesian. -/
theorem modIsCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- A vertex of `C` over `x` lifts to a vertex of the fibre `q⁻¹(x)`. -/
theorem modFiber_exists {C X : SSet.{u}} (q : C ⟶ X) (x : X _⦋0⦌) (c : C _⦋0⦌)
    (h : q.app _ c = x) : ∃ v : (fiber q x) _⦋0⦌, (pullback.fst q (const x)).app _ v = c := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm c) (𝟙 Δ[0]) (yonedaEquiv.injective ?_)), ?_⟩
  · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, h, ArrowVertex.const_app]
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `S`. -/
theorem toHom_comp_eq {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc : yonedaEquiv.symm v ≫ pullback.fst _ _ ≫ (ihom A).map q =
      yonedaEquiv.symm v ≫ pullback.snd _ _ ≫ const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) :=
    congrArg _ pullback.condition
  rw [← Category.assoc, ← Category.assoc, yonedaEquiv_symm_comp,
    stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm v ≫ pullback.snd _ _) (𝟙 _),
    Category.id_comp] at hc
  replace hc := hc.trans ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right, hc,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A vertex of `Fun_S(A, C)` is determined by the functor it names (vertex
extensionality through `toHom`). -/
theorem relativeFunctorSpace_vertex_ext {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    {v w : (relativeFunctorSpace f q) _⦋0⦌}
    (h : relativeFunctorSpace.toHom v = relativeFunctorSpace.toHom w) : v = w := by
  have key : ∀ F : ((ihom A).obj C) _⦋0⦌,
      yonedaEquiv.symm F = curry (fst A Δ[0] ≫ homOfVertex F) := by
    intro F
    rw [homOfVertex, ← Category.assoc,
      show fst A Δ[0] ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _),
      Category.id_comp, curry_uncurry]
  refine ArrowVertex.pullback_vertex_ext (yonedaEquiv.symm.injective ?_)
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [key, key]
  exact congrArg (fun φ => curry (fst A Δ[0] ≫ φ)) h

/-- Over `𝟙 N(Δᵒᵖ)` every functor preserves inert edges, so `Alg_O(Δᵒᵖ)` is everything. -/
theorem mem_planarOperadAlgebras_id {O : SSet.{u}} (π : O ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace π (𝟙 deltaOpNerve.{u})) _⦋0⦌) :
    v ∈ (planarOperadAlgebras π (𝟙 deltaOpNerve.{u})).obj (op ⦋0⦌) := by
  have hle : (⊤ : (relativeFunctorSpace π (𝟙 deltaOpNerve.{u})).Subcomplex) ≤
      planarOperadAlgebras π (𝟙 deltaOpNerve.{u}) := by
    apply le_sSup
    intro s _
    have h := toHom_comp_eq s
    rw [Category.comp_id] at h
    rw [h]
    exact fun e he => ⟨he.1, modIsCocartesianEdge_id _⟩
  exact hle _ trivial

/-- `(0,1)`, `(0,0)` and `(1)` (over `[0]`) are in `LM`; `(0,1,1)` and `(1,1)` are not.
Excludes `LM` without the module objects `(0,…,0,1)` and `LM` read at the wrong end.
Catalogue: ht-def-left-module. -/
theorem isPlanarLMObject_examples :
    IsPlanarLMObject (stepSimplex 1 1) ∧ IsPlanarLMObject (stepSimplex 1 2) ∧
      IsPlanarLMObject (stepSimplex 0 0) ∧ ¬ IsPlanarLMObject (stepSimplex 2 1) ∧
      ¬ IsPlanarLMObject (stepSimplex 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold IsPlanarLMObject <;> decide

/-- The module object `(0,1)` of `Simp(Δ¹)` over `[1]`, written out as the identity of
`[1]`, is in `LM`. Excludes `LM` without the module objects `(0,…,0,1)`.
Catalogue: ht-def-left-module. -/
theorem isPlanarLMObject_zero_one :
    IsPlanarLMObject
      (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) := by
  unfold IsPlanarLMObject; decide

/-- `LM → Δᵒᵖ` sends `(0,0,1)` to `[2]`, as Mathlib's projection `Simp(Δ¹) → Δᵒᵖ` does.
Catalogue: ht-def-left-module. -/
theorem planarLMProj_app_vertex (h : IsPlanarLMObject (stepSimplex 2 2)) :
    planarLMProj.{u}.app _ (vtxLM.{u} ⟨stepSimplex 2 2, h⟩) =
        deltaOpVertex 2 ∧
      planarLMProj.{u}.app _ (vtxLM.{u} ⟨stepSimplex 2 2, h⟩) =
        (uliftFunctor.map (nerveMap (CategoryOfElements.π (Δ[1] : SSet.{0})))).app _
          (vtxBM.{u} (stepSimplex 2 2)) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- A left module carries inert edges of `LM` to inert edges of `M`. Excludes
`LMod(M)` as all functors over `Δᵒᵖ`.
Catalogue: ht-def-left-module. -/
theorem planarLeftModules_inert {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace planarLMProj.{u} ρ) _⦋0⦌)
    (hv : v ∈ (planarLeftModules ρ).obj (op ⦋0⦌))
    (e : (uliftFunctor.obj (nerve PlanarLM) : SSet.{u}) _⦋1⦌)
    (he : IsPlanarInertEdge planarLMProj.{u} e) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [planarLeftModules, planarOperadAlgebras, edgePreservingFunctors,
    Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  exact hB _ hvB _ he

/-- The identity of `LM` is a left module in `LM` (the tautological left module).
Catalogue: ht-def-left-module. -/
theorem idSection_mem_planarLeftModules :
    modVertexOfHom (𝟙 _) (f := planarLMProj.{u}) (p := planarLMProj.{u}) (Category.id_comp _) ∈
      (planarLeftModules planarLMProj.{u}).obj (op ⦋0⦌) := by
  have hv := toHom_modVertexOfHom (𝟙 _) (f := planarLMProj.{u}) (p := planarLMProj.{u})
    (Category.id_comp _)
  have hle : Subcomplex.ofSimplex (modVertexOfHom (𝟙 _) (f := planarLMProj.{u})
      (p := planarLMProj.{u}) (Category.id_comp _)) ≤
      Subcomplex.largestWith _ 0 fun v => ∀ e, IsPlanarInertEdge planarLMProj.{u} e →
        IsPlanarInertEdge planarLMProj.{u} ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    exact fun e he => he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- `(0,1)`, `(1,1)` and `(0)` (over `[0]`) are in `RM`; `(0,0)` and `(0,0,1)` are not.
Excludes `RM` read at the wrong end and `RM` without the objects `(1,…,1)`.
Catalogue: ht-def-right-module. -/
theorem isPlanarRMObject_examples :
    IsPlanarRMObject (stepSimplex 1 1) ∧ IsPlanarRMObject (stepSimplex 1 0) ∧
      IsPlanarRMObject (stepSimplex 0 1) ∧ ¬ IsPlanarRMObject (stepSimplex 1 2) ∧
      ¬ IsPlanarRMObject (stepSimplex 2 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold IsPlanarRMObject <;> decide

/-- The module object `(0,1)` of `Simp(Δ¹)` over `[1]`, written out as the identity of
`[1]`, is in `RM`. Excludes `RM` read at the wrong end, every entry but the last `1`.
Catalogue: ht-def-right-module. -/
theorem isPlanarRMObject_zero_one :
    IsPlanarRMObject
      (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) (stdSimplex.objMk OrderHom.id)) := by
  unfold IsPlanarRMObject; decide

/-- The module object `(0)` over `[0]`, a `0` followed by no `1`, is in `RM`,
as is `(1)`. Excludes `RM` whose only object over `[0]` is `(1)`.
Catalogue: ht-def-right-module. -/
theorem isPlanarRMObject_length_zero :
    IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋0⦌)
        (stdSimplex.const 1 0 _)) ∧
      IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋0⦌)
        (stdSimplex.const 1 1 _)) := by
  unfold IsPlanarRMObject; decide

/-- `RM → Δᵒᵖ` sends `(0,1,1)` to `[2]`, as Mathlib's projection `Simp(Δ¹) → Δᵒᵖ` does.
Catalogue: ht-def-right-module. -/
theorem planarRMProj_app_vertex (h : IsPlanarRMObject (stepSimplex 2 1)) :
    planarRMProj.{u}.app _ (vtxRM.{u} ⟨stepSimplex 2 1, h⟩) =
        deltaOpVertex 2 ∧
      planarRMProj.{u}.app _ (vtxRM.{u} ⟨stepSimplex 2 1, h⟩) =
        (uliftFunctor.map (nerveMap (CategoryOfElements.π (Δ[1] : SSet.{0})))).app _
          (vtxBM.{u} (stepSimplex 2 1)) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The identity of `RM` is a right module in `RM` (the tautological right module).
Catalogue: ht-def-right-module. -/
theorem idSection_mem_planarRightModules :
    modVertexOfHom (𝟙 _) (f := planarRMProj.{u}) (p := planarRMProj.{u}) (Category.id_comp _) ∈
      (planarRightModules planarRMProj.{u}).obj (op ⦋0⦌) := by
  have hv := toHom_modVertexOfHom (𝟙 _) (f := planarRMProj.{u}) (p := planarRMProj.{u})
    (Category.id_comp _)
  have hle : Subcomplex.ofSimplex (modVertexOfHom (𝟙 _) (f := planarRMProj.{u})
      (p := planarRMProj.{u}) (Category.id_comp _)) ≤
      Subcomplex.largestWith _ 0 fun v => ∀ e, IsPlanarInertEdge planarRMProj.{u} e →
        IsPlanarInertEdge planarRMProj.{u} ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    exact fun e he => he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The places at which a right module has values: an object `(0, …, 0, 1, …, 1)` of `Simp(Δ¹)`
over `[n]` with `k` zeros is one of them exactly when `k ≤ 1`, and the value there lies over
`[n]`. -/
theorem planarRightModules_values (n k : ℕ) (hk : k ≤ n + 1) :
    (∃ X : PlanarRM, X.obj = stepSimplex n k ∧
      ∀ v ∈ (planarRightModules planarRMProj.{0}).obj (op ⦋0⦌),
        planarRMProj.{0}.app _ ((relativeFunctorSpace.toHom v).app _ (vtxRM.{0} X)) =
          deltaOpVertex n) ↔ k ≤ 1 := by
  constructor
  · rintro ⟨⟨X, hX⟩, rfl, -⟩
    by_contra hk1
    have h := hX (⟨1, by omega⟩ : Fin (n + 1)) (Fin.ne_of_val_ne (by simp))
    change (if (1 : ℕ) < k then (0 : Fin 2) else 1) = 1 at h
    rw [if_pos (by omega)] at h
    exact absurd h (by decide)
  · intro hk1
    refine ⟨⟨stepSimplex n k, fun j hj => ?_⟩, rfl, fun v _ => ?_⟩
    · change (if (j : ℕ) < k then (0 : Fin 2) else 1) = 1
      exact if_neg fun hlt => hj (Fin.ext (show (j : ℕ) = 0 by omega))
    · refine (congrArg (fun φ : (uliftFunctor.{0}.obj (nerve PlanarRM) : SSet.{0}) ⟶ _ =>
        φ.app (op ⦋0⦌) (vtxRM.{0} _)) (toHom_comp_eq v)).trans ?_
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- `i([2]) = (0,0,0)` and `j([2]) = (1,1,1)`. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarAlgebraInclusion_obj_two :
    (planarLMAlgebraInclusion.obj (op ⦋2⦌)).obj = stepSimplex 2 3 ∧
      (planarRMAlgebraInclusion.obj (op ⦋2⦌)).obj = stepSimplex 2 0 :=
  ⟨Sigma.ext rfl (heq_of_eq (stdSimplex.ext _ _ (by decide))),
    Sigma.ext rfl (heq_of_eq (stdSimplex.ext _ _ (by decide)))⟩

/-- The tautological left module restricts along `i` to `i` itself.
Catalogue: ht-def-module-over-an-algebra. -/
theorem planarLeftModuleRestriction_idSection :
    relativeFunctorSpace.toHom ((planarLeftModuleRestriction planarLMProj.{u}).app _
      ⟨_, idSection_mem_planarLeftModules⟩) =
        uliftFunctor.map (nerveMap planarLMAlgebraInclusion) := by
  have h := toHom_modPrecomp (uliftFunctor.map (nerveMap planarLMAlgebraInclusion))
    (f := planarLMProj.{u}) (f' := 𝟙 deltaOpNerve.{u}) rfl planarLMProj.{u}
    (modVertexOfHom (𝟙 _) (f := planarLMProj.{u}) (p := planarLMProj.{u}) (Category.id_comp _))
  rw [toHom_modVertexOfHom, Category.comp_id] at h
  exact h

/-- The tautological right module restricts along `j` to `j` itself.
Catalogue: ht-def-module-over-an-algebra. -/
theorem planarRightModuleRestriction_idSection :
    relativeFunctorSpace.toHom ((planarRightModuleRestriction planarRMProj.{u}).app _
      ⟨_, idSection_mem_planarRightModules⟩) =
        uliftFunctor.map (nerveMap planarRMAlgebraInclusion) := by
  have h := toHom_modPrecomp (uliftFunctor.map (nerveMap planarRMAlgebraInclusion))
    (f := planarRMProj.{u}) (f' := 𝟙 deltaOpNerve.{u}) rfl planarRMProj.{u}
    (modVertexOfHom (𝟙 _) (f := planarRMProj.{u}) (p := planarRMProj.{u}) (Category.id_comp _))
  rw [toHom_modVertexOfHom, Category.comp_id] at h
  exact h

/-- Every vertex of `LMod_A(M)` is a left module restricting along `i` to `A`. Excludes the fibre
taken over `j^*` or not taken at all. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarLeftModulesOver_over {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌)
    (N : (planarLeftModulesOver ρ A) _⦋0⦌) :
    (planarLeftModuleRestriction ρ).app _
        ((pullback.fst _ _ : planarLeftModulesOver ρ A ⟶ (planarLeftModules ρ : SSet.{u})).app _
          N) =
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A := by
  change ((pullback.fst _ _ : planarLeftModulesOver ρ A ⟶ (planarLeftModules ρ : SSet.{u})) ≫
    planarLeftModuleRestriction ρ).app _ N = _
  rw [pullback.condition]
  exact ArrowVertex.const_app _ _

/-- Every vertex of `RMod_A(M)` is a right module restricting along `j` to `A`.
Catalogue: ht-def-module-over-an-algebra. -/
theorem planarRightModulesOver_over {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌)
    (N : (planarRightModulesOver ρ A) _⦋0⦌) :
    (planarRightModuleRestriction ρ).app _
        ((pullback.fst _ _ : planarRightModulesOver ρ A ⟶ (planarRightModules ρ : SSet.{u})).app _
          N) =
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A := by
  change ((pullback.fst _ _ : planarRightModulesOver ρ A ⟶ (planarRightModules ρ : SSet.{u})) ≫
    planarRightModuleRestriction ρ).app _ N = _
  rw [pullback.condition]
  exact ArrowVertex.const_app _ _

/-- Converse of `planarLeftModulesOver_over`: a left module `N` with `i^*N = A` is the image in
`LMod(M)` of a vertex of `LMod_A(M)`. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarLeftModulesOver_of_restriction {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌)
    (N : (planarLeftModules ρ : SSet.{u}) _⦋0⦌)
    (h : (planarLeftModuleRestriction ρ).app _ N =
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A) :
    ∃ v : (planarLeftModulesOver ρ A) _⦋0⦌,
      (pullback.fst _ _ : planarLeftModulesOver ρ A ⟶ (planarLeftModules ρ : SSet.{u})).app _ v =
        N :=
  modFiber_exists _ _ N h

/-- Converse of `planarRightModulesOver_over`: a right module `N` with `j^*N = A` is the image in
`RMod(M)` of a vertex of `RMod_A(M)`. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarRightModulesOver_of_restriction {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ : SSet.{u}) _⦋0⦌)
    (N : (planarRightModules ρ : SSet.{u}) _⦋0⦌)
    (h : (planarRightModuleRestriction ρ).app _ N =
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) ρ).ι.app _ A) :
    ∃ v : (planarRightModulesOver ρ A) _⦋0⦌,
      (pullback.fst _ _ : planarRightModulesOver ρ A ⟶ (planarRightModules ρ : SSet.{u})).app _
        v = N :=
  modFiber_exists _ _ N h

/-- For `M = N(Δᵒᵖ)`, `ρ = 𝟙` and any algebra `A`, `LMod_A(Δᵒᵖ)` has
exactly one vertex, the projection `LM → Δᵒᵖ`. Excludes an empty fibre (a base point `i^*` misses)
and a fibre not cut down to a single module. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarLeftModulesOver_deltaOpNerve
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    Nonempty ((planarLeftModulesOver (𝟙 deltaOpNerve.{u}) A) _⦋0⦌) ∧
      Subsingleton ((planarLeftModulesOver (𝟙 deltaOpNerve.{u}) A) _⦋0⦌) := by
  have hid : ∀ {X : SSet.{u}} {f : X ⟶ deltaOpNerve.{u}}
      (v : (relativeFunctorSpace f (𝟙 deltaOpNerve.{u})) _⦋0⦌),
      relativeFunctorSpace.toHom v = f := fun v => (toHom_comp_eq v).trans rfl
  refine ⟨?_, ⟨fun v w => ArrowVertex.pullback_vertex_ext (Subtype.ext
    (relativeFunctorSpace_vertex_ext ((hid _).trans (hid _).symm)))
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩⟩
  obtain ⟨v, -⟩ := planarLeftModulesOver_of_restriction (𝟙 deltaOpNerve.{u}) A
    ⟨modVertexOfHom planarLMProj.{u} (Category.comp_id _), mem_planarOperadAlgebras_id _ _⟩
    (relativeFunctorSpace_vertex_ext ((hid _).trans (hid _).symm))
  exact ⟨v⟩

/-- For `M = N(Δᵒᵖ)`, `ρ = 𝟙` and any algebra `A`, `RMod_A(Δᵒᵖ)` has
exactly one vertex, the projection `RM → Δᵒᵖ`. Catalogue: ht-def-module-over-an-algebra. -/
theorem planarRightModulesOver_deltaOpNerve
    (A : (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    Nonempty ((planarRightModulesOver (𝟙 deltaOpNerve.{u}) A) _⦋0⦌) ∧
      Subsingleton ((planarRightModulesOver (𝟙 deltaOpNerve.{u}) A) _⦋0⦌) := by
  have hid : ∀ {X : SSet.{u}} {f : X ⟶ deltaOpNerve.{u}}
      (v : (relativeFunctorSpace f (𝟙 deltaOpNerve.{u})) _⦋0⦌),
      relativeFunctorSpace.toHom v = f := fun v => (toHom_comp_eq v).trans rfl
  refine ⟨?_, ⟨fun v w => ArrowVertex.pullback_vertex_ext (Subtype.ext
    (relativeFunctorSpace_vertex_ext ((hid _).trans (hid _).symm)))
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩⟩
  obtain ⟨v, -⟩ := planarRightModulesOver_of_restriction (𝟙 deltaOpNerve.{u}) A
    ⟨modVertexOfHom planarRMProj.{u} (Category.comp_id _), mem_planarOperadAlgebras_id _ _⟩
    (relativeFunctorSpace_vertex_ext ((hid _).trans (hid _).symm))
  exact ⟨v⟩

/-- A right module carries inert edges of `RM` to inert edges of `M`. Excludes
the reading of `RMod(M)` as all functors `RM → M` over `Δᵒᵖ`.
Catalogue: ht-def-right-module. -/
theorem planarRightModules_inert {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace planarRMProj.{u} ρ) _⦋0⦌)
    (hv : v ∈ (planarRightModules ρ).obj (op ⦋0⦌))
    (e : (uliftFunctor.obj (nerve PlanarRM) : SSet.{u}) _⦋1⦌)
    (he : IsPlanarInertEdge planarRMProj.{u} e) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [planarRightModules, planarOperadAlgebras, edgePreservingFunctors,
    Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  exact hB _ hvB _ he

/-- A functor `RM → M` over `Δᵒᵖ` that carries inert edges of `RM`
to inert edges of `M` is a right module. Excludes a reading of `RMod(M)` narrower than the inert
clause, the empty one among them.
Catalogue: ht-def-right-module. -/
theorem planarRightModules_of_inert {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace planarRMProj.{u} ρ) _⦋0⦌)
    (hv : ∀ e, IsPlanarInertEdge planarRMProj.{u} e →
      IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e)) :
    v ∈ (planarRightModules ρ).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤
      Subcomplex.largestWith _ 0 fun w => ∀ e, IsPlanarInertEdge planarRMProj.{u} e →
        IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom w).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hv
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The vertices of `RMod(M)` are the functors `RM → M` that are morphisms of
generalized non-symmetric ∞-operads: over `Δᵒᵖ`, and carrying the coCartesian edges of `RM` over
inert maps to coCartesian edges of `M`. This holds for every `ρ`, so for the generalized
non-symmetric ∞-operads `M` of the source among them.
Catalogue: ht-def-right-module. -/
theorem mem_planarRightModules_iff {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace planarRMProj.{u} ρ) _⦋0⦌) :
    v ∈ (planarRightModules ρ).obj (op ⦋0⦌) ↔
      IsGeneralizedOperadMap planarRMProj.{u} ρ (relativeFunctorSpace.toHom v) := by
  refine ⟨fun hv => ⟨toHom_comp_eq v, fun e he => (planarRightModules_inert ρ v hv e he).2⟩,
    fun h => planarRightModules_of_inert ρ v fun e he => ⟨?_, h.2 e he⟩⟩
  have h1 : ρ.app _ ((relativeFunctorSpace.toHom v).app _ e) = planarRMProj.{u}.app _ e :=
    congrArg (fun φ : (uliftFunctor.obj (nerve PlanarRM) : SSet.{u}) ⟶ deltaOpNerve.{u} =>
      φ.app _ e) h.1
  rw [h1]
  exact he.1

/-- Every morphism of generalized non-symmetric ∞-operads `RM → M` is named by
a vertex of `RMod(M)`, which is unique by `relativeFunctorSpace_vertex_ext`.
Catalogue: ht-def-right-module. -/
theorem exists_mem_planarRightModules {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    (φ : (uliftFunctor.obj (nerve PlanarRM) : SSet.{u}) ⟶ M)
    (hφ : IsGeneralizedOperadMap planarRMProj.{u} ρ φ) :
    ∃ v ∈ (planarRightModules ρ).obj (op ⦋0⦌), relativeFunctorSpace.toHom v = φ :=
  ⟨modVertexOfHom φ hφ.1, (mem_planarRightModules_iff ρ _).2
    ((toHom_modVertexOfHom φ hφ.1).symm ▸ hφ), toHom_modVertexOfHom φ hφ.1⟩

/-- `RMod(M)` is the full subcomplex of `Fun_{Δᵒᵖ}(RM, M)` on the right
modules: a simplex lies in it exactly when all its vertices do. Excludes a reading that keeps
only some of the simplices between right modules.
Catalogue: ht-def-right-module. -/
theorem mem_planarRightModules_iff_vertices {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u}) {k : ℕ}
    (s : (relativeFunctorSpace planarRMProj.{u} ρ) _⦋k⦌) :
    s ∈ (planarRightModules ρ).obj (op ⦋k⦌) ↔
      ∀ g : ⦋0⦌ ⟶ ⦋k⦌, (relativeFunctorSpace planarRMProj.{u} ρ).map g.op s ∈
        (planarRightModules ρ).obj (op ⦋0⦌) := by
  simp only [planarRightModules, planarOperadAlgebras, edgePreservingFunctors]
  rw [ArrowVertex.mem_largestWith_zero_iff]
  exact forall_congr' fun g => ⟨fun h => ArrowVertex.mem_largestWith_zero.2 h,
    fun h => ArrowVertex.mem_largestWith_zero.1 h⟩

/-- An object over `[n]` of the category of operators of the monoidal poset `(P, ⊔, ⊥)`:
an `n`-tuple `(x₁, …, x_n)` of elements of `P`, recorded by its partial joins
`val s t = x_{s+1} ⊔ ⋯ ⊔ x_t` for `s < t` (and `⊥` otherwise). -/
structure SupOperators (P : Type) [SemilatticeSup P] [OrderBot P] where
  /-- The object `[n]` of `Δ` under the tuple. -/
  base : SimplexCategory
  /-- The join of the entries between the positions `s` and `t`. -/
  val : Fin (base.len + 1) → Fin (base.len + 1) → P
  /-- An empty stretch has join `⊥`. -/
  val_of_le : ∀ s t, t ≤ s → val s t = ⊥
  /-- The join over a stretch is the join over its two parts. -/
  val_sup : ∀ s t u, s ≤ t → t ≤ u → val s u = val s t ⊔ val t u

namespace SupOperators

variable {P : Type} [SemilatticeSup P] [OrderBot P]

/-- A morphism `(x₁, …, x_n) → (y₁, …, y_p)` of the category of operators over a map
`φ : [p] → [n]` of `Δ`: the join of the `x_i` with `φ(j - 1) < i ≤ φ(j)` is at most `y_j`. -/
instance : Category (SupOperators P) where
  Hom X Y := {φ : Y.base ⟶ X.base //
    ∀ s t, X.val (φ.toOrderHom s) (φ.toOrderHom t) ≤ Y.val s t}
  id X := ⟨𝟙 _, fun _ _ => le_rfl⟩
  comp f g := ⟨g.1 ≫ f.1, fun s t => (f.2 _ _).trans (g.2 s t)⟩

/-- The projection of the category of operators to `Δᵒᵖ`. -/
def proj (P : Type) [SemilatticeSup P] [OrderBot P] : SupOperators P ⥤ SimplexCategoryᵒᵖ where
  obj X := op X.base
  map f := f.1.op

/-- A morphism of the category of operators over `φ` whose target is the tuple of the
joins `y_j = ⨆ {x_i | φ(j - 1) < i ≤ φ(j)}` is coCartesian over `Δᵒᵖ`, in the sense of ordinary
category theory. -/
theorem exists_unique_lift {X Y : SupOperators P} (f : X ⟶ Y)
    (hf : ∀ s t, Y.val s t = X.val (f.1.toOrderHom s) (f.1.toOrderHom t)) ⦃Z : SupOperators P⦄
    (g : X ⟶ Z) (w : (proj P).obj Y ⟶ (proj P).obj Z)
    (hw : (proj P).map f ≫ w = (proj P).map g) :
    ∃! h : Y ⟶ Z, (proj P).map h = w ∧ f ≫ h = g := by
  have hg : w.unop ≫ f.1 = g.1 := congrArg Quiver.Hom.unop hw
  refine ⟨⟨w.unop, fun s t => ?_⟩, ⟨rfl, Subtype.ext hg⟩, fun h hh => Subtype.ext ?_⟩
  · rw [hf]
    have h1 := g.2 s t
    rw [← hg] at h1
    exact h1
  · exact congrArg Quiver.Hom.unop hh.1

/-- The one-entry tuple `(x)` over `[1]` of the category of operators. -/
def single (x : P) : SupOperators P where
  base := ⦋1⦌
  val s t := if s < t then x else ⊥
  val_of_le s t hts := if_neg (not_lt.2 hts)
  val_sup s t u hst htu := by
    rcases hst.eq_or_lt with rfl | hst'
    · rw [if_neg (lt_irrefl _), bot_sup_eq]
    rcases htu.eq_or_lt with rfl | htu'
    · rw [if_neg (lt_irrefl t), sup_bot_eq]
    have h1 : (⦋1⦌ : SimplexCategory).len = 1 := rfl
    have h2 := u.isLt
    exact absurd (Fin.lt_def.1 hst') (by have := Fin.lt_def.1 htu'; omega)

/-- The morphisms `(x) → (y)` of the category of operators over the identity of `[1]`
are the inequalities `x ≤ y`. -/
theorem exists_single_hom_iff (x y : P) :
    (∃ f : single x ⟶ single y, f.1 = 𝟙 _) ↔ x ≤ y := by
  constructor
  · rintro ⟨f, hf⟩
    have h := f.2 0 1
    rw [hf] at h
    exact h
  · intro h
    refine ⟨⟨𝟙 _, fun s t => ?_⟩, rfl⟩
    show (if s < t then x else ⊥) ≤ if s < t then y else ⊥
    split_ifs
    · exact h
    · exact le_rfl

end SupOperators

section ModuleExample

variable {P : Type} [SemilatticeSup P] [OrderBot P]

/-- The join of a stretch of a module tuple `(m, b, …, b)` or of an algebra tuple
`(b, …, b)` that starts at a vertex over `x` and ends at a later vertex over `y` of `Δ¹`: it is
`b` if the stretch starts over `1`, `m` if it runs from over `0` to over `1`, and `⊥` if it
stays over `0`. -/
def supStretch (b m : P) (x y : Fin 2) : P := if x = 1 then b else if y = 1 then m else ⊥

/-- The stretches of a module tuple add up, as `b ≤ m`. -/
theorem supStretch_sup {b m : P} (h : b ≤ m) {x y z : Fin 2} (hxy : x ≤ y) (hyz : y ≤ z) :
    supStretch b m x z = supStretch b m x y ⊔ supStretch b m y z := by
  revert hxy hyz
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [supStretch, h]

/-- The vertices of an object `(i₀, …, i_k)` of `Simp(Δ¹)`, as a monotone map to
`{0, 1}`. -/
abbrev simpVertices (X : Functor.Elements (Δ[1] : SSet.{0})) : Fin (X.1.unop.len + 1) →o Fin 2 :=
  (stdSimplex.objEquiv X.2).toOrderHom

/-- A morphism `(i₀, …, i_k) → (i_{φ(0)}, …, i_{φ(m)})` of `Simp(Δ¹)` reindexes the
vertices along `φ`. -/
theorem simpVertices_of_hom {X Y : Functor.Elements (Δ[1] : SSet.{0})} (f : X ⟶ Y)
    (s : Fin (Y.1.unop.len + 1)) :
    simpVertices Y s = simpVertices X (f.1.unop.toOrderHom s) := by
  have h : simpVertices Y = (stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map f.1 X.2)).toOrderHom :=
    congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom) f.2.symm
  rw [h]
  rfl

variable (a' a m : P)

/-- The entry put on the gaps over `(1, 1)` of an object `(i₀, …, i_k)` of `Simp(Δ¹)`:
`a'` when the object starts with `0`, and `a` when it is `(1, …, 1)`. -/
def supAlgEntry (X : Functor.Elements (Δ[1] : SSet.{0})) : P :=
  if simpVertices X 0 = 0 then a' else a

variable {a' a m}

omit [OrderBot P] in
/-- The entry over `(1, 1)` grows along the morphisms of `Simp(Δ¹)`, as `a' ≤ a`. -/
theorem supAlgEntry_le_of_hom (h' : a' ≤ a) {X Y : Functor.Elements (Δ[1] : SSet.{0})}
    (f : X ⟶ Y) : supAlgEntry a' a X ≤ supAlgEntry a' a Y := by
  unfold supAlgEntry
  split_ifs with hX hY hY
  · exact le_rfl
  · exact h'
  · refine absurd ?_ hX
    have h1 : simpVertices X 0 ≤ simpVertices X (f.1.unop.toOrderHom 0) :=
      (simpVertices X).monotone (Fin.zero_le _)
    rw [← simpVertices_of_hom f, hY] at h1
    exact Fin.le_zero_iff.1 h1
  · exact le_rfl

omit [OrderBot P] in
/-- The entry over `(1, 1)` is at most `m`, as `a' ≤ a ≤ m`. -/
theorem supAlgEntry_le (h' : a' ≤ a) (h : a ≤ m) (X : Functor.Elements (Δ[1] : SSet.{0})) :
    supAlgEntry a' a X ≤ m := by
  unfold supAlgEntry
  split_ifs
  · exact h'.trans h
  · exact h

variable (a' a m) in
/-- The tuple of the category of operators of `(P, ⊔, ⊥)` put on an object of
`Simp(Δ¹)`: `m` on the gap `(0, 1)`, the entry `supAlgEntry` on the gaps `(1, 1)`, `⊥` on the
gaps `(0, 0)`. -/
def supModuleObj (h' : a' ≤ a) (h : a ≤ m) (X : Functor.Elements (Δ[1] : SSet.{0})) :
    SupOperators P where
  base := X.1.unop
  val s t :=
    if s < t then supStretch (supAlgEntry a' a X) m (simpVertices X s) (simpVertices X t) else ⊥
  val_of_le s t hts := if_neg (not_lt.2 hts)
  val_sup s t u hst htu := by
    rcases hst.eq_or_lt with rfl | hst'
    · rw [if_neg (lt_irrefl _), bot_sup_eq]
    rcases htu.eq_or_lt with rfl | htu'
    · rw [if_neg (lt_irrefl t), sup_bot_eq]
    rw [if_pos (hst'.trans htu'), if_pos hst', if_pos htu']
    exact supStretch_sup (supAlgEntry_le h' h X) ((simpVertices X).monotone hst)
      ((simpVertices X).monotone htu)

/-- The tuples `supModuleObj` are compatible with the morphisms of `Simp(Δ¹)`. -/
theorem supModuleObj_val_le (h' : a' ≤ a) (h : a ≤ m)
    {X Y : Functor.Elements (Δ[1] : SSet.{0})} (f : X ⟶ Y) (s t : Fin (Y.1.unop.len + 1)) :
    (supModuleObj a' a m h' h X).val (f.1.unop.toOrderHom s) (f.1.unop.toOrderHom t) ≤
      (supModuleObj a' a m h' h Y).val s t := by
  show (if f.1.unop.toOrderHom s < f.1.unop.toOrderHom t then
      supStretch (supAlgEntry a' a X) m (simpVertices X (f.1.unop.toOrderHom s))
        (simpVertices X (f.1.unop.toOrderHom t)) else ⊥) ≤
    if s < t then supStretch (supAlgEntry a' a Y) m (simpVertices Y s) (simpVertices Y t) else ⊥
  by_cases hst : s < t
  · rw [if_pos hst, simpVertices_of_hom f s, simpVertices_of_hom f t]
    split_ifs
    · unfold supStretch
      split_ifs
      · exact supAlgEntry_le_of_hom h' f
      · exact le_rfl
      · exact le_rfl
    · exact bot_le
  · rw [if_neg hst, if_neg (not_lt.2 (f.1.unop.toOrderHom.monotone (not_lt.1 hst)))]

/-- Along a morphism of `Simp(Δ¹)` over an injective map that does not change the entry
over `(1, 1)`, the tuple of the target is the restriction of the tuple of the source. -/
theorem supModuleObj_val_eq (h' : a' ≤ a) (h : a ≤ m)
    {X Y : Functor.Elements (Δ[1] : SSet.{0})} (f : X ⟶ Y)
    (hf : StrictMono f.1.unop.toOrderHom) (hXY : supAlgEntry a' a X = supAlgEntry a' a Y)
    (s t : Fin (Y.1.unop.len + 1)) :
    (supModuleObj a' a m h' h Y).val s t =
      (supModuleObj a' a m h' h X).val (f.1.unop.toOrderHom s) (f.1.unop.toOrderHom t) := by
  show (if s < t then
      supStretch (supAlgEntry a' a Y) m (simpVertices Y s) (simpVertices Y t) else ⊥) =
    if f.1.unop.toOrderHom s < f.1.unop.toOrderHom t then
      supStretch (supAlgEntry a' a X) m (simpVertices X (f.1.unop.toOrderHom s))
        (simpVertices X (f.1.unop.toOrderHom t)) else ⊥
  by_cases hst : s < t
  · rw [if_pos hst, if_pos (hf hst), simpVertices_of_hom f s, simpVertices_of_hom f t, hXY]
  · rw [if_neg hst, if_neg (not_lt.2 (f.1.unop.toOrderHom.monotone (not_lt.1 hst)))]

variable (a' a m) in
/-- For `a' ≤ a ≤ m` in `P`, the functor from `Simp(Δ¹)` to the category of operators of
`(P, ⊔, ⊥)` over `Δᵒᵖ` sending `(0, 1, …, 1)` to `(m, a', …, a')`, `(1, …, 1)` to `(a, …, a)`
and `(0, …, 0)` to `(⊥, …, ⊥)`. -/
def supModule (h' : a' ≤ a) (h : a ≤ m) :
    Functor.Elements (Δ[1] : SSet.{0}) ⥤ SupOperators P where
  obj X := supModuleObj a' a m h' h X
  map {X Y} f := ⟨f.1.unop, supModuleObj_val_le h' h f⟩

/-- The map `N(P^⊗) → N(Δᵒᵖ)` of the projection of the category of operators `P^⊗` of
`(P, ⊔, ⊥)`. -/
abbrev supOperatorsProj (P : Type) [SemilatticeSup P] [OrderBot P] :
    (uliftFunctor.{0}.obj (nerve (SupOperators P)) : SSet.{0}) ⟶ deltaOpNerve.{0} :=
  uliftFunctor.map (nerveMap (SupOperators.proj P))

variable (a' a m) in
/-- The vertex of `Fun_{Δᵒᵖ}(RM, P^⊗)` named by the restriction to `RM` of the functor
`supModule`. -/
def supModuleVertex (h' : a' ≤ a) (h : a ≤ m) :
    (relativeFunctorSpace planarRMProj.{0} (supOperatorsProj P)) _⦋0⦌ :=
  modVertexOfHom (uliftFunctor.map (nerveMap (IsPlanarRMObject.ι ⋙ supModule a' a m h' h))) rfl

/-- The edge of `N(RM)` at a morphism. -/
abbrev edgeRM {X Y : PlanarRM} (f : X ⟶ Y) :
    (uliftFunctor.{0}.obj (nerve PlanarRM) : SSet.{0}) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

/-- The edge of `N(P^⊗)` at a morphism. -/
abbrev edgeSup {X Y : SupOperators P} (f : X ⟶ Y) :
    (uliftFunctor.{0}.obj (nerve (SupOperators P)) : SSet.{0}) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

/-- The vertex `supModuleVertex` names the restriction to `RM` of `supModule`. -/
theorem toHom_supModuleVertex (h' : a' ≤ a) (h : a ≤ m) :
    relativeFunctorSpace.toHom (supModuleVertex a' a m h' h) =
      uliftFunctor.map (nerveMap (IsPlanarRMObject.ι ⋙ supModule a' a m h' h)) :=
  toHom_modVertexOfHom _ _

/-- The functor named by `supModuleVertex` sends the edge of a morphism of `RM` to the
edge of its image under `supModule`. -/
theorem toHom_supModuleVertex_app (h' : a' ≤ a) (h : a ≤ m) {X Y : PlanarRM} (f : X ⟶ Y) :
    (relativeFunctorSpace.toHom (supModuleVertex a' a m h' h)).app _ (edgeRM f) =
      edgeSup ((supModule a' a m h' h).map f.hom) := by
  rw [toHom_supModuleVertex]
  exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))

/-- A morphism of `RM` over an inert map of `Δᵒᵖ` lies over an injective map of `Δ`. -/
theorem strictMono_of_isInertDeltaOpEdge {X Y : PlanarRM} (f : X ⟶ Y)
    (he : IsInertDeltaOpEdge (planarRMProj.{0}.app _ (edgeRM f))) :
    StrictMono f.hom.1.unop.toOrderHom := by
  obtain ⟨j, hj, hα⟩ := he
  have h1 : f.hom.1.unop = SimplexCategory.subinterval j _ hj := hα
  intro s t hst
  rw [h1]
  exact Fin.mk_lt_mk.2 (Nat.add_lt_add_right (Fin.lt_def.1 hst) j)

/-- Every edge of `N(RM)` is the edge of a morphism of `RM`. -/
theorem exists_edgeRM (e : (uliftFunctor.{0}.obj (nerve PlanarRM) : SSet.{0}) _⦋1⦌) :
    ∃ (X Y : PlanarRM) (f : X ⟶ Y), e = edgeRM f :=
  ⟨_, _, e.down.hom, ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))⟩

/-- Every edge of `N(RM)` is coCartesian over `N(Δᵒᵖ)`: a morphism of `Simp(Δ¹)` is the
only one with its source over its map of `Δ`. -/
theorem isCocartesianEdge_edgeRM {X Y : PlanarRM} (f : X ⟶ Y) :
    IsCocartesianEdge planarRMProj.{0} (edgeRM f) :=
  isCocartesianEdge_uliftFunctor_nerveMap _ _ fun Z g w hw => by
    have hg : g.hom.1 = f.hom.1 ≫ w := hw.symm
    refine ⟨ObjectProperty.homMk (CategoryOfElements.homMk _ _ w ?_), ⟨rfl, ?_⟩,
      fun k hk => ?_⟩
    · have h1 := g.hom.2
      rw [hg] at h1
      have h2 := ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp f.hom.1 w) X.obj.2
      exact ((congrArg (ConcreteCategory.hom ((Δ[1] : SSet.{0}).map w)) f.hom.2.symm).trans
        h2.symm).trans h1
    · exact ObjectProperty.hom_ext _ (Subtype.ext hg.symm)
    · exact ObjectProperty.hom_ext _ (Subtype.ext hk.1)

/-- The module object `(0, 1, 1)` of `RM` over `[2]`. -/
abbrev rmModuleTwo : PlanarRM := ⟨stepSimplex 2 1, by unfold IsPlanarRMObject; decide⟩

/-- The algebra object `(1, 1)` of `RM` over `[1]`. -/
abbrev rmAlgebraOne : PlanarRM := ⟨stepSimplex 1 0, by unfold IsPlanarRMObject; decide⟩

/-- The morphism `(0, 1, 1) → (1, 1)` of `RM` over the inclusion of `{1, 2}` in `[2]`,
an inert map: it forgets the module. -/
def rmForgetModule : rmModuleTwo ⟶ rmAlgebraOne :=
  ObjectProperty.homMk (CategoryOfElements.homMk _ _
    (SimplexCategory.subinterval 1 1 (by norm_num)).op (by decide))

/-- `RM → Δᵒᵖ` sends the morphism that forgets the module to the inert map
`{1, 2} ↪ [2]`: the module is at the first position. Excludes the projection read backwards.
Catalogue: ht-def-right-module. -/
theorem planarRMProj_forgetModule :
    planarRMProj.{0}.app _ (edgeRM rmForgetModule) =
      ULift.up (ComposableArrows.mk₁
        (SimplexCategory.subinterval (n := 2) 1 1 (by norm_num)).op) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))

/-- The functor `supModule` with `a' = 1`, `a = 3`, `m = 5` in `(ℕ, max, 0)` sends the
module object `(0, 1, 1)` to the tuple `(5, 1)` and the algebra object `(1, 1)` to `(3)`. -/
theorem supModule_obj_val (h' : (1 : ℕ) ≤ 3) (h : (3 : ℕ) ≤ 5) :
    ((supModule 1 3 5 h' h).obj rmModuleTwo.obj).val 0 1 = 5 ∧
      ((supModule 1 3 5 h' h).obj rmModuleTwo.obj).val 1 2 = 1 ∧
      ((supModule 1 3 5 h' h).obj rmModuleTwo.obj).val 0 2 = 5 ∧
      ((supModule 1 3 5 h' h).obj rmAlgebraOne.obj).val 0 1 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A right module over an algebra. For `a ≤ m` in a join-semilattice `P` with bottom,
the functor sending the module object `(0, 1)` to `m` and the algebra object `(1, 1)` to `a`,
hence `(0, 1, …, 1)` to the tuple `(m, a, …, a)`, is a right module in the category of operators
of the monoidal poset `(P, ⊔, ⊥)`: the algebra `a` acts on `m` by `m ⊔ a ≤ m`. Excludes `RMod(M)`
as the functors that carry every coCartesian edge of `RM` to a coCartesian edge.
Catalogue: ht-def-right-module. -/
theorem supModuleVertex_mem_planarRightModules (h : a ≤ m) :
    supModuleVertex a a m le_rfl h ∈
      (planarRightModules (supOperatorsProj P)).obj (op ⦋0⦌) := by
  refine planarRightModules_of_inert _ _ fun e he => ?_
  obtain ⟨X, Y, f, rfl⟩ := exists_edgeRM e
  rw [toHom_supModuleVertex_app]
  refine ⟨he.1, isCocartesianEdge_uliftFunctor_nerveMap _ _
    (SupOperators.exists_unique_lift _ fun s t => ?_)⟩
  exact supModuleObj_val_eq le_rfl h f.hom (strictMono_of_isInertDeltaOpEdge f he.1)
    (by simp only [supAlgEntry, ite_self]) s t

/-- A functor `RM → M` over `Δᵒᵖ` that is no right module. For `a' ≤ a ≤ m` with
`a ≰ a'`, the functor sending `(0, 1, …, 1)` to `(m, a', …, a')` and `(1, …, 1)` to `(a, …, a)`
lies over `Δᵒᵖ`, but the inert morphism `(0, 1, 1) → (1, 1)` that forgets the module goes to
`(m, a') → (a)`, which is not coCartesian: the coCartesian morphism ends at `(a')`. Excludes
`RMod(M)` as all functors `RM → M` over `Δᵒᵖ`.
Catalogue: ht-def-right-module. -/
theorem supModuleVertex_notMem_planarRightModules (h' : a' ≤ a) (h : a ≤ m) (hne : ¬ a ≤ a') :
    supModuleVertex a' a m h' h ∉
      (planarRightModules (supOperatorsProj P)).obj (op ⦋0⦌) := by
  intro hv
  have he : IsPlanarInertEdge planarRMProj.{0} (edgeRM rmForgetModule) :=
    ⟨⟨1, (by decide : 1 + 1 ≤ 2), rfl⟩, isCocartesianEdge_edgeRM _⟩
  have hc := (planarRightModules_inert _ _ hv _ he).2
  rw [toHom_supModuleVertex_app] at hc
  have hg : ∀ s t : Fin 2, ((supModule a' a m h' h).obj rmModuleTwo.obj).val
      ((SimplexCategory.subinterval (n := 2) 1 1 (by norm_num)).toOrderHom s)
      ((SimplexCategory.subinterval (n := 2) 1 1 (by norm_num)).toOrderHom t) ≤
        (SupOperators.single a').val s t := by
    intro s t
    fin_cases s <;> fin_cases t <;> exact le_of_eq rfl
  obtain ⟨k, -, hk⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap _ _ hc
    (⟨SimplexCategory.subinterval (n := 2) 1 1 (by norm_num), hg⟩ :
      (supModule a' a m h' h).obj rmModuleTwo.obj ⟶ SupOperators.single a')
    (𝟙 (op ⦋1⦌)) (Category.comp_id _)
  have h1 : k.1 = 𝟙 _ := congrArg Quiver.Hom.unop hk
  have h2 := k.2 0 1
  rw [h1] at h2
  exact hne h2

/-- In the category of operators of `(ℕ, max, 0)`, the functor sending the module object
to `5` and the algebra object to `3` is a right module. Excludes `RMod(M)` as the functors that
carry every coCartesian edge of `RM` to a coCartesian edge: the unit `(1) → (1, 1)` goes to
`() → (3)`, which is not coCartesian.
Catalogue: ht-def-right-module. -/
theorem supModuleVertex_three_mem (h : (3 : ℕ) ≤ 5) :
    supModuleVertex 3 3 5 le_rfl h ∈ (planarRightModules (supOperatorsProj ℕ)).obj (op ⦋0⦌) :=
  supModuleVertex_mem_planarRightModules h

/-- In the category of operators of `(ℕ, max, 0)`, the functor sending
`(0, 1, 1)` to `(5, 1)` and `(1, 1)` to `(3)` is not a right module. Excludes `RMod(M)` as the
functors that carry inert edges of `RM` to edges over inert maps, coCartesian or not.
Catalogue: ht-def-right-module. -/
theorem supModuleVertex_one_notMem (h' : (1 : ℕ) ≤ 3) (h : (3 : ℕ) ≤ 5) :
    supModuleVertex 1 3 5 h' h ∉ (planarRightModules (supOperatorsProj ℕ)).obj (op ⦋0⦌) :=
  supModuleVertex_notMem_planarRightModules h' h (by norm_num)

end ModuleExample

/-- The restriction of a right module along the inclusion of the algebra object is an algebra
over `Δᵒᵖ`, so the modules over `A` are modules over algebras only. -/
theorem planarRightModuleRestriction_mem {M : SSet.{0}} (ρ : M ⟶ deltaOpNerve.{0})
    (v : (planarRightModules ρ : SSet.{0}) _⦋0⦌) :
    (planarRightModuleRestriction ρ).app _ v ∈
      (planarOperadAlgebras (𝟙 deltaOpNerve.{0}) ρ).obj (op ⦋0⦌) := by
  simp only [planarOperadAlgebras, edgePreservingFunctors]
  refine ArrowVertex.mem_largestWith_zero.2 fun e he => ?_
  have h := toHom_modPrecomp (SSet.uliftFunctor.map (nerveMap planarRMAlgebraInclusion))
    (f := planarRMProj.{0}) (f' := 𝟙 deltaOpNerve.{0}) rfl ρ v.1
  refine (congrArg (fun φ : deltaOpNerve.{0} ⟶ M => IsPlanarInertEdge ρ (φ.app _ e)) h).mpr ?_
  obtain ⟨X, Y, f, hf⟩ :=
    exists_edgeRM ((SSet.uliftFunctor.map (nerveMap planarRMAlgebraInclusion)).app _ e)
  exact planarRightModules_inert ρ v.1 v.2 _
    ⟨he.1, (congrArg (IsCocartesianEdge planarRMProj.{0}) hf).mpr
      (isCocartesianEdge_edgeRM f)⟩

/-- `RM → Δᵒᵖ` is a generalized non-symmetric ∞-operad, so that a right module is a
morphism of these, and its identity is a right module in it.
Catalogue: ht-def-right-module. -/
theorem planarRMProj_operad_and_idSection_mem :
    IsGeneralizedNonSymmetricOperad planarRMProj.{0} ∧
      modVertexOfHom (𝟙 _) (f := planarRMProj.{0}) (p := planarRMProj.{0}) (Category.id_comp _) ∈
        (planarRightModules planarRMProj.{0}).obj (op ⦋0⦌) :=
  ⟨FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_planarRMProj,
    idSection_mem_planarRightModules⟩

section OrderedMonoid

open FoundationalLemmas

variable {P : Type} [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- In an ordered monoid, whose category of operators is a generalized non-symmetric
∞-operad, an algebra `a` and an element `m` with `m * a ≤ m` give a right module with the value
`(m)` at `(0, 1)` and `(a)` at `(1, 1)`.
Catalogue: ht-def-right-module. -/
theorem exists_planarRightModule_orderedMonoid {a m : P} (ha : 1 ≤ a) (haa : a * a ≤ a)
    (hma : m * a ≤ m) :
    IsGeneralizedNonSymmetricOperad (PlanarModules.operatorsProj P) ∧
      ∃ v ∈ (planarRightModules (PlanarModules.operatorsProj P)).obj (op ⦋0⦌),
      (relativeFunctorSpace.toHom v).app _ (PlanarModules.vertex PlanarModules.moduleObj) =
          PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => m⟩ ∧
        (relativeFunctorSpace.toHom v).app _ (PlanarModules.vertex PlanarModules.algebraObj) =
          PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => a⟩ := by
  obtain ⟨v, hv, hφ⟩ := exists_mem_planarRightModules _ _
    (PlanarModules.isGeneralizedOperadMap_rightModuleMap ha haa hma)
  refine ⟨PlanarModules.isGeneralizedNonSymmetricOperad_operatorsProj P, v, hv, ?_⟩
  rw [hφ]
  exact PlanarModules.rightModuleMap_values ha haa hma

/-- In an ordered monoid every right module is that of an algebra `a` and an
element `m` on which `a` acts from the right.
Catalogue: ht-def-right-module. -/
theorem planarRightModule_orderedMonoid_eq
    (v : (relativeFunctorSpace planarRMProj.{0} (PlanarModules.operatorsProj P)) _⦋0⦌)
    (hv : v ∈ (planarRightModules (PlanarModules.operatorsProj P)).obj (op ⦋0⦌)) :
    ∃ (a m : P) (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m),
      relativeFunctorSpace.toHom v = PlanarModules.rightModuleMap a m ha haa hma :=
  PlanarModules.exists_eq_rightModuleMap _ ((mem_planarRightModules_iff _ v).1 hv)

open scoped Pointwise

/-- Products of subsets of permutations are monotone in the right factor. -/
local instance : MulLeftMono (Set (Equiv.Perm (Fin 3))) :=
  ⟨fun _ _ _ h => Set.mul_subset_mul_left h⟩

/-- Products of subsets of permutations are monotone in the left factor. -/
local instance : MulRightMono (Set (Equiv.Perm (Fin 3))) :=
  ⟨fun _ _ _ h => Set.mul_subset_mul_right h⟩

/-- Among the subsets of the permutations of three letters `a` acts on `m` from
the left and there is no right module with these values. Excludes `RMod(M)` read as left modules.
Catalogue: ht-def-right-module. -/
theorem planarRightModule_not_of_leftAction :
    PlanarModules.swapAlgebra * PlanarModules.swapCoset ≤ PlanarModules.swapCoset ∧
      ∀ v ∈ (planarRightModules
          (PlanarModules.operatorsProj (Set (Equiv.Perm (Fin 3))))).obj (op ⦋0⦌),
        (relativeFunctorSpace.toHom v).app _ (PlanarModules.vertex PlanarModules.algebraObj) =
            PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => PlanarModules.swapAlgebra⟩ →
          (relativeFunctorSpace.toHom v).app _ (PlanarModules.vertex PlanarModules.moduleObj) ≠
            PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => PlanarModules.swapCoset⟩ := by
  obtain ⟨-, -, h, -, hno⟩ := PlanarModules.exists_act_left_not_rightModule
  exact ⟨h, fun v hv => hno _ ((mem_planarRightModules_iff _ v).1 hv)⟩

/-- The functor with the value `1` at `(0)` and `0` at every other object of `RM`, with values
in the product of `Δᵒᵖ` and the two-element chain, a generalized non-symmetric ∞-operad, is no
right module: the inert morphism `(0, 1) → (0)` does not go to an inert one. -/
theorem planarRightModule_not_lastPlace :
    ∀ v ∈ (planarRightModules PlanarModules.chainProj).obj (op ⦋0⦌),
      relativeFunctorSpace.toHom v ≠
        PlanarModules.liftedNerveMap PlanarModules.lastPlaceFunctor := by
  intro v hv h
  have hm := ((mem_planarRightModules_iff _ v).1 hv).2 (PlanarModules.edge
    PlanarModules.modulePointHom) ⟨⟨0, Nat.zero_le _, SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Fin.ext (by fin_cases i; rfl)))⟩,
        PlanarModules.isCocartesianEdge_edge_planarRM _⟩
  rw [h, PlanarModules.liftedNerveMap_app_edge] at hm
  have h0 := PlanarModules.map_eq_of_isCocartesianEdge hm
  change Fin.rev (PlanarModules.places PlanarModules.moduleObj.obj (Fin.last _)) =
    Fin.rev (PlanarModules.places PlanarModules.modulePointObj.obj (Fin.last _)) at h0
  revert h0
  decide

/-- The product of `Δᵒᵖ` and the two-element chain is a generalized non-symmetric ∞-operad, so
the previous test is about a target of the source's kind. -/
theorem isGeneralizedNonSymmetricOperad_chain :
    IsGeneralizedNonSymmetricOperad PlanarModules.chainProj :=
  PlanarModules.isGeneralizedNonSymmetricOperad_chainProj

/-- A morphism of right modules may change the algebra and need have no inverse: among the
subsets of the permutations of three letters there is one from a module over the trivial
algebra to a module over the algebra of all permutations, and none back. -/
theorem exists_planarRightModule_edge :
    let ρ := PlanarModules.operatorsProj (Set (Equiv.Perm (Fin 3)))
    ∃ e ∈ (planarRightModules ρ).obj (op ⦋1⦌),
      (relativeFunctorSpace.toHom ((relativeFunctorSpace planarRMProj.{0} ρ).δ 1 e)).app _
          (PlanarModules.vertex PlanarModules.algebraObj) =
        PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => 1⟩ ∧
      (relativeFunctorSpace.toHom ((relativeFunctorSpace planarRMProj.{0} ρ).δ 0 e)).app _
          (PlanarModules.vertex PlanarModules.algebraObj) =
        PlanarModules.vertex ⟨op ⦋1⦌, fun _ : Fin 1 => Set.univ⟩ ∧
      ∀ e' : (relativeFunctorSpace planarRMProj.{0} ρ) _⦋1⦌,
        (relativeFunctorSpace planarRMProj.{0} ρ).δ 1 e' =
            (relativeFunctorSpace planarRMProj.{0} ρ).δ 0 e →
          (relativeFunctorSpace planarRMProj.{0} ρ).δ 0 e' ≠
            (relativeFunctorSpace planarRMProj.{0} ρ).δ 1 e := by
  intro ρ
  let U : Set (Equiv.Perm (Fin 3)) := Set.univ
  have h1 : (1 : Set (Equiv.Perm (Fin 3))) ≤ U := Set.subset_univ _
  have hU : U * U ≤ U := Set.subset_univ _
  obtain ⟨e, h₀, h₁⟩ := PlanarModules.exists_rightModule_edge (m := U) (m' := U) le_rfl
    (one_mul (1 : Set (Equiv.Perm (Fin 3)))).le (Set.subset_univ _) h1 hU hU h1 le_rfl
  refine ⟨e, (mem_planarRightModules_iff_vertices _ e).2 fun g => ?_, ?_, ?_, fun e' h h' => ?_⟩
  · obtain rfl | rfl : g = SimplexCategory.δ 1 ∨ g = SimplexCategory.δ 0 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, g.toOrderHom (0 : Fin 1) = i := ⟨_, rfl⟩
      fin_cases i
      · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j; exact hi.trans (by decide))))
      · exact Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j; exact hi.trans (by decide))))
    · exact (mem_planarRightModules_iff _ _).2
        (h₀.symm ▸ PlanarModules.isGeneralizedOperadMap_rightModuleMap _ _ _)
    · exact (mem_planarRightModules_iff _ _).2
        (h₁.symm ▸ PlanarModules.isGeneralizedOperadMap_rightModuleMap _ _ _)
  · rw [h₀]
    exact (PlanarModules.rightModuleMap_values _ _ _).2
  · rw [h₁]
    exact (PlanarModules.rightModuleMap_values _ _ _).2
  · have hle := (PlanarModules.le_of_rightModule_edge _ _ _ _ _ _ e'
      ((congrArg relativeFunctorSpace.toHom h).trans h₁)
      ((congrArg relativeFunctorSpace.toHom h').trans h₀)).1
    have := hle (Set.mem_univ (Equiv.swap (0 : Fin 3) 1))
    rw [Set.mem_one] at this
    exact absurd this (by decide)

/-- In brief: the right modules are joined by a morphism that has no inverse. -/
theorem exists_planarRightModule_edge_no_inverse :
    let ρ := PlanarModules.operatorsProj (Set (Equiv.Perm (Fin 3)))
    ∃ e ∈ (planarRightModules ρ).obj (op ⦋1⦌),
      ∀ e' : (relativeFunctorSpace planarRMProj.{0} ρ) _⦋1⦌,
        (relativeFunctorSpace planarRMProj.{0} ρ).δ 1 e' =
            (relativeFunctorSpace planarRMProj.{0} ρ).δ 0 e →
          (relativeFunctorSpace planarRMProj.{0} ρ).δ 0 e' ≠
            (relativeFunctorSpace planarRMProj.{0} ρ).δ 1 e :=
  let ⟨e, he, _, _, h⟩ := exists_planarRightModule_edge
  ⟨e, he, h⟩

/-- The inner face `(0, 1, 1) → (0, 1)` of `RM`, along which the algebra acts on the module. -/
def rmAction : rmModuleTwo ⟶ PlanarModules.moduleObj :=
  ObjectProperty.homMk (CategoryOfElements.homMk _ _ (SimplexCategory.δ (n := 1) 1).op
    (stdSimplex.ext _ _ (by decide)))

/-- `Bool` under conjunction, acting on itself from the right, is a right module in the operators
of the endomorphism operad of `Bool`, and its action `Bool × Bool → Bool` is no bijection: the
inner face `(0, 1, 1) → (0, 1)` does not go to a coCartesian edge. Excludes `RMod(M)` as the
functors that carry the coCartesian edges over all injective maps to coCartesian edges. -/
theorem exists_planarRightModule_not_invertible :
    ∃ v ∈ (planarRightModules
        (uliftFunctor.{0}.map (nerveMap PlanarModules.boolOperatorsπ))).obj (op ⦋0⦌),
      ¬ IsCocartesianEdge (uliftFunctor.{0}.map (nerveMap PlanarModules.boolOperatorsπ))
        ((relativeFunctorSpace.toHom v).app _ (PlanarModules.edge rmAction)) := by
  obtain ⟨v, hv, hφ⟩ := exists_mem_planarRightModules
    (uliftFunctor.{0}.map (nerveMap PlanarModules.boolOperatorsπ))
    (PlanarModules.liftedNerveMap (PlanarModules.rmForget ⋙ PlanarModules.conjunction))
    ⟨rfl, fun e he => by
      obtain ⟨X, Y, f, rfl⟩ := PlanarModules.exists_eq_edge e
      rw [PlanarModules.liftedNerveMap_app_edge]
      exact PlanarModules.isCocartesianEdge_conjunction_of_isInert _ he.1⟩
  refine ⟨v, hv, ?_⟩
  rw [hφ, PlanarModules.liftedNerveMap_app_edge]
  exact PlanarModules.not_isCocartesianEdge_conjunction_innerFace

end OrderedMonoid

/-- The right modules in an inner fibration over `N(Δᵒᵖ)`, such as a generalized non-symmetric
∞-operad, form an ∞-category. -/
theorem quasicategory_rightModules {M : SSet.{u}} (ρ : M ⟶ deltaOpNerve.{u})
    [InnerFibration ρ] : Quasicategory (planarRightModules ρ : SSet.{u}) :=
  FoundationalLemmas.PlanarModules.quasicategory_planarRightModules ρ

end SSet
