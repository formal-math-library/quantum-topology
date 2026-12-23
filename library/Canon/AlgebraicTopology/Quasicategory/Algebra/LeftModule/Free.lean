import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification
import Canon.AlgebraicTopology.Quasicategory.Colimit

/-!
# Free modules and modules over Δᵒᵖ × [1]

Left modules in an ∞-operad `O` over `LM^⊗` can also be described by simplicial objects: functors
from `Δᵒᵖ × [1]`, which maps to `LM^⊗` by left cuts. A left module is free on an object if the
action gives an equivalence from the tensor product with the algebra.

## Main definitions

* `SSet.aInfinityModules`: the `A∞`-modules in an ∞-operad over `LM^⊗`.
* `SSet.IsLCutFibrous`, `SSet.lcutAInfinityModules`: ∞-categories over `Δᵒᵖ × [1]` in which there
  are `A∞`-modules.
* `SSet.LeftTensorFunctor`: the functor `c ⊗ -`.
* `SSet.ExhibitsFreeModule`: free left modules.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace SSet

variable {O : SSet.{u}} (q : O ⟶ lmNerve.{u})

/-- An edge of `Δᵒᵖ × [1]` is *inert* if its map of linearly ordered sets is inert and, when both
ends lie over `0`, preserves the last element. -/
def IsLCutInertEdge (e : deltaOpArrowNerve.{u} _⦋1⦌) : Prop :=
  SimplexCategory.IsInert (AsSmall.down.map e.hom).1.unop ∧
    ((AsSmall.down.obj e.left).2 = 0 → (AsSmall.down.obj e.right).2 = 0 →
      (AsSmall.down.map e.hom).1.unop.toOrderHom (Fin.last _) = Fin.last _)

/-- The `A∞`-modules in `O`: the functors from `Δᵒᵖ × [1]` to `O` over `LM^⊗` that preserve inert
edges. -/
def aInfinityModules : (relativeFunctorSpace lcutGammaNerve.{u} q).Subcomplex :=
  edgePreservingFunctors _ q IsLCutInertEdge (IsInertOver (q ≫ lmProj))

/-- The simplicial object that underlies the algebra of an `A∞`-module. -/
def aInfinityModuleForget :
    (aInfinityModules q : SSet.{u}) ⟶ (ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))).obj O :=
  (aInfinityModules q).ι ≫ pullback.fst _ _ ≫ (pre (deltaOpArrowEnd 1)).app O

/-- The `A∞`-modules over the algebra `A`. -/
abbrev aInfinityModulesOver (A : ((ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))).obj O) _⦋0⦌) :
    SSet.{u} :=
  fiber (aInfinityModuleForget q) A

/-- The `A∞`-algebras in `O`: the functors from `Δᵒᵖ` to `O` over `LM^⊗` that preserve inert edges.
-/
def lmAInfinityAlgebras :
    (relativeFunctorSpace (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}) q).Subcomplex :=
  edgePreservingFunctors _ q (fun e => SimplexCategory.IsInert (AsSmall.down.map e.hom).unop)
    (IsInertOver (q ≫ lmProj))

/-- The algebra of an `A∞`-module. -/
def aInfinityModuleForgetAlg :
    (aInfinityModules q : SSet.{u}) ⟶ (lmAInfinityAlgebras q : SSet.{u}) :=
  let r : relativeFunctorSpace lcutGammaNerve.{u} q ⟶
      relativeFunctorSpace (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}) q :=
    pullback.lift (pullback.fst _ _ ≫ (pre (deltaOpArrowEnd 1)).app O) (pullback.snd _ _) (by
      have key : curry (CartesianMonoidalCategory.fst deltaOpArrowNerve.{u} Δ[0] ≫
          lcutGammaNerve.{u}) ≫ (pre (deltaOpArrowEnd 1)).app lmNerve.{u} =
          curry (CartesianMonoidalCategory.fst _ Δ[0] ≫ deltaOpArrowEnd 1 ≫ lcutGammaNerve) :=
        uncurry_injective (by rw [uncurry_pre_app, uncurry_curry, uncurry_curry,
          CartesianMonoidalCategory.whiskerRight_fst_assoc])
      rw [Category.assoc, ← (pre (deltaOpArrowEnd 1)).naturality q, ← Category.assoc,
        pullback.condition, Category.assoc, const_comp, ← yonedaEquiv_comp, key])
  Subcomplex.lift ((aInfinityModules q).ι ≫ r) (by
    refine le_sSup ?_
    simp only [Set.mem_ofPred_eq]
    rintro _ ⟨v, rfl⟩ e he
    have hv := v.2
    simp only [aInfinityModules, edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    have hhom : relativeFunctorSpace.toHom (r.app _ v.1) =
        deltaOpArrowEnd 1 ≫ relativeFunctorSpace.toHom v.1 := by
      have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
          yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
        rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
      simp only [relativeFunctorSpace.toHom, r, homOfVertex, hy, Category.assoc,
        pullback.lift_fst]
      rw [← Category.assoc (yonedaEquiv.symm _) (pullback.fst _ _), uncurry_pre_app,
        ← Category.assoc, show CartesianMonoidalCategory.lift (𝟙 _)
            (stdSimplex.isTerminalObj₀.from _) ≫ deltaOpArrowEnd.{u} 1 ▷ Δ[0] =
          deltaOpArrowEnd 1 ≫ CartesianMonoidalCategory.lift (𝟙 _)
            (stdSimplex.isTerminalObj₀.from _) from
          CartesianMonoidalCategory.hom_ext _ _ (by
            simp only [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.comp_lift,
              Category.comp_id, IsTerminal.comp_from])
            (stdSimplex.isTerminalObj₀.hom_ext _ _),
        Category.assoc]
    change IsInertOver (q ≫ lmProj) ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e)
    rw [hhom]
    exact hB _ hvB _ ⟨he, fun h0 _ => ((by decide : ¬ (1 : Fin 2) = 0) h0).elim⟩)

variable {M : SSet.{u}} (p : M ⟶ deltaOpArrowNerve.{u})

/-- The edges `g i` are inert edges from `E` over the `n` projections `⟨n⟩ → ⟨1⟩`. -/
def IsLCutInertFamily (E : deltaOpArrowNerve.{u} _⦋0⦌) {n : ℕ}
    (g : Fin n → deltaOpArrowNerve.{u} _⦋1⦌) : Prop :=
  (lcutGammaNerve ≫ lmProj).app _ E = finStarVertex n ∧ ∀ i, deltaOpArrowNerve.δ 1 (g i) = E ∧
    IsLCutInertEdge (g i) ∧
      (lcutGammaNerve ≫ lmProj).app _ (g i) = finStarEdge (FinPointed.proj n i)

/-- An inner fibration over `Δᵒᵖ × [1]` is *fibrous* if inert edges have cocartesian lifts and the
objects over each vertex are the families of objects over its components, with the maps into them.
-/
def IsLCutFibrous : Prop :=
  innerFibrations p ∧
  (∀ (x : M _⦋0⦌) (g : deltaOpArrowNerve.{u} _⦋1⦌), IsLCutInertEdge g →
    deltaOpArrowNerve.δ 1 g = p.app _ x →
      ∃ e : M _⦋1⦌, M.δ 1 e = x ∧ p.app _ e = g ∧ IsCocartesianEdge p e) ∧
  (∀ (n : ℕ) (x : M _⦋0⦌) (g : Fin n → deltaOpArrowNerve.{u} _⦋1⦌) (e : Fin n → M _⦋1⦌),
    IsLCutInertFamily (p.app _ x) g →
      (∀ i, M.δ 1 (e i) = x ∧ p.app _ (e i) = g i ∧ IsCocartesianEdge p (e i)) →
        IsDiscreteRelativeLimit p x e) ∧
  ∀ (n : ℕ) (E : deltaOpArrowNerve.{u} _⦋0⦌) (g : Fin n → deltaOpArrowNerve.{u} _⦋1⦌)
    (c : Fin n → M _⦋0⦌), IsLCutInertFamily E g →
    (∀ i, p.app _ (c i) = deltaOpArrowNerve.δ 0 (g i)) →
    ∃ (x : M _⦋0⦌) (e : Fin n → M _⦋1⦌), p.app _ x = E ∧ ∀ i, M.δ 1 (e i) = x ∧
      M.δ 0 (e i) = c i ∧ p.app _ (e i) = g i ∧ IsCocartesianEdge p (e i)

/-- A fibrous map that is a cocartesian fibration describes an ∞-category that is left tensored over
a monoidal one. -/
def IsLCutLeftTensored : Prop := IsLCutFibrous p ∧ IsCocartesianFibration p

/-- The planar ∞-operad of `M`, its part over `Δᵒᵖ × {1}`. -/
def lcutPlanarOperad : pullback p (deltaOpArrowEnd 1) ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  pullback.snd p (deltaOpArrowEnd 1)

/-- The ∞-category on which it acts, the fibre over `([0], 0)`. -/
abbrev lcutModuleFiber : SSet.{u} :=
  fiber p (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋0⦌, (0 : Fin 2))))

/-- The `A∞`-modules in `M`: the sections of `p` that take inert edges to cocartesian ones. -/
def lcutAInfinityModules : (relativeFunctorSpace (𝟙 deltaOpArrowNerve.{u}) p).Subcomplex :=
  edgePreservingFunctors _ p IsLCutInertEdge fun e => IsLCutInertEdge (p.app _ e) ∧
    IsCocartesianEdge p e

/-- The simplicial object that underlies the algebra of an `A∞`-module. -/
def lcutAInfinityModuleForget :
    (lcutAInfinityModules p : SSet.{u}) ⟶ (ihom (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))).obj M :=
  (lcutAInfinityModules p).ι ≫ pullback.fst _ _ ≫ (pre (deltaOpArrowEnd 1)).app M

/-- The `A∞`-algebras in `M`: the sections of its planar ∞-operad that take inert edges to
cocartesian ones. -/
def lcutAInfinityAlgebras : (relativeFunctorSpace (𝟙 (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)))
    (lcutPlanarOperad p)).Subcomplex :=
  edgePreservingFunctors _ _ (fun e => SimplexCategory.IsInert (AsSmall.down.map e.hom).unop)
    fun e => SimplexCategory.IsInert (AsSmall.down.map ((lcutPlanarOperad p).app _ e).hom).unop ∧
      IsCocartesianEdge (lcutPlanarOperad p) e

/-- The algebra of an `A∞`-module. -/
def lcutAInfinityModuleForgetAlg :
    (lcutAInfinityModules p : SSet.{u}) ⟶ (lcutAInfinityAlgebras p : SSet.{u}) :=
  let K := relativeFunctorSpace (𝟙 deltaOpArrowNerve.{u}) p
  let N := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)
  let F : K ⟶ (ihom N).obj M := pullback.fst _ _ ≫ (pre (deltaOpArrowEnd 1)).app M
  have hx : ∀ {X : SSet.{u}} (c : Δ[0] ⟶ X), (const (X := Δ[0]) (yonedaEquiv c)) = c :=
    fun c => by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hF : uncurry F ≫ p = CartesianMonoidalCategory.fst N K ≫ deltaOpArrowEnd 1 := by
    have hc : (pullback.fst _ _ : K ⟶ _) ≫ (ihom deltaOpArrowNerve.{u}).map p =
        pullback.snd _ _ ≫ curry (CartesianMonoidalCategory.fst deltaOpArrowNerve.{u} Δ[0] ≫
          𝟙 deltaOpArrowNerve.{u}) :=
      pullback.condition.trans (congrArg (fun g => (pullback.snd _ _ : K ⟶ Δ[0]) ≫ g) (hx _))
    have key : curry (CartesianMonoidalCategory.fst deltaOpArrowNerve.{u} Δ[0] ≫
        𝟙 deltaOpArrowNerve.{u}) ≫ (pre (deltaOpArrowEnd 1)).app deltaOpArrowNerve.{u} =
        curry (CartesianMonoidalCategory.fst N Δ[0] ≫ deltaOpArrowEnd 1) :=
      uncurry_injective (by rw [uncurry_pre_app, uncurry_curry, uncurry_curry,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.comp_id])
    rw [← uncurry_natural_right, Category.assoc, ← (pre (deltaOpArrowEnd 1)).naturality p,
      ← Category.assoc, hc, Category.assoc, key, uncurry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  let H : K ⟶ (ihom N).obj (pullback p (deltaOpArrowEnd 1)) := curry (pullback.lift _ _ hF)
  let r : K ⟶ relativeFunctorSpace (𝟙 N) (lcutPlanarOperad p) :=
    pullback.lift H (pullback.snd _ _) (by
      refine Eq.trans ?_ (congrArg (fun g => (pullback.snd _ _ : K ⟶ Δ[0]) ≫ g) (hx _)).symm
      rw [← curry_natural_right, lcutPlanarOperad, pullback.lift_snd, ← curry_natural_left,
        Category.comp_id (CartesianMonoidalCategory.fst N Δ[0]),
        CartesianMonoidalCategory.whiskerLeft_fst])
  Subcomplex.lift ((lcutAInfinityModules p).ι ≫ r) (by
    refine le_sSup ?_
    rintro _ ⟨v, rfl⟩ e he
    have hv := v.2
    simp only [lcutAInfinityModules, edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    have hy : ∀ {X Y : SSet.{u}} (G : X ⟶ Y) (x : X _⦋0⦌),
        yonedaEquiv.symm (G.app _ x) = yonedaEquiv.symm x ≫ G := fun G x => by
      rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h0 : relativeFunctorSpace.toHom (r.app _ v.1) =
        CartesianMonoidalCategory.lift (𝟙 N) (stdSimplex.isTerminalObj₀.from N) ≫
          N ◁ yonedaEquiv.symm v.1 ≫ pullback.lift _ _ hF := by
      simp only [relativeFunctorSpace.toHom, homOfVertex, hy, r, H, Category.assoc,
        pullback.lift_fst, uncurry_natural_left, uncurry_curry]
    have h2 : relativeFunctorSpace.toHom (r.app _ v.1) ≫ pullback.snd p (deltaOpArrowEnd 1) =
        𝟙 N := by
      rw [h0]
      simp only [Category.assoc, pullback.lift_snd]
      erw [CartesianMonoidalCategory.whiskerLeft_fst]
      exact CartesianMonoidalCategory.lift_fst _ _
    have h1 : relativeFunctorSpace.toHom (r.app _ v.1) ≫ pullback.fst p (deltaOpArrowEnd 1) =
        deltaOpArrowEnd 1 ≫ relativeFunctorSpace.toHom v.1 := by
      rw [h0]
      simp only [Category.assoc, pullback.lift_fst, F]
      rw [← uncurry_natural_left, ← Category.assoc (yonedaEquiv.symm _) (pullback.fst _ _),
        uncurry_pre_app, ← Category.assoc, show CartesianMonoidalCategory.lift (𝟙 _)
            (stdSimplex.isTerminalObj₀.from _) ≫ deltaOpArrowEnd.{u} 1 ▷ Δ[0] =
          deltaOpArrowEnd 1 ≫ CartesianMonoidalCategory.lift (𝟙 _)
            (stdSimplex.isTerminalObj₀.from _) from
          CartesianMonoidalCategory.hom_ext _ _ (by
            simp only [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp,
              CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.comp_lift,
              Category.comp_id, IsTerminal.comp_from])
            (stdSimplex.isTerminalObj₀.hom_ext _ _),
        Category.assoc, relativeFunctorSpace.toHom, homOfVertex, hy]
    have hs : (pullback.snd p (deltaOpArrowEnd 1)).app _
        ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e) = e :=
      congrArg (fun φ : N ⟶ N => φ.app _ e) h2
    have hf : (pullback.fst p (deltaOpArrowEnd 1)).app _
        ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e) =
          (relativeFunctorSpace.toHom v.1).app _ ((deltaOpArrowEnd 1).app _ e) :=
      congrArg (fun φ : N ⟶ M => φ.app _ e) h1
    have hM := (hB _ hvB ((deltaOpArrowEnd 1).app _ e)
      ⟨he, fun h0 _ => ((by decide : ¬ (1 : Fin 2) = 0) h0).elim⟩).2
    rw [← hf] at hM
    change SimplexCategory.IsInert (AsSmall.down.map ((pullback.snd p (deltaOpArrowEnd 1)).app _
      ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e)).hom).unop ∧
        IsCocartesianEdge (pullback.snd p (deltaOpArrowEnd 1))
          ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e)
    refine ⟨by rw [hs]; exact he, ?_⟩
    intro n σ τ hσ sq
    have hw : σ ≫ pullback.snd p (deltaOpArrowEnd 1) = Λ[n + 2, 0].ι ≫ τ := sq.w
    obtain ⟨⟨l₁⟩⟩ := hM n (σ ≫ pullback.fst p (deltaOpArrowEnd 1)) (τ ≫ deltaOpArrowEnd 1)
      (by rw [← hσ]; rfl)
      ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.assoc]⟩
    refine ⟨⟨⟨pullback.lift l₁.l τ l₁.fac_right, ?_, pullback.lift_snd _ _ _⟩⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l₁.fac_left]
    · rw [Category.assoc, pullback.lift_snd, hw])

/-- The product of the interval and `Δᵒᵖ` as the nerve of `Δᵒᵖ × [1]`. -/
def intervalTimesDeltaOp :
    Δ[1] ⊗ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ deltaOpArrowNerve.{u} where
  app _ := ↾fun x => x.2.prod' (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙
    (AsSmall.down.prod (𝟭 (Fin 2))) ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The edges of `O` over the edges `([n], 0) → ([n], 1)` of `Δᵒᵖ × [1]`. -/
abbrev lmNatural : SSet.{u} :=
  pullback ((ihom Δ[1]).map q) (curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u}))

/-- The projection to `Δᵒᵖ`. -/
def lmNaturalProj : lmNatural q ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) := pullback.snd _ _

/-- The inert ones among these edges. -/
def lmNaturalInert : (lmNatural q).Subcomplex :=
  fullSubcomplex _ fun v =>
    IsInertOver (q ≫ lmProj) (edgeOfArrowVertex ((pullback.fst _ _ : lmNatural q ⟶ _).app _ v))

/-- The inclusion of the end `i` of the cylinder `Δ¹ × X`. -/
def prodIntervalEnd (X : SSet.{u}) (i : Fin 2) : X ⟶ Δ[1] ⊗ X :=
  CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X)

/-- The edge of the cylinder `Δ¹ × X` over the vertex `x`. -/
def prodIntervalEdge {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[1] ⊗ X : SSet.{u}) _⦋1⦌ :=
  (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)

/-- The homotopy `H` in `O` lies over the morphism `f` of `LM^⊗`, and its components have the
property `P`. -/
def IsTransformationOver {X : SSet.{u}} {x y : LM} (f : x ⟶ y) (P : O _⦋1⦌ → Prop)
    (H : Δ[1] ⊗ X ⟶ O) : Prop :=
  H ≫ q = CartesianMonoidalCategory.fst _ _ ≫ yonedaEquiv.symm (lmEdge f) ∧
    ∀ v : X _⦋0⦌, P (H.app _ (prodIntervalEdge v))

/-- The functor `c ⊗ -` on the ∞-category on which the object `c` acts. -/
structure LeftTensorFunctor (c : (lmAlgebraFiber q) _⦋0⦌) where
  /-- The functor. -/
  tensor : lmModuleFiber q ⟶ lmModuleFiber q
  /-- Its values are the transports along the action of the pairs of `c` and an object. -/
  isTensor : ∃ H πa πm : Δ[1] ⊗ lmModuleFiber q ⟶ O,
    IsTransformationOver q (LM.act 1) (IsCocartesianEdge q) H ∧
    IsTransformationOver q (LM.inertA 0) (IsInertOver (q ≫ lmProj)) πa ∧
    IsTransformationOver q LM.inertM (IsInertOver (q ≫ lmProj)) πm ∧
    prodIntervalEnd _ 0 ≫ πa = prodIntervalEnd _ 0 ≫ H ∧
    prodIntervalEnd _ 0 ≫ πm = prodIntervalEnd _ 0 ≫ H ∧
    prodIntervalEnd _ 1 ≫ H = tensor ≫ pullback.fst _ _ ∧
    prodIntervalEnd _ 1 ≫ πa = const ((pullback.fst _ _ : lmAlgebraFiber q ⟶ O).app _ c) ∧
    prodIntervalEnd _ 1 ≫ πm = pullback.fst _ _

/-- An operadic colimit diagram in the module part `M` of `q : O ⟶ LM^⊗`: a cocone `c` under
`p₀ : K ⟶ M` that is a colimit and that stays one after tensoring on the left with any object of
the algebra part. The source takes `M` left-tensored over a monoidal `∞`-category and asks only for
the second half; there the unit acts as the identity, and the first half follows
(`SSet.isOperadicColimit_iff_of_tensor_eq_id`). Here `q` is any map, so the first half is asked for:
without it every cocone would qualify when the algebra part is empty. Cocones are taken in the fat
form of `coconeSpace`. -/
def IsOperadicColimit {K : SSet.{u}} {p₀ : K ⟶ lmModuleFiber q} (c : (coconeSpace p₀) _⦋0⦌) :
    Prop :=
  IsColimitCocone c ∧
    ∀ (a : (lmAlgebraFiber q) _⦋0⦌) (T : LeftTensorFunctor q a), MapsToColimit T.tensor c

/-- A left module as a functor from `LM^⊗`. -/
def leftModuleSection {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) : lmNerve.{u} ⟶ O :=
  relativeFunctorSpace.toHom ((pullback.fst _ _ : leftModuleObjectsOver q A ⟶ _).app _ N).1

/-- The map `lam` from an object to the left module `N` over `A` exhibits `N` as the free module on
this object `M`: the composite `A ⊗ M → A ⊗ N → N` with the action is an equivalence. -/
def ExhibitsFreeModule {A : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌}
    (N : (leftModuleObjectsOver q A) _⦋0⦌) (lam : O _⦋1⦌) : Prop :=
  q.app _ lam = lmEdge (𝟙 (LM.ofColor .m)) ∧
    O.δ 0 lam = (leftModuleSection q N).app _ (lmVertex (LM.ofColor .m)) ∧
    ∃ (g : O _⦋1⦌) (τa τm ρ σ : O _⦋2⦌), q.app _ g = lmEdge (𝟙 (LM.tuple 1)) ∧
      O.δ 2 τa = g ∧ O.δ 0 τa = (leftModuleSection q N).app _ (lmEdge (LM.inertA 0)) ∧
      IsInertOverLM q (LM.inertA 0) (O.δ 1 τa) ∧
      O.δ 2 τm = g ∧ O.δ 0 τm = (leftModuleSection q N).app _ (lmEdge LM.inertM) ∧
      IsInertOverLM q LM.inertM (O.δ 2 ρ) ∧ O.δ 0 ρ = lam ∧ O.δ 1 ρ = O.δ 1 τm ∧
      O.δ 2 σ = g ∧ O.δ 0 σ = (leftModuleSection q N).app _ (lmEdge (LM.act 1)) ∧
      IsCocartesianEdge q (O.δ 1 σ)

end SSet
