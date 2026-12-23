import Canon.AlgebraicTopology.Quasicategory.Monoidal.ModuleCategory

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

namespace CategoryTheory.DeltaPlus

/-- Under `φ`, the module Segal map `[0]+ → [n]+` (`0 ↦ n`) is the last Segal leg
`{n, n+1} ↪ [n+1]` of `Δ`: `A` acting on itself has `A^{+,⊗}([n]+) ≃ A^{n} × A`. -/
theorem toSimplex_map_segalEdge (n : ℕ) :
    toSimplex.map (segalEdge n) = SimplexCategory.mkOfSucc (Fin.last n) := by
  ext i; fin_cases i <;> rfl

/-- Under `φ`, the action map `[0]+ → [1]+` (`0 ↦ 0`) is the multiplication `δ 1 : [1] → [2]`
(`0 ↦ 0, 1 ↦ 2`): `A` acting on itself acts by `a ⊗ m`, with `a` on the left. -/
theorem toSimplex_map_actionEdge :
    toSimplex.map actionEdge = SimplexCategory.δ (1 : Fin 3) := by
  ext i; fin_cases i <;> rfl

/-- The action map is not the Segal projection `(a, m) ↦ m`. -/
theorem actionEdge_ne_segalEdge : actionEdge ≠ segalEdge 1 := by
  intro h
  have h1 := congrArg (fun f : Hom (plusPt 0) (plusPt 1) => f.1 ((0 : Fin 1) : WithTop (Fin 1))) h
  exact absurd h1 (by decide)

/-- A tag, the target length and the image of `0`, for maps out of `[0]+` and `[1]`. -/
def evalHom {a b : DeltaPlus} (f : Hom a b) : Option (ℕ × ℕ × ℕ) :=
  match a, b, f with
  | plusPt k, plusPt m, f =>
      some (0, m, (WithTop.recTopCoe 0 Fin.val (f.1 ((0 : Fin (k + 1)) : WithTop (Fin (k + 1)))) :
        ℕ))
  | bare _, bare m, f => some (1, m, (f 0).val)
  | _, _, _ => none

end CategoryTheory.DeltaPlus

namespace SSet

/-- `evalHom` on an edge of `N(Δ+ᵒᵖ)`. -/
def evalEdge (e : deltaPlusOpNerve.{u} _⦋1⦌) : Option (ℕ × ℕ × ℕ) :=
  DeltaPlus.evalHom e.down.hom.unop

/-- Every edge is coCartesian for an identity. -/
private theorem isCocartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) :
    IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- An isomorphism is a categorical equivalence. -/
private theorem isCategoricalEquivalence_of_isIso' {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := by
  intro A
  let e : SimplicialCategory.sHom A X ≅ SimplicialCategory.sHom A Y :=
    { hom := eHomWhiskerLeft SSet A f
      inv := eHomWhiskerLeft SSet A (inv f)
      hom_inv_id := by rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]
      inv_hom_id := by rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id] }
  exact (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor

/-- The fibre of an identity is a point. -/
private noncomputable def isTerminalFiberId' {X : SSet.{u}} (x : X _⦋0⦌) :
    IsTerminal (fiber (𝟙 X) x) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 X) (const (X := Δ[0]) x))).symm

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
private lemma toHom_comp' {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Degenerate case: the point `∗^{+,⊗} = 𝟙 : N(Δ+ᵒᵖ) ⟶ N(Δ+ᵒᵖ)` is a module for the point. -/
theorem isModuleCategory_point :
    IsModuleCategory (𝟙 deltaOpNerve.{u}) (𝟙 deltaPlusOpNerve.{u}) deltaPlusIncl := by
  refine ⟨IsPullback.of_vert_isIso ⟨by simp⟩, ⟨innerFibrations.id_mem _,
    fun x g h => ⟨g, h, rfl, isCocartesianEdge_id' g⟩⟩, fun n F G _ _ => ?_⟩
  have : IsIso (lift F G) := ⟨⟨(isTerminalFiberId' _).from _, (isTerminalFiberId' _).hom_ext _ _,
    CartesianMonoidalCategory.hom_ext _ _ ((isTerminalFiberId' _).hom_ext _ _)
      ((isTerminalFiberId' _).hom_ext _ _)⟩⟩
  exact isCategoricalEquivalence_of_isIso' _

/-- The point as an object of `∗-mod`. -/
noncomputable def pointModule : ModuleCategory (𝟙 deltaOpNerve.{u}) :=
  ⟨_, 𝟙 _, deltaPlusIncl, isModuleCategory_point⟩

/-- The empty simplicial set. -/
abbrev moduleCategoryEmptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet

/-- Non-instance: `∗^{+,⊗}` is not a module for the empty `A`, whatever `q₀, r₀`: a module must
restrict to `A⊗` on `Δᵒᵖ`. -/
theorem not_isModuleCategory_empty (q₀ : moduleCategoryEmptySSet.{u} ⟶ deltaOpNerve.{u})
    (r₀ : moduleCategoryEmptySSet.{u} ⟶ deltaPlusOpNerve.{u}) :
    ¬ IsModuleCategory q₀ (𝟙 deltaPlusOpNerve.{u}) r₀ := by
  intro h
  have x := (h.1.lift deltaPlusIncl (𝟙 _) (by simp)).app (op ⦋0⦌)
    (ULift.up (ComposableArrows.mk₀ (op ⦋0⦌)))
  simpa using x.2

/-- `N((φ ⋙ incl)ᵒᵖ)`, `[n]+ ↦ [n+1]`, fixing `N(Δᵒᵖ)`. -/
noncomputable def shift : deltaPlusOpNerve.{u} ⟶ deltaPlusOpNerve.{u} :=
  uliftFunctor.map (nerveMap (DeltaPlus.toSimplex ⋙ DeltaPlus.incl).op)

/-- `shift ≠ 𝟙`: it sends `[0]+` to `[1]`. -/
private theorem shift_ne_id : shift.{u} ≠ 𝟙 _ := by
  intro h
  have h2 := congrArg (fun φ : deltaPlusOpNerve.{u} ⟶ deltaPlusOpNerve.{u} =>
    ((φ.app _ (deltaPlusVertex (.plusPt 0))).down.obj 0).unop) h
  cases h2

/-- `End(∗)` in `∗-mod` is trivial: a morphism lies over `N(Δ+ᵒᵖ)`. -/
theorem subsingleton_end_pointModule : Subsingleton (pointModule.{u} ⟶ pointModule) :=
  ⟨fun f g => Subtype.ext ((Category.comp_id f.1).symm.trans
    (f.2.1.trans (g.2.1.symm.trans (Category.comp_id g.1))))⟩

/-- Non-instance: `shift` fixes `A` and preserves coCartesian edges but is not over `N(Δ+ᵒᵖ)`, so
it is not a morphism of `∗-mod`. -/
theorem not_isHom_shift : ¬ pointModule.{u}.IsHom pointModule shift :=
  fun h => shift_ne_id ((Category.comp_id _).symm.trans h.1)

/-- Non-instance: the point with untwisted `r = incl` is not a right module for the point: a
right module restricts to `A^rev-mult = N(revᵒᵖ)`. -/
theorem not_isRightModuleCategory_point :
    ¬ IsRightModuleCategory (𝟙 deltaOpNerve.{u}) (𝟙 deltaPlusOpNerve.{u}) deltaPlusIncl := by
  intro h
  have h2 := congrArg (fun φ : deltaOpNerve.{u} ⟶ deltaPlusOpNerve.{u} => evalEdge (φ.app _
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.mkOfSucc (0 : Fin 2)).op)))) h.1.w
  change some (1, 2, 0) = some (1, 2, 1) at h2
  simp at h2

/-- The action map `[0]+ → [1]+` is not a Segal edge: a right-lax functor need not preserve
the action. -/
theorem not_isDeltaPlusSegalEdge_actionEdge :
    ¬ IsDeltaPlusSegalEdge.{u} (deltaPlusEdge DeltaPlus.actionEdge) := by
  rintro (⟨n, i, h⟩ | ⟨n, h | h⟩)
  · have h2 := congrArg evalEdge h
    change some (0, 1, 0) = some (1, n, _) at h2
    simp at h2
  · have h2 := congrArg evalEdge h
    change some (0, 1, 0) = none at h2
    cases h2
  · have h2 := congrArg evalEdge h
    change some (0, 1, 0) = some (0, n, n) at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    omega

/-- Degenerate case: `𝟙` of the point is right-lax. -/
theorem isRightLaxModuleFunctor_id :
    IsRightLaxModuleFunctor (𝟙 deltaPlusOpNerve.{u}) (𝟙 _) (𝟙 _) :=
  ⟨Category.id_comp _, fun _ _ _ => isCocartesianEdge_id' _⟩

/-- Non-instance: `shift` preserves every coCartesian edge of the point but is not right-lax:
it is not over `N(Δ+ᵒᵖ)`. -/
theorem not_isRightLaxModuleFunctor_shift :
    ¬ IsRightLaxModuleFunctor (𝟙 deltaPlusOpNerve.{u}) (𝟙 _) shift :=
  fun h => shift_ne_id ((Category.comp_id _).symm.trans h.1)

/-- Degenerate case: `𝟙` of the Cartesian presentation of the point is left-lax. -/
theorem isLeftLaxModuleFunctor_id :
    IsLeftLaxModuleFunctor (𝟙 deltaPlusOpNerve.{u}.op) (𝟙 _) (𝟙 _) := by
  refine ⟨by simp, fun e _ he => ?_⟩
  simpa using he

/-- Agreement: left-lax functors are exactly those whose opposites are right-lax between the
opposite (coCartesian) presentations. -/
theorem isLeftLaxModuleFunctor_iff {Y₁ Y₂ : SSet.{u}} (p₁ : Y₁ ⟶ deltaPlusOpNerve.{u}.op)
    (p₂ : Y₂ ⟶ deltaPlusOpNerve.{u}.op) (F : Y₁ ⟶ Y₂) :
    IsLeftLaxModuleFunctor p₁ p₂ F ↔
      IsRightLaxModuleFunctor (opFunctor.map p₁ ≫ opFunctorCompOpFunctorIso.hom.app _)
        (opFunctor.map p₂ ≫ opFunctorCompOpFunctorIso.hom.app _) (opFunctor.map F) :=
  Iff.rfl

/-- Degenerate case: the empty module (`M = ∅`, `X = A = ∗`) has no modules over any algebra. -/
theorem isEmpty_algebraModules_empty (a : (assocAlg (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    IsEmpty ((algebraModules deltaPlusIncl.{u} (𝟙 deltaOpNerve.{u}) a) _⦋0⦌) := by
  refine ⟨fun x => ?_⟩
  have hw := toHom_comp' ((pullback.fst _ _ ≫ (moduleSections deltaPlusIncl.{u}).ι).app _ x)
  have h2 := congrArg (fun φ : deltaPlusOpNerve.{u} ⟶ deltaPlusOpNerve.{u} =>
    ((φ.app _ (deltaPlusVertex (.plusPt 0))).down.obj 0).unop) hw
  cases h2

/-- `A` acting on itself restricts to `A⊗` on `Δᵒᵖ`: `φ ∘ incl = 𝟭_Δ` on nerves. -/
theorem deltaPlusIncl_comp_deltaPlusToDeltaOp :
    deltaPlusIncl.{u} ≫ deltaPlusToDeltaOp = 𝟙 _ := rfl

/-- Every edge is coCartesian for an isomorphism. -/
private theorem isCocartesianEdge_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p]
    (e : X _⦋1⦌) : IsCocartesianEdge p e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ ≫ inv p
            fac_left := by
              rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            fac_right := by simp }⟩⟩

/-- An isomorphism is a coCartesian fibration. -/
private theorem isCocartesianFibration_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] :
    IsCocartesianFibration p := by
  have hinv : ∀ (k : SimplexCategoryᵒᵖ) (y : Y.obj k), p.app k ((inv p).app k y) = y :=
    fun k y => ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id p) k) y
  have hinv' : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k), (inv p).app k (p.app k x) = x :=
    fun k x => ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id p) k) x
  refine ⟨MorphismProperty.of_isIso _ p, fun x g hg => ⟨(inv p).app _ g, ?_, hinv _ g,
    isCocartesianEdge_of_isIso p _⟩⟩
  change X.map _ _ = _
  rw [← NatTrans.naturality_apply]
  change (inv p).app _ (Y.δ 1 g) = x
  rw [hg, hinv']

/-- The fibre of an isomorphism is a point. -/
private noncomputable def isTerminalFiberOfIsIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p]
    (y : Y _⦋0⦌) : IsTerminal (fiber p y) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd p (const (X := Δ[0]) y))).symm

/-- If `q` and `p` are isomorphisms, `(p, r)` is a module for `q` as soon as the square
commutes (every fibre is a point). -/
private theorem isModuleCategory_of_isIso {A X : SSet.{u}} (q : A ⟶ deltaOpNerve.{u})
    (p : X ⟶ deltaPlusOpNerve.{u}) (r : A ⟶ X) [IsIso q] [IsIso p]
    (w : r ≫ p = q ≫ deltaPlusIncl) : IsModuleCategory q p r := by
  refine ⟨IsPullback.of_vert_isIso ⟨w⟩, isCocartesianFibration_of_isIso p,
    fun n F G _ _ => ?_⟩
  have : IsIso (lift F G) := ⟨⟨(isTerminalFiberOfIsIso p _).from _,
    (isTerminalFiberOfIsIso p _).hom_ext _ _,
    CartesianMonoidalCategory.hom_ext _ _ ((isTerminalFiberOfIsIso p _).hom_ext _ _)
      ((isTerminalFiberOfIsIso p _).hom_ext _ _)⟩⟩
  exact isCategoricalEquivalence_of_isIso' _

/-- `N(revᵒᵖ)` is an involution, from `SimplexCategory.rev_map_rev_map`. -/
@[reassoc]
theorem deltaOpRev_comp_deltaOpRev : deltaOpRev.{u} ≫ deltaOpRev = 𝟙 deltaOpNerve.{u} := by
  have h : SimplexCategory.rev.op ⋙ SimplexCategory.rev.op = 𝟭 SimplexCategoryᵒᵖ :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => Quiver.Hom.unop_inj (by simp))
  ext n x
  apply ULift.ext
  exact congrArg (fun G => x.down ⋙ G) h

instance : IsIso deltaOpRev.{u} :=
  ⟨⟨deltaOpRev, deltaOpRev_comp_deltaOpRev, deltaOpRev_comp_deltaOpRev⟩⟩

instance : IsIso (monoidalRev (𝟙 deltaOpNerve.{u})) := by
  unfold monoidalRev; infer_instance

instance (q : deltaOpNerve.{u} ⟶ deltaOpNerve.{u}) [IsIso q] : IsIso (selfAction q) := by
  unfold selfAction; infer_instance

/-- Degenerate case: the point with the twisted `r = N(revᵒᵖ) ≫ incl` is a right module for
the point. -/
theorem isRightModuleCategory_point_rev :
    IsRightModuleCategory (𝟙 deltaOpNerve.{u}) (𝟙 deltaPlusOpNerve.{u})
      (deltaOpRev ≫ deltaPlusIncl) :=
  isModuleCategory_of_isIso _ _ _ (by simp [monoidalRev])

/-- Degenerate case: the point acting on itself is a module for the point. -/
theorem isModuleCategory_selfAction_point :
    IsModuleCategory (𝟙 deltaOpNerve.{u}) (selfAction (𝟙 _)) (selfActionRestrict (𝟙 _)) :=
  isModuleCategory_of_isIso _ _ _ (pullback.lift_snd _ _ _)

/-- Degenerate case: `A^rev-mult` acting on itself, for the point, is a module for the point's
`A^rev-mult` (the self-action underlying `A-mod^r`). -/
theorem isModuleCategory_selfAction_rev_point :
    IsModuleCategory (monoidalRev (𝟙 deltaOpNerve.{u})) (selfAction (monoidalRev (𝟙 _)))
      (selfActionRestrict (monoidalRev (𝟙 _))) :=
  isModuleCategory_of_isIso _ _ _ (pullback.lift_snd _ _ _)

/-- `Δ[0]` has one simplex in each degree. -/
private theorem stdSimplex_zero_ext (n : SimplexCategory) (a b : (Δ[0] : SSet.{u}).obj (op n)) :
    a = b :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
private theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌}
    (h : R s) : s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hs (t : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ t = s := by
    rw [stdSimplex_zero_ext _ t (yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  refine (show Subcomplex.range (yonedaEquiv.symm s) ≤ Subcomplex.largestWith X 0 R from
    le_sSup ?_) (op ⦋0⦌) ⟨yonedaEquiv (𝟙 _), hs _⟩
  rintro _ ⟨t, rfl⟩
  rw [hs]
  exact h

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
private noncomputable def vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
private lemma toHom_vertexOfHom {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- For an isomorphism `p`, the section `p⁻¹` is a vertex of `A-mod(M)` over `s` as soon
as it restricts to `s ≫ r`. -/
private theorem nonempty_sectionModules_of_isIso {A X : SSet.{u}} (p : X ⟶ deltaPlusOpNerve.{u})
    [IsIso p] (r : A ⟶ X) (s : deltaOpNerve.{u} ⟶ A) (h : s ≫ r = deltaPlusIncl ≫ inv p) :
    Nonempty ((sectionModules p r s) _⦋0⦌) := by
  let w := vertexOfHom (f := 𝟙 deltaPlusOpNerve.{u}) (inv p) (IsIso.inv_hom_id p)
  have hw : w ∈ (moduleSections p).obj (op ⦋0⦌) := mem_largestWith_zero (by
    rw [toHom_vertexOfHom]
    exact ⟨IsIso.inv_hom_id p, fun e _ _ => isCocartesianEdge_of_isIso p _⟩)
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm ⟨w, hw⟩) (𝟙 Δ[0]) ?_)⟩
  rw [Category.id_comp]
  refine (yonedaEquiv_symm_comp _ _).trans (Eq.trans (congrArg _ ?_) (yonedaEquiv_symm_zero _))
  have hfst : (pullback.fst ((ihom deltaPlusOpNerve.{u}).map p)
      (const (yonedaEquiv (curry (fst deltaPlusOpNerve.{u} Δ[0] ≫ 𝟙 _))))).app _ w =
      yonedaEquiv (curry (fst deltaPlusOpNerve.{u} Δ[0] ≫ inv p)) := by
    change yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst]
  show ((pre deltaPlusIncl).app X).app (op ⦋0⦌)
    ((pullback.fst ((ihom deltaPlusOpNerve.{u}).map p) _).app (op ⦋0⦌) w) = _
  rw [hfst, ← yonedaEquiv_comp, curry_pre_app, whiskerRight_fst_assoc, h]

/-- An algebra over the point is the identity section. -/
private theorem toHom_assocAlg_point (a : (assocAlg (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom a.1 = 𝟙 _ :=
  (Category.comp_id _).symm.trans (toHom_comp' a.1)

/-- `A-mod(A)` for the point acting on itself is non-empty: the section `p⁻¹` of the
self-action restricts to `A`. -/
theorem nonempty_algebraSelfModules_point
    (a : (assocAlg (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    Nonempty ((algebraSelfModules a) _⦋0⦌) := by
  refine nonempty_sectionModules_of_isIso _ _ _ ?_
  rw [toHom_assocAlg_point, Category.id_comp, IsIso.eq_comp_inv]
  exact (pullback.lift_snd _ _ _).trans (Category.id_comp _)

/-- `A-mod^r` for the point is non-empty: the section `p⁻¹` of the self-action of
`A^rev-mult` restricts to `N(revᵒᵖ) ≫ A` (as `N(revᵒᵖ)` is an involution). -/
theorem nonempty_rightAlgebraSelfModules_point
    (a : (assocAlg (𝟙 deltaOpNerve.{u}) : SSet.{u}) _⦋0⦌) :
    Nonempty ((rightAlgebraSelfModules a) _⦋0⦌) := by
  refine nonempty_sectionModules_of_isIso _ _ _ ?_
  rw [toHom_assocAlg_point, Category.comp_id, IsIso.eq_comp_inv, Category.assoc,
    selfActionRestrict, selfAction, pullback.lift_snd, monoidalRev, Category.id_comp,
    deltaOpRev_comp_deltaOpRev_assoc]

/-- Non-instance: `shiftᵒᵖ` is not left-lax between the Cartesian presentations of the point: its
opposite is not over `N(Δ+ᵒᵖ)`. -/
theorem not_isLeftLaxModuleFunctor_shift :
    ¬ IsLeftLaxModuleFunctor (𝟙 deltaPlusOpNerve.{u}.op) (𝟙 _) (opFunctor.map shift) := by
  intro h
  have h1 := h.1
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
  have h2 := opFunctorCompOpFunctorIso.hom.naturality shift.{u}
  have h3 : opFunctorCompOpFunctorIso.hom.app _ ≫ shift.{u} =
      opFunctorCompOpFunctorIso.hom.app _ ≫ 𝟙 _ :=
    h2.symm.trans (h1.trans (Category.comp_id _).symm)
  exact shift_ne_id (((opFunctorCompOpFunctorIso.app _).cancel_iso_hom_left _ _).1 h3)

/-- The constant coCartesian transport of the point module along an edge. -/
private theorem transport_point {Y : SSet.{u}} {a b : DeltaPlus} (f : a ⟶ b)
    (F₀ F₁ : Y ⟶ deltaPlusOpNerve.{u}) (h₀ : F₀ = const (deltaPlusVertex b))
    (h₁ : F₁ = const (deltaPlusVertex a)) :
    ∃ H, IsCocartesianTransportOver (𝟙 deltaPlusOpNerve.{u}) (deltaPlusEdge f) F₀ F₁ H := by
  subst h₀ h₁
  refine ⟨snd _ _ ≫ yonedaEquiv.symm (deltaPlusEdge f), ?_, ?_, Category.comp_id _,
    fun _ => isCocartesianEdge_id' _⟩ <;>
  · rw [lift_snd_assoc, const_comp]
    congr 1

/-- The fibre inclusions of the point module are constant. -/
private theorem fiberι_point {Y : SSet.{u}} (v : DeltaPlus)
    (g : Y ⟶ fiber (𝟙 _) (deltaPlusVertex v)) :
    g ≫ fiberι (𝟙 deltaPlusOpNerve.{u}) v = const (deltaPlusVertex v) := by
  rw [← Category.comp_id (fiberι _ v), fiberι, pullback.condition, ← Category.assoc, comp_const]

/-- Degenerate case: the point module carries an action functor (`pair` the vertex `[1]+`). -/
theorem nonempty_moduleAction_pointModule : Nonempty (ModuleAction pointModule.{u}) :=
  ⟨{ pair := const (deltaPlusVertex (.plusPt 1))
     act := (isTerminalFiberId' _).from _
     transport_fst := transport_point _ _ _ rfl (fiberι_point _ _)
     transport_snd := transport_point _ _ _ rfl (fiberι_point _ _)
     transport_act := transport_point _ _ _ rfl (fiberι_point _ _) }⟩

noncomputable section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}

private theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

private theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

private theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

/-- Simplices of `N(∫F)` are determined by their image in `N(C)` and their first vertex. -/
private theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

/-- The lift of a simplex of `N(C)` to `N(∫F)` with prescribed first vertex. -/
private def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

private theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

private theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp

/-- The vertex `0` of the horn `Λ[n+2, 0]`. -/
private def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp, by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp at hi⟩⟩

/-- Prepending the vertex `0` to a simplex of `Λ[n+2, 0]`. -/
private def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
/-- The map `N(∫F) ⟶ N(C)` (ulifted). -/
private abbrev elemProj :
    uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

/-- Every edge of `N(∫F) ⟶ N(C)` is coCartesian (it is a left fibration). -/
private theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp [SimplexCategory.δ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

/-- The vertex `c` of `N(C)` (ulifted). -/
private abbrev vtx (c : C) : (uliftFunctor.{0}.obj (nerve C)) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ c)

variable (F) in
/-- The discrete simplicial set on `F(c)`. -/
private abbrev cst (c : C) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (F.obj c)

variable (F) in
/-- `F(c) ⟶ N(∫F)`, `x ↦` the constant simplex at `(c, x)`. -/
private def constIn (c : C) : cst F c ⟶ uliftFunctor.{0}.obj (nerve F.Elements) where
  app _ := TypeCat.ofHom fun x => ULift.up ((Functor.const _).obj ⟨c, x⟩)
  naturality _ _ _ := rfl

/-- The element of `F(c)` of an object of `∫F` over `c`. -/
private def toFib {c : C} (e : F.Elements) (h : e.1 = c) : F.obj c := F.map (eqToHom h) e.2

private theorem mk_toFib {c : C} (e : F.Elements) (h : e.1 = c) :
    (⟨c, toFib e h⟩ : F.Elements) = e := by
  obtain ⟨d, x⟩ := e
  subst h
  simp [toFib]

private theorem constIn_injective (c : C) (k : SimplexCategoryᵒᵖ) {x y : F.obj c}
    (h : (constIn F c).app k x = (constIn F c).app k y) : x = y := by
  have h1 := congrArg (fun s => s.down.obj 0) h
  change (⟨c, x⟩ : F.Elements) = ⟨c, y⟩ at h1
  exact eq_of_heq (Sigma.mk.inj h1).2

variable (F) in
/-- `F(c)` as the fibre of `N(∫F)` over `c`: the object at vertex `0`. -/
private def underFun (c : C) {k : SimplexCategoryᵒᵖ} (s : (fiber (elemProj F) (vtx c)).obj k) :
    F.obj c :=
  toFib (((pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))).app k s).down.obj 0)
    (Functor.congr_obj (congrArg (fun φ => (φ.app k s).down) (pullback.condition
      (f := elemProj F) (g := const (X := Δ[0]) (vtx c)))) 0)

private theorem fst_eq (c : C) {k : SimplexCategoryᵒᵖ} (s : (fiber (elemProj F) (vtx c)).obj k) :
    (pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))).app k s =
      (constIn F c).app k (underFun F c s) := by
  have hc := congrArg (fun φ => (φ.app k s).down) (pullback.condition (f := elemProj F)
    (g := const (X := Δ[0]) (vtx c)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact (mk_toFib _ _).symm

variable (F) in
/-- The fibre of `N(∫F) ⟶ N(C)` over `c` is discrete: `C_c ⟶ F(c)`. -/
private def under (c : C) : fiber (elemProj F) (vtx c) ⟶ cst F c where
  app _ := TypeCat.ofHom fun s => underFun F c s
  naturality k k' θ := by
    ext s
    apply constIn_injective c k'
    change (constIn F c).app k' (underFun F c _) = (constIn F c).app k' (underFun F c s)
    rw [← fst_eq]
    exact (NatTrans.naturality_apply (pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c))) θ
      s).trans
      (by rw [fst_eq])

private theorem fiberι_eq (c : C) :
    pullback.fst (elemProj F) (const (X := Δ[0]) (vtx c)) = under F c ≫ constIn F c := by
  ext k s
  exact fst_eq c s

variable (F) in
/-- `F(c) ⟶ C_c`. -/
private def unitPt (c : C) : cst F c ⟶ fiber (elemProj F) (vtx c) :=
  pullback.lift (constIn F c) (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

private theorem unitPt_under (c : C) : unitPt F c ≫ under F c = 𝟙 _ := by
  ext k x
  apply constIn_injective c k
  change (constIn F c).app k (underFun F c _) = _
  rw [← fst_eq]
  change (unitPt F c ≫ pullback.fst _ _).app k x = _
  rw [unitPt, pullback.lift_fst]
  rfl

@[reassoc]
private theorem under_unitPt (c : C) : under F c ≫ unitPt F c = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, unitPt, pullback.lift_fst, ← fiberι_eq, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable (F) in
/-- The fibre `C_c ≅ F(c)`. -/
private def fibIso (c : C) : fiber (elemProj F) (vtx c) ≅ cst F c where
  hom := under F c
  inv := unitPt F c
  hom_inv_id := under_unitPt c
  inv_hom_id := unitPt_under c

/-- An edge of `N(∫F)` over `g : c ⟶ c'` from `(c, x)` ends at `(c', F(g) x)`. -/
private theorem edge_target {c c' : C} (g : c ⟶ c') (L : ComposableArrows F.Elements 1)
    (hL : L ⋙ CategoryOfElements.π F = ComposableArrows.mk₁ g) (x : F.obj c) (x' : F.obj c')
    (h0 : L.obj 0 = ⟨c, x⟩) (h1 : L.obj 1 = ⟨c', x'⟩) : x' = F.map g x := by
  have hL' := simplex_eq L (liftSimplex (ComposableArrows.mk₁ g) (L.obj 0)
    (by rw [h0]; rfl)) (hL.trans (liftSimplex_π _ _ _).symm) (liftSimplex_obj_zero _ _ _).symm
  have h2 := (congrArg (fun L => L.obj 1) hL').symm.trans h1
  simp only [liftSimplex] at h2
  have h3 := (Sigma.mk.inj h2).2
  rw [← eq_of_heq h3]
  have key : ∀ (e : F.Elements) (h : e.1 = c), e = ⟨c, x⟩ → F.map (eqToHom h ≫ g) e.2 =
      F.map g x := by
    rintro _ h rfl
    simp
  exact key _ _ h0

/-- A coCartesian transport between discrete fibres is `F(g)` on vertices. -/
private theorem transport_vertex {c c' : C} (g : c ⟶ c') {Y : SSet.{0}} (Φ₀ : Y ⟶ cst F c)
    (Φ₁ : Y ⟶ cst F c') (H : Y ⊗ Δ[1] ⟶ uliftFunctor.{0}.obj (nerve F.Elements))
    {F₀ F₁ : Y ⟶ uliftFunctor.{0}.obj (nerve F.Elements)}
    (hH : IsCocartesianTransportOver (elemProj F) (ULift.up (ComposableArrows.mk₁ g)) F₀ F₁ H)
    (h₀ : F₀ = Φ₀ ≫ constIn F c) (h₁ : F₁ = Φ₁ ≫ constIn F c') (y : Y _⦋0⦌) :
    Φ₁.app _ y = F.map g (Φ₀.app _ y) := by
  subst h₀ h₁
  let z : (Y ⊗ Δ[1]) _⦋1⦌ := (Y.map (⦋1⦌.const ⦋0⦌ 0).op y, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hz (i : Fin 2) : (Y ⊗ Δ[1]).map (⦋0⦌.const ⦋1⦌ i).op z =
      (y, (const (X := Y) (stdSimplex.obj₀Equiv.symm i)).app _ y) := by
    refine Prod.ext ?_ ?_
    · change Y.map _ (Y.map _ y) = y
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (⦋0⦌.const ⦋1⦌ i ≫ ⦋1⦌.const ⦋0⦌ 0) (𝟙 _), op_id,
        Functor.map_id_apply]
    · apply stdSimplex.obj₀Equiv.injective
      rfl
  have hp : (elemProj F).app _ (H.app _ z) = ULift.up (ComposableArrows.mk₁ g) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH.2.2.1 _) z).trans ?_
    let e₁ : (uliftFunctor.{0}.obj (nerve C)) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ g)
    have e := SSet.yonedaEquiv_comp (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e₁)
    rw [Category.id_comp, Equiv.apply_symm_apply] at e
    exact e.symm
  have hv (i : Fin 2) : (H.app _ z).down.obj i =
      ((H.app _ ((Y ⊗ Δ[1]).map (⦋0⦌.const ⦋1⦌ i).op z)).down.obj 0) := by
    rw [NatTrans.naturality_apply]; rfl
  refine edge_target g (H.app _ z).down (congrArg ULift.down hp) _ _ ?_ ?_
  · rw [hv, hz]
    exact congrArg (fun s => s.down.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH.1 _) y)
  · rw [hv, hz]
    exact congrArg (fun s => s.down.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH.2.1 _) y)

end Elements

noncomputable section Inner

/-- `X ≅ ULift X`, forward. -/
private def upU (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

/-- `X ≅ ULift X`, backward. -/
private def downU (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

private theorem up_down (X : SSet.{0}) : upU X ≫ downU X = 𝟙 X := rfl

private theorem down_up (X : SSet.{0}) : downU X ≫ upU X = 𝟙 _ := rfl

variable {D : Type} [Category.{0} D]

/-- Maps `Δ[m] ⟶ N(D)` agreeing on a subcomplex containing the spine are equal. -/
private theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

private theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl

private theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp [h]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    simp at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega

/-- The nerve of any functor, read in `SSet.{0}` through `ULift`, is an inner fibration. -/
private theorem innerFibrations_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E]
    (F : D ⥤ E) :
    innerFibrations (nerveMap F ≫ upU (nerve E)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  have : σ' ≫ nerveMap F = τ ≫ downU _ := by
    refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hσ', ← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  rw [← Category.assoc, this, Category.assoc, down_up, Category.comp_id]

/-- `N(∫F) ⟶ N(C)` (ulifted) is an inner fibration. -/
private theorem innerFibrations_elemProj {C : Type} [Category.{0} C] (F : C ⥤ Type) :
    innerFibrations (elemProj F) := by
  have : IsIso (downU (nerve F.Elements)) := ⟨upU _, rfl, rfl⟩
  exact MorphismProperty.RespectsIso.precomp _ (downU (nerve F.Elements)) _
    (innerFibrations_nerveMap (CategoryOfElements.π F))

end Inner

section BoolModule

/-- Every edge is Cartesian for an identity. -/
private theorem isCartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) : IsCartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- `N(∫F) ⟶ N(C)` is a coCartesian fibration. -/
private theorem isCocartesianFibration_elemProj {C : Type} [Category.{0} C] (F : C ⥤ Type) :
    IsCocartesianFibration (elemProj F) := by
  refine ⟨innerFibrations_elemProj F, fun x g hg => ?_⟩
  have h : (x.down.obj 0).1 = g.down.obj 0 := (congrArg (fun s => s.down.obj 0) hg).symm
  let f : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌ :=
    ULift.up (liftSimplex g.down (x.down.obj 0) h)
  have hf : (elemProj F).app _ f = g := ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨f, ?_, hf, isCocartesianEdge_elemProj _⟩
  apply ULift.ext
  apply simplex_eq
  · have e1 := NatTrans.naturality_apply (elemProj F) (SimplexCategory.δ (1 : Fin 2)).op f
    rw [hf] at e1
    exact congrArg ULift.down (e1.trans hg)
  · exact liftSimplex_obj_zero _ _ _

/-- A map of discrete simplicial sets is its map of vertices. -/
private theorem cst_app_eq {S T : Type} (f : (Functor.const SimplexCategoryᵒᵖ).obj S ⟶
    (Functor.const SimplexCategoryᵒᵖ).obj T) (k : SimplexCategoryᵒᵖ) (x : S) :
    f.app k x = f.app (op ⦋0⦌) x := by
  induction k using Opposite.rec with | op k => ?_
  exact NatTrans.naturality_apply f (k.const ⦋0⦌ 0).op x

/-- The Segal map of `F : Δ+ᵒᵖ → Set` on discrete fibres. -/
private def segalMapOf (F : DeltaPlusᵒᵖ ⥤ Type) (n : ℕ) : cst F (op (.plusPt n)) ⟶
    cst F (op (.bare n)) ⊗ cst F (op (.plusPt 0)) where
  app _ := TypeCat.ofHom fun x =>
    (F.map (DeltaPlus.unitIncl n).op x, F.map (DeltaPlus.segalEdge n).op x)
  naturality _ _ _ := rfl

/-- The Segal condition for `N(∫F) ⟶ N(Δ+ᵒᵖ)` when `F`'s Segal maps are bijections. -/
private theorem segal_elemProj (F : DeltaPlusᵒᵖ ⥤ Type)
    (hF : ∀ n, Function.Bijective fun x : F.obj (op (.plusPt n)) =>
      (F.map (DeltaPlus.unitIncl n).op x, F.map (DeltaPlus.segalEdge n).op x)) (n : ℕ)
    (G₁ : fiber (elemProj F) (deltaPlusVertex (.plusPt n)) ⟶
      fiber (elemProj F) (deltaPlusVertex (.bare n)))
    (G₂ : fiber (elemProj F) (deltaPlusVertex (.plusPt n)) ⟶
      fiber (elemProj F) (deltaPlusVertex (.plusPt 0)))
    (hG₁ : ∃ H, IsCocartesianTransportOver (elemProj F) (deltaPlusEdge (DeltaPlus.unitIncl n))
      (fiberι (elemProj F) (.plusPt n)) (G₁ ≫ fiberι (elemProj F) (.bare n)) H)
    (hG₂ : ∃ H, IsCocartesianTransportOver (elemProj F) (deltaPlusEdge (DeltaPlus.segalEdge n))
      (fiberι (elemProj F) (.plusPt n)) (G₂ ≫ fiberι (elemProj F) (.plusPt 0)) H) :
    IsCategoricalEquivalence (lift G₁ G₂) := by
  have : IsIso (segalMapOf F n) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (segalMapOf F n) fun _ =>
      (isIso_iff_bijective _).2 (hF n)
  obtain ⟨H, hH⟩ := hG₁
  obtain ⟨K, hK⟩ := hG₂
  have vF := transport_vertex (DeltaPlus.unitIncl n).op (under F _) (G₁ ≫ under F _) H hH
    (fiberι_eq _) (by rw [Category.assoc, ← fiberι_eq])
  have vG := transport_vertex (DeltaPlus.segalEdge n).op (under F _) (G₂ ≫ under F _) K hK
    (fiberι_eq _) (by rw [Category.assoc, ← fiberι_eq])
  have hu (x) : (under F (op (.plusPt n))).app (op ⦋0⦌)
      ((unitPt F (op (.plusPt n))).app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitPt_under _) _) x
  have hM : lift (unitPt F _ ≫ G₁ ≫ under F _) (unitPt F _ ≫ G₂ ≫ under F _) =
      segalMapOf F n := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      ext k x
      exact (cst_app_eq _ k x).trans ((vF _).trans (congrArg _ (hu x)))
    · rw [lift_snd]
      ext k x
      exact (cst_app_eq _ k x).trans ((vG _).trans (congrArg _ (hu x)))
  have e : lift G₁ G₂ = (fibIso F _).hom ≫
      lift (unitPt F _ ≫ G₁ ≫ under F _) (unitPt F _ ≫ G₂ ≫ under F _) ≫
      ((fibIso F _).inv ⊗ₘ (fibIso F _).inv) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [fibIso, under_unitPt_assoc, under_unitPt]
  rw [hM] at e
  rw [e]
  exact isCategoricalEquivalence_of_isIso' _

/-- `a` is of the form `[n]+`. -/
private def isPlusPt (a : DeltaPlus) : Prop := ∃ n, a = .plusPt n

private theorem not_isPlusPt_bare (n : ℕ) : ¬ isPlusPt (.bare n) := by
  rintro ⟨_, h⟩
  cases h

/-- There are no maps `[m]+ → [n]` in `Δ+`. -/
private theorem isPlusPt_of_hom {a b : DeltaPlus} (f : a ⟶ b) (h : isPlusPt a) : isPlusPt b := by
  cases a <;> cases b
  · exact (not_isPlusPt_bare _ h).elim
  · exact ⟨_, rfl⟩
  · exact PEmpty.elim f
  · exact ⟨_, rfl⟩

/-- The trivial module `Bool` over the point, `[n] ↦ ∗`, `[n]+ ↦ Bool`, every map of
`Δ+` acting trivially (as `isPlusPt [n] → Bool`). -/
private def boolF : DeltaPlusᵒᵖ ⥤ Type where
  obj a := isPlusPt a.unop → Bool
  map f := TypeCat.ofHom fun φ h => φ (isPlusPt_of_hom f.unop h)

/-- The constant element `b` of `boolF(a)`. -/
private def boolConst (a : DeltaPlusᵒᵖ) (b : Bool) : boolF.obj a := fun _ => b

/-- The constant section `false` of `∫ boolF`. -/
private def boolSec : DeltaPlusᵒᵖ ⥤ boolF.Elements where
  obj a := ⟨a, boolConst a false⟩
  map f := ⟨f, rfl⟩

/-- `N(Δ+ᵒᵖ) ⟶ N(∫ boolF)`, the section `false`. -/
noncomputable def boolSection :
    deltaPlusOpNerve.{0} ⟶ uliftFunctor.{0}.obj (nerve boolF.Elements) :=
  uliftFunctor.map (nerveMap boolSec)

/-- An object of `∫ boolF` over `[n]` is the unique one. -/
private theorem elem_bare (e : boolF.Elements) (n : ℕ) (h : e.1 = op (.bare n)) :
    e = ⟨op (.bare n), boolConst _ false⟩ := by
  obtain ⟨c, φ⟩ := e
  subst h
  congr
  funext h
  exact (not_isPlusPt_bare _ h).elim

private theorem isPullback_bool :
    IsPullback (deltaPlusIncl ≫ boolSection) (𝟙 deltaOpNerve.{0}) (elemProj boolF)
      deltaPlusIncl.{0} := by
  refine IsPullback.of_forall_isPullback_app fun k => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h => h.2, fun y z h => ⟨z, ?_, rfl⟩⟩
  · ext x; rfl
  · apply ULift.ext
    apply simplex_eq
    · exact (congrArg ULift.down h).symm
    · exact (elem_bare _ _ rfl).trans
        (elem_bare _ _ (Functor.congr_obj (congrArg ULift.down h) 0)).symm

private theorem bijective_boolF (n : ℕ) : Function.Bijective fun x : boolF.obj (op (.plusPt n)) =>
    (boolF.map (DeltaPlus.unitIncl n).op x, boolF.map (DeltaPlus.segalEdge n).op x) := by
  refine ⟨fun x y h => funext fun _ => congrFun (congrArg Prod.snd h) ⟨0, rfl⟩, fun ⟨a, b⟩ =>
    ⟨fun _ => b ⟨0, rfl⟩, Prod.ext (funext fun t => (not_isPlusPt_bare _ t).elim)
      (funext fun _ => rfl)⟩⟩

/-- The trivial module `Bool` over the point. -/
noncomputable def boolModule : ModuleCategory (𝟙 deltaOpNerve.{0}) where
  total := uliftFunctor.{0}.obj (nerve boolF.Elements)
  p := elemProj boolF
  restrict := deltaPlusIncl ≫ boolSection
  isModuleCategory := ⟨isPullback_bool, isCocartesianFibration_elemProj boolF,
    segal_elemProj boolF bijective_boolF⟩

/-- No map `(+, true) → (+, false)` in `∫ boolF`. -/
private theorem not_hom_true_false (a b : boolF.Elements) (m : a ⟶ b)
    (ha : a = ⟨op (.plusPt 0), boolConst _ true⟩) (hb : b = ⟨op (.plusPt 0), boolConst _ false⟩) :
    False := by
  subst ha hb
  have h := congrFun m.2 ⟨0, rfl⟩
  change true = false at h
  cases h

/-- The edge `(+, true) → [0]` of `∫ boolF` over `[0] → [0]+`. -/
private def edgeTrue : (uliftFunctor.{0}.obj (nerve boolF.Elements)) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (X₀ := (⟨op (.plusPt 0), boolConst _ true⟩ : boolF.Elements))
    (X₁ := ⟨op (.bare 0), boolConst _ false⟩) ⟨(DeltaPlus.unitIncl 0).op,
      funext fun t => (not_isPlusPt_bare _ t).elim⟩)

/-- The edge of `N(∫ boolF)` over `[0] → [0]+` from `(+, false)` is not Cartesian: the horn
`(+, true) → [0] ← (+, false)` over `[0]+ = [0]+ → [0]` has no filler. -/
private theorem not_isCartesianEdge_sB :
    ¬ IsCartesianEdge (elemProj boolF)
      (boolSection.app _ (deltaPlusEdge (DeltaPlus.unitIncl 0))) := by
  let e₁₂ := boolSection.app _ (deltaPlusEdge.{0} (DeltaPlus.unitIncl 0))
  let X := uliftFunctor.{0}.obj (nerve boolF.Elements)
  have hw : stdSimplex.δ 0 ≫ yonedaEquiv.symm edgeTrue = stdSimplex.δ 0 ≫ yonedaEquiv.symm e₁₂ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  let σ : (Λ[2, 2] : SSet.{0}) ⟶ X := horn₂₂.isPushout.desc _ _ hw
  let τ : Δ[2] ⟶ deltaPlusOpNerve.{0} := yonedaEquiv.symm
    (ULift.up (ComposableArrows.mk₂ (𝟙 (op (DeltaPlus.plusPt 0))) (DeltaPlus.unitIncl 0).op))
  have h₀₂ : horn₂₂.ι₀₂ ≫ σ = yonedaEquiv.symm edgeTrue := horn₂₂.isPushout.inl_desc _ _ _
  have h₁₂ : horn₂₂.ι₁₂ ≫ σ = yonedaEquiv.symm e₁₂ := horn₂₂.isPushout.inr_desc _ _ _
  have sq : CommSq σ Λ[2, 2].ι (elemProj boolF) τ := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [reassoc_of% h₀₂, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      refine Eq.trans ?_ (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm
      exact congrArg _ (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
    · rw [reassoc_of% h₁₂, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
      refine Eq.trans ?_ (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm
      exact congrArg _ (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))⟩
  have hedge : σ.app _ (horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2)
      (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))) = e₁₂ := by
    have : horn.edge 2 (Fin.last 2) (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega)) =
        horn₂₂.ι₁₂.app _ (yonedaEquiv (𝟙 Δ[1])) :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    rw [this, ← yonedaEquiv_comp, Category.id_comp]
    change yonedaEquiv (horn₂₂.ι₁₂ ≫ σ) = _
    rw [h₁₂, Equiv.apply_symm_apply]
  intro hc
  obtain ⟨⟨l⟩⟩ := hc 0 σ τ hedge sq
  have hl : Λ[2, 2].ι ≫ l.l = σ := l.fac_left
  have hδ (i : Fin 3) (hi : i ≠ 2) (t : Δ[1] ⟶ Λ[2, 2]) (ht : t = horn.ι 2 i hi) :
      X.δ i (yonedaEquiv l.l) = yonedaEquiv (t ≫ σ) := by
    subst ht
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 2 i hi, Category.assoc, hl]
  have h0 := congrArg (fun s => s.down.obj 0) ((hδ 1 (by decide) _ rfl).trans
    (by rw [h₀₂, Equiv.apply_symm_apply]))
  have h1 := congrArg (fun s => s.down.obj 0) ((hδ 0 (by decide) _ rfl).trans
    (by rw [h₁₂, Equiv.apply_symm_apply]))
  exact not_hom_true_false _ _ ((yonedaEquiv l.l).down.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
    h0 h1

/-- Kills M4. The constant section `false : ∗ → Bool` of the trivial module `Bool` over the point
preserves every coCartesian edge, so it is a morphism of `∗-mod`; it does not preserve Cartesian
edges (every edge of `∗` is Cartesian, but not its image over `[0] → [0]+`). -/
theorem isHom_boolSection_and_not_preservesCartesian :
    pointModule.{0}.IsHom boolModule boolSection ∧
      ¬ ∀ e, IsCartesianEdge pointModule.{0}.p e →
        IsCartesianEdge boolModule.p (boolSection.app _ e) :=
  ⟨⟨rfl, rfl, fun _ _ => isCocartesianEdge_elemProj _⟩,
    fun h => not_isCartesianEdge_sB (h _ (isCartesianEdge_id' _))⟩

/-- Maps into a discrete simplicial set agreeing on vertices are equal. -/
private theorem hom_cst_ext {Y : SSet.{0}} {S : Type}
    {f g : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S} (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) :
    f = g := by
  ext k x
  induction k using Opposite.rec with | op k => ?_
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ k 0).op x
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ k 0).op x
  exact hf.symm.trans ((h _).trans hg)

set_option backward.isDefEq.respectTransparency false in
/-- Test (the trivial action): for the trivial module `Bool` over the point, every action
functor is the projection `(a, m) ↦ m` (the transports of `pair` to `m` and to `a ⊗ m` both act
trivially on `Bool`). -/
theorem moduleAction_act_eq_snd_boolModule (α : ModuleAction boolModule) : α.act = snd _ _ := by
  have hp : α.pair ≫ elemProj boolF = const (deltaPlusVertex (.plusPt 1)) := by
    obtain ⟨H, h0, -, h2, -⟩ := α.transport_fst
    rw [← h0, Category.assoc]
    erw [h2]
    rw [lift_snd_assoc, const_comp]
    congr 1
  let Φ₀ := pullback.lift α.pair (stdSimplex.isTerminalObj₀.from _) (by rw [hp, comp_const]) ≫
    under boolF (op (.plusPt 1))
  have h₀ : α.pair = Φ₀ ≫ constIn boolF _ := by
    rw [Category.assoc, ← fiberι_eq, pullback.lift_fst]
  obtain ⟨K, hK⟩ := α.transport_snd
  obtain ⟨L, hL⟩ := α.transport_act
  have vS := transport_vertex (DeltaPlus.segalEdge 1).op Φ₀ (snd _ _ ≫ under boolF _) K hK h₀
    (by rw [Category.assoc, ← fiberι_eq]; rfl)
  have vA := transport_vertex DeltaPlus.actionEdge.op Φ₀ (α.act ≫ under boolF _) L hL h₀
    (by rw [Category.assoc, ← fiberι_eq]; rfl)
  have key : α.act ≫ under boolF _ = snd _ _ ≫ under boolF _ :=
    hom_cst_ext fun y => (vA y).trans (vS y).symm
  exact (cancel_mono (fibIso boolF _).hom).1 key

end BoolModule

end SSet

