import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Algebra
import Canon.Models.NatGammaTensor

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

open InfinityOperad.Aux

variable {K M N O V : SSet.{u}}

/-- A constant map takes the value `y` at every vertex. -/
theorem nsAlgebra_const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
  exact key _

/-- The faces of the simplex named by `g : Δ[n] ⟶ X` are read off `g`. -/
theorem nsAlgebra_map_yonedaEquiv {X : SSet.{u}} {n m : SimplexCategory} (f : m ⟶ n)
    (g : stdSimplex.obj n ⟶ X) :
    X.map f.op (yonedaEquiv g) = g.app _ (stdSimplex.objEquiv.symm f) := by
  conv_rhs => rw [← yonedaEquiv.symm_apply_apply g]
  rfl

/-- The source of the component of `α : K × Δ¹ → O` at `k` is `α(k, 0)`. -/
theorem nsAlgebra_δ_one_natTransComponent (α : K ⊗ Δ[1] ⟶ O) (k : K _⦋0⦌) :
    O.δ 1 (natTransComponent α k) = (ι₀ ≫ α).app _ k := by
  rw [natTransComponent, SimplicialObject.δ, nsAlgebra_map_yonedaEquiv]
  change α.app _ ((lift (const k) (𝟙 Δ[1])).app _
    (stdSimplex.objEquiv.symm (SimplexCategory.δ 1))) = α.app _ ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ k)
  refine congrArg (fun t => α.app _ t) (Prod.ext ?_ ?_)
  · exact nsAlgebra_const_app_vertex (X := Δ[1]) k _
  · change stdSimplex.objEquiv.symm (SimplexCategory.δ 1) =
      (const (stdSimplex.obj₀Equiv.symm 0)).app _ k
    rw [nsAlgebra_const_app_vertex]
    exact stdSimplex.obj₀Equiv.injective rfl

/-- The target of the component of `α : K × Δ¹ → O` at `k` is `α(k, 1)`. -/
theorem nsAlgebra_δ_zero_natTransComponent (α : K ⊗ Δ[1] ⟶ O) (k : K _⦋0⦌) :
    O.δ 0 (natTransComponent α k) = (ι₁ ≫ α).app _ k := by
  rw [natTransComponent, SimplicialObject.δ, nsAlgebra_map_yonedaEquiv]
  change α.app _ ((lift (const k) (𝟙 Δ[1])).app _
    (stdSimplex.objEquiv.symm (SimplexCategory.δ 0))) = α.app _ ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ k)
  refine congrArg (fun t => α.app _ t) (Prod.ext ?_ ?_)
  · exact nsAlgebra_const_app_vertex (X := Δ[1]) k _
  · change stdSimplex.objEquiv.symm (SimplexCategory.δ 0) =
      (const (stdSimplex.obj₀Equiv.symm 1)).app _ k
    rw [nsAlgebra_const_app_vertex]
    exact stdSimplex.obj₀Equiv.injective rfl

/-- The endpoints of the edge named by a vertex of `Fun(Δ¹, X)` are its evaluations. -/
theorem nsAlgebra_edgeOfArrowVertex_vertex {X : SSet.{u}} (φ : ((ihom Δ[1]).obj X) _⦋0⦌)
    (k : Fin 2) : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op (edgeOfArrowVertex φ) =
      (evalAt X (stdSimplex.obj₀Equiv.symm k)).app _ φ := by
  rw [edgeOfArrowVertex, nsAlgebra_map_yonedaEquiv, uncurry_eq, evalAt]
  have hpt : (stdSimplex.isTerminalObj₀.from Δ[1]).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)) =
      stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)
  have h : (yonedaEquiv.symm φ).app _ ((stdSimplex.isTerminalObj₀.from Δ[1]).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))) = φ := by
    rw [hpt]
    change ((ihom Δ[1]).obj X).map (SimplexCategory.const _ _ 0).op φ = φ
    rw [Subsingleton.elim (SimplexCategory.const _ _ 0) (𝟙 _), op_id, Functor.map_id_apply]
  change ((ihom.ev Δ[1]).app X).app _ (stdSimplex.objEquiv.symm _, _) =
    ((ihom.ev Δ[1]).app X).app _ ((const (stdSimplex.obj₀Equiv.symm k)).app _ φ, φ)
  refine congrArg _ (Prod.ext ?_ h)
  rw [nsAlgebra_const_app_vertex]
  exact stdSimplex.obj₀Equiv.injective rfl

/-- The vertex of `Fun(Δ¹, X)` named by an edge of `X`. -/
def nsAlgebraArrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm e))

/-- `edgeOfArrowVertex` recovers the edge named by `nsAlgebraArrowVertex`. -/
theorem nsAlgebra_edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    edgeOfArrowVertex (nsAlgebraArrowVertex e) = e := by
  rw [edgeOfArrowVertex, nsAlgebraArrowVertex, Equiv.symm_apply_apply, uncurry_curry,
    lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem nsAlgebra_mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : R x) : x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  let A : X.Subcomplex := Subcomplex.ofSimplex x
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋0⦌), R t := by
    intro t ht
    obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff x t).1 ht
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    exact hx
  exact (le_sSup hA : A ≤ _) _ (Subcomplex.mem_ofSimplex_obj x)

/-- Every vertex of `Algtriv(O)_P` carries inert edges of `P_triv` to inert edges of `O`. -/
theorem trivialAlgebras_vertex (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u})
    (v : (relativeFunctorSpace (trivialGeneralizedOperadProj π) ρ) _⦋0⦌)
    (hv : v ∈ (trivialAlgebras π ρ).obj (op ⦋0⦌)) (e : (trivialGeneralizedOperad π) _⦋1⦌)
    (he : IsPlanarInertEdge (trivialGeneralizedOperadProj π) e) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) :=
  of_mem_largestWith hv e he

/-- The functor underlying the restriction of `v` along `g` is `g ≫ v`. -/
theorem nsAlgebra_toHom_precomp {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have h1 : (pullback.fst _ _ : relativeFunctorSpace f' q ⟶ (ihom A').obj C).app _
      ((relativeFunctorSpace.precomp g h q).app _ v) =
      ((pre g).app C).app _ ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ (ihom A).obj C).app _ v)
      := by
    change (relativeFunctorSpace.precomp g h q ≫ pullback.fst _ _).app _ v = _
    simp only [relativeFunctorSpace.precomp, pullback.map, pullback.lift_fst]
    rfl
  have hy (w : ((ihom A).obj C) _⦋0⦌) :
      yonedaEquiv.symm (((pre g).app C).app _ w) = yonedaEquiv.symm w ≫ (pre g).app C :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, h1, homOfVertex, homOfVertex, hy,
    uncurry_pre_app, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift]
  congr 1

/-- `τ*` is restriction along `τ_P`: the functor underlying `τ*(A) ∈ Algtriv(O)_P` is `A ∘ τ_P`. -/
theorem toHom_trivialAlgebraRestriction (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u})
    (hτ : ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj π) e →
      IsCocartesianEdge π ((trivialGeneralizedOperadι π).app _ e)) (v) :
    relativeFunctorSpace.toHom ((trivialAlgebraRestriction π ρ hτ).app (op ⦋0⦌) v).1 =
      trivialGeneralizedOperadι π ≫ relativeFunctorSpace.toHom v.1 :=
  nsAlgebra_toHom_precomp _ _ _ _

/-- `τ*(A)` carries each edge of `P_triv` whose image in `P` is inert to an inert edge of `O`,
because `A` is an algebra. Catches `τ*` defined on all of `Fun_{Δᵒᵖ}(P, O)`. -/
theorem trivialAlgebraRestriction_inert (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u})
    (hτ : ∀ e, IsPlanarInertEdge (trivialGeneralizedOperadProj π) e →
      IsCocartesianEdge π ((trivialGeneralizedOperadι π).app _ e))
    (v) (e : (trivialGeneralizedOperad π) _⦋1⦌)
    (he : IsPlanarInertEdge π ((trivialGeneralizedOperadι π).app _ e)) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom
      ((trivialAlgebraRestriction π ρ hτ).app (op ⦋0⦌) v).1).app _ e) := by
  rw [toHom_trivialAlgebraRestriction]
  exact of_mem_largestWith v.2 _ he

/-- A vertex of `Fun_S(A, C)` names a functor over `S`. -/
theorem nsAlgebra_toHom_comp {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Degenerate: if `P` has an object over `[1]` and `O` has none, `Algtriv(O)_P` has no objects
(an algebra sends the object of `P_triv` over `[1]` to an object of `O` over `[1]`). Catches
`Algtriv(O)_P` not lying over `Δᵒᵖ` (functors not required to commute with the projections). -/
theorem isEmpty_trivialAlgebras (π : M ⟶ deltaOpNerve.{u}) (ρ : O ⟶ deltaOpNerve.{u})
    (x : M _⦋0⦌) (hx : π.app _ x = deltaOpVertex 1)
    (hO : ∀ y : O _⦋0⦌, ρ.app _ y ≠ deltaOpVertex 1) :
    IsEmpty ((trivialAlgebras π ρ : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  let w : (uliftFunctor.obj (nerve SimplexCategory.InertOp) : SSet.{u}) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ ⟨op ⦋1⦌⟩)
  have hw : inertDeltaOpInclusion.app _ w = deltaOpVertex 1 :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have hsq : yonedaEquiv.symm x ≫ π = yonedaEquiv.symm w ≫ inertDeltaOpInclusion := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx, hw]
  let x' : (trivialGeneralizedOperad π) _⦋0⦌ := yonedaEquiv (pullback.lift _ _ hsq)
  have hx' : (trivialGeneralizedOperadProj π).app _ x' = deltaOpVertex 1 := by
    change yonedaEquiv (pullback.lift _ _ hsq ≫ pullback.snd _ _ ≫ inertDeltaOpInclusion) = _
    rw [pullback.lift_snd_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply, hw]
  exact hO ((relativeFunctorSpace.toHom v.1).app _ x')
    ((congrArg (fun φ => φ.app _ x') (nsAlgebra_toHom_comp v.1)).trans hx')

/-- The initial simplicial set `∅` has no simplices. -/
theorem nsAlgebra_isEmpty_initial (n : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj n) := by
  refine ⟨fun s => ?_⟩
  let c (b : Bool) : ⊥_ SSet.{u} ⟶ (Functor.const _).obj (ULift.{u} Bool) :=
    { app _ := ↾fun _ => ULift.up b
      naturality _ _ _ := rfl }
  have h : true = false := congrArg (fun g => (g.app n s).down) (initial.hom_ext (c true) (c false))
  exact Bool.noConfusion h

/-- A simplicial set without vertices has no simplices. -/
theorem nsAlgebra_isEmpty_obj {X : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj n) :=
  ⟨fun s => hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s)⟩

/-- The map to `∅` from a simplicial set without vertices. -/
def nsAlgebraToInitial {X : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) : X ⟶ ⊥_ SSet.{u} where
  app n := ↾fun s => (nsAlgebra_isEmpty_obj hX n).elim s
  naturality n _ _ := by ext s; exact (nsAlgebra_isEmpty_obj hX n).elim s

/-- Maps out of a simplicial set without vertices are equal. -/
theorem nsAlgebra_hom_ext_of_isEmpty {X Z : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) (a b : X ⟶ Z) :
    a = b := by
  ext n s
  exact (nsAlgebra_isEmpty_obj hX n).elim s

/-- Every edge of `O^act` lies over an active map of `Δᵒᵖ`. Catches `O^act` taken as all of `O`. -/
theorem planarActiveSubcategory_edge_active (q : O ⟶ deltaOpNerve.{u}) (e : O _⦋1⦌)
    (he : e ∈ (planarActiveSubcategory q).obj (op ⦋1⦌)) : IsPlanarActiveEdge q e :=
  of_mem_largestWith he

/-- The inert `ρ⁰ : [2] → [1]` of `Δᵒᵖ` is not in `(Δᵒᵖ)^act`. Catches `O^act` taken as all of
`O`, or as the inert edges. -/
theorem rho_not_mem_planarActiveSubcategory :
    deltaOpRho.{u} 2 0 ∉ (planarActiveSubcategory (𝟙 deltaOpNerve.{u})).obj (op ⦋1⦌) := by
  intro h
  have h' : SimplexCategory.IsActive
      (SimplexCategory.subinterval 0 1 (by omega) : ⦋1⦌ ⟶ ⦋2⦌) :=
    of_mem_largestWith h
  exact absurd h'.2 (by decide)

/-- An approximation factors through a fibration with `f'`-Cartesian (not coCartesian) lifts of
active morphisms. Catches the lifting condition with the wrong variance. -/
theorem IsPlanarApproximation.exists_cartesian {π : M ⟶ deltaOpNerve.{u}}
    {q : O ⟶ deltaOpNerve.{u}} {f : M ⟶ O} (h : IsPlanarApproximation π q f) :
    ∃ (M' : SSet.{u}) (π' : M' ⟶ deltaOpNerve.{u}) (f' : M' ⟶ O),
      IsGeneralizedOperadFibration π' q f' ∧ ∀ (c : M' _⦋0⦌) (a : O _⦋1⦌),
        O.δ 0 a = f'.app _ c → IsPlanarActiveEdge q a →
          ∃ e : M' _⦋1⦌, M'.δ 0 e = c ∧ f'.app _ e = a ∧ IsCartesianEdge f' e := by
  obtain ⟨M', π', g, f', -, -, -, h1, h2⟩ := h
  exact ⟨M', π', f', h1, h2⟩

/-- A weak approximation factors `f = f' ∘ g` with `f'` a categorical fibration. Catches dropping
the fibration condition on the second factor. -/
theorem IsPlanarWeakApproximation.exists_joyalFibration {π : M ⟶ deltaOpNerve.{u}}
    {q : O ⟶ deltaOpNerve.{u}} {f : M ⟶ O} (h : IsPlanarWeakApproximation π q f) :
    ∃ (M' : SSet.{u}) (g : M ⟶ M') (f' : M' ⟶ O), g ≫ f' = f ∧ joyalFibrations f' := by
  obtain ⟨M', π', g, f', hgf, -, -, h1, -⟩ := h
  exact ⟨M', g, f', hgf, h1.2⟩

/-- The Cartesian-lift clause of an approximation holds for `f' = 𝟙 O`: every active `α` is its
own lift, as every edge is `𝟙`-Cartesian. Catches a clause that no identity satisfies (for
instance lifts required to be degenerate). -/
theorem planarApproximation_cartesianLift_id (q : O ⟶ deltaOpNerve.{u}) :
    ∀ (c : O _⦋0⦌) (a : O _⦋1⦌), O.δ 0 a = (NatTrans.app (𝟙 O) _) c → IsPlanarActiveEdge q a →
      ∃ e : O _⦋1⦌, O.δ 0 e = c ∧ (NatTrans.app (𝟙 O) _) e = a ∧ IsCartesianEdge (𝟙 O) e :=
  fun _ a hc _ => ⟨a, hc, rfl, fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := sq.w.symm.trans (Category.comp_id _),
        fac_right := Category.comp_id _ }⟩⟩⟩

/-- Evaluation at a vertex is natural in the target. -/
theorem nsAlgebra_evalAt_comp {B E E' : SSet.{u}} (v : B _⦋0⦌) (p : E ⟶ E') :
    evalAt E v ≫ p = (ihom B).map p ≫ evalAt E' v := by
  simp only [evalAt, Category.assoc]
  rw [← ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluating a vertex `F` of `D^C` at `k` is `homOfVertex F` at `k`. -/
theorem nsAlgebra_evalAt_app {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (k : C _⦋0⦌) :
    (evalAt D k).app (op ⦋0⦌) F = (homOfVertex F).app (op ⦋0⦌) k := by
  have h : homOfVertex F = lift (𝟙 C) (const F) ≫ (ihom.ev C).app D := by
    rw [homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev C).app D).app _ ((const k).app _ F, F) =
    ((ihom.ev C).app D).app _ (k, (const F).app _ k)
  rw [nsAlgebra_const_app_vertex, nsAlgebra_const_app_vertex]

/-- Restriction along `g` is precomposition with `g`. -/
theorem nsAlgebra_homOfVertex_pre {K K' X : SSet.{u}} (g : K' ⟶ K) (w : ((ihom K).obj X) _⦋0⦌) :
    homOfVertex (((pre g).app X).app _ w) = g ≫ homOfVertex w := by
  have hy : yonedaEquiv.symm (((pre g).app X).app _ w) = yonedaEquiv.symm w ≫ (pre g).app X :=
    yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  rw [homOfVertex, homOfVertex, hy, uncurry_pre_app, ← Category.assoc, lift_whiskerRight,
    ← Category.assoc, comp_lift]
  congr 1

/-- The functor named by `diagramVertex p` is `p`. -/
theorem nsAlgebra_homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  rw [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- Degenerate: if the target of `α` is not `f(C)`, the factorisation category of `α` has no
objects (an object `(β, σ)` has `σ(2) = O.δ 0 α` and `σ(2) = f(β(1)) = f(C)`). Catches
slices with the wrong end fixed. -/
theorem isEmpty_planarApproximationFactorizations (q : O ⟶ deltaOpNerve.{u}) (f : M ⟶ O)
    (c : M _⦋0⦌) (α : O _⦋1⦌) (hα : O.δ 0 α ≠ f.app _ c) :
    IsEmpty ((planarApproximationFactorizations q f c α) _⦋0⦌) := by
  refine ⟨fun z => hα ?_⟩
  let t := pre (stdSimplex.δ (n := 1) 1) |>.app O
  let v := diagramVertex (yonedaEquiv.symm α)
  let g₁ := lift ((ihom Δ[1]).map f) (evalAt M (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : fiber t v ⟶ _ := lift (pullback.fst t (const v) ≫ (pre (stdSimplex.δ 0)).app O)
    (const c)
  let w := (pullback.fst g₁ g₂).app _ z.1
  let u := (pullback.snd g₁ g₂).app _ z.1
  let σ := (pullback.fst t (const v)).app _ u
  have hc : g₁.app _ w = g₂.app _ u :=
    congrArg (fun φ => φ.app _ z.1) (pullback.condition (f := g₁) (g := g₂))
  have hc1 : ((ihom Δ[1]).map f).app _ w = ((pre (stdSimplex.δ 0)).app O).app _ σ :=
    congrArg Prod.fst hc
  have hc2 : (evalAt M (stdSimplex.obj₀Equiv.symm 1)).app _ w = c :=
    (congrArg Prod.snd hc).trans (nsAlgebra_const_app_vertex _ _)
  have hσ : t.app _ σ = v :=
    (congrArg (fun φ => φ.app _ u) (pullback.condition (f := t) (g := const v))).trans
      (nsAlgebra_const_app_vertex _ _)
  have e1 : (evalAt O (stdSimplex.obj₀Equiv.symm 1)).app _ (((ihom Δ[1]).map f).app _ w) =
      f.app _ c := by
    rw [← hc2]
    exact (congrArg (fun φ => φ.app _ w) (nsAlgebra_evalAt_comp _ f)).symm
  have e2 : (evalAt O (stdSimplex.obj₀Equiv.symm 1)).app _ (t.app _ σ) = O.δ 0 α := by
    have hm := nsAlgebra_map_yonedaEquiv (SimplexCategory.δ (n := 0) 0) (yonedaEquiv.symm α)
    rw [Equiv.apply_symm_apply] at hm
    rw [hσ, nsAlgebra_evalAt_app, nsAlgebra_homOfVertex_diagramVertex, SimplicialObject.δ, hm]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)
  rw [← e1, hc1, ← e2, nsAlgebra_evalAt_app, nsAlgebra_evalAt_app, nsAlgebra_homOfVertex_pre,
    nsAlgebra_homOfVertex_pre]
  exact congrArg (fun k => (homOfVertex σ).app _ k) (stdSimplex.obj₀Equiv.injective rfl)

/-- A simplicial set with contractible realisation has a vertex (one without vertices
is `∅`, whose realisation is empty). -/
theorem nsAlgebra_nonempty_vertex_of_contractible (X : SSet.{u})
    [ContractibleSpace (toTop.obj X)] : Nonempty (X _⦋0⦌) := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  obtain ⟨x⟩ : Nonempty (toTop.obj X) := inferInstance
  have hI : IsInitial (toTop.obj (⊥_ SSet.{u})) := IsInitial.isInitialObj toTop _ initialIsInitial
  exact PEmpty.elim (hI.to (TopCat.of PEmpty) (toTop.map (nsAlgebraToInitial hX) x))

/-- The factorisation categories of a weak approximation have objects: a contractible
realisation is nonempty. Catches dropping the weak contractibility condition. -/
theorem IsPlanarWeakApproximation.nonempty_factorizations {π : M ⟶ deltaOpNerve.{u}}
    {q : O ⟶ deltaOpNerve.{u}} {f : M ⟶ O} (h : IsPlanarWeakApproximation π q f) :
    ∃ (M' : SSet.{u}) (π' : M' ⟶ deltaOpNerve.{u}) (g : M ⟶ M') (f' : M' ⟶ O), g ≫ f' = f ∧
      IsGeneralizedOperadFibration π' q f' ∧ ∀ (c : M' _⦋0⦌) (α : O _⦋1⦌),
        O.δ 0 α = f'.app _ c → Nonempty ((planarApproximationFactorizations q f' c α) _⦋0⦌) := by
  obtain ⟨M', π', g, f', hgf, -, -, hf', hc⟩ := h
  refine ⟨M', π', g, f', hgf, hf', fun c α hα => ?_⟩
  have := hc c α hα
  exact nsAlgebra_nonempty_vertex_of_contractible _

/-- Every object `Y → X` of `P^M_{X,n}` has `Y` over `[n]`. -/
theorem activeInto_source (π : M ⟶ deltaOpNerve.{u}) (x : M _⦋0⦌) (n : ℕ)
    (z : (activeInto π x n) _⦋0⦌) :
    π.app _ (M.δ 1 (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z.1))) = deltaOpVertex n := by
  have hE : π.app _ (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z.1)) = activeDeltaOpEdge n := by
    have h := of_mem_largestWith z.2
    exact h
  rw [SimplicialObject.δ, NatTrans.naturality_apply, hE]
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- Every object `Y → X` of `P^M_{X,n}` is an active edge of `M`. Catches a non-active
(e.g. constant) map `[1] → [n]` in place of `{0, n}`. -/
theorem activeInto_active (π : M ⟶ deltaOpNerve.{u}) (x : M _⦋0⦌) (n : ℕ)
    (z : (activeInto π x n) _⦋0⦌) :
    IsPlanarActiveEdge π (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z.1)) := by
  have hE : π.app _ (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z.1)) = activeDeltaOpEdge n := by
    have h := of_mem_largestWith z.2
    exact h
  rw [IsPlanarActiveEdge, hE]
  exact ⟨rfl, rfl⟩

/-- Degenerate: `P^M_{X,n}` is empty unless `X` lies over `[1]`. Catches an arrow `[n] → [m]`
with target other than `[1]`. -/
theorem isEmpty_activeInto (π : M ⟶ deltaOpNerve.{u}) (x : M _⦋0⦌) (n : ℕ)
    (hx : π.app _ x ≠ deltaOpVertex 1) : IsEmpty ((activeInto π x n) _⦋0⦌) := by
  refine ⟨fun z => hx ?_⟩
  have hE : π.app _ (edgeOfArrowVertex ((pullback.snd (trivialGeneralizedOperadι π) _ ≫
      pullback.fst _ _).app _ z.1)) = activeDeltaOpEdge n := by
    have h := of_mem_largestWith z.2
    exact h
  have hev : (evalAt (K := Δ[1]) M (stdSimplex.obj₀Equiv.symm 1)).app _
      ((pullback.snd (trivialGeneralizedOperadι π) _ ≫ pullback.fst _ _).app _ z.1) = x := by
    have h := congrArg (fun φ => φ.app _ ((pullback.snd (trivialGeneralizedOperadι π) _).app _
      z.1)) (pullback.condition (f := evalAt (K := Δ[1]) M (stdSimplex.obj₀Equiv.symm 1))
        (g := const (X := Δ[0]) x))
    exact h.trans (nsAlgebra_const_app_vertex _ _)
  rw [← hev, ← nsAlgebra_edgeOfArrowVertex_vertex, NatTrans.naturality_apply, hE]
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- `P^n_{M,X}(F)` is the apex of a colimit cocone in `V_{[1]}`. Catches an arbitrary cocone. -/
theorem IsActiveColimit.isColimit {π : M ⟶ deltaOpNerve.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {F : trivialGeneralizedOperad π ⟶ V} {x : M _⦋0⦌} {n : ℕ} {v : (fiber q (deltaOpVertex 1)) _⦋0⦌}
    (h : IsActiveColimit π q F x n v) :
    ∃ (g : activeInto π x n ⟶ fiber q (deltaOpVertex 1)) (c : (coconeSpace g) _⦋0⦌),
      IsColimitCocone c ∧ coconeApex c = v := by
  obtain ⟨g, -, c, -, -, -, -, hc, hv⟩ := h
  exact ⟨g, c, hc, hv⟩

/-- The transformation `h̄` defining `P^n_{M,X}(F)` lies over the active `[n] → [1]` and is
`q`-coCartesian. -/
theorem IsActiveColimit.cocartesian {π : M ⟶ deltaOpNerve.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {F : trivialGeneralizedOperad π ⟶ V} {x : M _⦋0⦌} {n : ℕ} {v : (fiber q (deltaOpVertex 1)) _⦋0⦌}
    (h : IsActiveColimit π q F x n v) :
    ∃ H : activeInto π x n ⊗ Δ[1] ⟶ V, H ≫ q = snd _ _ ≫ yonedaEquiv.symm (activeDeltaOpEdge n) ∧
      ∀ z, IsCocartesianEdge q (natTransComponent H z) := by
  obtain ⟨-, H, -, -, -, hH, hc, -⟩ := h
  exact ⟨H, hH, hc⟩

/-- Each value `g(z)` of the diagram whose colimit is `P^n_{M,X}(F)` is the target of a
`q`-coCartesian edge out of `F(z)` over the active `[n] → [1]`. Catches `h̄` running from `g` to
`F` (the other direction), or over another edge. -/
theorem IsActiveColimit.exists_cocartesianEdge {π : M ⟶ deltaOpNerve.{u}}
    {q : V ⟶ deltaOpNerve.{u}} {F : trivialGeneralizedOperad π ⟶ V} {x : M _⦋0⦌} {n : ℕ}
    {v : (fiber q (deltaOpVertex 1)) _⦋0⦌} (h : IsActiveColimit π q F x n v) :
    ∃ g : activeInto π x n ⟶ fiber q (deltaOpVertex 1), ∀ z : (activeInto π x n) _⦋0⦌,
      ∃ e : V _⦋1⦌, V.δ 1 e = F.app _ ((pullback.fst _ _ : _ ⟶ trivialGeneralizedOperad π).app _
        z.1) ∧ V.δ 0 e = (pullback.fst _ _ : fiber q _ ⟶ V).app _ (g.app _ z) ∧
        q.app _ e = activeDeltaOpEdge n ∧ IsCocartesianEdge q e := by
  obtain ⟨g, H, -, h0, h1, hq, hc, -, -⟩ := h
  refine ⟨g, fun z => ⟨natTransComponent H z, ?_, ?_, ?_, hc z⟩⟩
  · rw [nsAlgebra_δ_one_natTransComponent, h0]
    rfl
  · rw [nsAlgebra_δ_zero_natTransComponent, h1]
    rfl
  · rw [natTransComponent, ← yonedaEquiv_comp, Category.assoc, hq, lift_snd_assoc,
      Category.id_comp, Equiv.apply_symm_apply]

/-- Degenerate: if `F(z)` is not over `[n]` for some object `z` of `P^M_{X,n}`, no `v` is a
`P^n_{M,X}(F)` (the component of `h̄` at `z` starts at `F(z)` and lies over `[n] → [1]`).
Catches `h̄` not pinned to the active `[n] → [1]`. -/
theorem not_isActiveColimit_of_not_over {π : M ⟶ deltaOpNerve.{u}} {q : V ⟶ deltaOpNerve.{u}}
    {F : trivialGeneralizedOperad π ⟶ V} {x : M _⦋0⦌} {n : ℕ} (z : (activeInto π x n) _⦋0⦌)
    (hz : q.app _ (F.app _ ((pullback.fst _ _ : _ ⟶ trivialGeneralizedOperad π).app _ z.1)) ≠
      deltaOpVertex n) (v : (fiber q (deltaOpVertex 1)) _⦋0⦌) :
    ¬ IsActiveColimit π q F x n v := fun h => by
  obtain ⟨g, hg⟩ := h.exists_cocartesianEdge
  obtain ⟨e, he1, -, hq, -⟩ := hg z
  apply hz
  rw [← he1, SimplicialObject.δ, NatTrans.naturality_apply, hq]
  exact congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- Every morphism `i` of `M^{triv,act}_{/x}` lies over a map of `Δ` that is both active and
inert. Catches the (incorrect) colimit over `(M^act)_{/x}` (`M^act` in place of `M^{triv,act}`). -/
theorem trivialActiveSlice_active_inert (π : M ⟶ deltaOpNerve.{u})
    (x : (planarActiveSubcategory π : SSet.{u}) _⦋0⦌) (e : (trivialActiveSlice π x) _⦋1⦌) :
    SimplexCategory.IsActive (π.app _ ((pullback.fst _ _ ≫ pullback.fst _ _ ≫
        (planarActiveSubcategory π).ι).app _ e)).down.hom.unop ∧
      SimplexCategory.inert (π.app _ ((pullback.fst _ _ ≫ pullback.fst _ _ ≫
        (planarActiveSubcategory π).ι).app _ e)).down.hom.unop := by
  let w := (pullback.fst _ _ : trivialActiveSlice π x ⟶ _).app _ e
  let a := (pullback.fst (planarActiveSubcategory π).ι (trivialGeneralizedOperadι π)).app _ w
  let b := (pullback.snd (planarActiveSubcategory π).ι (trivialGeneralizedOperadι π)).app _ w
  have hc : (planarActiveSubcategory π).ι.app _ a = (trivialGeneralizedOperadι π).app _ b :=
    congrArg (fun φ => φ.app _ w) (pullback.condition (f := (planarActiveSubcategory π).ι)
      (g := trivialGeneralizedOperadι π))
  have hπ : π.app _ ((trivialGeneralizedOperadι π).app _ b) =
      inertDeltaOpInclusion.app _ ((pullback.snd π inertDeltaOpInclusion).app _ b) :=
    congrArg (fun φ => φ.app _ b) (pullback.condition (f := π) (g := inertDeltaOpInclusion))
  have hact : IsPlanarActiveEdge π ((planarActiveSubcategory π).ι.app _ a) := of_mem_largestWith a.2
  change SimplexCategory.IsActive (π.app _ ((planarActiveSubcategory π).ι.app _ a)).down.hom.unop ∧
    SimplexCategory.inert (π.app _ ((planarActiveSubcategory π).ι.app _ a)).down.hom.unop
  refine ⟨hact, ?_⟩
  rw [hc, hπ]
  exact ((pullback.snd π inertDeltaOpInclusion).app _ b).down.hom.2

/-- Hence every morphism of `M^{triv,act}_{/x}` lies over an identity `[n] → [n]` of `Δᵒᵖ`. -/
theorem trivialActiveSlice_len_eq (π : M ⟶ deltaOpNerve.{u})
    (x : (planarActiveSubcategory π : SSet.{u}) _⦋0⦌) (e : (trivialActiveSlice π x) _⦋1⦌) :
    (π.app _ ((pullback.fst _ _ ≫ pullback.fst _ _ ≫
        (planarActiveSubcategory π).ι).app _ e)).down.left.unop.len =
      (π.app _ ((pullback.fst _ _ ≫ pullback.fst _ _ ≫
        (planarActiveSubcategory π).ι).app _ e)).down.right.unop.len := by
  obtain ⟨⟨h0, hl⟩, k, hk⟩ := trivialActiveSlice_active_inert π x e
  have k0 := hk 0
  have kl := hk (Fin.last _)
  rw [h0] at k0
  rw [hl] at kl
  simp only [Fin.val_zero, Fin.val_last] at k0 kl
  omega

/-- Non-vacuity: the identity of `x` is an object of `M^{triv,act}_{/x}` (its degenerate edge is
active, and it lies over an identity, which is inert). Catches a slice over `x` that omits the
identity (for instance one built on the non-identity active maps only). -/
theorem exists_trivialActiveSlice_vertex (π : M ⟶ deltaOpNerve.{u})
    (x : (planarActiveSubcategory π : SSet.{u}) _⦋0⦌) :
    ∃ w : (trivialActiveSlice π x) _⦋0⦌, (pullback.fst _ _ ≫ pullback.fst _ _ ≫
      (planarActiveSubcategory π).ι).app _ w = x.1 := by
  let A := (planarActiveSubcategory π : SSet.{u})
  let t : (uliftFunctor.obj (nerve SimplexCategory.InertOp) : SSet.{u}) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ ⟨(π.app _ x.1).down.obj 0⟩)
  have ht : inertDeltaOpInclusion.app _ t = π.app _ x.1 :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have h1 : yonedaEquiv.symm x.1 ≫ π = yonedaEquiv.symm t ≫ inertDeltaOpInclusion := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ht]
  let xt : (trivialGeneralizedOperad π) _⦋0⦌ := yonedaEquiv (pullback.lift _ _ h1)
  have hxt : (trivialGeneralizedOperadι π).app _ xt = x.1 := by
    change yonedaEquiv (pullback.lift _ _ h1 ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have h2 : yonedaEquiv.symm x ≫ (planarActiveSubcategory π).ι =
      yonedaEquiv.symm xt ≫ trivialGeneralizedOperadι π := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxt]
    rfl
  let a : (pullback (planarActiveSubcategory π).ι (trivialGeneralizedOperadι π)) _⦋0⦌ :=
    yonedaEquiv (pullback.lift _ _ h2)
  have ha : (pullback.fst (planarActiveSubcategory π).ι (trivialGeneralizedOperadι π)).app _ a =
      x := by
    change yonedaEquiv (pullback.lift _ _ h2 ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  let φ := nsAlgebraArrowVertex (A.σ 0 x)
  have hev (k : Fin 2) : (evalAt (K := Δ[1]) A (stdSimplex.obj₀Equiv.symm k)).app _ φ = x := by
    rw [← nsAlgebra_edgeOfArrowVertex_vertex, nsAlgebra_edgeOfArrowVertex_arrowVertex,
      SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.σ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  have h3 : yonedaEquiv.symm φ ≫ evalAt (K := Δ[1]) A (stdSimplex.obj₀Equiv.symm 1) =
      yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) ≫ const x := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hev,
      nsAlgebra_const_app_vertex]
  let b : (pullback (evalAt (K := Δ[1]) A (stdSimplex.obj₀Equiv.symm 1))
      (const (X := Δ[0]) x)) _⦋0⦌ := yonedaEquiv (pullback.lift _ _ h3)
  have h4 : yonedaEquiv.symm a ≫ pullback.fst (planarActiveSubcategory π).ι
      (trivialGeneralizedOperadι π) = yonedaEquiv.symm b ≫ (pullback.fst (evalAt (K := Δ[1]) A
        (stdSimplex.obj₀Equiv.symm 1)) (const (X := Δ[0]) x) ≫
          evalAt (K := Δ[1]) A (stdSimplex.obj₀Equiv.symm 0)) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ha]
    change x = yonedaEquiv (pullback.lift _ _ h3 ≫ pullback.fst _ _ ≫ evalAt _ _)
    rw [pullback.lift_fst_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply, hev]
  refine ⟨yonedaEquiv (pullback.lift _ _ h4), ?_⟩
  change yonedaEquiv (pullback.lift _ _ h4 ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ Subcomplex.ι _)
    = _
  rw [pullback.lift_fst_assoc, ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp,
    Equiv.apply_symm_apply, ha]
  rfl

/-- An active `f : [0] → [n]` of `Δ` has `n = 0`. -/
theorem len_eq_zero_of_isActive {a b : SimplexCategory} (f : a ⟶ b)
    (hf : SimplexCategory.IsActive f) (ha : a.len = 0) : b.len = 0 := by
  obtain ⟨h0, hl⟩ := hf
  have hlast : (Fin.last a.len) = 0 := Fin.ext (by simp only [Fin.val_last, Fin.val_zero, ha])
  rw [hlast, h0] at hl
  simpa only [Fin.val_last, Fin.val_zero] using (congrArg Fin.val hl).symm

/-- The arrow of every object of `Env(O)` is active; in particular an object over `[0]` comes
from an object of `O` over `[0]` (active maps `[n] → [0]` of `Δᵒᵖ` have `n = 0`). Catches
`Env(O)` built on all arrows of `Δᵒᵖ`. -/
theorem planarEnvelope_active (q : O ⟶ deltaOpNerve.{u})
    (z : (pullback q ((Subcomplex.largestWith ((ihom Δ[1]).obj deltaOpNerve.{u}) 0 fun v =>
      IsPlanarActiveEdge (𝟙 _) (edgeOfArrowVertex v)).ι ≫
        evalAt (K := Δ[1]) deltaOpNerve.{u} (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌) :
    IsPlanarActiveEdge (𝟙 _)
      (edgeOfArrowVertex ((pullback.snd _ _ : _ ⟶ (_ : SSet.{u})).app _ z).1) := by
  have h := of_mem_largestWith ((pullback.snd _ _ : _ ⟶ (_ : SSet.{u})).app _ z).2
  exact h

/-- Active maps into `[0]` of `Δᵒᵖ`: the arrow of an object of `Env(O)` with target `[0]` has
source `[0]`. -/
theorem planarEnvelope_nullary (q : O ⟶ deltaOpNerve.{u})
    (z : (pullback q ((Subcomplex.largestWith ((ihom Δ[1]).obj deltaOpNerve.{u}) 0 fun v =>
      IsPlanarActiveEdge (𝟙 _) (edgeOfArrowVertex v)).ι ≫
        evalAt (K := Δ[1]) deltaOpNerve.{u} (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌)
    (h0 : (edgeOfArrowVertex
      ((pullback.snd _ _ : _ ⟶ (_ : SSet.{u})).app _ z).1).down.right.unop.len = 0) :
    (edgeOfArrowVertex ((pullback.snd _ _ : _ ⟶ (_ : SSet.{u})).app _ z).1).down.left.unop.len
      = 0 :=
  len_eq_zero_of_isActive _ (planarEnvelope_active q z) h0

/-- Non-vacuity: an object `x` of `O` over `[n]`, paired with the active `[n] → [1]`, is an
object of `Env(O)` over `[1]`. Catches `Env(O)` built on the inert arrows of `Δᵒᵖ`, or with the
structure map reading the source of the arrow. -/
theorem exists_planarEnvelope_eq_one (q : O ⟶ deltaOpNerve.{u}) (n : ℕ) (x : O _⦋0⦌)
    (hx : q.app _ x = deltaOpVertex n) :
    ∃ z, (planarEnvelope q).app (op ⦋0⦌) z = deltaOpVertex 1 := by
  let R := fun v : ((ihom Δ[1]).obj deltaOpNerve.{u}) _⦋0⦌ =>
    IsPlanarActiveEdge (𝟙 _) (edgeOfArrowVertex v)
  have hmem : nsAlgebraArrowVertex (activeDeltaOpEdge.{u} n) ∈
      (Subcomplex.largestWith _ 0 R).obj (op ⦋0⦌) := by
    refine nsAlgebra_mem_largestWith_zero ?_
    change SimplexCategory.IsActive (edgeOfArrowVertex (O := deltaOpNerve.{u})
      (nsAlgebraArrowVertex (activeDeltaOpEdge.{u} n))).down.hom.unop
    rw [nsAlgebra_edgeOfArrowVertex_arrowVertex]
    exact ⟨rfl, rfl⟩
  let a : (Subcomplex.largestWith _ 0 R : SSet.{u}) _⦋0⦌ := ⟨_, hmem⟩
  have hev (k : Fin 2) : (evalAt (K := Δ[1]) deltaOpNerve.{u} (stdSimplex.obj₀Equiv.symm k)).app _
      a.1 = deltaOpNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op (activeDeltaOpEdge n) := by
    rw [← nsAlgebra_edgeOfArrowVertex_vertex, nsAlgebra_edgeOfArrowVertex_arrowVertex]
  have hsq : yonedaEquiv.symm x ≫ q = yonedaEquiv.symm a ≫ (Subcomplex.largestWith _ 0 R).ι ≫
      evalAt (K := Δ[1]) deltaOpNerve.{u} (stdSimplex.obj₀Equiv.symm 0) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]
    exact (congrArg ULift.up (ComposableArrows.ext₀ rfl)).trans (hev 0).symm
  refine ⟨yonedaEquiv (pullback.lift _ _ hsq), ?_⟩
  change yonedaEquiv (pullback.lift _ _ hsq ≫ pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalAt _ _) = _
  rw [pullback.lift_snd_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (hev 1).trans (congrArg ULift.up (ComposableArrows.ext₀ rfl))

/-- `c([n]) = ⟨n⟩` (the cuts of `[n]`, not its `n + 1` vertices). -/
theorem cutToFinPointed_vertex (n : ℕ) :
    cutToFinPointed.{u}.app _ (deltaOpVertex n) = finStarVertex n :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The fibre of `c^*O` over `[n]` consists of objects of `O` over `⟨n⟩`. -/
theorem symmetricOperadPullback_fibre (p : O ⟶ finPointedNerve.{u}) (n : ℕ)
    (z : (pullback p cutToFinPointed.{u}) _⦋0⦌)
    (hz : (symmetricOperadPullback p).app _ z = deltaOpVertex n) :
    p.app _ ((pullback.fst p cutToFinPointed).app _ z) = finStarVertex n := by
  have h : p.app _ ((pullback.fst p cutToFinPointed).app _ z) =
      cutToFinPointed.app _ ((pullback.snd p cutToFinPointed).app _ z) :=
    congrArg (fun φ => φ.app _ z) (pullback.condition (f := p) (g := cutToFinPointed.{u}))
  rw [h]
  change cutToFinPointed.app _ ((symmetricOperadPullback p).app _ z) = _
  rw [hz, cutToFinPointed_vertex]

/-- Degenerate: pulling back the commutative operad `Fin∗` itself gives `Δᵒᵖ`. Catches `c^*O`
formed as a product (or any construction not a pullback along `c`). -/
theorem symmetricOperadPullback_id_isIso :
    IsIso (symmetricOperadPullback (𝟙 finPointedNerve.{u})) := by
  unfold symmetricOperadPullback
  infer_instance

/-- Degenerate: a `V` with no objects is not compatible with `∅`-indexed colimits (`V` has no
initial object). Catches dropping condition (1). -/
theorem not_isPlanarCompatibleWithColimitsOfShape_initial (q : V ⟶ deltaOpNerve.{u})
    [IsEmpty (V _⦋0⦌)] : ¬ IsPlanarCompatibleWithColimitsOfShape q (⊥_ SSet.{u}) := fun h =>
  (h.1 (initial.to _)).elim fun c _ =>
    isEmptyElim ((pullback.fst _ _ : fiber q _ ⟶ V).app _ (coconeApex c))

/-- Degenerate: a `V` with no objects, indexed by a `K` with a vertex, is compatible. -/
theorem isPlanarCompatibleWithColimitsOfShape_of_isEmpty (q : V ⟶ deltaOpNerve.{u})
    [IsEmpty (V _⦋0⦌)] (k : K _⦋0⦌) : IsPlanarCompatibleWithColimitsOfShape q K :=
  ⟨fun d => isEmptyElim ((pullback.fst _ _ : fiber q _ ⟶ V).app _ (d.app _ k)),
    fun _ _ _ _ _ _ _ _ d _ _ =>
      isEmptyElim ((pullback.fst _ _ : fiber q _ ⟶ V).app _ (d.app _ k))⟩

/-- A presentably monoidal `V` is compatible with all small colimits. Catches `MonPr∞` without
the compatibility condition. -/
theorem IsPresentablyMonoidal.compatible {q : V ⟶ deltaOpNerve.{u}}
    (h : IsPresentablyMonoidal.{w} q) (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) :
    IsPlanarCompatibleWithColimitsOfShape q K :=
  h.2.2.2 K hK

/-- A presentably monoidal `V` is a coCartesian fibration over `Δᵒᵖ` with presentable `V_{[1]}`. -/
theorem IsPresentablyMonoidal.presentable {q : V ⟶ deltaOpNerve.{u}}
    (h : IsPresentablyMonoidal.{w} q) :
    IsCocartesianFibration q ∧ IsPresentable.{w} (fiber q (deltaOpVertex 1)) :=
  ⟨h.2.1, h.2.2.1⟩

/-- Degenerate: a `V` with no objects is not presentably monoidal (`V` has no initial object, a
`∅`-indexed colimit). Catches `MonPr∞` without compatibility with small colimits. -/
theorem not_isPresentablyMonoidal_of_isEmpty (q : V ⟶ deltaOpNerve.{u}) [IsEmpty (V _⦋0⦌)] :
    ¬ IsPresentablyMonoidal.{w} q := fun h =>
  not_isPlanarCompatibleWithColimitsOfShape_initial q (h.2.2.2 _ fun n =>
    have : IsEmpty ((⊥_ SSet.{u}).obj n) := ⟨fun s =>
      ((initial.to ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app n s).2⟩
    ⟨PEmpty.{w + 1}, ⟨Equiv.equivPEmpty _⟩⟩)

/-- Non-vacuity of `MonPr∞` morphisms: the identity of `V` is presentably monoidal. Catches a
morphism condition that the identity fails (for instance `F₁` not required to commute with `F`). -/
theorem isPresentablyMonoidalFunctor_id (q : V ⟶ deltaOpNerve.{u}) :
    IsPresentablyMonoidalFunctor.{w} q q (𝟙 V) (𝟙 _) := by
  refine ⟨Category.id_comp _, fun e he => he, by rw [Category.id_comp, Category.comp_id],
    fun K _ d c hc => ⟨c, rfl, ?_, hc⟩⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

end SSet

namespace AliasAgreement.NonSymmetricAlgebra

/-- A functor from `M` to `N` over `Δᵒᵖ` (a vertex of `Fun_{Δᵒᵖ}(M, N)`) lies in
`SSet.planarOperadAlgebras` exactly when it is a morphism of generalized non-symmetric
∞-operads. -/
theorem planarOperadAlgebras_agreement {M N : SSet.{u}} (π : M ⟶ SSet.deltaOpNerve.{u})
    (ρ : N ⟶ SSet.deltaOpNerve.{u}) (v : (SSet.relativeFunctorSpace π ρ) _⦋0⦌) :
    v ∈ (SSet.planarOperadAlgebras π ρ).obj (op ⦋0⦌) ↔
      SSet.IsGeneralizedOperadMap π ρ (SSet.relativeFunctorSpace.toHom v) := by
  constructor
  · intro hv
    simp only [SSet.planarOperadAlgebras, SSet.edgePreservingFunctors,
      SSet.Subcomplex.largestWith] at hv
    obtain ⟨A, ⟨B, hB, rfl⟩, hs⟩ := by simpa using hv
    exact ⟨SSet.nsAlgebra_toHom_comp v, fun e he => (hB v hs e he).2⟩
  · rintro ⟨hc, hi⟩
    refine SSet.nsAlgebra_mem_largestWith_zero fun e he => ⟨?_, hi e he⟩
    have h : ρ.app _ ((SSet.relativeFunctorSpace.toHom v).app _ e) = π.app _ e :=
      congrArg (fun φ => φ.app _ e) hc
    rw [h]
    exact he.1

end AliasAgreement.NonSymmetricAlgebra

namespace SSet

open InfinityOperad.Aux

/-- On `Δᵒᵖ` itself (`q = 𝟙`): the edge `[2] → [1]` opposite to `{0, 2} : [1] → [2]` lies in
`O^act`, and the inert `ρ⁰ : [2] → [1]`, opposite to `{0, 1}`, does not. `{0, 2}` sends
`0 ↦ 0` and `1 ↦ 2`, keeping both ends (active); `{0, 1}` sends `1 ↦ 1 ≠ 2` (not active). A
subcategory read as all of `O`, as its inert edges, or as empty fails one of the two halves. -/
theorem planarActiveSubcategory_deltaOp_test :
    activeDeltaOpEdge.{u} 2 ∈ (planarActiveSubcategory (𝟙 deltaOpNerve.{u})).obj (op ⦋1⦌) ∧
      deltaOpRho.{u} 2 0 ∉ (planarActiveSubcategory (𝟙 deltaOpNerve.{u})).obj (op ⦋1⦌) := by
  have key : ∀ (a b : Fin 2) (h : a ≤ b), SimplexCategory.IsActive
      ((ComposableArrows.mk₁ (SimplexCategory.mkOfLe (n := 2) 0 (Fin.last 2)
        (Fin.zero_le _)).op).map (homOfLE h)).unop := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h (by decide)
    · rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      exact ⟨rfl, rfl⟩
  refine ⟨mem_largestWith_of_forall fun g => ?_, rho_not_mem_planarActiveSubcategory⟩
  exact key _ _ (g.toOrderHom.monotone (Fin.zero_le 1))

/-- Maps into a simplicial set with at most one simplex in each degree agree. -/
theorem nsAlgebra_hom_ext_of_subsingleton {A Q : SSet.{u}} (hQ : ∀ k, Subsingleton (Q.obj k))
    (f g : A ⟶ Q) : f = g := by
  ext k a
  exact Subsingleton.elim _ _

/-- Where simplices are unique, every mapping space is trivially fibred. -/
theorem nsAlgebra_trivialFibrations_homSpace {Q : SSet.{u}} (hQ : ∀ k, Subsingleton (Q.obj k))
    (v w : Q _⦋0⦌) : trivialFibrations (toUnit (homSpace Q v w)) := by
  intro A B i _
  have hext : ∀ (Z : SSet.{u}) (a b : Z ⟶ homSpace Q v w), a = b := fun Z a b => by
    apply pullback.hom_ext
    · exact uncurry_injective (nsAlgebra_hom_ext_of_subsingleton hQ _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let l : B ⟶ homSpace Q v w := pullback.lift (curry (const v : Δ[1] ⊗ B ⟶ Q))
    (stdSimplex.isTerminalObj₀.from B) (CartesianMonoidalCategory.hom_ext _ _
      (nsAlgebra_hom_ext_of_subsingleton hQ _ _) (nsAlgebra_hom_ext_of_subsingleton hQ _ _))
  exact ⟨fun {_ _} _ => ⟨⟨{ l := l, fac_left := hext _ _ _, fac_right := toUnit_unique _ _ }⟩⟩⟩

/-- `∅ × A` has no vertex. -/
theorem nsAlgebra_isEmpty_initial_tensor (A : SSet.{u}) : IsEmpty (((⊥_ SSet.{u}) ⊗ A) _⦋0⦌) :=
  ⟨fun s => (nsAlgebra_isEmpty_initial _).false ((fst _ _ : (⊥_ SSet.{u}) ⊗ A ⟶ _).app _ s)⟩

/-- Maps into `Y^∅` agree. -/
theorem nsAlgebra_hom_ext_ihom_initial {A Y : SSet.{u}} (f g : A ⟶ (ihom (⊥_ SSet.{u})).obj Y) :
    f = g :=
  uncurry_injective (nsAlgebra_hom_ext_of_isEmpty (nsAlgebra_isEmpty_initial_tensor A) _ _)

/-- Cocones under an empty diagram in a simplicial set with unique simplices are unique. -/
theorem nsAlgebra_subsingleton_coconeSpace {X : SSet.{u}} (hX : ∀ k, Subsingleton (X.obj k))
    (d : (⊥_ SSet.{u}) ⟶ X) (k : SimplexCategoryᵒᵖ) : Subsingleton ((coconeSpace d).obj k) := by
  refine ⟨fun s t => ?_⟩
  induction k using Opposite.rec with | op k => ?_
  rw [← yonedaEquiv.apply_symm_apply s, ← yonedaEquiv.apply_symm_apply t]
  congr 1
  apply pullback.hom_ext
  · exact nsAlgebra_hom_ext_ihom_initial _ _
  · exact nsAlgebra_hom_ext_of_subsingleton hX _ _

/-- The cocone with apex `x` under an empty diagram. -/
def nsAlgebraEmptyCocone {X : SSet.{u}} (d : (⊥_ SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    (coconeSpace d) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (curry (nsAlgebraToInitial (nsAlgebra_isEmpty_initial_tensor Δ[0]) ≫ initial.to _))
    (yonedaEquiv.symm x) (CartesianMonoidalCategory.hom_ext _ _
      (nsAlgebra_hom_ext_ihom_initial _ _) (nsAlgebra_hom_ext_ihom_initial _ _)))

/-- The apex of `nsAlgebraEmptyCocone d x` is `x`. -/
theorem nsAlgebraEmptyCocone_apex {X : SSet.{u}} (d : (⊥_ SSet.{u}) ⟶ X) (x : X _⦋0⦌) :
    coconeApex (nsAlgebraEmptyCocone d x) = x := by
  rw [coconeApex, nsAlgebraEmptyCocone, ← yonedaEquiv_comp, pullback.lift_snd,
    Equiv.apply_symm_apply]

/-- In a simplicial set with unique simplices, every cocone under an empty diagram is a
colimit. -/
theorem nsAlgebra_isColimitCocone_of_subsingleton {X : SSet.{u}}
    (hX : ∀ k, Subsingleton (X.obj k)) (d : (⊥_ SSet.{u}) ⟶ X) (c : (coconeSpace d) _⦋0⦌) :
    IsColimitCocone c :=
  fun w => nsAlgebra_trivialFibrations_homSpace (nsAlgebra_subsingleton_coconeSpace hX d) c w

/-- The vertex of the fibre of `q` over `w` named by a vertex `v` over `w`. -/
def nsAlgebraFiberVertex {C X : SSet.{u}} (q : C ⟶ X) (v : C _⦋0⦌) {w : X _⦋0⦌}
    (hv : q.app _ v = w) : (fiber q w) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (𝟙 _) (yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hv, Category.id_comp]
    conv_rhs => rw [← Category.id_comp (const w), yonedaEquiv_comp]
    exact (nsAlgebra_const_app_vertex w _).symm)))

/-- A composite `f ≫ g` of `Δ` onto its target makes `g` onto. -/
theorem nsAlgebra_surjective_of_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (h : Function.Surjective (f ≫ g).toOrderHom) : Function.Surjective g.toOrderHom := by
  rw [SimplexCategory.comp_toOrderHom] at h
  exact Function.Surjective.of_comp (f := ⇑g.toOrderHom) (g := ⇑f.toOrderHom) h

/-- The simplices of the sphere `Δ²/∂Δ²` in degree `n`: a surjection `[n] → [2]`, or
the base point `none`. -/
abbrev NsAlgebraSphereSimplex (n : SimplexCategory) : Type :=
  Option {σ : n ⟶ ⦋2⦌ // Function.Surjective σ.toOrderHom}

/-- Restriction of a simplex of the sphere along `f : [k] → [n]`: the composite when it
is still onto `[2]`, else the base point. -/
def nsAlgebraSphereMap {k n : SimplexCategory} (f : k ⟶ n) (x : NsAlgebraSphereSimplex n) :
    NsAlgebraSphereSimplex k :=
  Option.bind x fun σ =>
    if h : Function.Surjective (f ≫ σ.1).toOrderHom then some ⟨_, h⟩ else none

/-- Restriction along the identity does nothing. -/
theorem nsAlgebraSphereMap_id {n : SimplexCategory} (x : NsAlgebraSphereSimplex n) :
    nsAlgebraSphereMap (𝟙 n) x = x := by
  cases x with
  | none => rfl
  | some σ =>
    change (if h : Function.Surjective (𝟙 _ ≫ σ.1).toOrderHom then
      (some ⟨_, h⟩ : NsAlgebraSphereSimplex n) else none) = _
    rw [dif_pos (by rw [Category.id_comp]; exact σ.2)]
    simp

/-- Restriction along a composite is restriction twice. -/
theorem nsAlgebraSphereMap_comp {a b n : SimplexCategory} (g : a ⟶ b) (f : b ⟶ n)
    (x : NsAlgebraSphereSimplex n) :
    nsAlgebraSphereMap (g ≫ f) x = nsAlgebraSphereMap g (nsAlgebraSphereMap f x) := by
  cases x with
  | none => rfl
  | some σ =>
    change (if h : Function.Surjective ((g ≫ f) ≫ σ.1).toOrderHom then
      some ⟨_, h⟩ else none) = nsAlgebraSphereMap g (if h : Function.Surjective
        (f ≫ σ.1).toOrderHom then some ⟨_, h⟩ else none)
    by_cases h : Function.Surjective (f ≫ σ.1).toOrderHom
    · rw [dif_pos h]
      simp only [nsAlgebraSphereMap, Option.bind_some, Category.assoc]
    · rw [dif_neg h, dif_neg]
      · rfl
      intro h'
      rw [Category.assoc] at h'
      exact h (nsAlgebra_surjective_of_comp _ _ h')

/-- The sphere `Δ²/∂Δ²` as a functor on `Δᵒᵖ`. -/
def nsAlgebraSphere : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := NsAlgebraSphereSimplex n.unop
  map f := TypeCat.ofHom (nsAlgebraSphereMap f.unop)
  map_id n := by
    ext x a
    change nsAlgebraSphereMap (𝟙 _) x = some a ↔ x = some a
    rw [nsAlgebraSphereMap_id]
  map_comp f g := by
    ext x a
    change nsAlgebraSphereMap (g.unop ≫ f.unop) x = some a ↔
      nsAlgebraSphereMap g.unop (nsAlgebraSphereMap f.unop x) = some a
    rw [nsAlgebraSphereMap_comp]

/-- `[1]` has one simplex of the sphere, the base point. -/
theorem nsAlgebraSphere_subsingleton_one : Subsingleton (nsAlgebraSphere.obj (op ⦋1⦌)) := by
  refine ⟨fun a b => ?_⟩
  have : IsEmpty {σ : ⦋1⦌ ⟶ ⦋2⦌ // Function.Surjective σ.toOrderHom} := ⟨fun σ => by
    have := Fintype.card_le_of_surjective _ σ.2
    simp at this⟩
  cases a with
  | none => cases b with
    | none => rfl
    | some b => exact isEmptyElim b
  | some a => exact isEmptyElim a

/-- The sphere's category of elements, `N(∫ S²)`, a total space over `Δᵒᵖ` all of whose
edges are coCartesian. -/
abbrev nsAlgebraSphereTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve nsAlgebraSphere.Elements)

/-- The projection `N(∫ S²) → N(Δᵒᵖ)`. -/
abbrev nsAlgebraSphereProj : nsAlgebraSphereTotal ⟶ deltaOpNerve.{0} :=
  NatGammaTensor.elemProj nsAlgebraSphere

/-- Maps into `N(∫ S²)` over the constant `[1]` agree (the fibre over `[1]` is a point). -/
theorem nsAlgebraSphere_hom_ext_over_one {A : SSet.{0}} (f g : A ⟶ nsAlgebraSphereTotal)
    (hf : f ≫ nsAlgebraSphereProj = const (deltaOpVertex 1))
    (hg : g ≫ nsAlgebraSphereProj = const (deltaOpVertex 1)) : f = g := by
  ext l a
  have hπ := congrArg ULift.down (congrArg (fun φ => φ.app l a) (hf.trans hg.symm))
  have h1 : ((f.app l a).down.obj 0).1 = op ⦋1⦌ :=
    congrArg (fun φ => ((φ.app l a).down.obj 0 : SimplexCategoryᵒᵖ)) hf
  have h0 : ((f.app l a).down.obj 0).1 = ((g.app l a).down.obj 0).1 := Functor.congr_obj hπ 0
  apply ULift.ext
  refine NatGammaTensor.simplex_eq _ _ hπ (Functor.Elements.ext _ _ h0 ?_)
  have : Subsingleton (nsAlgebraSphere.obj ((g.app l a).down.obj 0).1) := by
    rw [← h0, h1]
    exact nsAlgebraSphere_subsingleton_one
  exact Subsingleton.elim _ _

/-- The fibre of `N(∫ S²)` over `[1]` has one simplex in each degree. -/
theorem nsAlgebraSphere_fiber_subsingleton (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((fiber nsAlgebraSphereProj (deltaOpVertex 1)).obj k) := by
  refine ⟨fun s t => ?_⟩
  induction k using Opposite.rec with | op k => ?_
  rw [← yonedaEquiv.apply_symm_apply s, ← yonedaEquiv.apply_symm_apply t]
  congr 1
  have hc : ∀ r : stdSimplex.obj k ⟶ fiber nsAlgebraSphereProj (deltaOpVertex 1),
      (r ≫ pullback.fst _ _) ≫ nsAlgebraSphereProj = const (deltaOpVertex 1) := fun r => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, comp_const]
  apply pullback.hom_ext
  · exact nsAlgebraSphere_hom_ext_over_one _ _ (hc _) (hc _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertex `([n], ∗)` of `N(∫ S²)`, at the base point. -/
abbrev nsAlgebraSphereBase (n : ℕ) : nsAlgebraSphereTotal _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ ⟨op ⦋n⦌, none⟩)

/-- The vertex `([n], ∗)` lies over `[n]`. -/
theorem nsAlgebraSphereBase_proj (n : ℕ) :
    nsAlgebraSphereProj.app _ (nsAlgebraSphereBase n) = deltaOpVertex n :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- `N(∫ S²) → N(Δᵒᵖ)`, the category of elements of the sphere `Δ²/∂Δ²`
(every edge coCartesian), is compatible with `∅`-indexed colimits. Its fibre over `[1]` is a
point, so the empty colimit exists and every `G` into `V_{[1]}` keeps it. With the target
`[m]`, as we read the print (not proved here): the edge `([1], ∗) → ([2], ∗)` over the active `σ₀ : [2] → [1]` makes
`G = const ∗` into the fibre over `[2]`, whose other vertex (the 2-cell) receives no edge from
`∗`; so `G` does not send the empty colimit to an initial object, and the clause with an arbitrary
target `[m]`, as we read it, does not hold for this object. The object is not monoidal (its fibre over `[2]` is not the
square of the fibre over `[1]`); it separates the two texts, not the paper's example `S`. -/
theorem planarCompatible_sphere_test :
    IsPlanarCompatibleWithColimitsOfShape nsAlgebraSphereProj (⊥_ SSet.{0}) := by
  have hX := nsAlgebraSphere_fiber_subsingleton
  refine ⟨fun d => ⟨nsAlgebraEmptyCocone d (nsAlgebraFiberVertex nsAlgebraSphereProj _
      (nsAlgebraSphereBase_proj 1)), nsAlgebra_isColimitCocone_of_subsingleton hX d _⟩,
    fun _ _ _ _ G _ _ _ d cc _ => ⟨nsAlgebraEmptyCocone (d ≫ G) (G.app _ (coconeApex cc)),
      nsAlgebraEmptyCocone_apex _ _, ?_, nsAlgebra_isColimitCocone_of_subsingleton hX _ _⟩⟩
  exact yonedaEquiv.symm.injective (nsAlgebra_hom_ext_ihom_initial _ _)

/-- The printed clause, with the target `[m]` of `G` left free (the reading that
`IsPlanarCompatibleWithColimitsOfShape` sets aside for the target `[1]`), fails as we read it for
`N(∫ S²) → N(Δᵒᵖ)` and `∅`-indexed colimits: take `n = 1`, `m = 2`, `φ` the active edge over
`σ₀ : [2] → [1]`, and `G` constant at `([2], ∗)`, the end of the coCartesian edge
`([1], ∗) → ([2], ∗)` over `φ`. The empty colimit of the point fibre over `[1]` goes to `([2], ∗)`,
which is not initial in the fibre over `[2]`: no edge of `∫ S²` leaves the base point for the
2-cell. With `planarCompatible_sphere_test`, the two texts part on this object; it is not
monoidal, so this says nothing of the source's own example. -/
theorem not_planarCompatible_printedTarget_sphere :
    ¬ ((∀ d : (⊥_ SSet.{0}) ⟶ fiber nsAlgebraSphereProj (deltaOpVertex 1),
        ∃ c : (coconeSpace d) _⦋0⦌, IsColimitCocone c) ∧
      ∀ (n : ℕ) (m : ℕ) (φ : deltaOpNerve.{0} _⦋1⦌) (i : Fin n)
        (c : Fin n → nsAlgebraSphereTotal _⦋0⦌)
        (G : fiber nsAlgebraSphereProj (deltaOpVertex 1) ⟶
          fiber nsAlgebraSphereProj (deltaOpVertex m)),
        deltaOpNerve.δ 1 φ = deltaOpVertex n → IsPlanarActiveEdge (𝟙 _) φ →
        (∃ (E H : fiber nsAlgebraSphereProj (deltaOpVertex 1) ⊗ Δ[1] ⟶ nsAlgebraSphereTotal)
          (P : Fin n → (fiber nsAlgebraSphereProj (deltaOpVertex 1) ⊗ Δ[1] ⟶
            nsAlgebraSphereTotal)),
          ι₀ ≫ H = ι₀ ≫ E ∧ ι₁ ≫ H = G ≫ pullback.fst _ _ ∧
          H ≫ nsAlgebraSphereProj = snd _ _ ≫ yonedaEquiv.symm φ ∧
          (∀ y, IsCocartesianEdge nsAlgebraSphereProj (natTransComponent H y)) ∧
          ∀ j, ι₀ ≫ P j = ι₀ ≫ E ∧
            ι₁ ≫ P j = (if j = i then pullback.fst _ _ else const (c j)) ∧ ∀ y,
              IsPlanarInertEdge nsAlgebraSphereProj (natTransComponent (P j) y) ∧
                nsAlgebraSphereProj.app _ (natTransComponent (P j) y) = deltaOpRho n j) →
        ∀ (d : (⊥_ SSet.{0}) ⟶ fiber nsAlgebraSphereProj (deltaOpVertex 1))
          (cc : (coconeSpace d) _⦋0⦌), IsColimitCocone cc → MapsToColimit G cc) := by
  rintro ⟨-, h2⟩
  let x1 : nsAlgebraSphere.Elements := ⟨op ⦋1⦌, none⟩
  let x2 : nsAlgebraSphere.Elements := ⟨op ⦋2⦌, none⟩
  let mV : x1 ⟶ x2 := ⟨(SimplexCategory.σ (n := 1) 0).op, rfl⟩
  let mR : x1 ⟶ x1 := ⟨(SimplexCategory.subinterval (n := 1) 0 1 (by omega)).op, rfl⟩
  let eV : nsAlgebraSphereTotal _⦋1⦌ := ULift.up (ComposableArrows.mk₁ mV)
  let eR : nsAlgebraSphereTotal _⦋1⦌ := ULift.up (ComposableArrows.mk₁ mR)
  let φ : deltaOpNerve.{0} _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ (SimplexCategory.σ (n := 1) 0).op)
  have hφ : nsAlgebraSphereProj.app _ eV = φ :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl rfl)
  have hρ : nsAlgebraSphereProj.app _ eR = deltaOpRho 1 0 :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl rfl)
  have hδφ : deltaOpNerve.δ 1 φ = deltaOpVertex 1 := congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have hact : IsPlanarActiveEdge (𝟙 _) φ := ⟨rfl, rfl⟩
  have hyφ : yonedaEquiv.symm eV ≫ nsAlgebraSphereProj = yonedaEquiv.symm φ := by
    rw [← hφ]
    exact yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  have hφ1 : (yonedaEquiv.symm φ).app _ (stdSimplex.obj₀Equiv.symm 1) = deltaOpVertex 2 :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  let H : fiber nsAlgebraSphereProj (deltaOpVertex 1) ⊗ Δ[1] ⟶ nsAlgebraSphereTotal :=
    snd _ _ ≫ yonedaEquiv.symm eV
  have hH : H ≫ nsAlgebraSphereProj = snd _ _ ≫ yonedaEquiv.symm φ := by
    simp only [H, Category.assoc, hyφ]
  have hG : (ι₁ ≫ H) ≫ nsAlgebraSphereProj =
      stdSimplex.isTerminalObj₀.from _ ≫ const (deltaOpVertex 2) := by
    rw [Category.assoc, hH, ι₁_snd_assoc, const_comp, hφ1, comp_const]
  have hy : ∀ {A : SSet.{0}} (e : nsAlgebraSphereTotal _⦋1⦌) (a : A _⦋0⦌),
      natTransComponent ((snd _ _ : A ⊗ Δ[1] ⟶ _) ≫ yonedaEquiv.symm e) a = e := by
    intro A e a
    rw [natTransComponent, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  let G : fiber nsAlgebraSphereProj (deltaOpVertex 1) ⟶
      fiber nsAlgebraSphereProj (deltaOpVertex 2) :=
    pullback.lift (ι₁ ≫ H) (stdSimplex.isTerminalObj₀.from _) hG
  let P : Fin 1 → (fiber nsAlgebraSphereProj (deltaOpVertex 1) ⊗ Δ[1] ⟶
      nsAlgebraSphereTotal) :=
    fun _ => snd _ _ ≫ yonedaEquiv.symm eR
  have hyρ : yonedaEquiv.symm eR ≫ nsAlgebraSphereProj =
      yonedaEquiv.symm (deltaOpRho 1 0) := by
    rw [← hρ]
    exact yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  have hR : ∀ k : Fin 2, (yonedaEquiv.symm (deltaOpRho.{0} 1 0)).app _
      (stdSimplex.obj₀Equiv.symm k) = deltaOpVertex 1 := fun k =>
    congrArg ULift.up (ComposableArrows.ext₀ (by fin_cases k <;> rfl))
  have hφ0 : (yonedaEquiv.symm φ).app _ (stdSimplex.obj₀Equiv.symm 0) = deltaOpVertex 1 :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have hfst : pullback.fst nsAlgebraSphereProj (const (X := Δ[0]) (deltaOpVertex.{0} 1)) ≫
      nsAlgebraSphereProj = const (deltaOpVertex 1) := by
    rw [pullback.condition, comp_const]
  have h0P : ι₀ ≫ P 0 = ι₀ ≫ H := nsAlgebraSphere_hom_ext_over_one _ _
    (by
      change (ι₀ ≫ snd _ _ ≫ yonedaEquiv.symm eR) ≫ nsAlgebraSphereProj = _
      rw [Category.assoc, Category.assoc, hyρ, ι₀_snd_assoc, const_comp, hR])
    (by rw [Category.assoc, hH, ι₀_snd_assoc, const_comp, hφ0])
  have h1P : ι₁ ≫ P 0 = pullback.fst _ _ := nsAlgebraSphere_hom_ext_over_one _ _
    (by
      change (ι₁ ≫ snd _ _ ≫ yonedaEquiv.symm eR) ≫ nsAlgebraSphereProj = _
      rw [Category.assoc, Category.assoc, hyρ, ι₁_snd_assoc, const_comp, hR]) hfst
  have hmain := h2 1 2 φ 0 (fun _ => nsAlgebraSphereBase 1) G hδφ hact
    ⟨H, H, P, rfl, (pullback.lift_fst _ _ _).symm, hH,
      fun y => by
        rw [hy]
        exact NatGammaTensor.isCocartesianEdge_elemProj (F := nsAlgebraSphere) _,
      fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        refine ⟨h0P, by rw [if_pos rfl]; exact h1P, fun y => ?_⟩
        change IsPlanarInertEdge _ (natTransComponent (snd _ _ ≫ yonedaEquiv.symm eR) y) ∧
          nsAlgebraSphereProj.app _ (natTransComponent (snd _ _ ≫ yonedaEquiv.symm eR) y) = _
        rw [hy, hρ]
        exact ⟨⟨⟨0, le_of_eq rfl, rfl⟩,
          NatGammaTensor.isCocartesianEdge_elemProj (F := nsAlgebraSphere) _⟩, rfl⟩⟩
  let d : (⊥_ SSet.{0}) ⟶ fiber nsAlgebraSphereProj (deltaOpVertex 1) := initial.to _
  let cc := nsAlgebraEmptyCocone d
    (nsAlgebraFiberVertex nsAlgebraSphereProj _ (nsAlgebraSphereBase_proj 1))
  obtain ⟨c', hapex, -, hc'⟩ := hmain d cc
    (nsAlgebra_isColimitCocone_of_subsingleton nsAlgebraSphere_fiber_subsingleton d cc)
  let t2 : nsAlgebraSphereTotal _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ ⟨op ⦋2⦌, some ⟨𝟙 _, fun a => ⟨a, rfl⟩⟩⟩)
  have ht2 : nsAlgebraSphereProj.app _ t2 = deltaOpVertex 2 :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  let w := nsAlgebraEmptyCocone (d ≫ G) (nsAlgebraFiberVertex nsAlgebraSphereProj t2 ht2)
  have sq : CommSq (Subcomplex.isInitialBot.to (homSpace _ c' w))
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := hc' w (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have hx := pullback.condition
    (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app (coconeSpace (d ≫ G)))
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app _))
    (g := lift (const (X := Δ[0]) c') (const w))
  let x : Δ[0] ⟶ pullback _ _ := sq.lift
  let E := x ≫ pullback.fst _ _
  have hE0 := x ≫= hx =≫ fst _ _
  have hE1 := x ≫= hx =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at hE0 hE1
  let π : coconeSpace (d ≫ G) ⟶ nsAlgebraSphereTotal := pullback.snd _ _ ≫ pullback.fst _ _
  let g : Δ[1] ⟶ nsAlgebraSphereTotal :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ E) ≫ (ihom.ev Δ[1]).app _ ≫ π
  have hv : ∀ (k : Fin 2) (z : coconeSpace (d ≫ G) _⦋0⦌),
      E ≫ lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫ (ihom.ev Δ[1]).app _ = const z →
      g.app _ (stdSimplex.obj₀Equiv.symm k) = π.app _ z := by
    intro k z hz
    have h1 : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) ≫
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ E) =
        E ≫ lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, comp_const,
          yonedaEquiv_symm_zero]
      · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id,
          ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
          Category.id_comp]
    have h2 : yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) ≫ g = const (π.app _ z) := by
      calc yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) ≫ g
          = (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) ≫
              lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ E)) ≫
                (ihom.ev Δ[1]).app _ ≫ π := by rw [Category.assoc]
        _ = (E ≫ lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _)) ≫
              (ihom.ev Δ[1]).app _ ≫ π := by rw [h1]
        _ = (E ≫ lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫
              (ihom.ev Δ[1]).app _) ≫ π := by simp only [Category.assoc]
        _ = const z ≫ π := by rw [hz]
        _ = const (π.app _ z) := const_comp _ _
    have h3 := congrArg yonedaEquiv h2
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
    rw [h3, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  have hg0 := hv 0 c' hE0
  have hg1 := hv 1 w hE1
  have hc'none : (π.app _ c').down.obj 0 = x2 := by
    have e1 : π.app _ c' = (ι₁ ≫ H).app _ (coconeApex cc) := by
      change (pullback.fst nsAlgebraSphereProj (const (X := Δ[0]) (deltaOpVertex.{0} 2))).app _
        (coconeApex c') = _
      rw [hapex]
      exact congrArg (fun f => f.app _ (coconeApex cc)) (pullback.lift_fst _ _ hG)
    rw [e1]
    rfl
  have hπw : π.app _ w = t2 := by
    change (pullback.fst nsAlgebraSphereProj (const (X := Δ[0]) (deltaOpVertex.{0} 2))).app _
      (coconeApex w) = _
    rw [nsAlgebraEmptyCocone_apex, nsAlgebraFiberVertex, ← yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply]
  have hk : ∀ k : Fin 2, g.app _ (stdSimplex.obj₀Equiv.symm k) =
      nsAlgebraSphereTotal.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op (yonedaEquiv g) :=
    fun k => (nsAlgebra_map_yonedaEquiv _ g).symm
  let s := (yonedaEquiv g).down
  have h0 : s.obj 0 = x2 :=
    (congrArg (fun v : nsAlgebraSphereTotal _⦋0⦌ => v.down.obj 0)
      ((hk 0).symm.trans hg0)).trans hc'none
  have h1 : s.obj 1 = t2.down.obj 0 :=
    congrArg (fun v : nsAlgebraSphereTotal _⦋0⦌ => v.down.obj 0)
      (((hk 1).symm.trans hg1).trans hπw)
  have key : ∀ a b : nsAlgebraSphere.Elements, a = x2 → b = t2.down.obj 0 → (a ⟶ b) →
      False := by
    rintro a b rfl rfl m
    have hm := m.2
    change (none : NsAlgebraSphereSimplex ⦋2⦌) = some _ at hm
    cases hm
  exact key _ _ h0 h1 (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

end SSet
