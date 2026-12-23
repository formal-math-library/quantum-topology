/-
The composition monoidal structure on endofunctors and its action.
-/
import Canon.Export.Higher.RelativeNerve
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Canon.Lemmas.InfinityCat.MonoidNerve

/-!
# Endofunctors under composition

For a simplicial set `C` the simplicial set `Fun(C, C)` is a strict monoid under composition,
and it acts strictly on `C` by evaluation.  So `[n] ↦ Fun(C, C)^n` and `[n] ↦ Fun(C, C)^n × C`
are functors on `Δᵒᵖ`; their relative nerves over `N(Δᵒᵖ)` are the monoidal infinity-category
`Fun(C, C)` and the infinity-category of its left action on `C`, the marked entry last.

A family `(U₁, …, Uₙ)` over `[n]` goes along `α : [m] → [n]` to the family whose `i`-th entry is
`U_{α (i - 1) + 1} ∘ ⋯ ∘ U_{α i}`, and a marked entry `x` goes to
`(U_{α m + 1} ∘ ⋯ ∘ Uₙ) x`.

## Main definitions

* `InfinityCat.compositionMonoidal C`: the map from the total space of the composition monoidal
  structure on `Fun(C, C)` to `N(Δᵒᵖ)`.
* `InfinityCat.evaluationAction C`: the map to that total space from the total space of the
  action on `C`.
* `InfinityCat.evaluationUnderlying C`: the map from the fibre of the action over `[0]` to `C`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-! ### The monoid of endofunctors in each degree -/

variable (C) in
/-- The simplices of degree `k` of the simplicial set `Fun(C, C)` of endofunctors of `C`, with
composition as multiplication. -/
def EndofunctorSimplex (k : SimplexCategoryᵒᵖ) : Type u :=
  ((ihom C).obj C).obj k

namespace EndofunctorSimplex

variable {k l : SimplexCategoryᵒᵖ}

/-- The map of `C` given by a simplex of endofunctors at an operator. -/
def app (f : EndofunctorSimplex C k) {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : C.obj l) :
    C.obj l :=
  Functor.HomObj.app f l θ x

@[ext]
theorem ext {f g : EndofunctorSimplex C k}
    (h : ∀ (l : SimplexCategoryᵒᵖ) (θ : k ⟶ l) (x : C.obj l), f.app θ x = g.app θ x) : f = g :=
  Functor.functorHom_ext fun l θ => ConcreteCategory.hom_ext _ _ fun x => h l θ x

/-- Simplices of endofunctors compose as functors do: `f * g` is `f ∘ g`. -/
instance instMonoid : Monoid (EndofunctorSimplex C k) where
  one := Functor.HomObj.id _
  mul f g := Functor.HomObj.comp g f
  mul_assoc _ _ _ := ext fun _ _ _ => rfl
  one_mul _ := ext fun _ _ _ => rfl
  mul_one _ := ext fun _ _ _ => rfl

@[simp]
theorem one_app (θ : k ⟶ l) (x : C.obj l) : (1 : EndofunctorSimplex C k).app θ x = x :=
  rfl

@[simp]
theorem mul_app (f g : EndofunctorSimplex C k) (θ : k ⟶ l) (x : C.obj l) :
    (f * g).app θ x = f.app θ (g.app θ x) :=
  rfl

/-- Restriction along an operator, as a homomorphism of monoids. -/
def restrict (θ : k ⟶ l) : EndofunctorSimplex C k →* EndofunctorSimplex C l where
  toFun f := ((ihom C).obj C).map θ f
  map_one' := ext fun _ _ _ => rfl
  map_mul' _ _ := ext fun _ _ _ => rfl

/-- The value of a simplex of endofunctors at a simplex of `C` of the same degree. -/
def eval (f : EndofunctorSimplex C k) (x : C.obj k) : C.obj k :=
  f.app (𝟙 k) x

/-- Evaluation commutes with the operators. -/
theorem map_eval (θ : k ⟶ l) (f : EndofunctorSimplex C k) (x : C.obj k) :
    C.map θ (f.eval x) = (restrict θ f).eval (C.map θ x) := by
  have h := ConcreteCategory.congr_hom (Functor.HomObj.naturality f θ (𝟙 k)) x
  refine h.symm.trans ?_
  change f.app (𝟙 k ≫ θ) (C.map θ x) = f.app (θ ≫ 𝟙 l) (C.map θ x)
  rw [Category.id_comp, Category.comp_id]

/-- A homomorphism commutes with ordered products over intervals. -/
theorem map_segProd (θ : k ⟶ l) {n : ℕ} (U : Fin n → EndofunctorSimplex C k) (a b : ℕ) :
    restrict θ (MonoidNerve.segProd U a b) =
      MonoidNerve.segProd (fun i => restrict θ (U i)) a b := by
  simp only [MonoidNerve.segProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply]
  split <;> simp

end EndofunctorSimplex

/-! ### The two diagrams on `Δᵒᵖ` -/

/-- The category `Δᵒᵖ` with its morphisms in the universe `u`, the index of the relative
nerves. -/
abbrev SmallDeltaOp : Type u := AsSmall.{u} (DeltaN.{u} 1)ᵒᵖ

namespace SmallDeltaOp

/-- The number `n` of an object `[n]`. -/
def len (X : SmallDeltaOp.{u}) : ℕ :=
  ((AsSmall.down.obj X).unop.shape 0).len

/-- The monotone map of vertices underlying a morphism, from the target to the source. -/
def vertexMap {X Y : SmallDeltaOp.{u}} (f : X ⟶ Y) : Fin (len Y + 1) →o Fin (len X + 1) :=
  ((AsSmall.down.map f).unop 0).toOrderHom

theorem vertexMap_id (X : SmallDeltaOp.{u}) : vertexMap (𝟙 X) = OrderHom.id :=
  rfl

theorem vertexMap_comp {X Y Z : SmallDeltaOp.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    vertexMap (f ≫ g) = (vertexMap f).comp (vertexMap g) :=
  rfl

/-- The nerve of `Δᵒᵖ` with its morphisms in the universe `u` maps to `N(Δᵒᵖ)` by
forgetting the lift. -/
def toNDelta : nerve SmallDeltaOp.{u} ⟶ NDelta.{u} 1 where
  app _ := ↾fun s => s ⋙ AsSmall.down
  naturality _ _ _ := rfl

end SmallDeltaOp

/-- Composition over the intervals of `φ` and evaluation of the entries after `φ` commute with
the operators. -/
theorem markedMap_natural {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) {m n : ℕ}
    (φ : Fin (m + 1) →o Fin (n + 1)) (U : Fin n → EndofunctorSimplex C k) (x : C.obj k) :
    ((MonoidNerve.barMap φ fun i => EndofunctorSimplex.restrict θ (U i)),
        (MonoidNerve.segProd (fun i => EndofunctorSimplex.restrict θ (U i))
          (φ (Fin.last m)) n).eval (C.map θ x)) =
      ((fun j => EndofunctorSimplex.restrict θ (MonoidNerve.barMap φ U j)),
        C.map θ ((MonoidNerve.segProd U (φ (Fin.last m)) n).eval x)) := by
  rw [EndofunctorSimplex.map_eval, EndofunctorSimplex.map_segProd]
  exact congrArg (·, _) (funext fun j => (EndofunctorSimplex.map_segProd θ U _ _).symm)

/-- The identity of `[n]` fixes a family and its marked entry. -/
theorem markedMap_id {k : SimplexCategoryᵒᵖ} {n : ℕ} (U : Fin n → EndofunctorSimplex C k)
    (x : C.obj k) :
    (MonoidNerve.barMap OrderHom.id U, (MonoidNerve.segProd U n n).eval x) = (U, x) := by
  rw [MonoidNerve.segProd_self, MonoidNerve.barMap_id]
  rfl

/-- Composition over intervals, with evaluation of the entries after them, is functorial. -/
theorem markedMap_comp {k : SimplexCategoryᵒᵖ} {a b c : ℕ} (φ : Fin (b + 1) →o Fin (c + 1))
    (ψ : Fin (a + 1) →o Fin (b + 1)) (U : Fin c → EndofunctorSimplex C k) (x : C.obj k) :
    (MonoidNerve.barMap (φ.comp ψ) U,
        (MonoidNerve.segProd U (φ (ψ (Fin.last a))) c).eval x) =
      (MonoidNerve.barMap ψ (MonoidNerve.barMap φ U),
        (MonoidNerve.segProd (MonoidNerve.barMap φ U) (ψ (Fin.last a)) b).eval
          ((MonoidNerve.segProd U (φ (Fin.last b)) c).eval x)) := by
  rw [MonoidNerve.barMap_comp,
    MonoidNerve.segProd_barMap φ U _ _ (Nat.le_of_lt_succ (ψ (Fin.last a)).isLt) le_rfl,
    ← MonoidNerve.segProd_mul U (b := ((φ (Fin.last b) : Fin (c + 1)) : ℕ))
      (Fin.le_def.1 (φ.monotone (Fin.le_last _))) (Nat.le_of_lt_succ (φ (Fin.last b)).isLt)]
  rfl

variable (C)

/-- The simplicial set `Fun(C, C)^n`: a simplex is a family of `n` simplices of endofunctors of
the same degree. -/
def endofunctorPower (n : ℕ) : SSet.{u} where
  obj k := Fin n → EndofunctorSimplex C k
  map θ := ↾fun U i => EndofunctorSimplex.restrict θ (U i)
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun U => ?_
    change (fun i => ((ihom C).obj C).map (𝟙 k) (U i)) = U
    exact funext fun i => ((ihom C).obj C).map_id_apply k (U i)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun U => ?_
    change (fun i => ((ihom C).obj C).map (θ ≫ θ') (U i)) = fun i =>
      ((ihom C).obj C).map θ' (((ihom C).obj C).map θ (U i))
    exact funext fun i => ((ihom C).obj C).map_comp_apply θ θ' (U i)

/-- The map `Fun(C, C)^n ⟶ Fun(C, C)^m` of a monotone map `[m] → [n]`: composition over the
intervals. -/
def endofunctorPowerMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    endofunctorPower C n ⟶ endofunctorPower C m where
  app _ := ↾(MonoidNerve.barMap φ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun U => funext fun _ =>
    (EndofunctorSimplex.map_segProd θ U _ _).symm

/-- The map `Fun(C, C)^n × C ⟶ Fun(C, C)^m × C` of a monotone map `φ : [m] → [n]`: composition
over the intervals, and the composite of the entries after `φ m` applied to the marked entry. -/
def endofunctorMarkedMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    endofunctorPower C n ⊗ C ⟶ endofunctorPower C m ⊗ C where
  app _ := ↾fun z =>
    (MonoidNerve.barMap φ z.1, (MonoidNerve.segProd z.1 (φ (Fin.last m)) n).eval z.2)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => markedMap_natural θ φ z.1 z.2

/-- The strict monoid of endofunctors as a functor on `Δᵒᵖ`: `[n] ↦ Fun(C, C)^n`. -/
def compositionDiagram : SmallDeltaOp.{u} ⥤ SSet.{u} where
  obj X := endofunctorPower C X.len
  map f := endofunctorPowerMap C (SmallDeltaOp.vertexMap f)
  map_id X := by
    ext k U
    exact MonoidNerve.barMap_id U
  map_comp f g := by
    ext k U
    exact MonoidNerve.barMap_comp (SmallDeltaOp.vertexMap g) (SmallDeltaOp.vertexMap f) U

/-- The strict action of endofunctors on `C` as a functor on `Δᵒᵖ`: `[n] ↦ Fun(C, C)^n × C`,
the marked entry last. -/
def evaluationDiagram : SmallDeltaOp.{u} ⥤ SSet.{u} where
  obj X := endofunctorPower C X.len ⊗ C
  map f := endofunctorMarkedMap C (SmallDeltaOp.vertexMap f)
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    markedMap_id z.1 z.2)
  map_comp f g := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    markedMap_comp (SmallDeltaOp.vertexMap f) (SmallDeltaOp.vertexMap g) z.1 z.2)

/-- Forgetting the marked entry. -/
def forgetMarked : evaluationDiagram C ⟶ compositionDiagram C where
  app _ := fst _ _
  naturality X Y f := by
    ext k z
    rfl

/-- The total space of the composition monoidal structure on `Fun(C, C)`: the nerve of `Δᵒᵖ`
relative to `[n] ↦ Fun(C, C)^n`. -/
noncomputable abbrev compositionTotal : SSet.{u} :=
  Export.relativeNerve (compositionDiagram C)

/-- The *composition monoidal structure* on the infinity-category `Fun(C, C)` of endofunctors of
`C`, as a map to `N(Δᵒᵖ)`: the relative nerve of `[n] ↦ Fun(C, C)^n` for the strict monoid
`Fun(C, C)`, in which the product of `f` and `g` is `f ∘ g`.

See more: lurie-ha p.656
Convention: monoidal infinity-categories are taken in the model over `N(Δᵒᵖ)`, and the one of a simplicial monoid is its relative nerve; `C` may be any simplicial set. -/
noncomputable def compositionMonoidal : compositionTotal C ⟶ NDelta.{u} 1 :=
  Export.relativeNerve.proj (compositionDiagram C) ≫ SmallDeltaOp.toNDelta

/-- The total space of the left action of `Fun(C, C)` on `C`: the nerve of `Δᵒᵖ` relative to
`[n] ↦ Fun(C, C)^n × C`. -/
noncomputable abbrev evaluationTotal : SSet.{u} :=
  Export.relativeNerve (evaluationDiagram C)

/-- The *left action of `Fun(C, C)` on `C` by evaluation*: the infinity-category left tensored
over the composition monoidal structure, given by the relative nerve of
`[n] ↦ Fun(C, C)^n × C` and the map that forgets the marked last entry.

See more: lurie-ha p.656 ; lurie-ha p.518
Convention: left-tensored infinity-categories are taken in the model over `N(Δᵒᵖ)`, the marked entry last; `C` may be any simplicial set. -/
noncomputable def evaluationAction : evaluationTotal C ⟶ compositionTotal C :=
  Monadicity.nerveMapNat (forgetMarked C)

/-- The action lies over `N(Δᵒᵖ)` by the projection of its relative nerve. -/
theorem evaluationAction_comp :
    evaluationAction C ≫ compositionMonoidal C =
      Export.relativeNerve.proj (evaluationDiagram C) ≫ SmallDeltaOp.toNDelta :=
  Monadicity.nerveMapNat_proj_assoc (forgetMarked C) SmallDeltaOp.toNDelta

variable {C}

/-- The marked entry of a simplex of the action at the last object of its chain. -/
noncomputable def markedEntry {k : SimplexCategoryᵒᵖ} (s : (evaluationTotal C).obj k) : C.obj k :=
  ((show Export.RelativeNerveSimplex (evaluationDiagram C) k.unop from s).family k.unop (𝟙 _)).2

/-- On the fibre over `[0]` every object of the chain is `[0]`. -/
theorem len_eq_zero_of_mem {k : SimplexCategoryᵒᵖ}
    (s : (tensoredUnderlying (compositionMonoidal C) (evaluationAction C) : SSet.{u}).obj k)
    (i : Fin (k.unop.len + 1)) :
    ((show Export.RelativeNerveSimplex (evaluationDiagram C) k.unop from s.1).chain.obj i).len
      = 0 := by
  obtain ⟨θ, hθ⟩ := s.2
  exact (congrArg (fun σ : ComposableArrows (DeltaN.{u} 1)ᵒᵖ k.unop.len =>
    ((σ.obj i).unop.shape 0).len) hθ).symm

variable (C)

/-- The map from the fibre of the action over `[0]` to `C`: the marked entry, at the last object
of a chain all of whose objects are `[0]`. -/
noncomputable def evaluationUnderlying :
    (tensoredUnderlying (compositionMonoidal C) (evaluationAction C) : SSet.{u}) ⟶ C where
  app _ := ↾fun s => markedEntry s.1
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun s => by
    let t : Export.RelativeNerveSimplex (evaluationDiagram C) k.unop := s.1
    have hb : ∀ {n : ℕ} (a : Fin (n + 1)) (U : Fin n → EndofunctorSimplex C (op l.unop))
        (x : C.obj (op l.unop)), n = 0 → (MonoidNerve.segProd U a n).eval x = x := by
      rintro n a U x rfl
      rw [Fin.eq_zero a]
      exact congrArg (EndofunctorSimplex.eval · x) (MonoidNerve.segProd_self U 0)
    refine Eq.trans ?_ (congrArg Prod.snd (t.compat k.unop l.unop θ.unop (𝟙 k.unop)))
    refine Eq.trans ?_ (hb _ _ _ (len_eq_zero_of_mem s _)).symm
    exact congrArg (fun θ' => (t.family l.unop θ').2)
      ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)

end InfinityCat
