import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Coherent
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.TheoryReading
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# The map of diagonals of the theory of a map of diagonals

The theory of a map `β` of classifying diagonals to the nerves of groupoids, read on the
diagonal, is `β` again.

## Main results

* `CobordismGeneral.theoryNerve_diagonalTheory`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace CobordismGeneral

open HigherCat NerveFamily

/-- Maps into a nerve with the same objects at vertices and the same morphisms at edges are
equal. -/
theorem hom_ext_of_valueHom {C : Type} [SmallCategory C] {X : SSet.{0}} {f g : X ⟶ nerve C}
    (h₀ : ∀ x, valueObj f x = valueObj g x)
    (h₁ : ∀ {x y : X _⦋0⦌} (e : Edge x y), HEq (valueHom f e) (valueHom g e)) : f = g := by
  refine CategoryTheory.nerve.hom_ext_of_edges (fun x => nerveEquiv.injective (h₀ x)) fun s => ?_
  obtain ⟨x, y, e, rfl⟩ := Edge.exists_of_simplex s
  have hl := (valueObj_src f e).trans ((h₀ x).trans (valueObj_src g e).symm)
  have hr := (valueObj_tgt f e).trans ((h₀ y).trans (valueObj_tgt g e).symm)
  refine ComposableArrows.ext₁ hl hr ((conj_eqToHom_iff_heq _ _ hl hr).2 ?_)
  exact (valueHom_heq f e).symm.trans ((h₁ e).trans (valueHom_heq g e))

/-- An identity, up to endpoints, cancels. -/
theorem inv_comp_heq {C : Type} [SmallCategory C] {a b c z : C} (f : a ⟶ b) [IsIso f]
    (t : a ⟶ c) (ha : a = z) (hb : b = z) (h : HEq f (𝟙 z)) : HEq (inv f ≫ t) t := by
  subst ha hb
  obtain rfl := eq_of_heq h
  simp

/-- The identity functor may be left out of a composite, up to endpoints. -/
theorem comp_eqToHom_comp_heq {C : Type} [SmallCategory C] (Q : C ⥤ C) (hQ : Q = 𝟭 C)
    {a b c : C} (u : a ⟶ b) (h : b = Q.obj b) (t : Q.obj b ⟶ c) :
    HEq (u ≫ eqToHom h ≫ t) (Q.map u ≫ t) := by
  subst hQ
  simp

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {P : SegalGamma ⥤ Cat.{0, 0}}
  (β : A ⋙ classifyingDiagonalFunctor n ⟶ P ⋙ nerveFunctor)

variable {K : SSet.{0}}

/-- At objects the family of `β` has the values of `β`. -/
theorem valueObj_familyLevel_diagonalFamily (m : SegalGamma)
    (x : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌) (κ : K _⦋0⦌) :
    valueObj (familyLevel (diagonalNerveFamily β K) m (op (zeroIndex n))) (x, κ) =
      valueObj (β.app m) x := by
  refine congrArg nerveEquiv ((diagonalFamily_app_mk₀ β (m, op (zeroIndex n)) x _ _).trans ?_)
  refine congrArg ((β.app m).app (op ⦋0⦌)) ?_
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (congr_app ((A.obj m).map_id (op (zeroIndex n))) (op ⦋0⦌)) x)
  refine congrArg (fun g : zeroIndex n ⟶ zeroIndex n => ((A.obj m).map g.op).app (op ⦋0⦌) x) ?_
  funext i
  exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The passage to the first vertices is an identity, up to endpoints. -/
theorem levelCross_diagonalFamily_zero (m : SegalGamma)
    {x : ((A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌}
    {y : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌}
    (h : ((A.obj m).map (diagLeg ⦋1⦌ 0)).app _ x = y) (κ : K _⦋0⦌) :
    HEq (levelCross (diagonalNerveFamily_isCoherent β) (diagLeg ⦋1⦌ 0) h κ)
      (𝟙 (valueObj (β.app m) y)) := by
  refine (eqToHom_comp_heq _ _).trans ?_
  unfold transport
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (valueHom_id (β.app m)
    (y : ((A ⋙ classifyingDiagonalFunctor n).obj m) _⦋0⦌)))
  refine (valueHom_heq _ _).trans (HEq.trans ?_ (valueHom_heq _ _).symm)
  refine congr_arg_heq (fun u : ComposableArrows (P.obj m) 1 => u.hom) ?_
  let B := (A.obj m).obj (op fun _ : Fin n => ⦋1⦌)
  let f : ((m, op fun _ => ⦋1⦌) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
      (m, op (zeroIndex n)) := (𝟙 m, diagLeg ⦋1⦌ 0)
  refine (ConcreteCategory.congr_hom (congr_app (P.map_id m |> congrArg nerveFunctor.map)
    (op ⦋1⦌)) _).trans ?_
  refine congrArg ((β.app m).app (op ⦋1⦌)) ?_
  let σ₀ : op (zeroIndex n) ⟶ op (fun _ : Fin n => ⦋1⦌) :=
    Quiver.Hom.op fun _ => SimplexCategory.σ (0 : Fin 1)
  have hc : (chainIndex (ComposableArrows.mk₁ f) (SSet.stdSimplex.objEquiv
      (chainEdge x κ (Fin.zero_le (1 : Fin 2))).edge.2.1)).op = diagLeg ⦋1⦌ 0 ≫ σ₀ := by
    refine Quiver.Hom.unop_inj (funext fun i => ?_)
    ext r : 3
    fin_cases r <;> rfl
  refine (congrArg (fun g => ((A.obj m).map g).app (op ⦋1⦌) (B.σ 0 x)) hc).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app ((A.obj m).map_comp _ σ₀) (op ⦋1⦌)) _).trans ?_
  refine (congrArg (((A.obj m).map σ₀).app (op ⦋1⦌))
    (NatTrans.naturality_apply ((A.obj m).map (diagLeg ⦋1⦌ 0))
      (SimplexCategory.σ (0 : Fin 1)).op x)).trans ?_
  refine (congrArg (fun z => ((A.obj m).map σ₀).app (op ⦋1⦌)
    (((A.obj m).obj (op (zeroIndex n))).σ 0 z)) h).trans ?_
  exact NatTrans.naturality_apply ((A.obj m).map σ₀) (SimplexCategory.σ (0 : Fin 1)).op y

/-- The value at an edge of the level `(1, …, 1)` and the passage to the last vertices give the
value of `β` at that edge of the diagonal. -/
theorem valueHom_comp_levelCross_diagonalFamily (m : SegalGamma)
    {x x' : ((A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌} (e : Edge x x')
    {y : ((A.obj m).obj (op (zeroIndex n))) _⦋0⦌}
    (h : ((A.obj m).map (diagLeg ⦋1⦌ 1)).app _ x' = y) {κ κ' : K _⦋0⦌} (k : Edge κ κ') :
    HEq (valueHom (familyLevel (diagonalNerveFamily β K) m _) (prodEdge e k) ≫
        levelCross (diagonalNerveFamily_isCoherent β) (diagLeg ⦋1⦌ 1) h κ')
      (valueHom (β.app m)
        (Edge.mk' (X := (A ⋙ classifyingDiagonalFunctor n).obj m) e.edge)) := by
  obtain ⟨a, rfl, rfl⟩ := e
  exact (comp_eqToHom_comp_heq (P.map (𝟙 m)).toFunctor
    (congrArg Cat.Hom.toFunctor (P.map_id m)) _ _ _).trans
      (transport_diagonalFamily_heq β m a k _)

variable [∀ m, IsGroupoid (P.obj m)]

/-- The map of diagonals of the theory of `β` is `β`. -/
theorem theoryNerve_diagonalTheory (m : SegalGamma) :
    theoryNerve (diagonalTheory β) m = β.app m := by
  refine hom_ext_of_valueHom (fun x => ?_) fun {x y} e => ?_
  · exact (valueObj_diagonalNerve (theoryFamily_isCoherent (diagonalTheory β)) x _).trans
      (valueObj_familyLevel_diagonalFamily β m x _)
  · have he : prodEdge e (Edge.id (chainVertex 0 0)) =
        e.map (lift (𝟙 _) (SSet.const (chainVertex 0 0))) :=
      Edge.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
    refine (heq_of_eq ((valueHom_precomp _ _ e).trans (congrArg _ he.symm))).trans ?_
    refine (valueHom_diagonalNerve _ e _).trans ?_
    let v := InfinityCat.edgeOf (A := (A.obj m).obj (op fun _ : Fin n => ⦋1⦌)) e.edge _ _
      (Fin.zero_le (1 : Fin 2))
    have hv : v.edge = e.edge := by
      refine (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ =>
        ((A.obj m).obj (op fun _ : Fin n => ⦋1⦌)).map f.op e.edge) ?_).trans
          (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _)
      ext r : 3
      fin_cases r <;> rfl
    unfold conjHom
    refine (inv_comp_heq _ _ ?_ (valueObj_familyLevel_diagonalFamily β m _ _)
      (levelCross_diagonalFamily_zero β m (map_diagLeg e.edge 0) _)).trans ?_
    · exact congrArg nerveEquiv ((diagonalFamily_app_mk₀ β (K := Δ[0]) (m, op fun _ => ⦋1⦌) _ _
        (chainVertex 0 0)).trans
        (congrArg ((β.app m).app (op ⦋0⦌)) (map_diagLeg e.edge 0)))
    refine (valueHom_comp_levelCross_diagonalFamily β m v (map_diagLeg e.edge 1) _).trans ?_
    exact (valueHom_heq _ _).trans ((congr_arg_heq
      (fun z => ((β.app m).app (op ⦋1⦌) z : ComposableArrows (P.obj m) 1).hom) hv).trans
        (valueHom_heq _ e).symm)

end CobordismGeneral
