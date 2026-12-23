import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.Algebras

/-!
# Squares of modules among the objects of the category with a retract

In the product of the associative operad with the nerve of `0` and `X`, the modules over no algebra
are the objects. So a square of objects is a square of modules. The laws that a square with maps
from `X` to its corners has there are those of its labels.

## Main definition and results

* `ComplementaryLemmas.Retract.forgetOf`: the object of a module.
* `ComplementaryLemmas.Retract.squareOf`: the square of modules of a square of objects.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

/-- The object of `Fun(∅, C)` of a module. -/
abbrev restriction : (modules : SSet.{0}) ⟶ (ihom noColours).obj (assNerve.{0} ⊗ nerve Obj) :=
  modules.ι ≫ pullback.fst _ _ ≫ (pre noColour).app _

/-- The object of `Fun(∅, C)` of an algebra. -/
abbrev algebraRestriction :
    (assocAlgebras assFst : SSet.{0}) ⟶ (ihom noColours).obj (assNerve.{0} ⊗ nerve Obj) :=
  (assocAlgebras assFst).ι ≫ pullback.fst _ _ ≫ (pre (𝟙 _)).app _ ≫ (pre noColour).app _

/-- The modules over an algebra without colours. -/
abbrev modulesOverNone (A : (assocAlgebras assFst : SSet.{0}) _⦋0⦌) : SSet.{0} :=
  fiber restriction (algebraRestriction.app _ A)

/-- The morphism `X ⟶ 0` under the zero object. -/
theorem arrow_comp_inv_pointed : arrow ≫ inv pointed =
    SSet.yonedaEquiv.symm (edgeIn pointed pointed_object pointed_const).edge :=
  eq_inv_comp _ (edgeIn_comp pointed _ _)

/-- The morphism `X ⟶ 0` under the zero object is that of the algebras. -/
theorem arrow_comp_inv_pointed_eq {a b : (assocAlgebras assFst : SSet.{0}) _⦋0⦌}
    (ha : eval.app _ a = vertex true) (hb : eval.app _ b = vertex false) :
    arrow ≫ inv pointed = SSet.yonedaEquiv.symm (edgeIn eval ha hb).edge ≫ toPointed :=
  eq_inv_comp _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) toPointed_pointed).trans
    (edgeIn_comp eval _ _)))

/-- The object `X` under the zero object. -/
theorem const_comp_inv_pointed {T : SSet.{0}} :
    (const (vertex true) : T ⟶ nerve Obj) ≫ inv pointed = const object :=
  eq_inv_comp _ (by rw [const_comp, pointed_object])

variable (A : (assocAlgebras assFst : SSet.{0}) _⦋0⦌)

/-- The object of a module. -/
def objectOf : modulesOverNone A ⟶ nerve Obj := pullback.fst _ _ ≫ moduleValue

instance : IsIso (objectOf A) := by unfold objectOf; infer_instance

/-- The module of an object. -/
theorem inv_objectOf_fst : inv (objectOf A) ≫ pullback.fst _ _ = inv moduleValue := by
  rw [IsIso.inv_comp_eq, objectOf, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The object of a module in the underlying category. -/
def forgetOf : modulesOverNone A ⟶ underlyingCategory (assFst ≫ assProj) := objectOf A ≫ inv under

instance : IsIso (forgetOf A) := by unfold forgetOf; infer_instance

/-- The object of a module in the underlying category is its value. -/
theorem forgetOf_comp : forgetOf A ≫ underlyingι (assFst ≫ assProj) =
    pullback.fst _ _ ≫ modules.ι ≫ pullback.fst _ _ ≫ evalAt _ (assVertex 1) := by
  refine hom_ext_over (comp_fst_eq_const _) ?_ ?_
  · rw [Category.assoc, moduleEval_comp, comp_const]
  · change (objectOf A ≫ inv under) ≫ under = objectOf A
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The module of `X ⟶ 0`, followed by an identity. -/
def zeroModule : (modules : SSet.{0}) _⦋2⦌ :=
  (modules : SSet.{0}).σ 1 ((inv moduleValue).app _ zeroEdge)

/-- The long edge of the triangle is that of the algebras. -/
theorem δ_one_zeroModule {a b : (assocAlgebras assFst : SSet.{0}) _⦋0⦌}
    (ha : eval.app _ a = vertex true) (hb : eval.app _ b = vertex false)
    (h : ∀ e, IsInertOver (𝟙 assNerve.{0} ≫ assProj) e →
      IsInertOver assProj ((𝟙 assNerve.{0} : assNerve.{0} ⟶ _).app _ e)) :
    (modules : SSet.{0}).δ 1 zeroModule = (edgePreservingFunctors.restrict assFst (𝟙 assNerve.{0})
      (Category.comp_id _) h).app _ (edgeIn eval ha hb).edge :=
  (δ_comp_σ_self_apply (1 : Fin 2) _).trans (restrict_inv_eval _ zeroEdge).symm

/-- A map sends the triangle to a triangle with an identity. -/
theorem app_zeroModule {T : SSet.{0}} (f : (modules : SSet.{0}) ⟶ T) :
    f.app _ zeroModule = T.σ 1 (f.app _ ((modules : SSet.{0}).δ 1 zeroModule)) :=
  (σ_naturality_apply f 1 _).trans (congrArg (fun e => T.σ 1 (f.app _ e))
    (δ_comp_σ_self_apply (1 : Fin 2) _).symm)

variable {A} (g : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve Obj)

variable (A) in
/-- The square of modules of the ends of maps from `X`. -/
def squareOf : Δ[1] ⊗ Δ[1] ⟶ modulesOverNone A := (ι₁ ≫ g) ≫ inv (objectOf A)

/-- The edge of a square of modules. -/
theorem squareOf_eps (h : ι₁ ≫ ι₁ ≫ g = arrow) : ι₁ ≫ squareOf A g ≫ pullback.fst _ _ =
    SSet.yonedaEquiv.symm ((modules : SSet.{0}).δ 2 zeroModule) := by
  rw [show (modules : SSet.{0}).δ 2 zeroModule = _ from δ_comp_σ_succ_apply (1 : Fin 2) _,
    ← SSet.yonedaEquiv_symm_comp, zeroEdge, Equiv.symm_apply_apply, squareOf, Category.assoc,
    inv_objectOf_fst, ← h]
  simp only [Category.assoc]

/-- The two edges of a square of modules into the last corner. -/
theorem squareOf_edge (h : ι₁ ≫ ι₁ ≫ g = arrow)
    (h' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ ι₁ ≫ g = arrow) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareOf A g = ι₁ ≫ squareOf A g := by
  rw [squareOf, ← Category.assoc, h', ← Category.assoc ι₁, h]

/-- The objects of a square of modules. -/
theorem squareOf_comp : ι₁ ≫ g ≫ inv under = squareOf A g ≫ forgetOf A := by
  simp only [squareOf, forgetOf, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Maps from `X` start at `X`. -/
theorem comp_inv_under {T : SSet.{0}} {f : T ⟶ nerve Obj} (h : f = const (vertex true)) :
    f ≫ inv under = const ((underSlice.proj zero).app _ object) := by
  rw [h]
  exact eq_inv_comp _ ((const_comp _ _).trans (congrArg const pointed_object))

/-- An identity of `X` is a free module on `X`. -/
theorem exists_free_corner (h : lift (const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0,
      stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ g = const (vertex true)) :
    ∃ e : Edge ((underSlice.proj zero).app _ object) ((forgetOf A).app _ ((squareOf A g).app _
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))),
      e.edge = SSet.yonedaEquiv (lift (const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0,
        stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ g ≫ inv under) ∧
        InfinityCat.IsUniversalArrow (forgetOf A) e := by
  have h' := comp_inv_under h
  rw [Category.assoc] at h'
  refine ⟨Edge.mk ((underlyingCategory _).σ 0 ((underSlice.proj zero).app _ object))
    (δ_comp_σ_succ_apply 0 _) ((δ_comp_σ_self_apply (0 : Fin 1) _).trans ?_), ?_,
      isUniversalArrow_of_isIso _ _ rfl⟩
  · have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h'
    exact (const_app_zero _ _).symm.trans (h₁.symm.trans (congrArg (fun φ => φ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (squareOf_comp (A := A) g)))
  · exact ((congrArg SSet.yonedaEquiv h').trans (yonedaEquiv_const_one _)).symm

end ComplementaryLemmas.Retract
