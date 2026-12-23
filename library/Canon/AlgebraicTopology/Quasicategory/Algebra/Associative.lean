import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal

/-!
# Associative algebras

The associative algebras in a monoidal ∞-category `q` are the sections of `q` that carry inert edges
to inert edges.  Their underlying objects, products and opposites are defined here, and the
nonunital algebras.
-/

universe u v

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory

/-- The morphism `f` with the orders of its fibres reversed. -/
def Ass.Hom.reverse {m n : ℕ} (f : Ass.Hom m n) : Ass.Hom m n :=
  ⟨f.toFinPointed, fun j => (f.fibre j).reverse, fun j => List.nodup_reverse.2 (f.nodup j),
    fun i j => List.mem_reverse.trans (f.mem_fibre i j)⟩

/-- The functor that reverses the orders of the fibres. -/
def Ass.reverse : Assoc ⥤ Assoc where
  obj n := n
  map f := Ass.Hom.reverse f
  map_id _ := Ass.Hom.ext rfl rfl
  map_comp _ _ := Ass.Hom.ext rfl (funext fun _ => List.reverse_flatMap)

end CategoryTheory

namespace SSet

variable {C : SSet.{u}}

/-- The fibre of the associative ∞-operad over `⟨1⟩`. -/
abbrev assocUnderlying : SSet.{u} := underlyingCategory assProj.{u}

/-- The ∞-category of the associative algebras in `q`: the sections of `q` that carry inert edges to
inert edges. -/
def assocAlgebras (q : C ⟶ assNerve.{u}) : (relativeFunctorSpace (𝟙 assNerve.{u}) q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver assProj) (IsInertOver (q ≫ assProj))

/-- The part of the associative ∞-operad over the surjective maps. -/
abbrev assocNonunital : assNerve.{u}.Subcomplex := nonunitalSuboperad assProj

/-- The ∞-category of the nonunital associative algebras in `q`. -/
def nonunitalAssocAlgebras (q : C ⟶ assNerve.{u}) :=
  nonunitalAlgebras (𝟙 assNerve.{u}) q assProj

/-- The values at the vertex `a` of the maps over `S`. -/
def relativeFunctorSpace.eval {A S : SSet.{u}} (f : A ⟶ S) (q : C ⟶ S) (a : A _⦋0⦌) :
    relativeFunctorSpace f q ⟶ fiber q (f.app _ a) :=
  pullback.lift (pullback.fst _ _ ≫ lift (const a) (𝟙 _) ≫ (ihom.ev A).app C)
    (pullback.snd _ _) (by
      have h : lift (const (X := Δ[0]) a) (const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) ≫
          (ihom.ev A).app S = const (f.app _ a) := by
        rw [← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
          ← Category.id_comp (curry (fst A Δ[0] ≫ f)), ← lift_whiskerLeft, Category.assoc,
          whiskerLeft_curry_ihom_ev_app, lift_fst_assoc, const_comp]
      rw [Category.assoc, Category.assoc, ← ihom.ev_naturality, ← Category.assoc (lift _ _),
        lift_whiskerLeft, Category.id_comp, ← Category.assoc, comp_lift, comp_const,
        pullback.condition, ← comp_const (pullback.snd _ _) a, ← comp_lift, Category.assoc, h])

/-- The functor that takes an associative algebra to its underlying object. -/
def assocAlgebraForget (q : C ⟶ assNerve.{u}) :
    (assocAlgebras q : SSet.{u}) ⟶ monoidalUnderlying q :=
  (assocAlgebras q).ι ≫ relativeFunctorSpace.eval (𝟙 _) q (assVertex 1)

/-- The edge of `C` with which the algebra `A` multiplies `n` factors in the order `σ`. -/
def assocAlgebraOperation {q : C ⟶ assNerve.{u}} (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : C _⦋1⦌ :=
  (relativeFunctorSpace.toHom A.1).app _
    (assEdge (Ass.ofOrdering (List.ofFn σ) (List.nodup_ofFn.2 σ.injective)))

/-- The edge of `C` with which the algebra `A` multiplies two factors. -/
def assocAlgebraMul {q : C ⟶ assNerve.{u}} (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) : C _⦋1⦌ :=
  assocAlgebraOperation A (1 : Equiv.Perm (Fin 2))

/-- The reversal of the orders, as a map of the nerve of `Assoc`. -/
def assReverse : assNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap Ass.reverse)

/-- The map `q` followed by the reversal of the orders. -/
def operadReverse (q : C ⟶ assNerve.{u}) : C ⟶ assNerve.{u} := q ≫ assReverse

/-- The opposite of the algebra `A`: the reversal of the orders followed by `A`. -/
def oppositeAlgebra (A : assNerve.{u} ⟶ C) : assNerve.{u} ⟶ C := assReverse ≫ A

/-- The full subcategory of the arrows of finite pointed sets for which every point other than the
base point has at most one preimage. -/
def semiInertArrows : ((ihom Δ[1]).obj finPointedNerve.{u}).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => FinPointed.idle (edgeOfArrowVertex v).down.hom

end SSet
