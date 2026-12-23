import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.InfinityCat.UnitTransformation


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C M P : SSet.{u}} (q : C ⟶ assNerve.{u})

def algebraUnderlying (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) : C _⦋0⦌ :=
  (monoidalι q).app _ ((assocAlgebraForget q).app _ A)

abbrev IsUnitAlgebra (A : assNerve.{u} ⟶ C) : Prop :=
  IsTrivialAlgebra q assProj A

def IsAugmentation (ε : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})) _⦋0⦌) : Prop :=
  IsUnitAlgebra q
    (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ ((evalArrow _ 1).app _ ε)))

abbrev augmentedAssocAlgebras : ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})).Subcomplex :=
  augmentedAlgebras q assProj

def augmentedSource (f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌) :
    (assocAlgebras q : SSet.{u}) _⦋0⦌ :=
  (evalArrow _ 0).app _ ((augmentedAssocAlgebras q).ι.app _ f)

def moduleObjects (m : M ⟶ assNerve.{u}) : (relativeFunctorSpace m q).Subcomplex :=
  edgePreservingFunctors m q (IsInertOver (m ≫ assProj)) (IsInertOver (q ≫ assProj))

def moduleRestriction (m : M ⟶ assNerve.{u}) (ι : P ⟶ M) :
    (moduleObjects q m : SSet.{u}) ⟶ (ihom P).obj C :=
  (moduleObjects q m).ι ≫ pullback.fst _ _ ≫ (pre ι).app C

def assocAlgebraRestriction (m : M ⟶ assNerve.{u}) (ι : P ⟶ M) :
    (assocAlgebras q : SSet.{u}) ⟶ (ihom P).obj C :=
  (assocAlgebras q).ι ≫ pullback.fst _ _ ≫ (pre m).app C ≫ (pre ι).app C

def moduleEval (m : M ⟶ assNerve.{u}) (c : M _⦋0⦌) : (moduleObjects q m : SSet.{u}) ⟶ C :=
  (moduleObjects q m).ι ≫ pullback.fst _ _ ≫ evalAt C c

abbrev modulesOver (m : M ⟶ assNerve.{u}) (ι : P ⟶ M) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    SSet.{u} :=
  fiber (moduleRestriction q m ι) ((assocAlgebraRestriction q m ι).app _ A)

def moduleAt {m : M ⟶ assNerve.{u}} {ι : P ⟶ M} {A : (assocAlgebras q : SSet.{u}) _⦋0⦌}
    (c : M _⦋0⦌) (N : (modulesOver q m ι A) _⦋0⦌) : C _⦋0⦌ :=
  (relativeFunctorSpace.toHom ((moduleObjects q m).ι.app _
    ((pullback.fst _ _ : modulesOver q m ι A ⟶ (moduleObjects q m : SSet.{u})).app _ N))).app _ c

def regularModule (m : M ⟶ assNerve.{u}) (ι : P ⟶ M)
    (hm : ∀ e, IsInertOver (m ≫ assProj) e → IsInertOver assProj (m.app _ e))
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) : (modulesOver q m ι A) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (yonedaEquiv.symm A ≫ edgePreservingFunctors.restrict q m (Category.comp_id m) hm)
    (𝟙 Δ[0]) (by
      have hrm : edgePreservingFunctors.restrict q m (Category.comp_id m) hm ≫
          moduleRestriction q m ι = assocAlgebraRestriction q m ι := by
        unfold moduleRestriction assocAlgebraRestriction
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ pullback.fst _ _ ≫ (pre ι).app C) (Subcomplex.lift_ι _ _)).trans ?_
        simp only [Category.assoc, pullback.lift_fst_assoc]
        rfl
      refine (Category.assoc _ _ _).trans ((congrArg (yonedaEquiv.symm A ≫ ·) hrm).trans ?_)
      rw [Category.id_comp, ← yonedaEquiv_symm_zero]
      exact yonedaEquiv_symm_comp A _))

variable (m : M ⟶ assNerve.{u}) (ι : P ⟶ M) (c : M _⦋0⦌)

structure ScalarRestriction (f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌) where
  ρ : underlyingCategory (q ≫ assProj) ⟶ modulesOver q m ι (augmentedSource q f)
  inert_m (e : M _⦋1⦌) : IsInertOver (m ≫ assProj) e → IsInertOver assProj (m.app _ e)
  restrictArrow :
    underlyingCategory (q ≫ assProj) ⟶ (ihom Δ[1]).obj (moduleObjects q m : SSet.{u})
  restrictArrow_src : restrictArrow ≫ evalArrow _ 0 =
    ρ ≫ (pullback.fst _ _ : modulesOver q m ι (augmentedSource q f) ⟶
      (moduleObjects q m : SSet.{u}))
  restrictArrow_alg : restrictArrow ≫ (ihom Δ[1]).map (moduleRestriction q m ι) =
    const (((ihom Δ[1]).map (assocAlgebraRestriction q m ι)).app _
      ((augmentedAssocAlgebras q).ι.app _ f))
  restrictArrow_at : restrictArrow ≫ (ihom Δ[1]).map (moduleEval q m c) =
    underlyingι (q ≫ assProj) ≫ constArrow C

variable {q m ι c}

def ScalarRestriction.regular {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}
    (R : ScalarRestriction q m ι c f) : (modulesOver q m ι (augmentedSource q f)) _⦋0⦌ :=
  regularModule q m ι R.inert_m (augmentedSource q f)

def IsBarConstruction {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}
    (R : ScalarRestriction q m ι c f) (v : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌) :
    Prop :=
  IsHomInitial _ v

structure BarConstruction {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}
    (R : ScalarRestriction q m ι c f) where
  unit : (comma (const (X := Δ[0]) R.regular) R.ρ) _⦋0⦌
  isBar : IsBarConstruction R unit

def BarConstruction.obj {f : (augmentedAssocAlgebras q : SSet.{u}) _⦋0⦌}
    {R : ScalarRestriction q m ι c f} (B : BarConstruction R) :
    (underlyingCategory (q ≫ assProj)) _⦋0⦌ :=
  (comma.toProd _ _ ≫ snd _ _).app _ B.unit

section Iterated

variable (r : C ⟶ finPointedNerve.{u})

/-- The symmetric monoidal ∞-category of `k`-fold associative algebras in a symmetric monoidal
∞-category `r : C ⟶ N(Fin∗)`: it is `C` for `k = 0`, and the one for `k + 1` has the associative
algebras in the one for `k` as its objects, with their tensor product.  By the additivity theorem
its objects are the `E_k`-algebras in `C`.
See more: Lurie, Higher Algebra, Theorem 5.1.2.2. -/
def _root_.ComplementaryLemmas.foldAlgebras (k : ℕ) : Over finPointedNerve.{u} :=
  k.rec (Over.mk r) fun _ D => Over.mk (relativeAlgebraOperad.proj
    (assProj ▷ finPointedNerve.{u} ≫ Preoperad.finPointedSmash) D.hom assProj (𝟙 _))

/-- The monoidal ∞-category of `k`-fold associative algebras in `C`. -/
abbrev _root_.ComplementaryLemmas.foldMonoidal (k : ℕ) :
    pullback (ComplementaryLemmas.foldAlgebras r k).hom assProj ⟶ assNerve.{u} :=
  pullback.snd _ _

/-- A `(k + 1)`-fold associative algebra as an associative algebra in the ∞-category of `k`-fold
ones: a functor out of `N(Assoc^⊗)`. -/
def _root_.ComplementaryLemmas.foldFunctor {k : ℕ}
    (A : (underlyingCategory (ComplementaryLemmas.foldAlgebras r (k + 1)).hom) _⦋0⦌) :
    assNerve.{u} ⟶ (ComplementaryLemmas.foldAlgebras r k).left :=
  homOfVertex ((pullback.fst ((ihom assNerve.{u}).map (ComplementaryLemmas.foldAlgebras r k).hom) _).app _
    ((relativeAlgebraOperad _ _ _ _).ι.app _ ((underlyingι _).app _ A)))

/-- An iterated bar construction `Bar^(k)(A)` in a symmetric monoidal ∞-category
`r : C ⟶ N(Fin∗)` whose unit object is final, so that every algebra has exactly one augmentation.

The `E_k`-algebra `A` is given as a `k`-fold associative algebra, `stage k`.  An `(i + 1)`-fold
algebra `stage (i + 1)` is an associative algebra in the ∞-category of `i`-fold algebras, and
`stage i` is its bar construction there.  So `Bar(A)` keeps the `i` other multiplications, and the
next bar construction is that of the algebra which `Bar(A)` is.

See more: Lurie, Higher Algebra, Notation 5.2.3.4.
Catalogue: ht-con-iterated-bar-construction.
Convention: the unit object of `C` is final, as in Notation 5.2.3.4, so that every algebra is augmented in one way; an augmented algebra in any other `C` is an algebra in the objects over the unit, a symmetric monoidal ∞-category whose unit object is final. -/
structure IteratedBarConstruction (k : ℕ) where
  /-- The unit object of `C`. -/
  unit : (underlyingCategory r) _⦋0⦌
  isUnit : IsMonoidalUnitObject r ((underlyingι r).app _ unit)
  isFinal : IsHomTerminal (underlyingCategory r) unit
  /-- `Bar^(k - i)(A)`, an `i`-fold algebra. -/
  stage (i : Fin (k + 1)) : (underlyingCategory (ComplementaryLemmas.foldAlgebras r i).hom) _⦋0⦌
  /-- `stage (i + 1)` with its augmentation, as an associative algebra of `i`-fold algebras. -/
  algebra (i : Fin k) :
    (augmentedAssocAlgebras (ComplementaryLemmas.foldMonoidal r i) : SSet.{u}) _⦋0⦌
  algebra_eq (i : Fin k) : relativeFunctorSpace.toHom ((assocAlgebras _).ι.app _
    (augmentedSource _ (algebra i))) ≫ pullback.fst _ _ = ComplementaryLemmas.foldFunctor r (stage i.succ)
  /-- Restriction of scalars along the augmentation. -/
  restriction (i : Fin k) : ScalarRestriction (ComplementaryLemmas.foldMonoidal r i) bmToAss.{u}
    (coprod.desc (bmAlgColour.{u} 0) (bmAlgColour.{u} 1))
    (ULift.up (ComposableArrows.mk₀ (⟨1, fun _ => 0, fun _ => 1, fun _ => by decide⟩ : BM)))
    (algebra i)
  /-- The bar construction on `stage (i + 1)`. -/
  bar (i : Fin k) : BarConstruction (restriction i)
  stage_eq (i : Fin k) : (underlyingι _).app _ (stage i.castSucc) =
    (pullback.fst (ComplementaryLemmas.foldAlgebras r i).hom assProj).app _
      ((underlyingι _).app _ (bar i).obj)

/-- The object `Bar^(k)(A)` of `C`.
See more: Lurie, Higher Algebra, Notation 5.2.3.4.
Catalogue: ht-con-iterated-bar-construction. -/
def IteratedBarConstruction.obj {r : C ⟶ finPointedNerve.{u}} {k : ℕ}
    (B : IteratedBarConstruction r k) : (underlyingCategory r) _⦋0⦌ :=
  B.stage 0

end Iterated

variable (q m ι c)

section Coalgebra

variable {D : SSet.{u}} (p : D ⟶ assNerve.{u}.op)

/-- The monoidal structure on the opposite `Cᵒᵖ` of a monoidal ∞-category `C`. Here `C` is given by
a Cartesian fibration `p : D ⟶ N(Assoc^⊗)ᵒᵖ`, with fibre `Cⁿ` over `⟨n⟩`; its opposite is a
coCartesian fibration over `N(Assoc^⊗)`, with fibre `(Cᵒᵖ)ⁿ` over `⟨n⟩`.
See more: Lurie, Higher Algebra, Theorem 5.2.2.17. -/
def oppositeTensor : D.op ⟶ assNerve.{u} :=
  opFunctor.map p ≫ opFunctorCompOpFunctorIso.hom.app assNerve

/-- The ∞-category `coAlg(C) = Alg(Cᵒᵖ)ᵒᵖ` of coalgebra objects of a monoidal ∞-category `C`, given
by a Cartesian fibration `p`.
See more: Lurie, Higher Algebra, Remark 5.2.2.19. -/
abbrev coalgebraObjects : SSet.{u} := (assocAlgebras (oppositeTensor p) : SSet.{u}).op

/-- The ∞-category `coAlg^aug(C) = Alg^aug(Cᵒᵖ)ᵒᵖ` of augmented coalgebra objects `1 ⟶ K` of a
monoidal ∞-category `C`, given by a Cartesian fibration `p`.
See more: Lurie, Higher Algebra, Remark 5.2.2.19. -/
abbrev augmentedCoalgebraObjects : SSet.{u} :=
  (augmentedAssocAlgebras (oppositeTensor p) : SSet.{u}).op

variable {p}

/-- The functor `ρ` from `C` to the bicomodules over an augmented coalgebra object `K` of `C` that
is corestriction along the augmentation `1 ⟶ K`: in `Cᵒᵖ` it is restriction of scalars along the
augmentation `K ⟶ 1` of an algebra.
See more: Lurie, Higher Algebra, §5.2.2, p. 827. -/
abbrev ScalarCorestriction (K : (augmentedCoalgebraObjects p) _⦋0⦌) : Type u :=
  ScalarRestriction (oppositeTensor p) bmToAss.{u}
    (coprod.desc (bmAlgColour.{u} 0) (bmAlgColour.{u} 1))
    (ULift.up (ComposableArrows.mk₀ (⟨1, fun _ => 0, fun _ => 1, fun _ => by decide⟩ : BM)))
    (opObjEquiv K)

/-- The ∞-category of the objects `X` of `C` with a map of bicomodules `ρ(X) ⟶ K`, for an augmented
coalgebra object `K` of `C`.
See more: Lurie, Higher Algebra, §5.2.2, p. 827. -/
abbrev ScalarCorestriction.over {K : (augmentedCoalgebraObjects p) _⦋0⦌}
    (R : ScalarCorestriction K) : SSet.{u} :=
  (comma (const (X := Δ[0]) R.regular) R.ρ).op

/-- A cobar construction on an augmented coalgebra object `K` of a monoidal ∞-category `C`: a
terminal one among the objects `X` of `C` with a map of bicomodules `ρ(X) ⟶ K`. It is a bar
construction on the augmented algebra object `K` of `Cᵒᵖ`.
See more: Lurie, Higher Algebra, §5.2.2, p. 827.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
structure CobarConstruction {K : (augmentedCoalgebraObjects p) _⦋0⦌}
    (R : ScalarCorestriction K) where
  counit : R.over _⦋0⦌
  isTerminal : IsHomTerminal R.over counit

/-- The object `Cobar(K)` of `C`.
See more: Lurie, Higher Algebra, §5.2.2, p. 827.
Catalogue: ht-con-cobar-construction-of-an-augmented-coalgebra-object. -/
def CobarConstruction.obj {K : (augmentedCoalgebraObjects p) _⦋0⦌} {R : ScalarCorestriction K}
    (B : CobarConstruction R) : (underlyingCategory (oppositeTensor p ≫ assProj)).op _⦋0⦌ :=
  (opFunctor.map (comma.toProd _ _ ≫ snd _ _)).app _ B.counit

end Coalgebra

structure AlgebraUnitForget (one : (underlyingCategory (q ≫ assProj)) _⦋0⦌) where
  toFun : (assocAlgebras q : SSet.{u}) ⟶ underSlice one
  toFun_proj : toFun ≫ underSlice.proj one ≫ underlyingι (q ≫ assProj) =
    assocAlgebraForget q ≫ monoidalι q
  unitAlg : (assocAlgebras q : SSet.{u}) _⦋0⦌
  unitAlg_isUnit : IsUnitAlgebra q (relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ unitAlg))
  toFun_unitAlg : toFun.app _ unitAlg = ⟨const one, comp_const _ _⟩

structure PointedFreeAlgebra {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    (U : AlgebraUnitForget q one) (X : (underSlice one) _⦋0⦌) where
  unit : (comma (const (X := Δ[0]) X) U.toFun) _⦋0⦌
  isInitial : IsHomInitial _ unit

def PointedFreeAlgebra.alg {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    {U : AlgebraUnitForget q one} {X : (underSlice one) _⦋0⦌} (F : PointedFreeAlgebra q U X) :
    (assocAlgebras q : SSet.{u}) _⦋0⦌ :=
  (comma.toProd _ _ ≫ snd _ _).app _ F.unit

def edgeOfSHomVertex {B : SSet.{u}} (z : (SimplicialCategory.sHom Δ[1] B) _⦋0⦌) : B _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
    Functor.homObjEquiv _ _ _ (Functor.functorHomEquiv _ _ _ (yonedaEquiv.symm z)))

/-- The square `σ_X` of an augmented pointed object `X`, with augmentation `ε₀ : X ⟶ 1`:
```
Fr*(X) ⊗ X --m--> Fr*(X)
     |               |
     ε̄₀              ε
     ↓               ↓
   Fr*(X) ---ε-----> 1
```
It is a square of modules over the free algebra `Fr*(X)`, given by `F`.  Its corner `(0, 0)` is the
free module on `X`, `m` is the edge to `(0, 1)` and `ε̄₀` the edge to `(1, 0)`.  The algebra map
`ε : Fr*(X) ⟶ 1` extends `ε₀`.

A map of modules out of a free module is given by a map out of `X`.  For `m` it is the canonical map
`X ⟶ Fr*(X)`, for `ε̄₀` it is `ε₀` followed by the unit `1 ⟶ Fr*(X)`, and both become `ε₀` after
`ε`: the first since `ε` extends `ε₀`, the second since `ε` is the identity on `1`.  The homotopy
`ε ∘ ε̄₀ ≃ ε ∘ m` in `σ_X` is the one that these two facts give.

The modules are those of `m : M ⟶ N(Assoc^⊗)`, with the colours `ι` for the algebra and `c` for the
module.  The left modules of the source have `M = LM^⊗`; the same text serves for other kinds of
modules.
See more: Lurie, Higher Algebra, Construction 5.2.2.11.
Catalogue: ht-con-commutative-square-associated-to-an-augmented-pointed-object. -/
structure AugmentedPointedSquare {one : (underlyingCategory (q ≫ assProj)) _⦋0⦌}
    {U : AlgebraUnitForget q one} {X : (underSlice one) _⦋0⦌} (F : PointedFreeAlgebra q U X) where
  /-- The augmentation `ε₀ : X ⟶ 1`, a map under `1`. -/
  aug : Edge X ⟨const one, comp_const _ _⟩
  /-- The algebra map `ε : Fr*(X) ⟶ 1`. -/
  eps : Edge F.alg U.unitAlg
  /-- The map `ε` is the identity on `1`: it takes `X ⟶ 1 ⟶ Fr*(X)` to `X ⟶ 1 = 1`. -/
  thru : Δ[1] ⊗ Δ[2] ⟶ underSlice one
  thru_aug : (Δ[1] ◁ stdSimplex.δ 2) ≫ thru = snd _ _ ≫ yonedaEquiv.symm aug.edge
  thru_eps : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 2)) ≫ thru =
    yonedaEquiv.symm eps.edge ≫ U.toFun
  thru_tgt : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[2]) ≫ thru =
    stdSimplex.σ 1 ≫ yonedaEquiv.symm aug.edge
  /-- The map `ε` extends `ε₀`: a square with sides `X = X`, the canonical map `X ⟶ Fr*(X)`, `ε`
  and `ε₀`. -/
  ext : Δ[1] ⊗ Δ[1] ⟶ underSlice one
  ext_zero : ι₀ ≫ ext = const X
  ext_one : ι₁ ≫ ext = yonedaEquiv.symm eps.edge ≫ U.toFun
  ext_src : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ ext =
    yonedaEquiv.symm (edgeOfSHomVertex ((comma.toArrow _ _).app _ F.unit))
  ext_tgt : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ ext = yonedaEquiv.symm aug.edge
  inert_m (e : M _⦋1⦌) : IsInertOver (m ≫ assProj) e → IsInertOver assProj (m.app _ e)
  /-- The map of modules `ε`: the algebra map `ε`, as a map from the module `Fr*(X)` over itself to
  the module `1` over itself, is a map of `Fr*(X)`-modules to `1` followed by a map over `ε` that is
  the identity of the object `1`. -/
  module : (moduleObjects q m : SSet.{u}) _⦋2⦌
  module_eps : (moduleObjects q m : SSet.{u}).δ 1 module =
    (edgePreservingFunctors.restrict q m (Category.comp_id m) inert_m).app _ eps.edge
  module_alg : (moduleRestriction q m ι).app _ module =
    (assocAlgebraRestriction q m ι).app _ ((assocAlgebras q : SSet.{u}).σ 0 eps.edge)
  module_at : (moduleEval q m c).app _ module =
    C.σ 1 ((moduleEval q m c).app _ ((moduleObjects q m : SSet.{u}).δ 1 module))
  /-- The object of `C` of a module. -/
  forget : modulesOver q m ι F.alg ⟶ underlyingCategory (q ≫ assProj)
  forget_eq : forget ≫ underlyingι (q ≫ assProj) =
    (pullback.fst _ _ : modulesOver q m ι F.alg ⟶ (moduleObjects q m : SSet.{u})) ≫
      moduleEval q m c
  /-- The square `σ_X`. -/
  square : Δ[1] ⊗ Δ[1] ⟶ modulesOver q m ι F.alg
  square_eps : ι₁ ≫ square ≫
      (pullback.fst _ _ : modulesOver q m ι F.alg ⟶ (moduleObjects q m : SSet.{u})) =
    yonedaEquiv.symm ((moduleObjects q m : SSet.{u}).δ 2 module)
  square_edge : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ square = ι₁ ≫ square
  /-- The maps from `X` to the four corners. -/
  gen : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ underlyingCategory (q ≫ assProj)
  gen_zero : ι₀ ≫ gen = const ((underSlice.proj one).app _ X)
  gen_one : ι₁ ≫ gen = square ≫ forget
  gen_free : ∃ e : Edge ((underSlice.proj one).app _ X) (forget.app _ (square.app _
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))),
    e.edge = yonedaEquiv (lift (const (X := Δ[1])
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ gen) ∧
      InfinityCat.IsUniversalArrow forget e
  gen_ext : (ι₁ ▷ Δ[1]) ≫ gen = ext ≫ underSlice.proj one
  gen_thru : (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ▷ Δ[1]) ≫ gen =
    (Δ[1] ◁ stdSimplex.δ 1) ≫ thru ≫ underSlice.proj one

end SSet
