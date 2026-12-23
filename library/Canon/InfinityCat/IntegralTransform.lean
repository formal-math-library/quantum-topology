import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.LinearFunctors
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.InfinityCat.OverSlice

/-!
# Integral transforms between tensored infinity-categories

For monoidal functors `hB : B ⟶ E` and `hC : C ⟶ E` that agree on `A`, an object `K` of `E`
gives the functor from `B` to `C` that sends `b` to the value at `hB b ⊗ K` of a right adjoint
of `hC`.  It is linear over `A` by the comparison maps of the right adjoint.

## Main definitions

* `InfinityCat.IsRightAdjointValue`: an object and an edge exhibit the value at one object of
  a right adjoint of a monoidal functor.
* `InfinityCat.IsIntegralTransform`: a functor from `E` to the linear functors from `B` to `C`
  is the integral transform.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

namespace DeltaN

/-- The inclusion of `[1]` into `[n + 2]` at the last two vertices, natural in `[n]`. -/
def lastInterval : (Functor.const (DeltaN.{u} 1)).obj (corolla.{u} 1) ⟶
    addMarked.{u} ⋙ addMarked.{u} where
  app X := fun k => SimplexCategory.mkHom (n := 1) (m := (X.shape k).len + 2)
    ⟨fun i => if i = 0 then (Fin.last ((X.shape k).len + 1)).castSucc else Fin.last _,
      fun i j h => by
        fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at h ⊢⟩
  naturality X Y f := funext fun k => by
    ext i : 3
    change (if i = 0 then (Fin.last ((Y.shape k).len + 1)).castSucc else Fin.last _) =
      (SimplexCategory.addTop.map (SimplexCategory.addTop.map (f k))).toOrderHom
        (if i = 0 then (Fin.last ((X.shape k).len + 1)).castSucc else Fin.last _)
    fin_cases i
    · refine Eq.trans ?_ (SimplexCategory.addTop_map_apply_castSucc
        (SimplexCategory.addTop.map (f k)) (Fin.last _)).symm
      rw [SimplexCategory.addTop_map_apply_last]
      rfl
    · exact (SimplexCategory.addTop_map_apply_last _).symm

end DeltaN

namespace NDelta

/-- The map that sends a vertex `[n]` of `N(Δᵒᵖ)` to the edge from `[n + 2]` to `[1]` given by
the last two vertices, which keeps the last entry. -/
noncomputable def lastIntervalArrow :
    NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  MonoidalClosed.curry
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫
      nerveHomotopy (NatTrans.op DeltaN.lastInterval :
        (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _))

end NDelta

variable {A B C E : SSet.{u}}

/-- The squares of an integral transform: an object over `[n]` is a coCartesian square of
families of `E` over `[n + 2]`, over `[n + 1]` with the last entry left out, over `[n + 1]`
with the last two entries tensored, and over `[n]`, with a coCartesian edge from the family
over `[n + 2]` to its last entry, the kernel. -/
noncomputable abbrev transformSquares (qE : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  pullback
    ((coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
    (CartesianMonoidalCategory.lift
      (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
      (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow))

/-- The edge that forgets the marked object from the family with the kernel left out, and the
kernel. -/
noncomputable def transformSquares.inputs (qE : E ⟶ NDelta.{u} 1) :
    transformSquares qE ⟶ (ihom (Δ[1] : SSet.{u})).obj E ⊗ E :=
  CartesianMonoidalCategory.lift
    (pullback.snd _ _ ≫ (selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE))
    (pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ arrowEnd E 1)

/-- The family in which the marked object is tensored with the kernel, as an object of `E`
tensored over itself. -/
noncomputable def transformSquares.output (qE : E ⟶ NDelta.{u} 1) :
    transformSquares qE ⟶ (selfTensored qE : SSet.{u}) :=
  pullback.snd _ _ ≫ selfTensored.toOperad (selfTensored.toBase qE)

variable {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}

/-- An edge `e` of `E` exhibits the object `c` of `C` as the value at the end of `e` of a right
adjoint of `hC` on underlying infinity-categories: `e` is an edge of the underlying
infinity-category from the image of `c`, and `(c, e)` is terminal among the objects of `C`
with an edge from their image to that end.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.284.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Lemma 5.2.4.1; Proposition 5.2.4.2
Convention: the usual slice over an object is taken in its fat form; the monoidal functor enters only through its map of underlying infinity-categories, the fibres over `[1]`. -/
def IsRightAdjointValue (hC : C ⟶ E) (h : hC ≫ qE = qC) (c : C _⦋0⦌) (e : E _⦋1⦌) : Prop :=
  ∃ (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
    (z : (pullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})))
      (fibreMap hC h (NDelta.corolla 1)) : SSet.{u}) _⦋0⦌),
    SSet.IsHomTerminal _ z ∧
    ((pullback.snd (altSliceOver.forget _) (fibreMap hC h (NDelta.corolla 1))).app _ z).1 = c ∧
    yonedaEquiv
        (CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
              (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          ((pullback.fst (altSliceOver.forget _) (fibreMap hC h (NDelta.corolla 1))).app _ z).1.1 ≫
            (deltaUnderlying 1 qE).ι) = e

variable (p : A ⟶ NDelta.{u} 1) (qB : B ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C) (hB : B ⟶ E)

/-- The objects of `B` as tensored over `A`, with an object of `E`, and a coCartesian square on
their images. -/
noncomputable abbrev transformData (qE : E ⟶ NDelta.{u} 1) : SSet.{u} :=
  pullback
    ((leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
      (deltaUnderlying 1 qE).ι)
    (transformSquares.inputs qE)

/-- Let `hB : B ⟶ E` and `hC : C ⟶ E` be monoidal functors that agree on `A`, through
`f : A ⟶ B` and `g : A ⟶ C`.  A map `Φ` from the underlying infinity-category of `E` to the
colimit-preserving `A`-linear functors from `B` to `C` is the *integral transform* if, in
families over `A`, there is a transformation `ε` from `hC (Φ K b)` to `hB b ⊗ K`, natural in
`K` and in `b` and lying over the identities of `A`, whose component at each `K` and `b`
exhibits `Φ K b` as the value at `hB b ⊗ K` of a right adjoint of `hC`.  For stacks `X` and
`X'` over `Y` take for `A`, `B`, `C`, `E` the sheaves on `Y`, `X`, `X'` and `X ×_Y X'`, for `f`,
`g`, `hB`, `hC` the four pullbacks and for `K` the kernel: this is `K ↦ (M ↦ p₂_* (p₁^* M ⊗ K))`,
with the linearity over sheaves on `Y` that the projection formula expresses.

See more: ben-zvi-francis-nadler-integral-transforms p.34
Convention: a generalisation: monoidal functors f, g, hB, hC, hB∘f = hC∘g (required) for the source's pullbacks among QC(Y), QC(X), QC(X′), QC(X×_Y X′); p, qB, qC, qE any maps; M is an object K of E, tensored on the right; f̃_*, its linearity: hC's right adjoint, counit ε, up to equivalence; small: w-small. -/
def IsIntegralTransform (hC : C ⟶ E) (h : hC ≫ qE = qC)
    (Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)) : Prop :=
  IsMonoidalFunctor p qB f ∧ IsMonoidalFunctor p qC g ∧ IsMonoidalFunctor qB qE hB ∧
    IsMonoidalFunctor qC qE hC ∧ f ≫ hB = g ≫ hC ∧
    ∃ ε : transformData qB f hB qE ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u}),
      ι₀ ≫ ε ≫ (selfTensored qE).ι =
          pullback.fst _ _ ≫ MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫
            leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC ∧
        ι₁ ≫ ε = pullback.snd _ _ ≫ transformSquares.output qE ∧
        ε ≫ selfTensored.toOperad qE =
          fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toOperad qE ∧
        ∀ z : (transformData qB f hB qE) _⦋0⦌,
          (selfTensored.toBase qE).app _
              ((transformSquares.output qE).app _ ((pullback.snd _ _ :
                transformData qB f hB qE ⟶ transformSquares qE).app _ z)) =
              NDelta.pt (fun _ => ⦋0⦌) →
            IsRightAdjointValue hC h
              ((leftModuleOfFunctor.source qC g).app _
                ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _
                  ((pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ z)))
              (yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ ε ≫
                selfTensored.source qE))

end InfinityCat
