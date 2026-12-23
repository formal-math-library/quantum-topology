import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Checks of the discrete embedding of commutative algebras

An algebra goes to its discrete animated algebra: maps from `k[x₁, …, x_n]` to `A` are the
`n`-tuples in `A`, they form a discrete space, and polynomials act on them by evaluation.  A map of
algebras acts by composition with the points, and algebras with different points have different
images.  The embedding is fully faithful, its essential image are the animated algebras with
discrete values, and `π₀` is its left adjoint.
-/

namespace DerivedGeometry.DiscreteAlgebrasSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

variable (k : Type u) [CommRing k]

/-- The image of an algebra is its discrete animated algebra. -/
theorem ofAlgebraFunctor_vertex (A : CommAlgCat.{u} k) :
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)).1 =
      (animatedAlgebras.ofAlgebra A).1 := by
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex ?_)
  exact (homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k A)

/-- Maps from `k[x₁, …, x_n]` to `A` are `n`-tuples in `A`: the spaces of the image of `A` are the
discrete sets of tuples, and a map of polynomial algebras acts by evaluating its polynomials. -/
theorem exists_tuples_equiv (A : CommAlgCat.{u} k) :
    let p := SSet.homOfVertex ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)).1
    ∃ e : ∀ (R : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ),
        (spaceAt p R).obj d ≃ (Fin R.arity → A),
      (∀ R {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (v : (spaceAt p R).obj d),
        e R d' ((spaceAt p R).map θ v) = e R d v) ∧
      ∀ {R S : PolynomialAlgebraCat k} (f : R.Ring →ₐ[k] S.Ring) d (v : (spaceAt p S).obj d) i,
        e R d ((spaceMap p (show R ⟶ S from f)).app d v) i =
          MvPolynomial.aeval (e S d v) (f (MvPolynomial.X i)) := by
  intro p
  have h : p = spacesOfFunctor (pointsFunctor (k := k) A) :=
    (homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k A)
  clear_value p
  subst h
  refine ⟨fun R d =>
    { toFun := fun φ i => (show R.Ring →ₐ[k] A from φ) (MvPolynomial.X i)
      invFun := fun v => (MvPolynomial.aeval v : R.Ring →ₐ[k] A)
      left_inv := fun φ => MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
      right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i }, fun R d d' θ v => rfl,
    fun {R S} f d v i => ?_⟩
  rw [spaceMap_spacesOfFunctor]
  exact (AlgHom.congr_fun (MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X _ j :
    MvPolynomial.aeval (fun j => (show S.Ring →ₐ[k] A from v) (MvPolynomial.X j)) =
      (show S.Ring →ₐ[k] A from v)) (f (MvPolynomial.X i))).symm

/-- At a polynomial algebra a map of algebras acts by composition with the points. -/
theorem edge_acts_by_composition (R : PolynomialAlgebraCat k) {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (φ : R.Ring →ₐ[k] A) :
    let e : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ := (algebraPointsMap k).app (op ⦋1⦌)
      ((opEdge (𝟙 R), ComposableArrows.mk₁ f) :
        (opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋1⦌)
    (SSet.infinityCategoryOfSpaces.edgeMap e).app (op ⦋0⦌) (show (SSet.simplexSpace e 0) _⦋0⦌ from φ) =
      (show (SSet.simplexSpace e 1) _⦋0⦌ from f.hom.comp φ) := by
  intro e
  let x : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1 := opEdge (𝟙 R)
  let y : ComposableArrows (CommAlgCat.{u} k) 1 := ComposableArrows.mk₁ f
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ Functor.prod' x y ⋙ algebraPoints k)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [CoherentNerve.underlying_map] at h
  rw [SSet.infinityCategoryOfSpaces.edgeMap]
  have h' := congrArg InducedCategory.Hom.hom h
  exact (congrArg (fun g => g.app (op ⦋0⦌) φ) h').trans rfl

/-- A map `f : A ⟶ B` of algebras goes to the edge of animated algebras that at `R` composes the
maps from `R` to `A` with `f`. -/
theorem image_edge_acts_by_composition (R : PolynomialAlgebraCat k) {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (φ : R.Ring →ₐ[k] A) :
    let e : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ :=
      (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex R)).app (op ⦋1⦌)
        ((animatedAlgebras.ι k).app (op ⦋1⦌)
          ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    ∃ (h : (R.Ring →ₐ[k] A) = (SSet.simplexSpace e 0) _⦋0⦌)
      (h' : (SSet.simplexSpace e 1) _⦋0⦌ = (R.Ring →ₐ[k] B)),
      cast h' ((SSet.infinityCategoryOfSpaces.edgeMap e).app (op ⦋0⦌) (cast h φ)) =
        f.hom.comp φ := by
  intro e
  have he : e = (algebraPointsMap k).app (op ⦋1⦌)
      ((opEdge (𝟙 R), ComposableArrows.mk₁ f) :
        (opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋1⦌) := by
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.curry_comp_evalAt (algebraPointsMap k) (opVertex _)) (op ⦋1⦌)) _) ?_
    refine congrArg (fun x => (algebraPointsMap k).app (op ⦋1⦌)
      ((x, ComposableArrows.mk₁ f) : (opIndex (PolynomialAlgebraCat k) ⊗
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl (by simp [opEdge]; rfl)
  clear_value e
  subst he
  exact ⟨rfl, rfl, edge_acts_by_composition k R f φ⟩

/-- Algebras embed fully faithfully: maps of animated algebras between the images of `A` and `B`
are the maps of algebras from `A` to `B`. -/
theorem isFullyFaithful_embedding :
    InfinityCat.IsFullyFaithful (animatedAlgebras.ofAlgebraFunctor k) :=
  isFullyFaithful_ofAlgebraFunctor k

/-- The animated algebras equivalent to the image of an algebra are those with discrete values. -/
theorem essentialImage_embedding :
    InfinityCat.essentialImage (animatedAlgebras.ofAlgebraFunctor k) =
      InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k) :=
  essentialImage_ofAlgebraFunctor k

/-- The ring of connected components is left adjoint to the embedding. -/
theorem exists_adjunction_components :
    ∃ (hA : SSet.Quasicategory (animatedAlgebras k))
      (hB : SSet.Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1})),
      Nonempty (InfinityCat.Adjunction (C := ⟨animatedAlgebras k, hA⟩)
        (D := ⟨nerve (CommAlgCat.{u} k), hB⟩)
          (InducedCategory.homMk (animatedAlgebras.piZero k))
          (InducedCategory.homMk (animatedAlgebras.ofAlgebraFunctor k))) :=
  exists_adjunction_piZero k

/-- A non-example of a constant embedding: the rationals and the zero algebra have different
images, as they have different points on the affine line. -/
theorem rationals_ne_zero_algebra :
    ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌) (ComposableArrows.mk₀
        (CommAlgCat.of ℚ ℚ) : (nerve (CommAlgCat.{0} ℚ) : SSet.{1}) _⦋0⦌)).1 ≠
      ((animatedAlgebras.ofAlgebraFunctor ℚ).app (op ⦋0⦌) (ComposableArrows.mk₀
        (CommAlgCat.of ℚ PUnit.{1}) : (nerve (CommAlgCat.{0} ℚ) : SSet.{1}) _⦋0⦌)).1 := by
  rw [ofAlgebraFunctor_vertex, ofAlgebraFunctor_vertex]
  intro h
  have h₁ : spacesOfFunctor (pointsFunctor (k := ℚ) ℚ) =
      spacesOfFunctor (pointsFunctor (k := ℚ) PUnit.{1}) := SSet.diagramVertex_injective h
  have h₂ : spaceAt (spacesOfFunctor (pointsFunctor (k := ℚ) ℚ)) ⟨1⟩ =
      spaceAt (spacesOfFunctor (pointsFunctor (k := ℚ) PUnit.{1})) ⟨1⟩ := by rw [h₁]
  have h₃ : Subsingleton ((spaceAt (spacesOfFunctor (pointsFunctor (k := ℚ) ℚ)) ⟨1⟩) _⦋0⦌) := by
    rw [h₂]
    exact inferInstanceAs (Subsingleton (PolynomialAlgebraCat.Ring (k := ℚ) ⟨1⟩ →ₐ[ℚ] PUnit.{1}))
  have h₄ : (MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℚ)) :
      PolynomialAlgebraCat.Ring (k := ℚ) ⟨1⟩ →ₐ[ℚ] ℚ) = MvPolynomial.aeval (fun _ => 1) :=
    h₃.elim _ _
  simpa using AlgHom.congr_fun h₄ (MvPolynomial.X 0)

end DerivedGeometry.DiscreteAlgebrasSanity
