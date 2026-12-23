import Canon.DerivedGeometry.DG.AlgebraVertex
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.EquivalentEdges
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap

/-!
# Checks of the object of a semifree algebra

Every object of the infinity-category is that of exactly one semifree algebra, and the edges
between two objects are the maps of dg algebras, with their identities and composites.  Over a
`ℚ`-algebra two objects are equivalent exactly when a map of their algebras is bijective on
homology, and the animated algebra of the object has the homology of the algebra as its homotopy
groups.  The ground algebra gives the ground vertex, and the polynomials in one variable another.
-/

namespace DerivedGeometry.AlgebraVertexSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open SSet.Truncated (HomotopyCategory)

variable {k : Type u} [CommRing k]

/-- The vertex of the ground algebra. -/
theorem algebraVertex_ground :
    algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ = groundVertex k :=
  rfl

/-- The vertex determines the algebra. -/
theorem algebraVertex_injective :
    Function.Injective (algebraVertex (k := k)) := fun _ _ h =>
  congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) h

/-- Every object of the infinity-category is that of a semifree algebra. -/
theorem algebraVertex_surjective : Function.Surjective (algebraVertex (k := k)) := fun v =>
  ⟨_, (CoherentNerve.eq_vertexOf_obj (C := (semifreeAlgebras k).Obj) v).symm⟩

/-- The ground algebra and the polynomials in one variable have different vertices: the variable
is no scalar. -/
theorem algebraVertex_polynomial_ne_ground [Nontrivial k] :
    algebraVertex (polynomialDGAlgebra k 1) ≠
      algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ := fun h => by
  have hs : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      R = ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ →
        Function.Surjective (algebraMap k R.1.obj.carrier) := by
    rintro R rfl
    exact fun x => ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := hs _ (algebraVertex_injective h) (MvPolynomial.X (0 : Fin 1))
  have hc' : (MvPolynomial.C c : MvPolynomial (Fin 1) k) = MvPolynomial.X 0 := hc
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1)) hc'
  rw [MvPolynomial.coeff_C, if_neg (by simp [eq_comm]), MvPolynomial.coeff_X] at h1
  exact zero_ne_one (h1.trans (if_pos rfl))

/-- **The edges are the maps of dg algebras.**  The maps from `R` to `S` are in bijection with the
edges from the object of `R` to that of `S`; an identity gives the degenerate edge, and a
composite is the third side of a triangle on its factors. -/
theorem exists_edgeEquiv :
    ∃ F : ∀ R S : {R : CommDGAlgCat.{u} k // IsSemifree R},
        (R.1 ⟶ S.1) ≃ SSet.Edge (algebraVertex R) (algebraVertex S),
      (∀ R, F R R (𝟙 R.1) = SSet.Edge.id (algebraVertex R)) ∧
        ∀ R S T (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1),
          Nonempty (SSet.Edge.CompStruct (F R S φ) (F S T ψ) (F R T (φ ≫ ψ))) := by
  refine ⟨fun R S => Equiv.ofBijective (fun φ => edgeOfHom R S (homOfMap φ))
    ⟨fun φ ψ h => ?_, fun e => ?_⟩, fun R => ?_, fun R S T φ ψ => ?_⟩
  · have h' := CoherentNerve.ofNerve_app_injective (semifreeAlgebras k).Obj (op ⦋1⦌)
      (congrArg SSet.Edge.edge h)
    have h'' : homOfMap (X := R) (Y := S) φ = homOfMap ψ := eq_of_heq
      (congr_arg_heq (fun x : ComposableArrows (semifreeAlgebras k).Obj 1 => x.hom) h')
    exact (underlyingAlgMap_algebraMapHom φ).symm.trans
      ((congrArg underlyingAlgMap h'').trans (underlyingAlgMap_algebraMapHom ψ))
  · obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq e
    obtain ⟨φ, rfl⟩ := exists_homOfMap_eq f
    exact ⟨φ, rfl⟩
  · exact (congrArg (edgeOfHom R R) homOfMap_id).trans (edgeOfHom_id R)
  · let μ := CoherentNerve.ofNerve (semifreeAlgebras k).Obj
    have h : edgeOfHom R T (homOfMap (φ ≫ ψ)) =
        edgeOfHom R T (homOfMap (X := R) (Y := S) φ ≫ homOfMap (X := S) (Y := T) ψ) :=
      congrArg (edgeOfHom R T) (homOfMap_comp φ ψ)
    refine ⟨SSet.Edge.CompStruct.mk (μ.app (op ⦋2⦌) (ComposableArrows.mk₂
      (homOfMap (X := R) (Y := S) φ) (homOfMap (X := S) (Y := T) ψ))) ?_ ?_ ?_⟩
    · exact (SSet.δ_naturality_apply μ 2 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ _))
    · exact (SSet.δ_naturality_apply μ 0 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ _))
    · exact ((SSet.δ_naturality_apply μ 1 _).symm.trans
        (congrArg (μ.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq _ _))).trans
          (congrArg SSet.Edge.edge h).symm

section Rational

variable [Algebra ℚ k]

/-- Over a `ℚ`-algebra two objects are equivalent exactly when there is a map between their
algebras that is bijective on homology. -/
theorem exists_isInvertibleEdge_iff (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (∃ e : SSet.Edge (algebraVertex R) (algebraVertex S), IsInvertibleEdge e) ↔
      ∃ f : R.1 ⟶ S.1, IsHomologyBijective f := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨f, hf⟩ => ⟨_, hf.isInvertibleEdge⟩⟩
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class e).1 he
  obtain ⟨a, ha, -⟩ := exists_isHomologyBijective_of_iso (X := R) (Y := S) (@asIso _ _ _ _ _ this)
  exact ⟨a, ha⟩

/-- Over a `ℚ`-algebra the homotopy groups of the animated algebra of the object are the homology
groups of the algebra. -/
theorem nonempty_homotopyGroup_equiv (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : ℕ) :
    Nonempty (R.1.homologyModule (n : ℤ) ≃+ animatedAlgebras.homotopyGroup n
      ((toAnimated k).app (op ⦋0⦌) (algebraVertex R)) (0 : Fin 1)) :=
  ⟨homotopyGroupEquiv (m := op ⦋0⦌) (algebraVertex R) (0 : Fin 1) n⟩

end Rational

end DerivedGeometry.AlgebraVertexSanity
