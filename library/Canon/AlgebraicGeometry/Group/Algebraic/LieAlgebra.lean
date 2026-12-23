import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra.Commutator

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracket

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

variable {K : Type u} [Field K]

section

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The Lie ring `Lie(G)` of a linear group `G`: the sum of tangent vectors at `1`, and the
bracket `⁅X, Y⁆`, the `ε₁ε₂`-part of the commutator of `X` and `Y` in `G(K[ε₁, ε₂])`.
See also `adHocAgrees` and `tangentInjective`.
See more: clay-harmonic-analysis-trace-formula, §3.
See more: getz-hahn, p. 10, unnumbered.
Catalogue: nt-con-lie-algebra-structure-on-the-lie-algebra-of-a-linear-algebraic-group. -/
@[instance_reducible]
def lieRingLinear (hG : IsLinear G) : LieRing (LieVec G) :=
  { (inferInstance : AddCommGroup (LieVec G)) with
    bracket := fun v w => toVec (bracket G (ofVec v) (ofVec w))
    add_lie := fun x y z => congrArg toVec
      ((lieLinear G hG (bracket G) (isCommutatorBracket_bracket G)).mul_left
        (ofVec x) (ofVec y) (ofVec z))
    lie_add := fun x y z => congrArg toVec
      ((lieLinear G hG (bracket G) (isCommutatorBracket_bracket G)).mul_right
        (ofVec x) (ofVec y) (ofVec z))
    lie_self := fun x => congrArg toVec
      ((lieLinear G hG (bracket G) (isCommutatorBracket_bracket G)).self (ofVec x))
    leibniz_lie := fun x y z => congrArg toVec
      ((lieLinear G hG (bracket G) (isCommutatorBracket_bracket G)).leibniz
        (ofVec x) (ofVec y) (ofVec z)) }

/-- The `K`-Lie algebra `Lie(G)` of a linear group `G`: the `K`-vector space of tangent vectors
at `1` (`c • X` is `X` pushed along `ε ↦ cε`) with the commutator bracket.
See more: clay-harmonic-analysis-trace-formula, §3, prose.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-con-lie-algebra-structure-on-the-lie-algebra-of-a-linear-algebraic-group. -/
@[instance_reducible]
def lieAlgebraLinear (hG : IsLinear G) :
    letI := lieRingLinear G hG
    LieAlgebra K (LieVec G) :=
  letI := lieRingLinear G hG
  { toModule := instModuleLieVec G
    lie_smul := fun c x y => congrArg toVec
      ((lieLinear G hG (bracket G) (isCommutatorBracket_bracket G)).smul_right
        c (ofVec x) (ofVec y)) }

/-- The Lie algebra `Lie(G)` of a linear group `G`, as an object of `LieAlgCat K`.
See more: getz-hahn, p. 10, prose, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §3, prose.
Catalogue: nt-con-lie-algebra-structure-on-the-lie-algebra-of-a-linear-algebraic-group. -/
def lieAlgCat (hG : IsLinear G) : LieAlgCat.{u} K :=
  letI := lieRingLinear G hG
  letI := lieAlgebraLinear G hG
  LieAlgCat.of K (LieVec G)

/-- `Ad g` (the standing `adjoint G g`) as an automorphism of the Lie algebra `Lie(G)` of a
linear group `G`: it is `K`-linear and keeps the bracket; its inverse is `Ad g⁻¹`.
See more: clay-harmonic-analysis-trace-formula, §3, prose.
Catalogue: nt-def-adjoint-representation. -/
def adjointLieEquiv (hG : IsLinear G) (g : G.obj (.of K K)) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    LieVec G ≃ₗ⁅K⁆ LieVec G :=
  letI := lieRingLinear G hG
  letI := lieAlgebraLinear G hG
  { adjointLinear G g with
    map_lie' := fun {x y} => congrArg toVec
      (adjoint_bracket G (isCommutatorBracket_bracket G) g (ofVec x) (ofVec y)) }

end

/-- The differential `dφ : Lie(G) → Lie(H)` of a morphism of linear groups, a morphism of
Lie algebras.
See more: clay-harmonic-analysis-trace-formula, §3, prose.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
def differentialLieHom {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]
    (hG : IsLinear G) (hH : IsLinear H) (φ : G ⟶ H) : lieAlgCat G hG ⟶ lieAlgCat H hH :=
  letI := lieRingLinear G hG
  letI := lieAlgebraLinear G hG
  letI := lieRingLinear H hH
  letI := lieAlgebraLinear H hH
  LieAlgCat.ofHom
    { differentialLinear φ with
      map_lie' := fun {x y} => congrArg toVec
        (differential_bracket φ (isCommutatorBracket_bracket G) (isCommutatorBracket_bracket H)
          (ofVec x) (ofVec y)) }

/-- The functor `Lie : LAG_K ⥤ LieAlgCat K`: a linear algebraic group goes to its Lie algebra,
a morphism to its differential.
See more: getz-hahn, p. 10, prose, unnumbered.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
def lieFunctor : LinearAlgebraicGroupCat K ⥤ LieAlgCat.{u} K where
  obj X :=
    haveI := X.property.fst
    lieAlgCat X.obj X.property.snd
  map {X Y} f :=
    haveI := X.property.fst
    haveI := Y.property.fst
    differentialLieHom X.property.snd Y.property.snd f.hom
  map_id X := by
    have := X.property.fst
    rfl
  map_comp {X Y Z} f g := by
    have := X.property.fst
    have := Y.property.fst
    have := Z.property.fst
    rfl

end AlgebraicGeometry.AffineGroupScheme.LieBracket
