import Canon.AlgebraicGeometry.Group.Algebraic.AdjointRepresentation
import Canon.AlgebraicGeometry.Group.Algebraic.LieAlgebra
import Canon.Models.LieAlgebraGL2

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.LieBracketExample

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme.LieBracket LieAlgebraGL2
open scoped DiagonalTorusGL TensorProduct

/-- The Lie ring `Lie(GL_{ℚ²})`, bracket `XY − YX`. -/
@[instance_reducible]
def lieRingGL2Rat : LieRing (LieVec (GL2 ℚ)) := lieRingLinear (GL2 ℚ) (isLinear_GL2 ℚ)

/-- The `ℚ`-Lie algebra `Lie(GL_{ℚ²}) = gl₂(ℚ)`. -/
@[instance_reducible]
def lieAlgebraGL2Rat :
    letI := lieRingGL2Rat
    LieAlgebra ℚ (LieVec (GL2 ℚ)) :=
  lieAlgebraLinear (GL2 ℚ) (isLinear_GL2 ℚ)

/-- The object `gl₂(ℚ)` of `LieAlgCat ℚ`. -/
def lieAlgCatGL2Rat : LieAlgCat.{0} ℚ := lieAlgCat (GL2 ℚ) (isLinear_GL2 ℚ)

/-- `Ad 1` on `gl₂(ℚ)`, the identity Lie automorphism. -/
def adjointLieEquivGL2RatOne :
    letI := lieRingGL2Rat
    letI := lieAlgebraGL2Rat
    LieVec (GL2 ℚ) ≃ₗ⁅ℚ⁆ LieVec (GL2 ℚ) :=
  adjointLieEquiv (GL2 ℚ) (isLinear_GL2 ℚ) 1

/-- `d(id)` on `gl₂(ℚ)`, a morphism of `LieAlgCat ℚ`. -/
def differentialLieHomGL2RatId : lieAlgCatGL2Rat ⟶ lieAlgCatGL2Rat :=
  differentialLieHom (isLinear_GL2 ℚ) (isLinear_GL2 ℚ) (𝟙 (GL2 ℚ))

/-- `Ad g` on `gl₂(ℚ)` at the unipotent point `g = [[1, 1], [0, 1]]`: not the identity. -/
def adjointLieEquivGL2RatUnipotent :
    letI := lieRingGL2Rat
    letI := lieAlgebraGL2Rat
    LieVec (GL2 ℚ) ≃ₗ⁅ℚ⁆ LieVec (GL2 ℚ) :=
  adjointLieEquiv (GL2 ℚ) (isLinear_GL2 ℚ) (unipotent ℚ)

/-- `d(Int_g)` on `gl₂(ℚ)`, the differential of the inner automorphism of `GL_{ℚ²}` by
`g = [[1, 1], [0, 1]]`: a morphism of `LieAlgCat ℚ` that is not the identity. -/
def differentialLieHomGL2RatInnerAut : lieAlgCatGL2Rat ⟶ lieAlgCatGL2Rat :=
  differentialLieHom (isLinear_GL2 ℚ) (isLinear_GL2 ℚ) (innerAut (GL2 ℚ) (unipotent ℚ))

/-- The functor `Lie : LAG_ℚ ⥤ LieAlgCat ℚ`. -/
def lieFunctorRat : LinearAlgebraicGroupCat ℚ ⥤ LieAlgCat.{0} ℚ := lieFunctor

/-- The vector `1 + εX` of `gl₂(K) = Lie(GL_{K²})`, for an endomorphism `X` of `K²`: the point
`1 + εX` of `GL_{K²}(K[ε])`, with inverse `1 − εX`, lies over `1`. -/
def glVec (K : Type) [Field K] (X : Module.End K (Fin 2 → K)) : LieVec (GL2 K) :=
  toVec ⟨⟨1 + (DualNumber.eps : DualNumber K) • X.baseChange (DualNumber K),
    1 - (DualNumber.eps : DualNumber K) • X.baseChange (DualNumber K),
    (glMk X).1.val_inv, (glMk X).1.inv_val⟩, (glMk X).2⟩

/-- The bracket of `Lie(G)` is the built commutator bracket: `⁅X, Y⁆` is the `ε₁ε₂`-part of
`X(ε₁) Y(ε₂) X(ε₁)⁻¹ Y(ε₂)⁻¹`.
Catches a bracket other than the commutator.
Catalogue: nt-con-lie-algebra-structure-on-the-lie-algebra-of-a-linear-algebraic-group. -/
theorem lie_toVec {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (x y : lieAlgebra G) :
    letI := lieRingLinear G hG
    ⁅toVec x, toVec y⁆ = toVec (bracket G x y) := rfl

/-- The source's first example at `GL_{K²}`: read in `gl(K²)`, the bracket is `XY − YX`.
Catches a bracket other than `XY − YX`, such as the zero bracket.
Catalogue: nt-con-lie-algebra-structure-on-the-lie-algebra-of-a-linear-algebraic-group. -/
theorem lieAlgebraToEnd_lie_GL2 (K : Type) [Field K] (x y : lieAlgebra (GL2 K)) :
    letI := lieRingLinear (GL2 K) (isLinear_GL2 K)
    Representation.lieAlgebraToEnd (𝟙 (GL2 K)) (ofVec ⁅toVec x, toVec y⁆) =
      ⁅Representation.lieAlgebraToEnd (𝟙 (GL2 K)) x,
        Representation.lieAlgebraToEnd (𝟙 (GL2 K)) y⁆ := by
  change Representation.lieAlgebraToEnd (𝟙 (GL2 K)) (bracket (GL2 K) x y) = _
  rw [bracket_GL2]
  exact lieAlgebraToEnd_id_glBracket x y

/-- Separation: `gl₂(K)` through the functor `Lie` is not abelian, `⁅E₀₁, E₁₀⁆ ≠ 0`.
Catches the zero bracket.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem lieFunctor_GL2_nontrivial (K : Type) [Field K] :
    ∃ v w : (lieFunctor.obj (gl2Obj K) : Type), ⁅v, w⁆ ≠ 0 :=
  ⟨toVec (glMk (e01 K)), toVec (glMk (e10 K)), fun h =>
    bracket_GL2_ne_one K (toVec_injective (GL2 K) h)⟩

/-- `Ad g` on `Lie(G)` is the standing `adjoint G g`, conjugation by the image of `g` in
`G(K[ε])`.
Catches `Ad g` taken at `g⁻¹`: then `Ad g⁻¹ = Ad g` for every `g`, false at
`g = [[1, ½], [0, 1]]` in `GL_{ℚ²}`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_apply {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (g : G.obj (.of K K))
    (x : lieAlgebra G) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    adjointLieEquiv G hG g (toVec x) = toVec (adjoint G g x) := rfl

/-- The linear part of `Ad g` is `adjointLinearHom G g`.
Catalogue: nt-def-adjoint-representation. -/
theorem toLinearEquiv_adjointLieEquiv {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (g : G.obj (.of K K)) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    (adjointLieEquiv G hG g).toLinearEquiv = adjointLinearHom G g := rfl

/-- Degenerate case: `Ad 1` is the identity Lie automorphism.
Catches an `Ad` that is not the identity at `g = 1`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_one {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    adjointLieEquiv G hG 1 = LieEquiv.refl := by
  let _ := lieRingLinear G hG
  let _ := lieAlgebraLinear G hG
  refine LieEquiv.ext fun v => ?_
  change toVec (adjoint G 1 (ofVec v)) = v
  rw [map_one]
  rfl

/-- `Ad (g h)` is `Ad h` followed by `Ad g`: `Ad` is a homomorphism to the Lie automorphisms.
Catches `Ad g` taken at `g⁻¹` on a group whose `Ad` does not commute.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_mul {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (g h : G.obj (.of K K)) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    adjointLieEquiv G hG (g * h) = (adjointLieEquiv G hG h).trans (adjointLieEquiv G hG g) := by
  let _ := lieRingLinear G hG
  let _ := lieAlgebraLinear G hG
  refine LieEquiv.ext fun v => ?_
  change toVec (adjoint G (g * h) (ofVec v)) = toVec (adjoint G g (adjoint G h (ofVec v)))
  rw [map_mul]
  rfl

/-- `(Ad g)⁻¹ = Ad g⁻¹`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_symm {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (g : G.obj (.of K K)) :
    letI := lieRingLinear G hG
    letI := lieAlgebraLinear G hG
    (adjointLieEquiv G hG g).symm = adjointLieEquiv G hG g⁻¹ := by
  let _ := lieRingLinear G hG
  let _ := lieAlgebraLinear G hG
  refine LieEquiv.ext fun v => ?_
  have h : v = adjointLieEquiv G hG g (adjointLieEquiv G hG g⁻¹ v) := by
    have h1 := DFunLike.congr_fun (adjointLieEquiv_mul G hG g g⁻¹) v
    rw [mul_inv_cancel, adjointLieEquiv_one] at h1
    exact h1
  calc (adjointLieEquiv G hG g).symm v
      = (adjointLieEquiv G hG g).symm (adjointLieEquiv G hG g (adjointLieEquiv G hG g⁻¹ v)) :=
        congrArg _ h
    _ = adjointLieEquiv G hG g⁻¹ v := LieEquiv.symm_apply_apply _ _

/-- A computed value of `Ad` on `GL_{K²}`: at the point `g = 1 + E₀₁ = [[1, 1], [0, 1]]`, whose
inverse is `1 − E₀₁`, `Ad g` sends `1 + εX` to `1 + ε g X g⁻¹`, for every endomorphism `X` of
`K²`.
Catches `Ad g` taken at `g⁻¹`, which gives `g⁻¹ X g`, and a trivial `Ad`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_unipotent_glVec (K : Type) [Field K] (X : Module.End K (Fin 2 → K)) :
    letI := lieRingLinear (GL2 K) (isLinear_GL2 K)
    letI := lieAlgebraLinear (GL2 K) (isLinear_GL2 K)
    adjointLieEquiv (GL2 K) (isLinear_GL2 K) (unipotent K) (glVec K X) =
      glVec K ((1 + e01 K) * X * (1 - e01 K)) := by
  change toVec (adjoint (GL2 K) (unipotent K) (glMk X)) =
    toVec (glMk ((1 + e01 K) * X * (1 - e01 K)))
  refine congrArg toVec (Subtype.ext ?_)
  set u := ((GL2 K).map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom (unipotent K)
  change u * (glMk X).1 * u⁻¹ = (glMk ((1 + e01 K) * X * (1 - e01 K))).1
  rw [mul_inv_eq_iff_eq_mul]
  have hu : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u =
      1 + (e01 K).baseChange (DualNumber K) := by
    rw [unipotent_dualNumber_val K]
    exact congrArg (1 + ·)
      (one_smul (DualNumber K) ((e01 K).baseChange (DualNumber K)))
  have hx : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
      (glMk X).1 = 1 + (DualNumber.eps : DualNumber K) • X.baseChange (DualNumber K) := rfl
  have hz : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
      (glMk ((1 + e01 K) * X * (1 - e01 K))).1 =
      1 + (DualNumber.eps : DualNumber K) •
        ((1 + (e01 K).baseChange (DualNumber K)) * X.baseChange (DualNumber K) *
          (1 - (e01 K).baseChange (DualNumber K))) := by
    change 1 + (DualNumber.eps : DualNumber K) •
      ((1 + e01 K) * X * (1 - e01 K)).baseChange (DualNumber K) = _
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_mul, LinearMap.baseChange_add,
      LinearMap.baseChange_sub, LinearMap.baseChange_one]
  have ha : (e01 K).baseChange (DualNumber K) * (e01 K).baseChange (DualNumber K) = 0 := by
    rw [← LinearMap.baseChange_mul, e01_mul_self, LinearMap.baseChange_zero]
  have key : Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u *
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) (glMk X).1 =
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
        (glMk ((1 + e01 K) * X * (1 - e01 K))).1 *
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) u := by
    rw [hu, hx, hz]
    generalize (e01 K).baseChange (DualNumber K) = a at ha ⊢
    generalize X.baseChange (DualNumber K) = b
    calc (1 + a) * (1 + (DualNumber.eps : DualNumber K) • b)
        = (1 + a) + (DualNumber.eps : DualNumber K) • ((1 + a) * b) := by
          rw [mul_add, mul_one, mul_smul_comm]
      _ = (1 + a) + (DualNumber.eps : DualNumber K) • ((1 + a) * b * ((1 - a) * (1 + a))) := by
          rw [one_sub_mul_one_add a ha, mul_one]
      _ = (1 + (DualNumber.eps : DualNumber K) • ((1 + a) * b * (1 - a))) * (1 + a) := by
          rw [add_mul 1 ((DualNumber.eps : DualNumber K) • ((1 + a) * b * (1 - a))) (1 + a),
            one_mul, smul_mul_assoc, mul_assoc ((1 + a) * b) (1 - a) (1 + a)]
  exact Units.ext (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K))) key

/-- A signed value of the bracket of `gl₂(K) = Lie(GL_{K²})`, the Lie algebra on which `Ad`
acts: the bracket of `1 + εX` and `1 + εY` is `1 + ε(XY − YX)`, and `Ad g` at
`g = 1 + E₀₁` sends it to `1 + ε g (XY − YX) g⁻¹`.
Catches the zero bracket and the bracket `YX − XY` beneath `Ad`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquiv_unipotent_lie_glVec (K : Type) [Field K]
    (X Y : Module.End K (Fin 2 → K)) :
    letI := lieRingLinear (GL2 K) (isLinear_GL2 K)
    letI := lieAlgebraLinear (GL2 K) (isLinear_GL2 K)
    ⁅glVec K X, glVec K Y⁆ = glVec K (X * Y - Y * X) ∧
      adjointLieEquiv (GL2 K) (isLinear_GL2 K) (unipotent K) ⁅glVec K X, glVec K Y⁆ =
        glVec K ((1 + e01 K) * (X * Y - Y * X) * (1 - e01 K)) := by
  have h : letI := lieRingLinear (GL2 K) (isLinear_GL2 K)
      ⁅glVec K X, glVec K Y⁆ = glVec K (X * Y - Y * X) := by
    change toVec (bracket (GL2 K) (glMk X) (glMk Y)) = toVec (glMk (X * Y - Y * X))
    rw [bracket_GL2, glBracket, tangentEnd_glMk, tangentEnd_glMk, Ring.lie_def]
  refine ⟨h, ?_⟩
  rw [h]
  exact adjointLieEquiv_unipotent_glVec K (X * Y - Y * X)

/-- `Ad` is a morphism of algebraic groups: for an algebraic group `G` that is linear, the
component at `K` of the morphism of group functors `Ad : G ⟶ GL_{Lie G}`
(`AlgebraicGroup.adjointRep`) acts on `Lie G`, read as `1 ⊗ v` in `K ⊗_K Lie G`, by the Lie
automorphism `Ad g`.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointRep_app_adjointLieEquiv {K : Type u} [Field K]
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (hG : IsAlgebraicGroup G) (hL : IsLinear G) (g : G.obj (.of K K)) (v : LieVec G) :
    letI := lieRingLinear G hL
    letI := lieAlgebraLinear G hL
    Units.val (α := Module.End K (K ⊗[K] LieVec G))
        (((AlgebraicGroup.adjointRep hG).app (CommAlgCat.of K K)).hom g) ((1 : K) ⊗ₜ[K] v) =
      (1 : K) ⊗ₜ[K] adjointLieEquiv G hL g v :=
  AlgebraicGroup.adjointRep_app_one_tmul_lieEquiv hG hL g (ofVec v)

/-- Degenerate case: `d(id) = id`.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differentialLieHom_id {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) :
    differentialLieHom hG hG (𝟙 G) = 𝟙 (lieAlgCat G hG) := rfl

/-- `d(φ ≫ ψ) = dφ ≫ dψ`.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differentialLieHom_comp {K : Type u} [Field K] {G H L : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]
    [(L ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (hH : IsLinear H)
    (hL : IsLinear L) (φ : G ⟶ H) (ψ : H ⟶ L) :
    differentialLieHom hG hL (φ ≫ ψ) = differentialLieHom hG hH φ ≫ differentialLieHom hH hL ψ :=
  rfl

/-- Separation for `Ad`: at `g = [[1, 1], [0, 1]]` in `GL_{ℚ²}`, `Ad g` is not the identity
Lie automorphism of `gl₂(ℚ)`; it moves `E₁₀`.
Catches a trivial `Ad` by a false statement, not by the shape of a proof.
Catalogue: nt-def-adjoint-representation. -/
theorem adjointLieEquivGL2RatUnipotent_ne_refl :
    letI := lieRingGL2Rat
    letI := lieAlgebraGL2Rat
    adjointLieEquivGL2RatUnipotent ≠ LieEquiv.refl := by
  let _ := lieRingGL2Rat
  let _ := lieAlgebraGL2Rat
  intro h
  have h1 : toVec (adjoint (GL2 ℚ) (unipotent ℚ) (glMk (e10 ℚ))) = toVec (glMk (e10 ℚ)) :=
    DFunLike.congr_fun h (toVec (glMk (e10 ℚ)))
  exact adjoint_unipotent_glMk_e10 ℚ (toVec_injective (GL2 ℚ) h1)

/-- `dφ` on `Lie(G)` is the standing `differential φ`: the restriction of `φ(K[ε])`.
Catches a `dφ` other than the differential.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differentialLieHom_apply {K : Type u} [Field K] {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]
    (hG : IsLinear G) (hH : IsLinear H) (φ : G ⟶ H) (x : lieAlgebra G) :
    (differentialLieHom hG hH φ).hom (toVec x) = toVec (differential φ x) := rfl

/-- `d(Int_g) = Ad g`: the differential of the inner automorphism by `g ∈ G(K)`, read through the
standing `differential`, is the standing `adjoint G g`.
Catalogue: nt-def-adjoint-representation. -/
theorem differentialLieHom_innerAut {K : Type} [Field K] (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsLinear G) (g : G.obj (.of K K))
    (x : lieAlgebra G) :
    (differentialLieHom hG hG (innerAut G g)).hom (toVec x) = toVec (adjoint G g x) := by
  rw [differentialLieHom_apply, differential_innerAut]

/-- Separation for `dφ`: `d(Int_g)` at `g = [[1, 1], [0, 1]]` is not the identity of `gl₂(ℚ)`.
Catches a `dφ` that is the identity at `Int_g`; it is true of the zero `dφ`.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differentialLieHomGL2RatInnerAut_ne_id :
    differentialLieHomGL2RatInnerAut ≠ 𝟙 lieAlgCatGL2Rat := by
  intro h
  have h1 := congrArg (fun f : lieAlgCatGL2Rat ⟶ lieAlgCatGL2Rat =>
    f.hom (toVec (glMk (e10 ℚ)) : lieAlgCatGL2Rat)) h
  have h2 : toVec (adjoint (GL2 ℚ) (unipotent ℚ) (glMk (e10 ℚ))) = toVec (glMk (e10 ℚ)) :=
    (differentialLieHom_innerAut (GL2 ℚ) (isLinear_GL2 ℚ) (unipotent ℚ) _).symm.trans h1
  exact adjoint_unipotent_glMk_e10 ℚ (toVec_injective (GL2 ℚ) h2)

/-- The stage A statements of the header, by name, with the terms that prove them. -/
example (K : Type u) [Field K] :
    VectorSpaceStatement (K := K) ∧ BracketExistsUniqueStatement (K := K) ∧
    TangentInjectiveStatement (K := K) ∧ AdHocAgreesStatement (K := K) ∧
    LieLinearStatement (K := K) ∧ AdjointBracketStatement (K := K) ∧
    DifferentialBracketStatement (K := K) ∧ AdjointSMulStatement (K := K) ∧
    DifferentialSMulStatement (K := K) :=
  ⟨vectorSpaceStatement, bracketExistsUniqueStatement, tangentInjective, adHocAgrees, lieLinear,
    adjointBracketStatement, differentialBracketStatement, adjointSMulStatement,
    differentialSMulStatement⟩

/-- Separation for `dφ`: `d(Int_g)` at `g = [[1, 1], [0, 1]]` sends `E₁₀` to a nonzero vector of
`gl₂(ℚ)`; `Ad g` is an automorphism and `E₁₀ ≠ 0`.
Catches the zero `dφ` by a false statement.
Catalogue: nt-def-differential-of-a-lie-group-algebraic-group-homomorphism. -/
theorem differentialLieHomGL2RatInnerAut_e10_ne_zero :
    differentialLieHomGL2RatInnerAut.hom (toVec (glMk (e10 ℚ)) : lieAlgCatGL2Rat) ≠ 0 := by
  change toVec (adjoint (GL2 ℚ) (unipotent ℚ) (glMk (e10 ℚ))) ≠ 0
  intro h
  have h1 : adjoint (GL2 ℚ) (unipotent ℚ) (glMk (e10 ℚ)) = 1 :=
    toVec_injective (GL2 ℚ) (h.trans (toVec_one (GL2 ℚ)).symm)
  have h2 : glMk (e10 ℚ) = 1 := (MulEquiv.map_eq_one_iff _).mp h1
  exact adjoint_unipotent_glMk_e10 ℚ (h1.trans h2.symm)

end AlgebraicGeometry.AffineGroupScheme.LieBracketExample
