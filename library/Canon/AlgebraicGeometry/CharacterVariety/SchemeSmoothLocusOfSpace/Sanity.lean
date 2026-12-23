import Canon.AlgebraicGeometry.CharacterVariety.SchemeSmoothLocusOfSpace
import Canon.AlgebraicGeometry.CharacterVariety.Tangent.Sanity
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Sanity
import Canon.Lemmas.CharacterVariety.ProjectiveSpaceGroup

/-!
# Tests for `Canon.AlgebraicGeometry.CharacterVariety.SchemeSmoothLocusOfSpace`

`schemeSmoothCharacterLocusOfSpace Y G hG` is the set `X_G^s(Y)` of the points of the character
variety of `π₁(Y)` that are classes of scheme smooth representations `π₁(Y) → G`, for a Zariski
closed subgroup `G` of `GL_n(k)` over an algebraically closed field `k`: the hypothesis `hG` says
that `G` is the set of the invertible matrices satisfying a set of polynomial equations.

* It is the scheme smooth locus of the group `π₁(Y)`, it does not depend on the basepoint, and
  spaces with isomorphic fundamental groups have corresponding loci.
* A simply connected space: the character variety is a point and the locus is all of it.
* The circle, `G = GL₁`: `Hom(π₁(S¹), GL₁)` is the torus `𝔾_m`, every representation is scheme
  smooth and the locus is the set of all classes of representations; over `ℂ` it is not a point.
* Real projective three-space, `G = GL₁`: `Hom(π₁(ℝP³), GL₁) = μ₂`. In characteristic other than
  `2` it is two reduced points and the locus is the set of all classes. In characteristic `2` it
  is a double point, no representation is scheme smooth and the locus is empty, although the
  character variety is not.

* The points are classes: membership does not depend on the representative, every point of the
  locus is the class of a representation, and for `GL₂(ℂ)` on the circle two different
  representations, conjugate to each other, have one class.

In the examples the groups `GL₁(k)` and `GL₂(ℂ)` are the subgroup `G = ⊤` of `GL (Fin 1) k` and
of `GL (Fin 2) ℂ`, bound by name so that the field shows in the statements; it is Zariski closed,
being the whole group.
-/

namespace SchemeSmoothLocusOfSpaceSanity

open Matrix.GeneralLinearGroup

/-- The whole group `GL_n(k)` is cut out by the empty set of polynomial equations: it is an
algebraic group. -/
theorem isAlgebraic_of_eq_top {n k : Type} [Fintype n] [DecidableEq n] [Field k]
    {G : Subgroup (GL n k)} (hG : G = ⊤) :
    ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0 :=
  ⟨∅, fun g => ⟨fun _ _ h => absurd h (Set.notMem_empty _), fun _ => hG ▸ Subgroup.mem_top g⟩⟩

/-- `X_G^s(Y)` is the scheme smooth locus of the character variety of the group `π₁(Y)`. -/
theorem schemeSmoothCharacterLocusOfSpace_eq {n k : Type} [Fintype n] [DecidableEq n] [Field k]
    [IsAlgClosed k] (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y]
    (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    schemeSmoothCharacterLocusOfSpace Y G hG =
      schemeSmoothCharacterLocus (PathConnectedSpace.FundamentalGroup Y) G :=
  rfl

/-- A point of `X_G(Y)` lies in `X_G^s(Y)` exactly when it is the class of some scheme smooth
representation `π₁(Y) → G`. -/
theorem mem_schemeSmoothCharacterLocusOfSpace_iff {n k : Type} [Fintype n] [DecidableEq n]
    [Field k] [IsAlgClosed k] (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y]
    (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0)
    (x : characterVariety (PathConnectedSpace.FundamentalGroup Y) G) :
    x ∈ schemeSmoothCharacterLocusOfSpace Y G hG ↔
      ∃ ρ : PathConnectedSpace.FundamentalGroup Y →* G,
        IsSchemeSmoothRep ρ ∧ characterVariety.ofRep ρ = x :=
  Iff.rfl

/-- The locus does not depend on the basepoint: for every point `y`, the class of a
representation `ρ` of `π₁(Y, y)` lies in the scheme smooth locus of the group `π₁(Y, y)` exactly
when the class of the corresponding representation of `π₁(Y)` lies in `X_G^s(Y)`. -/
theorem mk_comp_fundamentalGroupMulEquiv_mem_iff {n k : Type} [Fintype n] [DecidableEq n]
    [Field k] [IsAlgClosed k] (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y]
    {G : Subgroup (GL n k)}
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0)
    (y : Y) (ρ : FundamentalGroup.Concat Y y →* G) :
    characterVariety.ofRep (ρ.comp (PathConnectedSpace.fundamentalGroupMulEquiv Y y).toMonoidHom) ∈
        schemeSmoothCharacterLocusOfSpace Y G hG ↔
      characterVariety.ofRep ρ ∈ schemeSmoothCharacterLocus (FundamentalGroup.Concat Y y) G :=
  SchemeSmoothSanity.mk_comp_mulEquiv_mem_schemeSmoothCharacterLocus_iff _ ρ

/-- Spaces with isomorphic fundamental groups have corresponding scheme smooth loci. -/
theorem mk_comp_mulEquiv_mem_iff {n k : Type} [Fintype n] [DecidableEq n] [Field k]
    [IsAlgClosed k] {Y Z : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [TopologicalSpace Z]
    [PathConnectedSpace Z] {G : Subgroup (GL n k)}
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0)
    (e : PathConnectedSpace.FundamentalGroup Y ≃* PathConnectedSpace.FundamentalGroup Z)
    (ρ : PathConnectedSpace.FundamentalGroup Z →* G) :
    characterVariety.ofRep (ρ.comp e.toMonoidHom) ∈ schemeSmoothCharacterLocusOfSpace Y G hG ↔
      characterVariety.ofRep ρ ∈ schemeSmoothCharacterLocusOfSpace Z G hG :=
  SchemeSmoothSanity.mk_comp_mulEquiv_mem_schemeSmoothCharacterLocus_iff e ρ

/-! ### Simply connected spaces -/

/-- For a simply connected space `Y` the character variety `X_G(Y)` is a point. -/
theorem subsingleton_characterVariety_of_simplyConnected {n k : Type} [Fintype n]
    [DecidableEq n] [Field k] (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (G : Subgroup (GL n k)) :
    Subsingleton (characterVariety (PathConnectedSpace.FundamentalGroup Y) G) := by
  have : Subsingleton (PathConnectedSpace.FundamentalGroup Y) :=
    ⟨fun _ _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
  have : Subsingleton (PathConnectedSpace.FundamentalGroup Y →* G) :=
    ⟨fun ρ τ => MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]⟩
  exact subsingleton_characterVariety

/-- For a simply connected space `Y` the scheme smooth locus is all of `X_G(Y)`, for every
algebraic group `G`: the representation scheme of the trivial group is a reduced point. -/
theorem schemeSmoothCharacterLocusOfSpace_of_simplyConnected {n k : Type} [Fintype n]
    [DecidableEq n] [Field k] [IsAlgClosed k] (Y : Type) [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    schemeSmoothCharacterLocusOfSpace Y G hG = Set.univ := by
  have : Subsingleton (PathConnectedSpace.FundamentalGroup Y) :=
    ⟨fun _ _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
  have := subsingleton_characterVariety_of_simplyConnected Y G
  refine Set.eq_univ_of_forall fun x => ⟨1, ?_, Subsingleton.elim _ _⟩
  exact RepresentationAlgebra.isRegularLocalRing_of_subsingleton 1

/-- The real line: `X_G^s(ℝ)` is all of `X_G(ℝ)`, for every algebraic group `G`. -/
theorem schemeSmoothCharacterLocusOfSpace_real {n k : Type} [Fintype n] [DecidableEq n]
    [Field k] [IsAlgClosed k] (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    schemeSmoothCharacterLocusOfSpace ℝ G hG = Set.univ :=
  schemeSmoothCharacterLocusOfSpace_of_simplyConnected ℝ G hG

/-- `SL_n(k)` is an algebraic group, cut out by the equation `det = 1`, and `X_{SL_n}^s(ℝ)` is
all of `X_{SL_n}(ℝ)`. -/
theorem schemeSmoothCharacterLocusOfSpace_real_specialLinearGroup {n k : Type} [Fintype n]
    [DecidableEq n] [Field k] [IsAlgClosed k] :
    schemeSmoothCharacterLocusOfSpace ℝ (Matrix.SpecialLinearGroup.toGL (n := n) (R := k)).range
        (RepresentationSchemeSanity.toPoints_bijective_iff.1
          RepresentationSchemeSanity.toPoints_specialLinearGroup_bijective) =
      Set.univ :=
  schemeSmoothCharacterLocusOfSpace_of_simplyConnected ℝ _ _

/-! ### The circle -/

/-- Every representation `π₁(S¹) → GL₁(k)` over an infinite field is scheme smooth:
`Hom(π₁(S¹), GL₁)` is the torus `𝔾_m`. -/
theorem isSchemeSmoothRep_circle_glOne {k : Type} [Field k] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤)
    (ρ : PathConnectedSpace.FundamentalGroup Circle →* G) : IsSchemeSmoothRep ρ := by
  subst hG
  obtain ⟨e⟩ := PathConnectedSpace.FundamentalGroupSanity.nonempty_mulEquiv_circle
  exact isRegularLocalRing_of_mulEquiv_int k e ρ

/-- `X_{GL₁}^s(S¹)` is the set of all classes of representations of `π₁(S¹)`, over every
algebraically closed field. -/
theorem schemeSmoothCharacterLocusOfSpace_circle_glOne {k : Type} [Field k] [IsAlgClosed k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocusOfSpace Circle G (isAlgebraic_of_eq_top hG) =
      Set.range characterVariety.ofRep :=
  Set.Subset.antisymm (fun _ ⟨ρ, _, h⟩ => ⟨ρ, h⟩)
    (fun _ ⟨ρ, h⟩ => ⟨ρ, isSchemeSmoothRep_circle_glOne G hG ρ, h⟩)

/-- `X_{GL₁(ℂ)}^s(S¹)` is not a point: a non-trivial character of `π₁(S¹) ≅ ℤ` and the trivial
one have different classes. -/
theorem nontrivial_schemeSmoothCharacterLocusOfSpace_circle_glOne
    (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤) :
    (schemeSmoothCharacterLocusOfSpace Circle G (isAlgebraic_of_eq_top hG)).Nontrivial := by
  subst hG
  obtain ⟨e⟩ := PathConnectedSpace.FundamentalGroupSanity.nonempty_mulEquiv_circle
  set σ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
    zpowersHom _ ⟨unitMatrix ℂ (Units.mk0 2 two_ne_zero), Subgroup.mem_top _⟩ with hσ
  have hne : σ.comp e.toMonoidHom ≠ 1 := by
    intro h
    have h1 := congrArg (fun τ : PathConnectedSpace.FundamentalGroup Circle →*
      (⊤ : Subgroup (GL (Fin 1) ℂ)) =>
        ((τ (e.symm (Multiplicative.ofAdd 1)) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      MonoidHom.one_apply] at h1
    rw [hσ, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
    have h2 : (((⟨unitMatrix ℂ (Units.mk0 2 two_ne_zero), Subgroup.mem_top _⟩ :
        (⊤ : Subgroup (GL (Fin 1) ℂ))) : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2 :=
      unitMatrix_apply _ _ _ _
    rw [h2] at h1
    have h3 : ((((1 : (⊤ : Subgroup (GL (Fin 1) ℂ))) : GL (Fin 1) ℂ)) :
        Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := rfl
    rw [h3] at h1
    norm_num at h1
  exact ⟨_, ⟨_, isSchemeSmoothRep_circle_glOne _ rfl (σ.comp e.toMonoidHom), rfl⟩,
    _, ⟨1, isSchemeSmoothRep_circle_glOne _ rfl 1, rfl⟩,
    fun h => hne (characterVariety.mk_injective_glOne h)⟩

/-! ### Real projective three-space -/

/-- In characteristic other than `2`, so over `ℂ`, every representation `π₁(ℝP³) → GL₁(k)` is
scheme smooth:
`Hom(π₁(ℝP³), GL₁) = μ₂` is two reduced points, and `X_{GL₁}^s(ℝP³)` is the set of all classes. -/
theorem schemeSmoothCharacterLocusOfSpace_projectiveSpace_glOne_of_ringChar_ne_two {k : Type}
    [Field k] [IsAlgClosed k] (h2 : ringChar k ≠ 2) (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocusOfSpace (Manifold3.SphereQuotient Quaternion.signSubgroup) G
        (isAlgebraic_of_eq_top hG) =
      Set.range characterVariety.ofRep := by
  subst hG
  obtain ⟨e⟩ := Manifold3.SphereQuotient.nonempty_fundamentalGroup_signSubgroup_mulEquiv
  refine Set.Subset.antisymm (fun _ ⟨ρ, _, h⟩ => ⟨ρ, h⟩) (fun _ ⟨ρ, h⟩ => ⟨ρ, ?_, h⟩)
  obtain ⟨σ, rfl⟩ := exists_eq_comp_mulEquiv e ρ
  exact (SchemeSmoothSanity.isSchemeSmoothRep_comp_mulEquiv_iff e σ).2
    (SchemeSmoothSanity.isSchemeSmoothRep_zmod_two_glOne_of_ringChar_ne_two h2 _ rfl σ)

/-- Over an infinite field of characteristic `2` no representation `π₁(ℝP³) → GL₁(k)` is scheme
smooth: `Hom(π₁(ℝP³), GL₁) = μ₂` is not reduced. -/
theorem not_isSchemeSmoothRep_projectiveSpace_glOne {k : Type} [Field k] [CharP k 2] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤)
    (ρ : PathConnectedSpace.FundamentalGroup (Manifold3.SphereQuotient Quaternion.signSubgroup) →*
      G) : ¬ IsSchemeSmoothRep ρ := by
  subst hG
  obtain ⟨e⟩ := Manifold3.SphereQuotient.nonempty_fundamentalGroup_signSubgroup_mulEquiv
  exact not_isRegularLocalRing_of_mulEquiv_zmod_two k e ρ

/-- So `X_{GL₁}^s(ℝP³)` is empty over an algebraically closed field of characteristic `2`,
although `X_{GL₁}(ℝP³)` has a point, the class of the trivial representation. -/
theorem schemeSmoothCharacterLocusOfSpace_projectiveSpace_glOne {k : Type} [Field k]
    [IsAlgClosed k] [CharP k 2] (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocusOfSpace (Manifold3.SphereQuotient Quaternion.signSubgroup) G
        (isAlgebraic_of_eq_top hG) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨ρ, hρ, _⟩ =>
    not_isSchemeSmoothRep_projectiveSpace_glOne G hG ρ hρ

/-- An instance: over the algebraic closure of `𝔽₂`, `X_{GL₁}^s(ℝP³)` is empty. -/
theorem schemeSmoothCharacterLocusOfSpace_projectiveSpace_glOne_algebraicClosure
    (G : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) (hG : G = ⊤) :
    schemeSmoothCharacterLocusOfSpace (Manifold3.SphereQuotient Quaternion.signSubgroup) G
        (isAlgebraic_of_eq_top hG) = ∅ :=
  schemeSmoothCharacterLocusOfSpace_projectiveSpace_glOne G hG

/-! ### The points are classes of representations -/

/-- Whether a class lies in `X_G^s(Y)` does not depend on the representation chosen in it: the
conjugate `g ρ g⁻¹` has the class of `ρ`. -/
theorem mk_repConj_mem_schemeSmoothCharacterLocusOfSpace_iff {n k : Type} [Fintype n]
    [DecidableEq n] [Field k] [IsAlgClosed k] (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0)
    (g : G) (ρ : PathConnectedSpace.FundamentalGroup Y →* G) :
    characterVariety.ofRep (repConj g ρ) ∈ schemeSmoothCharacterLocusOfSpace Y G hG ↔
      characterVariety.ofRep ρ ∈ schemeSmoothCharacterLocusOfSpace Y G hG := by
  rw [characterVariety.mk_repConj]

/-- Every point of `X_G^s(Y)` is the class of a representation. -/
theorem schemeSmoothCharacterLocusOfSpace_subset_range_mk {n k : Type} [Fintype n]
    [DecidableEq n] [Field k] [IsAlgClosed k] (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k, g ∈ G ↔
      ∀ q ∈ S, MvPolynomial.aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    schemeSmoothCharacterLocusOfSpace Y G hG ⊆ Set.range characterVariety.ofRep :=
  fun _ ⟨ρ, _, h⟩ => ⟨ρ, h⟩

/-- For `G = GL₂(ℂ)` a point of `X_G(S¹)` is a class and not a representation: the
representation of `π₁(S¹) ≅ ℤ` by powers of a unipotent matrix and its conjugate by a diagonal
matrix are different, and they have one class; that class lies in `X_G^s(S¹)` as soon as one of
the two representations is scheme smooth. -/
theorem exists_repConj_ne_circle_glTwo (G : Subgroup (GL (Fin 2) ℂ)) (hG : G = ⊤) :
    ∃ (ρ : PathConnectedSpace.FundamentalGroup Circle →* G) (g : G), repConj g ρ ≠ ρ ∧
      characterVariety.ofRep (repConj g ρ) = characterVariety.ofRep ρ ∧
      (IsSchemeSmoothRep ρ → characterVariety.ofRep (repConj g ρ) ∈
        schemeSmoothCharacterLocusOfSpace Circle G (isAlgebraic_of_eq_top hG)) := by
  subst hG
  obtain ⟨e⟩ := PathConnectedSpace.FundamentalGroupSanity.nonempty_mulEquiv_circle
  set U : (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      Subgroup.mem_top _⟩ with hU
  set D : (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp [Matrix.det_fin_two]),
      Subgroup.mem_top _⟩ with hD
  set ρ : PathConnectedSpace.FundamentalGroup Circle →* (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
    (zpowersHom _ U).comp e.toMonoidHom with hρ
  refine ⟨ρ, D, fun h => ?_, characterVariety.mk_repConj D ρ, fun hs =>
    ⟨ρ, hs, (characterVariety.mk_repConj D ρ).symm⟩⟩
  have h1 := congrArg (fun τ : PathConnectedSpace.FundamentalGroup Circle →*
    (⊤ : Subgroup (GL (Fin 2) ℂ)) => τ (e.symm (Multiplicative.ofAdd 1))) h
  simp only [repConj_apply, hρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  have h2 : D * U = U * D := by
    calc D * U = D * U * D⁻¹ * D := by group
      _ = U * D := by rw [h1]
  have h3 := congrArg (fun M : (⊤ : Subgroup (GL (Fin 2) ℂ)) =>
    ((M : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h2
  simp [hU, hD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at h3

end SchemeSmoothLocusOfSpaceSanity
