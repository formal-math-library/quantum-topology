/-
The link homology of the equivariant rank two Frobenius system.
-/
import Canon.Frobenius.Category
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.FurtherTheory.FibreIntegration.UnitaryRingIso
import Canon.Lemmas.Frobenius.RankTwoExistence
import Canon.Lemmas.Khovanov.Equivariant.PointRing
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.Khovanov.Equivariant.QuotientDeterminant

/-!
# The link homology of the equivariant Frobenius system

For the group `U(2)` the equivariant cohomology rings `R_G = H^*(BU(2); ℤ)` of a point and
`A_G = H^*_{U(2)}(ℂP^1; ℤ)` of the projective line form a commutative Frobenius algebra `A_G` over
`R_G`, with integration along the fibre as counit and the comultiplication that it determines.
`A_G` is free on `1` and the class `X` of the quotient bundle; the coordinates `t` and `h` of `X^2`
in this basis are the parameters of the system, and the cube of smoothings gives a bigraded link
homology.

## Main definitions

* `KhovanovB.EquivariantPointRing`, `KhovanovB.EquivariantLineRing`: the rings `R_G` and `A_G`.
* `KhovanovB.equivariantIntegration`: the counit, integration along the fibre.
* `KhovanovB.EquivariantFrobeniusSystem`: the system, a commutative Frobenius algebra over `R_G`.
* `KhovanovB.EquivariantFrobeniusSystem.h`, `KhovanovB.EquivariantFrobeniusSystem.t`: its
  parameters, computed from the square of `X`.
* `KhovanovB.EquivariantFrobeniusSystem.linkHomology`: its link homology.
* `KhovanovB.EquivariantFrobeniusSystem.linkHomologyPart`: the parts of its quantum grading.
-/

open AlgebraicTopology MulAction DirectSum Diagram FurtherTheory
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

/-- The ring `R_G = H^*(BU(2); ℤ)`. -/
abbrev EquivariantPointRing : Type :=
  ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n

/-- The ring `A_G = H^*_{U(2)}(ℂP^1; ℤ)`. -/
abbrev EquivariantLineRing : Type :=
  ⨁ n, singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ n

/-- `H^*(BU(2); ℤ)` is commutative, as it has classes in even degrees only. -/
noncomputable instance equivariantPointRingCommRing : CommRing EquivariantPointRing :=
  { (inferInstance : Ring EquivariantPointRing) with
    mul_comm := fun a b => by
      obtain ⟨p, rfl⟩ := (bijective_evenEval_chern bijective_aeval_detEuler).2 a
      obtain ⟨q, rfl⟩ := (bijective_evenEval_chern bijective_aeval_detEuler).2 b
      rw [← map_mul, ← map_mul, mul_comm] }

/-- The cohomological grading of `H^*(BU(2); ℤ)`, zero in negative degrees. -/
noncomputable def equivariantPointGrading : ℤ → Submodule ℤ EquivariantPointRing
  | Int.ofNat n => LinearMap.range (DirectSum.lof ℤ ℕ
      (fun k => singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n)
  | Int.negSucc _ => ⊥

/-- The classes of degree `n` are the elements of the part `n`. -/
theorem mem_equivariantPointGrading_iff {n : ℕ} {b : EquivariantPointRing} :
    b ∈ equivariantPointGrading n ↔ ∃ y, b = DirectSum.of (fun k =>
      singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n y :=
  LinearMap.mem_range.trans (exists_congr fun _ => eq_comm)

/-- The cohomological grading is a grading of the ring. -/
instance equivariantPointGrading.gradedMonoid : SetLike.GradedMonoid equivariantPointGrading where
  one_mem := mem_equivariantPointGrading_iff.2 ⟨_, (DirectSum.of_zero_one _).symm⟩
  mul_mem i j a b ha hb := by
    obtain m | m := i
    · obtain n | n := j
      · obtain ⟨y, rfl⟩ := mem_equivariantPointGrading_iff.1 ha
        obtain ⟨z, rfl⟩ := mem_equivariantPointGrading_iff.1 hb
        exact mem_equivariantPointGrading_iff.2 ⟨_, DirectSum.of_mul_of y z⟩
      · rw [(Submodule.mem_bot ℤ).1 hb, mul_zero]
        exact zero_mem _
    · rw [(Submodule.mem_bot ℤ).1 ha, zero_mul]
      exact zero_mem _

/-- A class is split into its components. -/
noncomputable def equivariantPointDecompose :
    EquivariantPointRing →+ ⨁ n : ℤ, equivariantPointGrading n :=
  DirectSum.toAddMonoid fun k => AddMonoidHom.mk'
    (fun y => DirectSum.of (fun n : ℤ => equivariantPointGrading n) (k : ℤ)
      ⟨_, mem_equivariantPointGrading_iff.2 ⟨y, rfl⟩⟩)
    fun y z => by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (map_add _ y z))

/-- The parts of the cohomological grading make `H^*(BU(2); ℤ)` a graded ring. -/
noncomputable instance equivariantPointGrading.gradedRing : GradedRing equivariantPointGrading where
  decompose' := equivariantPointDecompose
  left_inv b := by
    show DirectSum.coeAddMonoidHom equivariantPointGrading (equivariantPointDecompose b) = b
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of k y =>
      rw [equivariantPointDecompose, DirectSum.toAddMonoid_of]
      exact DirectSum.coeAddMonoidHom_of _ _ _
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv b := by
    show equivariantPointDecompose (DirectSum.coeAddMonoidHom equivariantPointGrading b) = b
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain m | m := i
      · obtain ⟨y, hy⟩ := y
        obtain ⟨z, rfl⟩ := mem_equivariantPointGrading_iff.1 hy
        exact DirectSum.toAddMonoid_of _ _ _
      · obtain rfl : y = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 y.2)
        rw [ZeroMemClass.coe_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `A_G` is free over `R_G` on `1` and the class `q` of the quotient bundle. -/
theorem bijective_pullback_add_mul_quotientEuler :
    Function.Bijective fun p : EquivariantPointRing × EquivariantPointRing =>
      linePullback p.1 + linePullback p.2 * ringClass quotientEuler :=
  bijective_pullback_add_mul (bijective_evenEval_chern bijective_aeval_detEuler)
    bijective_evenEval_projectiveLine map_borelProjection_chernTwo_eq_cup

/-- The counit `ε : A_G → R_G`: integration along the fibres of
`EU(2) ×_{U(2)} ℂP^1 → BU(2)`, of which there is exactly one. -/
noncomputable def equivariantIntegration : EquivariantLineRing →+ EquivariantPointRing :=
  (Classical.indefiniteDescription IsFibreIntegration
    (existsUnique_isFibreIntegration ((isQuotientChernClass_iff quotientEuler).2 rfl)).exists).1

/-- The counit of the equivariant system is integration along the fibre. -/
theorem isFibreIntegration_equivariantIntegration : IsFibreIntegration equivariantIntegration :=
  (existsUnique_isFibreIntegration
    ((isQuotientChernClass_iff quotientEuler).2 rfl)).exists.choose_spec

/-- `H^*_{U(2)}(ℂP^1; ℤ)` is commutative, as it has classes in even degrees only. -/
theorem mul_comm_equivariantLineRing (a b : EquivariantLineRing) : a * b = b * a := by
  obtain ⟨p, rfl⟩ := bijective_evenEval_projectiveLine.2 a
  obtain ⟨q, rfl⟩ := bijective_evenEval_projectiveLine.2 b
  rw [← map_mul, ← map_mul, mul_comm]

/-- The commutative ring `A_G`. -/
@[instance_reducible]
noncomputable def equivariantLineCommRing : CommRing EquivariantLineRing :=
  { (inferInstance : Ring EquivariantLineRing) with mul_comm := mul_comm_equivariantLineRing }

/-- `A_G` as an algebra over `R_G`, through the pull-back. -/
@[instance_reducible]
noncomputable def equivariantLineAlgebra : Algebra EquivariantPointRing EquivariantLineRing :=
  (equivariantPullback (ℙ ℂ (Fin 2 → ℂ))).toAlgebra' fun _ _ => mul_comm_equivariantLineRing _ _

attribute [local instance] equivariantLineAlgebra

/-- The scalars of `A_G` act through the pull-back. -/
theorem smul_eq_pullback_mul (r : EquivariantPointRing) (x : EquivariantLineRing) :
    r • x = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) r * x :=
  rfl

/-- Integration along the fibre as a map linear over `R_G`. -/
noncomputable def equivariantCounit : EquivariantLineRing →ₗ[EquivariantPointRing]
    EquivariantPointRing where
  toFun := equivariantIntegration
  map_add' := map_add _
  map_smul' r x := apply_equivariantPullback_mul isFibreIntegration_equivariantIntegration r x

/-- `A_G` is free over `R_G` on two elements. -/
theorem nonempty_basis_equivariantLineRing :
    Nonempty (Module.Basis (Fin 2) EquivariantPointRing EquivariantLineRing) := by
  let g : (Fin 2 → EquivariantPointRing) →ₗ[EquivariantPointRing] EquivariantLineRing :=
    { toFun := fun v => linePullback (v 0) + linePullback (v 1) * ringClass quotientEuler
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_mul]
        abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_pullback_mul,
          mul_add, mul_assoc] }
  have hg : Function.Bijective g :=
    bijective_pullback_add_mul_quotientEuler.comp (finTwoArrowEquiv _).bijective
  exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective g hg).symm⟩

/-- The counit is nondegenerate. -/
theorem bijective_equivariantCounit_mulLeft : Function.Bijective fun a : EquivariantLineRing =>
    equivariantCounit ∘ₗ LinearMap.mulLeft EquivariantPointRing a := by
  constructor
  · intro a b hab
    refine (existsUnique_pairing isFibreIntegration_equivariantIntegration
      ((isQuotientChernClass_iff quotientEuler).2 rfl) bijective_pullback_add_mul_quotientEuler
      mul_comm_equivariantLineRing
      (equivariantIntegration.comp (AddMonoidHom.mulLeft b)) fun r x => ?_).unique
      (fun x => LinearMap.congr_fun hab x) fun _ => rfl
    show equivariantIntegration (b * (linePullback r * x)) = r * equivariantIntegration (b * x)
    rw [← mul_assoc, mul_comm_equivariantLineRing b, mul_assoc]
    exact apply_equivariantPullback_mul isFibreIntegration_equivariantIntegration r (b * x)
  · intro g
    obtain ⟨a, ha, -⟩ := existsUnique_pairing isFibreIntegration_equivariantIntegration
      ((isQuotientChernClass_iff quotientEuler).2 rfl) bijective_pullback_add_mul_quotientEuler
      mul_comm_equivariantLineRing g.toAddMonoidHom fun r x => map_smul g r x
    exact ⟨a, LinearMap.ext ha⟩

/-- A counit determines the comultiplication: there is exactly one coalgebra on `A_G` with
integration as counit that satisfies the Frobenius law. -/
theorem existsUnique_equivariantCoalgebra :
    ∃! C : Coalgebra EquivariantPointRing EquivariantLineRing,
      C.counit = equivariantCounit ∧ @FrobeniusAlgebra _ _ _ _ _ C := by
  letI := equivariantLineCommRing
  obtain ⟨b⟩ := nonempty_basis_equivariantLineRing
  obtain ⟨Δ, ⟨C, -, hε, hC⟩, -⟩ := FrobeniusAlgebra.existsUnique_comul_of_bijective b
    equivariantCounit bijective_equivariantCounit_mulLeft
  exact ⟨C, ⟨hε, hC⟩, fun C' h => FrobeniusAlgebra.coalgebra_eq_of_counit_eq C' C h.2 hC
    (h.1.trans hε.symm)⟩

/-- The coalgebra with comultiplication that of `C` and counit `ε`, the counit of `C`. -/
@[instance_reducible]
def coalgebraWithCounit {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (ε : A →ₗ[R] R) (C : Coalgebra R A) (h : C.counit = ε) : Coalgebra R A where
  comul := C.comul
  counit := ε
  coassoc := C.coassoc
  rTensor_counit_comp_comul := h ▸ C.rTensor_counit_comp_comul
  lTensor_counit_comp_comul := h ▸ C.lTensor_counit_comp_comul

/-- Writing the counit of a coalgebra as `ε` does not change it. -/
theorem coalgebraWithCounit_eq {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (ε : A →ₗ[R] R) (C : Coalgebra R A) (h : C.counit = ε) : coalgebraWithCounit ε C h = C := by
  subst h
  rfl

/-- The comultiplication and counit of the equivariant system: the counit is integration along
the fibre, and the comultiplication is that of the one Frobenius coalgebra with this counit. -/
@[instance_reducible]
noncomputable def equivariantCoalgebra : Coalgebra EquivariantPointRing EquivariantLineRing :=
  coalgebraWithCounit equivariantCounit existsUnique_equivariantCoalgebra.exists.choose
    existsUnique_equivariantCoalgebra.exists.choose_spec.1

/-- The coalgebra of the system satisfies the Frobenius law. -/
theorem frobeniusAlgebra_equivariantCoalgebra :
    @FrobeniusAlgebra _ _ _ _ _ equivariantCoalgebra := by
  rw [equivariantCoalgebra, coalgebraWithCounit_eq]
  exact existsUnique_equivariantCoalgebra.exists.choose_spec.2

/-- The equivariant Frobenius system `(R_G, A_G, ε, Δ)` of `G = U(2)`: the commutative ring
`A_G = H^*_{U(2)}(ℂP^1; ℤ)` as an algebra over `R_G = H^*(BU(2); ℤ)` through the pull-back, with
counit the integration `KhovanovB.equivariantIntegration` along the fibre and `Δ` the comultiplication
that this counit determines, there being exactly one that makes a Frobenius algebra
(`KhovanovB.existsUnique_equivariantCoalgebra`), as a commutative Frobenius algebra over `R_G`.

See more: khovanov-link-homology-frobenius p.7
See more: khovanov-link-homology-frobenius p.6
Convention: the group is the `U(2)` of the source's Example 2, where the source gets `F₅`; the rings and `ε` are fixed, and `X` is the class of the quotient bundle, its Chern root, with `h = c₁` and `t = -c₂`; the degrees are those of cohomology, `KhovanovB.equivariantPointGrading` on `R_G`. -/
noncomputable def EquivariantFrobeniusSystem : CommFrobAlgCat EquivariantPointRing :=
  letI := equivariantLineCommRing
  { carrier := EquivariantLineRing
    coalgebra := equivariantCoalgebra
    frobenius := frobeniusAlgebra_equivariantCoalgebra }

namespace EquivariantFrobeniusSystem

/-- The quotient bundle has exactly one first Chern class. -/
theorem existsUnique_quotientClass : ∃! q, IsQuotientChernClass q :=
  ⟨quotientEuler, (isQuotientChernClass_iff quotientEuler).2 rfl,
    fun _ hq => (isQuotientChernClass_iff _).1 hq⟩

/-- The first Chern class of the quotient bundle. -/
noncomputable def quotientClass : singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2 :=
  (Classical.indefiniteDescription IsQuotientChernClass existsUnique_quotientClass.exists).1

/-- The class `X` has that property. -/
theorem isQuotientChernClass_quotientClass : IsQuotientChernClass quotientClass :=
  existsUnique_quotientClass.exists.choose_spec

/-- The class `X` of the system: the first Chern class of the quotient bundle. -/
noncomputable abbrev X : EquivariantLineRing :=
  ringClass quotientClass

/-- The class `X` is the one of the cover of the quotient bundle. -/
theorem X_eq : X = ringClass quotientEuler :=
  congrArg ringClass ((isQuotientChernClass_iff quotientClass).1 isQuotientChernClass_quotientClass)

/-- `A_G` is free over `R_G` on `1` and `X`. -/
theorem free : Function.Bijective fun p : EquivariantPointRing × EquivariantPointRing =>
    equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.1 + equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) p.2 * X :=
  X_eq ▸ bijective_pullback_add_mul_quotientEuler

/-- The two coordinates of a class of `A_G` in the basis `1`, `X`. -/
noncomputable def coordinates : EquivariantLineRing ≃ EquivariantPointRing × EquivariantPointRing :=
  (Equiv.ofBijective _ free).symm

/-- The coefficient `h` of `X^2 = hX + t`: the coordinate of `X^2` at `X`. -/
noncomputable def h : EquivariantPointRing :=
  (coordinates (X * X)).2

/-- The coefficient `t` of `X^2 = hX + t`: the coordinate of `X^2` at `1`. -/
noncomputable def t : EquivariantPointRing :=
  (coordinates (X * X)).1

/-- The square of `X` is `t + hX`. -/
theorem X_mul_X : X * X = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) t +
    equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) h * X :=
  ((Equiv.ofBijective _ free).apply_symm_apply (X * X)).symm

/-- The coordinates `t`, `h` of `X^2` are classes of degrees `4` and `2`. -/
theorem t_eq_of_and_h_eq_of :
    t = DirectSum.of (fun k => singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 4 (t 4) ∧
      h = DirectSum.of (fun k => singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 2 (h 2) := by
  have hd := of_apply_pullback_add_mul (q := quotientClass) t h 2
  rw [← X_mul_X, DirectSum.of_mul_of, DirectSum.of_eq_same, ← DirectSum.of_mul_of] at hd
  have e : (t, h) = (DirectSum.of (fun k => singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) (2 + 2) (t (2 + 2)),
      DirectSum.of (fun k => singularCohomologyB ℤ
        (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) 2 (h 2)) := by
    refine free.1 ?_
    dsimp only
    exact X_mul_X.symm.trans hd
  exact Prod.ext_iff.1 e

/-- `h` has degree `2`. -/
theorem h_mem : h ∈ equivariantPointGrading 2 :=
  mem_equivariantPointGrading_iff.2 ⟨_, t_eq_of_and_h_eq_of.2⟩

/-- `t` has degree `4`. -/
theorem t_mem : t ∈ equivariantPointGrading 4 :=
  mem_equivariantPointGrading_iff.2 ⟨_, t_eq_of_and_h_eq_of.1⟩

/-- The link homology in place `i` that the cube of smoothings builds from the equivariant
Frobenius system: the homology of the complex of the oriented diagram `D` for `A_G` presented as
`R_G[X]/(X^2 - hX - t)` by the basis `1`, `X`, a module over `R_G`.

See more: khovanov-link-homology-frobenius p.3
See more: khovanov-link-homology-frobenius p.6
Convention: the cube takes a rank two system by a basis, here with `X` the class of the quotient bundle, any other admissible `X` giving isomorphic homology; the diagram carries a sign assignment making the squares anticommute, which exists and does not matter up to isomorphism. -/
noncomputable abbrev linkHomology (D : PD) (o : D.Orientation) (σ : D.State → D.Crossing → ℤ)
    (hσ : IsSignAssignment D σ) (i : ℤ) :
    ModuleCat (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ n) :=
  (rankTwoComplex h t D o σ hσ).homology i

/-- The part of quantum degree `j` of the link homology of the equivariant Frobenius system, for
the cohomological gradings, in which `1` has degree `0` and `X` degree `2`: each circle of a
smoothing carries `A_G{-1}`, so that a knot has odd quantum degrees.

See more: khovanov-link-homology-frobenius p.5
See more: khovanov-link-homology-frobenius p.8
See more: khovanov-link-homology-frobenius p.6
Convention: a part is an additive subgroup; `{s}` raises degrees by `s`; the shift of `A_G` by `-1` in the cube is that of the normalisation of p.8, where a knot's homology is `ℚ[X]{-s-1}` and lies in odd degrees; the other shifts are those of `KhovanovB.rankTwoHomologyPart`. -/
noncomputable def linkHomologyPart (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i j : ℤ) :
    AddSubgroup (linkHomology D o σ hσ i) :=
  rankTwoHomologyPart h t equivariantPointGrading h_mem t_mem D o σ hσ i j

end EquivariantFrobeniusSystem

end KhovanovB
