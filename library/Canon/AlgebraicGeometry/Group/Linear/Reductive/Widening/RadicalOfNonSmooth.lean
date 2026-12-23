import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination

open CategoryTheory Polynomial

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ReductiveWideningRadical

/-- The polynomial `X² - 1` over `𝔽_2`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def sqOneSubOne : (ZMod 2)[X] :=
  X ^ 2 - C 1

/-- The group `μ_2` of square roots of unity over `𝔽_2`: `R ↦ {x ∈ Rˣ : x² = 1}`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def muTwo : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map φ := GrpCat.ofHom (restrictRootsOfUnity φ.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluating `X² - 1` at `x` gives `x ^ 2 - 1`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem eval₂_sqOneSubOne {Y : Type} [CommRing Y] [Algebra (ZMod 2) Y] (x : Y) :
    eval₂ (algebraMap (ZMod 2) Y) x sqOneSubOne = x ^ 2 - 1 := by
  simp [sqOneSubOne]

/-- `𝔽_2[X]/(X² - 1)` corepresents `μ_2`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def muTwoCorep :
    (muTwo ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of (ZMod 2) (AdjoinRoot sqOneSubOne)) where
  homEquiv {Y} :=
    { toFun := fun g => rootsOfUnity.mkOfPowEq (g.hom (AdjoinRoot.root sqOneSubOne)) (by
        have h := AdjoinRoot.aeval_algHom_eq_zero sqOneSubOne g.hom
        rw [aeval_def, eval₂_sqOneSubOne] at h
        exact sub_eq_zero.mp h)
      invFun := fun (ζ : rootsOfUnity 2 Y) => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom
        sqOneSubOne (Algebra.ofId (ZMod 2) Y) ((ζ : Yˣ) : Y) (by
          have hz : ((ζ : Yˣ) : Y) ^ 2 = 1 := (mem_rootsOfUnity' 2 _).mp ζ.prop
          simp [sqOneSubOne, hz]))
      left_inv := fun g => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by simp))
      right_inv := fun (ζ : rootsOfUnity 2 Y) => Subtype.ext (Units.ext (by
        simp [AdjoinRoot.liftAlgHom_root])) }
  homEquiv_comp _ _ := Subtype.ext (Units.ext rfl)

/-- `μ_2` is an affine group scheme: `𝔽_2[X]/(X² - 1)` corepresents it.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
instance : (muTwo ⋙ forget GrpCat).IsCorepresentable :=
  muTwoCorep.isCorepresentable

/-- `𝔽_2[X]/(X² - 1)` is not reduced: in the proof, the class of `X - 1` is a nonzero
nilpotent.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem not_isReduced_adjoinRoot_sqOneSubOne : ¬ IsReduced (AdjoinRoot sqOneSubOne) := by
  intro hred
  have hmonic : Monic sqOneSubOne := monic_X_pow_sub_C 1 two_ne_zero
  have hne : AdjoinRoot.mk sqOneSubOne (X - C 1) ≠ 0 := by
    refine AdjoinRoot.mk_ne_zero_of_degree_lt hmonic (X_sub_C_ne_zero 1) ?_
    rw [degree_X_sub_C, sqOneSubOne, degree_X_pow_sub_C two_pos]
    decide
  have hroot : AdjoinRoot.root sqOneSubOne ^ 2 = 1 := by
    have h := AdjoinRoot.mk_self (f := sqOneSubOne)
    rw [sqOneSubOne, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one,
      sub_eq_zero] at h
    exact h
  have htwo : (2 : AdjoinRoot sqOneSubOne) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot sqOneSubOne)) 2]
    exact (congrArg (algebraMap (ZMod 2) (AdjoinRoot sqOneSubOne)) rfl).trans (map_zero _)
  have hsq : AdjoinRoot.mk sqOneSubOne (X - C 1) ^ 2 = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one]
    linear_combination hroot + (1 - AdjoinRoot.root sqOneSubOne) * htwo
  exact hne (hred.eq_zero _ ⟨2, hsq⟩)

/-- The trivial group functor `R ↦ 1` over `𝔽_2`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def oneGroup : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit.{1})

/-- `𝔽_2` corepresents the trivial group.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def oneGroupCorep :
    (oneGroup ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of (ZMod 2) (ZMod 2)) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId (ZMod 2) Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

/-- The trivial group over `𝔽_2` is an affine group scheme: `𝔽_2` corepresents it.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
instance : (oneGroup ⋙ forget GrpCat).IsCorepresentable :=
  oneGroupCorep.isCorepresentable

/-- The unit morphism `1 → G`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def unitHom (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) : oneGroup ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [oneGroup]

/-- The unit `1 → G` of an affine group scheme over `𝔽_2` is a closed embedding.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom G) := by
  intro b
  let e := oneGroupCorep.isoCoreprX
  let A := FunctorOfPoints.ringOfFunctions (G ⋙ forget GrpCat)
  refine ⟨algebraMap (ZMod 2) A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The trivial group over `𝔽_2` is smooth.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem isSmooth_oneGroup : IsSmooth oneGroup := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType (ZMod 2) (ZMod 2)))
    (CommAlgCat.algEquivOfIso oneGroupCorep.isoCoreprX), ?_⟩
  have : Algebra.IsGeometricallyReduced (ZMod 2) (ZMod 2) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2))).injective
  let e := CommAlgCat.algEquivOfIso oneGroupCorep.isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group over `𝔽_2` is connected (`Spec 𝔽_2` is a point).

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem isConnected_oneGroup : IsConnected oneGroup := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso oneGroupCorep.isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum (ZMod 2)) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- Fact (1): the module's `SmoothConnectedNormalSubgroup` is instantiated at `μ_2` over `𝔽_2`,
by the unit subgroup `1 → μ_2` (degenerate in the subgroup: it is the unit one).

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
def unitSubgroupMuTwo : SmoothConnectedNormalSubgroup muTwo where
  group := oneGroup
  ι := unitHom muTwo
  isClosedEmbedding := isClosedEmbedding_unitHom muTwo
  isSmooth := isSmooth_oneGroup
  isConnected := isConnected_oneGroup
  normal R := by
    have : ((unitHom muTwo).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

/-- The subgroup so given is the unit one: its image in `μ_2(R)` is `1` for every `R`.

See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem range_unitSubgroupMuTwo (R : CommAlgCat.{0} (ZMod 2)) :
    (unitSubgroupMuTwo.ι.app R).hom.range = ⊥ :=
  MonoidHom.range_one

/-- Fact (2): at that same instance the source's standing assumption fails: `μ_2` over `𝔽_2` is
not a smooth algebraic group, its ring of functions having a nonzero nilpotent.
See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem not_isSmooth_muTwo : ¬ IsSmooth muTwo := by
  intro h
  have := h.2
  have hred := Algebra.isReduced_of_isGeometricallyReduced (ZMod 2)
    (A := FunctorOfPoints.ringOfFunctions (C := CommAlgCat.{0} (ZMod 2)) (muTwo ⋙ forget GrpCat))
  let e := CommAlgCat.algEquivOfIso muTwoCorep.isoCoreprX
  exact not_isReduced_adjoinRoot_sqOneSubOne (isReduced_of_injective e.toAlgHom e.injective)

/-- The two facts at the one instance `G = μ_2` over `𝔽_2`.
See more: 2.18, p. 9.
Catalogue: nt-def-unipotent-radical. -/
theorem nonempty_smoothConnectedNormalSubgroup_and_not_isSmooth :
    Nonempty (SmoothConnectedNormalSubgroup muTwo) ∧ ¬ IsSmooth muTwo :=
  ⟨⟨unitSubgroupMuTwo⟩, not_isSmooth_muTwo⟩

end AlgebraicGeometry.AffineGroupScheme.ReductiveWideningRadical
