import Canon.AlgebraicGeometry.Group.Reductive.Pinning

/-!
# The split torus of dimension one

* `ComplementaryLemmas.Kottwitz.splitTorus`: `𝔾_m = Spec k[ℤ]` is split reductive, without roots.
* `ComplementaryLemmas.Kottwitz.gmPoints`: its points are the units.
-/

open HopfAlgebra

noncomputable section

namespace ComplementaryLemmas.Kottwitz

/-- The root datum of `𝔾_m`: there are no roots. -/
def emptyRootDatum : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap :=
    { bijective_left := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
      bijective_right := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩ }
  root := .ofIsEmpty
  coroot := .ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

variable (k : Type) [CommRing k]

/-- Without roots the big cell is the torus. -/
theorem bigCellMap_nil {ι : Type} (u : ι → (AddMonoidAlgebra k ℤ →ₐ[k] Polynomial k))
    (h : AddMonoidAlgebra k ℤ) :
    bigCellMap (BialgHom.id k (AddMonoidAlgebra k ℤ) : _ →ₐ[k] _) u [] [] h = MvPolynomial.C h := by
  refine DFunLike.congr_fun (g := IsScalarTower.toAlgHom k (AddMonoidAlgebra k ℤ) _)
    (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)) h
  rw [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)

/-- The torus `𝔾_m = Spec k[ℤ]` is split reductive. -/
def splitTorus : SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyRootDatum
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := by
    refine ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_, [], [], List.nodup_nil,
      List.nodup_nil, fun i => i.elim, fun i => i.elim, ?_⟩
    · exact
        { support := ∅
          linearIndepOn_root := by simp
          linearIndepOn_coroot := by simp
          root_mem_or_neg_mem := fun i => i.elim
          coroot_mem_or_neg_mem := fun i => i.elim }
    · refine ⟨fun x y h => MvPolynomial.C_injective Empty _ ?_, 1, ?_, fun a => ?_⟩
      · exact (bigCellMap_nil k _ x).symm.trans (h.trans (bigCellMap_nil k _ y))
      · rw [map_one]; exact isUnit_one
      · obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
        exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]⟩

variable (R : Type) [CommRing R] [Algebra k R]

/-- The value of a point of `𝔾_m = Spec k[ℤ]` at the coordinate. -/
def coordinateHom : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] R) →* R where
  toFun f := f.ofConv (AddMonoidAlgebra.single 1 1)
  map_one' := (congrArg (algebraMap k R) ((AddMonoidAlgebra.counit_single 1 (1 : k)).trans
    Bialgebra.counit_one)).trans (map_one _)
  map_mul' f g := by
    rw [AlgHom.convMul_apply]
    simp

/-- The points of `𝔾_m = Spec k[ℤ]` are the units. -/
def gmPoints : Points k (AddMonoidAlgebra k ℤ) R ≃* Rˣ :=
  MulEquiv.ofBijective (Units.map (coordinateHom k R)) <| by
    constructor
    · intro p q h
      exact Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext'
        (MonoidHom.ext_mint (congrArg Units.val h)) (Subsingleton.elim _ _)))
    · intro u
      refine ⟨Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R ℤ
        ((Units.coeHom R).comp (zpowersHom Rˣ u))), Units.ext ?_⟩
      refine (AddMonoidAlgebra.lift_single _ _ _).trans ((one_smul _ _).trans ?_)
      exact congrArg Units.val (zpow_one u)

variable {R} {S : Type} [CommRing S] [Algebra k S]

theorem gmPoints_map (φ : R →ₐ[k] S) (p : Points k (AddMonoidAlgebra k ℤ) R) :
    gmPoints k S (pointsMap k _ φ p) = Units.map (φ : R →* S) (gmPoints k R p) :=
  rfl

/-- The cocharacter `n` of `𝔾_m` is `z ↦ z ^ n`. -/
theorem gmPoints_torusPoint {Ω : Type} [Field Ω] (n : ℤ) (z : Ωˣ) :
    gmPoints Ω Ω (torusPoint ((splitTorus Ω).torus : AddMonoidAlgebra Ω ℤ →ₐ[Ω] _)
      (cocharacterPoint ((splitTorus Ω).rootDatum.toLinearMap.flip n) z)) = z ^ n := by
  refine Units.ext ((AddMonoidAlgebra.lift_single _ _ _).trans ((one_smul _ _).trans ?_))
  exact congrArg (fun m : ℤ => Units.val (z ^ m)) (one_mul n)

end ComplementaryLemmas.Kottwitz
