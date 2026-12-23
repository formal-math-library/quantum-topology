/-
The group of invertible upper triangular matrices of rank two as an affine group, and the additive
group inside it.
-/
import Canon.Lemmas.AlgebraicGroup.Additive
import Canon.Lemmas.AlgebraicGroup.GL2

/-!
# The group `B` of upper triangular matrices

The group functor `B` over a field `K` sends a commutative `K`-algebra `R` to the group of
invertible upper triangular `2 × 2` matrices over `R`.

* `AlgebraicGroup.Borel.upperTriangular R`: the subgroup of upper triangular matrices of
  `GL₂(R)`; `AlgebraicGroup.Borel.unipotent R`: its normal subgroup of the matrices `(1 x; 0 1)`,
  the image of the additive group (`range_shear`).
* `AlgebraicGroup.Borel.corep K`: the functor is corepresented by the ring `K[a, b, d][1/(a d)]`,
  which is of finite type and geometrically reduced (`finiteType_coreprX`,
  `isGeometricallyReduced_coreprX`).
* `AlgebraicGroup.Borel.mem_range_shearHom_iff`: the matrices `(1 x; 0 1)` are the points of `B`
  whose algebra map kills the kernel of the map `a ↦ 1`, `b ↦ T`, `d ↦ 1` of coordinate rings.
* `AlgebraicGroup.Borel.rootHom K`: the additive group in `GL₂`, through `B`; its image is the
  zero set of the kernel of a map of coordinate rings as well (`mem_range_rootHom_iff`).
-/

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGroup.Borel

section Group

variable (R : Type) [CommRing R]

/-- The group of invertible upper triangular `2 × 2` matrices over `R`, as a subgroup of the
group of invertible matrices: the matrices whose lower left entry is zero. -/
def upperTriangular : Subgroup (Matrix (Fin 2) (Fin 2) R)ˣ where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
    ring
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_apply]
    simp [hg]

variable {R}

theorem mem_upperTriangular {g : (Matrix (Fin 2) (Fin 2) R)ˣ} :
    g ∈ upperTriangular R ↔ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  Iff.rfl

variable (R)

/-- The diagonal entries of an upper triangular matrix: a homomorphism of monoids. -/
def diagHom : upperTriangular R →* R × R where
  toFun g := ((g.1 : Matrix (Fin 2) (Fin 2) R) 0 0, (g.1 : Matrix (Fin 2) (Fin 2) R) 1 1)
  map_one' := by simp
  map_mul' g h := by
    have hg : (g.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := g.2
    have hh : (h.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := h.2
    ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hh]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hg]

/-- The unipotent upper triangular matrices `(1 x; 0 1)`: the kernel of the diagonal. -/
def unipotent : Subgroup (upperTriangular R) :=
  (diagHom R).ker

instance : (unipotent R).Normal :=
  MonoidHom.normal_ker _

/-- The matrix `(1 x; 0 1)`, as a homomorphism from the additive group of `R`. -/
def shear : Multiplicative R →* upperTriangular R where
  toFun x := ⟨⟨!![1, Multiplicative.toAdd x; 0, 1], !![1, -Multiplicative.toAdd x; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩, by
    simp [mem_upperTriangular]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simp [Matrix.one_fin_two]
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    simp [add_comm]

theorem range_shear : (shear R).range = unipotent R := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    change ((1 : R), (1 : R)) = 1
    rfl
  · intro hg
    have h1 : ((g.1 : Matrix (Fin 2) (Fin 2) R) 0 0, (g.1 : Matrix (Fin 2) (Fin 2) R) 1 1) =
      (1, 1) := hg
    have h0 : (g.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := g.2
    refine ⟨Multiplicative.ofAdd ((g.1 : Matrix (Fin 2) (Fin 2) R) 0 1), ?_⟩
    apply Subtype.ext
    apply Units.ext
    change !![1, (g.1 : Matrix (Fin 2) (Fin 2) R) 0 1; 0, 1] = (g.1 : Matrix (Fin 2) (Fin 2) R)
    have h00 : (g.1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := congrArg Prod.fst h1
    have h11 : (g.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := congrArg Prod.snd h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h00, h11]

variable {R}

/-- A homomorphism of rings maps upper triangular matrices to upper triangular matrices. -/
def mapHom {S : Type} [CommRing S] (φ : R →+* S) : upperTriangular R →* upperTriangular S :=
  ((Units.map φ.mapMatrix.toMonoidHom).comp (upperTriangular R).subtype).codRestrict
    (upperTriangular S) fun g => by
      change φ ((g.1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0
      rw [show (g.1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 from g.2, map_zero]

theorem mapHom_shear {S : Type} [CommRing S] (φ : R →+* S) (x : R) :
    mapHom φ (shear R (Multiplicative.ofAdd x)) = shear S (Multiplicative.ofAdd (φ x)) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mapHom, shear]

end Group

section Functor

variable (K : Type) [Field K]

/-- The group functor `B` of invertible upper triangular `2 × 2` matrices. -/
def functor : CommAlgCat.{0} K ⥤ GrpCat.{0} where
  obj R := GrpCat.of (upperTriangular R)
  map f := GrpCat.ofHom (mapHom f.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The morphism of group functors from the additive group to `B` that sends `x` to the matrix
`(1 x; 0 1)`. -/
def shearHom : Ga.functor K ⟶ functor K where
  app R := GrpCat.ofHom (shear R)
  naturality {R _} f := GrpCat.hom_ext <| MonoidHom.ext fun x => (mapHom_shear f.hom.toRingHom
    (Multiplicative.toAdd (show Multiplicative R from x))).symm

end Functor

section CoordinateRing

variable (K : Type) [Field K]

/-- The polynomial ring `K[a, b, d]` in the entries of an upper triangular matrix `(a b; 0 d)`. -/
abbrev EntryPoly : Type := MvPolynomial (Fin 3) K

/-- The product `a d` of the diagonal entries. -/
def diagPoly : EntryPoly K :=
  MvPolynomial.X 0 * MvPolynomial.X 2

/-- The coordinate ring `K[a, b, d][1/(a d)]` of `B`. -/
abbrev CoordRing : Type := Localization.Away (diagPoly K)

/-- The entry `a`, `b` or `d` of the generic upper triangular matrix, in the coordinate ring. -/
def entry (i : Fin 3) : CoordRing K :=
  algebraMap (EntryPoly K) (CoordRing K) (MvPolynomial.X i)

theorem isUnit_entry_mul_entry : IsUnit (entry K 0 * entry K 2) := by
  rw [entry, entry, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (diagPoly K)

variable {K} in
/-- The upper triangular matrix of a map from the coordinate ring. -/
def matrixOf {Y : Type} [CommRing Y] [Algebra K Y] (f : CoordRing K →ₐ[K] Y) :
    Matrix (Fin 2) (Fin 2) Y :=
  !![f (entry K 0), f (entry K 1); 0, f (entry K 2)]

theorem isUnit_det_matrixOf {Y : Type} [CommRing Y] [Algebra K Y] (f : CoordRing K →ₐ[K] Y) :
    IsUnit (matrixOf f).det := by
  rw [matrixOf, Matrix.det_fin_two_of, mul_zero, sub_zero, ← map_mul]
  exact (isUnit_entry_mul_entry K).map f

/-- The algebra maps from the coordinate ring to `Y` are the invertible upper triangular
`2 × 2` matrices over `Y`: a map goes to the image of the generic matrix. -/
def points (Y : Type) [CommRing Y] [Algebra K Y] : (CoordRing K →ₐ[K] Y) ≃ upperTriangular Y where
  toFun f := ⟨((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_matrixOf K f)).unit, rfl⟩
  invFun g := IsLocalization.Away.liftAlgHom (diagPoly K)
    (f := MvPolynomial.aeval ![(g.1 : Matrix (Fin 2) (Fin 2) Y) 0 0,
      (g.1 : Matrix (Fin 2) (Fin 2) Y) 0 1, (g.1 : Matrix (Fin 2) (Fin 2) Y) 1 1]) (by
      have h := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
      rw [Matrix.det_fin_two, show (g.1 : Matrix (Fin 2) (Fin 2) Y) 1 0 = 0 from g.2, mul_zero,
        sub_zero] at h
      simpa [diagPoly] using h)
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (diagPoly K))
    apply MvPolynomial.algHom_ext
    intro i
    change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    fin_cases i <;> simp [matrixOf, entry] <;> rfl
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    have h0 : (g.1 : Matrix (Fin 2) (Fin 2) Y) 1 0 = 0 := g.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf, entry, IsLocalization.Away.liftAlgHom, h0]

theorem points_symm_entry {Y : Type} [CommRing Y] [Algebra K Y] (g : upperTriangular Y) :
    (points K Y).symm g (entry K 0) = (g.1 : Matrix (Fin 2) (Fin 2) Y) 0 0 ∧
      (points K Y).symm g (entry K 1) = (g.1 : Matrix (Fin 2) (Fin 2) Y) 0 1 ∧
        (points K Y).symm g (entry K 2) = (g.1 : Matrix (Fin 2) (Fin 2) Y) 1 1 := by
  have h := congrArg (fun u : upperTriangular Y => (u.1 : Matrix (Fin 2) (Fin 2) Y))
    ((points K Y).apply_symm_apply g)
  change matrixOf ((points K Y).symm g) = _ at h
  exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 1⟩

instance : Algebra.FiniteType K (CoordRing K) :=
  Algebra.FiniteType.trans (S := EntryPoly K) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (diagPoly K)) (CoordRing K))

/-- The group functor `B` is corepresented by the ring `K[a, b, d][1/(a d)]`. -/
def corep : (functor K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (CoordRing K)) where
  homEquiv {Y} :=
    { toFun := fun f => points K Y f.hom
      invFun := fun g => CommAlgCat.ofHom ((points K Y).symm g)
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        simp
      right_inv := fun g => (points K Y).apply_symm_apply g }
  homEquiv_comp {Y Y'} f g := by
    apply Subtype.ext
    apply Units.ext
    change matrixOf (g ≫ f).hom = f.hom.toRingHom.mapMatrix (matrixOf g.hom)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixOf]

instance isCorepresentable : (functor K ⋙ forget GrpCat).IsCorepresentable :=
  (corep K).isCorepresentable

/-- The coordinate ring of `B`, however it is chosen, is of finite type. -/
theorem finiteType_coreprX [(functor K ⋙ forget GrpCat).IsCorepresentable] :
    Algebra.FiniteType K (functor K ⋙ forget GrpCat).coreprX :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K (CoordRing K)))
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX)

/-- The coordinate ring of `B`, however it is chosen, is geometrically reduced. -/
theorem isGeometricallyReduced_coreprX [(functor K ⋙ forget GrpCat).IsCorepresentable] :
    Algebra.IsGeometricallyReduced K (functor K ⋙ forget GrpCat).coreprX := by
  have : Algebra.IsGeometricallyReduced K (CoordRing K) := GL2.isGeometricallyReduced_away K _
  exact Algebra.IsGeometricallyReduced.of_injective
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toAlgHom
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective

/-- The map of coordinate rings of the embedding `x ↦ (1 x; 0 1)` of the additive group in
`B`: it sends `a` and `d` to `1` and `b` to the variable. -/
def shearComap : CoordRing K →ₐ[K] Polynomial K :=
  IsLocalization.Away.liftAlgHom (diagPoly K)
    (f := MvPolynomial.aeval ![1, Polynomial.X, 1]) (by simp [diagPoly])

theorem shearComap_entry :
    shearComap K (entry K 0) = 1 ∧ shearComap K (entry K 1) = Polynomial.X ∧
      shearComap K (entry K 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    simp

/-- The algebra map of the matrix `(1 x; 0 1)` is the map of coordinate rings of the embedding
of the additive group followed by the evaluation at `x`. -/
theorem points_symm_shear {Y : Type} [CommRing Y] [Algebra K Y] (x : Y) :
    (points K Y).symm (shear Y (Multiplicative.ofAdd x)) =
      (Polynomial.aeval x).comp (shearComap K) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (diagPoly K))
  apply MvPolynomial.algHom_ext
  intro i
  obtain ⟨h0, h1, h2⟩ := points_symm_entry K (shear Y (Multiplicative.ofAdd x))
  obtain ⟨k0, k1, k2⟩ := shearComap_entry K
  fin_cases i
  · exact h0.trans (by
      change _ = Polynomial.aeval x (shearComap K (entry K 0))
      rw [k0, map_one]; rfl)
  · exact h1.trans (by
      change _ = Polynomial.aeval x (shearComap K (entry K 1))
      rw [k1, Polynomial.aeval_X]; rfl)
  · exact h2.trans (by
      change _ = Polynomial.aeval x (shearComap K (entry K 2))
      rw [k2, map_one]; rfl)

/-- A point of `B` is a matrix `(1 x; 0 1)` exactly when its algebra map kills the kernel of
the map of coordinate rings of the embedding of the additive group. -/
theorem mem_range_shearHom_iff (R : CommAlgCat.{0} K) (g : (functor K).obj R) :
    g ∈ ((shearHom K).app R).hom.range ↔
      RingHom.ker (shearComap K) ≤ RingHom.ker ((corep K).homEquiv.symm g).hom := by
  change g ∈ (shear R).range ↔ RingHom.ker (shearComap K) ≤ RingHom.ker ((points K R).symm g)
  constructor
  · rintro ⟨x, rfl⟩
    rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from rfl, points_symm_shear]
    intro y hy
    change Polynomial.aeval _ (shearComap K y) = 0
    rw [show shearComap K y = 0 from hy, map_zero]
  · intro h
    obtain ⟨h0, -, h2⟩ := points_symm_entry K (show upperTriangular R from g)
    obtain ⟨k0, -, k2⟩ := shearComap_entry K
    have e0 : (points K R).symm g (entry K 0 - 1) = 0 :=
      h (show shearComap K (entry K 0 - 1) = 0 by rw [map_sub, k0, map_one, sub_self])
    have e2 : (points K R).symm g (entry K 2 - 1) = 0 :=
      h (show shearComap K (entry K 2 - 1) = 0 by rw [map_sub, k2, map_one, sub_self])
    rw [map_sub, map_one, sub_eq_zero] at e0 e2
    rw [range_shear]
    exact Prod.ext (h0.symm.trans e0) (h2.symm.trans e2)

end CoordinateRing

section GL2

variable (K : Type) [Field K]

/-- The inclusion of `B` in `GL₂`, as a morphism of group functors. -/
def inclusion : functor K ⟶ Module.generalLinearGroupFunctor K (Fin 2 → K) where
  app R := GrpCat.ofHom ((GL2.matEquiv K R).symm.toMonoidHom.comp (upperTriangular R).subtype)
  naturality {R S} f := by
    refine GrpCat.hom_ext <| MonoidHom.ext fun g => ?_
    apply (GL2.matEquiv K S).injective
    change GL2.matEquiv K S ((GL2.matEquiv K S).symm (mapHom f.hom.toRingHom g).1) =
      GL2.matEquiv K S (Units.map (Module.End.baseChangeAlgHom f.hom)
        ((GL2.matEquiv K R).symm g.1))
    rw [GL2.matEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl

/-- The morphism of group functors from the additive group to `GL₂` that sends `x` to the
automorphism with matrix `(1 x; 0 1)`. -/
def rootHom : Ga.functor K ⟶ Module.generalLinearGroupFunctor K (Fin 2 → K) :=
  shearHom K ≫ inclusion K

theorem matEquiv_rootHom (R : CommAlgCat.{0} K) (x : (Ga.functor K).obj R) :
    GL2.matEquiv K R (((rootHom K).app R).hom x) = (shear R x).1 :=
  (GL2.matEquiv K R).apply_symm_apply _

theorem gl2_points_symm_apply {Y : Type} [CommRing Y] [Algebra K Y]
    (g : (Matrix (Fin 2) (Fin 2) Y)ˣ) (i j : Fin 2) :
    (GL2.points K Y).symm g (algebraMap (GL2.EntryPoly K) (GL2.CoordRing K)
      (MvPolynomial.X (i, j))) = (g : Matrix (Fin 2) (Fin 2) Y) i j :=
  congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) Y)ˣ =>
    (u : Matrix (Fin 2) (Fin 2) Y)) ((GL2.points K Y).apply_symm_apply g)) i) j

/-- The map of coordinate rings of the embedding `x ↦ (1 x; 0 1)` of the additive group in
`GL₂`: it sends the generic matrix to `(1 T; 0 1)`. -/
def rootComap : GL2.CoordRing K →ₐ[K] Polynomial K :=
  IsLocalization.Away.liftAlgHom (GL2.detPoly K)
    (f := MvPolynomial.aeval fun ij : Fin 2 × Fin 2 =>
      (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial K)) ij.1 ij.2) (by
      rw [GL2.det_map_aeval]
      simp [Matrix.det_fin_two])

theorem rootComap_apply (i j : Fin 2) :
    rootComap K (algebraMap (GL2.EntryPoly K) (GL2.CoordRing K) (MvPolynomial.X (i, j))) =
      (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial K)) i j := by
  change IsLocalization.lift _ (algebraMap _ _ _) = _
  rw [IsLocalization.lift_eq]
  simp

/-- The algebra map of the matrix `(1 x; 0 1)` is evaluation at `x` after the map of coordinate
rings of the embedding of the additive group. -/
theorem gl2_points_symm_shear {Y : Type} [CommRing Y] [Algebra K Y] (x : Multiplicative Y) :
    (GL2.points K Y).symm (shear Y x).1 =
      (Polynomial.aeval (Multiplicative.toAdd x)).comp (rootComap K) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (GL2.detPoly K))
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  refine (gl2_points_symm_apply K _ i j).trans ?_
  change _ = Polynomial.aeval _ (rootComap K (algebraMap (GL2.EntryPoly K) (GL2.CoordRing K)
    (MvPolynomial.X (i, j))))
  rw [rootComap_apply]
  fin_cases i <;> fin_cases j <;> simp [shear]

/-- The map of coordinate rings `rootComap` classifies the image, under the embedding of the
additive group in `GL₂`, of the universal point `T` of the additive group. -/
theorem homEquiv_symm_rootHom :
    (GL2.corep K).homEquiv.symm (((rootHom K).app (CommAlgCat.of K (Polynomial K))).hom
      ((Ga.corep K).homEquiv (𝟙 (CommAlgCat.of K (Polynomial K))))) =
      CommAlgCat.ofHom (rootComap K) := by
  have h0 : (Ga.corep K).homEquiv (𝟙 (CommAlgCat.of K (Polynomial K))) =
      (Multiplicative.ofAdd (Polynomial.X : Polynomial K) : Multiplicative (Polynomial K)) := rfl
  rw [h0]
  have h1 := matEquiv_rootHom K (CommAlgCat.of K (Polynomial K))
    (Multiplicative.ofAdd (Polynomial.X : Polynomial K) : Multiplicative (Polynomial K))
  have h2 := gl2_points_symm_shear K
    (Multiplicative.ofAdd (Polynomial.X : Polynomial K) : Multiplicative (Polynomial K))
  have h3 : (GL2.corep K).homEquiv.symm (((rootHom K).app (CommAlgCat.of K (Polynomial K))).hom
      (Multiplicative.ofAdd (Polynomial.X : Polynomial K) : Multiplicative (Polynomial K))) =
      CommAlgCat.ofHom ((GL2.points K (Polynomial K)).symm (GL2.matEquiv K (Polynomial K)
        (((rootHom K).app (CommAlgCat.of K (Polynomial K))).hom
          (Multiplicative.ofAdd (Polynomial.X : Polynomial K) : Multiplicative (Polynomial K))))) :=
    rfl
  rw [h3, h1, h2]
  refine congrArg CommAlgCat.ofHom (AlgHom.ext fun y => ?_)
  exact Polynomial.aeval_X_left_apply _

/-- The map of coordinate rings of the embedding of the additive group in `GL₂` is surjective. -/
theorem rootComap_surjective : Function.Surjective (rootComap K) := fun p =>
  ⟨Polynomial.aeval (algebraMap (GL2.EntryPoly K) (GL2.CoordRing K) (MvPolynomial.X (0, 1))) p, by
    rw [← Polynomial.aeval_algHom_apply, rootComap_apply]
    simp⟩

/-- The map of coordinate rings of the embedding of the additive group in `GL₂` is not
injective: it kills the lower left entry of the generic matrix, which is not zero. -/
theorem not_injective_rootComap : ¬ Function.Injective (rootComap K) := fun h => by
  have h0 : algebraMap (GL2.EntryPoly K) (GL2.CoordRing K) (MvPolynomial.X (1, 0)) = 0 :=
    h (by rw [rootComap_apply, map_zero]; simp)
  have h1 := gl2_points_symm_apply K (Y := K) (GL2.swapMatrix (F := K)) 1 0
  rw [h0, map_zero] at h1
  simp [GL2.swapMatrix] at h1

/-- A point of `GL₂` has a matrix `(1 x; 0 1)` exactly when its algebra map kills the kernel of
the map of coordinate rings of the embedding of the additive group. -/
theorem mem_range_rootHom_iff (R : CommAlgCat.{0} K)
    (g : (Module.generalLinearGroupFunctor K (Fin 2 → K)).obj R) :
    g ∈ ((rootHom K).app R).hom.range ↔
      RingHom.ker (rootComap K) ≤ RingHom.ker ((GL2.corep K).homEquiv.symm g).hom := by
  change g ∈ ((rootHom K).app R).hom.range ↔
    RingHom.ker (rootComap K) ≤ RingHom.ker ((GL2.points K R).symm (GL2.matEquiv K R g))
  constructor
  · rintro ⟨x, rfl⟩
    rw [matEquiv_rootHom]
    have h : (GL2.points K R).symm (shear R x).1 =
        (Polynomial.aeval (Multiplicative.toAdd (show Multiplicative R from x))).comp
          (rootComap K) := gl2_points_symm_shear K (show Multiplicative R from x)
    rw [h]
    intro y hy
    change Polynomial.aeval _ (rootComap K y) = 0
    rw [show rootComap K y = 0 from hy, map_zero]
  · intro h
    have key : ∀ (i j : Fin 2) (c : K), (!![1, Polynomial.X; 0, 1] :
        Matrix (Fin 2) (Fin 2) (Polynomial K)) i j = Polynomial.C c →
        (GL2.matEquiv K R g : Matrix (Fin 2) (Fin 2) R) i j = algebraMap K R c := by
      intro i j c hc
      have h1 : (GL2.points K R).symm (GL2.matEquiv K R g)
          (algebraMap (GL2.EntryPoly K) (GL2.CoordRing K) (MvPolynomial.X (i, j)) -
            algebraMap K (GL2.CoordRing K) c) = 0 :=
        h (show rootComap K _ = 0 by
          rw [map_sub, rootComap_apply, hc, AlgHom.commutes, Polynomial.algebraMap_eq, sub_self])
      rw [map_sub, gl2_points_symm_apply, AlgHom.commutes, sub_eq_zero] at h1
      exact h1
    have h00 := key 0 0 1 (by simp)
    have h10 := key 1 0 0 (by simp)
    have h11 := key 1 1 1 (by simp)
    rw [map_one] at h00 h11
    rw [map_zero] at h10
    refine ⟨Multiplicative.ofAdd ((GL2.matEquiv K R g : Matrix (Fin 2) (Fin 2) R) 0 1), ?_⟩
    apply (GL2.matEquiv K R).injective
    refine (matEquiv_rootHom K R _).trans ?_
    apply Units.ext
    change !![1, (GL2.matEquiv K R g : Matrix (Fin 2) (Fin 2) R) 0 1; 0, 1] =
      (GL2.matEquiv K R g : Matrix (Fin 2) (Fin 2) R)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

end GL2

end AlgebraicGroup.Borel
