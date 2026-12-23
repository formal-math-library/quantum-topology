import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.SL2

/-!
# The upper triangular Borel subgroup of the special linear group

The upper triangular matrices of determinant one over a field `K` are a closed subgroup `borel K` of
the group scheme `SL₂`, with the ring of functions `K[a, b][1 / a]`.

* `isSmooth_functor`, `isConnected_functor`, `isSolvable_upperTriangular`: the subgroup is smooth,
  connected and solvable.
* `eq_top_of_upperTriangular_le`: over a field every larger subgroup of `SL(2, F)` is the whole
  group.
* `isBorel_borel`: the subgroup is a Borel subgroup.
-/

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace ComplementaryLemmas.SpecialLinearBorel

section Ring

variable (R : Type*) [CommRing R]

/-- The upper triangular matrices of determinant one. -/
def upperTriangular : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) where
  carrier := {g | g.1 1 0 = 0}
  mul_mem' {x y} hx hy := by
    change (x.1 * y.1) 1 0 = 0
    rw [Set.mem_ofPred_eq] at hx hy
    rw [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, zero_mul, mul_zero, add_zero]
  one_mem' := by simp
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq] at *
    change x.1.adjugate 1 0 = 0
    rw [Matrix.adjugate_fin_two]
    simp [hx]

variable {R}

theorem mem_upperTriangular {g : Matrix.SpecialLinearGroup (Fin 2) R} :
    g ∈ upperTriangular R ↔ g.1 1 0 = 0 := Iff.rfl

/-- A ring homomorphism acts on the entries of upper triangular matrices. -/
def mapUpper {S : Type*} [CommRing S] (φ : R →+* S) : upperTriangular R →* upperTriangular S :=
  ((Matrix.SpecialLinearGroup.map φ).comp (upperTriangular R).subtype).codRestrict
    (upperTriangular S) fun g ↦ (congrArg φ g.2).trans (map_zero φ)

end Ring

variable (K : Type u) [Field K]

/-- The group functor of the upper triangular matrices of determinant one. -/
def functor : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (upperTriangular R)
  map φ := GrpCat.ofHom (mapUpper φ.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the upper triangular matrices. -/
def inclusion : functor K ⟶ AlgebraicGroup.SL2.functor K where
  app R := GrpCat.ofHom (upperTriangular R).subtype
  naturality _ _ _ := rfl

/-- The ring `K[a, b][1 / a]`. -/
abbrev CoordRing : Type u := Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)

/-- The upper left entry as a function on the upper triangular matrices. -/
def corner : CoordRing K := algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X 0)

/-- The upper right entry as a function on the upper triangular matrices. -/
def offDiagonal : CoordRing K := algebraMap (MvPolynomial (Fin 2) K) _ (MvPolynomial.X 1)

/-- The lower right entry as a function on the upper triangular matrices. -/
def cornerInv : CoordRing K :=
  IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)

theorem corner_mul_cornerInv : corner K * cornerInv K = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem det_eq {Y : Type*} [CommRing Y] (g : upperTriangular Y) : g.1.1 0 0 * g.1.1 1 1 = 1 := by
  have h := g.1.det_coe
  rwa [Matrix.det_fin_two, mem_upperTriangular.1 g.2, mul_zero, sub_zero] at h

/-- The evaluation of the functions on the upper triangular matrices at one of them. -/
def evalHom {Y : Type u} [CommRing Y] [Algebra K Y] (g : upperTriangular Y) : CoordRing K →ₐ[K] Y :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
    (f := MvPolynomial.aeval ![g.1.1 0 0, g.1.1 0 1]) (by
      rw [MvPolynomial.aeval_X]
      exact .of_mul_eq_one _ (det_eq g))

theorem evalHom_algebraMap {Y : Type u} [CommRing Y] [Algebra K Y] (g : upperTriangular Y)
    (p : MvPolynomial (Fin 2) K) :
    evalHom K g (algebraMap _ _ p) = MvPolynomial.aeval ![g.1.1 0 0, g.1.1 0 1] p :=
  IsLocalization.lift_eq _ _

/-- The maps from the ring `K[a, b][1 / a]` are the upper triangular matrices of determinant
one. -/
def points (Y : Type u) [CommRing Y] [Algebra K Y] : (CoordRing K →ₐ[K] Y) ≃ upperTriangular Y where
  toFun f := ⟨⟨!![f (corner K), f (offDiagonal K); 0, f (cornerInv K)], by
    rw [Matrix.det_fin_two_of, ← map_mul, corner_mul_cornerInv, map_one, mul_zero, sub_zero]⟩, rfl⟩
  invFun := evalHom K
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin 2) K))
    apply MvPolynomial.algHom_ext
    intro i
    refine (evalHom_algebraMap K _ _).trans ?_
    rw [MvPolynomial.aeval_X]
    fin_cases i <;> rfl
  right_inv g := by
    have h0 : evalHom K g (corner K) = g.1.1 0 0 := by
      rw [corner, evalHom_algebraMap, MvPolynomial.aeval_X]
      rfl
    have h1 : evalHom K g (offDiagonal K) = g.1.1 0 1 := by
      rw [offDiagonal, evalHom_algebraMap, MvPolynomial.aeval_X]
      rfl
    have h2 : evalHom K g (cornerInv K) = g.1.1 1 1 := by
      have h := congrArg (evalHom K g) (corner_mul_cornerInv K)
      rw [map_mul, map_one, h0] at h
      linear_combination g.1.1 1 1 * h - evalHom K g (cornerInv K) * det_eq g
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact (mem_upperTriangular.1 g.2).symm
    · exact h2

/-- The upper triangular matrices are corepresented by the ring `K[a, b][1 / a]`. -/
def corep : (functor K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (CoordRing K)) where
  homEquiv {Y} :=
    { toFun := fun f ↦ points K Y f.hom
      invFun := fun g ↦ CommAlgCat.ofHom ((points K Y).symm g)
      left_inv := fun f ↦ CommAlgCat.hom_ext ((points K Y).left_inv f.hom)
      right_inv := fun g ↦ (points K Y).right_inv g }
  homEquiv_comp {Y Y'} f g := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact (map_zero f.hom).symm
    · rfl

instance : (functor K ⋙ forget GrpCat).IsCorepresentable :=
  (corep K).isCorepresentable

/-- The functions on the upper triangular matrices are generated by the entries. -/
theorem surjective_evalHom_inclusion :
    Function.Surjective (AlgebraicGroup.SL2.evalHom K
      (points K (CoordRing K) (AlgHom.id K (CoordRing K))).1) := by
  intro z
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) z
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] AlgebraicGroup.SL2.CoordRing K :=
    MvPolynomial.aeval fun j ↦ Ideal.Quotient.mk _ (MvPolynomial.X (0, j))
  have h : (AlgebraicGroup.SL2.evalHom K
      (points K (CoordRing K) (AlgHom.id K (CoordRing K))).1).comp ψ =
        IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (CoordRing K) := by
    ext j
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgebraicGroup.SL2.evalHom_mk_X]
    fin_cases j <;> rfl
  refine ⟨ψ p * Ideal.Quotient.mk _ (MvPolynomial.X (1, 1)) ^ n, ?_⟩
  rw [map_mul, map_pow, AlgebraicGroup.SL2.evalHom_mk_X, ← AlgHom.comp_apply, h]
  change algebraMap _ (CoordRing K) p * cornerInv K ^ n = z
  have h1 := corner_mul_cornerInv K
  rw [← hp, mul_assoc, ← mul_pow]
  exact (congrArg (z * · ^ n) h1).trans (by rw [one_pow, mul_one])

/-- The upper triangular matrices are a closed subgroup of `SL₂`. -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding (inclusion K) :=
  (isClosedEmbedding_iff_surjective (inclusion K) (corep K) (AlgebraicGroup.SL2.corep K)).2
    (surjective_evalHom_inclusion K)

/-- The closed subgroup of the upper triangular matrices. -/
def borel : ClosedSubgroup (AlgebraicGroup.SL2.functor K) where
  group := functor K
  ι := inclusion K
  isClosedEmbedding := isClosedEmbedding_inclusion K

/-- The group of the upper triangular matrices is smooth. -/
theorem isSmooth_functor : IsSmooth (functor K) :=
  ⟨Algebra.FiniteType.equiv (Algebra.FiniteType.trans (S := MvPolynomial (Fin 2) K) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (MvPolynomial.X 0)) (CoordRing K)))
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX),
    have := AlgebraicGroup.SL2.isGeometricallyReduced_localizationAway K
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
    Algebra.IsGeometricallyReduced.of_injective
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toAlgHom
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective⟩

/-- The group of the upper triangular matrices is connected. -/
theorem isConnected_functor : IsConnected (functor K) := by
  have : IsDomain (CoordRing K) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))
  have : IsDomain (AlgebraicGeometry.FunctorOfPoints.ringOfFunctions (C := CommAlgCat.{u} K)
      (functor K ⋙ forget GrpCat)) :=
    (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.injective.isDomain
      (CommAlgCat.algEquivOfIso (corep K).isoCoreprX).symm.toRingEquiv.toRingHom
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum _))

section Solvable

variable {R : Type*} [CommRing R]

/-- The upper unitriangular matrix with the upper right entry `x`. -/
def unipotent : Multiplicative R →* upperTriangular R where
  toFun x := ⟨⟨!![1, x.toAdd; 0, 1], by simp⟩, rfl⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [Matrix.one_fin_two]
  map_mul' x y := by
    refine Subtype.ext (Subtype.ext ?_)
    change _ = !![1, x.toAdd; 0, 1] * !![1, y.toAdd; 0, 1]
    simp [add_comm]

/-- The upper left entry of an upper triangular matrix. -/
def cornerHom : upperTriangular R →* R where
  toFun g := g.1.1 0 0
  map_one' := by simp
  map_mul' x y := by
    change (x.1.1 * y.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, mem_upperTriangular.1 y.2, mul_zero, add_zero]

/-- The group of the upper triangular matrices is solvable. -/
instance isSolvable_upperTriangular : Group.IsSolvable (upperTriangular R) := by
  refine Group.isSolvable_of_ker_le_range unipotent cornerHom.toHomUnits fun g hg ↦ ?_
  have h0 : g.1.1 0 0 = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hg)
  have h1 := det_eq g
  rw [h0, one_mul] at h1
  refine ⟨.ofAdd (g.1.1 0 1), Subtype.ext (Subtype.ext ?_)⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0.symm
  · rfl
  · exact (mem_upperTriangular.1 g.2).symm
  · exact h1.symm

end Solvable

section Maximal

variable {F : Type*} [Field F]

/-- Two matrices of determinant one with nonzero lower left entries differ by upper triangular
factors. -/
theorem mul_mul_eq {a b c d a' b' c' d' : F} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) :
    !![c / c', (a' - c / c' * a) / c; 0, c' / c] * !![a, b; c, d] *
      !![1, (c / c' * d' - d) / c; 0, 1] = !![a', b'; c', d'] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
    ring
  · field_simp
    linear_combination c * c' * h' - c * c' * h
  · field_simp
  · field_simp
    ring

/-- A subgroup of `SL(2, F)` that contains the upper triangular matrices and one other matrix is the
whole group. -/
theorem eq_top_of_upperTriangular_le {M : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)}
    (hM : upperTriangular F ≤ M) {h : Matrix.SpecialLinearGroup (Fin 2) F} (hh : h ∈ M)
    (hc : h.1 1 0 ≠ 0) : M = ⊤ := by
  refine (Subgroup.eq_top_iff' M).2 fun g ↦ ?_
  by_cases hg : g.1 1 0 = 0
  · exact hM hg
  have h1 := h.det_coe
  have h2 := g.det_coe
  rw [Matrix.det_fin_two] at h1 h2
  let b₁ : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![h.1 1 0 / g.1 1 0, (g.1 0 0 - h.1 1 0 / g.1 1 0 * h.1 0 0) / h.1 1 0;
      0, g.1 1 0 / h.1 1 0], by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, div_mul_div_cancel₀ hg, div_self hc]⟩
  let b₂ : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![1, (h.1 1 0 / g.1 1 0 * g.1 1 1 - h.1 1 1) / h.1 1 0; 0, 1], by simp⟩
  have e : b₁ * h * b₂ = g := by
    refine Subtype.ext ?_
    change b₁.1 * h.1 * b₂.1 = g.1
    rw [Matrix.eta_fin_two h.1, Matrix.eta_fin_two g.1]
    exact mul_mul_eq hc hg h1 h2
  rw [← e]
  exact mul_mem (mul_mem (hM rfl) hh) (hM rfl)

/-- Over an algebraically closed field the upper triangular matrices are a maximal solvable subgroup
of `SL(2, F)`. -/
theorem le_upperTriangular_of_isSolvable [IsAlgClosed F]
    {M : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)} [Group.IsSolvable M]
    (hM : upperTriangular F ≤ M) : M ≤ upperTriangular F := by
  intro h hh
  by_contra hc
  have hMtop := eq_top_of_upperTriangular_le hM hh hc
  subst hMtop
  let t : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![1, 1; 0, 1], by simp⟩
  rcases AlgebraicGroup.SL2.eq_one_or_eq_neg_one_of_mem ⊤ (Subgroup.mem_top t) with h1 | h1
  · simpa [t] using congrArg (fun g ↦ g.1 0 1) h1
  · simpa [t] using congrArg (fun g ↦ g 0 1) h1

end Maximal

/-- The upper triangular matrices are a Borel subgroup of `SL₂`. -/
theorem isBorel_borel : (borel K).IsBorel := by
  refine ⟨isSmooth_functor K, isConnected_functor K, isSolvable_upperTriangular,
    fun H hH _ hs hle R ↦ ?_⟩
  let c := (H.group ⋙ forget GrpCat).corepresentableBy
  let u : H.group.obj ((H.group ⋙ forget GrpCat).coreprX) := c.homEquiv (𝟙 _)
  let M (S : CommAlgCat (AlgebraicClosure K)) (y : H.group.obj S) :
    Matrix.SpecialLinearGroup (Fin 2) S := (H.ι.app S).hom y
  have hM {S : CommAlgCat (AlgebraicClosure K)} (y : H.group.obj S) :
      (M S y).1 1 0 = (c.homEquiv.symm y).hom ((M _ u).1 1 0) := by
    have hy : y = (H.group.map (c.homEquiv.symm y)).hom u := by
      refine (c.homEquiv.apply_symm_apply y).symm.trans ?_
      exact (congrArg c.homEquiv (Category.id_comp _).symm).trans (c.homEquiv_comp _ _)
    conv_lhs => rw [hy]
    exact congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) S ↦ g.1 1 0)
      (NatTrans.naturality_apply (Functor.whiskerRight H.ι (forget GrpCat)) (c.homEquiv.symm y) u)
  have h0 : (M _ u).1 1 0 = 0 := by
    by_contra hz
    have hft : Algebra.FiniteType (AlgebraicClosure K) ((H.group ⋙ forget GrpCat).coreprX) := hH.1
    have hred := hH.2
    have : IsReduced ((H.group ⋙ forget GrpCat).coreprX) :=
      Algebra.isReduced_of_isGeometricallyReduced (AlgebraicClosure K)
    obtain ⟨p, hp⟩ := AlgebraicGroup.SL2.exists_algHom_apply_ne_zero (K := AlgebraicClosure K)
      (AlgebraicClosure K) hz
    let φ : H.group.obj (.of _ (AlgebraicClosure K)) →*
      Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K) := (H.ι.app _).hom
    have : Group.IsSolvable φ.range :=
      Group.isSolvable_of_surjective φ.rangeRestrict_surjective
    have h1 := le_upperTriangular_of_isSolvable (M := φ.range)
      fun g hg ↦ hle (.of _ _) ⟨⟨g, hg⟩, rfl⟩
    have h2 := h1 ⟨c.homEquiv (CommAlgCat.ofHom p), rfl⟩
    exact hp ((congrArg (fun q ↦ q.hom ((M _ u).1 1 0))
      (c.homEquiv.symm_apply_apply (CommAlgCat.ofHom p))).symm.trans ((hM _).symm.trans h2))
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨M R y, (hM y).trans ((congrArg _ h0).trans (map_zero _))⟩, rfl⟩

end ComplementaryLemmas.SpecialLinearBorel
