import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.AlgebraicGeometry.Group.Cocharacter
import Canon.AlgebraicGeometry.Stack.BunG
import Canon.RepresentationTheory.Lie.ParabolicWeights

universe u

noncomputable section

open CategoryTheory TensorProduct HopfAlgebra HopfAlgebra.SplitReductiveGroup
  ReductivePinningSanity.GL2 AlgebraicGeometry.AffineGroupScheme

namespace ReductiveRepresentationSanity

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- `𝔾_m` over `ℚ`. -/
abbrev Gm := splitTorus ℚ

/-- `ℚ[ℤ]`, the coordinate ring of `𝔾_m`. -/
abbrev Hm := AddMonoidAlgebra ℚ ℤ

/-- `g ↦ g(tⁿ)`, a character of `𝔾_m(R)` (`tⁿ` is grouplike). -/
def evalSingle (n : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] : WithConv (Hm →ₐ[ℚ] R) →* R where
  toFun f := f.ofConv (AddMonoidAlgebra.single n 1)
  map_one' := (AlgHom.convOne_apply _).trans (by rw [AddMonoidAlgebra.counit_single]; simp)
  map_mul' f g := AddMonoidAlgebra.convMul_algHom_single_one f g n

/-- The character `t ↦ tⁿ` of `𝔾_m`, acting by scalars on the `ℚ`-module `V`. -/
def charRep (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] :
    Representation (convPointsFunctor ℚ Hm) V where
  app R := GrpCat.ofHom ((Units.map (algebraMap R (Module.End R (R ⊗[ℚ] V))).toMonoidHom).comp
    (Units.map (evalSingle n R)))
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext
    fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      change (algebraMap S (Module.End S (S ⊗[ℚ] V))
          (φ.hom (g.val.ofConv (AddMonoidAlgebra.single n 1)))) (s ⊗ₜ v) =
        Module.End.baseChangeAlgHom φ.hom (algebraMap R (Module.End R (R ⊗[ℚ] V))
          (g.val.ofConv (AddMonoidAlgebra.single n 1))) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The points of `𝔾_m` commute. -/
lemma gm_comm {R : Type} [CommRing R] [Algebra ℚ R] (p q : Points ℚ Hm R) : p * q = q * p :=
  Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => by
    rw [Units.val_mul, Units.val_mul]
    exact (AddMonoidAlgebra.convMul_algHom_single_one _ _ x).trans ((mul_comm _ _).trans
      (AddMonoidAlgebra.convMul_algHom_single_one _ _ x).symm)) (Subsingleton.elim _ _)))

/-- The universal point `t ∈ T(ℚ[ℤ])` acts on `V` through `tⁿ`. -/
lemma charRep_univ (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) :
    Units.val (α := Module.End Hm (Hm ⊗[ℚ] V)) (((charRep n V).app (CommAlgCat.of ℚ Hm)).hom
      (torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ))) (1 ⊗ₜ v) =
        AddMonoidAlgebra.single n 1 ⊗ₜ v := by
  change AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ) (AddMonoidAlgebra.single n 1) •
    ((1 : Hm) ⊗ₜ[ℚ] v) = _
  rw [AddMonoidAlgebra.lift_single, one_smul, smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- Every vector of `charRep n V` has weight `n`. -/
lemma charRep_mem (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) :
    v ∈ Gm.weightSpace (charRep n V) n :=
  LinearMap.mem_ker.mpr (sub_eq_zero.mpr (charRep_univ n v))

/-- `n` is the only weight of `charRep n V`. -/
lemma charRep_weight {n μ : ℤ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (h : Gm.weightSpace (charRep n V) μ ≠ ⊥) : μ = n := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h2 := (charRep_univ n v).symm.trans (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
  by_contra hne
  let L : Hm →ₗ[ℚ] ℚ := Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have key : ∀ a : ℤ, L (AddMonoidAlgebra.single a 1) = if a = n then 1 else 0 := fun a => by
    rw [← Finsupp.single_apply]; rfl
  have h3 := congrArg (fun z => TensorProduct.lid ℚ V (L.rTensor V z)) h2
  simp only [TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, key] at h3
  simp only [↓reduceIte, if_neg hne, one_smul, zero_smul] at h3
  exact hv0 h3

/-- The weights of `charRep n V` are `≤ n` (no roots: `= n`). -/
lemma charRep_le (n : ℤ) {V : Type} [AddCommGroup V] [Module ℚ V] (μ : ℤ)
    (h : Gm.weightSpace (charRep n V) μ ≠ ⊥) : (emptyBase ℤ).RationalDominanceLE μ n := by
  rw [charRep_weight h, RootPairing.Base.RationalDominanceLE, sub_self, tmul_zero]
  exact zero_mem _

/-- For a representation `σ` of `𝔾_m` and `m ∈ M_n`, `σ(g)(1 ⊗ m) = g(tⁿ) ⊗ m`. -/
lemma weight_action {M : Type} [AddCommGroup M] [Module ℚ M]
    (σ : Representation (convPointsFunctor ℚ Hm) M) {n : ℤ} {m : M}
    (hm : m ∈ Gm.weightSpace σ n) (R : CommAlgCat.{0} ℚ) (g : Points ℚ Hm R) :
    Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom g) (1 ⊗ₜ m) =
      g.val.ofConv (AddMonoidAlgebra.single n 1) ⊗ₜ m := by
  let t : Points ℚ Hm (CommAlgCat.of ℚ Hm) :=
    torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ)
  have ht : pointsMap ℚ Hm g.val.ofConv t = g :=
    Units.ext (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun x => by
      change g.val.ofConv (AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
        (AddMonoidAlgebra.single x 1)) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl) (Subsingleton.elim _ _)))
  have hw : Units.val (α := Module.End Hm (Hm ⊗[ℚ] M)) ((σ.app (CommAlgCat.of ℚ Hm)).hom t)
      (1 ⊗ₜ m) = AddMonoidAlgebra.single n 1 ⊗ₜ m :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
  have hnat := congrArg (fun F => Units.val (α := Module.End R (R ⊗[ℚ] M)) (F.hom t) (1 ⊗ₜ m))
    (σ.naturality (CommAlgCat.ofHom g.val.ofConv))
  calc Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom g) (1 ⊗ₜ m)
      = Units.val (α := Module.End R (R ⊗[ℚ] M)) ((σ.app R).hom (pointsMap ℚ Hm g.val.ofConv t))
          (1 ⊗ₜ m) := by rw [ht]
    _ = Module.End.baseChangeAlgHom g.val.ofConv (Units.val (α := Module.End Hm (Hm ⊗[ℚ] M))
          ((σ.app (CommAlgCat.of ℚ Hm)).hom t)) (1 ⊗ₜ m) := hnat
    _ = _ := by
      change LinearMap.liftBaseChange R _ (1 ⊗ₜ m) = _
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      change g.val.ofConv.toLinearMap.rTensor M (Units.val (α := Module.End Hm (Hm ⊗[ℚ] M))
          ((σ.app (CommAlgCat.of ℚ Hm)).hom t) (1 ⊗ₜ m)) = _
      rw [hw, LinearMap.rTensor_tmul]
      rfl

/-- Between scalar representations with the same character every linear map is
equivariant. -/
lemma charRep_equivariant (n : ℤ) {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (f : V →ₗ[ℚ] W) : IsEquivariant (charRep n V) (charRep n W) f :=
  fun R g => LinearMap.ext fun x => by
    change g.val.ofConv (AddMonoidAlgebra.single n 1) • f.baseChange R x =
      f.baseChange R (g.val.ofConv (AddMonoidAlgebra.single n 1) • x)
    exact (map_smul _ _ _).symm

/-- `(a, b)` acting on `R ⊗ ℚ²` by `a` on the first factor and `b` on the second. -/
def twoScalar (R : Type) [CommRing R] [Algebra ℚ R] :
    R × R →* Module.End R (R ⊗[ℚ] (ℚ × ℚ)) where
  toFun a := a.1 • (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ).baseChange R +
    a.2 • (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ).baseChange R
  map_one' := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r p => simp [← tmul_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' a b := LinearMap.ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r p => simp [smul_tmul', mul_smul, Prod.mk_zero_zero, tmul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma twoScalar_tmul {R : Type} [CommRing R] [Algebra ℚ R] (a : R × R) (r : R) (p : ℚ × ℚ) :
    twoScalar R a (r ⊗ₜ p) = (a.1 * r) ⊗ₜ (p.1, 0) + (a.2 * r) ⊗ₜ (0, p.2) := by
  simp [twoScalar, smul_tmul']

/-- `ℚ² = k_n ⊕ k_m`, `𝔾_m` acting by `tⁿ` on the first factor and `tᵐ` on the second
(the two-character analogue of `charRep`). -/
def twoCharRep (n m : ℤ) : Representation (convPointsFunctor ℚ Hm) (ℚ × ℚ) where
  app R := GrpCat.ofHom ((Units.map (twoScalar R)).comp
    (Units.map ((evalSingle n R).prod (evalSingle m R))))
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext
    fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      change twoScalar S (φ.hom (g.val.ofConv (AddMonoidAlgebra.single n 1)),
          φ.hom (g.val.ofConv (AddMonoidAlgebra.single m 1))) (s ⊗ₜ v) =
        Module.End.baseChangeAlgHom φ.hom (twoScalar R (g.val.ofConv (AddMonoidAlgebra.single n 1),
          g.val.ofConv (AddMonoidAlgebra.single m 1))) (s ⊗ₜ v)
      simp [twoScalar_tmul, Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The universal point `t ∈ T(ℚ[ℤ])` acts on `k_n ⊕ k_m` by `(tⁿ, tᵐ)`. -/
lemma twoCharRep_univ (n m : ℤ) (p : ℚ × ℚ) :
    Units.val (α := Module.End Hm (Hm ⊗[ℚ] (ℚ × ℚ))) (((twoCharRep n m).app
      (CommAlgCat.of ℚ Hm)).hom (torusPoint (Gm.torus : Hm →ₐ[ℚ] Hm) (AddMonoidAlgebra.of ℚ ℤ)))
        (1 ⊗ₜ p) =
      AddMonoidAlgebra.single n 1 ⊗ₜ (p.1, 0) + AddMonoidAlgebra.single m 1 ⊗ₜ (0, p.2) := by
  change twoScalar Hm (AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
    (AddMonoidAlgebra.single n 1), AddMonoidAlgebra.lift ℚ Hm ℤ (AddMonoidAlgebra.of ℚ ℤ)
    (AddMonoidAlgebra.single m 1)) (1 ⊗ₜ p) = _
  rw [twoScalar_tmul, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul,
    one_smul, mul_one, mul_one]
  rfl

/-- On `𝔾_m` the Levi of every cocharacter is everything. -/
lemma gm_levi_top (l : Hm →ₐc[ℚ] LaurentPolynomial ℚ) (R : Type) [CommRing R] [Algebra ℚ R] :
    dynamicLevi l R = ⊤ :=
  eq_top_iff.mpr fun g _ => by
    rw [dynamicLevi, Subgroup.mem_comap, MonoidHom.mem_range]
    exact ⟨g, (eq_mul_inv_iff_mul_eq (G := Points ℚ Hm (LaurentPolynomial R))).mpr (gm_comm _ _)⟩

/-- `2ρ^∨ = (1, -1)` for `GL₂`. -/
lemma twoRhoCheck_gl2 : ∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i = ((1 : ℤ), (-1 : ℤ)) := by
  have h : (fun i => ∑ᶠ (_ : gl2Base.IsPos i), gl2Datum.coroot i) =
      fun i => ∑ᶠ (_ : i = true), gl2Datum.coroot i := by
    funext i; rw [gl2Base_isPos_iff]
  rw [show (∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i) =
    ∑ᶠ (i) (_ : i = true), gl2Datum.coroot i from congrArg finsum h, finsum_cond_eq_left]
  rfl

/-- `λ = 2ρ^∨ : t ↦ diag(t, t⁻¹)`. -/
def lam : GL2 ℚ →ₐc[ℚ] LaurentPolynomial ℚ :=
  ((gl2Split (k := ℚ)).cocharacter ((1 : ℤ), (-1 : ℤ))).comp (gl2Split (k := ℚ)).torus

/-- `λ(t) ∈ GL₂(ℚ[t^±])`. -/
def Λ : Points ℚ (GL2 ℚ) (LaurentPolynomial ℚ) :=
  pointsMap ℚ (GL2 ℚ) (AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ (AddMonoidAlgebra.of ℚ ℤ))
    (Points.ofAlgHom ℚ (GL2 ℚ) (lam : GL2 ℚ →ₐ[ℚ] LaurentPolynomial ℚ))

lemma pointsMap_val {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (p : Points ℚ (GL2 ℚ) A) (h : GL2 ℚ) :
    (pointsMap ℚ (GL2 ℚ) φ p).val.ofConv h = φ (p.val.ofConv h) := rfl

lemma coch_single (χ : XG) : (gl2Split (k := ℚ)).cocharacter ((1 : ℤ), (-1 : ℤ))
    (AddMonoidAlgebra.single χ 1) = AddMonoidAlgebra.single (χ ((1 : ℤ), (-1 : ℤ))) 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

lemma lift_single' (a : ℤ) : AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ
    (AddMonoidAlgebra.of ℚ ℤ) (AddMonoidAlgebra.single a 1) = LaurentPolynomial.T a := by
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

lemma Λ_val (i j : Fin 2) :
    Λ.val.ofConv (x i j) = ![![LaurentPolynomial.T 1, 0], ![0, LaurentPolynomial.T (-1)]] i j := by
  change AddMonoidAlgebra.lift ℚ (LaurentPolynomial ℚ) ℤ (AddMonoidAlgebra.of ℚ ℤ)
    ((gl2Split (k := ℚ)).cocharacter ((1 : ℤ), (-1 : ℤ)) (torusAlgHom ℚ (x i j))) = _
  rw [torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, coch_single, lift_single'] <;> rfl

/-- `u_α(1) = [[1, 1], [0, 1]]`. -/
def uPlus : Points ℚ (GL2 ℚ) ℚ :=
  Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![1, 1], ![0, 1]] (by simp))

/-- `[[1, t²], [0, 1]] ∈ GL₂(ℚ[t])`, the extension of `λ(t) u_α(1) λ(t)⁻¹` to `t = 0`. -/
def qPlus : Points ℚ (GL2 ℚ) (Polynomial ℚ) :=
  Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![1, Polynomial.X ^ 2], ![0, 1]] (by simp))

lemma uPlus_val (i j : Fin 2) : uPlus.val.ofConv (x i j) = ![![(1 : ℚ), 1], ![0, 1]] i j := by
  rw [uPlus, ofAlgHom_val, liftGL2_x]

lemma qPlus_val (i j : Fin 2) :
    qPlus.val.ofConv (x i j) = ![![(1 : Polynomial ℚ), Polynomial.X ^ 2], ![0, 1]] i j := by
  rw [qPlus, ofAlgHom_val, liftGL2_x]

/-- `u_α(1) = [[1, 1], [0, 1]]` lies in the Borel `B(ℚ)` of `GL₂` (upper triangular for the base
`{e₁ - e₂}`): `λ(t) u_α(1) λ(t)⁻¹ = u_α(t²)` extends to `t = 0`. -/
theorem upper_unipotent_mem_borel : uPlus ∈ borelSubgroup (gl2Split (k := ℚ)) gl2Base ℚ := by
  show uPlus ∈ dynamicParabolic (((gl2Split (k := ℚ)).cocharacter
    (∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i)).comp (gl2Split (k := ℚ)).torus) ℚ
  rw [twoRhoCheck_gl2, dynamicParabolic, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨qPlus, ?_⟩
  show _ = Λ * _ * Λ⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  refine point_ext fun i j => ?_
  rw [mul_val, mul_val]
  simp only [Fin.sum_univ_two, pointsMap_val, uPlus_val, qPlus_val, Λ_val]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add,
      AlgHom.restrictScalars_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X_pow,
      ← LaurentPolynomial.T_add]
  norm_num

/-- `B = P(λ)` for `GL₂`, `λ = 2ρ^∨ = (1, -1)`. -/
lemma borelSubgroup_gl2 :
    borelSubgroup (gl2Split (k := ℚ)) gl2Base ℚ = dynamicParabolic lam ℚ := by
  change dynamicParabolic (((gl2Split (k := ℚ)).cocharacter
    (∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i)).comp (gl2Split (k := ℚ)).torus) ℚ = _
  rw [twoRhoCheck_gl2]
  rfl

open LaurentPolynomial in
/-- `f · t = t⁻¹ · a` with `f ∈ ℚ[t]`, `a ∈ ℚ` forces `a = 0`. -/
lemma laurent_lower {a : ℚ} {f : Polynomial ℚ}
    (h : Polynomial.toLaurent f * T 1 = T (-1) * C a) : a = 0 := by
  have e1 : (T 2 : LaurentPolynomial ℚ) = T 1 * T 1 := by rw [← T_add]; rfl
  have e2 : (T (-1) * T 1 : LaurentPolynomial ℚ) = 1 := by rw [← T_add]; rfl
  have h2 : Polynomial.toLaurent (f * Polynomial.X ^ 2) =
      Polynomial.toLaurent (Polynomial.C a) := by
    rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
    linear_combination T 1 * h + Polynomial.toLaurent f * e1 + C a * e2
  have h3 := congrArg (fun p : Polynomial ℚ => p.coeff 0) (Polynomial.toLaurent_injective h2)
  simpa only [Polynomial.coeff_C_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow,
    OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero] using h3.symm

/-- `p ∈ P(λ)(ℚ)`, `λ = 2ρ^∨`, is upper triangular: `p₁₀ = 0` (the `(1, 0)` entry of
`λ(t) p λ(t)⁻¹` is `t⁻² p₁₀`, which extends to `t = 0` only if `p₁₀ = 0`). -/
lemma x10_eq_zero_of_mem_dynamicParabolic {p : Points ℚ (GL2 ℚ) ℚ}
    (hp : p ∈ dynamicParabolic lam ℚ) : p.val.ofConv (x 1 0) = 0 := by
  rw [dynamicParabolic, Subgroup.mem_comap, MonoidHom.mem_range] at hp
  obtain ⟨q, hq⟩ := hp
  change _ = Λ * _ * Λ⁻¹ at hq
  rw [eq_mul_inv_iff_mul_eq] at hq
  have := congrArg (fun z : Points ℚ (GL2 ℚ) (LaurentPolynomial ℚ) => z.val.ofConv (x 1 0)) hq
  simp only [mul_val, Fin.sum_univ_two, pointsMap_val, Λ_val, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_mul, add_zero, zero_add, AlgHom.restrictScalars_apply,
    Polynomial.toLaurentAlg_apply, IsScalarTower.toAlgHom_apply] at this
  exact laurent_lower (by rw [this, ← LaurentPolynomial.C_eq_algebraMap])

/-- The lower unipotent `[[1, 0], [1, 1]]` is not in the Borel `B(ℚ)` of `GL₂` for the base
`{e₁ - e₂}`: `P(λ)` and `B` are proper (`λ(t) g λ(t)⁻¹` has `(1, 0)` entry `t⁻²`). -/
theorem lower_unipotent_not_mem_borel :
    Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![1, 0], ![1, 1]] (by simp)) ∉
      borelSubgroup (gl2Split (k := ℚ)) gl2Base ℚ := by
  intro h
  rw [borelSubgroup_gl2] at h
  have h10 := x10_eq_zero_of_mem_dynamicParabolic h
  rw [ofAlgHom_val, liftGL2_x] at h10
  exact one_ne_zero h10

/-- On `𝔾_m` the Levi `L(λ) = Z_G(λ)` of every cocharacter is all of `𝔾_m` (abelian). -/
theorem gm_dynamicLevi_eq_top (l : Hm →ₐc[ℚ] LaurentPolynomial ℚ) :
    dynamicLevi l ℚ = ⊤ :=
  gm_levi_top l ℚ

/-- `0 ≤ α` for the positive root `α = e₁ - e₂` of `GL₂`. -/
theorem zero_le_root : gl2Base.RationalDominanceLE 0 αGL := by
  rw [RootPairing.Base.RationalDominanceLE, sub_zero]
  exact PointedCone.subset_hull ⟨true, Finset.mem_coe.mpr (Finset.mem_singleton_self true), rfl⟩

/-- `α ≰ 0` for the positive root `α = e₁ - e₂` of `GL₂`. -/
theorem not_root_le_zero : ¬ gl2Base.RationalDominanceLE αGL 0 := by
  intro h
  let φ : ℚ ⊗[ℤ] XG →ₗ[ℚ] ℚ := (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ (Module.Dual.eval ℤ (ℤ × ℤ) ((1 : ℤ), (-1 : ℤ)))
  have hφ : ∀ y : XG, φ ((1 : ℚ) ⊗ₜ[ℤ] y) = (y ((1 : ℤ), (-1 : ℤ)) : ℚ) := fun y => by
    simp [φ, zsmul_eq_mul]
  have hpos : ∀ z ∈ PointedCone.hull ℚ ((fun i => (1 : ℚ) ⊗ₜ[ℤ] gl2Datum.root i) ''
      (gl2Base.support : Set Bool)), 0 ≤ φ z := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      obtain rfl : i = true := Finset.mem_singleton.mp hi
      show 0 ≤ φ ((1 : ℚ) ⊗ₜ[ℤ] αGL)
      rw [hφ]; norm_num
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | smul c a _ ha =>
      change 0 ≤ φ ((c : ℚ) • a)
      rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 ha
  have := hpos _ h
  rw [zero_sub, tmul_neg, map_neg, hφ] at this
  norm_num at this

/-- `ρ^∨ = ½ (1, -1)` for `GL₂`: the half-sum of the positive coroots, not their sum, and not the
sum over all coroots (which is `0`). -/
theorem rhoCheck_gl2 : gl2Base.rhoCheck = (2⁻¹ : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] ((1 : ℤ), (-1 : ℤ))) := by
  have h : (fun i => ∑ᶠ (_ : gl2Base.IsPos i), (1 : ℚ) ⊗ₜ[ℤ] gl2Datum.coroot i) =
      fun i => ∑ᶠ (_ : i = true), (1 : ℚ) ⊗ₜ[ℤ] gl2Datum.coroot i := by
    funext i; rw [gl2Base_isPos_iff]
  rw [RootPairing.Base.rhoCheck, show (∑ᶠ (i) (_ : gl2Base.IsPos i),
    (1 : ℚ) ⊗ₜ[ℤ] gl2Datum.coroot i) = ∑ᶠ (i) (_ : i = true), (1 : ℚ) ⊗ₜ[ℤ] gl2Datum.coroot i
    from congrArg finsum h, finsum_cond_eq_left]
  rfl

/-- `e₁` is dominant for `GL₂` and `e₂` is not (`⟨e₂, (1, -1)⟩ = -1`). -/
theorem e₁_dominant_e₂_not : gl2Base.IsDominant e₁ ∧ ¬ gl2Base.IsDominant e₂ := by
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · obtain rfl : i = true := Finset.mem_singleton.mp hi
    show (0 : ℤ) ≤ e₁ ((1 : ℤ), (-1 : ℤ))
    simp
  · have := h true (Finset.mem_singleton_self true)
    change (0 : ℤ) ≤ e₂ ((1 : ℤ), (-1 : ℤ)) at this
    simp at this

/-- Agreement: `IsDominant` is membership in the library's dominant weights
`RootPairing.dominantWeights` (`Canon.RepresentationTheory.Lie.ParabolicWeights`) at
`Θ = b.support`, for any root pairing over `ℤ`. -/
theorem isDominant_iff_mem_dominantWeights {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (l : M) :
    b.IsDominant l ↔ l ∈ P.dominantWeights (b.support : Set ι) :=
  forall₂_congr fun _ _ => ⟨fun h => ⟨_, (Int.toNat_of_nonneg h).symm⟩,
    fun ⟨n, hn⟩ => hn ▸ Int.natCast_nonneg n⟩

/-- The character `t ↦ tⁿ` of `𝔾_m` is the Weyl module of highest weight `n` (every `n` is
dominant: no roots). -/
theorem charRep_isWeylModule (n : ℤ) : Gm.IsWeylModule (emptyBase ℤ) n (charRep n ℚ) 1 := by
  refine ⟨fun i hi => absurd hi (Finset.notMem_empty i), charRep_mem n 1, charRep_le n,
    fun M _ _ σ _ m hm => ⟨LinearMap.toSpanSingleton ℚ M m, ⟨fun R g => ?_, by simp⟩,
      fun f hf => LinearMap.ext_ring (by simp [hf.2])⟩⟩
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r c =>
    have e : (r ⊗ₜ[ℚ] (c • m) : R ⊗[ℚ] M) = (c • r) • ((1 : R) ⊗ₜ[ℚ] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one, smul_tmul]
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.toSpanSingleton_apply, e,
      map_smul, weight_action σ hm R g]
    show _ = (LinearMap.toSpanSingleton ℚ M m).baseChange R
      (g.val.ofConv (AddMonoidAlgebra.single n 1) • (r ⊗ₜ c))
    rw [smul_tmul', smul_tmul', LinearMap.baseChange_tmul, LinearMap.toSpanSingleton_apply,
      ← smul_tmul]
    congr 1
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- `ℚ² = k_n ⊕ k_n` with `v = (1, 0)` is not a Weyl module: `Hom_G(V, V) → V_n`, `φ ↦ φ(v)`, is not
injective (the identity and the projection to the first factor agree on `v`). -/
theorem not_isWeylModule_sum (n : ℤ) :
    ¬ Gm.IsWeylModule (emptyBase ℤ) n (charRep n (ℚ × ℚ)) (1, 0) := by
  intro h
  obtain ⟨f, -, huniq⟩ := h.2.2.2 (ℚ × ℚ) (charRep n (ℚ × ℚ)) (charRep_le n) (1, 0)
    (charRep_mem n _)
  have e1 := huniq LinearMap.id ⟨charRep_equivariant n _, rfl⟩
  have e2 := huniq (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    ⟨charRep_equivariant n _, by simp⟩
  have := congrArg (fun F : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ => (F (0, 1)).2) (e1.trans e2.symm)
  simp at this

/-- The zero module is not a Weyl module: `Hom_G(0, k_n) = 0` while `(k_n)_n = k`. -/
theorem not_isWeylModule_zero (n : ℤ) :
    ¬ Gm.IsWeylModule (emptyBase ℤ) n (charRep n PUnit) 0 := by
  intro h
  obtain ⟨f, ⟨-, hf⟩, -⟩ := h.2.2.2 ℚ (charRep n ℚ) (charRep_le n) 1 (charRep_mem n 1)
  rw [map_zero] at hf
  exact zero_ne_one hf

/-- Dominance clause (`GL₂`): no triple is a Weyl module of the non-dominant weight `e₂`. False if
the `IsDominant` conjunct is dropped: the zero representation with `v = 0` then qualifies, since
a `GL₂`-module with weights `≤ e₂` has `M_{e₂} = 0` (its weights are `W`-stable). -/
theorem not_isWeylModule_e₂ {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation (convPointsFunctor ℚ (GL2 ℚ)) V) (v : V) :
    ¬ (gl2Split (k := ℚ)).IsWeylModule gl2Base e₂ ρ v :=
  fun h => e₁_dominant_e₂_not.2 h.1

/-- Weight-order clause (`𝔾_m`): `k_n ⊕ k_m`, `m ≠ n`, with `v = (1, 0)` is not a Weyl module of
highest weight `n` (its weight `m` is not `≤ n`). False if the clause that all weights are `≤ n`
is dropped: every test module then has only the weight `n`, so `Hom_G(k_n ⊕ k_m, M) = M_n`. -/
theorem not_isWeylModule_two_chars (n m : ℤ) (hnm : m ≠ n) :
    ¬ Gm.IsWeylModule (emptyBase ℤ) n (twoCharRep n m) (1, 0) := by
  intro h
  have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Gm.weightSpace (twoCharRep n m) m :=
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((twoCharRep_univ n m (0, 1)).trans
      (by simp only [Prod.mk_zero_zero, tmul_zero, zero_add]; rfl)))
  have hne : Gm.weightSpace (twoCharRep n m) m ≠ ⊥ := fun hb => by
    rw [hb, Submodule.mem_bot] at h2
    exact one_ne_zero (Prod.ext_iff.mp h2).2
  have hle : (1 : ℚ) ⊗ₜ[ℤ] (n - m) ∈ PointedCone.hull ℚ ((fun i => (1 : ℚ) ⊗ₜ[ℤ]
      (emptyPairing ℤ).root i) '' ((emptyBase ℤ).support : Set Empty)) := h.2.2.1 m hne
  have h0 : (1 : ℚ) ⊗ₜ[ℤ] (n - m) = 0 := by
    have hs : ((fun i => (1 : ℚ) ⊗ₜ[ℤ] (emptyPairing ℤ).root i) ''
        ((emptyBase ℤ).support : Set Empty)) = ∅ :=
      Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
    rw [hs] at hle
    simpa only [PointedCone.hull, Submodule.span_empty, Submodule.mem_bot] using hle
  have := congrArg (TensorProduct.rid ℤ ℚ) h0
  rw [TensorProduct.rid_tmul, map_zero, zsmul_eq_mul, mul_one, Int.cast_eq_zero,
    sub_eq_zero] at this
  exact hnm this.symm

lemma gl2_reflection_e₁ : gl2Datum.reflection true e₁ = e₂ := by
  rw [RootPairing.reflection_apply]
  show e₁ - (e₁ ((1 : ℤ), (-1 : ℤ))) • αGL = e₂
  ext <;> simp

/-- The weights `{e₁, e₂}` of the standard representation of `GL₂` form one Weyl orbit. -/
theorem isSingleWeylOrbit_standard : gl2Datum.IsSingleWeylOrbit {e₁, e₂} := by
  have h₂ : gl2Datum.reflection true e₂ = e₁ := by
    rw [← gl2_reflection_e₁, RootPairing.reflection_same]
  rintro μ (rfl | rfl) ν (rfl | rfl)
  · exact ⟨1, one_smul _ _⟩
  · exact ⟨RootPairing.weylGroup.ofIdx gl2Datum true, gl2_reflection_e₁⟩
  · exact ⟨RootPairing.weylGroup.ofIdx gl2Datum true, h₂⟩
  · exact ⟨1, one_smul _ _⟩

/-- The weights `{0, α}` are not one Weyl orbit (`W` fixes `0`). -/
theorem not_isSingleWeylOrbit_zero_root : ¬ gl2Datum.IsSingleWeylOrbit {0, αGL} := by
  intro h
  obtain ⟨w, hw⟩ := h 0 (by simp) αGL (by simp)
  rw [smul_zero] at hw
  exact gl2Datum.ne_zero true hw.symm

/-- For `n = 0` every function is invariant: `G⁰ // G = Spec k`. -/
theorem simultaneousConjInvariants_zero : simultaneousConjInvariants (k := ℚ) (GL2 ℚ) 0 = ⊤ :=
  eq_top_iff.mpr (le_iInf fun R => le_iInf fun _ => le_iInf fun _ => fun f _ =>
    congrArg (fun g' => tupleEval g' f) (Subsingleton.elim (α := Fin 0 → Points ℚ _ R) _ _))

/-- For `𝔾_m` (abelian) conjugation is trivial: `O(𝔾_mⁿ)^{𝔾_m} = O(𝔾_mⁿ)` for every `n`. -/
theorem gm_simultaneousConjInvariants (n : ℕ) :
    simultaneousConjInvariants (k := ℚ) Hm n = ⊤ :=
  eq_top_iff.mpr (le_iInf fun _ => le_iInf fun h => le_iInf fun g => fun f _ =>
    congrArg (fun g' => tupleEval g' f)
      (funext fun i => mul_inv_eq_iff_eq_mul.mpr (gm_comm h (g i))))

/-- `tupleEval g (⊗ fᵢ) = ∏ gᵢ(fᵢ)`. -/
lemma tupleEval_tprod {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (g : Fin n → Points ℚ (GL2 ℚ) R) (f : Fin n → GL2 ℚ) :
    tupleEval g (PiTensorProduct.tprod ℚ f) = ∏ i, (g i).val.ofConv (f i) := by
  change PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin n) R).compLinearMap
    fun i => (g i).val.ofConv.toLinearMap) (PiTensorProduct.tprod ℚ f) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  rfl

/-- The matrix coefficient `x₀₁` on `GL₂ = GL₂¹` is not conjugation-invariant, so
`O(Gⁿ)^G ≠ O(Gⁿ)` for non-abelian `G`: with `h = diag(2, 1)` and `u = [[1, 1], [0, 1]]`,
`(h u h⁻¹)₀₁ = 2 ≠ 1 = u₀₁`. -/
theorem x01_not_mem_simultaneousConjInvariants :
    PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (x 0 1 : GL2 ℚ)) ∉
      simultaneousConjInvariants (k := ℚ) (GL2 ℚ) 1 := by
  intro hf
  let d : Points ℚ (GL2 ℚ) ℚ := Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![2, 0], ![0, 1]] (by simp))
  have h := Algebra.mem_iInf.mp (Algebra.mem_iInf.mp (Algebra.mem_iInf.mp hf
    (CommAlgCat.of ℚ ℚ)) d) ![uPlus]
  rw [AlgHom.mem_equalizer, tupleEval_tprod, tupleEval_tprod] at h
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    Matrix.cons_val_zero] at h
  have hv : d * uPlus * d⁻¹ * d = d * uPlus := inv_mul_cancel_right _ _
  have e := congrArg (fun z : Points ℚ (GL2 ℚ) ℚ => z.val.ofConv (x 0 1)) hv
  simp only [mul_val (p := d * uPlus * d⁻¹), Fin.sum_univ_two, h] at e
  simp only [mul_val, Fin.sum_univ_two, d, ofAlgHom_val, liftGL2_x, uPlus_val, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
  norm_num at e

/-- The empty tuple of `GL₂(ℚ)` is semisimple (it lies in the Levi of every parabolic). -/
theorem gl2_empty_isSemisimpleTuple :
    IsSemisimpleTuple (![] : Fin 0 → Points ℚ (GL2 ℚ) ℚ) :=
  fun _ _ => ⟨1, one_mem _, fun i => i.elim0⟩

/-- Every tuple in the torus `𝔾_m(ℚ)` is semisimple (all its elements are semisimple). -/
theorem gm_isSemisimpleTuple (n : ℕ) (g : Fin n → Points ℚ Hm ℚ) : IsSemisimpleTuple g :=
  fun l _ => ⟨1, one_mem _, fun _ => by rw [gm_levi_top]; trivial⟩

open LaurentPolynomial in
/-- `c · t⁻¹ = t · a` with `a, c ∈ ℚ` forces `a = 0`. -/
lemma laurent_const {a c : ℚ} (h : (C c : LaurentPolynomial ℚ) * T (-1) = T 1 * C a) : a = 0 := by
  have e2 : (T (-1) * T 1 : LaurentPolynomial ℚ) = 1 := by rw [← T_add]; rfl
  have e1 : (T 2 : LaurentPolynomial ℚ) = T 1 * T 1 := by rw [← T_add]; rfl
  have h2 : Polynomial.toLaurent (Polynomial.C c) =
      Polynomial.toLaurent (Polynomial.C a * Polynomial.X ^ 2) := by
    rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_C]
    linear_combination T 1 * h - C c * e2 - C a * e1
  have h3 := congrArg (fun p : Polynomial ℚ => p.coeff 2) (Polynomial.toLaurent_injective h2)
  simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
    Polynomial.coeff_C_succ] using h3.symm

/-- The `(1, 1)` entry of the identity of `GL₂(R)`. -/
lemma one_val_11 {R : Type} [CommRing R] [Algebra ℚ R] :
    (1 : Points ℚ (GL2 ℚ) R).val.ofConv (x 1 1) = 1 := by
  rw [Units.val_one, AlgHom.convOne_apply]
  change algebraMap ℚ R (Bialgebra.counitAlgHom ℚ (GL2 ℚ) (x 1 1)) = 1
  rw [counit_x, if_pos rfl, map_one]

/-- The nontrivial unipotent `u_α(1) = [[1, 1], [0, 1]]` is not a semisimple 1-tuple of
`GL₂(ℚ)`. For `λ = 2ρ^∨` it lies in `P(λ) = B`; `p ∈ P(λ)` has `p₁₀ = 0`, `w = p⁻¹ u p ∈ L(λ)` has
`w₀₁ = 0`, and then `p w = u p` forces `p₁₁ = 0`, while `p₁₁` is a unit. -/
theorem test_unipotent_not_semisimple : ¬ IsSemisimpleTuple ![uPlus] := by
  intro h
  have hB : uPlus ∈ dynamicParabolic lam ℚ := by
    have hu := upper_unipotent_mem_borel
    change uPlus ∈ dynamicParabolic (((gl2Split (k := ℚ)).cocharacter
      (∑ᶠ (i) (_ : gl2Base.IsPos i), gl2Datum.coroot i)).comp (gl2Split (k := ℚ)).torus) ℚ at hu
    rw [twoRhoCheck_gl2] at hu
    exact hu
  obtain ⟨p, hp, hw⟩ := h lam fun i => by fin_cases i; exact hB
  have hw0 : p⁻¹ * uPlus * p ∈ dynamicLevi lam ℚ := hw 0
  have hp10 : p.val.ofConv (x 1 0) = 0 := x10_eq_zero_of_mem_dynamicParabolic hp
  set w := p⁻¹ * uPlus * p with hwdef
  rw [dynamicLevi, Subgroup.mem_comap, MonoidHom.mem_range] at hw0
  obtain ⟨c, hc⟩ := hw0
  change _ = Λ * _ * Λ⁻¹ at hc
  rw [eq_mul_inv_iff_mul_eq] at hc
  have hw01 : w.val.ofConv (x 0 1) = 0 := by
    have := congrArg (fun z : Points ℚ (GL2 ℚ) (LaurentPolynomial ℚ) => z.val.ofConv (x 0 1)) hc
    simp only [mul_val, Fin.sum_univ_two, pointsMap_val, Λ_val, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, zero_add, IsScalarTower.toAlgHom_apply,
      ← LaurentPolynomial.C_eq_algebraMap] at this
    exact laurent_const this
  have hp11 : p.val.ofConv (x 1 1) ≠ 0 := by
    intro h0
    have := congrArg (fun z : Points ℚ (GL2 ℚ) ℚ => z.val.ofConv (x 1 1)) (mul_inv_cancel p)
    simp only [mul_val, Fin.sum_univ_two, hp10, h0, zero_mul, add_zero, one_val_11] at this
    exact zero_ne_one this
  have hpw : p * w = uPlus * p := by
    rw [hwdef, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have e11 := congrArg (fun z : Points ℚ (GL2 ℚ) ℚ => z.val.ofConv (x 1 1)) hpw
  have e01 := congrArg (fun z : Points ℚ (GL2 ℚ) ℚ => z.val.ofConv (x 0 1)) hpw
  simp only [mul_val, Fin.sum_univ_two, uPlus_val, hp10, hw01, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, one_mul, zero_add] at e11 e01
  have hw11 : w.val.ofConv (x 1 1) = 1 :=
    mul_left_cancel₀ hp11 (by rw [mul_one]; exact e11)
  rw [hw11, mul_one] at e01
  exact hp11 (by linarith)

section Cochar

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (l : H →ₐc[k] LaurentPolynomial k)
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶
    convPointsFunctor k H)

/-- `μ` at the point `1 ⊗ φ(t)` is the image of `l` under `φ` (naturality of `μ`). -/
lemma app_eq_pointsMap
    (hμ : (μ.app (CommAlgCat.of k (LaurentPolynomial k))).hom
        (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
          (B := LaurentPolynomial k)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit) =
      Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k))
    (A : CommAlgCat.{u} k) (φ : LaurentPolynomial k →ₐ[k] A) :
    (μ.app A).hom (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
        (B := A)).toMonoidHom (Units.map φ.toMonoidHom (LaurentPolynomial.isUnit_T 1).unit)) =
      pointsMap k H φ (Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k)) := by
  have h := congrArg (fun F => F.hom (Units.map (Algebra.TensorProduct.includeRight (R := k)
    (A := k) (B := LaurentPolynomial k)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit))
    (μ.naturality (CommAlgCat.ofHom φ))
  change (μ.app A).hom _ = pointsMap k H φ _ at h
  rw [← hμ]
  refine Eq.trans ?_ h
  congr 1

/-- `k[t^±] → R[t^±]`, `t ↦ t`. -/
lemma lift_T (R : Type*) [CommRing R] [Algebra k R] :
    AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)
      (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  change AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)
    (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Agreement: over a field, for `μ : 𝔾_m → G` the morphism of `l` (`μ` at the universal unit is
`l`), `P(λ)` and `L(λ)` are `AlgebraicGroup.cocharacterParabolic μ` and
`AlgebraicGroup.cocharacterLevi μ` (`Canon.AlgebraicGeometry.Group.Cocharacter`). -/
theorem dynamicParabolic_eq_cocharacterParabolic
    (hμ : (μ.app (CommAlgCat.of k (LaurentPolynomial k))).hom
        (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
          (B := LaurentPolynomial k)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit) =
      Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k))
    (R : CommAlgCat.{u} k) :
    AlgebraicGroup.cocharacterParabolic μ R = dynamicParabolic l R ∧
      AlgebraicGroup.cocharacterLevi μ R = dynamicLevi l R := by
  set ι := IsScalarTower.toAlgHom k R (LaurentPolynomial R)
  set Λ := pointsMap k H (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
    (AddMonoidAlgebra.of R ℤ)) (Points.ofAlgHom k H (l : H →ₐ[k] LaurentPolynomial k))
  have hΛ : (μ.app (CommAlgCat.of k (LaurentPolynomial R))).hom
      (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
        (B := LaurentPolynomial R)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit) = Λ := by
    refine Eq.trans (congrArg _ (Units.ext ?_)) (app_eq_pointsMap l μ hμ
      (CommAlgCat.of k (LaurentPolynomial R))
      (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)))
    change Algebra.TensorProduct.includeRight (LaurentPolynomial.T 1) =
      Algebra.TensorProduct.includeRight (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
        (AddMonoidAlgebra.of R ℤ) (LaurentPolynomial.T 1))
    rw [lift_T]
  have hconj (g : Points k H R) : AlgebraicGroup.cocharacterConj μ R g =
      conjByCocharacter l R g := by
    change _ * _ * _ = Λ * _ * Λ⁻¹
    rw [← hΛ]
    rfl
  refine ⟨Subgroup.ext fun g => ?_, Subgroup.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · exact (congrArg (· ∈ (pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars
      k)).range) (hconj g)).to_iff
  · have h := hg (CommAlgCat.of k (LaurentPolynomial R)) (CommAlgCat.ofHom ι)
      (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
        (B := LaurentPolynomial R)).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit)
    rw [hΛ] at h
    refine ⟨g, ?_⟩
    change pointsMap k H ι g = Λ * pointsMap k H ι g * Λ⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    exact h.eq
  · obtain ⟨c, hc⟩ := hg
    change pointsMap k H ι c = Λ * pointsMap k H ι g * Λ⁻¹ at hc
    let ev : LaurentPolynomial R →ₐ[k] R :=
      AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k R) 1 fun _ _ => Commute.all _ _
    have hev : (ev.comp ι) = AlgHom.id k R := AlgHom.ext fun r => by
      change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 0 r) = r
      rw [AddMonoidAlgebra.liftNC_single, MonoidHom.one_apply, mul_one]
      rfl
    have hevΛ : pointsMap k H ev Λ = 1 := by
      have h1 := app_eq_pointsMap l μ hμ R (ev.comp
        (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)))
      have h2 : Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
          (B := R)).toMonoidHom (Units.map (ev.comp (AddMonoidAlgebra.lift k
            (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ))).toMonoidHom
              (LaurentPolynomial.isUnit_T 1).unit) = 1 := Units.ext (by
        change Algebra.TensorProduct.includeRight (ev (AddMonoidAlgebra.lift k
          (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ) (LaurentPolynomial.T 1))) = 1
        rw [lift_T]
        change Algebra.TensorProduct.includeRight
          (AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 1 1)) = 1
        rw [AddMonoidAlgebra.liftNC_single, MonoidHom.one_apply, mul_one]
        exact map_one Algebra.TensorProduct.includeRight)
      rw [h2] at h1
      exact h1.symm.trans (map_one (μ.app R).hom)
    have hid (p : Points k H R) : pointsMap k H ev (pointsMap k H ι p) = p := by
      change pointsMap k H (ev.comp ι) p = p
      rw [hev]
      rfl
    have hcg : c = g := by
      have := congrArg (pointsMap k H ev) hc
      rw [hid, map_mul, map_mul, map_inv, hevΛ, one_mul, inv_one, mul_one] at this
      exact this.trans (hid g)
    subst hcg
    have hcomm : Commute (pointsMap k H ι c) Λ :=
      (eq_mul_inv_iff_mul_eq.mp hc)
    intro S f t
    let s : Sˣ := Units.map (Algebra.TensorProduct.lid k S).toMonoidHom t
    let ψ : LaurentPolynomial R →ₐ[k] S := AddMonoidAlgebra.liftNCAlgHom f.hom
      ((Units.coeHom S).comp (zpowersHom Sˣ s)) fun _ _ => Commute.all _ _
    have ht : t = Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
        (B := S)).toMonoidHom (Units.map (ψ.comp (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
          (AddMonoidAlgebra.of R ℤ))).toMonoidHom (LaurentPolynomial.isUnit_T 1).unit) := by
      refine Units.ext ?_
      change t.val = Algebra.TensorProduct.includeRight (ψ (AddMonoidAlgebra.lift k
        (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ) (LaurentPolynomial.T 1)))
      rw [lift_T]
      change t.val = Algebra.TensorProduct.includeRight
        (AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 1 1))
      rw [AddMonoidAlgebra.liftNC_single, Algebra.TensorProduct.includeRight_apply]
      change t.val = 1 ⊗ₜ ((f.hom : R →+* S) 1 * ((s ^ (1 : ℤ) : Sˣ) : S))
      rw [map_one, one_mul, zpow_one, ← Algebra.TensorProduct.lid_symm_apply]
      exact ((Algebra.TensorProduct.lid k S).symm_apply_apply t.val).symm
    have hψ : ψ.comp ι = f.hom := AlgHom.ext fun r => by
      change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 0 r) = f.hom r
      rw [AddMonoidAlgebra.liftNC_single]
      change f.hom r * ((s ^ (0 : ℤ) : Sˣ) : S) = f.hom r
      rw [zpow_zero, Units.val_one, mul_one]
    rw [ht, app_eq_pointsMap l μ hμ]
    have := hcomm.map (pointsMap k H ψ)
    change Commute (pointsMap k H f.hom c) _
    rw [← hψ]
    exact this

end Cochar

section Borel

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- The orbit map of `2ρ^∨` is `SplitReductiveGroup.conjTwoRhoCheck`. -/
lemma conjByCocharacter_eq_conjTwoRhoCheck (b : G.rootDatum.Base) (R : Type*) [CommRing R]
    [Algebra k R] (g : Points k H R) :
    conjByCocharacter ((G.cocharacter (∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.coroot i)).comp
      G.torus) R g = G.conjTwoRhoCheck b g := by
  have hu (n : ℤ) : (((universalUnit R) ^ n : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
      AddMonoidAlgebra.of R ℤ (Multiplicative.ofAdd n) := by
    have : (Units.coeHom (LaurentPolynomial R)).comp (zpowersHom _ (universalUnit R)) =
        AddMonoidAlgebra.of R ℤ := MonoidHom.ext_mint (by
      rw [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
      rfl)
    exact DFunLike.congr_fun this (Multiplicative.ofAdd n)
  have hΛ : (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)).comp
      (G.cocharacter (∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.coroot i) :
        AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k ℤ) =
      AddMonoidAlgebra.lift k (LaurentPolynomial R) X (cocharacterPoint
        (G.rootDatum.toLinearMap.flip (G.twoRhoCheck b)) (universalUnit R)) :=
    AddMonoidAlgebra.algHom_ext (fun χ => by
      rw [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul]
      change AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ (AddMonoidAlgebra.of R ℤ)
        (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single χ 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, one_smul]
      exact (hu _).symm) (Subsingleton.elim _ _)
  have hpt : pointsMap k H (AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
      (AddMonoidAlgebra.of R ℤ)) (Points.ofAlgHom k H
        ((G.cocharacter (∑ᶠ (i) (_ : b.IsPos i), G.rootDatum.coroot i)).comp G.torus :
          H →ₐ[k] LaurentPolynomial k)) =
      torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint
        (G.rootDatum.toLinearMap.flip (G.twoRhoCheck b)) (universalUnit R)) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      congrArg (fun F : AddMonoidAlgebra k X →ₐ[k] LaurentPolynomial R => F (G.torus h)) hΛ))
  rw [conjByCocharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hpt]
  rfl

/-- Agreement: `borelSubgroup` is the library's Borel `HopfAlgebra.SplitReductiveGroup.borel`
(`Canon.AlgebraicGeometry.Stack.BunG`), as a set. -/
theorem borelSubgroup_eq_borel (b : G.rootDatum.Base) (R : Type*) [CommRing R] [Algebra k R] :
    (G.borelSubgroup b R : Set (Points k H R)) = G.borel b R := by
  set T' := (Polynomial.toLaurentAlg (R := R)).restrictScalars k
  have hT' (p : Polynomial R) : T' p = Polynomial.toLaurent p := rfl
  ext g
  change (∃ q, pointsMap k H T' q = conjByCocharacter _ R g) ↔ _
  rw [conjByCocharacter_eq_conjTwoRhoCheck]
  refine ⟨fun ⟨q, hq⟩ => ⟨fun h => q.val.ofConv h, fun h => by rw [← hq, ← hT']; rfl⟩,
    fun ⟨φ, hφ⟩ => ?_⟩
  let e := AlgEquiv.ofInjective T' Polynomial.toLaurent_injective
  let F' := (G.conjTwoRhoCheck b g).val.ofConv.codRestrict T'.range fun h => ⟨φ h, hφ h⟩
  refine ⟨Points.ofAlgHom k H (e.symm.toAlgHom.comp F'), Units.ext (WithConv.ofConv_injective
    (AlgHom.ext fun h => congrArg Subtype.val (e.apply_symm_apply (F' h))))⟩

end Borel

end ReductiveRepresentationSanity
