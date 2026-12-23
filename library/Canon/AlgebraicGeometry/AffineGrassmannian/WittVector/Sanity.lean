import Canon.AlgebraicGeometry.AffineGrassmannian.WittVector
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.WittVector.Domain

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian Topology
open scoped PowerSeries.WithPiTopology

namespace WittVectorAffineGrassmannianSanity

universe u

section Witt

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `ℤ_p`-algebra structure on `W(𝔽_p)` is inverse to Mathlib's comparison `W(𝔽_p) ≅ ℤ_p`.
Catalogue: nt-def-witt-vector-affine-grassmannian. -/
theorem equiv_algebraMap (x : ℤ_[p]) :
    WittVector.equiv p (algebraMap ℤ_[p] (WittVector p (ZMod p)) x) = x := by
  change WittVector.toPadicInt p
    (WittVector.map (ZMod.castHom dvd_rfl (ZMod p)) (WittVector.fromPadicInt p x)) = x
  rw [ZMod.castHom_self, WittVector.map_id]
  exact WittVector.toPadicInt_comp_fromPadicInt_ext p x

/-- For `𝒢 = 𝔾_m` the Witt vector affine Grassmannian over `𝔽_p` has more than one point: the
class of `p ∈ 𝔾_m(W(𝔽_p)[1/p])` is not the base point.
Catalogue: nt-def-witt-vector-affine-grassmannian. -/
theorem wittVectorAffineGrassmannian_gm_nontrivial :
    Nontrivial (WittVectorAffineGrassmannian p (LaurentPolynomial ℤ_[p]) (ZMod p)) := by
  let W := WittVector p (ZMod p)
  let A := Localization.Away (p : W)
  have hA : IsUnit (algebraMap W A p) := IsLocalization.Away.algebraMap_isUnit _
  let f : LaurentPolynomial ℤ_[p] →ₐ[ℤ_[p]] A :=
    AddMonoidAlgebra.lift ℤ_[p] A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ hA.unit))
  refine ⟨⟨QuotientGroup.mk 1, QuotientGroup.mk (Points.ofAlgHom ℤ_[p] _ f), fun h => ?_⟩⟩
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp h
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : WittLoopGroup p (LaurentPolynomial ℤ_[p]) (ZMod p) =>
    (u : WithConv (LaurentPolynomial ℤ_[p] →ₐ[ℤ_[p]] A)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial ℤ_[p] →ₐ[ℤ_[p]] W := (g : WithConv _).ofConv
  change algebraMap W A (φ (LaurentPolynomial.T 1)) = f (LaurentPolynomial.T 1) at hT
  have hf : f (LaurentPolynomial.T 1) = algebraMap W A p := by
    simp only [f, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
      MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
      Units.coeHom_apply, IsUnit.unit_spec]
  have hp0 : (p : W) ≠ 0 := fun h0 => by
    have := congrArg (WittVector.equiv p) h0
    rw [map_natCast, map_zero] at this
    exact hp.out.ne_zero (by exact_mod_cast this)
  have hinj : Function.Injective (algebraMap W A) :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)
  have hφ : φ (LaurentPolynomial.T 1) = p := hinj (hT.trans hf)
  have hu : IsUnit (p : W) := hφ ▸ (LaurentPolynomial.isUnit_T 1).map φ
  have hmax : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have := hu.map (WittVector.equiv p)
  rw [map_natCast] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp hmax this

open CategoryTheory CartesianMonoidalCategory in
open scoped TensorProduct MonObj in
/-- The comparison map `𝒢(W(R)[1/p]) / 𝒢(W(R)) → Gr^W_𝒢(R)` to the torsor form is injective:
if `(𝒢_{W(R)}, g⁻¹)` and `(𝒢_{W(R)}, g'⁻¹)` are isomorphic pairs, then the section `g'⁻¹ g` over
`Spec W(R)[1/p]` extends to `Spec W(R)`, so `g'⁻¹ g ∈ 𝒢(W(R))`.
Catalogue: nt-def-witt-vector-affine-grassmannian. -/
theorem toTorsorForm_injective (H R : Type u) [CommRing H] [HopfAlgebra ℤ_[p] H] [CommRing R]
    [CharP R p] [PerfectRing R p] :
    Function.Injective (WittVectorAffineGrassmannian.toTorsorForm p H R) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H g' => ?_
  let W := WittVector p R
  let A := Localization.Away (p : W)
  let P := WittVectorAffineGrassmannian.pointsToHom p H R A
  let j : WittVectorAffineGrassmannian.punctured p R ⟶ (Spec (.of W)).asOver (Spec (.of W)) :=
    (Spec.map (CommRingCat.ofHom (Algebra.ofId W A).toRingHom)).asOver _
  let φ (z : Σ E : WittVectorAffineGrassmannian.Torsor p H R,
      WittVectorAffineGrassmannian.punctured p R ⟶ E.E) : Prop :=
    ∃ s : (Spec (.of W)).asOver (Spec (.of W)) ⟶ z.1.E, j ≫ s = lift z.2 (P g) ≫ RightActObj.act
  have hφ : ∀ z z', WittVectorAffineGrassmannian.TorsorForm.Rel p H R z z' → φ z = φ z' := by
    rintro z z' ⟨f, hf, h2⟩
    refine propext ⟨fun ⟨s, hs⟩ => ⟨s ≫ f.hom, ?_⟩, fun ⟨s, hs⟩ => ⟨s ≫ f.inv, ?_⟩⟩
    · rw [← Category.assoc, hs, hf, h2]
    · rw [← Category.assoc, hs, Iso.comp_inv_eq, hf, h2]
  have key : φ ⟨WittVectorAffineGrassmannian.trivialTorsor p H R, P g⁻¹⟩ =
      φ ⟨WittVectorAffineGrassmannian.trivialTorsor p H R, P g'⁻¹⟩ :=
    congrArg (Quot.lift φ hφ) hxy
  obtain ⟨s, hs⟩ := key.mp ⟨(1 : _ ⟶ WittVectorAffineGrassmannian.groupScheme p H R), by
    change j ≫ 1 = P g⁻¹ * P g
    rw [← map_mul, inv_mul_cancel, map_one, MonObj.comp_one]⟩
  change j ≫ s = P g'⁻¹ * P g at hs
  rw [← map_mul] at hs
  let c := (Spec.mapMulEquiv (R := W) (S := W ⊗[ℤ_[p]] H) (T := W)).symm s
  let ψ : H →ₐ[ℤ_[p]] W := (c.ofConv.restrictScalars ℤ_[p]).comp
    Algebra.TensorProduct.includeRight
  have hjs : j ≫ s = Spec.mapMulEquiv (toConv ((Algebra.ofId W A).comp c.ofConv)) := by
    rw [← Spec.mapMulEquiv.apply_symm_apply s]
    ext1
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hjs] at hs
  have hs' := congrArg (fun u => u.ofConv) (Spec.mapMulEquiv.injective hs)
  symm
  apply QuotientGroup.eq.mpr
  refine ⟨Points.ofAlgHom ℤ_[p] H ψ, ?_⟩
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  have := congrArg (fun F : W ⊗[ℤ_[p]] H →ₐ[W] A => F (1 ⊗ₜ h)) hs'
  change algebraMap W A (c.ofConv (1 ⊗ₜ h)) = Algebra.TensorProduct.lift (Algebra.ofId W A)
    ((g'⁻¹ * g : WittLoopGroup p H R) : WithConv (H →ₐ[ℤ_[p]] A)).ofConv
    (fun _ _ => .all _ _) (1 ⊗ₜ h) at this
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
  exact this

/-- For `𝒢 = 𝔾_m` the torsor form `Gr^W_{𝔾_m}(𝔽_p)` (pairs `(E, α)` up to isomorphism) has more
than one point: the trivial torsor with section `1` and with section `p⁻¹` are not isomorphic.
Catalogue: nt-def-witt-vector-affine-grassmannian. -/
theorem torsorForm_gm_nontrivial :
    Nontrivial (WittVectorAffineGrassmannian.TorsorForm p (LaurentPolynomial ℤ_[p]) (ZMod p)) :=
  haveI := wittVectorAffineGrassmannian_gm_nontrivial p
  (toTorsorForm_injective p _ _).nontrivial

/-- In `L⁺_W GL_1(𝔽_p) = W(𝔽_p)^×` no element equals `p`: the positive loop group does not invert
`p`.
Catalogue: nt-con-positive-loop-group. -/
theorem positiveLoopGroupGL_entry_ne_p
    (g : (WittVector.positiveLoopGroupGL p 1).obj (CommRingCat.of (ZMod p))) :
    (Units.val g) 0 0 ≠ (p : _) := by
  intro h
  have h1 : (Units.val g) 0 0 * (Units.inv g) 0 0 = 1 := by
    have := congrFun (congrFun g.val_inv 0) 0
    simpa only [Fin.isValue, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq] using this
  have hu : IsUnit (p : WittVector p (ZMod p)) := h ▸ IsUnit.of_mul_eq_one _ h1
  have hmax : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have := hu.map (WittVector.equiv p)
  rw [map_natCast] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp hmax this

/-- `L⁺_W GL_1(𝔽_p)` contains `1 + p ≠ 1`: its coefficients are Witt vectors, not elements of
`𝔽_p` (where `1 + p = 1`).
Catalogue: nt-con-positive-loop-group. -/
theorem positiveLoopGroupGL_one_add_p :
    ∃ g : (WittVector.positiveLoopGroupGL p 1).obj (CommRingCat.of (ZMod p)),
      (Units.val g) 0 0 = 1 + (p : _) ∧ g ≠ 1 := by
  have hmax : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have hZ : IsUnit (1 + (p : ℤ_[p])) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-(p : ℤ_[p])) with h | h
    · exact absurd (by simpa only [neg_neg] using h.neg) ((IsLocalRing.mem_maximalIdeal _).mp hmax)
    · simpa only [sub_neg_eq_add] using h
  have hu : IsUnit (1 + (p : WittVector p (ZMod p))) := by
    have := hZ.map (WittVector.equiv p).symm
    rwa [map_add, map_one, map_natCast] at this
  have hp0 : (p : WittVector p (ZMod p)) ≠ 0 := fun h0 => by
    have := congrArg (WittVector.equiv p) h0
    rw [map_natCast, map_zero] at this
    exact hp.out.ne_zero (by exact_mod_cast this)
  let g : GL (Fin 1) (WittVector p (ZMod p)) :=
    Units.map (Matrix.scalar (Fin 1) : WittVector p (ZMod p) →+* _).toMonoidHom hu.unit
  have hg : (g : Matrix (Fin 1) (Fin 1) (WittVector p (ZMod p))) 0 0 = 1 + p := by
    simp only [RingHom.toMonoidHom_eq_coe, Fin.isValue, Units.coe_map, IsUnit.unit_spec,
      MonoidHom.coe_coe, Matrix.scalar_apply, Matrix.diagonal_apply_eq, g]
  refine ⟨g, hg, fun h => hp0 ?_⟩
  have h' := congrArg (fun u : GL (Fin 1) (WittVector p (ZMod p)) =>
    (u : Matrix (Fin 1) (Fin 1) (WittVector p (ZMod p))) 0 0) h
  change 1 + (p : WittVector p (ZMod p)) = (1 : Matrix (Fin 1) (Fin 1) (WittVector p (ZMod p))) 0 0
    at h'
  rw [Matrix.one_apply_eq] at h'
  simpa only [add_eq_left] using h'

/-- The trivial `𝔾_m`-torsor on `Spec W(𝔽_2) = Spec ℤ_2`: `𝔾_{m,W(𝔽_2)}` acting on itself by
right translation, the base point of `Gr^W_{𝔾_m}(𝔽_2)`.
Catalogue: nt-def-witt-vector-affine-grassmannian. -/
def gmTrivialTorsor :
    WittVectorAffineGrassmannian.Torsor 2 (LaurentPolynomial ℤ_[2]) (ZMod 2) :=
  WittVectorAffineGrassmannian.trivialTorsor 2 (LaurentPolynomial ℤ_[2]) (ZMod 2)

end Witt

section Schubert

variable (H : Type*) [CommRing H] [HopfAlgebra ℂ H]

/-- The trivial cocharacter `𝔾_m → G`. -/
def trivialCocharacter : H →ₐc[ℂ] LaurentPolynomial ℂ :=
  (Bialgebra.unitBialgHom ℂ _).comp (Bialgebra.counitBialgHom ℂ H)

/-- The integral Laurent series `ℂ[[t]] ⊆ ℂ((t))` form a closed subset in the ind-topology.
Catalogue: nt-def-schubert-variety-2. -/
theorem isClosed_range_ofPowerSeries :
    IsClosed[LaurentSeries.indTopology ℂ]
      (Set.range (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ)) := by
  unfold LaurentSeries.indTopology
  rw [isClosed_iSup_iff]
  intro n
  rw [isClosed_coinduced]
  have key : (fun f : PowerSeries ℂ => (HahnSeries.single (-(n : ℤ)) (1 : ℂ) : LaurentSeries ℂ) *
      HahnSeries.ofPowerSeries ℤ ℂ f) ⁻¹' Set.range (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) =
      ⋂ m ∈ Finset.range n, {f : PowerSeries ℂ | PowerSeries.coeff m f = 0} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_iInter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg⟩ m hm
      change HahnSeries.ofPowerSeries ℤ ℂ g = _ at hg
      have hf : HahnSeries.ofPowerSeries ℤ ℂ f =
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.X ^ n * g) := by
        rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hg, ← mul_assoc,
          HahnSeries.single_mul_single]
        simp only [add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
      rw [HahnSeries.ofPowerSeries_injective hf, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    · intro h
      obtain ⟨g, rfl⟩ := PowerSeries.X_pow_dvd_iff.mpr h
      refine ⟨g, ?_⟩
      change HahnSeries.ofPowerSeries ℤ ℂ g = _
      rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single]
      simp only [neg_add_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
  rw [key]
  exact isClosed_biInter fun m _ =>
    isClosed_eq (PowerSeries.WithPiTopology.continuous_coeff (R := ℂ) m) continuous_const

/-- A power series has no coefficients in negative degrees. -/
theorem coeff_ofPowerSeries_of_neg (f : PowerSeries ℂ) {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ f).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨k, hk⟩
  simp only [Nat.castOrderEmbedding_apply] at hk
  omega

/-- Each coefficient `ℂ((t)) → ℂ` is continuous for the ind-topology. -/
theorem continuous_coeff_indTopology (j : ℤ) :
    Continuous[LaurentSeries.indTopology ℂ, _] fun F : LaurentSeries ℂ => F.coeff j := by
  unfold LaurentSeries.indTopology
  refine continuous_iSup_dom.2 fun n => continuous_coinduced_dom.2 ?_
  have h : (fun f : PowerSeries ℂ => ((HahnSeries.single (-(n : ℤ)) (1 : ℂ) : LaurentSeries ℂ) *
      HahnSeries.ofPowerSeries ℤ ℂ f).coeff j) =
      fun f => (HahnSeries.ofPowerSeries ℤ ℂ f).coeff (j + n) := by
    funext f
    conv_lhs => rw [show j = (j + n) + -(n : ℤ) by ring]
    rw [HahnSeries.coeff_single_mul_add, one_mul]
  rw [Function.comp_def, h]
  rcases lt_or_ge (j + n) 0 with hj | hj
  · simp_rw [coeff_ofPowerSeries_of_neg _ hj]
    exact continuous_const
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hj
    simp_rw [hk, HahnSeries.ofPowerSeries_apply_coeff]
    exact PowerSeries.WithPiTopology.continuous_coeff (R := ℂ) k

/-- A Laurent series with no negative-degree coefficients is a power series. -/
theorem mem_range_of_coeff (F : LaurentSeries ℂ) (hF : ∀ j < 0, F.coeff j = 0) :
    F ∈ (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ).range := by
  refine ⟨PowerSeries.mk fun n => F.coeff n, HahnSeries.ext <| funext fun i => ?_⟩
  rcases lt_or_ge i 0 with hi | hi
  · exact (coeff_ofPowerSeries_of_neg _ hi).trans (hF i hi).symm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (HahnSeries.ofPowerSeries_apply_coeff _ k).trans (PowerSeries.coeff_mk _ _)

/-- `T^n` is group-like, so evaluation at `T^n` is multiplicative on points of `𝔾_m`. -/
theorem points_mul_T {A : Type*} [CommRing A] [Algebra ℂ A]
    (x y : Points ℂ (LaurentPolynomial ℂ) A) (n : ℤ) :
    ((x * y : Points ℂ (LaurentPolynomial ℂ) A) : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] A)).ofConv
        (LaurentPolynomial.T n) =
      (x : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] A)).ofConv (LaurentPolynomial.T n) *
        (y : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] A)).ofConv (LaurentPolynomial.T n) := by
  rw [Units.val_mul, AlgHom.convMul_apply, LaurentPolynomial.T, AddMonoidAlgebra.comul_single]
  simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply,
    LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, Algebra.TensorProduct.lift_tmul]

/-- The base point `G(ℂ[[t]]) ∈ Gr_G(ℂ)` is closed for the ind-topology.
Catalogue: nt-def-schubert-variety-2. -/
theorem isClosed_basePoint :
    IsClosed[indTopology ℂ H] {(QuotientGroup.mk 1 : AffineGrassmannian ℂ H ℂ)} := by
  let _ : TopologicalSpace (LaurentSeries ℂ) := LaurentSeries.indTopology ℂ
  unfold AffineGrassmannian.indTopology
  rw [isClosed_coinduced, isClosed_induced_iff]
  refine ⟨⋂ h : H, Function.eval h ⁻¹' Set.range (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ),
    isClosed_iInter fun h => (isClosed_range_ofPowerSeries).preimage (continuous_apply h), ?_⟩
  ext g
  simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff, Function.eval]
  constructor
  · intro hg
    let F := (g : WithConv (H →ₐ[ℂ] LaurentSeries ℂ)).ofConv
    have hinj : Function.Injective (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) :=
      fun _ _ h => HahnSeries.ofPowerSeries_injective h
    let e := AlgEquiv.ofInjective (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) hinj
    let F' := F.codRestrict _ fun x => (AlgHom.mem_range _).mpr (hg x)
    let a0 : H →ₐ[ℂ] PowerSeries ℂ := e.symm.toAlgHom.comp F'
    have hmem : g ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range := by
      refine ⟨Points.ofAlgHom ℂ H a0,
        Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))⟩
      have := AlgEquiv.ofInjective_apply (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) hinj
        (e.symm (F' x))
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm
    exact QuotientGroup.eq.mpr (by rw [mul_one]; exact Subgroup.inv_mem _ hmem)
  · intro hg h
    have := QuotientGroup.eq.mp hg
    rw [mul_one, Subgroup.inv_mem_iff] at this
    obtain ⟨a, rfl⟩ := this
    exact ⟨_, rfl⟩

/-- Test (ω = 0): the Schubert variety of the trivial cocharacter is the single base point
`G(ℂ[[t]]) ∈ Gr_G(ℂ)`.
Catalogue: nt-def-schubert-variety-2. -/
theorem schubertVariety_trivial :
    schubertVariety H (trivialCocharacter H) =
      {(QuotientGroup.mk 1 : AffineGrassmannian ℂ H ℂ)} := by
  have htPow : tPow ℂ H (trivialCocharacter H) = 1 :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
      (LaurentPolynomial.toLaurentSeriesAlgHom ℂ).commutes _))
  have horb : cartanOrbit ℂ H (trivialCocharacter H) =
      {(QuotientGroup.mk 1 : AffineGrassmannian ℂ H ℂ)} := by
    ext x
    simp only [cartanOrbit, Set.mem_range, Set.mem_singleton_iff, htPow, mul_one]
    constructor
    · rintro ⟨g, rfl⟩
      exact QuotientGroup.eq.mpr ⟨g⁻¹, by simp only [map_inv, mul_one]⟩
    · rintro rfl
      exact ⟨1, by simp only [map_one]⟩
  rw [schubertVariety, horb]
  exact @IsClosed.closure_eq _ (indTopology ℂ H) _ (isClosed_basePoint H)

/-- Test at the torus `𝔾_m = Spec ℂ[T, T⁻¹]`, where every cocharacter is minuscule and
`G/P_μ` is a point: the Schubert variety of `μ = id` is the single point `t ∈ Gr_{𝔾_m}(ℂ)`, not
the base point.
Catalogue: nt-def-schubert-variety-2. -/
theorem schubertVariety_gm :
    schubertVariety (LaurentPolynomial ℂ) (BialgHom.id ℂ (LaurentPolynomial ℂ)) =
      {(QuotientGroup.mk (tPow ℂ (LaurentPolynomial ℂ) (BialgHom.id ℂ _)) :
        AffineGrassmannian ℂ (LaurentPolynomial ℂ) ℂ)} := by
  set t := tPow ℂ (LaurentPolynomial ℂ) (BialgHom.id ℂ (LaurentPolynomial ℂ)) with htdef
  have ht (n : ℤ) : (t : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv
      (LaurentPolynomial.T n) = HahnSeries.single n 1 := by
    change LaurentPolynomial.toLaurentSeriesAlgHom ℂ (LaurentPolynomial.T n) = _
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
    rw [Algebra.smul_def, map_one, one_mul]
    rfl
  have horb : cartanOrbit ℂ (LaurentPolynomial ℂ) (BialgHom.id ℂ _) =
      {(QuotientGroup.mk t : AffineGrassmannian ℂ (LaurentPolynomial ℂ) ℂ)} := by
    ext x
    simp only [cartanOrbit, Set.mem_range, Set.mem_singleton_iff, ← htdef]
    constructor
    · rintro ⟨g, rfl⟩
      refine QuotientGroup.eq.mpr ⟨g⁻¹, ?_⟩
      rw [map_inv, mul_inv_rev, mul_comm t⁻¹, inv_mul_cancel_right]
    · rintro rfl
      exact ⟨1, by rw [map_one, one_mul]⟩
  let _ : TopologicalSpace (LaurentSeries ℂ) := LaurentSeries.indTopology ℂ
  have hclosed : IsClosed[indTopology ℂ (LaurentPolynomial ℂ)]
      {(QuotientGroup.mk t : AffineGrassmannian ℂ (LaurentPolynomial ℂ) ℂ)} := by
    unfold AffineGrassmannian.indTopology
    rw [isClosed_coinduced, isClosed_induced_iff]
    refine ⟨(⋂ j : ℤ, ⋂ (_ : j < 1), {F : LaurentPolynomial ℂ → LaurentSeries ℂ |
        (F (LaurentPolynomial.T 1)).coeff j = 0}) ∩
      ⋂ j : ℤ, ⋂ (_ : j < -1), {F : LaurentPolynomial ℂ → LaurentSeries ℂ |
        (F (LaurentPolynomial.T (-1))).coeff j = 0},
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq
        ((continuous_coeff_indTopology j).comp (continuous_apply _)) continuous_const).inter
      (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq
        ((continuous_coeff_indTopology j).comp (continuous_apply _)) continuous_const), ?_⟩
    ext g
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hG (n : ℤ) : ((t⁻¹ * g : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
          WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv (LaurentPolynomial.T n) =
          HahnSeries.single (-n) 1 *
            (g : WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv
              (LaurentPolynomial.T n) := by
        rw [points_mul_T]
        congr 1
        have h := points_mul_T t⁻¹ t n
        have h1' : ((1 : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
            WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv
              (LaurentPolynomial.T n) = 1 := by
          rw [Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.T,
            AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one]
        rw [inv_mul_cancel, ht, h1'] at h
        calc _ = (t⁻¹ : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ).val.ofConv (LaurentPolynomial.T n) *
              (HahnSeries.single n 1 * HahnSeries.single (-n) 1) := by
              rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
                mul_one]
          _ = HahnSeries.single (-n) 1 := by rw [← mul_assoc, ← h, one_mul]
      have hT1 := mem_range_of_coeff (((t⁻¹ * g : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
          WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv (LaurentPolynomial.T 1))
          fun j hj => by
        rw [hG, show j = (j + 1) + -(1 : ℤ) by ring, HahnSeries.coeff_single_mul_add, one_mul]
        exact h1 _ (by omega)
      have hTm1 := mem_range_of_coeff (((t⁻¹ * g : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
          WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv (LaurentPolynomial.T (-1)))
          fun j hj => by
        rw [hG, neg_neg, show j = (j - 1) + 1 by ring, HahnSeries.coeff_single_mul_add, one_mul]
        exact h2 _ (by omega)
      have hmem (h : LaurentPolynomial ℂ) : ((t⁻¹ * g : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
          WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv h ∈
            (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ).range := by
        induction h using LaurentPolynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | C_mul_T n a =>
          rw [map_mul]
          refine mul_mem ?_ ?_
          · rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
            exact Subalgebra.algebraMap_mem _ _
          · rcases le_or_gt 0 n with hn | hn
            · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
              rw [show (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℂ) =
                LaurentPolynomial.T 1 ^ k by rw [LaurentPolynomial.T_pow, mul_one], map_pow]
              exact pow_mem hT1 k
            · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
              rw [show n = k * (-1) by omega, ← LaurentPolynomial.T_pow, map_pow]
              exact pow_mem hTm1 k
      let F := ((t⁻¹ * g : LoopGroup ℂ (LaurentPolynomial ℂ) ℂ) :
        WithConv (LaurentPolynomial ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv
      have hinj : Function.Injective (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) :=
        fun _ _ h => HahnSeries.ofPowerSeries_injective h
      let e := AlgEquiv.ofInjective (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) hinj
      let F' := F.codRestrict _ hmem
      have harc : t⁻¹ * g ∈ (ArcGroup.toLoopGroup ℂ (LaurentPolynomial ℂ) ℂ).range := by
        refine ⟨Points.ofAlgHom ℂ _ (e.symm.toAlgHom.comp F'),
          Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))⟩
        have := AlgEquiv.ofInjective_apply (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ) hinj
          (e.symm (F' x))
        rw [AlgEquiv.apply_symm_apply] at this
        exact this.symm
      exact (QuotientGroup.eq.mpr harc).symm
    · intro hg
      obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hg.symm
      have hg' : g = t * ArcGroup.toLoopGroup ℂ _ ℂ a := by rw [ha, mul_inv_cancel_left]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [hg', points_mul_T, ht, show j = (j - 1) + 1 by ring, HahnSeries.coeff_single_mul_add,
          one_mul]
        exact coeff_ofPowerSeries_of_neg _ (by omega)
      · rw [hg', points_mul_T, ht, show j = (j + 1) + -(1 : ℤ) by ring,
          HahnSeries.coeff_single_mul_add, one_mul]
        exact coeff_ofPowerSeries_of_neg _ (by omega)
  rw [schubertVariety, horb]
  exact @IsClosed.closure_eq _ (indTopology ℂ _) _ hclosed

/-- The constants `ℂ → ℂ((t))` are continuous for the ind-topology (the topology is not
discrete: it sees the Euclidean topology of the coefficients).
Catalogue: nt-def-schubert-variety-2. -/
theorem continuous_C_indTopology :
    Continuous[_, LaurentSeries.indTopology ℂ]
      (fun s : ℂ => (HahnSeries.C s : LaurentSeries ℂ)) := by
  have h : (fun s : ℂ => (HahnSeries.C s : LaurentSeries ℂ)) =
      (fun f : PowerSeries ℂ => (HahnSeries.single (-((0 : ℕ) : ℤ)) (1 : ℂ) : LaurentSeries ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ f) ∘ PowerSeries.C := by
    funext s
    simp only [HahnSeries.C_apply, CharP.cast_eq_zero, neg_zero, HahnSeries.single_zero_one,
      one_mul, Function.comp_apply, HahnSeries.ofPowerSeries_C]
  rw [h]
  unfold LaurentSeries.indTopology
  refine continuous_iSup_rng (i := 0) ?_
  let _ : TopologicalSpace (LaurentSeries ℂ) := TopologicalSpace.coinduced
    (fun f : PowerSeries ℂ => (HahnSeries.single (-((0 : ℕ) : ℤ)) (1 : ℂ) : LaurentSeries ℂ) *
      HahnSeries.ofPowerSeries ℤ ℂ f) inferInstance
  exact continuous_coinduced_rng.comp (PowerSeries.WithPiTopology.continuous_C (R := ℂ))

/-- A family of Laurent series with poles of bounded order and continuous coefficients is
continuous for the ind-topology. -/
theorem continuous_indTopology_of_coeff (f : ℂ → LaurentSeries ℂ) (N : ℕ)
    (hN : ∀ s, ∀ j < -(N : ℤ), (f s).coeff j = 0) (hc : ∀ j, Continuous fun s => (f s).coeff j) :
    Continuous[_, LaurentSeries.indTopology ℂ] f := by
  have key : f = (fun g : PowerSeries ℂ => (HahnSeries.single (-(N : ℤ)) (1 : ℂ) :
      LaurentSeries ℂ) * HahnSeries.ofPowerSeries ℤ ℂ g) ∘
        fun s => PowerSeries.mk fun m => (f s).coeff (m - N) := by
    funext s
    refine HahnSeries.ext (funext fun j => ?_)
    simp only [Function.comp_apply]
    conv_rhs => rw [show j = (j + N) + -(N : ℤ) by ring]
    rw [HahnSeries.coeff_single_mul_add, one_mul]
    rcases lt_or_ge (j + N) 0 with hj | hj
    · rw [coeff_ofPowerSeries_of_neg _ hj, hN s j (by omega)]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hj
      rw [hm, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
        show (m : ℤ) - N = j by omega]
  rw [key]
  unfold LaurentSeries.indTopology
  refine continuous_iSup_rng (i := N) ?_
  let _ : TopologicalSpace (LaurentSeries ℂ) := TopologicalSpace.coinduced
    (fun g : PowerSeries ℂ => (HahnSeries.single (-(N : ℤ)) (1 : ℂ) : LaurentSeries ℂ) *
      HahnSeries.ofPowerSeries ℤ ℂ g) inferInstance
  refine continuous_coinduced_rng.comp (continuous_pi fun d => ?_)
  exact hc (d () - N)

/-- `s ↦ P(s t⁻¹)` is continuous for the ind-topology, for every polynomial `P` (helper
lemma). -/
theorem continuous_aeval_single_neg_one (P : Polynomial ℂ) :
    Continuous[_, LaurentSeries.indTopology ℂ]
      fun s : ℂ => Polynomial.aeval (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ) P := by
  suffices h : ∃ N : ℕ, (∀ s, ∀ j < -(N : ℤ),
      (Polynomial.aeval (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ) P).coeff j = 0) ∧
      ∀ j, Continuous fun s =>
        (Polynomial.aeval (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ) P).coeff j by
    obtain ⟨N, hN, hc⟩ := h
    exact continuous_indTopology_of_coeff _ N hN hc
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨N, hN, hc⟩ := hP
    obtain ⟨M, hM, hd⟩ := hQ
    refine ⟨max N M, fun s j hj => ?_, fun j => ?_⟩
    · rw [map_add, HahnSeries.coeff_add, hN s j (by omega), hM s j (by omega), add_zero]
    · simp only [map_add, HahnSeries.coeff_add]
      exact (hc j).add (hd j)
  | monomial n c =>
    have h (s : ℂ) : Polynomial.aeval (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ)
        (Polynomial.monomial n c) = HahnSeries.single (-(n : ℤ)) (c * s ^ n) := by
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow, HahnSeries.algebraMap_apply',
        PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, smul_neg, nsmul_one]
    refine ⟨n, fun s j hj => ?_, fun j => ?_⟩
    · rw [h, HahnSeries.coeff_single, if_neg (by omega)]
    · simp only [h, HahnSeries.coeff_single]
      split_ifs
      · exact continuous_const.mul (continuous_pow n)
      · exact continuous_const

open ReductivePinningSanity.GL2 in
/-- Closure test for `GL_2` and `μ = (1, -1)`: the base point lies in the Schubert variety
`Gr_{≤μ}` but not in the orbit `Gr_μ`. The path `s ↦ [[1, s t⁻¹], [0, 1]] G(ℂ[[t]])` is continuous,
lies in `Gr_μ` for `s ≠ 0` (`[[1, s t⁻¹], [0, 1]] = [[0, s], [1, t]] t^μ [[-s⁻¹, 0], [s⁻¹ t, 1]]`)
and reaches the base point at `s = 0`, while `t^μ = diag(t, t⁻¹) ∉ G(ℂ[[t]])`.
Catalogue: nt-def-schubert-variety-2. -/
theorem basePoint_mem_schubertVariety_gl2 :
    let μ : GL2 ℂ →ₐc[ℂ] LaurentPolynomial ℂ :=
      (AddMonoidAlgebra.mapDomainBialgHom ℂ
        (AddMonoidHom.mk' (fun f : XG => f ((1, -1) : ℤ × ℤ)) fun _ _ => rfl)).comp (torusGL2 ℂ)
    (QuotientGroup.mk 1 : AffineGrassmannian ℂ (GL2 ℂ) ℂ) ∈ schubertVariety (GL2 ℂ) μ ∧
      (QuotientGroup.mk 1 : AffineGrassmannian ℂ (GL2 ℂ) ℂ) ∉ cartanOrbit ℂ (GL2 ℂ) μ := by
  intro μ
  have hμ (i j : Fin 2) : (tPow ℂ (GL2 ℂ) μ).val.ofConv (x i j) =
      ![![HahnSeries.single 1 1, 0], ![0, HahnSeries.single (-1) 1]] i j := by
    change LaurentPolynomial.toLaurentSeriesAlgHom ℂ
      (AddMonoidAlgebra.mapDomainBialgHom ℂ _ (torusAlgHom ℂ (x i j))) = _
    rw [torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp [AddMonoidAlgebra.mapDomainBialgHom_single]
    all_goals
      rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
        AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
      rfl
  let u (s : ℂ) : LoopGroup ℂ (GL2 ℂ) ℂ :=
    rootPoint (rootHomGL2 ℂ true) (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ)
  have hu (s : ℂ) (i j : Fin 2) : (u s).val.ofConv (x i j) =
      ![![1, HahnSeries.single (-1 : ℤ) s], ![0, 1]] i j := by
    rw [rootPoint_val, rootHomGL2_true_x]
    fin_cases i <;> fin_cases j <;> simp
  have hloop (g : ArcGroup ℂ (GL2 ℂ) ℂ) (h : GL2 ℂ) :
      (ArcGroup.toLoopGroup ℂ (GL2 ℂ) ℂ g).val.ofConv h =
        HahnSeries.ofPowerSeries ℤ ℂ (g.val.ofConv h) := rfl
  refine ⟨?_, ?_⟩
  ·
    have hu0 : u 0 = 1 := by
      refine point_ext fun i j => ?_
      rw [hu, Units.val_one, AlgHom.convOne_apply, show CoalgebraStruct.counit (x i j : GL2 ℂ) =
        Bialgebra.counitAlgHom ℂ (GL2 ℂ) (x i j) from rfl, counit_x]
      fin_cases i <;> fin_cases j <;> simp
    have hmem (s : ℂ) (hs : s ≠ 0) :
        (QuotientGroup.mk (u s) : AffineGrassmannian ℂ (GL2 ℂ) ℂ) ∈ cartanOrbit ℂ (GL2 ℂ) μ := by
      have hsu : IsUnit s := isUnit_iff_ne_zero.mpr hs
      let k₁ : ArcGroup ℂ (GL2 ℂ) ℂ := Points.ofAlgHom ℂ (GL2 ℂ)
        (liftGL2 ![![0, PowerSeries.C s], ![1, PowerSeries.X]] (by
          simpa using (hsu.map PowerSeries.C).neg))
      let k₂ : ArcGroup ℂ (GL2 ℂ) ℂ := Points.ofAlgHom ℂ (GL2 ℂ)
        (liftGL2 ![![PowerSeries.C (-s⁻¹), 0], ![PowerSeries.C s⁻¹ * PowerSeries.X, 1]] (by
          simpa using (hsu.inv.map PowerSeries.C).neg))
      have hfac : u s = ArcGroup.toLoopGroup ℂ (GL2 ℂ) ℂ k₁ * tPow ℂ (GL2 ℂ) μ *
          ArcGroup.toLoopGroup ℂ (GL2 ℂ) ℂ k₂ := by
        have hT : (HahnSeries.single 1 1 : LaurentSeries ℂ) * HahnSeries.single (-1) 1 = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
        have hC : (HahnSeries.C s : LaurentSeries ℂ) * HahnSeries.C s⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hs, map_one]
        have hy : (HahnSeries.single (-1 : ℤ) s : LaurentSeries ℂ) =
            HahnSeries.C s * HahnSeries.single (-1) 1 := by
          rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
        refine point_ext fun i j => ?_
        simp only [mul_val, Fin.sum_univ_two, hloop, hμ, hu, k₁, k₂, ofAlgHom_val, liftGL2_x]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.mk_one, map_zero, map_one, map_mul,
            HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, map_neg]
        · linear_combination (-((HahnSeries.single 1 1 : LaurentSeries ℂ) *
            HahnSeries.single (-1) 1)) * hC - hT
        · rw [hy]; ring
        · linear_combination (-(HahnSeries.C s⁻¹ * HahnSeries.single 1 1 : LaurentSeries ℂ)) * hT
        · linear_combination -hT
      refine ⟨k₁, ?_⟩
      simp only [hfac]
      exact (QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.mpr ⟨k₂, rfl⟩)).symm
    have hcont : Continuous[_, indTopology ℂ (GL2 ℂ)]
        fun s => (QuotientGroup.mk (u s) : AffineGrassmannian ℂ (GL2 ℂ) ℂ) := by
      let _ : TopologicalSpace (LaurentSeries ℂ) := LaurentSeries.indTopology ℂ
      unfold AffineGrassmannian.indTopology
      let _ : TopologicalSpace (LoopGroup ℂ (GL2 ℂ) ℂ) := TopologicalSpace.induced
        (fun g : LoopGroup ℂ (GL2 ℂ) ℂ => ((g : WithConv (GL2 ℂ →ₐ[ℂ] LaurentSeries ℂ)).ofConv :
          GL2 ℂ → LaurentSeries ℂ)) inferInstance
      have hL : Continuous u := continuous_induced_rng.2 (continuous_pi fun h =>
        continuous_aeval_single_neg_one (rootHomGL2 ℂ true h))
      exact continuous_coinduced_rng.comp hL
    have h0 : (QuotientGroup.mk (u 0) : AffineGrassmannian ℂ (GL2 ℂ) ℂ) = QuotientGroup.mk 1 := by
      rw [hu0]
    rw [← h0, schubertVariety]
    let _ := indTopology ℂ (GL2 ℂ)
    exact map_mem_closure (x := (0 : ℂ))
      (f := fun s => (QuotientGroup.mk (u s) : AffineGrassmannian ℂ (GL2 ℂ) ℂ)) hcont
      (dense_compl_singleton (0 : ℂ) 0) fun s hs => hmem s hs
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hg
    rw [mul_one, mul_inv_rev] at ha
    have hmem : tPow ℂ (GL2 ℂ) μ ∈ (ArcGroup.toLoopGroup ℂ (GL2 ℂ) ℂ).range := by
      have : tPow ℂ (GL2 ℂ) μ =
          (ArcGroup.toLoopGroup ℂ (GL2 ℂ) ℂ (a * g))⁻¹ := by
        rw [map_mul, ha]; group
      rw [this]
      exact Subgroup.inv_mem _ ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    have h11 := hμ 1 1
    rw [← hb, hloop] at h11
    have := congrArg (fun F : LaurentSeries ℂ => F.coeff (-1)) h11
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, HahnSeries.coeff_single_same] at this
    rw [coeff_ofPowerSeries_of_neg _ (by norm_num)] at this
    exact zero_ne_one this

end Schubert

end WittVectorAffineGrassmannianSanity
