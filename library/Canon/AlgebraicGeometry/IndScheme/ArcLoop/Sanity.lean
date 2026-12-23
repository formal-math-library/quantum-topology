import Canon.AlgebraicGeometry.IndScheme.ArcLoop
import Canon.AlgebraicGeometry.IndScheme.FormallySmooth
import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PolynomialAlgebra

noncomputable section

universe u

open CategoryTheory Opposite HopfAlgebra
open scoped TensorProduct PowerSeries

namespace AlgebraicGeometry.ArcLoopSanity

section Loop

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The functor of points `R ↦ G(R)` of the affine group `G = Spec H`, as a prestack. -/
def gFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := Points k H R
  map φ := TypeCat.ofHom (pointsMap k H φ.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Units.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Units.ext rfl

/-- The formal loop space of `G` is the loop group: `G_F(R) = G(R((t)))`.
Catalogue: rt-con-loop-space. -/
theorem formalLoopSpace_gFunctor_obj (R : CommAlgCat.{u} k) :
    (formalLoopSpace k (gFunctor k H)).obj R = LoopGroup k H R := rfl

/-- Base change on `G_F` along `φ : R → R'` acts on Laurent coefficients.
Catalogue: rt-con-loop-space. -/
theorem formalLoopSpace_gFunctor_map {R R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (g : LoopGroup k H R) :
    (formalLoopSpace k (gFunctor k H)).map φ g = pointsMap k H (LaurentSeries.mapAlgHom φ.hom) g :=
  rfl

/-- For `Y = G`, the image of `G(O) → G(K)` is the arc subgroup, so
`G(K)/G(O)` is the affine Grassmannian `Gr_G` (upstream's `AffineGrassmannian`).
Catalogue: rt-con-arc-space-loop-space. -/
theorem range_arcToLoopSpace_gFunctor (R : CommAlgCat.{u} k) :
    Set.range ((arcToLoopSpace k (gFunctor k H)).app R) =
      ((ArcGroup.toLoopGroup k H R).range : Set (LoopGroup k H R)) := by
  rw [MonoidHom.coe_range]
  rfl

/-- `G(O) ⊆ G(K)`: the map from arcs to loops of `G` is injective.
Catalogue: rt-con-arc-space-loop-space. -/
theorem arcToLoopSpace_gFunctor_injective (R : CommAlgCat.{u} k) :
    Function.Injective ((arcToLoopSpace k (gFunctor k H)).app R) := fun a b h => by
  have h' := congrArg (fun g : LoopGroup k H R => g.val.ofConv) h
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y =>
    HahnSeries.ofPowerSeries_injective (DFunLike.congr_fun h' y)))

/-- On `X = Spec A` the prestack `X_F` is upstream's `loopSpace k A`, `R ↦ Hom_k(A, R((t)))`,
naturally in `R`.
Catalogue: rt-con-loop-space. -/
theorem nonempty_formalLoopSpace_coyoneda_iso (A : Type u) [CommRing A] [Algebra k A] :
    Nonempty (formalLoopSpace k (coyoneda.obj (op (CommAlgCat.of k A))) ≅ loopSpace k A) :=
  ⟨NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun f => f.hom
      invFun := fun g => CommAlgCat.ofHom g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl⟩

end Loop

section Over

variable (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R]

/-- `L⁺` of the closed point `Spec O/t ⊆ Spec O` is empty: `t ↦ t` in `R⟦t⟧`, not `t ↦ 0`.
Catalogue: rt-def-arc-space-4. -/
theorem isEmpty_arcSpaceOver_closedPoint [Nontrivial R] :
    IsEmpty ((arcSpaceOver k (coyoneda.obj (op (CommAlgCat.of k⟦X⟧
      (k⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : k⟦X⟧)}))))).obj (CommAlgCat.of k R)) :=
  ⟨fun γ => PowerSeries.X_ne_zero (R := R) (by
    have h := γ.hom.commutes PowerSeries.X
    change γ.hom (Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) PowerSeries.X) =
      PowerSeries.map (algebraMap k R) PowerSeries.X at h
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero,
      PowerSeries.map_X] at h
    exact h.symm)⟩

/-- `L⁺` of the affine line `𝔸¹_O` is `R ↦ R⟦t⟧`: an arc is its value on the coordinate.
Catalogue: rt-def-arc-space-4. -/
theorem bijective_arcSpaceOver_affineLine :
    Function.Bijective (fun γ : (arcSpaceOver k (coyoneda.obj (op (CommAlgCat.of k⟦X⟧
      (Polynomial k⟦X⟧))))).obj (CommAlgCat.of k R) =>
        (γ.hom : Polynomial k⟦X⟧ →ₐ[k⟦X⟧] R⟦X⟧) Polynomial.X) :=
  ⟨fun γ δ h => CommAlgCat.hom_ext (Polynomial.algHom_ext h), fun f =>
    ⟨CommAlgCat.ofHom (Polynomial.aeval (R := k⟦X⟧) (f : R⟦X⟧)),
      Polynomial.aeval_X (R := k⟦X⟧) (f : R⟦X⟧)⟩⟩

/-- `L` of the affine line `𝔸¹_F` is `R ↦ R((t))`: a loop is its value on the coordinate.
Catalogue: rt-def-loop-space-5. -/
theorem bijective_loopSpaceOver_affineLine :
    Function.Bijective (fun γ : (loopSpaceOver k (coyoneda.obj (op (CommAlgCat.of (LaurentSeries k)
      (Polynomial (LaurentSeries k)))))).obj (CommAlgCat.of k R) =>
        letI := (LaurentSeries.baseChangeAlgHom k R).toRingHom.toAlgebra
        (γ.hom : Polynomial (LaurentSeries k) →ₐ[LaurentSeries k] LaurentSeries R) Polynomial.X) :=
  ⟨fun γ δ h => CommAlgCat.hom_ext (Polynomial.algHom_ext h), fun f =>
    letI := (LaurentSeries.baseChangeAlgHom k R).toRingHom.toAlgebra
    ⟨CommAlgCat.ofHom (Polynomial.aeval (R := LaurentSeries k) (f : LaurentSeries R)),
      Polynomial.aeval_X (R := LaurentSeries k) (f : LaurentSeries R)⟩⟩

/-- The `F`-structure of `R((t))` sends `t ∈ F` to `t`: the point of `L(Spec F)` fixes `t`.
Catalogue: rt-def-loop-space-5. -/
theorem loopSpaceOver_point_t (γ : (loopSpaceOver k (coyoneda.obj (op (CommAlgCat.of
    (LaurentSeries k) (LaurentSeries k))))).obj (CommAlgCat.of k R)) :
    γ.hom (HahnSeries.single (1 : ℤ) (1 : k)) =
      (HahnSeries.single (1 : ℤ) (1 : R) : LaurentSeries R) := by
  have h := γ.hom.commutes (HahnSeries.single (1 : ℤ) (1 : k))
  change γ.hom (HahnSeries.single (1 : ℤ) (1 : k)) =
    (HahnSeries.single (1 : ℤ) (1 : k)).map (algebraMap k R) at h
  rw [h]
  refine HahnSeries.ext (funext fun n => ?_)
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp only [map_one, map_zero]

end Over

section Curve

variable (k B : Type u) [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R] (H : Type u) [CommRing H] [HopfAlgebra k H] (𝒢 : Type u) [CommRing 𝒢]
  [HopfAlgebra B 𝒢] {I : Type} [Fintype I]

/-- For `X = G` constant (`A = B ⊗ H`), the fibre of `LX_Σ` at `x` is `G(K_x)` as a set: restriction
along `H → B ⊗ H` is a bijection onto `H →ₐ[k] K_x`.
Catalogue: rt-con-loop-space-arc-space. -/
theorem bijective_meromorphicJetPoints_constant (x : B →ₐ[k] R) :
    Function.Bijective fun f : MeromorphicJetPoints k B (B ⊗[k] H) x =>
      (f.restrictScalars k).comp (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H) :=
  ⟨fun f g hfg => Algebra.TensorProduct.ext
      (AlgHom.ext fun b => (f.commutes b).trans (g.commutes b).symm) hfg,
    fun g => ⟨Algebra.TensorProduct.lift (Algebra.ofId B _) g fun _ _ => Commute.all _ _,
      AlgHom.ext fun h => by
        change Algebra.TensorProduct.lift (Algebra.ofId B _) g (fun _ _ => Commute.all _ _)
          (1 ⊗ₜ h) = g h
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]⟩⟩

/-- `LX_Σ` of `Y = Σ` itself (`A = B`) is a point: the only loop is the structure map.
Catalogue: rt-con-loop-space-arc-space. -/
theorem subsingleton_meromorphicJetPoints_self (x : B →ₐ[k] R) :
    Subsingleton (MeromorphicJetPoints k B B x) :=
  ⟨fun f g => AlgHom.ext fun b => (f.commutes b).trans (g.commutes b).symm⟩

/-- `LX_{+,Σ} → LX_Σ` on `𝔸¹_Σ`: the arc with value `c ∈ O(D_x)` goes to the loop with value the
image of `c` in `K_x`, through the two affine-line bijections.
Catalogue: rt-con-loop-space-arc-space. -/
theorem toMeromorphicJetPoints_affineLine (x : B →ₐ[k] R) (c : MeromorphicJets.FormalDisc x) :
    JetSchemePoints.toMeromorphicJetPoints x (Polynomial.aeval c) Polynomial.X =
      algebraMap (MeromorphicJets.FormalDisc x) (MeromorphicJets.PuncturedDisc x) c := by
  rw [JetSchemePoints.toMeromorphicJetPoints, AlgHom.comp_apply, Polynomial.aeval_X]
  rfl

/-- `LX_Σ` of the affine line `𝔸¹_Σ` at `x` is `K_x`: a loop is its value on the coordinate.
Catalogue: rt-con-loop-space-arc-space. -/
theorem bijective_meromorphicJetPoints_affineLine (x : B →ₐ[k] R) :
    Function.Bijective fun f : MeromorphicJetPoints k B (Polynomial B) x =>
      (f Polynomial.X : MeromorphicJets.PuncturedDisc x) :=
  ⟨fun _ _ h => Polynomial.algHom_ext h, fun c => ⟨Polynomial.aeval c, Polynomial.aeval_X c⟩⟩

/-- `J(𝒢) → J^mer(𝒢)` is the arc-to-loop map `LX_{+,Σ} → LX_Σ` on underlying maps.
Catalogue: rt-con-jet-scheme-arc-space-algebraic-group. -/
theorem curveJetGroup_toMeromorphic_val (x : B →ₐ[k] R) (g : CurveJetGroup k B 𝒢 x) :
    (CurveJetGroup.toMeromorphicJetGroup k B 𝒢 x g).val.ofConv =
      JetSchemePoints.toMeromorphicJetPoints x g.val.ofConv := rfl

/-- Heinloth's `L⁺𝒢 ⊆ L𝒢` at `s_T` is the arc-to-loop map on underlying maps.
Catalogue: rt-def-positive-loop-group. -/
theorem positiveLoopGroup_toMeromorphic_val (s : B →ₐ[k] k) (R' : Type u) [CommRing R']
    [Algebra k R'] (g : PositiveLoopGroup k B 𝒢 s R') :
    (CurveJetGroup.toMeromorphicJetGroup k B 𝒢 _ g).val.ofConv =
      JetSchemePoints.toMeromorphicJetPoints _ g.val.ofConv := rfl

/-- Degenerate: the jets of the trivial group scheme `𝒢 = B` form the trivial group.
Catalogue: rt-con-jet-scheme-arc-space-algebraic-group. -/
theorem subsingleton_curveJetGroup_trivial (x : B →ₐ[k] R) :
    Subsingleton (CurveJetGroup k B B x) :=
  ⟨fun _ _ => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩

/-- The coordinate `1 ⊗ t` of `𝔾_m = Spec B[t, t⁻¹]` over `Spec B` is a unit. -/
theorem isUnit_one_tmul_T :
    IsUnit ((1 : B) ⊗ₜ[k] (LaurentPolynomial.T 1 : LaurentPolynomial k)) :=
  (LaurentPolynomial.isUnit_T 1).map (Algebra.TensorProduct.includeRight (R := k) (A := B))

/-- `𝔾_m(D_x) = O(D_x)ˣ`: a jet of `𝔾_m` is the unit it takes the coordinate to.
Catalogue: rt-con-jet-scheme-arc-space-algebraic-group. -/
theorem curveJetGroup_gm_bijective (x : B →ₐ[k] R) :
    Function.Bijective fun g : CurveJetGroup k B (B ⊗[k] LaurentPolynomial k) x =>
      (((isUnit_one_tmul_T k B).map g.val.ofConv).unit : (MeromorphicJets.FormalDisc x)ˣ) := by
  refine ⟨fun g h hgh => ?_, fun c => ?_⟩
  · have h1 : g.val.ofConv (1 ⊗ₜ LaurentPolynomial.T 1) =
        h.val.ofConv (1 ⊗ₜ LaurentPolynomial.T 1) := congrArg Units.val hgh
    refine Units.ext (WithConv.ofConv_injective (Algebra.TensorProduct.ext
      (AlgHom.ext fun b => (g.val.ofConv.commutes b).trans (h.val.ofConv.commutes b).symm) ?_))
    apply AddMonoidAlgebra.algHom_ext'
    case single_one_left => exact Subsingleton.elim _ _
    apply MonoidHom.ext_mint
    exact h1
  · let F : LaurentPolynomial k →ₐ[k] MeromorphicJets.FormalDisc x :=
      AddMonoidAlgebra.lift k _ ℤ ((Units.coeHom _).comp (zpowersHom _ c))
    let G : B ⊗[k] LaurentPolynomial k →ₐ[B] MeromorphicJets.FormalDisc x :=
      Algebra.TensorProduct.lift (Algebra.ofId B _) F fun _ _ => Commute.all _ _
    refine ⟨Points.ofAlgHom B _ G, Units.ext ?_⟩
    change G (1 ⊗ₜ LaurentPolynomial.T 1) = c
    simp only [G, F, Algebra.TensorProduct.lift_tmul, map_one, one_mul, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd,
      zpow_one, Units.coeHom_apply]

/-- Heinloth's `L⁺𝔾_m(T) = O((C × T)^∧_{s × T})ˣ`, units of the completion, not of its
localisation.
Catalogue: rt-def-positive-loop-group. -/
theorem positiveLoopGroup_gm_bijective (s : B →ₐ[k] k) (R' : Type u) [CommRing R']
    [Algebra k R'] :
    Function.Bijective fun g : PositiveLoopGroup k B (B ⊗[k] LaurentPolynomial k) s R' =>
      (((isUnit_one_tmul_T k B).map g.val.ofConv).unit :
        (MeromorphicJets.FormalDisc ((Algebra.ofId k R').comp s))ˣ) :=
  curveJetGroup_gm_bijective k B _

/-- Degenerate: `L⁺` of the trivial group scheme `𝒢 = B` is the trivial group.
Catalogue: rt-def-positive-loop-group. -/
theorem subsingleton_positiveLoopGroup_trivial (s : B →ₐ[k] k) (R' : Type u) [CommRing R']
    [Algebra k R'] : Subsingleton (PositiveLoopGroup k B B s R') :=
  ⟨fun _ _ => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩

/-- Base change of points, `(B ⊗ H)(C) = H(C)` for a `B`-algebra `C`. -/
def pointsBaseChange (B : Type u) [CommRing B] [Algebra k B] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (C : Type u) [CommRing C] [Algebra B C] [Algebra k C]
    [IsScalarTower k B C] : Points B (B ⊗[k] H) C ≃* Points k H C := by
  let Φ : WithConv (B ⊗[k] H →ₐ[B] C) →* WithConv (H →ₐ[k] C) :=
    { toFun := fun f => WithConv.toConv ((f.ofConv.restrictScalars k).comp
        Algebra.TensorProduct.includeRight)
      map_one' := by
        refine WithConv.ofConv_injective (AlgHom.ext fun h => ?_)
        change (1 : WithConv (B ⊗[k] H →ₐ[B] C)) (1 ⊗ₜ h) = (1 : WithConv (H →ₐ[k] C)) h
        rw [AlgHom.convOne_apply, AlgHom.convOne_apply, TensorProduct.counit_tmul,
          Bialgebra.counit_one, ← Algebra.algebraMap_eq_smul_one,
          ← IsScalarTower.algebraMap_apply]
      map_mul' := fun f g => by
        refine WithConv.ofConv_injective (AlgHom.ext fun h => ?_)
        change (f * g) (1 ⊗ₜ h) = (WithConv.toConv ((f.ofConv.restrictScalars k).comp
          Algebra.TensorProduct.includeRight) * WithConv.toConv ((g.ofConv.restrictScalars k).comp
          Algebra.TensorProduct.includeRight)) h
        rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        induction (Coalgebra.comul (R := k) h) using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
        | tmul h₁ h₂ =>
          rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
            Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
          rfl }
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · refine WithConv.ofConv_injective (Algebra.TensorProduct.ext
        (AlgHom.ext fun b => (f.ofConv.commutes b).trans (g.ofConv.commutes b).symm) ?_)
      exact congrArg WithConv.ofConv hfg
    · refine ⟨WithConv.toConv (Algebra.TensorProduct.lift (Algebra.ofId B C) g.ofConv
        fun _ _ => Commute.all _ _), WithConv.ofConv_injective (AlgHom.ext fun h => ?_)⟩
      change Algebra.TensorProduct.lift (Algebra.ofId B C) g.ofConv
        (fun _ _ => Commute.all _ _) (1 ⊗ₜ h) = g.ofConv h
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact Units.mapEquiv (MulEquiv.ofBijective Φ hΦ)

/-- Points of `G` along an algebra isomorphism `C ≃ C'`. -/
def pointsCongr (H : Type u) [CommRing H] [HopfAlgebra k H] {C C' : Type u} [CommRing C]
    [Algebra k C] [CommRing C'] [Algebra k C'] (e : C ≃ₐ[k] C') :
    Points k H C ≃* Points k H C' :=
  have hl : ∀ g, pointsMap k H e.symm.toAlgHom (pointsMap k H e.toAlgHom g) = g := fun g =>
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => e.symm_apply_apply _))
  have hr : ∀ g, pointsMap k H e.toAlgHom (pointsMap k H e.symm.toAlgHom g) = g := fun g =>
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => e.apply_symm_apply _))
  MulEquiv.ofBijective (pointsMap k H e.toAlgHom) ⟨fun g g' h => by
    have h' := congrArg (pointsMap k H e.symm.toAlgHom) h
    rwa [hl, hl] at h', fun g => ⟨pointsMap k H e.symm.toAlgHom g, hr g⟩⟩

/-- For `S = Spec k`, the chart `B = k[t]` with the section `s = (t ↦ 0)` and `G` constant
(`𝒢 = k[t] ⊗ H`), `L⁺G(R) = G(R⟦t⟧)`: the completion of `k[t] ⊗ R` along the graph of `s_R` is
`R⟦t⟧` (Mathlib's `MvPowerSeries.toAdicCompletionAlgEquiv`).
Catalogue: rt-def-positive-loop-group. -/
theorem positiveLoopGroup_constant (H : Type u) [CommRing H] [HopfAlgebra k H] (R' : Type u)
    [CommRing R'] [Algebra k R'] :
    Nonempty (PositiveLoopGroup k (Polynomial k) (Polynomial k ⊗[k] H) (Polynomial.aeval 0) R' ≃*
      ArcGroup k H R') := by
  let x : Polynomial k →ₐ[k] R' := (Algebra.ofId k R').comp (Polynomial.aeval 0)
  let σ : Polynomial k ⊗[k] R' ≃ₐ[k] MvPolynomial Unit R' :=
    ((Algebra.TensorProduct.comm k (Polynomial k) R').trans (polyEquivTensor k R').symm).trans
      ((MvPolynomial.uniqueAlgEquiv R' Unit).symm.restrictScalars k)
  let c₀ : MvPolynomial Unit R' →ₐ[k] R' :=
    { MvPolynomial.constantCoeff with
      commutes' := fun c => by
        change MvPolynomial.constantCoeff (MvPolynomial.C (algebraMap k R' c)) = _
        rw [MvPolynomial.constantCoeff_C] }
  have hc : c₀.comp σ.toAlgHom = Algebra.TensorProduct.productMap x (AlgHom.id k R') := by
    refine Algebra.TensorProduct.ext (Polynomial.algHom_ext ?_) (AlgHom.ext fun r => ?_)
    · simp only [AlgHom.coe_comp, AlgHom.coe_mk, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans,
        AlgEquiv.coe_restrictScalars, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.comm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_X,
        one_smul, MvPolynomial.uniqueAlgEquiv_symm_apply, PUnit.default_eq_unit,
        Polynomial.eval₂_X, MvPolynomial.constantCoeff_X, Algebra.TensorProduct.productMap_left,
        Polynomial.coe_aeval_eq_eval, Polynomial.eval_X, Algebra.ofId_apply, map_zero, c₀, σ, x]
    · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans, AlgEquiv.coe_restrictScalars,
        Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.comm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
        Polynomial.map_one, map_smul, MvPolynomial.uniqueAlgEquiv_symm_apply,
        PUnit.default_eq_unit, Polynomial.eval₂_one, MvPolynomial.constantCoeff_smul, map_one,
        smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        Polynomial.coe_aeval_eq_eval, Polynomial.eval_one, Algebra.ofId_apply, AlgHom.coe_id,
        id_eq, one_mul, c₀, σ, x]
  have hvars : ∀ q : MvPolynomial Unit R', q ∈ MvPolynomial.idealOfVars Unit R' ↔
      MvPolynomial.constantCoeff q = 0 := fun q => by
    rw [← pow_one (MvPolynomial.idealOfVars Unit R'), MvPolynomial.mem_pow_idealOfVars_iff']
    refine ⟨fun h => h 0 (by simp only [map_zero, Order.lt_one_iff]), fun h y hy => ?_⟩
    obtain rfl : y = 0 := by
      simpa only [Order.lt_one_iff, Finsupp.degree_eq_zero_iff] using hy
    exact h
  have hmem : ∀ p, σ p ∈ MvPolynomial.idealOfVars Unit R' ↔ p ∈ MeromorphicJets.graphIdeal x :=
    fun p => by
      rw [hvars, MeromorphicJets.graphIdeal, RingHom.mem_ker, ← hc]
      rfl
  have h1 : ∀ n, ∃ m, MeromorphicJets.graphIdeal x ^ m ≤
      (MvPolynomial.idealOfVars Unit R' ^ n).comap σ.toAlgHom := fun n => ⟨n, by
    refine le_trans (Ideal.pow_right_mono (fun p hp => (hmem p).2 hp) n) (Ideal.le_comap_pow _ n)⟩
  have h2 : ∀ n, ∃ m, MvPolynomial.idealOfVars Unit R' ^ m ≤
      (MeromorphicJets.graphIdeal x ^ n).comap σ.symm.toAlgHom := fun n => ⟨n, by
    refine le_trans (Ideal.pow_right_mono (fun q hq => ?_) n) (Ideal.le_comap_pow _ n)
    rw [Ideal.mem_comap]
    exact (hmem (σ.symm q)).1 (by rw [σ.apply_symm_apply]; exact hq)⟩
  have hid₁ : ∀ n, ∃ m, MeromorphicJets.graphIdeal x ^ m ≤
      (MeromorphicJets.graphIdeal x ^ n).comap (AlgHom.id k _) := fun n => ⟨n, le_rfl⟩
  have hid₂ : ∀ n, ∃ m, MvPolynomial.idealOfVars Unit R' ^ m ≤
      (MvPolynomial.idealOfVars Unit R' ^ n).comap (AlgHom.id k _) := fun n => ⟨n, le_rfl⟩
  let E₀ : MeromorphicJets.FormalDisc x ≃ₐ[k]
      AdicCompletion (MvPolynomial.idealOfVars Unit R') (MvPolynomial Unit R') :=
    AlgEquiv.ofAlgHom (AdicCompletion.mapAlgHom σ.toAlgHom h1)
      (AdicCompletion.mapAlgHom σ.symm.toAlgHom h2)
      (AlgHom.ext fun z => by
        rw [AlgHom.comp_apply, AdicCompletion.mapAlgHom_comp,
          AdicCompletion.mapAlgHom_congr (f' := AlgHom.id k _) (fun q => σ.apply_symm_apply q)
            _ hid₂, AdicCompletion.mapAlgHom_id]
        rfl)
      (AlgHom.ext fun z => by
        rw [AlgHom.comp_apply, AdicCompletion.mapAlgHom_comp,
          AdicCompletion.mapAlgHom_congr (f' := AlgHom.id k _) (fun q => σ.symm_apply_apply q)
            _ hid₁, AdicCompletion.mapAlgHom_id]
        rfl)
  let _ : IsScalarTower k (MvPolynomial Unit R') (MvPowerSeries Unit R') :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [MvPowerSeries.algebraMap_apply]
      exact (MvPolynomial.coe_C _).symm
  let E : MeromorphicJets.FormalDisc x ≃ₐ[k] PowerSeries R' :=
    E₀.trans ((MvPowerSeries.toAdicCompletionAlgEquiv Unit R').restrictScalars k).symm
  exact ⟨(pointsBaseChange k (Polynomial k) H (MeromorphicJets.FormalDisc x)).trans
    (pointsCongr k H E)⟩

/-- For `Y = X × G` constant (`A = B ⊗ H`), `L(Y)` at `x_I` is `G(D_{x_I}^×)` as a set: restriction
along `H → B ⊗ H` is a bijection onto `H →ₐ[k] O(D_{x_I}^×)`.
Catalogue: rt-def-loop-space-4. -/
theorem bijective_multiMeromorphicJetPoints_constant (x : I → B →ₐ[k] R) :
    Function.Bijective fun f : MultiMeromorphicJetPoints k B (B ⊗[k] H) x =>
      (f.restrictScalars k).comp (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H) :=
  ⟨fun f g hfg => Algebra.TensorProduct.ext
      (AlgHom.ext fun b => (f.commutes b).trans (g.commutes b).symm) hfg,
    fun g => ⟨Algebra.TensorProduct.lift (Algebra.ofId B _) g fun _ _ => Commute.all _ _,
      AlgHom.ext fun h => by
        change Algebra.TensorProduct.lift (Algebra.ofId B _) g (fun _ _ => Commute.all _ _)
          (1 ⊗ₜ h) = g h
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]⟩⟩

/-- `L(𝔸¹_X)` at `x_I` is `O(D_{x_I}^×)`: a loop is its value on the coordinate.
Catalogue: rt-def-loop-space-4. -/
theorem bijective_multiMeromorphicJetPoints_affineLine (x : I → B →ₐ[k] R) :
    Function.Bijective fun f : MultiMeromorphicJetPoints k B (Polynomial B) x =>
      (f Polynomial.X : MeromorphicJets.MultiPuncturedDisc x) :=
  ⟨fun _ _ h => Polynomial.algHom_ext h, fun c => ⟨Polynomial.aeval c, Polynomial.aeval_X c⟩⟩

/-- Hybrid with `I = J`, `f = id`: the pure loop space.
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
theorem hybridJetPoints_id (A : Type u) [CommRing A] [Algebra B A] (x : I → B →ₐ[k] R) :
    HybridJetPoints k B A id x = MultiMeromorphicJetPoints k B A x := rfl

/-- Hybrid with `I = ∅`: only units are inverted, so the hybrid space is the pure arc space.
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
theorem isUnit_of_mem_hybridPoleSubmonoid_empty {J : Type} [Fintype J] (f : Empty → J)
    (x : J → B →ₐ[k] R) (g : MeromorphicJets.MultiFormalDisc x)
    (hg : g ∈ MeromorphicJets.hybridPoleSubmonoid f x) : IsUnit g := by
  obtain ⟨n, hn⟩ := hg
  simpa only [Function.comp_apply, MeromorphicJets.multiGraphIdeal, Finset.univ_eq_empty,
    Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, Ideal.top_pow, top_le_iff,
    Ideal.span_singleton_eq_top] using hn

/-- `O_X = B` itself as a `D_X`-algebra, `∇_ξ = ξ`. -/
def trivialDAlgebra : Algebra.DAlgebra k B B where
  conn :=
    { toFun := fun ξ => ξ.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  conn_algebraMap _ _ := rfl
  conn_mul ξ x y := by
    change ξ (x * y) = ξ x * y + x * ξ y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]
  conn_lie _ _ := Derivation.commutator_coe_linear_map

/-- `L⁺_∇(X) = pt` for the terminal `D`-scheme `X` (`A = B`, `∇_ξ = ξ`): exactly one horizontal arc.
Catalogue: rt-def-arc-space-2. -/
theorem unique_horizontalArcPoints_trivial (x : I → B →ₐ[k] R) :
    Nonempty (Unique (HorizontalArcPoints (trivialDAlgebra k B) x)) :=
  ⟨{ default := ⟨Algebra.ofId B _, fun ξ a =>
      ((MeromorphicJets.discConnection x).conn_algebraMap ξ a).symm⟩
     uniq := fun f => Subtype.ext (AlgHom.ext fun b => (f.1.commutes b).trans rfl) }⟩

/-- `L_∇(X) = pt` for the terminal `D`-scheme `X`: exactly one horizontal loop.
Catalogue: rt-def-loop-space-3. -/
theorem unique_horizontalLoopPoints_trivial (x : I → B →ₐ[k] R) :
    Nonempty (Unique (HorizontalLoopPoints (trivialDAlgebra k B) x)) :=
  ⟨{ default := ⟨Algebra.ofId B _, fun ξ a =>
      ((MeromorphicJets.puncturedDiscConnection x).conn_algebraMap ξ a).symm⟩
     uniq := fun f => Subtype.ext (AlgHom.ext fun b => (f.1.commutes b).trans rfl) }⟩

/-- An `R`-point `φ` of a scheme `Spec A₀` is a horizontal arc of the constant `D`-scheme
`X × Spec A₀` over `R`, whether or not `φ` varies with the parameters in `R`.
Catalogue: rt-def-arc-space-2. -/
theorem exists_horizontalArcPoints_constant (A₀ : Type u) [CommRing A₀] [Algebra k A₀]
    (φ : A₀ →ₐ[k] R) (x : I → B →ₐ[k] R) :
    ∃ f : HorizontalArcPoints (constantDAlgebra k B A₀) x, ∀ b a,
      f.1 (b ⊗ₜ a) = algebraMap (B ⊗[k] R) _ (b ⊗ₜ φ a) :=
  ⟨⟨(IsScalarTower.toAlgHom B (B ⊗[k] R) _).comp (Algebra.TensorProduct.map (AlgHom.id B B) φ),
    fun ξ a => by
      refine Eq.trans (congrArg (algebraMap (B ⊗[k] R) _) ?_)
        (MeromorphicJets.discConnection_algebraMap ξ _).symm
      induction a with
      | zero => simp
      | add a a' h h' => simp only [map_add, h, h']
      | tmul b a => rfl⟩, fun _ _ => rfl⟩

/-- The same for loops: an `R`-point of `Spec A₀` is a horizontal loop of `X × Spec A₀` over `R`.
Catalogue: rt-def-loop-space-3. -/
theorem exists_horizontalLoopPoints_constant (A₀ : Type u) [CommRing A₀] [Algebra k A₀]
    (φ : A₀ →ₐ[k] R) (x : I → B →ₐ[k] R) :
    ∃ f : HorizontalLoopPoints (constantDAlgebra k B A₀) x, ∀ b a, f.1 (b ⊗ₜ a) =
      algebraMap (MeromorphicJets.MultiFormalDisc x) _ (algebraMap (B ⊗[k] R) _ (b ⊗ₜ φ a)) := by
  obtain ⟨f, hf⟩ := exists_horizontalArcPoints_constant k B A₀ φ x
  exact ⟨⟨(IsScalarTower.toAlgHom B (MeromorphicJets.MultiFormalDisc x) _).comp f.1, fun ξ a =>
    (congrArg _ (f.2 ξ a)).trans (MeromorphicJets.puncturedDiscConnection_algebraMap ξ _).symm⟩,
    fun b a => congrArg (algebraMap (MeromorphicJets.MultiFormalDisc x) _) (hf b a)⟩

variable {k B} (A : Type u) [CommRing A] [Algebra B A] [Algebra k A] [IsScalarTower k B A]

/-- `L⁺_∇(Jets(Y₀)) = L⁺(Y₀)`: for `JA = J(A₀)` with unit `u`, restriction along `u` is a bijection
from horizontal arcs `JA → O(D_x)` onto all arcs `A₀ → O(D_x)`.
Catalogue: rt-def-arc-space-2. -/
theorem horizontalArcPoints_jets_bijective (A₀ : Type u) [CommRing A₀] [Algebra B A₀]
    (D : Algebra.DAlgebra k B A) (u : A₀ →ₐ[B] A) (hJ : IsJetAlgebra k B A₀ A D u)
    (x : I → B →ₐ[k] R) :
    Function.Bijective fun f : HorizontalArcPoints D x => f.1.comp u :=
  hJ _ (MeromorphicJets.discConnection x)

/-- For `Y∇` the disc itself, the identity is a point of `L⁺_∇`.
Catalogue: rt-def-arc-space-2. -/
theorem nonempty_horizontalArcPoints_self (x : I → B →ₐ[k] R) :
    Nonempty (HorizontalArcPoints (MeromorphicJets.discConnection x) x) :=
  ⟨⟨AlgHom.id _ _, fun _ _ => rfl⟩⟩

/-- `L(Y₀) = L_∇(Jets(Y₀))`: restriction along `u : A₀ → J(A₀)` is a bijection from horizontal
loops `J(A₀) → O(D_x^×)` onto `L(Y₀)` at `x`, `MultiMeromorphicJetPoints`.
Catalogue: rt-def-loop-space-3.
Catalogue: rt-def-loop-space-4. -/
theorem horizontalLoopPoints_jets_bijective (A₀ : Type u) [CommRing A₀] [Algebra B A₀]
    (D : Algebra.DAlgebra k B A) (u : A₀ →ₐ[B] A) (hJ : IsJetAlgebra k B A₀ A D u)
    (x : I → B →ₐ[k] R) :
    Function.Bijective fun f : HorizontalLoopPoints D x =>
      (f.1.comp u : MultiMeromorphicJetPoints k B A₀ x) :=
  hJ _ (MeromorphicJets.puncturedDiscConnection x)

/-- For `Y∇` the punctured disc itself, the identity is a point of `L_∇`.
Catalogue: rt-def-loop-space-3. -/
theorem nonempty_horizontalLoopPoints_self (x : I → B →ₐ[k] R) :
    Nonempty (HorizontalLoopPoints (MeromorphicJets.puncturedDiscConnection x) x) :=
  ⟨⟨AlgHom.id _ _, fun _ _ => rfl⟩⟩

end Curve

open Polynomial in
/-- The arc `y = t` of the constant line `X × 𝔸¹` over `X = Spec ℚ[t]` at the point `t = 0` is not
horizontal.
Catalogue: rt-def-arc-space-2. -/
theorem not_exists_horizontalArcPoints_coordinate :
    ¬ ∃ f : HorizontalArcPoints (constantDAlgebra ℚ ℚ[X] ℚ[X])
        (fun _ : Unit => (aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)),
      f.1 (1 ⊗ₜ X) = algebraMap ℚ[X] _ X := by
  rintro ⟨f, hf⟩
  have h := f.2 derivative' (1 ⊗ₜ X)
  rw [hf, Algebra.DAlgebra.conn_algebraMap] at h
  change f.1 (derivative 1 ⊗ₜ X) = algebraMap _ _ (derivative X) at h
  rw [derivative_one, TensorProduct.zero_tmul, map_zero, derivative_X, map_one] at h
  have h1 : (1 : ℚ[X] ⊗[ℚ] ℚ) ∈ MeromorphicJets.multiGraphIdeal
      (fun _ : Unit => (aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)) := by
    have := congrArg (AdicCompletion.evalₐ _ 1) h.symm
    rw [map_one, map_zero, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      pow_one] at this
    exact this
  simp [MeromorphicJets.multiGraphIdeal, MeromorphicJets.graphIdeal, RingHom.mem_ker] at h1

section Alpha

variable {k : Type u} [CommRing k]

/-- `R → R/J` in `CommAlgCat k`. -/
abbrev quotMk (R : CommAlgCat.{u} k) (J : Ideal R) : R ⟶ CommAlgCat.of k (R ⧸ J) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)

/-- The structure map `k → R` in `CommAlgCat k`. -/
abbrev unitMap (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R :=
  CommAlgCat.ofHom (Algebra.ofId k R)

variable (L : CommAlgCat.{u} k ⥤ GrpCat.{u}) (P : ∀ R, Subgroup (L.obj R))
  (hP : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), ∀ p ∈ P R, (L.map φ).hom p ∈ P S)
  (Xh X : CommAlgCat.{u} k ⥤ Type u) [∀ R, MulAction (L.obj R) (Xh.obj R)]
  (hact : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (a : L.obj R) (y : Xh.obj R),
    Xh.map φ (a • y) = (L.map φ).hom a • Xh.map φ y)
  (π : Xh ⟶ X) (hπ : ∀ R, ∀ p ∈ P R, ∀ y, π.app R (p • y) = π.app R y)
  (xh : Xh.obj (CommAlgCat.of k k))

/-- The formal neighbourhood of a `k`-point `y` of a prestack `X` on points: the `z ∈ X(R)`
that agree with `y` modulo a nilpotent ideal. -/
def nbhd (X : CommAlgCat.{u} k ⥤ Type u) (y : X.obj (CommAlgCat.of k k)) (R : CommAlgCat.{u} k) :
    Set (X.obj R) :=
  {z | ∃ J : Ideal R, IsNilpotent J ∧ X.map (quotMk R J) z = X.map (unitMap R ≫ quotMk R J) y}

/-- `α_{x̂}` lands in the formal neighbourhood of `x = π(x̂)`.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem lpCoordinateMap_mem (R : CommAlgCat.{u} k) (z : (formalCosetNeighborhood L P hP).obj R) :
    (lpCoordinateMap L P hP Xh X hact π hπ xh).app R z ∈ nbhd X (π.app _ xh) R := by
  induction z using Quotient.inductionOn with
  | h a =>
    obtain ⟨J, hJ, ha⟩ := a.2
    refine ⟨J, hJ, ?_⟩
    change X.map (quotMk R J) (π.app R (a.1 • Xh.map (unitMap R) xh)) = _
    rw [← NatTrans.naturality_apply, hact, ha, one_smul, ← Functor.map_comp_apply,
      ← NatTrans.naturality_apply]

/-- `L(R)` acting on itself by left multiplication. -/
abbrev selfAction (R : CommAlgCat.{u} k) : MulAction (L.obj R) ((L ⋙ forget GrpCat).obj R) :=
  inferInstanceAs (MulAction (L.obj R) (L.obj R))

attribute [local instance] selfAction

/-- The free transitive model, `L` acting on itself, `P = 1`, `π = id`, `x̂ = 1`. -/
def selfLPCoordinateMap : formalCosetNeighborhood L ⊥ (fun _ p hp => by
    rw [Subgroup.mem_bot.1 hp, map_one]; exact Subgroup.one_mem _) ⟶ L ⋙ forget GrpCat :=
  lpCoordinateMap L ⊥ _ (L ⋙ forget GrpCat) (L ⋙ forget GrpCat)
    (fun φ a y => map_mul (L.map φ).hom a y) (𝟙 _)
    (fun _ p hp y => by rw [Subgroup.mem_bot.1 hp, one_smul]) 1

/-- For the free transitive model (`L` acting on itself, `P = 1`, `x̂ = 1`), `α_{x̂}` identifies
`Spf O` with the formal neighbourhood of `x = 1`: it is injective with exactly that image.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem lpCoordinateMap_self (R : CommAlgCat.{u} k) :
    Function.Injective ((selfLPCoordinateMap L).app R) ∧
      Set.range ((selfLPCoordinateMap L).app R) = nbhd (L ⋙ forget GrpCat) 1 R := by
  have hval : ∀ a, (selfLPCoordinateMap L).app R (Quotient.mk _ a) = a.1 := fun a => by
    change a.1 * (L.map (unitMap R)).hom 1 = a.1
    rw [map_one, mul_one]
  refine ⟨fun z w h => ?_, Set.ext fun z => ⟨?_, ?_⟩⟩
  · induction z using Quotient.inductionOn with
    | h a =>
    induction w using Quotient.inductionOn with
    | h b =>
      rw [hval, hval] at h
      refine Quotient.sound ?_
      change QuotientGroup.rightRel ⊥ a.1 b.1
      rw [QuotientGroup.rightRel_apply, h, mul_inv_cancel]
      exact Subgroup.one_mem _
  · rintro ⟨w, rfl⟩
    induction w using Quotient.inductionOn with
    | h a =>
      rw [hval]
      obtain ⟨J, hJ, ha⟩ := a.2
      exact ⟨J, hJ, ha.trans (map_one (L.map (unitMap R ≫ quotMk R J)).hom).symm⟩
  · rintro ⟨J, hJ, hz⟩
    exact ⟨Quotient.mk _ ⟨z, J, hJ, hz.trans (map_one (L.map (unitMap R ≫ quotMk R J)).hom)⟩,
      hval _⟩

end Alpha

section EndZero

variable (R : Type*) [CommRing R]

/-- `0 ∈ End₀ O` is idempotent, `0 ∘ 0 = 0`.
Catalogue: rt-def-affine-semigroup-scheme-end0-o-endomorphism-0-end0-o. -/
theorem endZeroZero_mul_self :
    PowerSeries.endZeroZero R * PowerSeries.endZeroZero R = PowerSeries.endZeroZero R :=
  Subtype.ext (AlgHom.ext fun f => by
    change PowerSeries.C (PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff f))) =
      PowerSeries.C (PowerSeries.constantCoeff f)
    rw [PowerSeries.constantCoeff_C])

/-- `0 ∈ End₀ O` is not invertible, so it is not in `Aut₀ O` (`R ≠ 0`).
Catalogue: rt-def-affine-semigroup-scheme-end0-o-endomorphism-0-end0-o. -/
theorem not_isUnit_endZeroZero [Nontrivial R] : ¬ IsUnit (PowerSeries.endZeroZero R) := by
  rintro ⟨u, hu⟩
  have h : ((↑u⁻¹ * ↑u : PowerSeries.endZero R) : R⟦X⟧ →ₐ[R] R⟦X⟧) PowerSeries.X =
      PowerSeries.X := by
    rw [u.inv_mul]
    rfl
  rw [hu] at h
  change ((↑u⁻¹ : PowerSeries.endZero R) : R⟦X⟧ →ₐ[R] R⟦X⟧)
    (PowerSeries.C (PowerSeries.constantCoeff PowerSeries.X)) = PowerSeries.X at h
  rw [PowerSeries.constantCoeff_X, map_zero, map_zero] at h
  exact PowerSeries.X_ne_zero h.symm

end EndZero

section Lie

open Coalgebra

variable (B 𝒢 : Type u) [CommRing B] [CommRing 𝒢] [HopfAlgebra B 𝒢]

/-- For a commutative group `G` (`𝒢` cocommutative), the bracket of `Lie(G)` vanishes.
Catalogue: rt-not-lie-algebra-group-scheme. -/
theorem lie_eq_zero_of_isCocomm [IsCocomm B 𝒢] (X Y : HopfAlgebra.Lie B 𝒢) : ⁅X, Y⁆ = 0 := by
  let X' : HopfAlgebra.pointDerivations B 𝒢 := X
  let Y' : HopfAlgebra.pointDerivations B 𝒢 := Y
  change ⁅X', Y'⁆ = 0
  refine Subtype.ext ?_
  change (X' : WithConv (𝒢 →ₗ[B] B)) * Y' - Y' * X' = 0
  rw [mul_comm, sub_self]

/-- Agreement: the carrier of `Lie(G)` is that of `HopfAlgebra.lieAlgebra B 𝒢 B` (the `B`-points
of `g` in `Canon.RepresentationTheory.Endoscopy.AffineSpringer`, which carries no bracket).
Catalogue: rt-not-lie-algebra-group-scheme. -/
theorem mem_pointDerivations_iff_mem_lieAlgebra (X : 𝒢 →ₗ[B] B) :
    WithConv.toConv X ∈ HopfAlgebra.pointDerivations B 𝒢 ↔
      X ∈ HopfAlgebra.lieAlgebra B 𝒢 B := by
  change (∀ a b, X (a * b) = _) ↔ (∀ a b, X (a * b) = _)
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

/-- Degenerate: the trivial group `Spec B → Spec B` has `Lie = 0`.
Catalogue: rt-not-lie-algebra-group-scheme. -/
theorem subsingleton_lie_trivial : Subsingleton (HopfAlgebra.Lie B B) := by
  have h : ∀ X : HopfAlgebra.Lie B B, X = 0 := by
    intro X
    let X' : HopfAlgebra.pointDerivations B B := X
    have h1 : X'.1.ofConv 1 = 0 := by
      have := X'.2 1 1
      rw [mul_one, Bialgebra.counit_one, one_mul] at this
      exact left_eq_add.1 this
    refine Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun b => ?_))
    change X'.1.ofConv b = 0
    rw [show b = b • (1 : B) by rw [smul_eq_mul, mul_one], map_smul, h1, smul_zero]
  exact ⟨fun X Y => (h X).trans (h Y).symm⟩

/-- `Lie(G) = (I/I²)^∨`, `I = ker ε`: a point-derivation is the functional it induces on the
conormal module of the unit section, and every functional comes from one (`a ↦ φ[a - ε(a)]`).
Catalogue: rt-not-lie-algebra-group-scheme. -/
theorem nonempty_lie_equiv_dual_cotangent :
    Nonempty (HopfAlgebra.Lie B 𝒢 ≃ₗ[B]
      Module.Dual B (RingHom.ker (Bialgebra.counitAlgHom B 𝒢)).Cotangent) := by
  set I := RingHom.ker (Bialgebra.counitAlgHom B 𝒢) with hI
  have hε : ∀ a : 𝒢, a - algebraMap B 𝒢 (counit a) ∈ I := fun a => by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Bialgebra.counitAlgHom_apply,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  let p : 𝒢 →ₗ[B] I :=
    { toFun := fun a => ⟨_, hε a⟩
      map_add' := fun a b => Subtype.ext (by simp only [map_add, Submodule.coe_add]; ring)
      map_smul' := fun c a => Subtype.ext (by
        change c • a - algebraMap B 𝒢 (counit (c • a)) = c • (a - algebraMap B 𝒢 (counit a))
        rw [LinearMap.map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def, smul_sub]) }
  have hker : ∀ i ∈ I, counit (R := B) i = 0 := fun i hi => by
    rw [← Bialgebra.counitAlgHom_apply]
    exact RingHom.mem_ker.1 hi
  have hX1 : ∀ X : HopfAlgebra.pointDerivations B 𝒢, X.1.ofConv 1 = 0 := fun X => by
    have := X.2 1 1
    rw [mul_one, Bialgebra.counit_one, one_mul] at this
    exact left_eq_add.1 this
  have hvan : ∀ X : HopfAlgebra.pointDerivations B 𝒢, ((I • ⊤ : Submodule 𝒢 I).restrictScalars B) ≤
      LinearMap.ker (X.1.ofConv ∘ₗ (I.subtype.restrictScalars B)) := fun X y hy => by
    change y ∈ (I • ⊤ : Submodule 𝒢 I) at hy
    refine Submodule.smul_induction_on hy (fun i hi m _ => ?_) (fun y z hy hz => ?_)
    · change X.1.ofConv (i * m) = 0
      rw [X.2, hker i hi, hker m m.2]
      ring
    · rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 hy, LinearMap.mem_ker.1 hz, add_zero]
  let fwd : HopfAlgebra.Lie B 𝒢 →ₗ[B] Module.Dual B I.Cotangent :=
    { toFun := fun X => (Submodule.liftQ _ _ (hvan X)) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv B (I • ⊤ : Submodule 𝒢 I)).symm.toLinearMap
      map_add' := fun X Y => LinearMap.ext fun v => by
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I v
        rfl
      map_smul' := fun c X => LinearMap.ext fun v => by
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I v
        rfl }
  have hp : ∀ a b : 𝒢, p (a * b) = ⟨(a - algebraMap B 𝒢 (counit a)) *
      (b - algebraMap B 𝒢 (counit b)), Ideal.mul_mem_left _ _ (hε b)⟩ +
        counit (R := B) a • p b + counit (R := B) b • p a := fun a b => Subtype.ext (by
    change a * b - algebraMap B 𝒢 (counit (a * b)) = (a - algebraMap B 𝒢 (counit a)) *
      (b - algebraMap B 𝒢 (counit b)) + counit (R := B) a • (b - algebraMap B 𝒢 (counit b)) +
        counit (R := B) b • (a - algebraMap B 𝒢 (counit a))
    rw [Bialgebra.counit_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
    ring)
  have hsq : ∀ a b : 𝒢, I.toCotangent ⟨(a - algebraMap B 𝒢 (counit a)) *
      (b - algebraMap B 𝒢 (counit b)), Ideal.mul_mem_left _ _ (hε b)⟩ = 0 := fun a b =>
    (Ideal.toCotangent_eq_zero _ _).2 (by rw [pow_two]; exact Ideal.mul_mem_mul (hε a) (hε b))
  let bwd : Module.Dual B I.Cotangent →ₗ[B] HopfAlgebra.Lie B 𝒢 :=
    { toFun := fun φ => (⟨WithConv.toConv (φ ∘ₗ (I.toCotangent.restrictScalars B) ∘ₗ p),
        fun a b => by
          change φ (I.toCotangent (p (a * b))) =
            counit (R := B) a * φ (I.toCotangent (p b)) +
              counit (R := B) b * φ (I.toCotangent (p a))
          simp only [hp, map_add, hsq, map_zero, zero_add, LinearMap.map_smul_of_tower,
            smul_eq_mul]⟩ : HopfAlgebra.pointDerivations B 𝒢)
      map_add' := fun φ ψ => rfl
      map_smul' := fun c φ => rfl }
  refine ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun φ => LinearMap.ext fun v => ?_)
    (LinearMap.ext fun X => ?_)⟩
  · obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I v
    change φ (I.toCotangent (p y)) = φ (I.toCotangent y)
    congr 2
    refine Subtype.ext ?_
    change (y : 𝒢) - algebraMap B 𝒢 (counit (R := B) (y : 𝒢)) = y
    rw [hker _ y.2, map_zero, sub_zero]
  · let X' : HopfAlgebra.pointDerivations B 𝒢 := X
    refine Subtype.ext (WithConv.ofConv_injective (LinearMap.ext fun a => ?_))
    change X'.1.ofConv (a - algebraMap B 𝒢 (counit (R := B) a)) = X'.1.ofConv a
    rw [map_sub, ← mul_one (algebraMap B 𝒢 (counit (R := B) a)), ← Algebra.smul_def, map_smul, hX1,
      smul_zero, sub_zero]

/-- The vector-bundle clause of the definition: for `G = Spec 𝒢` smooth over `Spec B`, `Lie(G)` is finite
projective. `I/I² ≅ B ⊗_𝒢 Ω_{𝒢/B}` by `Algebra.FormallySmooth.iff_split_injection` (split
injective) and `KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` (onto, `Ω_{B/B} = 0`).
Catalogue: rt-not-lie-algebra-group-scheme. -/
theorem lie_projective_finite [Algebra.Smooth B 𝒢] :
    Module.Projective B (HopfAlgebra.Lie B 𝒢) ∧ Module.Finite B (HopfAlgebra.Lie B 𝒢) := by
  obtain ⟨e⟩ := nonempty_lie_equiv_dual_cotangent B 𝒢
  let _ : Algebra 𝒢 B := (Bialgebra.counitAlgHom B 𝒢).toAlgebra
  have : IsScalarTower B 𝒢 B :=
    IsScalarTower.of_algebraMap_eq fun b => ((Bialgebra.counitAlgHom B 𝒢).commutes b).symm
  have hs : Function.Surjective (algebraMap 𝒢 B) := fun b =>
    ⟨algebraMap B 𝒢 b, (Bialgebra.counitAlgHom B 𝒢).commutes b⟩
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := B) (P := 𝒢) (A := B)
    hs).1 inferInstance
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor B 𝒢 B) :=
    Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x
  have hsurj : Function.Surjective (KaehlerDifferential.kerCotangentToTensor B 𝒢 B) := by
    intro y
    have := KaehlerDifferential.subsingleton_of_surjective B B Function.surjective_id
    exact (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange B 𝒢 B hs y).1
      (Subsingleton.elim _ _)
  let c := LinearEquiv.ofBijective
    ((KaehlerDifferential.kerCotangentToTensor B 𝒢 B).restrictScalars B) ⟨hinj, hsurj⟩
  have : Module.Projective B (RingHom.ker (Bialgebra.counitAlgHom B 𝒢)).Cotangent :=
    Module.Projective.of_equiv c.symm
  have : Module.Finite B (RingHom.ker (Bialgebra.counitAlgHom B 𝒢)).Cotangent :=
    Module.Finite.equiv c.symm
  exact ⟨Module.Projective.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end Lie

end AlgebraicGeometry.ArcLoopSanity

namespace AlgebraicGeometry.ArcLoopSanity

section PrincipalDivisor

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R]

/-- Where the image of the ideal of the divisor of the `x_{f i}` is principal on `D_{x_J}`,
generated by `g₀`, the ring of `HybridJetPoints` is `O(D_{x_J})[1/g₀]`.
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
theorem isLocalizationAway_hybridPoleSubmonoid {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (x : J → B →ₐ[k] R) (g₀ : MeromorphicJets.MultiFormalDisc x)
    (hg₀ : (MeromorphicJets.multiGraphIdeal (x ∘ f)).map
      (algebraMap (B ⊗[k] R) (MeromorphicJets.MultiFormalDisc x)) = Ideal.span {g₀}) :
    IsLocalization.Away g₀ (Localization (MeromorphicJets.hybridPoleSubmonoid f x)) := by
  have hle : Submonoid.powers g₀ ≤ MeromorphicJets.hybridPoleSubmonoid f x := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by rw [hg₀, Ideal.span_singleton_pow]⟩
  have hdvd : ∀ g ∈ MeromorphicJets.hybridPoleSubmonoid f x,
      ∃ m ∈ Submonoid.powers g₀, g ∣ m := by
    rintro g ⟨n, hn⟩
    rw [hg₀, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton] at hn
    exact ⟨g₀ ^ n, ⟨n, rfl⟩, hn⟩
  have : IsLocalization (MeromorphicJets.hybridPoleSubmonoid f x) (Localization.Away g₀) :=
    IsLocalization.of_le_of_exists_dvd (Submonoid.powers g₀) _ hle hdvd
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g₀)
    (IsLocalization.algEquiv (MeromorphicJets.hybridPoleSubmonoid f x) (Localization.Away g₀)
      (Localization (MeromorphicJets.hybridPoleSubmonoid f x)))

/-- Non-degenerate instance of the principal case: on the affine line `B = k[X]` at the point
`x = 0` (`R = k`, `I = J = Unit`, `f = id`) the graph ideal is `(X ⊗ 1)`, and the ring of
`HybridJetPoints` is `O(D_x)[1/(X ⊗ 1)]`.
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
theorem isLocalizationAway_hybridPoleSubmonoid_affineLine (k : Type u) [Field k] :
    IsLocalization.Away
      (algebraMap (Polynomial k ⊗[k] k)
        (MeromorphicJets.MultiFormalDisc fun _ : Unit => Polynomial.aeval (R := k) (0 : k))
        ((Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : k)))
      (Localization (MeromorphicJets.hybridPoleSubmonoid (id : Unit → Unit)
        fun _ : Unit => Polynomial.aeval (R := k) (0 : k))) := by
  have hgraph : MeromorphicJets.graphIdeal (Polynomial.aeval (R := k) (0 : k)) =
      Ideal.span {(Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : k)} := by
    let e := Algebra.TensorProduct.rid k k (Polynomial k)
    have hprod : Algebra.TensorProduct.productMap (Polynomial.aeval (R := k) (0 : k))
        (AlgHom.id k k) = (Polynomial.aeval (R := k) (0 : k)).comp e.toAlgHom := by
      ext
      simp [e]
    unfold MeromorphicJets.graphIdeal
    rw [hprod]
    change RingHom.ker ((Polynomial.aeval (R := k) (0 : k)).toRingHom.comp
      e.toRingEquiv.toRingHom) = _
    rw [← RingHom.comap_ker]
    have hk : RingHom.ker (Polynomial.aeval (R := k) (0 : k)).toRingHom =
        Ideal.span {(Polynomial.X : Polynomial k)} := by
      have := Polynomial.ker_evalRingHom (0 : k)
      simpa [Polynomial.coe_aeval_eq_evalRingHom] using this
    rw [hk]
    change Ideal.comap (e.toRingEquiv : Polynomial k ⊗[k] k →+* Polynomial k) _ = _
    refine (Ideal.map_symm (I := Ideal.span {(Polynomial.X : Polynomial k)})
      e.toRingEquiv).symm.trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hI : MeromorphicJets.multiGraphIdeal ((fun _ : Unit => Polynomial.aeval (R := k) (0 : k)) ∘
      (id : Unit → Unit)) = Ideal.span {(Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : k)} := by
    rw [← hgraph]
    simp only [MeromorphicJets.multiGraphIdeal, Finset.univ_unique, Finset.prod_singleton,
      Function.comp_apply]
  refine isLocalizationAway_hybridPoleSubmonoid id _ _ ?_
  rw [hI, Ideal.map_span, Set.image_singleton]

/-- Where the ideal of the graphs of the `x_i` is principal on `D_{x_I}`, generated by `g₀`, the
ring `O(D_{x_I}^×)` of `MultiMeromorphicJetPoints` is `O(D_{x_I})[1/g₀]`.
Catalogue: rt-def-loop-space-4. -/
theorem isLocalizationAway_multiPoleSubmonoid {I : Type} [Fintype I] (x : I → B →ₐ[k] R)
    (g₀ : MeromorphicJets.MultiFormalDisc x)
    (hg₀ : (MeromorphicJets.multiGraphIdeal x).map
      (algebraMap (B ⊗[k] R) (MeromorphicJets.MultiFormalDisc x)) = Ideal.span {g₀}) :
    IsLocalization.Away g₀ (MeromorphicJets.MultiPuncturedDisc x) := by
  have hle : Submonoid.powers g₀ ≤ MeromorphicJets.multiPoleSubmonoid x := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by rw [hg₀, Ideal.span_singleton_pow]⟩
  have hdvd : ∀ g ∈ MeromorphicJets.multiPoleSubmonoid x, ∃ m ∈ Submonoid.powers g₀, g ∣ m := by
    rintro g ⟨n, hn⟩
    rw [hg₀, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton] at hn
    exact ⟨g₀ ^ n, ⟨n, rfl⟩, hn⟩
  have : IsLocalization (MeromorphicJets.multiPoleSubmonoid x) (Localization.Away g₀) :=
    IsLocalization.of_le_of_exists_dvd (Submonoid.powers g₀) _ hle hdvd
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g₀)
    (IsLocalization.algEquiv (MeromorphicJets.multiPoleSubmonoid x) (Localization.Away g₀)
      (MeromorphicJets.MultiPuncturedDisc x))

/-- Degenerate: for `I = ∅` the ideal of the graphs is the unit ideal, the disc is the zero ring,
and `L(Y)` at `x_∅` is a point for every `Y = Spec A`.
Catalogue: rt-def-loop-space-4. -/
theorem unique_multiMeromorphicJetPoints_empty (A : Type u) [CommRing A] [Algebra B A]
    (x : Empty → B →ₐ[k] R) : Nonempty (Unique (MultiMeromorphicJetPoints k B A x)) := by
  have hI : MeromorphicJets.multiGraphIdeal x = ⊤ := by
    simp only [MeromorphicJets.multiGraphIdeal, Finset.univ_eq_empty, Finset.prod_empty,
      Ideal.one_eq_top]
  have hD : Subsingleton (MeromorphicJets.MultiFormalDisc x) := by
    refine ⟨fun a b => AdicCompletion.ext fun n => ?_⟩
    have : Subsingleton ((B ⊗[k] R) ⧸ (MeromorphicJets.multiGraphIdeal x ^ n •
        (⊤ : Submodule (B ⊗[k] R) (B ⊗[k] R)))) := by
      rw [hI, Ideal.top_pow, Submodule.top_smul]
      exact Submodule.Quotient.subsingleton_iff.2 rfl
    exact Subsingleton.elim _ _
  have : Subsingleton (MeromorphicJets.MultiPuncturedDisc x) := by
    refine subsingleton_of_zero_eq_one ?_
    rw [← map_zero (algebraMap (MeromorphicJets.MultiFormalDisc x)
      (MeromorphicJets.MultiPuncturedDisc x)), ← map_one (algebraMap
      (MeromorphicJets.MultiFormalDisc x) (MeromorphicJets.MultiPuncturedDisc x)),
      Subsingleton.elim (0 : MeromorphicJets.MultiFormalDisc x) 1]
  exact ⟨inferInstance⟩

end PrincipalDivisor

end AlgebraicGeometry.ArcLoopSanity
