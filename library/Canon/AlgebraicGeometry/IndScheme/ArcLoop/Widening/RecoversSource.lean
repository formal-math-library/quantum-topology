import Mathlib.RingTheory.DualNumber
import Canon.AlgebraicGeometry.IndScheme.ArcLoop.Sanity

noncomputable section
universe u
open CategoryTheory Opposite HopfAlgebra
open scoped TensorProduct PowerSeries
namespace AlgebraicGeometry.ArcLoopSanity

section ArcLoopRecoversSource

variable (k : Type u) [CommRing k]

/-- `Y(O) ⊂ Y(K)` for every affine `Y = Spec A`: the arc-to-loop map of the corepresented prestack
is injective at every test ring (the source assumes `Y` affine in the next sentence).
See more: beilinson-drinfeld-hitchin.
Catalogue: rt-con-arc-space-loop-space. -/
theorem arcToLoopSpace_coyoneda_injective (A : Type u) [CommRing A] [Algebra k A]
    (R : CommAlgCat.{u} k) :
    Function.Injective ((arcToLoopSpace k (coyoneda.obj (op (CommAlgCat.of k A)))).app R) :=
  fun _ _ h => CommAlgCat.hom_ext (AlgHom.ext fun a =>
    HahnSeries.ofPowerSeries_injective (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) a))

/-- The prestack `R ↦ {ideals of R}`, with base change given by `Ideal.map`. It is a
space in the source's sense that is not separated.
Catalogue: rt-con-arc-space-loop-space. -/
def idealPrestack : CommAlgCat.{u} k ⥤ Type u where
  obj R := Ideal R
  map φ := TypeCat.ofHom (Ideal.map φ.hom)
  map_id R := ConcreteCategory.hom_ext _ _ fun I => by
    change Ideal.map (AlgHom.id k R) I = I
    exact le_antisymm (Ideal.map_le_iff_le_comap.2 fun _ hr => hr)
      fun r hr => Ideal.mem_map_of_mem (AlgHom.id k R) hr
  map_comp {R S T} φ ψ := ConcreteCategory.hom_ext _ _ fun I => by
    change Ideal.map (ψ.hom.comp φ.hom) I = Ideal.map ψ.hom (Ideal.map φ.hom I)
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr =>
      Ideal.mem_map_of_mem ψ.hom (Ideal.mem_map_of_mem φ.hom hr)) ?_
    refine Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 fun r hr => ?_)
    exact Ideal.mem_map_of_mem (ψ.hom.comp φ.hom) hr

/-- A probe outside the source's ⸤⊂⸥: on the prestack of ideals the arc-to-loop map is not
injective (`(t)` and `(1)` of `k⟦t⟧` agree in `k((t))`, where `t` is a unit), so ⸤⊂⸥ is no clause
that `arcToLoopSpace` could carry for every functor `Y` (shown for `k ≠ 0`, at the test ring `k`);
it holds for affine `Y`.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(iv).
Catalogue: rt-con-arc-space-loop-space. -/
theorem not_injective_arcToLoopSpace_idealPrestack [Nontrivial k] :
    ¬ Function.Injective ((arcToLoopSpace k (idealPrestack k)).app (CommAlgCat.of k k)) := by
  intro h
  have hX : ¬ IsUnit (PowerSeries.X : k⟦X⟧) := fun hu => by
    have h0 := PowerSeries.isUnit_iff_constantCoeff.1 hu
    rw [PowerSeries.constantCoeff_X] at h0
    exact not_isUnit_zero h0
  have hXt : IsUnit (HahnSeries.ofPowerSeries ℤ k (PowerSeries.X : k⟦X⟧)) := by
    rw [HahnSeries.ofPowerSeries_X]
    refine IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : k)) ?_
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  apply hX
  refine Ideal.span_singleton_eq_top.1
    (@h (Ideal.span {(PowerSeries.X : k⟦X⟧)}) (⊤ : Ideal k⟦X⟧) ?_)
  change Ideal.map (LaurentSeries.ofPowerSeriesAlgHom k k) (Ideal.span {PowerSeries.X}) =
    Ideal.map (LaurentSeries.ofPowerSeriesAlgHom k k) ⊤
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_top, Ideal.span_singleton_eq_top]
  exact hXt

end ArcLoopRecoversSource

section AffineFibre

variable (k B : Type u) [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R]

/-- `LX_x = X(K_x)` for every affine `X = Spec A₀` (`Y = X × Σ`,
`A = B ⊗ A₀`): restriction along `A₀ → B ⊗ A₀` is a bijection onto `A₀ →ₐ[k] K_x`. `K_x` is
`MeromorphicJets.PuncturedDisc x`; it is the source's `F_x` only under the caution on
`MeromorphicJetPoints`. The source's `X` is read as a fixed affine scheme.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered.
Catalogue: rt-con-loop-space-arc-space. -/
theorem bijective_meromorphicJetPoints_affine (A₀ : Type u) [CommRing A₀] [Algebra k A₀]
    (x : B →ₐ[k] R) :
    Function.Bijective fun f : MeromorphicJetPoints k B (B ⊗[k] A₀) x =>
      (f.restrictScalars k).comp (Algebra.TensorProduct.includeRight : A₀ →ₐ[k] B ⊗[k] A₀) :=
  ⟨fun f g hfg => Algebra.TensorProduct.ext
      (AlgHom.ext fun b => (f.commutes b).trans (g.commutes b).symm) hfg,
    fun g => ⟨Algebra.TensorProduct.lift (Algebra.ofId B _) g fun _ _ => Commute.all _ _,
      AlgHom.ext fun h => by
        change Algebra.TensorProduct.lift (Algebra.ofId B _) g (fun _ _ => Commute.all _ _)
          (1 ⊗ₜ h) = g h
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]⟩⟩

end AffineFibre

section ZeroSection

variable (k : Type u) [CommRing k] (R' : Type u) [CommRing R'] [Algebra k R']

/-- On the chart `k[t]` at the section `t = 0`, the completion of `k[t] ⊗ R'` along the
graph ideal of `s_{R'}` (or along any ideal equal to it) is `R'⟦t⟧`, the coordinate `t ⊗ 1`
going to `t`.
Catalogue: rt-con-loop-space-arc-space. -/
theorem exists_adicCompletion_graphIdeal_zero_algEquiv (J : Ideal (Polynomial k ⊗[k] R'))
    (hJ : J = MeromorphicJets.graphIdeal
      ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k)))) :
    ∃ E : AdicCompletion J (Polynomial k ⊗[k] R') ≃ₐ[k] PowerSeries R',
      E (algebraMap _ _ ((Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : R'))) = PowerSeries.X := by
  subst hJ
  let x : Polynomial k →ₐ[k] R' := (Algebra.ofId k R').comp (Polynomial.aeval 0)
  let σ : Polynomial k ⊗[k] R' ≃ₐ[k] MvPolynomial Unit R' :=
    ((Algebra.TensorProduct.comm k (Polynomial k) R').trans (polyEquivTensor k R').symm).trans
      ((MvPolynomial.uniqueAlgEquiv R' Unit).symm.restrictScalars k)
  let c₀ : MvPolynomial Unit R' →ₐ[k] R' :=
    { MvPolynomial.constantCoeff with
      commutes' := fun c => by
        change MvPolynomial.constantCoeff (MvPolynomial.C (algebraMap k R' c)) = _
        rw [MvPolynomial.constantCoeff_C] }
  have hσX : σ ((Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : R')) = MvPolynomial.X () := by
    simp only [AlgEquiv.coe_trans, AlgEquiv.coe_restrictScalars, Function.comp_apply,
      Algebra.TensorProduct.comm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_X,
      one_smul, MvPolynomial.uniqueAlgEquiv_symm_apply, Polynomial.eval₂_X, σ]
  have hc : c₀.comp σ.toAlgHom = Algebra.TensorProduct.productMap x (AlgHom.id k R') := by
    refine Algebra.TensorProduct.ext (Polynomial.algHom_ext ?_) (AlgHom.ext fun r => ?_)
    · simp only [AlgHom.coe_comp, AlgHom.coe_mk, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans,
        AlgEquiv.coe_restrictScalars, Function.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.comm_tmul,
        polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_X, one_smul,
        MvPolynomial.uniqueAlgEquiv_symm_apply, PUnit.default_eq_unit, Polynomial.eval₂_X,
        MvPolynomial.constantCoeff_X, Algebra.TensorProduct.productMap_left,
        Polynomial.coe_aeval_eq_eval, Polynomial.eval_X, map_zero, c₀, σ, x]
    · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgHom.coe_mk,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_trans, AlgEquiv.coe_restrictScalars,
        Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.comm_tmul, polyEquivTensor_symm_apply_tmul_eq_smul,
        Polynomial.map_one, map_smul,
        MvPolynomial.constantCoeff_smul, map_one, smul_eq_mul, mul_one,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.coe_id,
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
  refine ⟨E₀.trans ((MvPowerSeries.toAdicCompletionAlgEquiv Unit R').restrictScalars k).symm, ?_⟩
  change (MvPowerSeries.toAdicCompletionAlgEquiv Unit R').symm
    (AdicCompletion.mapAlgHom σ.toAlgHom h1 (AdicCompletion.of _ _ _)) = _
  rw [AdicCompletion.mapAlgHom_of, AlgEquiv.symm_apply_eq, AlgEquiv.coe_toAlgHom,
    Algebra.algebraMap_self, RingHom.id_apply, hσX, MvPowerSeries.toAdicCompletionAlgEquiv_apply,
    ← MvPowerSeries.toAdicCompletion_coe, MvPolynomial.coe_X]
  rfl

/-- On the chart `k[t]` at the section `t = 0`, an element of the completion along the
graph ideal of `s_{R'}` that divides a power of that ideal is a non-zero-divisor (the ideal is
generated by `t ⊗ 1`, which goes to `t ∈ R'⟦t⟧`).
Catalogue: rt-con-loop-space-arc-space. -/
theorem mem_nonZeroDivisors_of_pow_le_span_zero (J : Ideal (Polynomial k ⊗[k] R'))
    (hJ : J = MeromorphicJets.graphIdeal
      ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))))
    (g : AdicCompletion J (Polynomial k ⊗[k] R')) (n : ℕ)
    (hn : J.map (algebraMap (Polynomial k ⊗[k] R') (AdicCompletion J (Polynomial k ⊗[k] R'))) ^ n
      ≤ Ideal.span {g}) :
    g ∈ nonZeroDivisors (AdicCompletion J (Polynomial k ⊗[k] R')) := by
  obtain ⟨E, hE⟩ := exists_adicCompletion_graphIdeal_zero_algEquiv k R' J hJ
  have hτJ : (Polynomial.X : Polynomial k) ⊗ₜ[k] (1 : R') ∈ J := by
    rw [hJ, MeromorphicJets.graphIdeal, RingHom.mem_ker,
      Algebra.TensorProduct.productMap_apply_tmul]
    simp
  obtain ⟨c, hc⟩ :=
    Ideal.mem_span_singleton'.1 (hn (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hτJ) n))
  refine mem_nonZeroDivisors_iff_right.2 fun y hy => E.injective ?_
  have hyX : E y * PowerSeries.X ^ n = 0 := by
    rw [← hE, ← map_pow, ← hc, ← map_mul, mul_left_comm, hy, mul_zero, map_zero]
  rw [map_zero]
  ext m
  have hm := congrArg (PowerSeries.coeff (m + n)) hyX
  rwa [PowerSeries.coeff_mul_X_pow, map_zero] at hm

/-- The pole submonoid of the disc of `s_{R'}` on the chart `k[t]` consists of
non-zero-divisors.
Catalogue: rt-con-loop-space-arc-space. -/
theorem poleSubmonoid_zero_le_nonZeroDivisors :
    MeromorphicJets.poleSubmonoid
      ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))) ≤ nonZeroDivisors _ :=
  fun _ ⟨n, hn⟩ => mem_nonZeroDivisors_of_pow_le_span_zero k R' _ rfl _ n hn

/-- `LX_{+,x} ⊆ LX_x` on the chart `k[t]` of the line at `t = 0`: the
arc-to-loop map is injective at every test ring `R'`, for every `Y = Spec A` affine over the chart.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered.
Catalogue: rt-con-loop-space-arc-space. -/
theorem toMeromorphicJetPoints_injective_zero (A : Type u) [CommRing A]
    [Algebra (Polynomial k) A] :
    Function.Injective (JetSchemePoints.toMeromorphicJetPoints (k := k) (A := A)
      ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k)))) := fun _ _ h =>
  AlgHom.ext fun a => IsLocalization.injective (MeromorphicJets.PuncturedDisc
    ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))))
    (poleSubmonoid_zero_le_nonZeroDivisors k R') (DFunLike.congr_fun h a)

/-- Heinloth's `L⁺𝒢 ⊆ L𝒢` at one model (the chart `k[t]`, `s = (t ↦ 0)`, `S = Spec k`):
`CurveJetGroup.toMeromorphicJetGroup` at `s_T` is injective for every `T = Spec R'` and every
affine group scheme `𝒢` over the chart.
See more: heinloth-uniformization-g-bundles, §2, unnumbered, functor (1), p. 6.
Catalogue: rt-def-positive-loop-group. -/
theorem toMeromorphicJetGroup_injective_zero (𝒢 : Type u) [CommRing 𝒢]
    [HopfAlgebra (Polynomial k) 𝒢] :
    Function.Injective (CurveJetGroup.toMeromorphicJetGroup k (Polynomial k) 𝒢
      ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k)))) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective (toMeromorphicJetPoints_injective_zero k R' 𝒢
    (congrArg (fun v => v.val.ofConv) h)))

/-- At a one-point index set the loop space is no point: for `I = {∗}` on the chart `k[t]` at
`t = 0` (`R' ≠ 0`), `L(𝔸¹)` at `x_I` has two distinct points, the loops with values `0` and `1`;
the collapse of `unique_multiMeromorphicJetPoints_empty` does not hold at this `I`.
See more: glc-ii-kac-moody-fle, §B.5.5.
Catalogue: rt-def-loop-space-4. -/
theorem nontrivial_multiMeromorphicJetPoints_unit [Nontrivial R'] :
    Nontrivial (MultiMeromorphicJetPoints k (Polynomial k) (Polynomial (Polynomial k))
      fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))) := by
  have hI : MeromorphicJets.multiGraphIdeal
      (fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))) =
      MeromorphicJets.graphIdeal
        ((Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))) := by
    rw [MeromorphicJets.multiGraphIdeal, Fintype.prod_unique]
  obtain ⟨E, -⟩ := exists_adicCompletion_graphIdeal_zero_algEquiv k R' _ hI
  have hM : MeromorphicJets.multiPoleSubmonoid
      (fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))) ≤
      nonZeroDivisors _ := fun _ ⟨n, hn⟩ =>
    mem_nonZeroDivisors_of_pow_le_span_zero k R' _ hI _ n hn
  have : Nontrivial (MeromorphicJets.MultiFormalDisc
      (fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k)))) :=
    E.toEquiv.nontrivial
  have hD : (0 : MeromorphicJets.MultiPuncturedDisc
      (fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k)))) ≠ 1 :=
    fun h => zero_ne_one (IsLocalization.injective (MeromorphicJets.MultiPuncturedDisc
      (fun _ : Unit => (Algebra.ofId k R').comp (Polynomial.aeval (R := k) (0 : k))))
      hM (by rw [map_zero, map_one]; exact h))
  refine ⟨⟨Polynomial.aeval 0, Polynomial.aeval 1, fun h => hD ?_⟩⟩
  have h' := DFunLike.congr_fun h Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.aeval_X] at h'

end ZeroSection

/-- `F_x` is the field of fractions of `O_x` at a field-valued point: on the chart `K[t]` of the
line over a field `K`, at the `K`-point `t = 0`, the ring `K_x` of `MeromorphicJetPoints` (the
punctured disc) is the fraction ring of the formal disc `O_x ≅ K⟦t⟧`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered.
Catalogue: rt-con-loop-space-arc-space. -/
theorem isFractionRing_puncturedDisc_zero (K : Type u) [Field K] :
    IsFractionRing (MeromorphicJets.FormalDisc (Polynomial.aeval (R := K) (0 : K)))
      (MeromorphicJets.PuncturedDisc (Polynomial.aeval (R := K) (0 : K))) := by
  have hJ : MeromorphicJets.graphIdeal (Polynomial.aeval (R := K) (0 : K)) =
      MeromorphicJets.graphIdeal ((Algebra.ofId K K).comp (Polynomial.aeval (R := K) (0 : K))) :=
    congrArg _ (AlgHom.ext fun _ => rfl)
  obtain ⟨E, hE⟩ := exists_adicCompletion_graphIdeal_zero_algEquiv K K _ hJ
  have hgraph : MeromorphicJets.graphIdeal (Polynomial.aeval (R := K) (0 : K)) =
      Ideal.span {(Polynomial.X : Polynomial K) ⊗ₜ[K] (1 : K)} := by
    let e := Algebra.TensorProduct.rid K K (Polynomial K)
    have hprod : Algebra.TensorProduct.productMap (Polynomial.aeval (R := K) (0 : K))
        (AlgHom.id K K) = (Polynomial.aeval (R := K) (0 : K)).comp e.toAlgHom := by
      ext
      simp [e]
    unfold MeromorphicJets.graphIdeal
    rw [hprod]
    change RingHom.ker ((Polynomial.aeval (R := K) (0 : K)).toRingHom.comp
      e.toRingEquiv.toRingHom) = _
    rw [← RingHom.comap_ker]
    have hk : RingHom.ker (Polynomial.aeval (R := K) (0 : K)).toRingHom =
        Ideal.span {(Polynomial.X : Polynomial K)} := by
      have := Polynomial.ker_evalRingHom (0 : K)
      simpa [Polynomial.coe_aeval_eq_evalRingHom] using this
    rw [hk]
    change Ideal.comap (e.toRingEquiv : Polynomial K ⊗[K] K →+* Polynomial K) _ = _
    refine (Ideal.map_symm (I := Ideal.span {(Polynomial.X : Polynomial K)})
      e.toRingEquiv).symm.trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hM : MeromorphicJets.poleSubmonoid (Polynomial.aeval (R := K) (0 : K)) ≤
      nonZeroDivisors _ := fun _ ⟨n, hn⟩ =>
    mem_nonZeroDivisors_of_pow_le_span_zero K K _ hJ _ n hn
  refine IsLocalization.of_le_of_exists_dvd _ _ hM fun g hg => ?_
  have : Nontrivial (MeromorphicJets.FormalDisc (Polynomial.aeval (R := K) (0 : K))) :=
    E.toEquiv.nontrivial
  have hg0 : E g ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hg (E.injective (h.trans (map_zero E).symm))
  obtain ⟨n, v, hv⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hg0 PowerSeries.X_irreducible
  refine ⟨algebraMap _ (MeromorphicJets.FormalDisc (Polynomial.aeval (R := K) (0 : K)))
    ((Polynomial.X : Polynomial K) ⊗ₜ[K] (1 : K)) ^ n, ⟨n, ?_⟩, E.symm ↑v⁻¹, E.injective ?_⟩
  · rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono (le_of_eq ((congrArg (Ideal.map _) hgraph).trans
      (by rw [Ideal.map_span, Set.image_singleton]))) n
  · rw [map_pow, hE, map_mul, AlgEquiv.apply_symm_apply, hv, mul_right_comm, Units.mul_inv,
      one_mul]

section NearOne

variable {k : Type u} [CommRing k]

/-- On a reduced test ring the only point of `L` infinitesimally close to `1` is `1`: the reduced
locus of the formal neighbourhood of the unit is the unit alone.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem isNearOne_iff_eq_one_of_isReduced (L : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (R : CommAlgCat.{u} k) [_root_.IsReduced R] (a : L.obj R) : IsNearOne L R a ↔ a = 1 := by
  constructor
  · rintro ⟨J, ⟨n, hn⟩, ha⟩
    have hJ : ∀ r ∈ J, (AlgHom.id k R) r = 0 := fun r hr => IsReduced.eq_zero r ⟨n, by
      have h := Ideal.pow_mem_pow hr n
      rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
      exact h⟩
    let s : CommAlgCat.of k (R ⧸ J) ⟶ R :=
      CommAlgCat.ofHom (Ideal.Quotient.liftₐ J (AlgHom.id k R) hJ)
    have hs : CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J) ≫ s = 𝟙 R :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    calc a = (L.map (𝟙 R)).hom a := by rw [L.map_id]; rfl
      _ = (L.map s).hom ((L.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).hom a) := by
        rw [← hs, L.map_comp]; rfl
      _ = 1 := by rw [ha, map_one]
  · rintro rfl
    exact ⟨⊥, ⟨1, by rw [pow_one, Ideal.zero_eq_bot]⟩, map_one _⟩

variable (k) in
/-- The multiplicative group `𝔾_m`, `R ↦ Rˣ`, as a group prestack.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def gmGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map φ := GrpCat.ofHom (Units.map (φ.hom : _ →* _))
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Units.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Units.ext rfl

/-- `IsNearOne` in earnest: in `𝔾_m` over the dual numbers `k[ε]` (`k ≠ 0`), `1 + ε` is trivial
modulo the nilpotent ideal `(ε)` and is not `1`; a reading of the predicate as ⸤equals `1`⸥ fails.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
theorem isNearOne_gmGroup_dualNumber [Nontrivial k] :
    ∃ a : (gmGroup k).obj (CommAlgCat.of k (DualNumber k)),
      IsNearOne (gmGroup k) (CommAlgCat.of k (DualNumber k)) a ∧ a ≠ 1 := by
  let u : (DualNumber k)ˣ :=
    ⟨1 + DualNumber.eps, 1 - DualNumber.eps,
      by linear_combination (-1 : DualNumber k) * DualNumber.eps_mul_eps (R := k),
      by linear_combination (-1 : DualNumber k) * DualNumber.eps_mul_eps (R := k)⟩
  refine ⟨u, ⟨Ideal.span {DualNumber.eps}, ⟨2, ?_⟩, ?_⟩, fun hu => ?_⟩
  · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]
  · refine Units.ext ?_
    change Ideal.Quotient.mk _ (1 + DualNumber.eps) = 1
    rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      add_zero]
  · have h := congrArg (fun v : (DualNumber k)ˣ => TrivSqZeroExt.snd (v : DualNumber k)) hu
    simp only [u, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.snd_eps,
      zero_add] at h
    exact one_ne_zero h

end NearOne

end AlgebraicGeometry.ArcLoopSanity
end
