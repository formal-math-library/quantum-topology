/-
The unipotent radical of a reductive group over an algebraically closed field.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Unipotent
import Canon.Lemmas.Hopf.BorelTwoBaseChange
import Canon.Lemmas.Hopf.UnipotentPoints

/-!
# Reductive groups have no normal unipotent subgroups

Reductivity is read on the base change to an algebraic closure. Over an algebraically closed
field it says that a smooth connected normal subgroup with unipotent points is trivial. In
characteristic zero it follows that no Lie element other than zero kills all simple comodules.

## Main results

* `HopfAlgebra.IsReductive.ker_counit_le`: such a subgroup is trivial.
* `HopfAlgebra.IsReductive.simpleKer_eq_bot`: the simple comodules are jointly faithful on the
  Lie algebra.
-/

noncomputable section

open TensorProduct WithConv

universe u v

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A point of the base change to an extension isomorphic to the field itself is unipotent if
the point that it restricts to is. -/
theorem isUnipotentPoint_baseChange {K : Type*} [Field K] [Algebra k K] (e : k ≃ₐ[k] K)
    {f : K ⊗[k] H →ₐ[K] K} {g : H →ₐ[k] k}
    (hfg : ∀ x, f (1 ⊗ₜ x) = algebraMap k K (g x)) (hg : IsUnipotentPoint k g) :
    IsUnipotentPoint K f := by
  have htr : ∀ x : H, rightTranslation K f (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] rightTranslation k g x := by
    intro x
    simp only [rightTranslation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Bialgebra.comulAlgHom_apply]
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp [hfg q, Algebra.smul_def]
      rw [← Algebra.smul_def, ← mul_one ((algebraMap k K) (g q)), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def]
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  have hpow : ∀ (n : ℕ) (x : H), (((rightTranslation K f).toLinearMap - 1) ^ n) (1 ⊗ₜ[k] x) =
      1 ⊗ₜ[k] (((rightTranslation k g).toLinearMap - 1) ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [LinearMap.sub_apply, htr, TensorProduct.tmul_sub]
  intro b
  obtain ⟨x, rfl⟩ : ∃ x : H, (1 : K) ⊗ₜ[k] x = b := by
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, tmul_zero _ _⟩
    | tmul c x =>
      refine ⟨e.symm c • x, ?_⟩
      rw [← smul_tmul, ← Algebra.algebraMap_eq_smul_one, ← AlgEquiv.commutes e,
        Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.apply_symm_apply]
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, tmul_add _ _ _⟩
  obtain ⟨n, hn⟩ := hg x
  exact ⟨n, by rw [hpow, hn, tmul_zero]⟩

/-- Over an algebraically closed field, a reductive group has no smooth connected normal
subgroup with unipotent points besides the trivial one. -/
theorem IsReductive.ker_counit_le [IsAlgClosed k] (hH : IsReductive k H) (I : Ideal H)
    [I.IsHopfIdeal k] [Algebra.Smooth k (H ⧸ I)] (hconn : ConnectedSpace (PrimeSpectrum (H ⧸ I)))
    (hnormal : ∀ (R : Type (max u v)) [CommRing R] [Algebra k R]
      (g h : (WithConv (H →ₐ[k] R))ˣ), (∀ b ∈ I, h.val.ofConv b = 0) →
        ∀ b ∈ I, (g * h * g⁻¹).val.ofConv b = 0)
    (hu : ∀ h : H →ₐ[k] k, (∀ b ∈ I, h b = 0) → IsUnipotentPoint k h) :
    RingHom.ker (Bialgebra.counitAlgHom k H) ≤ I := by
  let K := AlgebraicClosure k
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let J : Ideal (K ⊗[k] H) :=
    I.map (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H)
  have hsmc : IsSmoothConnectedNormal K J :=
    { isHopfIdeal := HopfPoint.isHopfIdeal_map_includeRight k I K
      smooth := HopfPoint.smooth_quotient_map_includeRight k I K
      connected := by
        let f : ((K ⊗[k] H) ⧸ J) ≃+* (H ⧸ I) :=
          (HopfPoint.quotientBaseChangeEquiv k I K).toRingEquiv.trans
            ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
              (Algebra.TensorProduct.lid k _)).toRingEquiv
        exact (PrimeSpectrum.homeomorphOfRingEquiv f).symm.surjective.connectedSpace
          (Homeomorph.continuous _)
      normal := fun R _ _ g h hh b hb => by
        let _ : Algebra k R := ((algebraMap K R).comp (algebraMap k K)).toAlgebra
        have : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
        let res : WithConv (K ⊗[k] H →ₐ[K] R) →* WithConv (H →ₐ[k] R) :=
          { toFun := fun f =>
              toConv ((f.ofConv.restrictScalars k).comp Algebra.TensorProduct.includeRight)
            map_one' := ofConv_injective (AlgHom.ext fun x => by
              change algebraMap K R (Coalgebra.counit ((1 : K) ⊗ₜ[k] x)) =
                algebraMap k R (Coalgebra.counit x)
              rw [TensorProduct.counit_tmul, IsScalarTower.algebraMap_apply k K R]
              simp [Algebra.smul_def])
            map_mul' := fun f g => ofConv_injective (AlgHom.ext fun x => by
              change (f * g).ofConv (1 ⊗ₜ x) = _
              rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
                Bialgebra.comul_one, Algebra.TensorProduct.one_def]
              induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
              | zero => simp
              | tmul p q => simp
              | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]) }
        refine (Ideal.map_le_iff_le_comap.2 fun x hx => ?_ :
          J ≤ RingHom.ker (g * h * g⁻¹).val.ofConv) hb
        change (res (g * h * g⁻¹).val).ofConv x = 0
        rw [← MonoidHom.coe_coe, ← Units.coe_map, map_mul, map_mul, map_inv]
        exact hnormal R _ _ (fun y hy => hh _ (Ideal.mem_map_of_mem _ hy)) x hx }
  have hunip : ∀ f : K ⊗[k] H →ₐ[K] K, (∀ b ∈ J, f b = 0) → IsUnipotentPoint K f := by
    intro f hf
    refine isUnipotentPoint_baseChange e
      (g := (e.symm.toAlgHom.comp (f.restrictScalars k)).comp Algebra.TensorProduct.includeRight)
      (fun x => ?_) (hu _ fun x hx => ?_)
    · change f (Algebra.TensorProduct.includeRight x) =
        e (e.symm (f (Algebra.TensorProduct.includeRight x)))
      rw [AlgEquiv.apply_symm_apply]
    · change e.symm (f (Algebra.TensorProduct.includeRight x)) = 0
      rw [hf _ (Ideal.mem_map_of_mem _ hx), map_zero]
  intro x hx
  have hx' : (1 : K) ⊗ₜ[k] x ∈ J := hH.2.2 ⟨hsmc, hunip⟩ (by
    rw [RingHom.mem_ker, HopfPoint.counit_one_tmul]
    rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply] at hx
    rw [hx, map_zero])
  rw [← HopfPoint.baseChangeMk_eq_zero_iff, HopfPoint.baseChangeMk_tmul] at hx'
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
      (hx'.trans (map_zero _).symm))

/-- In characteristic zero the simple comodules of a reductive group are jointly faithful on
the Lie algebra. -/
theorem IsReductive.simpleKer_eq_bot [CharZero k] [IsAlgClosed k] (hH : IsReductive k H) :
    simpleKer k H = ⊥ := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  set s := simpleKer k H
  have := isHopfIdeal_generatedIdeal s
  have := smooth_generatedIdeal s
  have hle := hH.ker_counit_le (generatedIdeal s) (connectedSpace_generatedIdeal s)
    (fun R _ _ g h hh b hb => generatedIdeal_normal s
      (fun g ξ hξ => adjoint_mem_simpleKer g hξ) R g h hh b hb)
    fun h hh => isUnipotentPoint_of_mem_generatedIdeal
      (fun Z hZ ξ hξ => mem_simpleKer.1 hξ Z hZ) h hh
  refine eq_bot_iff.2 fun ξ hξ => (Submodule.mem_bot k).2 (PointDerivation.ext fun x => ?_)
  have hmem : x - algebraMap k H (Coalgebra.counit x) ∈ generatedIdeal s := hle (by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _)
  have h := toForm_eq_zero_of_mem_generatedIdeal s hmem hξ
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero,
    sub_zero] at h
  simpa using h

end HopfAlgebra
