/-
Reductive affine groups as functors of points and as Hopf algebras.
-/
import Canon.Lemmas.Checks.ReductivePoints.Matrices
import Canon.Lemmas.Hopf.SubgroupPoints

/-!
# Reductive groups as functors of points and as Hopf algebras

`AlgebraicGroup.IsReductive` is a property of an affine group, given as a functor from commutative
algebras to groups; `HopfAlgebra.IsReductive` is a property of the algebra of functions, read on its
base change to an algebraic closure. Over the complex numbers a smooth connected normal unipotent
subgroup of the base change comes from a closed subgroup of the functor of points.

## Main results

* `Checks.ReductivePoints.ker_counit_le_of_isReductive_points`: if the functor is reductive, such a
  subgroup is trivial.
-/

open CategoryTheory TensorProduct WithConv HopfPoint AffineGroup

noncomputable section

namespace Checks.ReductivePoints

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

section BaseChange

variable (K : Type) [Field K] [Algebra ℂ K]

/-- A complex point as a point of the base change to `K`. -/
def extendPoint : Points ℂ H ℂ →* WithConv (K ⊗[ℂ] H →ₐ[K] K) where
  toFun g := toConv (Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId ℂ K).comp g.hom)
    fun _ _ => .all _ _)
  map_one' := ofConv_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (AlgHom.ext fun x => by
      change (1 : K) * algebraMap ℂ K (Coalgebra.counit x) = Coalgebra.counit ((1 : K) ⊗ₜ[ℂ] x)
      rw [TensorProduct.counit_tmul]
      simp [Algebra.smul_def]))
  map_mul' g h := ofConv_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (AlgHom.ext fun x => by
      change (1 : K) * algebraMap ℂ K ((g * h).hom x) = (toConv _ * toConv _ :
        WithConv (K ⊗[ℂ] H →ₐ[K] K)).ofConv ((1 : K) ⊗ₜ[ℂ] x)
      rw [AlgHom.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, Points.mul_hom]
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, mul_add, hp, hq]))

/-- The values of the extended point. -/
@[simp]
theorem extendPoint_tmul (g : Points ℂ H ℂ) (c : K) (x : H) :
    (extendPoint K g).ofConv (c ⊗ₜ x) = c * algebraMap ℂ K (g.hom x) :=
  rfl

/-- A complex point is unipotent if its extension to `K` is. -/
theorem exists_pow_translate_sub_one_eq_zero {g : Points ℂ H ℂ}
    (hg : HopfAlgebra.IsUnipotentPoint K (extendPoint K g).ofConv) (x : H) :
    ∃ n : ℕ, (((translate g.hom).toLinearMap - 1) ^ n) x = 0 := by
  have htr (x : H) : HopfAlgebra.rightTranslation K (extendPoint K g).ofConv (1 ⊗ₜ[ℂ] x) =
      1 ⊗ₜ[ℂ] translate g.hom x := by
    simp only [HopfAlgebra.rightTranslation, translate, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Bialgebra.comulAlgHom_apply]
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp [Algebra.smul_def]
      rw [← Algebra.smul_def, ← mul_one (algebraMap ℂ K (g.hom q)), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def]
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  have hpow (n : ℕ) (x : H) :
      (((HopfAlgebra.rightTranslation K (extendPoint K g).ofConv).toLinearMap - 1) ^ n)
        (1 ⊗ₜ[ℂ] x) = 1 ⊗ₜ[ℂ] (((translate g.hom).toLinearMap - 1) ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      simp [LinearMap.sub_apply, htr, TensorProduct.tmul_sub]
  obtain ⟨n, hn⟩ := hg (1 ⊗ₜ x)
  exact ⟨n, Algebra.TensorProduct.includeRight_injective (algebraMap ℂ K).injective
    (((hpow n x).symm.trans hn).trans (map_zero _).symm)⟩

end BaseChange

/-- If the functor of points of a smooth Hopf algebra is reductive, the base change to an algebraic
closure has no smooth connected normal unipotent subgroup besides the trivial one. -/
theorem ker_counit_le_of_isReductive_points [Algebra.Smooth ℂ H]
    (h : AlgebraicGroup.IsReductive (points ℂ H)) {J : Ideal (AlgebraicClosure ℂ ⊗[ℂ] H)}
    (hJ : HopfAlgebra.IsSmoothConnectedNormal (AlgebraicClosure ℂ) J)
    (hu : ∀ f : AlgebraicClosure ℂ ⊗[ℂ] H →ₐ[AlgebraicClosure ℂ] AlgebraicClosure ℂ,
      (∀ b ∈ J, f b = 0) → HopfAlgebra.IsUnipotentPoint (AlgebraicClosure ℂ) f) :
    RingHom.ker (Bialgebra.counitAlgHom (AlgebraicClosure ℂ) (AlgebraicClosure ℂ ⊗[ℂ] H)) ≤ J := by
  let K := AlgebraicClosure ℂ
  let e : ℂ ≃ₐ[ℂ] K := AlgEquiv.ofBijective (Algebra.ofId ℂ K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have := hJ.isHopfIdeal
  have := hJ.smooth
  have := hJ.connected
  -- the ideal of the subgroup in the algebra of functions
  let ε : H ≃+* K ⊗[ℂ] H := ((Algebra.TensorProduct.lid ℂ H).symm.trans
    (Algebra.TensorProduct.congr e AlgEquiv.refl)).toRingEquiv
  have hε (x : H) : ε x = 1 ⊗ₜ x := congrArg (· ⊗ₜ[ℂ] x) (map_one e)
  let I : Ideal H := J.comap (ε : H →+* K ⊗[ℂ] H)
  have hI {x : H} : x ∈ I ↔ (1 : K) ⊗ₜ[ℂ] x ∈ J := by
    rw [Ideal.mem_comap, ← hε]
    rfl
  let q : (H ⧸ I) ≃+* ((K ⊗[ℂ] H) ⧸ J) :=
    Ideal.quotientEquiv I J ε (Ideal.map_comap_of_surjective _ ε.surjective J).symm
  have hred : IsReduced ((K ⊗[ℂ] H) ⧸ J) := isReduced_of_formallySmooth (K := K)
  -- its complex points, which determine the ideal
  let E : Points ℂ H ℂ →* (WithConv (K ⊗[ℂ] H →ₐ[K] K))ˣ := (extendPoint K).toHomUnits
  let P : Subgroup (Points ℂ H ℂ) :=
    { carrier := {g | ∀ b ∈ J, (E g).val.ofConv b = 0}
      mul_mem' := fun {g h} hg hh b hb => by
        rw [map_mul]
        exact mul_apply_eq_zero J hg hh hb
      one_mem' := fun b hb => by
        rw [map_one]
        exact hJ.isHopfIdeal.counit_eq_zero hb
      inv_mem' := fun {g} hg b hb => by
        rw [map_inv]
        exact inv_apply_eq_zero J hg hb }
  have hP {g : Points ℂ H ℂ} : g ∈ P ↔ ∀ a ∈ I, g.hom a = 0 := by
    refine ⟨fun hg a ha => ?_, fun hg b hb => ?_⟩
    · have h1 : (1 : K) * algebraMap ℂ K (g.hom a) = 0 := hg _ (hI.1 ha)
      rwa [one_mul, map_eq_zero] at h1
    · obtain ⟨x, rfl⟩ := ε.surjective b
      rw [hε]
      change (1 : K) * algebraMap ℂ K (g.hom x) = 0
      rw [hg x hb, map_zero, mul_zero]
  have hPI {a : H} : (∀ p ∈ P, p.hom a = 0) ↔ a ∈ I := by
    refine ⟨fun ha => hI.2 (Ideal.Quotient.eq_zero_iff_mem.1
      (eq_zero_of_forall_algHom_eq_zero_of_smooth (K := K) fun φ => ?_)), fun ha p hp =>
        hP.1 hp a ha⟩
    let p : Points ℂ H ℂ := .of ((e.symm : K →ₐ[ℂ] ℂ).comp
      (((φ.comp (Ideal.Quotient.mkₐ K J)).restrictScalars ℂ).comp
        Algebra.TensorProduct.includeRight))
    have hp (x : H) : e (p.hom x) = φ (Ideal.Quotient.mk J (1 ⊗ₜ x)) := e.apply_symm_apply _
    rw [← hp, ha p (hP.2 fun x hx => e.injective ?_), map_zero]
    rw [hp, Ideal.Quotient.eq_zero_iff_mem.2 (hI.1 hx), map_zero, map_zero]
  have hPn : P.Normal := ⟨fun p hp g b hb => by
    rw [map_mul, map_mul, map_inv]
    exact hJ.normal K (E g) (E p) hp b hb⟩
  -- the closed subgroup of the functor is trivial
  have hbot := isReductive_points_iff_forall.1 h I (fun R => closedSubgroup P R)
    (fun R g => ⟨fun hg a ha => hg a (hPI.2 ha), fun hg a ha => hg a (hPI.1 ha)⟩)
    (fun R => closedSubgroup_normal hPn R)
    ((PrimeSpectrum.homeomorphOfRingEquiv q).symm.surjective.connectedSpace
      (Homeomorph.continuous _)) (isReduced_of_injective q q.injective) fun x hx V _ _ _ ρ => by
        obtain ⟨g, rfl⟩ := exists_map_ofId_eq x
        exact isNilpotent_apply_sub_one ρ (exists_pow_translate_sub_one_eq_zero K
          (hu _ (hP.2 fun a ha => map_ofId_apply_eq_zero_iff.1 (hx a (hPI.2 ha)))))
  intro b hb
  obtain ⟨x, rfl⟩ := ε.surjective b
  rw [hε] at hb ⊢
  refine hI.1 (hPI.1 fun p hp => ?_)
  have hp1 : p = 1 := eq_one_of_map_ofId_eq_one (Subgroup.mem_bot.1 (hbot.le fun a ha =>
    map_ofId_apply_eq_zero_iff.2 (ha p hp)))
  rw [hp1, Points.one_hom_apply]
  rw [RingHom.mem_ker, counit_one_tmul, map_eq_zero] at hb
  exact hb

end Checks.ReductivePoints
