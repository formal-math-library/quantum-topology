/-
Tor independence when the first of two loci is a piece of a divisor.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor

/-!
# Tor independence when the first of two loci is a piece of a divisor

Let ideals cut out loci on `R ⊗ P` and on `P ⊗ Q`, the first being a localisation of the zeros of
one regular element of `P`, regular also on the ring of the second.  Then on `P ⊗ (R ⊗ Q)` the
rings of the two pulled back loci are Tor-independent: either may be resolved.

## Main results

* `CautisKamnitzer.firstPairHom_flat`
* `CautisKamnitzer.exists_resolution_exactAt_tensorRight_first`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CautisKamnitzer

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q]

/-- The triple product is flat over the first two factors. -/
theorem firstPairHom_flat : (firstPairHom R P Q).toRingHom.Flat := by
  let e : (R ⊗[ℂ] P) ⊗[ℂ] Q ≃ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm ℂ R P) AlgEquiv.refl).trans
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ P R Q)
  have h : (firstPairHom R P Q).toRingHom = e.toAlgHom.toRingHom.comp
      (algebraMap (R ⊗[ℂ] P) ((R ⊗[ℂ] P) ⊗[ℂ] Q)) := by
    refine congrArg AlgHom.toRingHom (show firstPairHom R P Q =
      e.toAlgHom.comp Algebra.TensorProduct.includeLeft from ?_)
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_) <;>
      simp [e, firstPairHom, Algebra.TensorProduct.one_def]
  rw [h]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp (RingHom.Flat.of_bijective e.bijective)

/-- The second pulled back locus is extended from its ring along the middle functions. -/
theorem nonempty_restrictScalars_firstPairHom_iso (I : Ideal (P ⊗[ℂ] Q)) :
    Nonempty ((ModuleCat.restrictScalars (firstPairHom R P Q).toRingHom).obj
        (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I.map (secondPairHom R P Q).toRingHom)) ≅
      (ModuleCat.extendScalars (Algebra.TensorProduct.includeRight :
        P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).obj
          (ModuleCat.of P ((P ⊗[ℂ] Q) ⧸ I))) := by
  let J := I.map (secondPairHom R P Q).toRingHom
  let π : P ⊗[ℂ] Q →ₐ[ℂ] (P ⊗[ℂ] Q) ⧸ I := IsScalarTower.toAlgHom ℂ _ _
  let a := (quotientHom J).comp (firstPairHom R P Q)
  let b₀ := (quotientHom J).comp (secondPairHom R P Q)
  let b : ((P ⊗[ℂ] Q) ⧸ I) →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
    Ideal.Quotient.liftₐ I b₀ fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
  let χ := π.comp Algebra.TensorProduct.includeLeft
  have halg : χ.toRingHom.toAlgebra = (inferInstance : Algebra P ((P ⊗[ℂ] Q) ⧸ I)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  refine (nonempty_restrictScalars_iso_of_pushout (A := R ⊗[ℂ] P) (B := (P ⊗[ℂ] Q) ⧸ I)
    (C := (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J) Algebra.TensorProduct.includeRight
    (π.comp Algebra.TensorProduct.includeLeft) a b
    (AlgHom.ext fun p => congrArg (quotientHom J) (by simp [secondPairHom, firstPairHom]))
    (fun D _ _ a' b' h => ?_) fun θ ha hb => ?_).map fun i => (Iso.refl _ ≪≫ i) ≪≫
      (ModuleCat.extendScalars _).mapIso (eqToIso
        (congrArg (fun al : Algebra P ((P ⊗[ℂ] Q) ⧸ I) =>
          @ModuleCat.of P _ ((P ⊗[ℂ] Q) ⧸ I) _ al.toModule) halg))
  · let ψ : P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] D :=
      Algebra.TensorProduct.productMap (a'.comp Algebra.TensorProduct.includeRight)
        (Algebra.TensorProduct.productMap (a'.comp Algebra.TensorProduct.includeLeft)
          ((b'.comp π).comp Algebra.TensorProduct.includeRight))
    have h₁ : ψ.comp (secondPairHom R P Q) = b'.comp π := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
      · simpa [ψ, secondPairHom, ← Algebra.TensorProduct.one_def] using DFunLike.congr_fun h x
      · simp [ψ, secondPairHom, ← Algebra.TensorProduct.one_def]
    have h₂ : ψ.comp (firstPairHom R P Q) = a' := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_) <;>
        simp [ψ, firstPairHom, ← Algebra.TensorProduct.one_def]
    refine ⟨Ideal.Quotient.liftₐ J ψ fun x hx => RingHom.mem_ker.1 <| (Ideal.map_le_iff_le_comap
      (K := RingHom.ker ψ.toRingHom)).2 (fun r hr => (DFunLike.congr_fun h₁ r).trans
        ((congrArg b' (Ideal.Quotient.eq_zero_iff_mem.2 hr)).trans (map_zero b'))) hx,
      AlgHom.ext fun x => DFunLike.congr_fun h₂ x, AlgHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h₁ x
  show θ = AlgHom.id ℂ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J)
  refine algHom_ext_triple (R := R) (P := P) (Q := Q) (J := J) (A := (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J)
    (θ := θ) ?_ ?_ ?_
  · refine AlgHom.ext fun p => ?_
    simpa [a, quotientMid, firstPairHom, Algebra.TensorProduct.one_def] using
      DFunLike.congr_fun ha (1 ⊗ₜ p)
  · refine AlgHom.ext fun r => ?_
    simpa [a, quotientFst, firstPairHom, ← Algebra.TensorProduct.one_def] using
      DFunLike.congr_fun ha (r ⊗ₜ 1)
  · refine AlgHom.ext fun q => ?_
    have e : secondPairHom R P Q (1 ⊗ₜ q) = 1 ⊗ₜ (1 ⊗ₜ q) := by
      simp [secondPairHom, ← Algebra.TensorProduct.one_def]
    show θ (quotientHom J (1 ⊗ₜ (1 ⊗ₜ q))) = quotientHom J (1 ⊗ₜ (1 ⊗ₜ q))
    rw [← e]
    exact DFunLike.congr_fun hb (π (1 ⊗ₜ q))

/-- **Tor independence**: the first locus is a localisation of the zeros of a regular element
which is regular on the second. -/
theorem exists_resolution_exactAt_tensorRight_first {I₁ : Ideal (R ⊗[ℂ] P)}
    {I₂ : Ideal (P ⊗[ℂ] Q)} {e h : P} (he : IsSMulRegular P e)
    (h₁ : IsAwayPiece (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
      (Ideal.span {e}) h I₁)
    (he₂ : IsSMulRegular ((P ⊗[ℂ] Q) ⧸ I₂) (Ideal.Quotient.mk I₂ (e ⊗ₜ[ℂ] (1 : Q)))) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n := by
  let M := ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
    ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom)
  let F := projectiveResolution M
  let π : F.cochainComplex ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M := F.π'
  have hπ : QuasiIso π := inferInstanceAs (QuasiIso F.π')
  refine ⟨F.cochainComplex, inferInstance, CochainComplex.flat_cochainComplex F, π, hπ,
    fun n hn => CochainComplex.exactAt_tensorRight_swap (CochainComplex.flat_cochainComplex F) π
      fun H _ hH σ hσ => ?_⟩
  obtain ⟨eN⟩ := nonempty_restrictScalars_firstPairHom_iso (R := R) I₂
  let i : P →+* R ⊗[ℂ] P :=
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
  have hi : i.Flat := by
    have h : i = (Algebra.TensorProduct.comm ℂ P R).toAlgHom.toRingHom.comp
        (algebraMap P (P ⊗[ℂ] R)) := RingHom.ext fun p => by simp [i]
    rw [h]
    exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp
      (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm ℂ P R).bijective)
  let N₀ := ModuleCat.of (R ⊗[ℂ] P) ((R ⊗[ℂ] P) ⧸ I₁)
  let := (firstPairHom R P Q).toRingHom.toAlgebra
  let eM : (ModuleCat.extendScalars (firstPairHom R P Q).toRingHom).obj N₀ ≅ M :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (P ⊗[ℂ] (R ⊗[ℂ] Q))
      I₁).toLinearEquiv.symm).toModuleIso
  refine (CochainComplex.exactAt_tensorRight_of_baseChanges firstPairHom_flat hi eN hH σ
    (N₀ := N₀) fun G hG₀ hG ρ hρ => ?_).of_iso
      ((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso eM) _).app _)
  -- the functions of the first locus are the zeros of `e` with `h` inverted
  obtain ⟨j, hjs, hj, hjk⟩ := h₁.exists_localization_quotient
  let T := Localization.Away h
  let g : ModuleCat.of P T ⟶ (ModuleCat.restrictScalars i).obj N₀ := ModuleCat.ofHom
    (Y := ((ModuleCat.restrictScalars i).obj N₀ : ModuleCat P))
    { toFun := fun t => j t
      map_add' := map_add j
      map_smul' := fun p t => by
        rw [Algebra.smul_def, map_mul, hj]
        exact (Algebra.smul_def (i p) (j t)).symm }
  have heT : IsSMulRegular T e := (TensorProduct.rid P T).isSMulRegular_congr e |>.1 (he.lTensor T)
  have heB : IsSMulRegular ((P ⊗[ℂ] Q) ⧸ I₂) e := fun x y hxy => he₂ <| by
    have key (z : (P ⊗[ℂ] Q) ⧸ I₂) : Ideal.Quotient.mk I₂ (e ⊗ₜ[ℂ] (1 : Q)) • z = e • z :=
      (Algebra.smul_def e z).symm
    exact (key x).trans (hxy.trans (key y).symm)
  exact CochainComplex.exactAt_tensorRight_of_regular
    (M := ModuleCat.of P ((P ⊗[ℂ] Q) ⧸ I₂)) g hjs hjk heT (heB.lTensor T) hG ρ hn

end CautisKamnitzer

end
