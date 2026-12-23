/-
The unit of the tensor products of nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Tensoring with the unit

A tensor product with the trivial net is the net itself by removing the scalars, one with the
identity defect of the trivial net is the defect itself, and one with a sector on a line is the
sector itself by removing the unit vector of the line. These are the components of the right
unitors of the three monoidal categories.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_netIso_rightUnit`: for nets.
* `FieldTheoryResults.ConformalNets.existsUnique_defectIso_rightUnit`: for defects.
* `FieldTheoryResults.ConformalNets.exists_sectorHom_rightUnit`: for sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  ConformalNet.TensorUnit.nontrivial_scalarAlgebra instHomCoe ConformalNet.instElementsCoe
  ConformalNet.instElementsRepCoe

section Algebras

variable {M M₁ S T T₁ S₁ : VonNeumannAlgCat.{0}}
  {ι : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg)}
  {ι₁ : NormalStarAlgHom T₁.alg (spatialTensor M₁.alg S₁.alg)}

/-- **A scalar factor can be removed by an isomorphism.** -/
theorem exists_isRightUnitMap [Nontrivial S.space] (hS : IsScalar S.alg)
    (hι : Function.Bijective ι.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom T.alg M.alg,
      Function.Bijective Φ.toStarAlgHom ∧ IsRightUnitMap ι Φ := by
  have hb : Function.Bijective (leftFactorHom M.alg S.alg).toStarAlgHom :=
    ⟨injective_leftFactorHom, surjective_leftFactorHom hS⟩
  obtain ⟨j, hj, hj'⟩ := (leftFactorHom M.alg S.alg).exists_inverse hb
  refine ⟨j.comp ι, (Function.bijective_iff_has_inverse.2
    ⟨leftFactorHom M.alg S.alg, fun w => congrArg (fun f => f w) hj',
      fun w => congrArg (fun f => f w) hj⟩).comp hι,
    fun z x hz => (congrArg j hz).trans (congrArg (fun f => f x) hj), hS, hι⟩

/-- Removing a scalar factor commutes with maps that act factor by factor. -/
theorem IsRightUnitMap.natural {μ : M₁.Elements → M.Elements}
    {m : T₁.Elements → T.Elements}
    (hμ : ∀ z x, ι₁ z = leftFactor _ x → ι (m z) = leftFactor _ (μ x))
    {Φ : NormalStarAlgHom T.alg M.alg} {Φ₁ : NormalStarAlgHom T₁.alg M₁.alg}
    (hΦ : IsRightUnitMap ι Φ) (hΦ₁ : IsRightUnitMap ι₁ Φ₁) (z : T₁.Elements) :
    Φ (m z) = μ (Φ₁ z) := by
  obtain ⟨x, hx⟩ := surjective_leftFactorHom hΦ₁.scalar (ι₁ z)
  rw [hΦ₁.left z x hx.symm]
  exact hΦ.left _ _ (hμ z x hx.symm)

/-- The map that removes a scalar factor is unique. -/
theorem IsRightUnitMap.hom_eq {Φ Ψ : NormalStarAlgHom T.alg M.alg}
    (hΦ : IsRightUnitMap ι Φ) (hΨ : IsRightUnitMap ι Ψ) : Φ = Ψ :=
  NormalStarAlgHom.ext fun z => hΦ.natural (μ := id) (m := id) (fun _ _ h => h) hΨ z

end Algebras

section Operators

variable {H K X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {u : X ≃ₗᵢ[ℂ] HilbertTensor H K} {o : K}

omit [CompleteSpace K] [CompleteSpace X] in
/-- **A line can be removed by a unitary.** -/
theorem exists_isRightUnitOperator (ho : ‖o‖ = 1) (hK : ∀ w : K, ∃ a : ℂ, w = a • o) :
    ∃ c : X ≃ₗᵢ[ℂ] H, IsRightUnitOperator u o c.toLinearIsometry.toContinuousLinearMap := by
  have hoo : inner ℂ o o = (1 : ℂ) := by simp [ho]
  obtain ⟨e, he⟩ := HilbertTensor.exists_isometryEquiv
    (LinearMap.mk₂ ℂ (fun (ξ : H) (w : K) => inner ℂ o w • ξ)
      (fun ξ ξ' w => smul_add _ _ _) (fun c ξ w => smul_comm _ _ _)
      (fun ξ w w' => by rw [inner_add_right, add_smul])
      (fun c ξ w => by rw [inner_smul_right, mul_smul]))
    (fun ξ ξ' w w' => by
      obtain ⟨a, rfl⟩ := hK w
      obtain ⟨b, rfl⟩ := hK w'
      show inner ℂ (inner ℂ o (a • o) • ξ) (inner ℂ o (b • o) • ξ') = _
      simp [inner_smul_left, inner_smul_right, ho]
      ring)
    (dense_univ.mono fun ξ _ => Submodule.subset_span ⟨(ξ, o), by
      show inner ℂ o o • ξ = ξ
      rw [hoo, one_smul]⟩)
  refine ⟨u.trans e, fun ξ => ?_⟩
  show e (u (u.symm (tensorVector ξ o))) = ξ
  rw [u.apply_symm_apply, he]
  show inner ℂ o o • ξ = ξ
  rw [hoo, one_smul]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] in
/-- Removing a line intertwines two representations that act factor by factor. -/
theorem IsRightUnitOperator.intertwines {M S T : VonNeumannAlgCat.{0}}
    {ι : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg)}
    {Φ : NormalStarAlgHom T.alg M.alg} (hΦ : IsRightUnitMap ι Φ)
    {π : M.alg.toStarSubalgebra → (H →L[ℂ] H)} {θ : S.alg.toStarSubalgebra → (K →L[ℂ] K)}
    {f : T.alg.toStarSubalgebra → (X →L[ℂ] X)} {c : X →L[ℂ] H} (hK : ∀ w : K, ∃ a : ℂ, w = a • o)
    (hc : IsRightUnitOperator u o c)
    (hu : ∀ z v, (∀ x, ι z = leftFactor _ x → u (f z v) = leftAmp (π x) (u v)) ∧
      ∀ y, ι z = rightFactor _ y → u (f z v) = rightAmp (θ y) (u v))
    (z : T.alg.toStarSubalgebra) : c ∘L f z = π (Φ z) ∘L c := by
  obtain ⟨x, hx⟩ := surjective_leftFactorHom hΦ.scalar (ι z)
  rw [hΦ.left z x hx.symm]
  have key : (c ∘L f z) ∘L u.symm.toLinearIsometry.toContinuousLinearMap =
      (π x ∘L c) ∘L u.symm.toLinearIsometry.toContinuousLinearMap :=
    HilbertTensor.ext fun ξ w => by
      obtain ⟨a, rfl⟩ := hK w
      show c (f z (u.symm (tensorVector ξ (a • o)))) = π x (c (u.symm (tensorVector ξ (a • o))))
      rw [show f z (u.symm (tensorVector ξ (a • o))) = u.symm (tensorVector (π x ξ) (a • o)) from
        u.injective (by rw [(hu z _).1 x hx.symm, u.apply_symm_apply, u.apply_symm_apply,
          leftAmp_tensorVector])]
      simp only [tensorVector_smul, map_smul, hc _]
  refine ContinuousLinearMap.ext fun v => ?_
  have h := DFunLike.congr_fun key (u v)
  change c (f z (u.symm (u v))) = π x (c (u.symm (u v))) at h
  rwa [u.symm_apply_apply] at h

end Operators

variable {A B P Q : Net}

/-- **Exactly one isomorphism removes the trivial net** from a tensor product with it. -/
theorem existsUnique_netIso_rightUnit (τ : Net.TensorProduct A Net.trivial P) :
    ∃! γ : NetIso P A, ∀ I, IsRightUnitMap (τ.iso I) (γ.hom I) := by
  choose γ hγ hγ' using fun I => exists_isRightUnitMap (S := scalarAlgebra)
    ConformalNet.TensorUnit.isScalar_scalarAlgebra (τ.bijective I)
  refine ⟨⟨γ, hγ, fun {I J} f z => IsRightUnitMap.natural (τ.map_left f) (hγ' J) (hγ' I) z⟩, hγ',
    fun δ hδ => NetIso.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (P.alg I).alg (A.alg I).alg => Φ z)
    ((hδ I).hom_eq (hγ' I))

variable {τ : Net.TensorProduct A Net.trivial P} {σ : Net.TensorProduct B Net.trivial Q}
  {γ : NetIso P A} {δ : NetIso Q B} {D : BicolouredNet A B} {F : BicolouredNet P Q}

/-- **Exactly one isomorphism removes the trivial defect**, over the removals of the trivial
net. -/
theorem existsUnique_defectIso_rightUnit
    (φ : BicolouredNet.TensorProduct τ σ D (BicolouredNet.identity Net.trivial) F)
    (hγ : ∀ I, IsRightUnitMap (τ.iso I) (γ.hom I))
    (hδ : ∀ I, IsRightUnitMap (σ.iso I) (δ.hom I)) :
    ∃! η : DefectIsoOver γ δ F D, ∀ I, IsRightUnitMap (φ.iso I) (η.hom I) := by
  choose η hη hη' using fun I => exists_isRightUnitMap (S := scalarAlgebra)
    ConformalNet.TensorUnit.isScalar_scalarAlgebra (φ.bijective I)
  refine ⟨⟨η, hη, fun {I J} f z => IsRightUnitMap.natural (φ.map_left f) (hη' J) (hη' I) z,
    fun {K I} g z => IsRightUnitMap.natural (φ.white_left g) (hη' I) (hγ K) z,
    fun {K I} g z => IsRightUnitMap.natural (φ.black_left g) (hη' I) (hδ K) z⟩, hη',
    fun θ hθ => DefectIsoOver.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (F.alg I).alg (D.alg I).alg => Φ z)
    ((hθ I).hom_eq (hη' I))

/-- **The right unitor on sectors**: removing a line on which a sector of the trivial identity
defect lives is a morphism of sectors over the removals of the trivial net and defect. -/
theorem exists_sectorHom_rightUnit {X Z : SectorObj}
    {K : DefectSector (Defect.identity FiniteNet.trivial) (Defect.identity FiniteNet.trivial)}
    {o : K.sector.space} (ho : ‖o‖ = 1) (hK : ∀ w, ∃ a : ℂ, w = a • o)
    {τ : Net.TensorProduct X.src.net FiniteNet.trivial.net Z.src.net}
    {σ : Net.TensorProduct X.tgt.net FiniteNet.trivial.net Z.tgt.net}
    {φ : BicolouredNet.TensorProduct τ σ X.upper.net (Defect.identity FiniteNet.trivial).net
      Z.upper.net}
    {ψ : BicolouredNet.TensorProduct τ σ X.lower.net (Defect.identity FiniteNet.trivial).net
      Z.lower.net}
    {u : Z.sector.sector.space ≃ₗᵢ[ℂ] HilbertTensor X.sector.sector.space K.sector.space}
    (hu : Sector.IsTensor φ ψ X.sector.sector K.sector Z.sector.sector u) :
    ∃ c : SectorHom Z X,
      (∀ I, IsRightUnitMap (τ.iso I) (c.src.hom I)) ∧
      (∀ I, IsRightUnitMap (σ.iso I) (c.tgt.hom I)) ∧
      (∀ I, IsRightUnitMap (φ.iso I) (c.upper.hom I)) ∧
      (∀ I, IsRightUnitMap (ψ.iso I) (c.lower.hom I)) ∧
      IsRightUnitOperator u o c.toCLM := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_netIso_rightUnit τ
  obtain ⟨δ, hδ, -⟩ := existsUnique_netIso_rightUnit σ
  obtain ⟨η, hη, -⟩ := existsUnique_defectIso_rightUnit φ hγ hδ
  obtain ⟨θ, hθ, -⟩ := existsUnique_defectIso_rightUnit ψ hγ hδ
  obtain ⟨c, hc⟩ := exists_isRightUnitOperator (u := u) ho hK
  refine ⟨⟨γ, δ, η, θ, c.toLinearIsometry.toContinuousLinearMap, fun J h z => ?_,
    fun J h z => ?_, fun I h z => ?_, fun I h z => ?_⟩, hγ, hδ, hη, hθ, hc⟩
  · exact IsRightUnitOperator.intertwines (hγ J) hK hc (hu.1 J h) z
  · exact IsRightUnitOperator.intertwines (hδ J) hK hc (hu.2.1 J h) z
  · exact IsRightUnitOperator.intertwines (hη I) hK hc (hu.2.2.1 I h) z
  · exact IsRightUnitOperator.intertwines (hθ I) hK hc (hu.2.2.2 I h) z

end FieldTheoryResults.ConformalNets
