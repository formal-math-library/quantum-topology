/-
The exchange of the two factors of tensor products of nets, defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over
import Canon.Lemmas.VonNeumann.SpatialTensor.Swap

/-!
# The symmetry of the tensor products of nets, defects and sectors

Tensor products in the two orders are isomorphic by the exchange of the factors: nets by exactly
one such isomorphism, defects by exactly one over it, and sectors by the exchange of the two
Hilbert spaces. These are the components of the symmetry of the three monoidal categories.

## Main results

* `FieldTheoryResults.ConformalNets.isExchangeMap_iff`: the exchange is conjugation with a unitary.
* `FieldTheoryResults.ConformalNets.existsUnique_netIso_exchange`: for nets.
* `FieldTheoryResults.ConformalNets.existsUnique_defectIso_exchange`: for defects.
* `FieldTheoryResults.ConformalNets.exists_sectorHom_exchange`: for sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Algebras

variable {M N R R' M₁ N₁ R₁ R₁' : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
  {e' : NormalStarAlgHom R'.alg (spatialTensor N.alg M.alg)}
  {e₁ : NormalStarAlgHom R₁.alg (spatialTensor M₁.alg N₁.alg)}
  {e₁' : NormalStarAlgHom R₁'.alg (spatialTensor N₁.alg M₁.alg)}

/-- **Products in the two orders are isomorphic by the exchange of factors.** -/
theorem exists_isExchangeMap (he : Function.Bijective e.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom R.alg R'.alg,
      Function.Bijective Φ.toStarAlgHom ∧ IsExchangeMap e e' Φ := by
  obtain ⟨ι, hι, hι'⟩ := e'.exists_inverse he'
  have hforth : ∀ w, e' (ι w) = w := fun w => congrArg (fun f => f w) hι'
  refine ⟨ι.comp ((exchangeHom M.alg N.alg).comp e), ?_, fun z x hz => ?_, fun z y hz => ?_,
    he, he'⟩
  · exact (Function.bijective_iff_has_inverse.2
      ⟨e', fun w => hforth w, fun w => congrArg (fun f => f w) hι⟩).comp
      ((bijective_exchangeHom M.alg N.alg).comp he)
  · exact (hforth _).trans ((congrArg (exchangeHom M.alg N.alg) hz).trans
      (exchangeHom_leftFactor x))
  · exact (hforth _).trans ((congrArg (exchangeHom M.alg N.alg) hz).trans
      (exchangeHom_rightFactor y))

/-- Exchanges commute with maps that act factor by factor. -/
theorem IsExchangeMap.natural {p : Prop} (he₁ : Function.Bijective e₁.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) {μ : M₁.Elements → M.Elements}
    {ν : N₁.Elements → N.Elements} {m : R₁.Elements →ₗ[ℂ] R.Elements}
    {m' : R₁'.Elements →ₗ[ℂ] R'.Elements} (hm : IsOrientedHom p m) (hm' : IsOrientedHom p m')
    (hμ : (∀ z x, e₁ z = leftFactor _ x → e (m z) = leftFactor _ (μ x)) ∧
      ∀ z y, e₁ z = rightFactor _ y → e (m z) = rightFactor _ (ν y))
    (hμ' : (∀ z y, e₁' z = leftFactor _ y → e' (m' z) = leftFactor _ (ν y)) ∧
      ∀ z x, e₁' z = rightFactor _ x → e' (m' z) = rightFactor _ (μ x))
    {Φ : NormalStarAlgHom R.alg R'.alg} {Φ₁ : NormalStarAlgHom R₁.alg R₁'.alg}
    (hΦ : IsExchangeMap e e' Φ) (hΦ₁ : IsExchangeMap e₁ e₁' Φ₁) (z : R₁.Elements) :
    Φ (m z) = m' (Φ₁ z) := by
  refine LinearMap.congr_fun (((IsOrientedHom.of_hom (M := R) (N := R') Φ).comp hm
    ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩).ext_of_tensor
    (hm'.comp (IsOrientedHom.of_hom (M := R₁) (N := R₁') Φ₁)
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩) e₁ he₁
    (fun z x hz => he'.1 ?_) fun z y hz => he'.1 ?_) z
  · exact (hΦ.1 _ _ (hμ.1 z x hz)).trans (hμ'.2 _ _ (hΦ₁.1 z x hz)).symm
  · exact (hΦ.2 _ _ (hμ.2 z y hz)).trans (hμ'.1 _ _ (hΦ₁.2 z y hz)).symm

/-- The exchange is unique. -/
theorem IsExchangeMap.hom_eq (he : Function.Bijective e.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) {Φ Ψ : NormalStarAlgHom R.alg R'.alg}
    (hΦ : IsExchangeMap e e' Φ) (hΨ : IsExchangeMap e e' Ψ) : Φ = Ψ :=
  NormalStarAlgHom.ext fun z => hΦ.natural he he' (μ := id) (ν := id)
    (IsOrientedHom.of_hom (M := R) (N := R) (NormalStarAlgHom.id R.alg))
    (IsOrientedHom.of_hom (M := R') (N := R') (NormalStarAlgHom.id R'.alg))
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩ hΨ z

/-- **The exchange of the factors** is conjugation with the unitary that exchanges the two Hilbert
spaces. -/
theorem isExchangeMap_iff {Φ : NormalStarAlgHom R.alg R'.alg} : IsExchangeMap e e' Φ ↔
    Function.Bijective e.toStarAlgHom ∧ Function.Bijective e'.toStarAlgHom ∧
      ∀ z ξ, (e' (Φ z)).1 (comm M.space N.space ξ) = comm M.space N.space ((e z).1 ξ) := by
  have h1 : (∀ z, e' (Φ z) = exchangeHom M.alg N.alg (e z)) ↔
      ∀ z ξ, (e' (Φ z)).1 (comm M.space N.space ξ) = comm M.space N.space ((e z).1 ξ) := by
    refine forall_congr' fun z => Subtype.ext_iff.trans (ContinuousLinearMap.ext_iff.trans
      ((comm M.space N.space).surjective.forall.trans (forall_congr' fun ξ => ?_)))
    show _ = (comm M.space N.space).conjStarAlgEquiv (e z).1 _ ↔ _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← h1]
  refine ⟨fun h => ⟨h.source, h.target, fun z => ?_⟩, fun ⟨he, he', h⟩ =>
    ⟨fun z x hz => ?_, fun z y hz => ?_, he, he'⟩⟩
  · let P : VonNeumannAlgCat.{0} := ⟨_, spatialTensor N.alg M.alg⟩
    let i : NormalStarAlgHom P.alg (spatialTensor N.alg M.alg) := NormalStarAlgHom.id _
    have h2 : IsExchangeMap e i (e'.comp Φ) := ⟨h.left, h.right, h.source, Function.bijective_id⟩
    have h3 : IsExchangeMap e i ((exchangeHom M.alg N.alg).comp e) :=
      ⟨fun z x hz => (congrArg (exchangeHom M.alg N.alg) hz).trans (exchangeHom_leftFactor x),
        fun z y hz => (congrArg (exchangeHom M.alg N.alg) hz).trans (exchangeHom_rightFactor y),
        h.source, Function.bijective_id⟩
    exact congrArg (fun f : NormalStarAlgHom R.alg P.alg => f z)
      (h2.hom_eq h.source Function.bijective_id h3)
  · rw [h, hz, exchangeHom_leftFactor]
  · rw [h, hz, exchangeHom_rightFactor]

end Algebras

section Operators

variable {H K X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {U : X ≃ₗᵢ[ℂ] HilbertTensor H K} {U' : Y ≃ₗᵢ[ℂ] HilbertTensor K H}

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace Y] in
/-- **The exchange operator exists, and is a unitary.** -/
theorem exists_isExchangeOperator :
    ∃ c : X ≃ₗᵢ[ℂ] Y, IsExchangeOperator U U' c.toLinearIsometry.toContinuousLinearMap :=
  ⟨(U.trans (comm H K)).trans U'.symm, fun ξ η => by
    show U' (U'.symm (comm H K (U (U.symm (tensorVector ξ η))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      comm_tensorVector]⟩

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace X] [CompleteSpace Y] in
/-- The exchange operator carries an action on either factor to the action on the other one. -/
theorem IsExchangeOperator.comp_eq {c : X →L[ℂ] Y} (hc : IsExchangeOperator U U' c)
    {s : H →L[ℂ] H} {t : K →L[ℂ] K} {f : X →L[ℂ] X} {g : Y →L[ℂ] Y}
    (h : ((∀ v, U (f v) = leftAmp s (U v)) ∧ ∀ w, U' (g w) = rightAmp s (U' w)) ∨
      ((∀ v, U (f v) = rightAmp t (U v)) ∧ ∀ w, U' (g w) = leftAmp t (U' w))) :
    c ∘L f = g ∘L c := by
  have key : U'.toLinearIsometry.toContinuousLinearMap ∘L (c ∘L f) ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap =
      U'.toLinearIsometry.toContinuousLinearMap ∘L (g ∘L c) ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap := HilbertTensor.ext fun ξ η => by
    show U' (c (f (U.symm (tensorVector ξ η)))) = U' (g (c (U.symm (tensorVector ξ η))))
    rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩
    · rw [show f (U.symm (tensorVector ξ η)) = U.symm (tensorVector (s ξ) η) from
        U.injective (by rw [hf, U.apply_symm_apply, U.apply_symm_apply, leftAmp_tensorVector]),
        hc, hg, hc, rightAmp_tensorVector]
    · rw [show f (U.symm (tensorVector ξ η)) = U.symm (tensorVector ξ (t η)) from
        U.injective (by rw [hf, U.apply_symm_apply, U.apply_symm_apply, rightAmp_tensorVector]),
        hc, hg, hc, leftAmp_tensorVector]
  refine ContinuousLinearMap.ext fun v => U'.injective ?_
  have h' := DFunLike.congr_fun key (U v)
  change U' (c (f (U.symm (U v)))) = U' (g (c (U.symm (U v)))) at h'
  rwa [U.symm_apply_apply] at h'

omit [CompleteSpace H] [CompleteSpace K] in
/-- The exchange operator intertwines two representations of products in the two orders that act
factor by factor. -/
theorem IsExchangeOperator.intertwines {M N R R' : VonNeumannAlgCat.{0}}
    {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
    {e' : NormalStarAlgHom R'.alg (spatialTensor N.alg M.alg)}
    (he : Function.Bijective e.toStarAlgHom) {Φ : NormalStarAlgHom R.alg R'.alg}
    (hΦ : IsExchangeMap e e' Φ) {π : M.alg.toStarSubalgebra → (H →L[ℂ] H)}
    {θ : N.alg.toStarSubalgebra → (K →L[ℂ] K)}
    (f : R.alg.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X)) (hf : IsNormalMap fun z => f z)
    (g : R'.alg.toStarSubalgebra →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hg : IsNormalMap fun z => g z)
    {c : X →L[ℂ] Y} (hc : IsExchangeOperator U U' c)
    (hU : ∀ z v, (∀ x, e z = leftFactor _ x → U (f z v) = leftAmp (π x) (U v)) ∧
      ∀ y, e z = rightFactor _ y → U (f z v) = rightAmp (θ y) (U v))
    (hU' : ∀ z v, (∀ y, e' z = leftFactor _ y → U' (g z v) = leftAmp (θ y) (U' v)) ∧
      ∀ x, e' z = rightFactor _ x → U' (g z v) = rightAmp (π x) (U' v))
    (z : R.alg.toStarSubalgebra) : c ∘L f z = g (Φ z) ∘L c :=
  comp_eq_comp_of_factors e he f hf (g.comp Φ.toStarAlgHom) (hg.comp Φ) c
    (fun z x hz => hc.comp_eq (t := 1) (.inl
      ⟨fun v => (hU z v).1 x hz, fun w => (hU' _ w).2 x (hΦ.1 z x hz)⟩))
    (fun z y hz => hc.comp_eq (s := 1) (.inr
      ⟨fun v => (hU z v).2 y hz, fun w => (hU' _ w).1 y (hΦ.2 z y hz)⟩)) z

end Operators

variable {A A' P P' B B' Q Q' : Net}

/-- **Exactly one isomorphism of nets exchanges the factors of two tensor products.** -/
theorem existsUnique_netIso_exchange (τ : Net.TensorProduct A A' P)
    (τ' : Net.TensorProduct A' A P') :
    ∃! γ : NetIso P P', ∀ I, IsExchangeMap (τ.iso I) (τ'.iso I) (γ.hom I) := by
  choose γ hγ hγ' using fun I => exists_isExchangeMap (τ.bijective I) (τ'.bijective I)
  refine ⟨⟨γ, hγ, fun {I J} f z => IsExchangeMap.natural (τ.bijective I) (τ'.bijective J)
    (P.isOrientedHom f) (P'.isOrientedHom f) ⟨τ.map_left f, τ.map_right f⟩
    ⟨τ'.map_left f, τ'.map_right f⟩ (hγ' J) (hγ' I) z⟩, hγ',
    fun δ hδ => NetIso.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (P.alg I).alg (P'.alg I).alg => Φ z)
    ((hδ I).hom_eq (τ.bijective I) (τ'.bijective I) (hγ' I))

variable {τ : Net.TensorProduct A A' P} {τ' : Net.TensorProduct A' A P'}
  {σ : Net.TensorProduct B B' Q} {σ' : Net.TensorProduct B' B Q'}
  {γ : NetIso P P'} {δ : NetIso Q Q'}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {F : BicolouredNet P Q}
  {F' : BicolouredNet P' Q'}

/-- **Exactly one isomorphism of defects exchanges the factors**, over the exchanges of their
nets. -/
theorem existsUnique_defectIso_exchange (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (φ' : BicolouredNet.TensorProduct τ' σ' D' D F')
    (hγ : ∀ I, IsExchangeMap (τ.iso I) (τ'.iso I) (γ.hom I))
    (hδ : ∀ I, IsExchangeMap (σ.iso I) (σ'.iso I) (δ.hom I)) :
    ∃! η : DefectIsoOver γ δ F F', ∀ I, IsExchangeMap (φ.iso I) (φ'.iso I) (η.hom I) := by
  choose η hη hη' using fun I => exists_isExchangeMap (φ.bijective I) (φ'.bijective I)
  refine ⟨⟨η, hη, fun {I J} f z => IsExchangeMap.natural (φ.bijective I) (φ'.bijective J)
      (F.map_oriented f) (F'.map_oriented f) ⟨φ.map_left f, φ.map_right f⟩
      ⟨φ'.map_left f, φ'.map_right f⟩ (hη' J) (hη' I) z,
    fun {K I} g z => IsExchangeMap.natural (τ.bijective K) (φ'.bijective I)
      (F.white_oriented g) (F'.white_oriented g) ⟨φ.white_left g, φ.white_right g⟩
      ⟨φ'.white_left g, φ'.white_right g⟩ (hη' I) (hγ K) z,
    fun {K I} g z => IsExchangeMap.natural (σ.bijective K) (φ'.bijective I)
      (F.black_oriented g) (F'.black_oriented g) ⟨φ.black_left g, φ.black_right g⟩
      ⟨φ'.black_left g, φ'.black_right g⟩ (hη' I) (hδ K) z⟩, hη',
    fun θ hθ => DefectIsoOver.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (F.alg I).alg (F'.alg I).alg => Φ z)
    ((hθ I).hom_eq (φ.bijective I) (φ'.bijective I) (hη' I))

/-- **The symmetry on sectors**: the exchange of the two spaces is a morphism of sectors over the
exchanges of nets and defects. -/
theorem exists_sectorHom_exchange {X X' Z Z' : SectorObj}
    {τ : Net.TensorProduct X.src.net X'.src.net Z.src.net}
    {σ : Net.TensorProduct X.tgt.net X'.tgt.net Z.tgt.net}
    {τ' : Net.TensorProduct X'.src.net X.src.net Z'.src.net}
    {σ' : Net.TensorProduct X'.tgt.net X.tgt.net Z'.tgt.net}
    {φ : BicolouredNet.TensorProduct τ σ X.upper.net X'.upper.net Z.upper.net}
    {ψ : BicolouredNet.TensorProduct τ σ X.lower.net X'.lower.net Z.lower.net}
    {φ' : BicolouredNet.TensorProduct τ' σ' X'.upper.net X.upper.net Z'.upper.net}
    {ψ' : BicolouredNet.TensorProduct τ' σ' X'.lower.net X.lower.net Z'.lower.net}
    {U : Z.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X.sector.sector.space X'.sector.sector.space}
    {U' : Z'.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X'.sector.sector.space X.sector.sector.space}
    (hU : Sector.IsTensor φ ψ X.sector.sector X'.sector.sector Z.sector.sector U)
    (hU' : Sector.IsTensor φ' ψ' X'.sector.sector X.sector.sector Z'.sector.sector U') :
    ∃ c : SectorHom Z Z',
      (∀ I, IsExchangeMap (τ.iso I) (τ'.iso I) (c.src.hom I)) ∧
      (∀ I, IsExchangeMap (σ.iso I) (σ'.iso I) (c.tgt.hom I)) ∧
      (∀ I, IsExchangeMap (φ.iso I) (φ'.iso I) (c.upper.hom I)) ∧
      (∀ I, IsExchangeMap (ψ.iso I) (ψ'.iso I) (c.lower.hom I)) ∧
      IsExchangeOperator U U' c.toCLM := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_netIso_exchange τ τ'
  obtain ⟨δ, hδ, -⟩ := existsUnique_netIso_exchange σ σ'
  obtain ⟨η, hη, -⟩ := existsUnique_defectIso_exchange φ φ' hγ hδ
  obtain ⟨θ, hθ, -⟩ := existsUnique_defectIso_exchange ψ ψ' hγ hδ
  obtain ⟨c, hc⟩ := exists_isExchangeOperator (U := U) (U' := U')
  refine ⟨⟨γ, δ, η, θ, c.toLinearIsometry.toContinuousLinearMap, fun J h z => ?_,
    fun J h z => ?_, fun I h z => ?_, fun I h z => ?_⟩, hγ, hδ, hη, hθ, hc⟩
  · exact IsExchangeOperator.intertwines (τ.bijective J) (hγ J) _
      (Z.sector.sector.white_normal J h) _ (Z'.sector.sector.white_normal J h) hc (hU.1 J h)
      (hU'.1 J h) z
  · exact IsExchangeOperator.intertwines (σ.bijective J) (hδ J) _
      (Z.sector.sector.black_normal J h) _ (Z'.sector.sector.black_normal J h) hc (hU.2.1 J h)
      (hU'.2.1 J h) z
  · exact IsExchangeOperator.intertwines (φ.bijective I) (hη I) _
      (Z.sector.sector.upper_normal I h) _ (Z'.sector.sector.upper_normal I h) hc
      (hU.2.2.1 I h) (hU'.2.2.1 I h) z
  · exact IsExchangeOperator.intertwines (ψ.bijective I) (hθ I) _
      (Z.sector.sector.lower_normal I h) _ (Z'.sector.sector.lower_normal I h) hc
      (hU.2.2.2 I h) (hU'.2.2.2 I h) z

end FieldTheoryResults.ConformalNets
