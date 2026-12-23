/-
Tensor products of isomorphisms of nets and defects and of morphisms of sectors over them.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws
import Canon.Lemmas.ConformalNet.TensorDefect

/-!
# Tensor products of morphisms over isomorphisms

Two isomorphisms of nets have exactly one tensor product between any tensor products of their
nets, and so do two isomorphisms of defects over them. Two morphisms of sectors over such
isomorphisms have exactly one tensor product over the tensor products. This is the action on
morphisms of the tensor product on the three categories of nets, defects and sectors.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_netIso_tensor`: isomorphisms of nets.
* `FieldTheoryResults.ConformalNets.existsUnique_defectIso_tensor`: isomorphisms of defects.
* `FieldTheoryResults.ConformalNets.exists_sectorHom_tensor`: morphisms of sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Factors

variable {M N R M' N' R' M₁ N₁ R₁ M₁' N₁' R₁' : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
  {e' : NormalStarAlgHom R'.alg (spatialTensor M'.alg N'.alg)}
  {e₁ : NormalStarAlgHom R₁.alg (spatialTensor M₁.alg N₁.alg)}
  {e₁' : NormalStarAlgHom R₁'.alg (spatialTensor M₁'.alg N₁'.alg)}

/-- A tensor product of homomorphisms acts on each factor. -/
theorem IsTensorMap.on_factors {ρ : NormalStarAlgHom M.alg M'.alg}
    {θ : NormalStarAlgHom N.alg N'.alg} {Φ : NormalStarAlgHom R.alg R'.alg}
    (h : IsTensorMap e e' ρ θ Φ) :
    (∀ z x, e z = leftFactor _ x → e' (Φ z) = leftFactor _ (ρ x)) ∧
      ∀ z y, e z = rightFactor _ y → e' (Φ z) = rightFactor _ (θ y) :=
  ⟨h.left, h.right⟩

/-- The tensor product of two identities is the identity. -/
theorem IsTensorMap.id (he : Function.Bijective e.toStarAlgHom) :
    IsTensorMap e e (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) :=
  ⟨fun _ _ h => h, fun _ _ h => h, he, he⟩

/-- Composites of tensor products of homomorphisms are tensor products. -/
theorem IsTensorMap.comp {M'' N'' R'' : VonNeumannAlgCat.{0}}
    {e'' : NormalStarAlgHom R''.alg (spatialTensor M''.alg N''.alg)}
    {ρ : NormalStarAlgHom M.alg M'.alg} {θ : NormalStarAlgHom N.alg N'.alg}
    {Φ : NormalStarAlgHom R.alg R'.alg} {ρ' : NormalStarAlgHom M'.alg M''.alg}
    {θ' : NormalStarAlgHom N'.alg N''.alg} {Φ' : NormalStarAlgHom R'.alg R''.alg}
    (h : IsTensorMap e e' ρ θ Φ) (h' : IsTensorMap e' e'' ρ' θ' Φ') :
    IsTensorMap e e'' (ρ'.comp ρ) (θ'.comp θ) (Φ'.comp Φ) :=
  ⟨fun z x hz => h'.1 _ _ (h.1 z x hz), fun z y hz => h'.2 _ _ (h.2 z y hz), h.source, h'.target⟩

/-- The tensor product of two homomorphisms is unique. -/
theorem IsTensorMap.hom_eq (he : Function.Bijective e.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) {ρ : NormalStarAlgHom M.alg M'.alg}
    {θ : NormalStarAlgHom N.alg N'.alg} {Φ Ψ : NormalStarAlgHom R.alg R'.alg}
    (hΦ : IsTensorMap e e' ρ θ Φ) (hΨ : IsTensorMap e e' ρ θ Ψ) : Φ = Ψ :=
  NormalStarAlgHom.ext fun z => LinearMap.congr_fun
    ((IsOrientedHom.of_hom (M := R) (N := R') Φ).ext_of_tensor (IsOrientedHom.of_hom Ψ) e he
      (fun z x hz => he'.1 ((hΦ.1 z x hz).trans (hΨ.1 z x hz).symm))
      fun z y hz => he'.1 ((hΦ.2 z y hz).trans (hΨ.2 z y hz).symm)) z

/-- **Two isomorphisms of algebras have a tensor product, an isomorphism.** -/
theorem exists_isTensorMap (he : Function.Bijective e.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) (ρ : NormalStarAlgHom M.alg M'.alg)
    (hρ : Function.Bijective ρ.toStarAlgHom) (θ : NormalStarAlgHom N.alg N'.alg)
    (hθ : Function.Bijective θ.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom R.alg R'.alg,
      Function.Bijective Φ.toStarAlgHom ∧ IsTensorMap e e' ρ θ Φ := by
  obtain ⟨ι, hι, hι'⟩ := e'.exists_inverse he'
  obtain ⟨ρ', hρ₁, hρ₂⟩ := ρ.exists_inverse hρ
  obtain ⟨θ', hθ₁, hθ₂⟩ := θ.exists_inverse hθ
  obtain ⟨T, hTl, hTr⟩ := NormalStarAlgHom.exists_tensor ρ θ
  obtain ⟨T', hTl', hTr'⟩ := NormalStarAlgHom.exists_tensor ρ' θ'
  have h₁ : T'.comp T = NormalStarAlgHom.id _ := spatialTensor_hom_ext
    (fun x => (congrArg T' (hTl x)).trans <| (hTl' _).trans <|
      congrArg (leftFactor _) (congrArg (fun f => f x) hρ₁))
    fun y => (congrArg T' (hTr y)).trans <| (hTr' _).trans <|
      congrArg (rightFactor _) (congrArg (fun f => f y) hθ₁)
  have h₂ : T.comp T' = NormalStarAlgHom.id _ := spatialTensor_hom_ext
    (fun x => (congrArg T (hTl' x)).trans <| (hTl _).trans <|
      congrArg (leftFactor _) (congrArg (fun f => f x) hρ₂))
    fun y => (congrArg T (hTr' y)).trans <| (hTr _).trans <|
      congrArg (rightFactor _) (congrArg (fun f => f y) hθ₂)
  have hforth : ∀ w, e' (ι w) = w := fun w => congrArg (fun f => f w) hι'
  refine ⟨ι.comp (T.comp e), ?_, fun z x hz => ?_, fun z y hz => ?_, he, he'⟩
  · exact (Function.bijective_iff_has_inverse.2
      ⟨e', fun w => hforth w, fun w => congrArg (fun f => f w) hι⟩).comp
      ((Function.bijective_iff_has_inverse.2 ⟨T', fun w => congrArg (fun f => f w) h₁,
        fun w => congrArg (fun f => f w) h₂⟩).comp he)
  · exact (hforth _).trans ((congrArg T hz).trans (hTl x))
  · exact (hforth _).trans ((congrArg T hz).trans (hTr y))

/-- Tensor products of homomorphisms commute with maps that are tensor products of maps that
commute with the two homomorphisms. -/
theorem IsTensorMap.natural {p : Prop} (he₁ : Function.Bijective e₁.toStarAlgHom)
    (he' : Function.Bijective e'.toStarAlgHom) {μ : M₁.Elements → M.Elements}
    {ν : N₁.Elements → N.Elements} {μ' : M₁'.Elements → M'.Elements}
    {ν' : N₁'.Elements → N'.Elements} {m : R₁.Elements →ₗ[ℂ] R.Elements}
    {m' : R₁'.Elements →ₗ[ℂ] R'.Elements} (hm : IsOrientedHom p m) (hm' : IsOrientedHom p m')
    (hμ : (∀ z x, e₁ z = leftFactor _ x → e (m z) = leftFactor _ (μ x)) ∧
      ∀ z y, e₁ z = rightFactor _ y → e (m z) = rightFactor _ (ν y))
    (hμ' : (∀ z x, e₁' z = leftFactor _ x → e' (m' z) = leftFactor _ (μ' x)) ∧
      ∀ z y, e₁' z = rightFactor _ y → e' (m' z) = rightFactor _ (ν' y))
    {Φ : NormalStarAlgHom R.alg R'.alg} {Φ₁ : NormalStarAlgHom R₁.alg R₁'.alg}
    {ρ : NormalStarAlgHom M.alg M'.alg} {θ : NormalStarAlgHom N.alg N'.alg}
    {ρ₁ : NormalStarAlgHom M₁.alg M₁'.alg} {θ₁ : NormalStarAlgHom N₁.alg N₁'.alg}
    (hΦ : IsTensorMap e e' ρ θ Φ) (hΦ₁ : IsTensorMap e₁ e₁' ρ₁ θ₁ Φ₁)
    (hl : ∀ x, ρ (μ x) = μ' (ρ₁ x)) (hr : ∀ y, θ (ν y) = ν' (θ₁ y)) (z : R₁.Elements) :
    Φ (m z) = m' (Φ₁ z) := by
  refine LinearMap.congr_fun (((IsOrientedHom.of_hom (M := R) (N := R') Φ).comp hm
    ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩).ext_of_tensor
    (hm'.comp (IsOrientedHom.of_hom (M := R₁) (N := R₁') Φ₁)
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩) e₁ he₁
    (fun z x hz => he'.1 ?_) fun z y hz => he'.1 ?_) z
  · exact (hΦ.1 _ _ (hμ.1 z x hz)).trans
      ((congrArg (leftFactor _) (hl x)).trans (hμ'.1 _ _ (hΦ₁.1 z x hz)).symm)
  · exact (hΦ.2 _ _ (hμ.2 z y hz)).trans
      ((congrArg (rightFactor _) (hr y)).trans (hμ'.2 _ _ (hΦ₁.2 z y hz)).symm)

end Factors

variable {A A' P B B' Q A₂ A₂' P₂ B₂ B₂' Q₂ : Net}
  {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {τ₂ : Net.TensorProduct A₂ A₂' P₂} {σ₂ : Net.TensorProduct B₂ B₂' Q₂}

/-- **Two isomorphisms of nets have exactly one tensor product.** -/
theorem existsUnique_netIso_tensor (τ : Net.TensorProduct A A' P)
    (τ₂ : Net.TensorProduct A₂ A₂' P₂) (α : NetIso A A₂) (α' : NetIso A' A₂') :
    ∃! γ : NetIso P P₂,
      ∀ I, IsTensorMap (τ.iso I) (τ₂.iso I) (α.hom I) (α'.hom I) (γ.hom I) := by
  choose γ hγ hγ' using fun I => exists_isTensorMap (τ.bijective I) (τ₂.bijective I)
    (α.hom I) (α.bijective I) (α'.hom I) (α'.bijective I)
  refine ⟨⟨γ, hγ, fun {I J} f z => IsTensorMap.natural (τ.bijective I) (τ₂.bijective J)
    (P.isOrientedHom f) (P₂.isOrientedHom f) ⟨τ.map_left f, τ.map_right f⟩
    ⟨τ₂.map_left f, τ₂.map_right f⟩ (hγ' J) (hγ' I) (α.natural f) (α'.natural f) z⟩, hγ',
    fun δ hδ => NetIso.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (P.alg I).alg (P₂.alg I).alg => Φ z)
    ((hδ I).hom_eq (τ.bijective I) (τ₂.bijective I) (hγ' I))

variable {α : NetIso A A₂} {α' : NetIso A' A₂'} {γ : NetIso P P₂} {β : NetIso B B₂}
  {β' : NetIso B' B₂'} {δ : NetIso Q Q₂}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {F : BicolouredNet P Q}
  {D₂ : BicolouredNet A₂ B₂} {D₂' : BicolouredNet A₂' B₂'} {F₂ : BicolouredNet P₂ Q₂}

/-- **Two isomorphisms of defects have exactly one tensor product** over the tensor products of
the isomorphisms of their nets. -/
theorem existsUnique_defectIso_tensor (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (φ₂ : BicolouredNet.TensorProduct τ₂ σ₂ D₂ D₂' F₂)
    (hγ : ∀ I, IsTensorMap (τ.iso I) (τ₂.iso I) (α.hom I) (α'.hom I) (γ.hom I))
    (hδ : ∀ I, IsTensorMap (σ.iso I) (σ₂.iso I) (β.hom I) (β'.hom I) (δ.hom I))
    (ε : DefectIsoOver α β D D₂) (ε' : DefectIsoOver α' β' D' D₂') :
    ∃! η : DefectIsoOver γ δ F F₂,
      ∀ I, IsTensorMap (φ.iso I) (φ₂.iso I) (ε.hom I) (ε'.hom I) (η.hom I) := by
  choose η hη hη' using fun I => exists_isTensorMap (φ.bijective I) (φ₂.bijective I)
    (ε.hom I) (ε.bijective I) (ε'.hom I) (ε'.bijective I)
  refine ⟨⟨η, hη, fun {I J} f z => IsTensorMap.natural (φ.bijective I) (φ₂.bijective J)
      (F.map_oriented f) (F₂.map_oriented f) ⟨φ.map_left f, φ.map_right f⟩
      ⟨φ₂.map_left f, φ₂.map_right f⟩ (hη' J) (hη' I) (ε.natural f) (ε'.natural f) z,
    fun {K I} g z => IsTensorMap.natural (τ.bijective K) (φ₂.bijective I)
      (F.white_oriented g) (F₂.white_oriented g) ⟨φ.white_left g, φ.white_right g⟩
      ⟨φ₂.white_left g, φ₂.white_right g⟩ (hη' I) (hγ K) (ε.natural_white g)
      (ε'.natural_white g) z,
    fun {K I} g z => IsTensorMap.natural (σ.bijective K) (φ₂.bijective I)
      (F.black_oriented g) (F₂.black_oriented g) ⟨φ.black_left g, φ.black_right g⟩
      ⟨φ₂.black_left g, φ₂.black_right g⟩ (hη' I) (hδ K) (ε.natural_black g)
      (ε'.natural_black g) z⟩, hη', fun θ hθ => DefectIsoOver.ext fun I z => ?_⟩
  exact congrArg (fun Φ : NormalStarAlgHom (F.alg I).alg (F₂.alg I).alg => Φ z)
    ((hθ I).hom_eq (φ.bijective I) (φ₂.bijective I) (hη' I))

/-- **Two morphisms of sectors have a tensor product** over the tensor products of their
isomorphisms of nets and defects: the map is the tensor product of the two maps. -/
theorem exists_sectorHom_tensor {X X' X₂ X₂' Z Z₂ : SectorObj}
    {τ : Net.TensorProduct X.src.net X'.src.net Z.src.net}
    {σ : Net.TensorProduct X.tgt.net X'.tgt.net Z.tgt.net}
    {τ₂ : Net.TensorProduct X₂.src.net X₂'.src.net Z₂.src.net}
    {σ₂ : Net.TensorProduct X₂.tgt.net X₂'.tgt.net Z₂.tgt.net}
    {φ : BicolouredNet.TensorProduct τ σ X.upper.net X'.upper.net Z.upper.net}
    {ψ : BicolouredNet.TensorProduct τ σ X.lower.net X'.lower.net Z.lower.net}
    {φ₂ : BicolouredNet.TensorProduct τ₂ σ₂ X₂.upper.net X₂'.upper.net Z₂.upper.net}
    {ψ₂ : BicolouredNet.TensorProduct τ₂ σ₂ X₂.lower.net X₂'.lower.net Z₂.lower.net}
    {U : Z.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X.sector.sector.space X'.sector.sector.space}
    {U₂ : Z₂.sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor X₂.sector.sector.space X₂'.sector.sector.space}
    (hU : Sector.IsTensor φ ψ X.sector.sector X'.sector.sector Z.sector.sector U)
    (hU₂ : Sector.IsTensor φ₂ ψ₂ X₂.sector.sector X₂'.sector.sector Z₂.sector.sector U₂)
    (a : SectorHom X X₂) (b : SectorHom X' X₂') :
    ∃ c : SectorHom Z Z₂,
      (∀ I, IsTensorMap (τ.iso I) (τ₂.iso I) (a.src.hom I) (b.src.hom I) (c.src.hom I)) ∧
      (∀ I, IsTensorMap (σ.iso I) (σ₂.iso I) (a.tgt.hom I) (b.tgt.hom I) (c.tgt.hom I)) ∧
      (∀ I, IsTensorMap (φ.iso I) (φ₂.iso I) (a.upper.hom I) (b.upper.hom I) (c.upper.hom I)) ∧
      (∀ I, IsTensorMap (ψ.iso I) (ψ₂.iso I) (a.lower.hom I) (b.lower.hom I) (c.lower.hom I)) ∧
      IsTensorOperator U U₂ a.toCLM b.toCLM c.toCLM := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_netIso_tensor τ τ₂ a.src b.src
  obtain ⟨δ, hδ, -⟩ := existsUnique_netIso_tensor σ σ₂ a.tgt b.tgt
  obtain ⟨η, hη, -⟩ := existsUnique_defectIso_tensor φ φ₂ hγ hδ a.upper b.upper
  obtain ⟨θ, hθ, -⟩ := existsUnique_defectIso_tensor ψ ψ₂ hγ hδ a.lower b.lower
  refine ⟨⟨γ, δ, η, θ, tensorConj U U₂ a.toCLM b.toCLM, fun J h z => ?_, fun J h z => ?_,
    fun I h z => ?_, fun I h z => ?_⟩, hγ, hδ, hη, hθ, isTensorOperator_iff.2 rfl⟩
  · exact tensorConj_comp (τ.iso J) (τ.bijective J) (Z.sector.sector.white J h)
      (Z.sector.sector.white_normal J h)
      ((Z₂.sector.sector.white J h).comp (γ.hom J).toStarAlgHom)
      ((Z₂.sector.sector.white_normal J h).comp (γ.hom J)) U U₂
      (fun z x hz => ⟨fun v => (hU.1 J h z v).1 x hz,
        fun w => (hU₂.1 J h _ w).1 _ ((hγ J).1 z x hz)⟩)
      (fun z y hz => ⟨fun v => (hU.1 J h z v).2 y hz,
        fun w => (hU₂.1 J h _ w).2 _ ((hγ J).2 z y hz)⟩)
      (a.comm_white J h) (b.comm_white J h) z
  · exact tensorConj_comp (σ.iso J) (σ.bijective J) (Z.sector.sector.black J h)
      (Z.sector.sector.black_normal J h)
      ((Z₂.sector.sector.black J h).comp (δ.hom J).toStarAlgHom)
      ((Z₂.sector.sector.black_normal J h).comp (δ.hom J)) U U₂
      (fun z x hz => ⟨fun v => (hU.2.1 J h z v).1 x hz,
        fun w => (hU₂.2.1 J h _ w).1 _ ((hδ J).1 z x hz)⟩)
      (fun z y hz => ⟨fun v => (hU.2.1 J h z v).2 y hz,
        fun w => (hU₂.2.1 J h _ w).2 _ ((hδ J).2 z y hz)⟩)
      (a.comm_black J h) (b.comm_black J h) z
  · exact tensorConj_comp (φ.iso I) (φ.bijective I) (Z.sector.sector.upper I h)
      (Z.sector.sector.upper_normal I h)
      ((Z₂.sector.sector.upper I h).comp (η.hom I).toStarAlgHom)
      ((Z₂.sector.sector.upper_normal I h).comp (η.hom I)) U U₂
      (fun z x hz => ⟨fun v => (hU.2.2.1 I h z v).1 x hz,
        fun w => (hU₂.2.2.1 I h _ w).1 _ ((hη I).1 z x hz)⟩)
      (fun z y hz => ⟨fun v => (hU.2.2.1 I h z v).2 y hz,
        fun w => (hU₂.2.2.1 I h _ w).2 _ ((hη I).2 z y hz)⟩)
      (a.comm_upper I h) (b.comm_upper I h) z
  · exact tensorConj_comp (ψ.iso I) (ψ.bijective I) (Z.sector.sector.lower I h)
      (Z.sector.sector.lower_normal I h)
      ((Z₂.sector.sector.lower I h).comp (θ.hom I).toStarAlgHom)
      ((Z₂.sector.sector.lower_normal I h).comp (θ.hom I)) U U₂
      (fun z x hz => ⟨fun v => (hU.2.2.2 I h z v).1 x hz,
        fun w => (hU₂.2.2.2 I h _ w).1 _ ((hθ I).1 z x hz)⟩)
      (fun z y hz => ⟨fun v => (hU.2.2.2 I h z v).2 y hz,
        fun w => (hU₂.2.2.2 I h _ w).2 _ ((hθ I).2 z y hz)⟩)
      (a.comm_lower I h) (b.comm_lower I h) z

end FieldTheoryResults.ConformalNets
