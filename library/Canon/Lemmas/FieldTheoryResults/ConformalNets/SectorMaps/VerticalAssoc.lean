/-
The associator of vertical composition.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Associator
import Canon.Lemmas.VonNeumann.ConnesFusion.Equivariant
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence

/-!
# The associator of vertical composition

For three vertically composable sectors there is one isomorphism of sectors between the two
composites that is the identity on the defects and carries `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`, and it
is natural for the values of vertical composition on morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso`: the associator.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_isAssociatorIso`: it exists.
* `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.unique`,
  `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.natural`: it is unique and natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet VonNeumannAlgebra.StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {D E F G : Defect A B}
  {D' E' F' G' : Defect A' B'} {H : DefectSector D E} {K : DefectSector E F}
  {L : DefectSector F G} {H' : DefectSector D' E'} {K' : DefectSector E' F'}
  {L' : DefectSector F' G'}

/-- `e` is the associator at `H`, `K`, `L`: the identity on the defects, and the associator of
Connes fusion. -/
def IsAssociatorIso (O : Operations) (H : DefectSector D E) (K : DefectSector E F)
    (L : DefectSector F G)
    (e : (⟨A, B, D, G, O.vertical (O.vertical H K) L⟩ : SectorObj) ≅
      ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, G⟩ : DefectObj) ∧
    IsVerticalAssociator (V := (O.vertical H K).sector.toBimodule)
      (V' := (O.vertical K L).sector.toBimodule) (O.verticalFusion H K).product
      (O.verticalFusion H K).iso (O.verticalFusion K L).product (O.verticalFusion K L).iso
      (O.verticalFusion (O.vertical H K) L).product (O.verticalFusion H (O.vertical K L)).product
      (((O.verticalFusion H (O.vertical K L)).iso.symm :
          (O.vertical H (O.vertical K L)).sector.space →L[ℂ] _) ∘L SectorHom.toCLM e.hom ∘L
        ((O.verticalFusion (O.vertical H K) L).iso :
          _ →L[ℂ] (O.vertical (O.vertical H K) L).sector.space))

/-- The right action commutes with the identification of a vertical composite. -/
theorem verticalFusion_comp_right (H : DefectSector D E) (K : DefectSector E F)
    (y : (F.net.alg BiInterval.standard).Elements) :
    ((O.verticalFusion H K).iso : _ →L[ℂ] (O.vertical H K).sector.space) ∘L
        ((O.verticalFusion H K).product.toBimodule.right y).unop =
      ((O.vertical H K).sector.toBimodule.right y).unop ∘L
        ((O.verticalFusion H K).iso : _ →L[ℂ] (O.vertical H K).sector.space) :=
  ContinuousLinearMap.ext fun v => (O.verticalFusion H K).isBimoduleUnitary.2 y v

/-- The composite of three sectors read as an iterated fusion. -/
theorem exists_tripleUnitary (O : Operations) (H : DefectSector D E) (K : DefectSector E F)
    (L : DefectSector F G) :
    ∃ (R : RelativeTensorProduct (O.standard F) (O.verticalFusion H K).product.toBimodule
          L.sector.toBimodule)
      (e : R.toBimodule.space ≃ₗᵢ[ℂ] (O.vertical (O.vertical H K) L).sector.space),
      IsBimoduleUnitary R.toBimodule (O.vertical (O.vertical H K) L).sector.toBimodule e ∧
        ∀ (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
          (η : (O.standard F).boundedVectors K.sector.toBimodule)
          (θ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule) ζ,
          (∀ v, θ.1 v = (O.verticalFusion H K).iso
            ((O.verticalFusion H K).product.tmul ξ (η.1 v))) →
          e (R.tmul (ConnesFusion.pairVector (O.verticalFusion H K).product ξ η) ζ) =
            (O.verticalFusion (O.vertical H K) L).iso
              ((O.verticalFusion (O.vertical H K) L).product.tmul θ ζ) := by
  let c := O.verticalFusion H K
  let c₁ := O.verticalFusion (O.vertical H K) L
  obtain ⟨R⟩ := (O.standard F).nonempty_relativeTensorProduct c.product.toBimodule
    L.sector.toBimodule
  obtain ⟨e, he⟩ := RelativeTensorProduct.exists_unitary_of_equivariant R c₁.product
    (X' := (O.vertical H K).sector.toBimodule) c.iso (O.verticalFusion_comp_right H K)
    (LinearIsometryEquiv.refl ℂ L.sector.space) (fun _ _ => rfl)
  refine ⟨R, e.trans c₁.iso, ⟨fun x v => ?_, fun y v => ?_⟩, fun ξ η θ ζ h => ?_⟩
  · refine (congrArg c₁.iso ?_).trans (c₁.isBimoduleUnitary.1 x (e v))
    refine DFunLike.congr_fun (R.ext_tmul (A := (e : R.toBimodule.space →L[ℂ] _) ∘L
      R.toBimodule.left x) (B := c₁.product.toBimodule.left x ∘L
      (e : R.toBimodule.space →L[ℂ] _)) fun θ ζ => ?_) v
    show e (R.toBimodule.left x (R.tmul θ ζ)) = c₁.product.toBimodule.left x (e (R.tmul θ ζ))
    rw [R.left_tmul_comp, he, he, c₁.product.left_tmul_comp]
    exact congrArg (fun a => c₁.product.tmul a ζ) (Subtype.ext (ContinuousLinearMap.ext fun w =>
      c.isBimoduleUnitary.1 x (θ.1 w)))
  · refine (congrArg c₁.iso ?_).trans (c₁.isBimoduleUnitary.2 y (e v))
    refine DFunLike.congr_fun (R.ext_tmul (A := (e : R.toBimodule.space →L[ℂ] _) ∘L
      (R.toBimodule.right y).unop) (B := (c₁.product.toBimodule.right y).unop ∘L
      (e : R.toBimodule.space →L[ℂ] _)) fun θ ζ => ?_) v
    show e ((R.toBimodule.right y).unop (R.tmul θ ζ)) =
      (c₁.product.toBimodule.right y).unop (e (R.tmul θ ζ))
    rw [R.tmul_right, he, he, c₁.product.tmul_right]
    rfl
  · show c₁.iso (e _) = _
    rw [he]
    exact congrArg (fun a => c₁.iso (c₁.product.tmul a ζ))
      (Subtype.ext (ContinuousLinearMap.ext fun w => (h w).symm))

/-- Operators on a composite of three sectors that agree on elementary triples are equal. -/
theorem eq_of_triples {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S T : (O.vertical (O.vertical H K) L).sector.space →L[ℂ] X}
    (h : ∀ (ξ : (O.standard E).boundedVectors H.sector.toBimodule)
      (η : (O.standard F).boundedVectors K.sector.toBimodule)
      (θ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule) ζ,
      (∀ v, θ.1 v = (O.verticalFusion H K).iso ((O.verticalFusion H K).product.tmul ξ (η.1 v))) →
      S ((O.verticalFusion (O.vertical H K) L).iso
          ((O.verticalFusion (O.vertical H K) L).product.tmul θ ζ)) =
        T ((O.verticalFusion (O.vertical H K) L).iso
          ((O.verticalFusion (O.vertical H K) L).product.tmul θ ζ))) : S = T := by
  obtain ⟨R, e, -, he⟩ := O.exists_tripleUnitary H K L
  have key : S ∘L (e : R.toBimodule.space →L[ℂ] _) = T ∘L (e : R.toBimodule.space →L[ℂ] _) :=
    ConnesFusion.ext_triple R fun ξ η ζ => by
      let θ : (O.standard F).boundedVectors (O.vertical H K).sector.toBimodule :=
        (O.standard F).boundedVectorsComp _ (O.verticalFusion_comp_right H K)
          (ConnesFusion.pairVector (O.verticalFusion H K).product ξ η)
      exact (congrArg S (he ξ η θ ζ fun _ => rfl)).trans
        ((h ξ η θ ζ fun _ => rfl).trans (congrArg T (he ξ η θ ζ fun _ => rfl)).symm)
  ext v
  obtain ⟨w, rfl⟩ := e.surjective v
  exact DFunLike.congr_fun key w

/-- **The associator of vertical composition exists.** -/
theorem exists_isAssociatorIso (O : Operations) (H : DefectSector D E)
    (K : DefectSector E F) (L : DefectSector F G) : ∃ e, O.IsAssociatorIso H K L e := by
  let c := O.verticalFusion K L
  let c₂ := O.verticalFusion H (O.vertical K L)
  obtain ⟨R, e₁, ⟨hl₁, hr₁⟩, he₁⟩ := O.exists_tripleUnitary H K L
  obtain ⟨R'⟩ := (O.standard E).nonempty_relativeTensorProduct H.sector.toBimodule
    c.product.toBimodule
  obtain ⟨i, hi, hi₁, -⟩ := ConnesFusion.exists_unique_associator R c.product R'
  obtain ⟨a, ha⟩ := exists_unitary_of_iso i hi
  obtain ⟨e₂, he₂⟩ := RelativeTensorProduct.exists_unitary_of_equivariant R' c₂.product
    (Y' := (O.vertical K L).sector.toBimodule) (LinearIsometryEquiv.refl ℂ H.sector.space)
    (fun _ => rfl) c.iso c.isBimoduleUnitary.1
  have h₂l : ∀ x v, e₂ (R'.toBimodule.left x v) = c₂.product.toBimodule.left x (e₂ v) :=
    fun x v => by
    refine DFunLike.congr_fun (R'.ext_tmul
      (A := (e₂ : R'.toBimodule.space →L[ℂ] c₂.product.toBimodule.space) ∘L
      R'.toBimodule.left x) (B := c₂.product.toBimodule.left x ∘L
      (e₂ : R'.toBimodule.space →L[ℂ] c₂.product.toBimodule.space)) fun ξ η => by
        show e₂ (R'.toBimodule.left x (R'.tmul ξ η)) =
          c₂.product.toBimodule.left x (e₂ (R'.tmul ξ η))
        rw [R'.left_tmul_comp, he₂, he₂, c₂.product.left_tmul_comp]
        rfl) v
  have h₂r : ∀ y v, e₂ ((R'.toBimodule.right y).unop v) =
      (c₂.product.toBimodule.right y).unop (e₂ v) :=
    fun y v => by
    refine DFunLike.congr_fun (R'.ext_tmul
      (A := (e₂ : R'.toBimodule.space →L[ℂ] c₂.product.toBimodule.space) ∘L
      (R'.toBimodule.right y).unop) (B := (c₂.product.toBimodule.right y).unop ∘L
      (e₂ : R'.toBimodule.space →L[ℂ] c₂.product.toBimodule.space)) fun ξ η => by
        show e₂ ((R'.toBimodule.right y).unop (R'.tmul ξ η)) =
          (c₂.product.toBimodule.right y).unop (e₂ (R'.tmul ξ η))
        rw [R'.tmul_right, he₂, he₂, c₂.product.tmul_right]
        exact congrArg (c₂.product.tmul _) (c.isBimoduleUnitary.2 y η)) v
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_sectorIso (H := O.vertical (O.vertical H K) L)
    (K := O.vertical H (O.vertical K L)) (((e₁.symm.trans a).trans e₂).trans c₂.iso)
    ⟨fun x v => by
      obtain ⟨w, rfl⟩ := e₁.surjective v
      refine (congrArg (fun z => c₂.iso (e₂ (a (e₁.symm z)))) (hl₁ x w).symm).trans
        (Eq.trans ?_ (congrArg (fun z =>
          (O.vertical H (O.vertical K L)).sector.toBimodule.left x (c₂.iso (e₂ (a z))))
            (e₁.symm_apply_apply w).symm))
      show c₂.iso (e₂ (a (e₁.symm (e₁ (R.toBimodule.left x w))))) = _
      rw [e₁.symm_apply_apply]
      exact (congrArg (fun z => c₂.iso (e₂ z)) (((ha _).trans
        (DFunLike.congr_fun (i.hom.comp_left x) w)).trans
          (congrArg (R'.toBimodule.left x) (ha w).symm))).trans
        ((congrArg c₂.iso (h₂l x _)).trans (c₂.isBimoduleUnitary.1 x _)),
    fun y v => by
      obtain ⟨w, rfl⟩ := e₁.surjective v
      refine (congrArg (fun z => c₂.iso (e₂ (a (e₁.symm z)))) (hr₁ y w).symm).trans
        (Eq.trans ?_ (congrArg (fun z =>
          ((O.vertical H (O.vertical K L)).sector.toBimodule.right y).unop (c₂.iso (e₂ (a z))))
            (e₁.symm_apply_apply w).symm))
      show c₂.iso (e₂ (a (e₁.symm (e₁ ((R.toBimodule.right y).unop w))))) = _
      rw [e₁.symm_apply_apply]
      exact (congrArg (fun z => c₂.iso (e₂ z)) (((ha _).trans
        (DFunLike.congr_fun (i.hom.comp_right y) w)).trans
          (congrArg (R'.toBimodule.right y).unop (ha w).symm))).trans
        ((congrArg c₂.iso (h₂r y _)).trans (c₂.isBimoduleUnitary.2 y _))⟩
  refine ⟨e, h₁, h₂, (O.verticalFusion H K).isBimoduleUnitary,
    (O.verticalFusion K L).isBimoduleUnitary, fun ξ η θ ζ hθ => c₂.iso.symm_apply_eq.2 ?_⟩
  refine (h₃ _).trans ?_
  refine (congrArg (fun z => c₂.iso (e₂ (a (e₁.symm z)))) (he₁ ξ η θ ζ hθ).symm).trans ?_
  show c₂.iso (e₂ (a (e₁.symm (e₁ _)))) = _
  rw [e₁.symm_apply_apply, ha, hi₁, he₂]
  exact congrArg (fun z => c₂.iso (c₂.product.tmul z _)) (Subtype.ext rfl)

/-- The associator is the only one. -/
theorem IsAssociatorIso.unique {e e'} (h : O.IsAssociatorIso H K L e)
    (h' : O.IsAssociatorIso H K L e') : e = e' :=
  Iso.ext (sectorHom_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm) (DFunLike.congr_fun
    (eq_of_triples fun ξ η θ ζ hθ => ((LinearIsometryEquiv.symm_apply_eq _).1
      (h.2.2.map_tmul ξ η θ ζ hθ)).trans
        ((LinearIsometryEquiv.symm_apply_eq _).1 (h'.2.2.map_tmul ξ η θ ζ hθ)).symm)))

/-- **The associator is natural** for the values of vertical composition. -/
theorem IsAssociatorIso.natural {e e'} (he : O.IsAssociatorIso H K L e)
    (he' : O.IsAssociatorIso H' K' L' e')
    {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩}
    {g : SectorHom ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩}
    {h : SectorHom ⟨A, B, F, G, L⟩ ⟨A', B', F', G', L'⟩}
    {kfg : SectorHom ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩}
    (hkfg : O.IsVerticalValue f g kfg.toCLM)
    {k : SectorHom ⟨A, B, D, G, O.vertical (O.vertical H K) L⟩
      ⟨A', B', D', G', O.vertical (O.vertical H' K') L'⟩}
    (hk : O.IsVerticalValue kfg h k.toCLM)
    {lgh : SectorHom ⟨A, B, E, G, O.vertical K L⟩ ⟨A', B', E', G', O.vertical K' L'⟩}
    (hlgh : O.IsVerticalValue g h lgh.toCLM)
    (hlu : ∀ x, lgh.upper.hom BiInterval.standard x = g.upper.hom BiInterval.standard x)
    {l : SectorHom ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩
      ⟨A', B', D', G', O.vertical H' (O.vertical K' L')⟩}
    (hl : O.IsVerticalValue f lgh l.toCLM)
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map l)
    (hd : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map l) :
    k ≫ e'.hom = e.hom ≫ l := by
  obtain ⟨h₁, h₂, h₃⟩ := he
  obtain ⟨h₁', h₂', h₃'⟩ := he'
  obtain ⟨We, T₁⟩ := hkfg
  obtain ⟨Wf, T₂⟩ := hk
  obtain ⟨Wf', T₃⟩ := hlgh
  obtain ⟨We', T₄⟩ := hl
  have hWe' := T₄.isCanonicalUnitary
  obtain rfl : Wf = Wf' :=
    T₂.isCanonicalUnitary.unique (h.upper.bijective _) T₃.isCanonicalUnitary
  obtain rfl : We = We' := T₁.isCanonicalUnitary.unique (g.upper.bijective _)
    ⟨fun x v => (hWe'.1 x v).trans (congrArg (fun y => (O.standard E').rep y (We' v)) (hlu x)),
      hWe'.2⟩
  refine sectorHom_eq ?_ ?_ (DFunLike.congr_fun (eq_of_triples fun ξ η θ ζ hθ => ?_))
  · rw [Functor.map_comp, Functor.map_comp, h₁, h₁', hu]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, h₂, h₂', hd]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · obtain ⟨ξ', hξ⟩ := T₁.exists_boundedVector ξ
    obtain ⟨η', hη⟩ := T₃.exists_boundedVector η
    let θ' : (O.standard F').boundedVectors (O.vertical H' K').sector.toBimodule :=
      (O.standard F').boundedVectorsComp _ (O.verticalFusion_comp_right H' K')
        (ConnesFusion.pairVector (O.verticalFusion H' K').product ξ' η')
    have hθ' : ∀ v, θ'.1 (Wf v) = kfg.toCLM (θ.1 v) := fun v => by
      refine Eq.trans ?_ (congrArg kfg.toCLM (hθ v)).symm
      refine ((O.verticalFusion H' K').iso.symm.injective ?_)
      refine ((O.verticalFusion H' K').iso.symm_apply_apply _).trans ?_
      exact (congrArg _ (hη v)).trans (T₁.map_tmul ξ ξ' (η.1 v) hξ).symm
    show SectorHom.toCLM e'.hom (k.toCLM _) = l.toCLM (SectorHom.toCLM e.hom _)
    refine Eq.trans ?_ (congrArg l.toCLM
      ((O.verticalFusion H (O.vertical K L)).iso.symm_apply_eq.1 (h₃.map_tmul ξ η θ ζ hθ))).symm
    refine (congrArg (SectorHom.toCLM e'.hom) ((LinearIsometryEquiv.symm_apply_eq _).1
      (T₂.map_tmul θ θ' ζ hθ'))).trans
      (((O.verticalFusion H' (O.vertical K' L')).iso.symm_apply_eq.1
        (h₃'.map_tmul ξ' η' θ' (h.toCLM ζ) fun _ => rfl)).trans ?_)
    refine Eq.symm (((LinearIsometryEquiv.symm_apply_eq _).1 (T₄.map_tmul ξ ξ' _ hξ)).trans
      (congrArg (fun z => (O.verticalFusion H' (O.vertical K' L')).iso
        ((O.verticalFusion H' (O.vertical K' L')).product.tmul ξ' z)) ?_))
    exact (O.verticalFusion K' L').iso.symm_apply_eq.1 (T₃.map_tmul η η' ζ hη)

end Operations

end FieldTheoryResults.ConformalNets

end
