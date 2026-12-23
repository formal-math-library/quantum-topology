/-
The axioms of monoidal transformations pass along invertible monoidal modifications and cancel
transformations with equivalences as components.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.Bicategory.TransformationAxiomTransport

/-!
# Transport and cancellation of the axioms of monoidal transformations

For monoidal transformation data `θ`, `θ'` joined by an invertible monoidal modification, `θ'`
satisfies (MBTA1)–(MBTA3) and (BTA1) as soon as `θ` does (`STIso.isMonoidalTransformation`,
`STIso.bta1`). If the components of `θ` are equivalences and `θ` and the composite `θ ≫ ψ`
satisfy the axioms, then so does `ψ` (`isMonoidalTransformation_of_comp`, `bta1_of_comp`), and
likewise for the modification law of the tensor constraint
(`tensorModNaturality_of_unit`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

section Equivalence

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]

/-- Whiskering on the left with an equivalence 1-cell is injective on 2-cells. -/
theorem whiskerLeft_injective_of_isEquivalence {a b : B} {f : a ⟶ b}
    (h : Bicategory.IsEquivalence f) {c : B} {g g' : b ⟶ c} (p q : g ⟶ g')
    (hpq : f ◁ p = f ◁ q) : p = q := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := h
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
    c).functor.map_injective hpq

/-- A pseudofunctor carries equivalence 1-cells to equivalence 1-cells. -/
theorem isEquivalence_pseudofunctor_map (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b}
    (h : Bicategory.IsEquivalence f) : Bicategory.IsEquivalence (F.map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨F.map g, ⟨(F.mapId a).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp f g⟩,
    ⟨(F.mapComp g f).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId b⟩⟩

/-- A tensor of equivalence 1-cells is an equivalence 1-cell. -/
theorem isEquivalence_tensorHom (S : TensorAssociator B) {a b a' b' : B} {f : a ⟶ b}
    {g : a' ⟶ b'} (hf : Bicategory.IsEquivalence f) (hg : Bicategory.IsEquivalence g) :
    Bicategory.IsEquivalence (S.tensorHom f g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact isEquivalence_pseudofunctor_map S.tensor (f := f ×ₘ g)
    ⟨f' ×ₘ g', ⟨Iso.prod η η'⟩, ⟨Iso.prod ε ε'⟩⟩

end Equivalence

section Tensor

/-- A pseudofunctor carries a naturality of squares in their horizontal edges to such a
naturality. -/
theorem map₂_conj_horizontal {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b a' b' : C} {u : a ⟶ a'} {u' : b ⟶ b'} {x₁ x₂ : a ⟶ b} {x₁' x₂' : a' ⟶ b'}
    (σ₁ : u ≫ x₁' ⟶ x₁ ≫ u') (σ₂ : u ≫ x₂' ⟶ x₂ ≫ u') (ξ : x₁ ⟶ x₂) (ξ' : x₁' ⟶ x₂')
    (h : u ◁ ξ' ≫ σ₂ = σ₁ ≫ ξ ▷ u') :
    T.map u ◁ T.map₂ ξ' ≫ (T.mapComp u x₂').inv ≫ T.map₂ σ₂ ≫ (T.mapComp x₂ u').hom =
      ((T.mapComp u x₁').inv ≫ T.map₂ σ₁ ≫ (T.mapComp x₁ u').hom) ≫ T.map₂ ξ ▷ T.map u' := by
  have h' := congrArg (fun z => (T.mapComp u x₁').inv ≫ T.map₂ z ≫ (T.mapComp x₂ u').hom) h
  simpa using h'

/-- A pseudofunctor carries a naturality of squares in their vertical edges to such a
naturality. -/
theorem map₂_conj_vertical {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b a' b' : C} {u₁ u₂ : a ⟶ a'} {u₁' u₂' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (σ₁ : u₁ ≫ x' ⟶ x ≫ u₁') (σ₂ : u₂ ≫ x' ⟶ x ≫ u₂') (ξ : u₁ ⟶ u₂) (ξ' : u₁' ⟶ u₂')
    (h : ξ ▷ x' ≫ σ₂ = σ₁ ≫ x ◁ ξ') :
    T.map₂ ξ ▷ T.map x' ≫ (T.mapComp u₂ x').inv ≫ T.map₂ σ₂ ≫ (T.mapComp x u₂').hom =
      ((T.mapComp u₁ x').inv ≫ T.map₂ σ₁ ≫ (T.mapComp x u₁').hom) ≫ T.map x ◁ T.map₂ ξ' := by
  have h' := congrArg (fun z => (T.mapComp u₁ x').inv ≫ T.map₂ z ≫ (T.mapComp x u₂').hom) h
  simpa using h'

variable {M : Type*} [Bicategory M] (S : TensorAssociator M)

/-- The tensor of two naturality squares is natural in their horizontal edges. -/
theorem tensorNat_conj_horizontal {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x₁ x₂ : a ⟶ b} {x₁' x₂' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y₁ y₂ : c ⟶ d}
    {y₁' y₂' : c' ⟶ d'} (σ₁ : u ≫ x₁' ≅ x₁ ≫ u') (σ₂ : u ≫ x₂' ≅ x₂ ≫ u')
    (τ₁ : v ≫ y₁' ≅ y₁ ≫ v') (τ₂ : v ≫ y₂' ≅ y₂ ≫ v') (e : x₁ ≅ x₂) (e' : x₁' ≅ x₂')
    (f : y₁ ≅ y₂) (f' : y₁' ≅ y₂') (hσ : u ◁ e'.hom ≫ σ₂.hom = σ₁.hom ≫ e.hom ▷ u')
    (hτ : v ◁ f'.hom ≫ τ₂.hom = τ₁.hom ≫ f.hom ▷ v') :
    S.tensorHom u v ◁ (S.tensorHomIso e' f').hom ≫ (S.tensorNat σ₂ τ₂).hom =
      (S.tensorNat σ₁ τ₁).hom ≫ (S.tensorHomIso e f).hom ▷ S.tensorHom u' v' :=
  map₂_conj_horizontal S.tensor (u := u ×ₘ v) (u' := u' ×ₘ v') (x₁ := x₁ ×ₘ y₁)
    (x₂ := x₂ ×ₘ y₂) (x₁' := x₁' ×ₘ y₁') (x₂' := x₂' ×ₘ y₂') (σ₁.hom, τ₁.hom) (σ₂.hom, τ₂.hom)
    (e.hom, f.hom) (e'.hom, f'.hom) (Prod.ext hσ hτ)

/-- The tensor of two naturality squares is natural in their vertical edges. -/
theorem tensorNat_conj_vertical {a b a' b' c d c' d' : M} {u₁ u₂ : a ⟶ a'} {u₁' u₂' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v₁ v₂ : c ⟶ c'} {v₁' v₂' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} (σ₁ : u₁ ≫ x' ≅ x ≫ u₁') (σ₂ : u₂ ≫ x' ≅ x ≫ u₂')
    (τ₁ : v₁ ≫ y' ≅ y ≫ v₁') (τ₂ : v₂ ≫ y' ≅ y ≫ v₂') (e : u₁ ≅ u₂) (e' : u₁' ≅ u₂')
    (f : v₁ ≅ v₂) (f' : v₁' ≅ v₂') (hσ : e.hom ▷ x' ≫ σ₂.hom = σ₁.hom ≫ x ◁ e'.hom)
    (hτ : f.hom ▷ y' ≫ τ₂.hom = τ₁.hom ≫ y ◁ f'.hom) :
    (S.tensorHomIso e f).hom ▷ S.tensorHom x' y' ≫ (S.tensorNat σ₂ τ₂).hom =
      (S.tensorNat σ₁ τ₁).hom ≫ S.tensorHom x y ◁ (S.tensorHomIso e' f').hom :=
  map₂_conj_vertical S.tensor (u₁ := u₁ ×ₘ v₁) (u₂ := u₂ ×ₘ v₂) (u₁' := u₁' ×ₘ v₁')
    (u₂' := u₂' ×ₘ v₂') (x := x ×ₘ y) (x' := x' ×ₘ y') (σ₁.hom, τ₁.hom) (σ₂.hom, τ₂.hom)
    (e.hom, f.hom) (e'.hom, f'.hom) (Prod.ext hσ hτ)

end Tensor

section Data

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The component at `A` of an invertible modification. -/
def STIso.appIso {θ θ' : MonoidalTransformationData H₁ H₂} (e : STIso θ θ') (A : M) :
    θ.app A ≅ θ'.app A where
  hom := e.hom.as.app A
  inv := e.inv.as.app A
  hom_inv_id := congrArg (fun m => m.as.app A) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app A) e.inv_hom_id

/-- (MBTA1) passes along invertible monoidal modifications. -/
theorem STIso.mbta1 {θ θ' : MonoidalTransformationData H₁ H₂} (e : STIso θ θ')
    (ht : TensorComm θ θ' e.hom.as) (h : θ.MBTA1) : θ'.MBTA1 := by
  intro A B C
  refine (mbta1_iff_prism θ' A B C).2 (AssocAxiomPrism.of_iso
    (S'.tensorHomIso (S'.tensorHomIso (e.appIso A) (e.appIso B)) (e.appIso C))
    (S'.tensorHomIso (e.appIso (S.tensorObj A B)) (e.appIso C))
    (e.appIso (S.tensorObj (S.tensorObj A B) C)) (e.appIso (S.tensorObj A (S.tensorObj B C)))
    (S'.tensorHomIso (e.appIso A) (S'.tensorHomIso (e.appIso B) (e.appIso C)))
    (S'.tensorHomIso (e.appIso A) (e.appIso (S.tensorObj B C)))
    ?_ (ht _ _) (e.hom.as.naturality _) ?_ ?_ (ht _ _) ((mbta1_iff_prism θ A B C).1 (h A B C)))
  · exact tensorNat_conj_vertical S' (θ.tensorMod A B) (θ'.tensorMod A B) (idNat (θ.app C))
      (idNat (θ'.app C)) _ _ _ _ (ht A B) (by simp [idNat])
  · exact S'.associator.hom.naturality_naturality (f := (θ.app A ×ₘ θ.app B) ×ₘ θ.app C)
      (g := (θ'.app A ×ₘ θ'.app B) ×ₘ θ'.app C)
      (((e.appIso A).hom, (e.appIso B).hom), (e.appIso C).hom)
  · exact tensorNat_conj_vertical S' (idNat (θ.app A)) (idNat (θ'.app A)) (θ.tensorMod B C)
      (θ'.tensorMod B C) _ _ _ _ (by simp [idNat]) (ht B C)

/-- (MBTA2) passes along invertible monoidal modifications. -/
theorem STIso.mbta2 {θ θ' : MonoidalTransformationData H₁ H₂} (e : STIso θ θ')
    (ht : TensorComm θ θ' e.hom.as) (hu : UnitComm θ θ' e.hom.as) (h : θ.MBTA2) : θ'.MBTA2 := by
  intro A
  refine (mbta2_iff_prism θ' A).2 (UnitAxiomPrism.of_iso
    (S'.tensorHomIso (e.appIso U.unit) (e.appIso A)) (e.appIso (S.tensorObj U.unit A))
    (e.appIso A) (S'.tensorHomIso (Iso.refl (𝟙 U'.unit)) (e.appIso A))
    (ht _ _) (e.hom.as.naturality _) ?_ ?_ ((mbta2_iff_prism θ A).1 (h A)))
  · exact U'.leftUnitor.hom.naturality_naturality (e.appIso A).hom
  · refine tensorNat_conj_horizontal S' (θ.unitMod ≪≫ (λ_ _).symm) (θ'.unitMod ≪≫ (λ_ _).symm)
      (idNat (θ.app A)).symm (idNat (θ'.app A)).symm _ _ _ _ ?_ (by simp [idNat])
    change H₁.ι.hom ◁ e.hom.as.app U.unit ≫ θ'.unitMod.hom ≫ (λ_ H₂.ι.hom).inv =
      (θ.unitMod.hom ≫ (λ_ H₂.ι.hom).inv) ≫ 𝟙 (𝟙 U'.unit) ▷ H₂.ι.hom
    rw [id_whiskerRight, Category.comp_id, reassoc_of% hu]

/-- (MBTA3) passes along invertible monoidal modifications. -/
theorem STIso.mbta3 {θ θ' : MonoidalTransformationData H₁ H₂} (e : STIso θ θ')
    (ht : TensorComm θ θ' e.hom.as) (hu : UnitComm θ θ' e.hom.as) (h : θ.MBTA3) : θ'.MBTA3 := by
  intro A
  refine (mbta3_iff_prism θ' A).2 (UnitAxiomPrism.of_iso
    (S'.tensorHomIso (e.appIso A) (e.appIso U.unit)) (e.appIso (S.tensorObj A U.unit))
    (e.appIso A) (S'.tensorHomIso (e.appIso A) (Iso.refl (𝟙 U'.unit)))
    (ht _ _) (e.hom.as.naturality _) ?_ ?_ ((mbta3_iff_prism θ A).1 (h A)))
  · exact U'.rightUnitor.hom.naturality_naturality (e.appIso A).hom
  · refine tensorNat_conj_horizontal S' (idNat (θ.app A)).symm (idNat (θ'.app A)).symm
      (θ.unitMod ≪≫ (λ_ _).symm) (θ'.unitMod ≪≫ (λ_ _).symm) _ _ _ _ (by simp [idNat]) ?_
    change H₁.ι.hom ◁ e.hom.as.app U.unit ≫ θ'.unitMod.hom ≫ (λ_ H₂.ι.hom).inv =
      (θ.unitMod.hom ≫ (λ_ H₂.ι.hom).inv) ≫ 𝟙 (𝟙 U'.unit) ▷ H₂.ι.hom
    rw [id_whiskerRight, Category.comp_id, reassoc_of% hu]

/-- The axioms of a monoidal transformation pass along invertible monoidal modifications. -/
theorem STIso.isMonoidalTransformation {θ θ' : MonoidalTransformationData H₁ H₂}
    (e : STIso θ θ') (ht : TensorComm θ θ' e.hom.as) (hu : UnitComm θ θ' e.hom.as)
    (h : θ.IsMonoidalTransformation) : θ'.IsMonoidalTransformation :=
  ⟨e.mbta1 ht h.mbta1, e.mbta2 ht hu h.mbta2, e.mbta3 ht hu h.mbta3⟩

variable (θ : MonoidalTransformationData H₁ H₂) (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))

include hθ in
/-- The axioms of a monoidal transformation cancel transformations with equivalences as
components: if `θ` and `θ ≫ ψ` satisfy them, then so does `ψ`. -/
theorem isMonoidalTransformation_of_comp (ψ : MonoidalTransformationData H₂ H₃)
    (h : θ.IsMonoidalTransformation) (hc : (compMTD θ ψ).IsMonoidalTransformation) :
    ψ.IsMonoidalTransformation := by
  refine ⟨fun A B C => ?_, fun A => ?_, fun A => ?_⟩
  · refine (mbta1_iff_prism ψ A B C).2 (AssocAxiomPrism.of_comp
      (τ₃ := tensorator S'.tensor (S'.tensorHom (θ.app A) (θ.app B))
          (S'.tensorHom (ψ.app A) (ψ.app B)) (θ.app C) (ψ.app C) ≪≫
        S'.tensorHomIso (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B))
          (Iso.refl _))
      (τ₁₂ := tensorator S'.tensor (θ.app (S.tensorObj A B)) (ψ.app (S.tensorObj A B)) (θ.app C)
        (ψ.app C))
      (τ₃' := tensorator S'.tensor (θ.app A) (ψ.app A) (S'.tensorHom (θ.app B) (θ.app C))
          (S'.tensorHom (ψ.app B) (ψ.app C)) ≪≫
        S'.tensorHomIso (Iso.refl _) (tensorator S'.tensor (θ.app B) (ψ.app B) (θ.app C)
          (ψ.app C)))
      (τ₂₃ := tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app (S.tensorObj B C))
        (ψ.app (S.tensorObj B C)))
      ((mbta1_iff_prism θ A B C).1 (h.mbta1 A B C)) ?_
      (whiskerLeft_injective_of_isEquivalence
        (isEquivalence_tensorHom S' (isEquivalence_tensorHom S' (hθ A) (hθ B)) (hθ C))))
    have e₁ := tensorNat_vcomp S' (θ.tensorMod A B) (ψ.tensorMod A B) (idNat (θ.app C))
      (idNat (ψ.app C)) (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B))
      (Iso.refl _) ((compMTD θ ψ).tensorMod A B) (idNat ((compMTD θ ψ).app C)) rfl
      (idNat_comp _ _)
    have e₂ := tensorNat_vcomp S' (idNat (θ.app A)) (idNat (ψ.app A)) (θ.tensorMod B C)
      (ψ.tensorMod B C) (Iso.refl _)
      (tensorator S'.tensor (θ.app B) (ψ.app B) (θ.app C) (ψ.app C))
      (idNat ((compMTD θ ψ).app A)) ((compMTD θ ψ).tensorMod B C) (idNat_comp _ _) rfl
    have eA := assocNat_comp S' (θ.app A) (ψ.app A) (θ.app B) (ψ.app B) (θ.app C) (ψ.app C)
    exact AssocAxiomPrism.congr e₁ eA e₂
      ((mbta1_iff_prism (compMTD θ ψ) A B C).1 (hc.mbta1 A B C))
  · refine (mbta2_iff_prism ψ A).2 (UnitAxiomPrism.of_comp
      (τ := tensorator S'.tensor (θ.app U.unit) (ψ.app U.unit) (θ.app A) (ψ.app A))
      (τt := tensorLeftIdComp S' U'.unit (θ.app A) (ψ.app A))
      ((mbta2_iff_prism θ A).1 (h.mbta2 A)) ?_
      (whiskerLeft_injective_of_isEquivalence
        (isEquivalence_tensorHom S' (Bicategory.IsEquivalence.id _) (hθ A))))
    have hc' := (mbta2_iff_prism (compMTD θ ψ) A).1 (hc.mbta2 A)
    rw [unitSquareL_comp] at hc'
    rw [← lNat_comp]
    exact hc'
  · refine (mbta3_iff_prism ψ A).2 (UnitAxiomPrism.of_comp
      (τ := tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app U.unit) (ψ.app U.unit))
      (τt := tensorRightIdComp S' U'.unit (θ.app A) (ψ.app A))
      ((mbta3_iff_prism θ A).1 (h.mbta3 A)) ?_
      (whiskerLeft_injective_of_isEquivalence
        (isEquivalence_tensorHom S' (hθ A) (Bicategory.IsEquivalence.id _))))
    have hc' := (mbta3_iff_prism (compMTD θ ψ) A).1 (hc.mbta3 A)
    rw [unitSquareR_comp] at hc'
    rw [← rNat_comp]
    exact hc'

include hθ in
/-- Tensor cells `P` of a transformation `ψ` that make `m : 1 → θ ≫ ψ` compatible with the
tensor constraints are natural. -/
theorem tensorModNaturality_of_unit
    (ψ : Pseudofunctor.StrongTrans H₂.toPseudofunctor H₁.toPseudofunctor)
    (P : ∀ A B : M, S'.tensorHom (ψ.app A) (ψ.app B) ≫ H₁.χ.hom.app (A, B) ≅
      H₂.χ.hom.app (A, B) ≫ ψ.app (S.tensorObj A B))
    (m : ∀ a, 𝟙 (H₁.obj a) ≅ θ.app a ≫ ψ.app a)
    (hm : ∀ {a b : M} (f : a ⟶ b), H₁.map f ◁ (m b).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans ψ).naturality f).hom =
      ((Pseudofunctor.StrongTrans.id H₁.toPseudofunctor).naturality f).hom ≫
        (m a).hom ▷ H₁.map f)
    (hP : ∀ A B, S'.tensor.map₂ ((m A).hom ×ₘ (m B).hom) ▷ H₁.χ.hom.app (A, B) ≫
        (whiskerRightIso (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B)).symm _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ (P A B) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (θ.tensorMod A B) _ ≪≫ α_ _ _ _).hom =
      (idTensorMod H₁ A B).hom ≫ H₁.χ.hom.app (A, B) ◁ (m (S.tensorObj A B)).hom) :
    TensorModNaturality ψ P := by
  intro A B A' B' f g
  refine tensorNatPrism_of_comp (tens := tensorator S'.tensor _ _ _ _)
    (tens' := tensorator S'.tensor _ _ _ _) (θ.tensorMod_naturality f g)
    (aux2_tensorNat_paste S' (θ.naturality f) (ψ.naturality f) (θ.naturality g)
      (ψ.naturality g)) ?_
    (whiskerLeft_injective_of_isEquivalence (isEquivalence_tensorHom S' (hθ A) (hθ B)))
  exact tensorNatPrism_of_iso
    (ρ := (Pseudofunctor.StrongTrans.id H₁.toPseudofunctor).naturality (S.tensorHom f g))
    (σ := (Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans ψ).naturality (S.tensorHom f g))
    (S'.tensorHomIso (m A) (m B)) (S'.tensorHomIso (m A') (m B')) (m (S.tensorObj A B))
    (m (S.tensorObj A' B')) (hP A B) (hP A' B')
    (tensorNat_conj_horizontal S'
      ((Pseudofunctor.StrongTrans.id H₁.toPseudofunctor).naturality f)
      ((Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans ψ).naturality f)
      ((Pseudofunctor.StrongTrans.id H₁.toPseudofunctor).naturality g)
      ((Pseudofunctor.StrongTrans.vcomp θ.toStrongTrans ψ).naturality g)
      (m A) (m A') (m B) (m B') (hm f) (hm g))
    (hm (S.tensorHom f g)) (law_id_tensorMod_naturality H₁ f g)

/-- A tensor constraint `P` defined as the mate of `Q` makes the unit compatible, over plain
cells. -/
theorem core_rightInverse_tensor {C : Type*} [Bicategory C] {p₁ p₂ z₁ z₂ : C} {I : p₁ ⟶ p₁}
    {K : p₁ ⟶ p₂} {L : p₂ ⟶ p₁} {KL : p₁ ⟶ p₁} {χ₁ : p₁ ⟶ z₁} {χ₂ : p₂ ⟶ z₂} {e : z₁ ⟶ z₂}
    {k : z₂ ⟶ z₁} {J : z₁ ⟶ z₁} (eM : I ≅ KL) (τ : K ≫ L ≅ KL) (Q : K ≫ χ₂ ≅ χ₁ ≫ e)
    (X : I ≫ χ₁ ≅ χ₁ ≫ J) (mZ : J ≅ e ≫ k) (P : L ≫ χ₁ ≅ χ₂ ≫ k)
    (hP : K ◁ P.hom = ((α_ _ _ _).symm ≪≫ whiskerRightIso τ χ₁ ≪≫ whiskerRightIso eM.symm χ₁ ≪≫
      X ≪≫ whiskerLeftIso χ₁ mZ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Q.symm k ≪≫
      α_ _ _ _).hom) :
    eM.hom ▷ χ₁ ≫ (whiskerRightIso τ.symm χ₁ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso K P ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Q k ≪≫ α_ _ _ _).hom =
      X.hom ≫ χ₁ ◁ mZ.hom := by
  simp [hP]

/-- Whiskering on the left with an equivalence 1-cell is surjective on invertible 2-cells. -/
theorem exists_whiskerLeftIso_eq {C : Type*} [Bicategory C] {a b c : C} {f : a ⟶ b}
    (h : Bicategory.IsEquivalence f) {g g' : b ⟶ c} (i : f ≫ g ≅ f ≫ g') :
    ∃ j : g ≅ g', f ◁ j.hom = i.hom := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨((Bicategory.Equivalence.mkOfAdjointifyCounit η
      ε).precompEquivalence c).fullyFaithfulFunctor.preimageIso i,
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η
      ε).precompEquivalence c).fullyFaithfulFunctor.map_preimage i.hom⟩

include hθ in
/-- Transformation data with equivalences as components have a right inverse up to an invertible
monoidal modification, again with equivalences as components: the tensor and unit constraints of
the inverse are the mates of those of `θ`. -/
theorem exists_rightInverse :
    ∃ (ψ : MonoidalTransformationData H₂ H₁) (e : STIso (idMTD H₁) (compMTD θ ψ)),
      TensorComm (idMTD H₁) (compMTD θ ψ) e.hom.as ∧
        UnitComm (idMTD H₁) (compMTD θ ψ) e.hom.as ∧
        ∀ a, Bicategory.IsEquivalence (ψ.app a) := by
  obtain ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app
    (F := H₁.toPseudofunctor) (G := H₂.toPseudofunctor) θ.toStrongTrans hθ
  let m : ∀ a, 𝟙 (H₁.obj a) ≅ θ.app a ≫ ψ.app a := fun a =>
    { hom := η.hom.as.app a
      inv := η.inv.as.app a
      hom_inv_id := congrArg (fun z => z.as.app a) η.hom_inv_id
      inv_hom_id := congrArg (fun z => z.as.app a) η.inv_hom_id }
  let n : ∀ a, ψ.app a ≫ θ.app a ≅ 𝟙 (H₂.obj a) := fun a =>
    { hom := ε.hom.as.app a
      inv := ε.inv.as.app a
      hom_inv_id := congrArg (fun z => z.as.app a) ε.hom_inv_id
      inv_hom_id := congrArg (fun z => z.as.app a) ε.inv_hom_id }
  choose P hP using fun A B : M =>
    exists_whiskerLeftIso_eq (isEquivalence_tensorHom S' (hθ A) (hθ B))
      (g := S'.tensorHom (ψ.app A) (ψ.app B) ≫ H₁.χ.hom.app (A, B))
      (g' := H₂.χ.hom.app (A, B) ≫ ψ.app (S.tensorObj A B))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso
          (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B)) _ ≪≫
        whiskerRightIso (S'.tensorHomIso (m A) (m B)).symm _ ≪≫ idTensorMod H₁ A B ≪≫
        whiskerLeftIso _ (m (S.tensorObj A B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (θ.tensorMod A B).symm _ ≪≫ α_ _ _ _)
  have hm : ∀ A B, S'.tensor.map₂ ((m A).hom ×ₘ (m B).hom) ▷ H₁.χ.hom.app (A, B) ≫
      (whiskerRightIso (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B)).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (P A B) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (θ.tensorMod A B) _ ≪≫ α_ _ _ _).hom =
      (idTensorMod H₁ A B).hom ≫ H₁.χ.hom.app (A, B) ◁ (m (S.tensorObj A B)).hom := fun A B => by
    exact core_rightInverse_tensor (S'.tensorHomIso (m A) (m B))
      (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B)) (θ.tensorMod A B)
      (idTensorMod H₁ A B) (m (S.tensorObj A B)) (P A B) (hP A B)
  refine ⟨{ toStrongTrans := ψ
            tensorMod := P
            tensorMod_naturality :=
              tensorModNaturality_of_unit θ hθ ψ P m (fun f => η.hom.as.naturality f) hm
            unitMod := whiskerRightIso θ.unitMod.symm (ψ.app U.unit) ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso H₁.ι.hom (m U.unit).symm ≪≫ ρ_ H₁.ι.hom },
    η, hm, ?_, fun a => ⟨θ.app a, ⟨(n a).symm⟩, ⟨(m a).symm⟩⟩⟩
  change H₁.ι.hom ◁ (m U.unit).hom ≫ ((α_ _ _ _).inv ≫ θ.unitMod.hom ▷ ψ.app U.unit ≫
    θ.unitMod.inv ▷ ψ.app U.unit ≫ (α_ _ _ _).hom ≫ H₁.ι.hom ◁ (m U.unit).inv ≫
      (ρ_ H₁.ι.hom).hom) = (ρ_ H₁.ι.hom).hom
  simp

end Data

section Braided

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}

/-- (BTA1) passes along invertible monoidal modifications. -/
theorem STIso.bta1
    {θ θ' : MonoidalTransformationData H₁.toMonoidalHomomorphismData
      H₂.toMonoidalHomomorphismData}
    (e : STIso θ θ') (ht : TensorComm θ θ' e.hom.as) (h : BTA1 θ) : BTA1 θ' := by
  intro A B
  exact braidingPrism_of_iso (S'.tensorHomIso (e.appIso A) (e.appIso B))
    (S'.tensorHomIso (e.appIso B) (e.appIso A)) (e.appIso (S.tensorObj A B))
    (e.appIso (S.tensorObj B A)) (ht A B) (ht B A) (e.hom.as.naturality _)
    (Sm'.braiding.hom.naturality_naturality (f := θ.app A ×ₘ θ.app B)
      (g := θ'.app A ×ₘ θ'.app B) ((e.appIso A).hom, (e.appIso B).hom)) (h A B)

/-- (BTA1) cancels transformations with equivalences as components. -/
theorem bta1_of_comp (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))
    (ψ : MonoidalTransformationData H₂.toMonoidalHomomorphismData H₃.toMonoidalHomomorphismData)
    (hc : BTA1 (compMTD θ.toMonoidalTransformationData ψ)) : BTA1 ψ := by
  intro A B
  refine braidingPrism_of_comp (τ := tensorator S'.tensor _ _ _ _)
    (τs := tensorator S'.tensor _ _ _ _)
    (N := (compMTD θ.toMonoidalTransformationData ψ).naturality (Sm.braiding.bApp A B))
    (by simp [compMTD, Pseudofunctor.StrongTrans.vcomp]; rfl) (θ.bta1 A B) ?_
    (whiskerLeft_injective_of_isEquivalence (isEquivalence_tensorHom S' (hθ A) (hθ B)))
  have e : (Sm'.braiding.bNat (θ.app A ≫ ψ.app A) (θ.app B ≫ ψ.app B)).hom =
      (tensorator S'.tensor (θ.app A) (ψ.app A) (θ.app B) (ψ.app B)).inv ▷
          Sm'.braiding.bApp (H₃.obj A) (H₃.obj B) ≫ (α_ _ _ _).hom ≫
        S'.tensorHom (θ.app A) (θ.app B) ◁ (Sm'.braiding.bNat (ψ.app A) (ψ.app B)).hom ≫
        (α_ _ _ _).inv ≫
        (Sm'.braiding.bNat (θ.app A) (θ.app B)).hom ▷ S'.tensorHom (ψ.app B) (ψ.app A) ≫
        (α_ _ _ _).hom ≫ Sm'.braiding.bApp (H₁.obj A) (H₁.obj B) ◁
          (tensorator S'.tensor (θ.app B) (ψ.app B) (θ.app A) (ψ.app A)).hom := by
    have := Pseudofunctor.StrongTrans.naturality_comp_hom Sm'.braiding.hom
      (θ.app A ×ₘ θ.app B) (ψ.app A ×ₘ ψ.app B)
    refine this.trans ?_
    simp [tensorator, Braiding.bNat, Braiding.bApp, Bicategory.Prod.swap, StrictPseudofunctor.mk']
    erw [Iso.trans_inv, Iso.refl_inv, Category.comp_id]
    rfl
  rw [← e]
  exact hc A B

end Braided

end SymBicatGeneral
