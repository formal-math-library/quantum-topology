/-
Tests for the composite of symmetric monoidal homomorphisms and for equivalences of symmetric
monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic.Sanity
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Sanity
import Canon.Lemmas.Bicategory.ChaoticShift
import Canon.Lemmas.Bicategory.ChaoticSymmetricHomData
import Canon.Lemmas.Bicategory.DeloopFourCoboundary
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.DeloopFourTwistedSymmetric
import Canon.Lemmas.Bicategory.DeloopFourUnit
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.LocallyDiscreteComposite
import Canon.Lemmas.Bicategory.SymBicatInverse
import Canon.Lemmas.Bicategory.ThinSymmetricBundle
import Canon.Lemmas.FurtherTheory.Bicategory.CompositeWithIdentity

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.CompositionSanity

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {M'' : SymMonBicat.{w₃, v₃, u₃}} (H : SymmetricMonoidalHomomorphism M M')
  (K : SymmetricMonoidalHomomorphism M' M'')

/-- The underlying homomorphism of `KH` is `H` followed by `K`. -/
theorem comp_toPseudofunctor :
    (H.comp K).toPseudofunctor = H.toPseudofunctor.comp K.toPseudofunctor :=
  rfl

/-- The component of `χ_{KH}` is `χ_K` at `(H a, H b)` followed by `K(χ_H)` at `(a, b)`. -/
theorem comp_χ_app (a b : M.carrier) :
    (H.comp K).χ.hom.app (a, b) = K.χ.hom.app (H.obj a, H.obj b) ≫ K.map (H.χ.hom.app (a, b)) :=
  rfl

/-- The unit comparison of `KH` is `ι_K` followed by `K(ι_H)`, with adjoint inverse `K(ι•_H)`
followed by `ι•_K`. -/
theorem comp_ι :
    (H.comp K).ι.hom = K.ι.hom ≫ K.map H.ι.hom ∧
      (H.comp K).ι.inv = K.map H.ι.inv ≫ K.ι.inv :=
  ⟨rfl, rfl⟩

/-- The data under the composite are the composite of the data. -/
theorem comp_data :
    (H.comp K).toSyllepticMonoidalHomomorphismData =
      SymBicatComp.compositeData (Sm := M.symmetric) (Sm' := M'.symmetric)
        (Sm'' := M''.symmetric) H.toSyllepticMonoidalHomomorphismData
        K.toSyllepticMonoidalHomomorphismData :=
  rfl

end General

section UnitLaws

open FurtherTheory.CompositeWithIdentity

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A composite with the identity after it keeps the braiding constraint, up to unitors, in any
target. -/
theorem comp_idHom_u (H : SymmetricMonoidalHomomorphism M M') (A B : M.carrier) :
    ((H.comp (SymMonBicat.idHom M')).u A B).hom ≫
        (λ_ (H.χ.hom.app (A, B))).hom ▷ H.map (M.sylleptic.braiding.bApp A B) =
      M'.sylleptic.braiding.bApp (H.obj A) (H.obj B) ◁ (λ_ (H.χ.hom.app (B, A))).hom ≫
        (H.u A B).hom :=
  braidPaste_id_right (H.u A B)

/-- A composite with the identity before it keeps the braiding constraint, up to the unit
constraint of the homomorphism. -/
theorem idHom_comp_u (K : SymmetricMonoidalHomomorphism M M') (A B : M.carrier) :
    (((SymMonBicat.idHom M).comp K).u A B).hom ≫
        (K.χ.hom.app (A, B) ◁ (K.mapId (M.monoidal.tensorObj A B)).hom ≫ (ρ_ _).hom) ▷
          K.map (M.sylleptic.braiding.bApp A B) =
      M'.sylleptic.braiding.bApp (K.obj A) (K.obj B) ◁
          (K.χ.hom.app (B, A) ◁ (K.mapId (M.monoidal.tensorObj B A)).hom ≫ (ρ_ _).hom) ≫
        (K.u A B).hom :=
  braidPaste_id_left K.toPseudofunctor (K.u A B)

/-- Right unit law for `γ`, in any target: up to unitors the cell is the one of the first
factor. -/
theorem comp_idHom_γ (H : SymmetricMonoidalHomomorphism M M') (A : M.carrier) :
    ((H.comp (SymMonBicat.idHom M')).γ A).hom ≫
        (M'.monoidal.toTensorAssociator.tensorHomIso (λ_ H.ι.hom) (Iso.refl _)).hom ▷ _ ≫
        _ ◁ (λ_ (H.χ.hom.app (M.monoidal.tensorUnit.unit, A))).hom ▷ _ =
      (H.γ A).hom :=
  unitPaste_left (M'.monoidal.tensor.mapId _) (H.γ A) (mapComp₃_id_hom _) _
    (M'.monoidal.toTensorAssociator.tensorHomIso (λ_ H.ι.hom) (Iso.refl _))
    (tensorator_idLeft M'.monoidal.tensor H.ι.hom)

/-- Right unit law for `δ`, in any target. -/
theorem comp_idHom_δ (H : SymmetricMonoidalHomomorphism M M') (A : M.carrier) :
    ((H.comp (SymMonBicat.idHom M')).δ A).hom =
      (M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _) (λ_ H.ι.hom)).hom ▷ _ ≫
        _ ◁ (λ_ (H.χ.hom.app (A, M.monoidal.tensorUnit.unit))).hom ▷ _ ≫ (H.δ A).hom :=
  unitPaste_right (M'.monoidal.tensor.mapId _) (H.δ A) (mapComp₃_id_inv _) _
    (M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _) (λ_ H.ι.hom))
    (tensorator_idRight M'.monoidal.tensor H.ι.hom)

/-- Right unit law for `ω`, in any target. -/
theorem comp_idHom_ω (H : SymmetricMonoidalHomomorphism M M') (A B C : M.carrier) :
    ((H.comp (SymMonBicat.idHom M')).ω A B C).hom ≫
        _ ◁ ((M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _)
            (λ_ (H.χ.hom.app (B, C)))).hom ▷ _ ≫
          _ ◁ (λ_ (H.χ.hom.app (A, M.monoidal.tensorObj B C))).hom) =
      (M'.monoidal.toTensorAssociator.tensorHomIso (λ_ (H.χ.hom.app (A, B))) (Iso.refl _)).hom ▷ _ ≫
        _ ◁ (λ_ (H.χ.hom.app (M.monoidal.tensorObj A B, C))).hom ▷ _ ≫ (H.ω A B C).hom :=
  omegaPaste_id (M'.monoidal.tensor.mapId _) (M'.monoidal.tensor.mapId _) (H.ω A B C)
    (mapComp₃_id_both _) _ _ (tensorator_left M'.monoidal.tensor _) _
    (tensor_refl M'.monoidal.tensor _ _)
    _ _ (tensorator_right M'.monoidal.tensor _)

/-- Left unit law for `γ`, in any target: up to unitors and the unit constraint of the
homomorphism the cell is the one of the second factor. -/
theorem idHom_comp_γ (K : SymmetricMonoidalHomomorphism M M') (A : M.carrier) :
    (((SymMonBicat.idHom M).comp K).γ A).hom ≫
        (M'.monoidal.toTensorAssociator.tensorHomIso
          (whiskerLeftIso _ (K.mapId M.monoidal.tensorUnit.unit) ≪≫ ρ_ K.ι.hom)
          (Iso.refl _)).hom ▷ _ ≫
        _ ◁ (K.χ.hom.app (M.monoidal.tensorUnit.unit, A) ◁
          (K.mapId (M.monoidal.tensorObj M.monoidal.tensorUnit.unit A)).hom ≫ (ρ_ _).hom) ▷ _ =
      (K.γ A).hom :=
  unitPaste_left_of_naturality (K.γ A) _ _ _ _
    (K.χ.hom.naturality_id (M.monoidal.tensorUnit.unit, A))
    _ (mapGamma_id K.toPseudofunctor (M.monoidal.tensor.mapId _) _) _
    (M'.monoidal.toTensorAssociator.tensorHomIso
      (whiskerLeftIso _ (K.mapId M.monoidal.tensorUnit.unit) ≪≫ ρ_ K.ι.hom) (Iso.refl _))
    (tensorator_unit M'.monoidal.tensor K.ι.hom (K.mapId _) (K.mapId _))

/-- Left unit law for `δ`, in any target. -/
theorem idHom_comp_δ (K : SymmetricMonoidalHomomorphism M M') (A : M.carrier) :
    (((SymMonBicat.idHom M).comp K).δ A).hom =
      (M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _)
          (whiskerLeftIso _ (K.mapId M.monoidal.tensorUnit.unit) ≪≫ ρ_ K.ι.hom)).hom ▷ _ ≫
        _ ◁ (K.χ.hom.app (A, M.monoidal.tensorUnit.unit) ◁
          (K.mapId (M.monoidal.tensorObj A M.monoidal.tensorUnit.unit)).hom ≫ (ρ_ _).hom) ▷ _ ≫
      (K.δ A).hom :=
  unitPaste_right_of_naturality (K.δ A) _ _ _ _
    (K.χ.hom.naturality_id (A, M.monoidal.tensorUnit.unit))
    _ (mapDelta_id K.toPseudofunctor (M.monoidal.tensor.mapId _) _) _
    (M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _)
      (whiskerLeftIso _ (K.mapId M.monoidal.tensorUnit.unit) ≪≫ ρ_ K.ι.hom))
    (tensorator_unit_split M'.monoidal.tensor K.ι.hom (K.mapId _) (K.mapId _))

/-- Left unit law for `ω`, in any target. -/
theorem idHom_comp_ω (K : SymmetricMonoidalHomomorphism M M') (A B C : M.carrier) :
    (((SymMonBicat.idHom M).comp K).ω A B C).hom ≫
        _ ◁ ((M'.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _)
            (whiskerLeftIso _ (K.mapId (M.monoidal.tensorObj B C)) ≪≫
              ρ_ (K.χ.hom.app (B, C)))).hom ▷ _ ≫
          _ ◁ (K.χ.hom.app (A, M.monoidal.tensorObj B C) ◁
            (K.mapId (M.monoidal.tensorObj A (M.monoidal.tensorObj B C))).hom ≫ (ρ_ _).hom)) =
      (M'.monoidal.toTensorAssociator.tensorHomIso
          (whiskerLeftIso _ (K.mapId (M.monoidal.tensorObj A B)) ≪≫ ρ_ (K.χ.hom.app (A, B)))
          (Iso.refl _)).hom ▷ _ ≫
        _ ◁ (K.χ.hom.app (M.monoidal.tensorObj A B, C) ◁
          (K.mapId (M.monoidal.tensorObj (M.monoidal.tensorObj A B) C)).hom ≫ (ρ_ _).hom) ▷ _ ≫
        (K.ω A B C).hom :=
  omegaPaste_of_naturality (K.ω A B C) _ _ _ _ _ _ _ _
    (K.χ.hom.naturality_id (M.monoidal.tensorObj A B, C))
    (K.χ.hom.naturality_id (A, M.monoidal.tensorObj B C))
    _ (mapOmega_id K.toPseudofunctor (M.monoidal.tensor.mapId _) (M.monoidal.tensor.mapId _) _)
    _ _ _ (tensorator_split_left M'.monoidal.tensor _ (K.mapId _) (K.mapId _))
    _ _ (tensorator_merge_right M'.monoidal.tensor _ (K.mapId _) (K.mapId _))

end UnitLaws

section Deloop

open DeloopFour

/-- Homomorphisms with the same data are equal. -/
theorem ext_data {M : SymMonBicat.{0, 0, 0}} {M' : SymMonBicat.{0, 0, 0}}
    (H H' : SymmetricMonoidalHomomorphism M M')
    (h : H.toSyllepticMonoidalHomomorphismData = H'.toSyllepticMonoidalHomomorphismData) :
    H = H' := by
  have key : ∀ (D : SyllepticMonoidalHomomorphismData M.symmetric.toSyllepticMonoidalBicategory
      M'.symmetric.toSyllepticMonoidalBicategory) (_ : D = H'.toSyllepticMonoidalHomomorphismData)
      h₁ h₂ b₁ b₂, ({ __ := D, hta1 := h₁, hta2 := h₂, bha1 := b₁, bha2 := b₂ } :
        SymmetricMonoidalHomomorphism M M') = H' := by
    rintro _ rfl _ _ _ _
    rfl
  exact key _ h H.hta1 H.hta2 H.bha1 H.bha2

/-- In the double delooping of `ℤ/4` the composite of the homomorphisms `(k; γ)` and `(k₂; γ₂)`
is the homomorphism `(k₂ k; k₂ γ + γ₂)`. -/
theorem deloop_comp_eq (p m y p' m' y' p'' m'' y'' k g k₂ g₂ : ZMod 4) :
    (symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂) =
      symHom p m y p'' m'' y'' (k₂ * k) (k₂ * g + g₂) := by
  have h : ∀ p y p' y' k : ZMod 4,
      2 * (k * y - y' + (k * p - p')) = 2 * (k * (p + y) + p' + y') := by decide
  refine ext_data _ _ ((comp_data _ _).trans ?_)
  refine ((SymBicatComp.Sanity.deloop_compData_eq p m y p' m' y' p'' m'' y'' k _ g _ _
    k₂ _ g₂ _ _ (h p y p' y' k) (h p' y' p'' y'' k₂)).trans ?_)
  change syllepticData p m y p'' m'' y'' _ _ _ _ _
      (sha1_comp (h p y p' y' k) (h p' y' p'' y'' k₂)) =
    syllepticData p m y p'' m'' y'' _ _ _ _ _ (h p y p'' y'' (k₂ * k))
  congr 1 <;> ring

/-- The cells of a composite in the double delooping: `ω = k₂ω + ω₂`, `γ = k₂γ + γ₂`,
`u = k₂u + u₂`. -/
theorem deloop_comp_cells (p m y p' m' y' p'' m'' y'' k g k₂ g₂ : ZMod 4) :
    val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).ω
        pt pt pt).hom = k₂ * (k * p - p') + (k₂ * p' - p'') ∧
      val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).γ pt).hom =
        k₂ * g + g₂ ∧
      val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).u pt pt).hom =
        k₂ * (k * y - y' + (k * p - p')) + (k₂ * y' - y'' + (k₂ * p' - p'')) := by
  rw [deloop_comp_eq]
  refine ⟨?_, ?_, ?_⟩
  · change k₂ * k * p - p'' = _
    ring
  · rfl
  · change k₂ * k * y - y'' + (k₂ * k * p - p'') = _
    ring

/-- The cell `δ` of a composite in the double delooping is `k₂δ + δ₂`, where the member `(k; γ)`
has `δ = kπ - π' - kμ + μ' - γ`; it is not the cell of either factor. -/
theorem deloop_comp_δ (p m y p' m' y' p'' m'' y'' k g k₂ g₂ : ZMod 4) :
    val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).δ pt).hom =
      k₂ * (k * p - p' - k * m + m' - g) + (k₂ * p' - p'' - k₂ * m' + m'' - g₂) := by
  rw [deloop_comp_eq]
  change k₂ * k * p - p'' - k₂ * k * m + m'' - (k₂ * g + g₂) = _
  ring

/-- The cells of a composite are forced by the axioms: data on the same homomorphism, with the
same `γ`, that satisfy (HTA1), (HTA2) and (BHA2) have the cells `ω`, `δ` and `u` of the
composite. -/
theorem deloop_comp_cells_forced (p m y p' m' y' p'' m'' y'' k g k₂ g₂ w d v : ZMod 4)
    (h₁ : (homData (k₂ * k) w (k₂ * g + g₂) d).HTA1 (monoidal p m) (monoidal p'' m''))
    (h₂ : (homData (k₂ * k) w (k₂ * g + g₂) d).HTA2 (monoidal p m) (monoidal p'' m''))
    (h₃ : (braidedData p m y p'' m'' y'' (k₂ * k) w (k₂ * g + g₂) d v).BHA2) :
    val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).ω
        pt pt pt).hom = w ∧
      val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).δ pt).hom = d ∧
      val (((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).u pt pt).hom =
        v := by
  have hw := (hta1_iff _ _ _ _ _ _ _ _).1 h₁
  have hd := (hta2_iff _ _ _ _ _ _ _ _).1 h₂
  have hv := (bha2_iff _ _ _ _ _ _ _ _ _ _ _).1 h₃
  rw [deloop_comp_eq]
  subst hw hv
  refine ⟨rfl, ?_, rfl⟩
  change k₂ * k * p - p'' - k₂ * k * m + m'' - (k₂ * g + g₂) = d
  rw [← hd, add_sub_cancel_left]

/-- Values of all four cells of one composite: for `π = 1`, `S = 2`, `μ⁻¹ = 3` in the source, zero
structure in the middle and in the target, `(1; γ = 1)` followed by `(3; γ = 2)` has `ω = 3`,
`γ = 1`, `δ = 1` and `u = 1`. -/
theorem deloop_comp_cells_val :
    val (((symHom 1 3 2 0 0 0 1 1).comp (symHom 0 0 0 0 0 0 3 2)).ω pt pt pt).hom = 3 ∧
      val (((symHom 1 3 2 0 0 0 1 1).comp (symHom 0 0 0 0 0 0 3 2)).γ pt).hom = 1 ∧
      val (((symHom 1 3 2 0 0 0 1 1).comp (symHom 0 0 0 0 0 0 3 2)).δ pt).hom = 1 ∧
      val (((symHom 1 3 2 0 0 0 1 1).comp (symHom 0 0 0 0 0 0 3 2)).u pt pt).hom = 1 :=
  ⟨(deloop_comp_cells 1 3 2 0 0 0 0 0 0 1 1 3 2).1.trans (by decide),
    (deloop_comp_cells 1 3 2 0 0 0 0 0 0 1 1 3 2).2.1.trans (by decide),
    (deloop_comp_δ 1 3 2 0 0 0 0 0 0 1 1 3 2).trans (by decide),
    (deloop_comp_cells 1 3 2 0 0 0 0 0 0 1 1 3 2).2.2.trans (by decide)⟩

/-- The unit and the counit of `ι_{KH}` are pasted from those of `ι_K` and the images under `K` of
those of `ι_H`: for units `q`, `q₂` over multiplication by `k`, `k₂` they are `q₂ + k₂q` and
`-(q₂ + k₂q)`. -/
theorem deloop_comp_ι_unit (k q k₂ q₂ : ZMod 4) :
    val ((symHomUnit k 0 q).comp (symHomUnit k₂ 0 q₂)).ι.unit.hom = q₂ + k₂ * q ∧
      val ((symHomUnit k 0 q).comp (symHomUnit k₂ 0 q₂)).ι.counit.hom = -(q₂ + k₂ * q) := by
  revert k q k₂ q₂
  decide +kernel

/-- The order of composition: `(2; γ = 0)` followed by `(1; γ = 1)` has `γ = 1 · 0 + 1 = 1`, and
in the other order `γ = 2 · 1 + 0 = 2`. -/
theorem deloop_comp_order :
    val (((symHom 0 0 0 0 0 0 2 0).comp (symHom 0 0 0 0 0 0 1 1)).γ pt).hom = 1 ∧
      val (((symHom 0 0 0 0 0 0 1 1).comp (symHom 0 0 0 0 0 0 2 0)).γ pt).hom = 2 :=
  ⟨(deloop_comp_cells 0 0 0 0 0 0 0 0 0 2 0 1 1).2.1,
    (deloop_comp_cells 0 0 0 0 0 0 0 0 0 1 1 2 0).2.1⟩

/-- The homomorphism `(1; γ = 0)` of a structure to itself is neutral on both sides. -/
theorem deloop_comp_unit (p m y p' m' y' k g : ZMod 4) :
    (symHom p m y p m y 1 0).comp (symHom p m y p' m' y' k g) = symHom p m y p' m' y' k g ∧
      (symHom p m y p' m' y' k g).comp (symHom p' m' y' p' m' y' 1 0) =
        symHom p m y p' m' y' k g := by
  rw [deloop_comp_eq, deloop_comp_eq, mul_one, mul_zero, zero_add, one_mul, one_mul, add_zero]
  exact ⟨rfl, rfl⟩

/-- Composition is associative in the double delooping. -/
theorem deloop_comp_assoc (p m y p' m' y' p'' m'' y'' p₃ m₃ y₃ k g k₂ g₂ k₃ g₃ : ZMod 4) :
    ((symHom p m y p' m' y' k g).comp (symHom p' m' y' p'' m'' y'' k₂ g₂)).comp
        (symHom p'' m'' y'' p₃ m₃ y₃ k₃ g₃) =
      (symHom p m y p' m' y' k g).comp
        ((symHom p' m' y' p'' m'' y'' k₂ g₂).comp (symHom p'' m'' y'' p₃ m₃ y₃ k₃ g₃)) := by
  rw [deloop_comp_eq, deloop_comp_eq, deloop_comp_eq, deloop_comp_eq]
  congr 1 <;> ring

/-- The coherence cells and the naturality cells of `χ` of the second factor enter the pasting.
For the twisted endomorphisms `(k; i; g)` and `(k₂; i₂; g₂)`, with unit constraints and
naturality cells of `χ` of values `i`, `i₂`, the composite has unit constraint `k₂i + i₂`,
`ω = k₂i + i₂`, `u = -(k₂i + i₂)`, and unit cells `γ = k₂g + g₂ + 2i₂`, `δ = -γ`. -/
theorem deloop_comp_twisted (k i g k₂ i₂ g₂ : ZMod 4) :
    val (((symHomTw k i g).comp (symHomTw k₂ i₂ g₂)).mapId pt).hom = k₂ * i + i₂ ∧
      val (((symHomTw k i g).comp (symHomTw k₂ i₂ g₂)).ω pt pt pt).hom = k₂ * i + i₂ ∧
      val (((symHomTw k i g).comp (symHomTw k₂ i₂ g₂)).u pt pt).hom = -(k₂ * i + i₂) ∧
      val (((symHomTw k i g).comp (symHomTw k₂ i₂ g₂)).γ pt).hom = k₂ * g + g₂ + 2 * i₂ ∧
      val (((symHomTw k i g).comp (symHomTw k₂ i₂ g₂)).δ pt).hom = -(k₂ * g + g₂ + 2 * i₂) := by
  revert k i g k₂ i₂ g₂
  decide +kernel

/-- With trivial `γ` in both factors and all constraints of value `1` the composite of
`(1; 1; 0)` with itself has `γ = 2`: it is not assembled from the cells `γ` alone. -/
theorem deloop_comp_twisted_val :
    val (((symHomTw 1 1 0).comp (symHomTw 1 1 0)).γ pt).hom = 2 ∧
      val ((symHomTw 1 1 0).γ pt).hom = 0 :=
  ⟨(deloop_comp_twisted 1 1 0 1 1 0).2.2.2.1, rfl⟩

end Deloop

section Thin

universe u

variable {P Q R : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
  [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- For monotone additive maps `f`, `g` of ordered commutative monoids the composite of their
homomorphisms sends `x` to `g (f x)`. -/
theorem thin_comp_obj (f : P →+o Q) (g : Q →+o R) (x : P) :
    (((ThinModel.symHom f).comp (ThinModel.symHom g)).obj ⟨x⟩).as = g (f x) :=
  rfl

end Thin

section Chaotic

open ChaoticSymmetric

variable {M : Type} [Monoid M]

/-- The chaotic bicategory of a monoid as a symmetric monoidal bicategory: all laws hold, since
2-cells are unique. -/
def chaotic (t : M → M → M) (a b : M) : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid M)
  monoidal :=
    { toTensorAssociator := assoc t a
      pentagonator := pentagonator t a
      associahedron := associahedron t a
      tensorUnit := unit t a
      twoUnitors := twoUnitors t a
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic := (sm t a b).toSyllepticMonoidalBicategory
  isSymmetric := (sm t a b).symmetric

/-- A function on 1-cells, with components `c` of `χ` and `i` of `ι`, as a homomorphism. -/
def chaoticHom (h : M → M) (c i : M) (t : M → M → M) (a b : M) :
    SymmetricMonoidalHomomorphism (chaotic t a b) (chaotic t a b) where
  __ := symDataOf h c i t a b t a b
  hta1 := fun _ _ _ _ => twoCell_eq _ _
  hta2 := fun _ _ => twoCell_eq _ _
  bha1 := fun _ _ _ => twoCell_eq _ _
  bha2 := fun _ _ _ => twoCell_eq _ _

/-- In the chaotic bicategory the adjoint inverse of the unit comparison of a composite is
`h₂(1)`: the image under the second homomorphism of that of the first, then that of the
second. -/
theorem chaotic_comp_ι_inv (h h₂ : M → M) (c i c₂ i₂ : M) (t : M → M → M) (a b : M) :
    elt ((chaoticHom h c i t a b).comp (chaoticHom h₂ c₂ i₂ t a b)).ι.inv = h₂ 1 :=
  mul_one _

/-- In the chaotic bicategory of `x ⋆ y = x + y + 1`, where the identity 1-cell `0` is not
neutral, the comparisons `χ` and `ι` of the identity homomorphism and their inverses are `0`,
and those of its composite with itself are `0 ⋆ 0 = 1`: one composition, and no further
identity 1-cell. -/
theorem shift_comp_idHom (A B : shiftSym.carrier) :
    (elt (((SymMonBicat.idHom shiftSym).comp (SymMonBicat.idHom shiftSym)).χ.hom.app
        (A, B))).as = 1 ∧
    (elt (((SymMonBicat.idHom shiftSym).comp (SymMonBicat.idHom shiftSym)).χ.inv.app
        (A, B))).as = 1 ∧
    (elt ((SymMonBicat.idHom shiftSym).comp (SymMonBicat.idHom shiftSym)).ι.hom).as = 1 ∧
    (elt ((SymMonBicat.idHom shiftSym).comp (SymMonBicat.idHom shiftSym)).ι.inv).as = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Chaotic

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.CompositionSanity

namespace CategoryTheory.Bicategory.SymmetricHomomorphismSanity

open CategoryTheory Bicategory SymmetricMonoidalHomomorphism

section Equivalences

section Deloop

open DeloopFour

/-- Every `deloopTrans` is a symmetric monoidal pseudonatural equivalence: its component is the
1-cell of `Deloop`, an equivalence. -/
theorem deloopTrans_isEquivalence (p m y p' m' y' k g g' q : ZMod 4) :
    (deloopTrans p m y p' m' y' k g g' q).IsEquivalence :=
  (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence _).2
    (isPseudonaturalEquivalence _)

/-- Two of the homomorphisms `deloopHom` between the same structures are equivalent exactly
when they multiply 2-cells by the same `k`, whatever their cells `γ`. -/
theorem deloopHom_isEquivalentTo_iff (p m y p' m' y' k g k' g' : ZMod 4) :
    (deloopHom p m y p' m' y' k g).IsEquivalentTo (deloopHom p m y p' m' y' k' g') ↔
      k = k' := by
  constructor
  · rintro ⟨θ, -⟩
    exact eq_of_strongTrans θ.toStrongTrans
  · rintro rfl
    exact ⟨deloopTrans p m y p' m' y' k g g' 0, deloopTrans_isEquivalence _ _ _ _ _ _ _ _ _ _⟩

end Deloop

section Thin

universe u

variable {P Q : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- A symmetric monoidal transformation `thinHom f → thinHom g` is a symmetric monoidal
pseudonatural equivalence exactly when `f = g` pointwise: the equivalences of a poset are its
identities. -/
theorem thin_isEquivalence_iff (f g : P →+o Q)
    (θ : SymmetricMonoidalTransformation (thinHom f) (thinHom g)) :
    θ.IsEquivalence ↔ ∀ a, f a = g a :=
  (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).trans
    (ThinModel.isPseudonaturalEquivalence_iff θ.toStrongTrans)

/-- Two homomorphisms `thinHom f`, `thinHom g` are equivalent exactly when `f = g`. -/
theorem thinHom_isEquivalentTo_iff (f g : P →+o Q) :
    (thinHom f).IsEquivalentTo (thinHom g) ↔ f = g := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact DFunLike.ext _ _ ((thin_isEquivalence_iff f g θ).1 hθ)
  · rintro rfl
    exact ⟨thinTransformation f f fun _ => le_rfl,
      (thin_isEquivalence_iff f f _).2 fun _ => rfl⟩

/-- A symmetric monoidal transformation that is not a symmetric monoidal pseudonatural
equivalence: `n ≤ n + n` from the identity of `ℕ` to doubling. -/
theorem thinTransformation_id_double_not_isEquivalence :
    ¬ (thinTransformation (OrderAddMonoidHom.id ℕ) double
      fun a => Nat.le_add_right a a).IsEquivalence := fun h =>
  absurd ((thin_isEquivalence_iff _ _ _).1 h 1) (by decide)

/-- Homomorphisms that are joined by a symmetric monoidal transformation and are not
equivalent: the identity of `ℕ` and doubling. -/
theorem thinHom_id_not_isEquivalentTo_double :
    ¬ (thinHom (OrderAddMonoidHom.id ℕ)).IsEquivalentTo (thinHom double) := fun h =>
  absurd (DFunLike.congr_fun ((thinHom_isEquivalentTo_iff _ _).1 h) 1) (by decide)

/-- The direction of a symmetric monoidal homomorphism: there are inequivalent ones from `ℕ` to
`ℤ`, as the inclusion and zero, whereas every additive map from `ℤ` to `ℕ` is zero. -/
theorem exists_not_isEquivalentTo_thin_nat_int :
    ∃ H H' : SymmetricMonoidalHomomorphism (thin ℕ) (thin ℤ), ¬ H.IsEquivalentTo H' :=
  let incl : ℕ →+o ℤ := ⟨Nat.castAddMonoidHom ℤ, fun _ _ h => Int.ofNat_le.2 h⟩
  ⟨thinHom incl, thinHom ⟨0, fun _ _ _ => le_rfl⟩, fun h =>
    one_ne_zero (α := ℤ) (DFunLike.congr_fun ((thinHom_isEquivalentTo_iff _ _).1 h) 1)⟩

end Thin

section Pairing

open DeloopFour

/-- Two symmetric monoidal homomorphisms with the same monoidal homomorphism data that are not
equivalent: the pairings `u_{a,b} = 0` and `u_{a,b} = 2·a·b`. -/
theorem pairingHom_zero_not_isEquivalentTo_two :
    ¬ (pairingHom 0 (mul_zero 2)).IsEquivalentTo (pairingHom 2 rfl) := by
  rintro ⟨θ, -⟩
  exact absurd ((nonempty_symmetricMonoidalTransformation_pairingHom_iff 0 2 (mul_zero 2)
    rfl).2.2.1 ⟨θ⟩) (by decide)

end Pairing

section Category

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

/-- `ofNatTrans τ` is a symmetric monoidal pseudonatural equivalence exactly when `τ` is a
natural isomorphism. -/
theorem ofNatTrans_isEquivalence_iff {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] : (ofNatTrans τ).IsEquivalence ↔ IsIso τ :=
  (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence _).trans
    (LocallyDiscrete.isPseudonaturalEquivalence_iff τ)

/-- Braided monoidal functors joined by a monoidal natural isomorphism are equivalent
symmetric monoidal homomorphisms. -/
theorem ofFunctor_isEquivalentTo {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] [IsIso τ] : (ofFunctor F).IsEquivalentTo (ofFunctor G) :=
  ⟨ofNatTrans τ, (ofNatTrans_isEquivalence_iff τ).2 inferInstance⟩

open ConstantMaps in
/-- An inverse on one side of every component does not make a symmetric monoidal pseudonatural
equivalence. The constant maps `X → (Bool → X)` are a monoidal natural transformation from the
identity functor of `Type` to the functor of maps out of `Bool`, both braided for the cartesian
product, and they are the components of `ofNatTrans constMaps`. This transformation is not a
symmetric monoidal pseudonatural equivalence, the identity of `Bool` being no constant map,
although evaluation at `true` undoes each component: `θ_X ≫ g = 𝟙`. -/
theorem ofNatTrans_constMaps_not_isEquivalence :
    ¬ (ofNatTrans constMaps).IsEquivalence ∧
      ∀ X : Type, constMaps.app X ≫ evalTrue X = 𝟙 X :=
  ⟨fun h => not_isIso_constMaps ((ofNatTrans_isEquivalence_iff constMaps).1 h),
    constMaps_evalTrue⟩

open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod in
/-- Composites of ordinary strong monoidal functors come back: between symmetric monoidal
categories the composite of the homomorphisms of `F` and `G` has the tensorator and the unit of
the functor `F ⋙ G`, and it is equivalent to the homomorphism of that functor. -/
theorem comp_symmetricMonoidalHomomorphism {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
    [SymmetricCategory E] (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided] :
    (∀ X Y : C, (((LocallyDiscrete.symmetricMonoidalHomomorphism F).comp
        (LocallyDiscrete.symmetricMonoidalHomomorphism G)).χ.hom.app (⟨X⟩, ⟨Y⟩)).as =
          Functor.LaxMonoidal.μ (F ⋙ G) X Y) ∧
      ((LocallyDiscrete.symmetricMonoidalHomomorphism F).comp
        (LocallyDiscrete.symmetricMonoidalHomomorphism G)).ι.hom.as =
          Functor.LaxMonoidal.ε (F ⋙ G) ∧
      ((LocallyDiscrete.symmetricMonoidalHomomorphism F).comp
        (LocallyDiscrete.symmetricMonoidalHomomorphism G)).IsEquivalentTo
          (LocallyDiscrete.symmetricMonoidalHomomorphism (F ⋙ G)) :=
  ⟨fun X Y => LocallyDiscrete.comp_χ_as F G X Y, LocallyDiscrete.comp_ι_as F G,
    LocallyDiscrete.comp_isEquivalentTo_comp F G⟩

end Category

section General

universe w₁ w₂ v₃ v₄ u₃ u₄

variable {M : SymMonBicat.{w₁, v₃, u₃}} {M' : SymMonBicat.{w₂, v₄, u₄}}
  {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}

/-- Equivalence of symmetric monoidal homomorphisms is reflexive, over arbitrary symmetric
monoidal bicategories. -/
theorem isEquivalentTo_refl (H : SymmetricMonoidalHomomorphism M M') : H.IsEquivalentTo H :=
  ⟨SymmetricMonoidalTransformation.id H, Bicategory.IsEquivalence.id H⟩

/-- Equivalence of symmetric monoidal homomorphisms is symmetric and transitive. -/
theorem isEquivalentTo_symm_trans (h : H₁.IsEquivalentTo H₂) (h' : H₂.IsEquivalentTo H₃) :
    H₂.IsEquivalentTo H₁ ∧ H₁.IsEquivalentTo H₃ :=
  let ⟨θ, ψ, ⟨η⟩, ⟨ε⟩⟩ := h
  let ⟨θ', hθ'⟩ := h'
  ⟨⟨ψ, θ, ⟨ε.symm⟩, ⟨η.symm⟩⟩,
    θ.vcomp θ', Bicategory.IsEquivalence.comp ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ hθ'⟩

/-- The criterion for equivalences in `SymBicat(M, M′)`: a symmetric monoidal transformation is
one exactly when each of its components is an equivalence in `M′`. The inverse transformation is
built in the proof from inverses of the components. -/
theorem isEquivalence_iff_componentwise (θ : SymmetricMonoidalTransformation H₁ H₂) :
    θ.IsEquivalence ↔ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ

/-- An equivalence of `SymBicat(M, M′)` has an inverse symmetric monoidal transformation, whose
two composites are related to the identities by symmetric monoidal modifications with invertible
components, and whose components are themselves equivalences. -/
theorem exists_inverse_transformation {θ : SymmetricMonoidalTransformation H₁ H₂}
    (h : θ.IsEquivalence) :
    ∃ ψ : SymmetricMonoidalTransformation H₂ H₁,
      (∃ m : (θ.vcomp ψ).Modification (SymmetricMonoidalTransformation.id H₁),
        ∀ a, IsIso (m.app a)) ∧
      (∃ m : (ψ.vcomp θ).Modification (SymmetricMonoidalTransformation.id H₂),
        ∀ a, IsIso (m.app a)) ∧
      ψ.toStrongTrans.IsPseudonaturalEquivalence := by
  obtain ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨ψ, ⟨η.inv, fun a => ⟨η.hom.app a, congrArg (fun m => m.app a) η.inv_hom_id,
      congrArg (fun m => m.app a) η.hom_inv_id⟩⟩,
    ⟨ε.hom, fun a => ⟨ε.inv.app a, congrArg (fun m => m.app a) ε.hom_inv_id,
      congrArg (fun m => m.app a) ε.inv_hom_id⟩⟩,
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence ψ).1 ⟨θ, ⟨ε.symm⟩, ⟨η.symm⟩⟩⟩

end General

end Equivalences

end CategoryTheory.Bicategory.SymmetricHomomorphismSanity

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- Every component of a symmetric monoidal pseudonatural equivalence `θ : H₁ → H₂` has an
inverse up to isomorphism: a 1-cell `g : H₂ a ⟶ H₁ a` with `𝟙 ≅ θ_a ≫ g` and `g ≫ θ_a ≅ 𝟙`. -/
theorem _root_.CategoryTheory.Bicategory.SymmetricMonoidalTransformation.IsEquivalence.exists_inv
    {H₁ H₂ : SymmetricMonoidalHomomorphism M M'} {θ : SymmetricMonoidalTransformation H₁ H₂}
    (h : θ.IsEquivalence) (a : M) :
    ∃ g : H₂.obj a ⟶ H₁.obj a,
      Nonempty (𝟙 (H₁.obj a) ≅ θ.app a ≫ g) ∧ Nonempty (g ≫ θ.app a ≅ 𝟙 (H₂.obj a)) := by
  obtain ⟨e, he⟩ :=
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 h a
  exact ⟨e.inv, ⟨he ▸ e.unit⟩, ⟨he ▸ e.counit⟩⟩

/-- Equivalent symmetric monoidal homomorphisms take each object to equivalent objects. -/
theorem IsEquivalentTo.nonempty_equivalence {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}
    (h : H₁.IsEquivalentTo H₂) (a : M) :
    Nonempty (Bicategory.Equivalence (H₁.obj a) (H₂.obj a)) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨e, -⟩ :=
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 hθ a
  exact ⟨e⟩

/-- Identities are symmetric monoidal pseudonatural equivalences, and composites of such are. -/
theorem _root_.CategoryTheory.Bicategory.SymmetricMonoidalTransformation.IsEquivalence.id_and_vcomp
    {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'} {θ : SymmetricMonoidalTransformation H₁ H₂}
    {θ' : SymmetricMonoidalTransformation H₂ H₃} (h : θ.IsEquivalence) (h' : θ'.IsEquivalence) :
    (SymmetricMonoidalTransformation.id H₁).IsEquivalence ∧ (θ.vcomp θ').IsEquivalence :=
  ⟨Bicategory.IsEquivalence.id H₁, Bicategory.IsEquivalence.comp h h'⟩

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- Transformation data with the axioms and with every component an equivalence make two
homomorphisms equivalent. -/
theorem isEquivalentTo_of_transData {H K : SymmetricMonoidalHomomorphism M M'}
    (h : ∃ θ : BraidedMonoidalTransformationData H.toBraidedMonoidalHomomorphismData
        K.toBraidedMonoidalHomomorphismData,
      θ.toStrongTrans.IsPseudonaturalEquivalence ∧ θ.toMonoidalTransformationData.MBTA1 ∧
        θ.toMonoidalTransformationData.MBTA2 ∧ θ.toMonoidalTransformationData.MBTA3) :
    H.IsEquivalentTo K := by
  obtain ⟨θ, hθ, h₁, h₂, h₃⟩ := h
  exact ⟨{ __ := θ, mbta1 := h₁, mbta2 := h₂, mbta3 := h₃ },
    (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence _).2 hθ⟩

/-- The easy half of Whitehead's theorem: an equivalence of symmetric monoidal bicategories is
an equivalence of the underlying bicategories, that is, essentially surjective on objects and
an equivalence on every hom-category. -/
theorem IsEquivalence.isBiequivalence {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) : H.toPseudofunctor.IsBiequivalence := by
  obtain ⟨F, ⟨θ, hθ⟩, ⟨θ', hθ'⟩⟩ := h
  exact Pseudofunctor.isBiequivalence_of_quasiInverse H.toPseudofunctor F.toPseudofunctor
    θ.toStrongTrans ((SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 hθ)
    θ'.toStrongTrans ((SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ').1 hθ')

/-- An equivalence of symmetric monoidal bicategories is essentially surjective on objects. -/
theorem IsEquivalence.exists_equivalence {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) (c : M') : ∃ a : M, Nonempty (Bicategory.Equivalence (H.obj a) c) :=
  h.isBiequivalence.1 c

/-- An equivalence of symmetric monoidal bicategories is essentially full on 1-cells: every
1-cell `H a ⟶ H b` is isomorphic to the image of a 1-cell `a ⟶ b`. -/
theorem IsEquivalence.exists_map_iso {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) {a b : M} (k : H.obj a ⟶ H.obj b) :
    ∃ f : a ⟶ b, Nonempty (H.map f ≅ k) :=
  have : (H.mapFunctor a b).IsEquivalence := h.isBiequivalence.2 a b
  ⟨(H.mapFunctor a b).objPreimage k, ⟨(H.mapFunctor a b).objObjPreimageIso k⟩⟩

/-- An equivalence of symmetric monoidal bicategories is fully faithful on 2-cells. -/
theorem IsEquivalence.map₂_bijective {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) {a b : M} (f g : a ⟶ b) :
    Function.Bijective (fun η : f ⟶ g => H.map₂ η) :=
  have : (H.mapFunctor a b).IsEquivalence := h.isBiequivalence.2 a b
  ⟨(H.mapFunctor a b).map_injective, (H.mapFunctor a b).map_surjective⟩

/-- The inverse of an equivalence of symmetric monoidal bicategories takes each object `c` of
`M′` to an object whose image under `H` is equivalent to `c`, and each object `a` of `M` is
equivalent to the value of the inverse at `H a`. -/
theorem IsEquivalence.exists_inverse_obj {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) :
    ∃ F : SymmetricMonoidalHomomorphism M' M,
      (∀ a : M, Nonempty (Bicategory.Equivalence (F.obj (H.obj a)) a)) ∧
        ∀ c : M', Nonempty (Bicategory.Equivalence (H.obj (F.obj c)) c) := by
  obtain ⟨F, ⟨θ, hθ⟩, ⟨θ', hθ'⟩⟩ := h
  replace hθ := (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).1 hθ
  replace hθ' := (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ').1 hθ'
  exact ⟨F, fun a => (hθ a).elim fun e _ => ⟨e⟩, fun c => (hθ' c).elim fun e _ => ⟨e⟩⟩

/-- A homomorphism inverse to an equivalence is an equivalence. -/
theorem IsEquivalence.exists_inverse_isEquivalence {H : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) : ∃ F : SymmetricMonoidalHomomorphism M' M,
      F.IsEquivalence ∧ (H.comp F).IsEquivalentTo (SymMonBicat.idHom M) := by
  obtain ⟨F, h₁, h₂⟩ := h
  exact ⟨F, ⟨H, h₂, h₁⟩, h₁⟩

/-- An equivalence of symmetric monoidal bicategories is a homomorphism with an inverse whose
composites with it are joined to the identities by equivalence 1-cells of `SymBicat`: symmetric
monoidal transformations with symmetric monoidal inverses up to invertible symmetric monoidal
modifications. -/
theorem isEquivalence_iff_inverse_transformations (H : SymmetricMonoidalHomomorphism M M') :
    H.IsEquivalence ↔ ∃ F : SymmetricMonoidalHomomorphism M' M,
      (∃ (θ : H.comp F ⟶ SymMonBicat.idHom M) (ψ : SymMonBicat.idHom M ⟶ H.comp F),
        Nonempty (𝟙 _ ≅ θ ≫ ψ) ∧ Nonempty (ψ ≫ θ ≅ 𝟙 _)) ∧
      ∃ (θ : F.comp H ⟶ SymMonBicat.idHom M') (ψ : SymMonBicat.idHom M' ⟶ F.comp H),
        Nonempty (𝟙 _ ≅ θ ≫ ψ) ∧ Nonempty (ψ ≫ θ ≅ 𝟙 _) :=
  ⟨fun ⟨F, ⟨θ, ψ, h⟩, ⟨θ', ψ', h'⟩⟩ => ⟨F, ⟨θ, ψ, h⟩, ⟨θ', ψ', h'⟩⟩,
    fun ⟨F, ⟨θ, ψ, h⟩, ⟨θ', ψ', h'⟩⟩ => ⟨F, ⟨θ, ψ, h⟩, ⟨θ', ψ', h'⟩⟩⟩

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

namespace CategoryTheory.Bicategory.SymmetricHomomorphismSanity

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory SymmetricMonoidalHomomorphism
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Deloop

open DeloopFour

/-- In the double delooping the identity homomorphism is the member `(1; γ = 0)`. -/
theorem idHom_deloop (p m y : ZMod 4) :
    SymMonBicat.idHom (deloop p m y) = deloopHom p m y p m y 1 0 :=
  CompositionSanity.ext_data _ _ (SymBicatId.Sanity.deloop_symId_symHom p m y)

/-- The unit laws of composition for `SymMonBicat.idHom` in the double delooping, where 2-cells
are not unique: the identity homomorphism is neutral on both sides, cells included. -/
theorem deloop_idHom_comp (p m y p' m' y' k g : ZMod 4) :
    (SymMonBicat.idHom (deloop p m y)).comp (deloopHom p m y p' m' y' k g) =
        deloopHom p m y p' m' y' k g ∧
      (deloopHom p m y p' m' y' k g).comp (SymMonBicat.idHom (deloop p' m' y')) =
        deloopHom p m y p' m' y' k g := by
  rw [idHom_deloop, idHom_deloop]
  exact CompositionSanity.deloop_comp_unit p m y p' m' y' k g

/-- Homomorphisms on mutually inverse multipliers compose to one equivalent to the identity. -/
theorem comp_isEquivalentTo_idHom (p m y p' m' y' k k₂ g g₂ : ZMod 4) (h : k₂ * k = 1) :
    ((deloopHom p m y p' m' y' k g).comp (deloopHom p' m' y' p m y k₂ g₂)).IsEquivalentTo
      (SymMonBicat.idHom (deloop p m y)) := by
  rw [idHom_deloop]
  have e : (deloopHom p m y p' m' y' k g).comp (deloopHom p' m' y' p m y k₂ g₂) =
      deloopHom p m y p m y (k₂ * k) (k₂ * g + g₂) :=
    CompositionSanity.deloop_comp_eq p m y p' m' y' p m y k g k₂ g₂
  rw [e]
  exact (deloopHom_isEquivalentTo_iff p m y p m y _ _ 1 0).2 h

/-- The braiding constraint of a composite is the image of that of the first factor followed
by that of the second: the pairing `u_{a,b} = t·a·b` followed by multiplication by `k` has
`u_{a,b} = k·t·a·b`, although neither its underlying homomorphism nor `χ`, `ι`, `ω`, `γ`, `δ`
depend on `t`. -/
theorem pairing_comp_u (t k : ZMod 4) (h : 2 * t = 0) (a b : Disc) :
    val (((pairingHom t h).comp (deloopHom 0 0 0 0 0 0 k 0)).u ⟨a⟩ ⟨b⟩).hom =
      k * (t * a.toZMod * b.toZMod) := by
  revert t k a b
  decide +kernel

/-- The symmetric monoidal homomorphism `thin Disc → deloop 0 0 0` whose only cell is `ω`, the
coboundary `DeloopFour.coboundary t`. -/
def coboundaryHom (t : ZMod 4) : SymmetricMonoidalHomomorphism (thin Disc) (deloop 0 0 0) where
  __ := coboundarySyllepticData t
  hta1 := coboundary_hta1 t
  hta2 := coboundary_hta2 t
  bha1 := coboundary_bha1 t
  bha2 := coboundary_bha2 t

/-- The associativity constraint of a composite is the image of that of the first factor followed
by that of the second: the coboundary of a symmetric 2-cochain followed by multiplication by `k`
is `k` times that coboundary, although neither `χ`, `ι`, `γ`, `δ` nor `u` sees it. -/
theorem coboundary_comp_ω (t k : ZMod 4) (a b c : Disc) :
    val (((coboundaryHom t).comp (deloopHom 0 0 0 0 0 0 k 0)).ω ⟨a⟩ ⟨b⟩ ⟨c⟩).hom =
      k * coboundary t a.toZMod b.toZMod c.toZMod := by
  revert t k a b c
  decide +kernel

/-- The braiding constraint of the second factor enters at the images of the objects: the identity
of the discrete bicategory followed by the pairing `t` has `u_{a,b} = t·a·b`. -/
theorem idHom_comp_pairing_u (t : ZMod 4) (h : 2 * t = 0) (a b : Disc) :
    val (((SymMonBicat.idHom (thin Disc)).comp (pairingHom t h)).u ⟨a⟩ ⟨b⟩).hom =
      t * a.toZMod * b.toZMod := by
  revert t a b
  decide +kernel

/-- The associativity constraint of the second factor enters at the images of the objects: the
identity of the discrete bicategory followed by `coboundaryHom t` has `ω` the coboundary. -/
theorem idHom_comp_coboundary_ω (t : ZMod 4) (a b c : Disc) :
    val (((SymMonBicat.idHom (thin Disc)).comp (coboundaryHom t)).ω ⟨a⟩ ⟨b⟩ ⟨c⟩).hom =
      coboundary t a.toZMod b.toZMod c.toZMod := by
  revert t a b c
  decide +kernel

/-- `deloopHom p m y p' m' y' k g` is an equivalence of symmetric monoidal bicategories exactly
when `k` is invertible in `ℤ/4`, whatever the structure cells of its source and target: then
`k² = 1`, and the homomorphism `deloopHom p' m' y' p m y k 0` back is an inverse, since the
cells `ω`, `γ + δ` and `u` of the two composites vanish. -/
theorem deloopHom_isEquivalence_iff (p m y p' m' y' k g : ZMod 4) :
    (deloopHom p m y p' m' y' k g).IsEquivalence ↔ k = 1 ∨ k = 3 := by
  refine ⟨fun h => (deloopHom_isBiequivalence_iff p m y p' m' y' k g).1 h.isBiequivalence,
    fun hk => ⟨deloopHom p' m' y' p m y k 0, ?_, ?_⟩⟩
  · exact comp_isEquivalentTo_idHom p m y p' m' y' k k g 0 (by rcases hk with rfl | rfl <;> decide)
  · exact comp_isEquivalentTo_idHom p' m' y' p m y k k 0 g (by rcases hk with rfl | rfl <;> decide)

/-- If `deloopHom p m y p' m' y' k g` is an equivalence of symmetric monoidal bicategories,
then `k` is invertible in `ℤ/4`. -/
theorem deloopHom_invertible_of_isEquivalence (p m y p' m' y' k g : ZMod 4)
    (h : (deloopHom p m y p' m' y' k g).IsEquivalence) : k = 1 ∨ k = 3 :=
  (deloopHom_isEquivalence_iff p m y p' m' y' k g).1 h

/-- A symmetric monoidal homomorphism that is essentially surjective on objects and on 1-cells
but is not an equivalence of symmetric monoidal bicategories: multiplication by `2` is not
faithful on 2-cells. -/
theorem deloopHom_two_not_isEquivalence (p m y p' m' y' g : ZMod 4) :
    (∀ c : deloop p' m' y', ∃ a : deloop p m y,
        Nonempty (Bicategory.Equivalence ((deloopHom p m y p' m' y' 2 g).obj a) c)) ∧
      (∀ a b : deloop p m y, ((deloopHom p m y p' m' y' 2 g).mapFunctor a b).EssSurj) ∧
      ¬ (deloopHom p m y p' m' y' 2 g).IsEquivalence :=
  ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩, fun _ _ => ⟨fun f => ⟨f, ⟨Iso.refl f⟩⟩⟩, fun h =>
    absurd ((deloopHom_isEquivalence_iff p m y p' m' y' 2 g).1 h) (by decide)⟩

end Deloop

section Thin

variable {P Q : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- `thinHom f` is an equivalence of symmetric monoidal bicategories exactly when `f` is
surjective and reflects the order, that is, when `f` is an isomorphism of ordered monoids: the
inverse isomorphism then gives the inverse homomorphism, and both composites agree with the
identities on objects. -/
theorem thinHom_isEquivalence_iff (f : P →+o Q) :
    (thinHom f).IsEquivalence ↔ Function.Surjective f ∧ ∀ a b, f a ≤ f b → a ≤ b := by
  constructor
  · exact fun h => (ThinModel.mapPseudofunctor_isBiequivalence_iff f).1 h.isBiequivalence
  · rintro ⟨hs, hr⟩
    obtain ⟨g, hgf, hfg⟩ := ThinModel.exists_inverse_of_surjective_of_reflects f hs hr
    exact ⟨thinHom g,
      isEquivalentTo_of_transData (ThinModel.exists_transData_isPseudonaturalEquivalence_mbta _ _ fun a => hgf a.as),
      isEquivalentTo_of_transData (ThinModel.exists_transData_isPseudonaturalEquivalence_mbta _ _ fun c => hfg c.as)⟩

/-- The identity of an ordered commutative monoid is an equivalence of symmetric monoidal
bicategories. -/
theorem thinHom_id_isEquivalence : (thinHom (OrderAddMonoidHom.id P)).IsEquivalence :=
  (thinHom_isEquivalence_iff _).2 ⟨fun c => ⟨c, rfl⟩, fun _ _ h => h⟩

/-- A symmetric monoidal homomorphism that is a local equivalence but not an equivalence of
symmetric monoidal bicategories: doubling on `ℕ` reflects the order, so each functor on
hom-categories is an equivalence, but the object `1` is not equivalent to any value. -/
theorem thinHom_double_not_isEquivalence :
    (∀ a b : thin ℕ, ((thinHom double).mapFunctor a b).IsEquivalence) ∧
      ¬ (thinHom double).IsEquivalence := by
  constructor
  · refine (ThinModel.forall_mapFunctor_isEquivalence_iff double).2 fun a b h => ?_
    have h' : a + a ≤ b + b := h
    omega
  · intro h
    obtain ⟨n, hn⟩ := ((thinHom_isEquivalence_iff double).1 h).1 1
    have : n + n = 1 := hn
    omega

/-- A symmetric monoidal homomorphism that is essentially surjective on objects and fully
faithful on 2-cells but not an equivalence of symmetric monoidal bicategories: the first
projection of the lexicographic product `ℕ ×ₗ ℕ` is surjective, but the 1-cell `0 ⟶ 0` of
`thin ℕ` between the images of `(0, 1)` and `(0, 0)` comes from no 1-cell `(0, 1) ⟶ (0, 0)`. -/
theorem thinHom_lexFst_not_isEquivalence :
    (∀ c : thin ℕ, ∃ a : thin (ℕ ×ₗ ℕ),
        Nonempty (Bicategory.Equivalence ((thinHom lexFst).obj a) c)) ∧
      (∀ a b : thin (ℕ ×ₗ ℕ), ((thinHom lexFst).mapFunctor a b).Full ∧
        ((thinHom lexFst).mapFunctor a b).Faithful) ∧
      ¬ (thinHom lexFst).IsEquivalence := by
  refine ⟨(ThinModel.forall_exists_equivalence_iff lexFst).2 fun n => ⟨toLex (n, 0), rfl⟩,
    fun a b => ⟨ThinModel.mapFunctor_full lexFst a b, ThinModel.mapFunctor_faithful lexFst a b⟩,
    fun h => ?_⟩
  have h' : toLex ((0 : ℕ), (1 : ℕ)) ≤ toLex ((0 : ℕ), (0 : ℕ)) :=
    ((thinHom_isEquivalence_iff lexFst).1 h).2 _ _ le_rfl
  exact absurd h' (by decide)

/-- One of the two composites is not enough. The composite of `thinHom lexInl` and
`thinHom lexFst` is equivalent to the identity of `thin ℕ`, the first projection undoing the
inclusion; yet neither is an equivalence of symmetric monoidal bicategories: the inclusion
misses `(0, 1)`, and the projection does not reflect the order. -/
theorem thinHom_lexInl_lexFst_not_isEquivalence :
    ((thinHom lexInl).comp (thinHom lexFst)).IsEquivalentTo (SymMonBicat.idHom (thin ℕ)) ∧
      ¬ (thinHom lexInl).IsEquivalence ∧ ¬ (thinHom lexFst).IsEquivalence := by
  refine ⟨isEquivalentTo_of_transData
      (ThinModel.exists_transData_isPseudonaturalEquivalence_mbta _ _ fun _ => rfl),
    fun h => ?_, thinHom_lexFst_not_isEquivalence.2.2⟩
  obtain ⟨n, hn⟩ := ((thinHom_isEquivalence_iff lexInl).1 h).1 (toLex (0, 1))
  have h1 : (0 : ℕ) = 1 := congrArg (fun x => (ofLex x).2) hn
  exact absurd h1 (by decide)

end Thin

section Category

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

variable (C) in
/-- If `ofFunctor F` is an equivalence of symmetric monoidal bicategories, then `F` is an
equivalence of categories. -/
theorem ofFunctor_isEquivalence_of_isEquivalence (F : C ⥤ D) [F.Braided]
    (h : (ofFunctor F).IsEquivalence) : F.IsEquivalence :=
  (ofFunctor_isBiequivalence_iff F).1 h.isBiequivalence

end Category

section Chaotic

open ChaoticSymmetric

/-- An equivalence that has no inverse on the nose: in the chaotic bicategory of
`x ⋆ y = x + y + 1` the composite of the identity homomorphism with itself has `χ` of component
`1`, so it is not the identity, but a transformation with component `0` makes the two
equivalent. -/
theorem shiftSym_idHom_isEquivalence : (SymMonBicat.idHom shiftSym).IsEquivalence := by
  let H := (SymMonBicat.idHom shiftSym).comp (SymMonBicat.idHom shiftSym)
  let θ : SymmetricMonoidalTransformation H (SymMonBicat.idHom shiftSym) :=
    { app := fun a => 𝟙 a
      naturality := fun _ => ChaoticMonoid.iso _ _
      naturality_naturality := fun _ => twoCell_eq _ _
      naturality_id := fun _ => twoCell_eq _ _
      naturality_comp := fun _ _ => twoCell_eq _ _
      tensorMod := fun _ _ => ChaoticMonoid.iso _ _
      tensorMod_naturality := fun _ _ => twoCell_eq _ _
      unitMod := ChaoticMonoid.iso _ _
      bta1 := fun _ _ => twoCell_eq _ _
      mbta1 := fun _ _ _ => twoCell_eq _ _
      mbta2 := fun _ => twoCell_eq _ _
      mbta3 := fun _ => twoCell_eq _ _ }
  have h : H.IsEquivalentTo (SymMonBicat.idHom shiftSym) :=
    ⟨θ, (SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence θ).2
      fun a => ⟨Bicategory.Equivalence.id a, rfl⟩⟩
  exact ⟨SymMonBicat.idHom shiftSym, h, h⟩

end Chaotic

end CategoryTheory.Bicategory.SymmetricHomomorphismSanity
