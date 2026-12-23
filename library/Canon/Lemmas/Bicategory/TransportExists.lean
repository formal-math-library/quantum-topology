/-
The duality data of a dual pair with a right adjoint of its evaluation can be transported
along every equivalence.
-/
import Canon.Lemmas.Bicategory.DualityFull
import Canon.Lemmas.Bicategory.MateEquivalence
import Canon.CategoryTheory.Bicategory.Monoidal.SerreNaturality

/-!
# Transport of duality data along an equivalence

Let `f : X → Y` be an equivalence between the left objects of two dual pairs whose evaluations
have right adjoints.  A transport of the duality data along `f` consists of a 1-cell
`g : X^∨ → Y^∨`, an invertible 2-cell `ev_X ≅ ev_Y ∘ (f ⊗ g)` and an invertible 2-cell
`(f ⊗ g) ∘ ev_X^R ≅ ev_Y^R` which is the mate of the first one.  Such a transport exists:

* every 1-cell `k : X ⊗ A → I` is isomorphic to `(f ⊗ g) ≫ ev_Y` for a 1-cell `g : A → Y^∨`,
  namely for the 1-cell `A → Y^∨ ⊗ (Y ⊗ A) → Y^∨ ⊗ I → Y^∨` which the composite of `k` with an
  inverse of `f` induces;
* the 1-cell `g` obtained for `k = ev_X` is an equivalence, because the pairing with the
  evaluation of a dual pair is full and faithful on 2-cells, hence reflects isomorphic
  1-cells;
* the mate of an invertible 2-cell in a square whose vertical 1-cells are equivalences is
  invertible.

## Main results

* `MonoidalBicategory.DualPair.exists_tensorHom_comp_ev_iso`: the pairing `g ↦ (f ⊗ g) ≫ ev`
  is essentially surjective for an equivalence `f`.
* `SymMonBicat.AdjointDualPair.nonempty_transportAlong`: the duality data can be transported
  along every equivalence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} (P : M.DualPair) {A : B}

/-- Evaluating behind the right unitor of the dual is evaluating in front of the unit: the
right 2-unitor, the naturality of the right unitor at the evaluation and the comparison of
the two unitors of the unit. -/
def evPathUnit :
    M.tensorHom (𝟙 P.left) (M.tensorUnit.rApp P.right) ≫ P.ev ≅ P.evPath M.tensorUnit.unit :=
  (λ_ _).symm ≪≫
    whiskerRightIso (M.assocCounitIso P.left P.right M.tensorUnit.unit).symm
      (M.tensorHom (𝟙 P.left) (M.tensorUnit.rApp P.right) ≫ P.ev) ≪⊗≫
    whiskerLeftIso (M.assocInvApp P.left P.right M.tensorUnit.unit)
      (whiskerRightIso (M.twoUnitors.rightApp P.left P.right) P.ev ≪≫
        (M.tensorUnit.rNat P.ev).symm ≪≫
        whiskerLeftIso (M.tensorHom P.ev (𝟙 M.tensorUnit.unit)) M.unitorComparison.symm)

/-- A 1-cell `h : L ⊗ A → I` is the pairing of the 1-cell `A → R ⊗ (L ⊗ A) → R ⊗ I → R` that
it induces. -/
def pairingCopairing (h : M.tensorObj P.left A ⟶ M.tensorUnit.unit) :
    M.tensorHom (𝟙 P.left)
        (P.coevPath A ≫ M.tensorHom (𝟙 P.right) h ≫ M.tensorUnit.rApp P.right) ≫ P.ev ≅ h :=
  whiskerRightIso
      (M.tensorHomIso (Iso.refl (𝟙 P.left)) (α_ _ _ _).symm ≪≫
        M.idTensorComp P.left (P.coevPath A ≫ M.tensorHom (𝟙 P.right) h)
          (M.tensorUnit.rApp P.right)) P.ev ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ P.evPathUnit ≪≫ P.copairingCounit h

/-- For an equivalence `f : X → L` into the left object of a dual pair, the pairing
`g ↦ (f ⊗ g) ≫ ev` is essentially surjective: every 1-cell `X ⊗ A → I` is isomorphic to the
pairing of a 1-cell `A → R`. -/
theorem exists_tensorHom_comp_ev_iso {X : B} {f : X ⟶ P.left} (hf : IsEquivalence f)
    (k : M.tensorObj X A ⟶ M.tensorUnit.unit) :
    ∃ g : A ⟶ P.right, Nonempty (M.tensorHom f g ≫ P.ev ≅ k) := by
  obtain ⟨f', ⟨i⟩, -⟩ := hf
  exact ⟨P.coevPath A ≫ M.tensorHom (𝟙 P.right) (M.tensorHom f' (𝟙 A) ≫ k) ≫
      M.tensorUnit.rApp P.right,
    ⟨whiskerRightIso (M.tensorHomFactor f _) P.ev ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (M.tensorHom f (𝟙 A)) (P.pairingCopairing (M.tensorHom f' (𝟙 A) ≫ k)) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorator M.tensor f f' (𝟙 A) (𝟙 A) ≪≫
        M.tensorHomIso i.symm (λ_ (𝟙 A)) ≪≫ M.tensorIdIso X A) k ≪≫ λ_ k⟩⟩

/-- The pairing `g ↦ (L ⊗ g) ≫ ev` of a dual pair is faithful on 2-cells. -/
theorem pairing_map₂_injective {g g' : A ⟶ P.right} {θ₁ θ₂ : g ⟶ g'}
    (H : M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ₁) ▷ P.ev =
      M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ₂ : (𝟙 P.left ×ₘ g) ⟶ (𝟙 P.left ×ₘ g')) ▷ P.ev) :
    θ₁ = θ₂ := by
  rw [← cancel_mono (P.pairingUnit g').hom, P.pairingUnit_naturality θ₁,
    P.pairingUnit_naturality θ₂, H]

/-- The pairing of a dual pair reflects isomorphic 1-cells: two 1-cells `A → R` with isomorphic
pairings are isomorphic. -/
theorem nonempty_iso_of_pairing_iso {g g' : A ⟶ P.right}
    (φ : M.tensorHom (𝟙 P.left) g ≫ P.ev ≅ M.tensorHom (𝟙 P.left) g' ≫ P.ev) :
    Nonempty (g ≅ g') := by
  obtain ⟨θ, hθ⟩ := P.exists_pairing_map₂_eq φ.hom
  obtain ⟨θ', hθ'⟩ := P.exists_pairing_map₂_eq φ.inv
  have comp : ∀ {g₁ g₂ g₃ : A ⟶ P.right} (x : g₁ ⟶ g₂) (y : g₂ ⟶ g₃),
      M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ (x ≫ y)) ▷ P.ev =
        M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ x) ▷ P.ev ≫
          M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ y : (𝟙 P.left ×ₘ g₂) ⟶ (𝟙 P.left ×ₘ g₃)) ▷ P.ev := by
    intro g₁ g₂ g₃ x y
    rw [← comp_whiskerRight, ← M.tensor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  refine ⟨⟨θ, θ', P.pairing_map₂_injective ?_, P.pairing_map₂_injective ?_⟩⟩
  · rw [comp, hθ, hθ', φ.hom_inv_id, M.tensor_map₂_id_id, id_whiskerRight]
  · rw [comp, hθ, hθ', φ.inv_hom_id, M.tensor_map₂_id_id, id_whiskerRight]

/-- Two 1-cells between the duals of two dual pairs which carry the evaluations to one another
along `f` and `f'` compose to the identity when `f ≫ f'` is isomorphic to the identity. -/
theorem nonempty_comp_iso_id (P' : M.DualPair) {f : P.left ⟶ P'.left} {f' : P'.left ⟶ P.left}
    (i : 𝟙 P.left ≅ f ≫ f') {g : P.right ⟶ P'.right} {g' : P'.right ⟶ P.right}
    (e : M.tensorHom f g ≫ P'.ev ≅ P.ev) (e' : M.tensorHom f' g' ≫ P.ev ≅ P'.ev) :
    Nonempty (g ≫ g' ≅ 𝟙 P.right) :=
  P.nonempty_iso_of_pairing_iso
    (whiskerRightIso (M.tensorHomIso i (Iso.refl (g ≫ g')) ≪≫
        (tensorator M.tensor f f' g g').symm) P.ev ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (M.tensorHom f g) e' ≪≫ e ≪≫ (λ_ P.ev).symm ≪≫
      whiskerRightIso (M.tensorIdIso P.left P.right).symm P.ev)

end CategoryTheory.Bicategory.MonoidalBicategory.DualPair

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair

variable {C : SymMonBicat.{w, v, u}} {D D' : C.AdjointDualPair}
  {f : D.pair.left ⟶ D'.pair.left}

/-- The duality data of a dual pair with a right adjoint of its evaluation can be transported
along every equivalence `f`: there are a 1-cell between the duals, a comparison of the
evaluations and a comparison of their right adjoints which is the mate of the former. -/
theorem nonempty_transportAlong (hf : IsEquivalence f) : Nonempty (D.TransportAlong D' f) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := id hf
  obtain ⟨g, ⟨e⟩⟩ := D'.pair.exists_tensorHom_comp_ev_iso hf D.pair.ev
  obtain ⟨g', ⟨e'⟩⟩ := D.pair.exists_tensorHom_comp_ev_iso ⟨f, ⟨j.symm⟩, ⟨i.symm⟩⟩ D'.pair.ev
  obtain ⟨a⟩ := D.pair.nonempty_comp_iso_id D'.pair i e e'
  obtain ⟨b⟩ := D'.pair.nonempty_comp_iso_id D.pair j.symm e' e
  have hG : IsEquivalence (C.monoidal.tensorHom f g) :=
    C.monoidal.isEquivalence_tensorHom hf ⟨g', ⟨a.symm⟩, ⟨b⟩⟩
  have : IsIso (mateEquiv D.adj D'.adj (e.hom ≫ (ρ_ D.pair.ev).inv)) :=
    isIso_mateEquiv D.adj D'.adj hG ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩ _
  exact ⟨⟨g, e.symm, asIso (mateEquiv D.adj D'.adj (e.hom ≫ (ρ_ D.pair.ev).inv)) ≪≫ λ_ D'.evR,
    by simp⟩⟩

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair
