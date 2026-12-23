/-
The images of a Calabi–Yau object under a symmetric monoidal homomorphism are determined up to
compatible identities.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.CalabiYauTransport
import Canon.Lemmas.Bicategory.IdentityCalabiYauImage

/-!
# Uniqueness of the images of a Calabi–Yau object

An image of a Calabi–Yau object `(X, λ)` under a symmetric monoidal homomorphism `Z` is formed
with a choice of an evaluation of `Z X`, of its right adjoint and of two comparison 2-cells.
Two choices differ by an invertible 2-cell `φ` between the evaluations and its conjugate `ψ`
between the right adjoints.  The comparison of Serre automorphisms is natural in such a pair,
and the 2-cell which `φ` and `ψ` induce between the two Serre automorphisms is their naturality
2-cell at the identity of `Z X`.  Hence the two trivialisations are compatible.

## Main results

* `SymmetricMonoidalHomomorphism.IsCalabiYauImage.exists_isCompatible`: the identity of `Z X`
  is a 1-morphism of Calabi–Yau objects between any two images of `(X, λ)`.
* `SymmetricMonoidalHomomorphism.IsCalabiYauImage.eq_of_dual_eq`: two images with the same
  duality data are equal.
* `SymMonBicat.isCalabiYauImage_idHom_iff_eq`: for fixed duality data the only image of a
  Calabi–Yau object under the identity homomorphism is the object itself.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The horizontal composite of two invertible 2-cells. -/
def hcompIso {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (β : f ≅ f') (γ : g ≅ g') :
    f ≫ g ≅ f' ≫ g' :=
  whiskerRightIso β g ≪≫ whiskerLeftIso f' γ

/-- The square with identity legs of an invertible 2-cell `y ≅ x`. -/
def sqCell {a b : B} {x y : a ⟶ b} (β : y ≅ x) : 𝟙 a ≫ y ≅ x ≫ 𝟙 b :=
  whiskerLeftIso (𝟙 a) β ≪≫ FullyDualPair.sqId x

/-- Squares of 2-cells side by side are the square of their horizontal composite. -/
theorem sqPaste2_sqCell {a b c : B} {x₁ y₁ : a ⟶ b} {x₂ y₂ : b ⟶ c} (β : y₁ ≅ x₁)
    (γ : y₂ ≅ x₂) :
    FullyDualPair.sqPaste2 (sqCell β) (sqCell γ) = sqCell (hcompIso β γ) := by
  ext
  simp only [FullyDualPair.sqPaste2, sqCell, hcompIso, FullyDualPair.sqId, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The inverse of a horizontal composite is the horizontal composite of the inverses. -/
theorem hcompIso_symm {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (β : f ≅ f') (γ : g ≅ g') :
    (hcompIso β γ).symm = hcompIso β.symm γ.symm := by
  ext
  simp [hcompIso, whisker_exchange]

/-- The square of an identity 2-cell carries a trivialisation to its transport along the 2-cell. -/
theorem sqCell_triv {a : B} {S S' : a ⟶ a} {σ : 𝟙 a ≫ S' ≅ S ≫ 𝟙 a} (β : S' ≅ S)
    (hσ : σ = sqCell β) {t : S ≅ 𝟙 a} {t' : S' ≅ 𝟙 a} (ht : t' = β ≪≫ t) :
    𝟙 a ◁ t'.hom ≫ (ρ_ (𝟙 a)).hom = σ.hom ≫ t.hom ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom := by
  subst hσ ht
  simp only [sqCell, FullyDualPair.sqId, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- The pasting of squares is natural in their lower sides. -/
theorem pasteNat_trans {a b c a' b' c' : B} {u : a ⟶ a'} {v : b ⟶ b'} {t : c ⟶ c'}
    {x₁ z₁ : a ⟶ b} {x₂ z₂ : b ⟶ c} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ t) (β₁ : x₁ ≅ z₁) (β₂ : x₂ ≅ z₂) :
    pasteNat (n₁ ≪≫ whiskerRightIso β₁ v) (n₂ ≪≫ whiskerRightIso β₂ t) =
      pasteNat n₁ n₂ ≪≫ whiskerRightIso (hcompIso β₁ β₂) t := by
  ext
  simp only [pasteNat, hcompIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp

/-- A 2-cell between composites with an equivalence comes from a 2-cell between the first
factors. -/
theorem exists_whiskerRight_eq {a b c : B} {u : b ⟶ c} (hu : IsEquivalence u) {p q : a ⟶ b}
    (ψ : p ≫ u ⟶ q ≫ u) : ∃ χ : p ⟶ q, χ ▷ u = ψ := by
  obtain ⟨u', ⟨i⟩, ⟨j⟩⟩ := hu
  refine ⟨(ρ_ p).inv ≫ p ◁ i.hom ≫ (α_ p u u').inv ≫ ψ ▷ u' ≫ (α_ q u u').hom ≫ q ◁ i.inv ≫
    (ρ_ q).hom, ?_⟩
  refine eq_of_whiskerRight_eq (u := u') (u' := u) j ?_
  generalize hχ : ((ρ_ p).inv ≫ p ◁ i.hom ≫ (α_ p u u').inv ≫ ψ ▷ u' ≫ (α_ q u u').hom ≫
    q ◁ i.inv ≫ (ρ_ q).hom) = χ
  calc
    _ = (α_ p u u').hom ≫ p ◁ i.inv ≫ (p ◁ i.hom ≫ χ ▷ (u ≫ u')) ≫ (α_ q u u').inv := by
      simp
    _ = (α_ p u u').hom ≫ p ◁ i.inv ≫ (χ ▷ 𝟙 b ≫ q ◁ i.hom) ≫ (α_ q u u').inv := by
      rw [← whisker_exchange]
    _ = _ := by
      rw [← hχ]
      simp

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The image of a square is natural in its lower side. -/
theorem mapSq_whiskerLeft (F : B ⥤ᵖ C) {a a' b b' : B} {p : a ⟶ b} {q : a' ⟶ b'} {x : a ⟶ a'}
    {y y' : b ⟶ b'} (β : y' ≅ y) (σ : p ≫ y ≅ x ≫ q) :
    F.mapSq (whiskerLeftIso p β ≪≫ σ) =
      whiskerLeftIso (F.map p) (F.map₂Iso β) ≪≫ F.mapSq σ := by
  ext
  simp only [mapSq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, F.map₂_comp, F.map₂_whisker_left]
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory.TensorAssociator

open MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor of two squares with identity legs is one, up to the unit constraints. -/
theorem tensorNat_sqCell {a b c d : M} {x y : a ⟶ b} {x' y' : c ⟶ d} (β : y ≅ x) (γ : y' ≅ x') :
    (S.tensorIdIso a c).inv ▷ S.tensorHom y y' ≫ (S.tensorNat (sqCell β) (sqCell γ)).hom =
      (sqCell (S.tensorHomIso β γ)).hom ≫ S.tensorHom x x' ◁ (S.tensorIdIso b d).inv := by
  have e : S.tensorNat (sqCell β) (sqCell γ) =
      whiskerLeftIso (S.tensorHom (𝟙 a) (𝟙 c)) (S.tensorHomIso β γ) ≪≫
        S.tensorNat (FullyDualPair.sqId x) (FullyDualPair.sqId x') := by
    rw [tensorNat_eq_mapSq, tensorNat_eq_mapSq]
    exact S.tensor.mapSq_whiskerLeft (p := 𝟙 a ×ₘ 𝟙 c) (q := 𝟙 b ×ₘ 𝟙 d) (x := x ×ₘ x')
      (y := x ×ₘ x') (y' := y ×ₘ y') (Iso.prod β γ)
      (Iso.prod (FullyDualPair.sqId x) (FullyDualPair.sqId x'))
  rw [e, Iso.trans_hom, whiskerLeftIso_hom, ← whisker_exchange_assoc, S.tensorNat_sqId]
  simp [sqCell]

/-- The comparison `1 ⊗ (x ≫ y) ≅ (1 ⊗ x) ≫ (1 ⊗ y)` is natural in `x`. -/
theorem tensorCompLeft_trans (Z : M) {X X' X'' : M} {x x' : X ⟶ X'} (φ : x ≅ x')
    (y : X' ⟶ X'') :
    S.tensorHomIso (Iso.refl (𝟙 Z)) (whiskerRightIso φ y) ≪≫ S.tensorCompLeft Z x' y =
      S.tensorCompLeft Z x y ≪≫
        whiskerRightIso (S.tensorHomIso (Iso.refl (𝟙 Z)) φ) (S.tensorHom (𝟙 Z) y) := by
  ext
  have e : S.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ φ.hom ▷ y) ≫
        S.tensor.map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (x' ≫ y)) =
      S.tensor.map₂ ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (x ≫ y)) ≫
        S.tensor.map₂ ((𝟙 (𝟙 Z) ×ₘ φ.hom : (𝟙 Z ×ₘ x) ⟶ (𝟙 Z ×ₘ x')) ▷ (𝟙 Z ×ₘ y)) := by
    rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [tensorCompLeft, tensorHomIso, tensorator, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_symm_eq, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [reassoc_of% e, S.tensor.map₂_whisker_right]
  simp

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)
  (Br : BraidedMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
    M.tensorUnit M.twoUnitors)

/-- The invertible 2-cell between the composites defining Serre automorphisms that is induced by
2-cells between the evaluations and between their right adjoints. -/
def serreMapIso {X Y : B} {ev ev₂ : M.tensorObj X Y ⟶ M.tensorUnit.unit}
    {evR evR₂ : M.tensorUnit.unit ⟶ M.tensorObj X Y} (φ : ev ≅ ev₂) (ψ : evR ≅ evR₂) :
    M.tensorUnit.rInvApp X ≫ M.tensorHom (𝟙 X) evR ≫ M.assocInvApp X X Y ≫
        M.tensorHom (Br.braiding.bApp X X) (𝟙 Y) ≫ M.assocApp X X Y ≫
        M.tensorHom (𝟙 X) ev ≫ M.tensorUnit.rApp X ≅
      M.tensorUnit.rInvApp X ≫ M.tensorHom (𝟙 X) evR₂ ≫ M.assocInvApp X X Y ≫
        M.tensorHom (Br.braiding.bApp X X) (𝟙 Y) ≫ M.assocApp X X Y ≫
        M.tensorHom (𝟙 X) ev₂ ≫ M.tensorUnit.rApp X :=
  hcompIso (Iso.refl (M.tensorUnit.rInvApp X))
    (hcompIso (M.tensorHomIso (Iso.refl (𝟙 X)) ψ)
      (hcompIso (Iso.refl (M.assocInvApp X X Y))
        (hcompIso (Iso.refl (M.tensorHom (Br.braiding.bApp X X) (𝟙 Y)))
          (hcompIso (Iso.refl (M.assocApp X X Y))
            (hcompIso (M.tensorHomIso (Iso.refl (𝟙 X)) φ)
              (Iso.refl (M.tensorUnit.rApp X)))))))

end CategoryTheory.Bicategory.MonoidalBicategory

namespace CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

open MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
    C.tensorUnit C.twoUnitors}
  {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
    C'.tensorUnit C'.twoUnitors}
  (H : BraidedMonoidalHomomorphismData Br Br')

/-- The square of the comparison at `1 ⊗ f` is natural in the image of `f`. -/
theorem serreSqLeft_trans (X : B) {Y Z : B} {Y' Z' : B'} (f : Y ⟶ Z) {f' f'' : Y' ⟶ Z'}
    (p : Y' ⟶ H.obj Y) (q : Z' ⟶ H.obj Z) (ε : f' ≫ q ≅ p ≫ H.map f) (φ : f'' ≅ f') :
    H.serreSqLeft X f f'' p q (whiskerRightIso φ q ≪≫ ε) =
      H.serreSqLeft X f f' p q ε ≪≫
        whiskerRightIso (C'.tensorHomIso (Iso.refl (𝟙 (H.obj X))) φ.symm)
          (C'.tensorHom (𝟙 (H.obj X)) q ≫ H.χApp X Z) := by
  have e : C'.tensorHomIso (Iso.refl (𝟙 (H.obj X))) (whiskerRightIso φ q ≪≫ ε).symm ≪≫
        C'.tensorCompLeft (H.obj X) f'' q =
      C'.tensorHomIso (Iso.refl (𝟙 (H.obj X))) ε.symm ≪≫ C'.tensorCompLeft (H.obj X) f' q ≪≫
        whiskerRightIso (C'.tensorHomIso (Iso.refl (𝟙 (H.obj X))) φ.symm)
          (C'.tensorHom (𝟙 (H.obj X)) q) := by
    rw [← C'.tensorCompLeft_trans]
    ext
    simp only [TensorAssociator.tensorHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Iso.trans_inv]
    rw [← Category.assoc (C'.tensor.map₂ _), ← C'.tensor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  unfold serreSqLeft
  rw [e]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, comp_whiskerRight, Category.assoc]
  simp

/-- The comparison of Serre automorphisms is natural in the images of the evaluation and of its
right adjoint. -/
theorem serreSquarePasting_trans {X Y : B} (ev : C.tensorObj X Y ⟶ C.tensorUnit.unit)
    (evR : C.tensorUnit.unit ⟶ C.tensorObj X Y)
    {ev' ev'' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' evR'' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR) (φ : ev'' ≅ ev') (ψ : evR'' ≅ evR') :
    TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev'' evR''
        (whiskerRightIso φ H.ι.hom ≪≫ εev) (whiskerRightIso ψ (H.χApp X Y) ≪≫ εR) =
      TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev' evR' εev εR ≪≫
        C'.serreMapIso Br' φ.symm ψ.symm := by
  have triv : ∀ {a b a' b' : B'} {x : a ⟶ b} {t : b ⟶ b'} {l : a ⟶ a'} {z : a' ⟶ b'}
      (n : l ≫ z ≅ x ≫ t), n = n ≪≫ whiskerRightIso (Iso.refl x) t := fun n => by
    ext
    simp
  rw [H.serreSquarePasting_eq, H.serreSquarePasting_eq, serreSqLeft_trans, serreSqLeft_trans]
  conv_lhs => rw [triv (H.serreSq₁ X), triv (H.serreSq₃ X Y), triv (H.serreSq₄ X Y),
    triv (H.serreSq₅ X Y), triv (H.serreSq₇ X)]
  simp only [pasteNat_trans]
  ext
  simp only [serreMapIso, Iso.trans_hom, Category.assoc, whiskerRightIso_hom]
  rw [rightUnitor_naturality]

end CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} {L R : C.carrier}
  {ev₁ ev₂ : C.monoidal.tensorObj L R ⟶ C.monoidal.tensorUnit.unit}
  {coev₁ coev₂ : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj R L}
  (cl₁ : C.monoidal.leftCuspPath ev₁ coev₁ ≅ 𝟙 L) (cr₁ : C.monoidal.rightCuspPath ev₁ coev₁ ≅ 𝟙 R)
  (cl₂ : C.monoidal.leftCuspPath ev₂ coev₂ ≅ 𝟙 L) (cr₂ : C.monoidal.rightCuspPath ev₂ coev₂ ≅ 𝟙 R)
  {evR₁ evR₂ : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj L R}
  (adj₁ : ev₁ ⊣ evR₁) (adj₂ : ev₂ ⊣ evR₂) (φ : ev₁ ≅ ev₂)

/-- The transport along the identity, with the identity between the duals, given by an invertible
2-cell between two evaluations. -/
def ofEvIso :
    TransportAlong (C := C) ⟨⟨L, R, ev₁, coev₁, cl₁, cr₁⟩, evR₁, adj₁⟩
      ⟨⟨L, R, ev₂, coev₂, cl₂, cr₂⟩, evR₂, adj₂⟩ (𝟙 L) :=
  ⟨𝟙 R, φ ≪≫ (λ_ ev₂).symm ≪≫ whiskerRightIso (C.monoidal.tensorIdIso L R).symm ev₂,
    whiskerLeftIso evR₁ (C.monoidal.tensorIdIso L R) ≪≫ ρ_ evR₁ ≪≫
      conjugateIsoEquiv adj₁ adj₂ φ.symm, by
    have e : (φ ≪≫ (λ_ ev₂).symm ≪≫
          whiskerRightIso (C.monoidal.tensorIdIso L R).symm ev₂).inv ≫ (ρ_ ev₁).inv =
        (C.monoidal.tensorIdIso L R).hom ▷ ev₂ ≫ ((λ_ ev₂).hom ≫ φ.inv ≫ (ρ_ ev₁).inv) ≫
          ev₁ ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
      simp
    rw [e, mateEquiv_whisker]
    simp [conjugateEquiv_apply]⟩

/-- The square of the right adjoint of the comparison is the conjugate of the change of evaluation.
-/
theorem ofEvIso_evRSq :
    𝟙 (𝟙 C.monoidal.tensorUnit.unit) ▷ evR₂ ≫
        (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ).evRSq.hom =
      (sqCell (conjugateIsoEquiv adj₁ adj₂ φ.symm).symm).hom ≫
        evR₁ ◁ (C.monoidal.tensorIdIso L R).inv := by
  show _ ≫ (λ_ evR₂ ≪≫ (whiskerLeftIso evR₁ (C.monoidal.tensorIdIso L R) ≪≫ ρ_ evR₁ ≪≫
    conjugateIsoEquiv adj₁ adj₂ φ.symm).symm).hom = _
  simp [sqCell, FullyDualPair.sqId]

/-- The evaluation square of the comparison is the change of evaluation. -/
theorem ofEvIso_evSq :
    (C.monoidal.tensorIdIso L R).inv ▷ ev₂ ≫ (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ).evSq.hom =
      (sqCell φ.symm).hom ≫ ev₁ ◁ 𝟙 (𝟙 C.monoidal.tensorUnit.unit) := by
  show _ ≫ ((φ ≪≫ (λ_ ev₂).symm ≪≫
    whiskerRightIso (C.monoidal.tensorIdIso L R).symm ev₂).symm ≪≫ (ρ_ ev₁).symm).hom = _
  simp [sqCell, FullyDualPair.sqId]

/-- An identity square is the square of an identity 2-cell. -/
theorem sqCell_refl {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} (x : a ⟶ b) :
    sqCell (Iso.refl x) = FullyDualPair.sqId x := by
  ext
  simp [sqCell]

/-- The naturality 2-cell of the Serre automorphisms at the identity, for the transport given by
a 2-cell between the evaluations, is the induced 2-cell. -/
theorem serreNaturality_ofEvIso :
    (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ).serreNaturality =
      sqCell (C.monoidal.serreMapIso C.symmetric.toBraidedMonoidalBicategory φ
        (conjugateIsoEquiv adj₁ adj₂ φ.symm)).symm := by
  set ψ := conjugateIsoEquiv adj₁ adj₂ φ.symm
  have h₁ := C.monoidal.rInvNat_id L
  have h₂ : (C.monoidal.tensorIdIso L C.monoidal.tensorUnit.unit).inv ▷ C.monoidal.tensorHom (𝟙 L)
      evR₂ ≫
      (C.monoidal.tensorNat (FullyDualPair.sqId (𝟙 L)).symm
        (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ).evRSq).hom =
      (sqCell (C.monoidal.tensorHomIso (Iso.refl (𝟙 L)) ψ.symm)).hom ≫
        C.monoidal.tensorHom (𝟙 L) evR₁ ◁ ((C.monoidal.tensorIdIso L (C.monoidal.tensorObj L
            R)).inv ≫
          C.monoidal.tensor.map₂ (𝟙 (𝟙 L) ×ₘ (C.monoidal.tensorIdIso L R).inv)) := by
    have h := C.monoidal.tensorNat_legs (sqId_symm_id L) (ofEvIso_evRSq cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ)
    have h' := C.monoidal.tensorNat_sqCell (Iso.refl (𝟙 L)) ψ.symm
    rw [sqCell_refl] at h'
    rw [C.monoidal.tensor_map₂_id_id, id_whiskerRight, Category.id_comp] at h
    rw [h, ← Category.assoc, h', Category.assoc, ← whiskerLeft_comp]
    rfl
  have h₃ := C.monoidal.assocInvNat_id L L R
  have h₄ := TransportAlong.id_sq₄ (C := C) ⟨⟨L, R, ev₁, coev₁, cl₁, cr₁⟩, evR₁, adj₁⟩
  have h₅ := C.monoidal.assocNat_id L L R
  have h₆ : ((C.monoidal.tensorIdIso L (C.monoidal.tensorObj L R)).inv ≫
          C.monoidal.tensor.map₂ (𝟙 (𝟙 L) ×ₘ (C.monoidal.tensorIdIso L R).inv)) ▷
              C.monoidal.tensorHom (𝟙 L) ev₂ ≫
      (C.monoidal.tensorNat (FullyDualPair.sqId (𝟙 L)).symm
        (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ).evSq).hom =
      (sqCell (C.monoidal.tensorHomIso (Iso.refl (𝟙 L)) φ.symm)).hom ≫
        C.monoidal.tensorHom (𝟙 L) ev₁ ◁ (C.monoidal.tensorIdIso L C.monoidal.tensorUnit.unit).inv
            := by
    have h := C.monoidal.tensorNat_legs (sqId_symm_id L) (ofEvIso_evSq cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ)
    have h' := C.monoidal.tensorNat_sqCell (Iso.refl (𝟙 L)) φ.symm
    rw [sqCell_refl] at h'
    rw [C.monoidal.tensor_map₂_id_id, whiskerLeft_id, Category.comp_id] at h
    rw [comp_whiskerRight]
    exact (Category.assoc _ _ _).trans ((whisker_eq _ h).trans h')
  have h₇ := C.monoidal.rNat_id L
  refine (sqPaste7_eq_of_legs h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans ?_
  simp only [sqPaste5_eq, ← sqCell_refl, sqPaste2_sqCell]
  congr 1
  simp only [serreMapIso, hcompIso_symm]
  rfl

include cl₁ cr₁ cl₂ cr₂ in
/-- Trivialisations related by the 2-cell induced from a 2-cell between two evaluations are
compatible along the identity. -/
theorem isCompatible_of_evIso (hfd₁ hfd₂ : C.monoidal.IsFullyDualizableObject L)
    (t₁ : AdjointDualPair.serre (C := C) ⟨⟨L, R, ev₁, coev₁, cl₁, cr₁⟩, evR₁, adj₁⟩ ≅ 𝟙 L)
    (t₂ : AdjointDualPair.serre (C := C) ⟨⟨L, R, ev₂, coev₂, cl₂, cr₂⟩, evR₂, adj₂⟩ ≅ 𝟙 L)
    (ht : t₂ = (C.monoidal.serreMapIso C.symmetric.toBraidedMonoidalBicategory φ
      (conjugateIsoEquiv adj₁ adj₂ φ.symm)).symm ≪≫ t₁) :
    CalabiYauObject.IsCompatible
      (⟨⟨⟨L, R, ev₁, coev₁, cl₁, cr₁⟩, evR₁, adj₁⟩, hfd₁, t₁⟩ : C.CalabiYauObject)
      ⟨⟨⟨L, R, ev₂, coev₂, cl₂, cr₂⟩, evR₂, adj₂⟩, hfd₂, t₂⟩ (𝟙 L) :=
  .of_transport (IsEquivalence.id _) (ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ)
    (sqCell_triv _ (serreNaturality_ofEvIso cl₁ cr₁ cl₂ cr₂ adj₁ adj₂ φ) ht)

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsCalabiYauImage

open SymMonBicat

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {Z : SymmetricMonoidalHomomorphism M M'} {X : M.CalabiYauObject}
  {X' X'' : M'.CalabiYauObject}

/-- Any two images of a Calabi–Yau object have the same object, and its identity is compatible
with their trivialisations, so it is a 1-morphism of Calabi–Yau objects between them. -/
theorem exists_isCompatible (h' : Z.IsCalabiYauImage X X') (h'' : Z.IsCalabiYauImage X X'') :
    ∃ e : X'.dual.pair.left = X''.dual.pair.left, X'.IsCompatible X'' (eqToHom e) := by
  obtain ⟨ev', coev', cl', cr', evR', adj', hfd', εev', εR', hm', rfl⟩ := h'
  obtain ⟨ev'', coev'', cl'', cr'', evR'', adj'', hfd'', εev'', εR'', hm'', rfl⟩ := h''
  refine ⟨rfl, ?_⟩
  obtain ⟨χ, hχ⟩ := exists_whiskerRight_eq ⟨Z.ι.inv, ⟨Z.ι.unit⟩, ⟨Z.ι.counit⟩⟩
    (εev''.hom ≫ εev'.inv)
  have hi : IsIso (χ ▷ Z.ι.hom) := by
    rw [hχ]
    infer_instance
  have : IsIso χ := isIso_of_isIso_whiskerRight Z.ι.unit.symm χ
  let φ : ev'' ≅ ev' := asIso χ
  let ψ : evR'' ≅ evR' := conjugateIsoEquiv adj'' adj' φ.symm
  have e₁ : εev'' = whiskerRightIso φ Z.ι.hom ≪≫ εev' := by
    ext
    simp [φ, hχ]
  have e₂ : εR'' = whiskerRightIso ψ (Z.χApp X.dual.pair.left X.dual.pair.right) ≪≫ εR' := by
    refine Iso.ext ?_
    have h := conjugateEquiv_mateEquiv_vcomp adj'' adj'
      (Z.toPseudofunctor.mapAdjunction X.dual.adj) φ.inv εev'.inv
    rw [hm'] at h
    rw [← hm'', e₁]
    exact h
  have e : TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u X.dual.pair.ev
        X.dual.evR ev'' evR'' εev'' εR'' =
      TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u X.dual.pair.ev
        X.dual.evR ev' evR' εev' εR' ≪≫
        M'.monoidal.serreMapIso M'.symmetric.toBraidedMonoidalBicategory φ.symm ψ.symm := by
    rw [e₁, e₂]
    exact Z.toBraidedMonoidalHomomorphismData.serreSquarePasting_trans X.dual.pair.ev
      X.dual.evR εev' εR' φ ψ
  have hψ : conjugateIsoEquiv adj' adj'' φ.symm.symm = ψ.symm := Iso.ext rfl
  refine AdjointDualPair.TransportAlong.isCompatible_of_evIso cl' cr' cl'' cr'' adj' adj'' φ.symm
    hfd' hfd'' _ _ ?_
  rw [hψ, e]
  exact Iso.ext (Category.assoc _ _ _)

/-- Two images of a Calabi–Yau object with the same duality data are equal. -/
theorem eq_of_dual_eq (h' : Z.IsCalabiYauImage X X') (h'' : Z.IsCalabiYauImage X X'')
    (hd : X'.dual = X''.dual) : X' = X'' := by
  obtain ⟨he, hc⟩ := exists_isCompatible h' h''
  obtain ⟨D, hfd, t⟩ := X'
  obtain ⟨D', hfd', t'⟩ := X''
  obtain rfl : D = D' := hd
  exact congrArg (SymMonBicat.CalabiYauObject.mk D hfd)
    (((SymMonBicat.CalabiYauObject.existsUnique_triv_isCompatible ⟨D, hfd, t⟩ D hfd
      (IsEquivalence.id _)).unique hc (SymMonBicat.CalabiYauObject.IsCompatible.id _)).symm)

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.IsCalabiYauImage

namespace CategoryTheory.Bicategory.SymMonBicat

/-- Under the identity homomorphism, a Calabi–Yau object with the same duality data as `X` is an
image of `X` exactly when it is `X`. -/
theorem isCalabiYauImage_idHom_iff_eq (M : SymMonBicat.{w, v, u}) (X X' : M.CalabiYauObject)
    (hd : X'.dual = X.dual) : (idHom M).IsCalabiYauImage X X' ↔ X' = X := by
  have self : (idHom M).IsCalabiYauImage X X := by
    obtain ⟨⟨⟨L, R, ev, coev, cl, cr⟩, evR, adj⟩, hfd, triv⟩ := X
    refine ⟨ev, coev, cl, cr, evR, adj, hfd, idNat ev, idNat evR, ?_, ?_⟩
    · rw [idHom_mapAdjunction]
      exact mateEquiv_leftUnitor_hom_rightUnitor_inv adj
    · refine congrArg (CalabiYauObject.mk _ hfd) (Iso.ext ?_)
      exact ((congrArg (· ≫ triv.hom ≫ 𝟙 (𝟙 L))
        (idHom_serreSquarePasting_inv M ev evR)).trans
        ((Category.id_comp _).trans (Category.comp_id _))).symm
  exact ⟨fun h => h.eq_of_dual_eq self hd, by rintro rfl; exact self⟩

end CategoryTheory.Bicategory.SymMonBicat
