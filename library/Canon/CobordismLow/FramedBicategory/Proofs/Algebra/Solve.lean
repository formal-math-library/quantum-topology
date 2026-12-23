/-
Squares at coevaluations determined by the cusp.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.CalabiYauTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Pair
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.CoevEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreLift
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# Solving for squares

An equivalence between two objects with duals and a square on the evaluations determine a square
on the coevaluations for which a given pair of cusps is compatible. Two facts are used: two
squares on the same vertical equivalences differ by one 2-cell on the right, and bending with the
evaluation is an equivalence of categories, so that this 2-cell comes from the coevaluation.

## Main results

* `CobordismLow.exists_coevSquare`: over an equivalence and a square on the evaluations there is a
  square on the coevaluations for which a given pair of cusps is compatible.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

namespace CobordismLow

variable {C : Type u} [Bicategory.{w, v} C]

/-- Two squares on the same pair of sides are compatible along any invertible 2-cell on the left
and a suitable one on the right, when the first side has an inverse. -/
theorem exists_iso_isCompatible {a a' b b' : C} {u u' : a ⟶ b} {v v' : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} {f₀ : a' ⟶ a} (i : WeakInverse f f₀) (s : BicatSquare u v f g)
    (t : BicatSquare u' v' f g) (p : u ≅ u') :
    ∃ q : v ≅ v', BicatSquare.IsCompatible s t p q := by
  obtain ⟨x, hx⟩ := i.exists_whiskerLeft_eq (s.hom ≫ p.hom ▷ g ≫ t.inv)
  obtain ⟨y, hy⟩ := i.exists_whiskerLeft_eq (t.hom ≫ p.inv ▷ g ≫ s.inv)
  refine ⟨⟨x, y, whiskerLeft_injective_of_iso i.counit ?_,
    whiskerLeft_injective_of_iso i.counit ?_⟩, ?_⟩
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [BicatSquare.IsCompatible, hx]

/-- The inverse mate of an invertible square whose vertical sides are equivalences is
invertible. -/
theorem isIso_mateEquiv_symm {a b c d : C} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (e₁ : a ≌ c) (e₂ : b ≌ d)
    (β : r₁ ≫ e₁.hom ≅ e₂.hom ≫ r₂) :
    IsIso ((mateEquiv adj₁ adj₂).symm β.hom) := by
  let adj₃ : e₁.hom ⊣ e₁.inv :=
    ⟨e₁.unit.hom, e₁.counit.hom, e₁.left_triangle_hom, e₁.right_triangle_hom⟩
  let adj₄ : e₂.hom ⊣ e₂.inv :=
    ⟨e₂.unit.hom, e₂.counit.hom, e₂.left_triangle_hom, e₂.right_triangle_hom⟩
  have h : IsIso (mateEquiv adj₄ adj₃ β.hom) := by
    rw [mateEquiv_apply']
    dsimp [bicategoricalComp, adj₃, adj₄]
    infer_instance
  have e := iterated_mateEquiv_conjugateEquiv_symm adj₁ adj₂ adj₃ adj₄
    (mateEquiv adj₄ adj₃ β.hom)
  rw [Equiv.symm_apply_apply] at e
  rw [e]
  infer_instance

open MonoidalCategory in
/-- In a monoidal category, a map of duals commuting with the evaluations carries the first
coevaluation to a 1-morphism bending to the identity along the second evaluation. -/
theorem bend_coev_eq_id {D : Type*} [Category D] [MonoidalCategory D] {x x' y y' : D}
    {f : x ⟶ y} {g : x' ⟶ y'} [IsIso f] {e : x ⊗ x' ⟶ 𝟙_ D} {e' : y ⊗ y' ⟶ 𝟙_ D}
    {c : 𝟙_ D ⟶ x' ⊗ x} (he : (f ⊗ₘ g) ≫ e' = e)
    (z : (ρ_ x).inv ≫ x ◁ c ≫ (α_ x x' x).inv ≫ e ▷ x ≫ (λ_ x).hom = 𝟙 x) :
    (ρ_ y).inv ≫ y ◁ (c ≫ (g ⊗ₘ f)) ≫ (α_ y y' y).inv ≫ e' ▷ y ≫ (λ_ y).hom = 𝟙 y := by
  let k := (ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ e' ▷ x ≫ (λ_ x).hom
  have hk : f ≫ k = 𝟙 x := by
    calc f ≫ k = (ρ_ x).inv ≫ (f ▷ 𝟙_ D ≫ y ◁ c) ≫ y ◁ g ▷ x ≫ (α_ y y' x).inv ≫ e' ▷ x ≫
            (λ_ x).hom := by simp only [k]; monoidal
      _ = (ρ_ x).inv ≫ x ◁ c ≫ (α_ x x' x).inv ≫ ((f ⊗ₘ g) ≫ e') ▷ x ≫ (λ_ x).hom := by
            rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by rw [he, z]
  calc _ = (ρ_ y).inv ≫ y ◁ (c ≫ g ▷ x) ≫ (α_ y y' x).inv ≫ (e' ▷ x ≫ 𝟙_ D ◁ f) ≫
          (λ_ y).hom := by
        rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
    _ = k ≫ f := by simp only [k]; monoidal
    _ = _ := by
        rw [show k = inv f from IsIso.eq_inv_of_hom_inv_id hk, IsIso.inv_hom_id]

variable [SymmetricMonoidalBicategory C] {X X' : ArrowPair C}

/-- Replacing the coevaluation alone acts on a zigzag by whiskering. -/
theorem zigzagFstCongr_refl_hom {a b : C} (e : tensorObj a b ⟶ unit)
    {c c₁ : unit ⟶ tensorObj b a} (j : c ≅ c₁) :
    (Bord2.zigzagFstCongr (Iso.refl e) j).hom =
      (SymmetricMonoidalBicategoryData.rightUnitor a).hom ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom ▷
        ((SymmetricMonoidalBicategoryData.associator a b a).inv ≫ tensorHom e (𝟙 a) ≫
          (SymmetricMonoidalBicategoryData.leftUnitor a).hom) := by
  dsimp only [Bord2.zigzagFstCongr, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  change _ ◁ (tensorHom₂ _ _ ▷ _ ≫ _ ◁ _ ◁ tensorHom₂ (𝟙 e) (𝟙 (𝟙 a)) ▷ _) = _
  rw [HomFunctor.tensorHom₂_id, id_whiskerRight, Bicategory.whiskerLeft_id,
    Bicategory.whiskerLeft_id, Category.comp_id]
  rfl

open ClassCategory MonoidalCategory in
/-- Over an equivalence and a square on the evaluations there is a square on the
coevaluations. -/
theorem nonempty_coevSquare (hX : IsInternalEquivalence X.hom)
    (eH : tensorObj X.left X'.left ⟶ unit) (eK : tensorObj X.right X'.right ⟶ unit)
    (γ : BicatSquare eH eK (tensorHom X.hom X'.hom) (𝟙 unit))
    {cH : unit ⟶ tensorObj X'.left X.left} {cK : unit ⟶ tensorObj X'.right X.right}
    (iH : zigzagFst eH cH ≅ 𝟙 X.left) (iK : zigzagFst eK cK ≅ 𝟙 X.right)
    (iK' : zigzagSnd eK cK ≅ 𝟙 X'.right) :
    Nonempty (BicatSquare cH cK (𝟙 unit) (tensorHom X'.hom X.hom)) := by
  obtain ⟨f₀, ⟨u⟩, ⟨c⟩⟩ := hX
  let x : ClassCategory C := ⟨X.left⟩
  let y : ClassCategory C := ⟨X.right⟩
  let x' : ClassCategory C := ⟨X'.left⟩
  let y' : ClassCategory C := ⟨X'.right⟩
  have : IsIso (cls X.hom : x ⟶ y) := ⟨cls f₀, cls_eq u.symm, cls_eq c⟩
  have h := bend_coev_eq_id (x := x) (y := y) (x' := x') (y' := y') (g := cls X'.hom)
    (f := cls X.hom) (e := cls eH) (e' := cls eK) (c := cls cH)
    (cls_eq (γ ≪≫ Bicategory.rightUnitor _)) (cls_eq iH)
  obtain ⟨i⟩ := ClassCategory.nonempty_iso
    (f := zigzagFst eK (cH ≫ tensorHom X'.hom X.hom)) (g := zigzagFst eK cK)
    (h.trans (cls_eq iK).symm)
  let d : DualData X.right := ⟨X'.right, eK, cK, ⟨iK⟩, ⟨iK'⟩⟩
  have := d.isEquivalence_coevTensor X.right
  have : (d.evTensor X.right).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (d.coevTensor X.right) (d.evTensor X.right)
      (d.coevTensorEvTensorIso X.right).symm
      (d.evTensorCoevTensorIso X.right)).isEquivalence_inverse
  exact ⟨λ_ _ ≪≫ ((d.evTensor X.right).preimageIso
    (Bicategory.associator _ _ _ ≪≫ i ≪≫ (Bicategory.associator _ _ _).symm)).symm⟩

/-- Over an equivalence and a square on the evaluations, the square on the coevaluations can be
chosen so that a given pair of cusps is compatible. -/
theorem exists_coevSquare (hX : IsInternalEquivalence X.hom)
    (eH : tensorObj X.left X'.left ⟶ unit) (eK : tensorObj X.right X'.right ⟶ unit)
    (γ : BicatSquare eH eK (tensorHom X.hom X'.hom) (𝟙 unit))
    {cH : unit ⟶ tensorObj X'.left X.left} {cK : unit ⟶ tensorObj X'.right X.right}
    (iH : zigzagFst eH cH ≅ 𝟙 X.left) (iK : zigzagFst eK cK ≅ 𝟙 X.right)
    (iK' : zigzagSnd eK cK ≅ 𝟙 X'.right) :
    ∃ δ : BicatSquare cH cK (𝟙 unit) (tensorHom X'.hom X.hom),
      ArrowPair.IsCompatiblePair (ArrowPair.isoMk
        (f := zigzagFst (ArrowPair.Hom.mk eH eK γ : tensorObj X X' ⟶ unit)
          (ArrowPair.Hom.mk cH cK δ))
        (g := 𝟙 X) iH iK).hom := by
  obtain ⟨δ₀⟩ := nonempty_coevSquare hX eH eK γ iH iK iK'
  obtain ⟨f₀, ⟨u⟩, ⟨c⟩⟩ := hX
  let e : tensorObj X X' ⟶ unit := ArrowPair.Hom.mk eH eK γ
  let c₀ : unit ⟶ tensorObj X' X := ArrowPair.Hom.mk cH cK δ₀
  obtain ⟨q, hq⟩ := exists_iso_isCompatible ⟨u, c⟩ (ArrowPair.Hom.square (zigzagFst e c₀))
    (BicatSquare.id X.hom) iH
  let d : DualData X.right := ⟨X'.right, eK, cK, ⟨iK⟩, ⟨iK'⟩⟩
  have : (d.evTensor X.right).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (d.coevTensor X.right) (d.evTensor X.right)
      (d.coevTensorEvTensorIso X.right).symm
      (d.evTensorCoevTensorIso X.right)).isEquivalence_inverse
  let ξ : zigzagFst eK cK ≅ zigzagFst eK cK := iK ≪≫ q.symm
  let ζ : cK ≅ cK := (d.evTensor X.right).preimageIso (α_ _ _ _ ≪≫ ξ ≪≫ (α_ _ _ _).symm)
  let δ : BicatSquare cH cK (𝟙 unit) (tensorHom X'.hom X.hom) := whiskerLeftIso _ ζ ≪≫ δ₀
  let c₁ : unit ⟶ tensorObj X' X := ArrowPair.Hom.mk cH cK δ
  let j : c₁ ≅ c₀ := ArrowPair.isoMk (Iso.refl _) ζ
  have hj : ArrowPair.IsCompatiblePair j.hom := ⟨by
    change 𝟙 unit ◁ ζ.hom ≫ δ₀.hom = (whiskerLeftIso _ ζ ≪≫ δ₀).hom ≫ 𝟙 cH ▷ _
    simp⟩
  let k : zigzagFst e c₁ ≅ 𝟙 X :=
    Bord2.zigzagFstCongr (Iso.refl e) j ≪≫ ArrowPair.isoMk iH q
  have : ArrowPair.IsCompatiblePair (ArrowPair.isoMk (f := zigzagFst e c₀) (g := 𝟙 X) iH q).hom :=
    ⟨hq⟩
  have hk : ArrowPair.IsCompatiblePair k.hom := by
    dsimp only [k, Bord2.zigzagFstCongr, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    infer_instance
  refine ⟨δ, ?_⟩
  convert hk using 1
  refine ArrowPair.Hom₂.ext ?_ ?_
  · change iH.hom = (Bord2.zigzagFstCongr (Iso.refl eH) (Iso.refl cH)).hom ≫ iH.hom
    rw [zigzagFstCongr_refl_hom, Iso.refl_hom, HomFunctor.tensorHom₂_id]
    simp
  · change iK.hom = (Bord2.zigzagFstCongr (Iso.refl eK) ζ).hom ≫ q.hom
    rw [← Iso.comp_inv_eq, zigzagFstCongr_refl_hom]
    have hζ : (d.evTensor X.right).map ζ.hom = (α_ _ _ _ ≪≫ ξ ≪≫ (α_ _ _ _).symm).hom :=
      (d.evTensor X.right).map_preimage _
    change ((_ ◁ tensorHom₂ (𝟙 _) ζ.hom) ▷ d.contract X.right) = _ at hζ
    rw [whisker_assoc, Iso.trans_hom, cancel_epi, Iso.trans_hom, Iso.symm_hom, cancel_mono] at hζ
    exact hζ.symm

end CobordismLow
