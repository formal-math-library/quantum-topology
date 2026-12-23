/-
Joining the two newest colours is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.CompCancel

/-!
# Joins of colours are natural

Naturality passes along respected cells and cancels an injective natural map with an inverse.  As
joining and then transposing is transposing twice and then joining behind, a join is natural as
soon as the transpositions and the join of exactly two colours are.

## Main results

* `Push.Forest.Respects.isCompatible_merge`, `Push.Forest.Respects.isCompatible_absorb`,
  `Push.Forest.ColourMap.IsNatural.of_respects`, `Push.Forest.ColourMap.IsNatural.of_comp_right`.
* `Push.Forest.isNatural_join_of_zero`: the join is natural from that of exactly two colours.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}

/-- Compatibility is kept when a change of the common sides is undone. -/
theorem isCompatible_of_changeSides {B : Type u} [Bicategory.{w, v} B] {x x' y y' : B}
    {u u' : x ⟶ y} {v v' : x' ⟶ y'} {f f₁ : x ⟶ x'} {g g₁ : y ⟶ y'} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {p : f ≅ f₁} {q : g ≅ g₁} {η : u ≅ u'} {θ : v ≅ v'}
    (h : IsCompatible (BicatSquare.changeSides p q s) (BicatSquare.changeSides p q t) η θ) :
    IsCompatible s t η θ := by
  have k := h.changeSides p.symm q.symm
  simpa only [BicatSquare.changeSides_changeSides, Iso.self_symm_id,
    BicatSquare.changeSides_refl] using k

/-- A change of sides behind a factor. -/
theorem tensor_id_changeSides {x x' y y' : M} {u : x ⟶ y} {v : x' ⟶ y'} {f f₁ : x ⟶ x'}
    {g g₁ : y ⟶ y'} (p : f ≅ f₁) (q : g ≅ g₁) (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.changeSides p q s) =
      BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) p) (tensorIso (Iso.refl (𝟙 a)) q)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) := by
  conv_lhs => rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a))]
  rw [BicatSquare.tensor_changeSides]

variable {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {q q' q'' : ℕ}

/-- A respected cell carries compatibility with merges back. -/
theorem Respects.isCompatible_merge {X Y : M} {F G : X ⟶ Y} {p : tensorObj a X ⟶ X}
    {p' : tensorObj a Y ⟶ Y} {e : Carries p p' F} {e' : Carries p p' G} {φ : F ≅ G}
    (hr : Respects φ e e') {μ : tensorHom (𝟙 a) p ≫ p ≅ pantsHead m X ≫ p}
    {μ' : tensorHom (𝟙 a) p' ≫ p' ≅ pantsHead m Y ≫ p'}
    (h : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e')
      (BicatSquare.paste (pantsHeadNat m G) e') μ μ') :
    IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m F) e) μ μ' := by
  have k := h.changeSides
    (tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 a)) φ.symm)) φ.symm
  have e₁ : pantsHeadNat m F = BicatSquare.changeSides
      (tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 a)) φ.symm))
      (tensorIso (Iso.refl (𝟙 a)) φ.symm) (pantsHeadNat m G) :=
    (BicatSquare.IsNatural.changeSides_eq (p := tensorIso (Iso.refl (𝟙 a))
      (tensorIso (Iso.refl (𝟙 a)) φ.symm)) (q := tensorIso (Iso.refl (𝟙 a)) φ.symm)
      (pantsHeadNat_natural m φ.inv)).symm
  have e₂ : e = BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) φ.symm) φ.symm e' :=
    (BicatSquare.IsNatural.changeSides_eq hr.symm).symm
  rw [e₂, e₁, tensor_id_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides]
  exact k

/-- A respected cell carries compatibility with absorptions back. -/
theorem Respects.isCompatible_absorb {X Y : M} {F G : X ⟶ Y} {p : tensorObj a X ⟶ X}
    {p' : tensorObj a Y ⟶ Y} {e : Carries p p' F} {e' : Carries p p' G} {φ : F ≅ G}
    (hr : Respects φ e e') {μ : cupHead i X ≫ p ≅ 𝟙 X} {μ' : cupHead i Y ≫ p' ≅ 𝟙 Y}
    (h : IsCompatible (BicatSquare.paste (cupHeadNat i G) e') (BicatSquare.id G) μ μ') :
    IsCompatible (BicatSquare.paste (cupHeadNat i F) e) (BicatSquare.id F) μ μ' := by
  have k := h.changeSides φ.symm φ.symm
  have e₁ : cupHeadNat i F = BicatSquare.changeSides φ.symm
      (tensorIso (Iso.refl (𝟙 a)) φ.symm) (cupHeadNat i G) :=
    (BicatSquare.IsNatural.changeSides_eq (q := tensorIso (Iso.refl (𝟙 a)) φ.symm)
      (cupHeadNat_natural i φ.inv)).symm
  have e₂ : BicatSquare.id F = BicatSquare.changeSides φ.symm φ.symm (BicatSquare.id G) :=
    (BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_id φ.inv)).symm
  have e₃ : e = BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) φ.symm) φ.symm e' :=
    (BicatSquare.IsNatural.changeSides_eq hr.symm).symm
  rw [e₃, e₁, e₂, BicatSquare.paste_changeSides]
  exact k

/-- A respected cell between maps of colours carries naturality back. -/
theorem ColourMap.IsNatural.of_respects {F G : ColourMap m q q'} (φ : F.hom ≅ G.hom)
    (h : ∀ c, ∃ e : F.toFun c = G.toFun c, Respects φ (e ▸ F.carries c) (G.carries c))
    (hG : G.IsNatural α l) : F.IsNatural α l := by
  obtain ⟨f, H, cF⟩ := F
  obtain ⟨g, K, cG⟩ := G
  obtain rfl : f = g := funext fun c => (h c).1
  have hc : ∀ c, cF c =
      BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) φ.symm) φ.symm (cG c) := fun c => by
    obtain ⟨_, hr⟩ := h c
    exact (BicatSquare.IsNatural.changeSides_eq hr.symm).symm
  have hs : ∀ c, (cF c).shift = BicatSquare.changeSides
      (tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 a)) φ.symm))
      (tensorIso (Iso.refl (𝟙 a)) φ.symm) (cG c).shift := fun c => by
    obtain ⟨_, hr⟩ := h c
    exact (BicatSquare.IsNatural.changeSides_eq hr.symm.shift).symm
  refine ⟨fun c => ?_, fun c => ?_, fun c d hcd h' => ?_⟩
  · obtain ⟨_, hr⟩ := h c
    exact hr.isCompatible_merge (hG.merge c)
  · obtain ⟨_, hr⟩ := h c
    exact hr.isCompatible_absorb (hG.absorb c)
  · have k := (hG.pass c d hcd h').changeSides
      (tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 a)) φ.symm)) φ.symm
    simp only at k ⊢
    rw [hs, hc, hc, tensor_id_changeSides, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides]
    exact k

/-- An injective natural map with an inverse cancels behind. -/
theorem ColourMap.IsNatural.of_comp_right {F : ColourMap m q q'} {T : ColourMap m q' q''}
    (hT : T.IsNatural α l) {T₀ : slots a q'' ⟶ slots a q'} (ι : T.hom ≫ T₀ ≅ 𝟙 _)
    (hi : Function.Injective T.toFun) (h : (F.comp T).IsNatural α l) : F.IsNatural α l := by
  refine ⟨fun c => ?_, fun c => ?_, fun c d hcd h' => ?_⟩
  · have k := h.merge c
    simp only [ColourMap.comp, Function.comp_apply] at k
    rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides, BicatSquare.comp_paste, BicatSquare.comp_paste] at k
    exact (IsCompatible.of_comp_right ι (hT.merge (F.toFun c)) (isCompatible_of_changeSides k))
  · have k := h.absorb c
    simp only [ColourMap.comp, Function.comp_apply] at k
    rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl, BicatSquare.comp_paste, ← BicatSquare.id_comp] at k
    exact IsCompatible.of_comp_right ι (hT.absorb (F.toFun c)) k
  · have k := h.pass c d hcd fun e => h' (hi e)
    simp only [ColourMap.comp, Function.comp_apply] at k
    rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
      BicatSquare.paste_changeSides, BicatSquare.paste_changeSides, BicatSquare.comp_paste,
      BicatSquare.comp_paste] at k
    exact IsCompatible.of_comp_right ι (hT.pass _ _ h' fun e => h' (hi e))
      (isCompatible_of_changeSides k)

/-- The two newest colours exchanged are different colours. -/
theorem transposeFun_transposeFun (q : ℕ) (c : Fin (q + 2)) :
    transposeFun q (transposeFun q c) = c := by
  induction c using Fin.cases with
  | zero => rfl
  | succ c =>
    induction c using Fin.cases with
    | zero => rfl
    | succ c => rfl

/-- The join of the two newest colours is natural if transpositions are and it is so for exactly
two colours. -/
theorem isNatural_join_of_zero (β : m ≅ braiding a a ≫ m)
    (ht : ∀ k, (ColourMap.transpose (m := m) k).IsNatural α l)
    (h₀ : (ColourMap.join α β 0).IsNatural α l) :
    ∀ k, (ColourMap.join α β k).IsNatural α l
  | 0 => h₀
  | k + 1 =>
    ColourMap.IsNatural.of_comp_right (ht k) (swapHeadInvolution a a (slots a k))
      (Function.LeftInverse.injective (transposeFun_transposeFun k))
      (ColourMap.IsNatural.of_respects (G := (ColourMap.transpose m k).behind.comp
          ((ColourMap.transpose m (k + 1)).comp (ColourMap.join α β k).behind))
        (pantsSwap m (slots a k)).symm
        (respects_join_transpose β (ht k))
        ((ht k).behind.comp ((ht (k + 1)).comp (isNatural_join_of_zero β ht h₀ k).behind)))

end BordismPresentation.Push.Forest
