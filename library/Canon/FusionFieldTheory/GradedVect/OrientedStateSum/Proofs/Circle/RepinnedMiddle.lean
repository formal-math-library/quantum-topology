/-
Halves of a circle at another pin of their middle.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Halves at another pin of the middle

Two rows of a curve cut at three times meet at a pin of the middle cut.  At any other pin of this
cut the rows differ by the invertible row between the two pins, and so do their values.  Hence the
moves of the new middle are carried injectively to those of the old one, those fixing the second
value to such moves, and the values pasted with a move go to the pasting with the carried move.

## Main results

* `FusionFieldTheory.exists_carriedMoves`: moves carried along an invertible 1-morphism.
* `FusionFieldTheory.Extension.exists_repinnedMiddle`: **halves at another pin of the middle.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w₁ v₁ u₁

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- When two cells differ from two others by an invertible 1-morphism in the middle, the moves of
the middle of the former are carried to those of the latter. -/
theorem exists_carriedMoves {e a b b' c : B} {Q : b ⟶ b'} (hQ : IsInvertible Q) {Fa : e ⟶ a}
    {F₁ : e ⟶ b} {F₁' : e ⟶ b'} {Fc : e ⟶ c} (v : F₁ ≫ Q ≅ F₁') {f : a ⟶ b} {f' : a ⟶ b'}
    {g : b ⟶ c} {g' : b' ⟶ c} (μ : g ≅ Q ≫ g') (μ' : f' ≅ f ≫ Q) {Vf : Fa ≫ f ⟶ F₁}
    {Vg : F₁ ≫ g ⟶ Fc} {Vf' : Fa ≫ f' ⟶ F₁'} {Vg' : F₁' ≫ g' ⟶ Fc}
    (hf : Fa ◁ μ'.hom ≫ (α_ _ _ _).inv ≫ Vf ▷ Q ≫ v.hom = Vf')
    (hg : F₁ ◁ μ.hom ≫ (α_ _ _ _).inv ≫ v.hom ▷ g' ≫ Vg' = Vg) :
    ∃ (θ : f' ≫ g' ≅ f ≫ g) (τ : (F₁' ⟶ F₁') → (F₁ ⟶ F₁)), Function.Injective τ ∧
      (∀ M, IsIso M → IsIso (τ M)) ∧
      (∀ M, M ▷ g' ≫ Vg' = Vg' → τ M ▷ g ≫ Vg = Vg) ∧
      ∀ M, (α_ Fa f' g').inv ≫ (Vf' ≫ M) ▷ g' ≫ Vg' =
        Fa ◁ θ.hom ≫ (α_ Fa f g).inv ≫ (Vf ≫ τ M) ▷ g ≫ Vg := by
  obtain ⟨Qi, ⟨η⟩, ⟨ε⟩⟩ := hQ
  let P := (Bicategory.postcompEquivalenceOfIso η ε e).functor
  have : P.IsEquivalence := (Bicategory.postcompEquivalenceOfIso η ε e).isEquivalence_functor
  choose τ hτ using fun M : F₁' ⟶ F₁' ↦
    P.map_surjective (X := F₁) (Y := F₁) (v.hom ≫ M ≫ v.inv)
  replace hτ : ∀ M, τ M ▷ Q = v.hom ≫ M ≫ v.inv := hτ
  have key : ∀ M, τ M ▷ g ≫ Vg =
      F₁ ◁ μ.hom ≫ (α_ _ _ _).inv ≫ v.hom ▷ g' ≫ M ▷ g' ≫ Vg' := fun M ↦ by
    rw [← hg, ← Bicategory.whisker_exchange_assoc,
      Bicategory.associator_inv_naturality_left_assoc, hτ]
    simp
  refine ⟨Bicategory.whiskerRightIso μ' g' ≪≫ α_ f Q g' ≪≫ Bicategory.whiskerLeftIso f μ.symm, τ,
    fun M M' h ↦ ?_, fun M hM ↦ ?_, fun M hM ↦ ?_, fun M ↦ ?_⟩
  · have h' := congrArg (· ▷ Q) h
    simp only [hτ] at h'
    exact (cancel_mono v.inv).1 ((cancel_epi v.hom).1 h')
  · have : IsIso (P.map (τ M)) := by
      change IsIso (τ M ▷ Q)
      rw [hτ]
      infer_instance
    exact isIso_of_fully_faithful P _
  · rw [key, hM, hg]
  · rw [Bicategory.comp_whiskerRight Vf (τ M) g, Category.assoc, key, ← hf]
    simp [← Bicategory.whisker_exchange_assoc]

namespace Extension

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b b' c : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- **Halves at another pin of the middle.** Let two rows of a curve cut at three times have
values with one boundary at the middle.  Through any pin of the middle cut there are rows and
values with the same outer pins, and the moves of their middle are carried to those of the given
one. -/
theorem exists_repinnedMiddle (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌) {f : a ⟶ b} {g : b ⟶ c}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    (hfg : endOf f.edge = startOf g.edge) {Fa : e ⟶ a} {F₁ : e ⟶ b} {Fc : e ⟶ c}
    {Vf : Fa ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ Fc}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    {y : levelPoint (pinned (labelCells M m)) 0}
    (hy : imageAt (pinnedι _) y =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ))
    (hyb : markOf (pinnedMark _) y = b'.mark) :
    ∃ (f' : a ⟶ b') (g' : b' ⟶ c) (F₁' : e ⟶ b') (Vf' : Fa ≫ f' ⟶ F₁')
      (Vg' : F₁' ≫ g' ⟶ Fc) (θ : f' ≫ g' ≅ f ≫ g) (τ : (F₁' ⟶ F₁') → (F₁ ⟶ F₁)),
      mapPoint (pinnedι _) f'.edge =
        (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f'.edge = startOf f.edge ∧ endOf f'.edge = y ∧ startOf g'.edge = y ∧
      endOf g'.edge = endOf g.edge ∧
      IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf' ∧
      IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg' ∧
      Function.Injective τ ∧ (∀ M, IsIso M → IsIso (τ M)) ∧
      (∀ M, M ▷ g' ≫ Vg' = Vg' → τ M ▷ g ≫ Vg = Vg) ∧
      ∀ M, (α_ Fa f' g').inv ≫ (Vf' ≫ M) ▷ g' ≫ Vg' =
        Fa ◁ θ.hom ≫ (α_ Fa f g).inv ≫ (Vf ≫ τ M) ▷ g ≫ Vg := by
  let κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌ := cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ
  let κf := cutsAt (δ (2 : Fin 3)) κ
  let κg := cutsAt (δ (0 : Fin 3)) κ
  have cf : cutsAt (const ⦋0⦌ ⦋1⦌ 1) κf = κ₀ :=
    (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) (by decide))
  have cg : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κg = κ₀ :=
    (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) (by decide))
  have hcut : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (stillCut 1 κ₀) = κ₀ := fun v ↦
    (cutsAt_stillCut _).trans ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id κ₀))
  -- the row between the pins
  obtain ⟨Q, hQ, hQs, hQt⟩ := exists_rowWithPins (φ := φ) (a := b) (b := b') (stillCut 1 κ₀)
    (x := endOf f.edge) (y := y) (by rw [hcut, ← cf]; exact (imageAt_ends_of_row hf).2)
    (by rw [hcut]; exact hy) f.end_eq hyb
  obtain ⟨f', hf', hf's, hf't⟩ := exists_rowWithPins (φ := φ) (a := a) (b := b') κf
    (x := startOf f.edge) (y := y) (imageAt_ends_of_row hf).1 (by rw [cf]; exact hy) f.start_eq hyb
  obtain ⟨g', hg', hg's, hg't⟩ := exists_rowWithPins (φ := φ) (a := b') (b := c) κg
    (x := y) (y := endOf g.edge) (by rw [cg]; exact hy) (imageAt_ends_of_row hg).2 hyb g.end_eq
  -- the boundary at the pin and the values
  obtain ⟨F₁', hF₁'⟩ := exists_isBoundary (a := b') (e := e) hW hu hue hy hyb
  have hF₁ : IsBoundary W u κ₀ (endOf f.edge) F₁.edge := cf ▸ hVf.isBoundary.2
  obtain ⟨VQ, hVQ⟩ := exists_isRowValue (R := Q) (Fa := F₁) (Fb := F₁') hW hu hQ
    (by rw [hcut, hQs]; exact hF₁) (by rw [hcut, hQt]; exact hF₁')
  obtain ⟨Vf', hVf'⟩ := exists_isRowValue (R := f') (Fa := Fa) (Fb := F₁') hW hu hf'
    (by rw [hf's]; exact hVf.isBoundary.1) (by rw [cf, hf't]; exact hF₁')
  obtain ⟨Vg', hVg'⟩ := exists_isRowValue (R := g') (Fa := F₁') (Fb := Fc) hW hu hg'
    (by rw [cg, hg's]; exact hF₁') (by rw [hg't]; exact hVg.isBoundary.2)
  have := hVQ.isIso_homMk_idle hW hu hQ
  obtain ⟨hi, Qi, ⟨η₁⟩, ⟨η₂⟩⟩ := BicatCoslice.exists_inverse_of_isIso_homMk
    (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨b', F₁'⟩) Q VQ
  -- the triangles of the rows cut again at their middle end
  have chain : ∀ (κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌) (i : Fin 3) (s : Fin 2) (v : Fin 2),
      δ i ≫ σ s = const ⦋1⦌ ⦋1⦌ v →
      cutsAt (δ i) (cutsAt (σ s) κ') = stillCut 1 (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ') :=
    fun κ' i s v h ↦ (cutsAt_cutsAt _ _ κ').trans ((congrArg (cutsAt · κ') (h.trans
      (SimplexCategory.const_comp ⦋1⦌ (const ⦋0⦌ ⦋1⦌ v) 0).symm)).trans
        (cutsAt_cutsAt _ _ κ').symm)
  have same : ∀ (κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌) (i : Fin 3) (s : Fin 2),
      δ i ≫ σ s = 𝟙 ⦋1⦌ → cutsAt (δ i) (cutsAt (σ s) κ') = κ' :=
    fun κ' i s h ↦ (cutsAt_cutsAt _ _ κ').trans ((congrArg (cutsAt · κ') h).trans (cutsAt_id κ'))
  have f₂ := same κf 2 1 (by decide)
  have f₁ := same κf 1 1 (by decide)
  have f₀ : cutsAt (δ (0 : Fin 3)) (cutsAt (σ (1 : Fin 2)) κf) = stillCut 1 κ₀ :=
    (chain κf 0 1 1 (by decide)).trans (congrArg (stillCut 1) cf)
  have g₂ : cutsAt (δ (2 : Fin 3)) (cutsAt (σ (0 : Fin 2)) κg) = stillCut 1 κ₀ :=
    (chain κg 2 0 0 (by decide)).trans (congrArg (stillCut 1) cg)
  have g₁ := same κg 1 0 (by decide)
  have g₀ := same κg 0 0 (by decide)
  obtain ⟨μ', hμ'⟩ := BicatCoslice.homMk_eq_iff.1 ((IsRowValue.homMk_comp_of_pins hW hu
    (cutsAt (σ (1 : Fin 2)) κf) (f := f) (g := Q) (l := f') (by rw [f₂]; exact hf)
    (by rw [f₀]; exact hQ) (by rw [f₁]; exact hf') hQs.symm hf's.symm (hQt.trans hf't.symm)
    (by rw [f₂]; exact hVf) (by rw [f₀]; exact hVQ) (by rw [f₁]; exact hVf')).trans
      (BicatCoslice.homMk_comp _ _ _ _))
  obtain ⟨μ, hμ⟩ := BicatCoslice.homMk_eq_iff.1 ((IsRowValue.homMk_comp_of_pins hW hu
    (cutsAt (σ (0 : Fin 2)) κg) (f := Q) (g := g') (l := g) (by rw [g₂]; exact hQ)
    (by rw [g₀]; exact hg') (by rw [g₁]; exact hg) (hQt.trans hg's.symm) (hQs.trans hfg) hg't
    (by rw [g₂]; exact hVQ) (by rw [g₀]; exact hVg') (by rw [g₁]; exact hVg)).trans
      (BicatCoslice.homMk_comp _ _ _ _))
  obtain ⟨θ, τ, h₁, h₂, h₃, h₄⟩ := exists_carriedMoves ⟨Qi, ⟨η₁.symm⟩, ⟨η₂⟩⟩ (@asIso _ _ _ _ VQ hi)
    μ μ' hμ' hμ
  exact ⟨f', g', F₁', Vf', Vg', θ, τ, hf', hg', hf's, hf't, hg's, hg't, hVf', hVg',
    h₁, h₂, h₃, h₄⟩

end Extension

end FusionFieldTheory

end
