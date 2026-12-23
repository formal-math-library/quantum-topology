/-
The selected cap of a circle cut in two halves.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedAdjunction
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedPairLoops

/-!
# The selected cap of a circle

Let a circle at the regular boundary of `Vec_G^ω` be cut in two halves `u`, `u'` as labels, as
those of a zigzag are, and let loops absorb translations of first degree `g⁻¹` in their images.
Then some cap closes the circle to the identity and sees the selected invertible endomorphism `j`,
which is the only one with non-zero transformations into `u ≫ u'` fixed by each loop separately.

* `FusionFieldTheory.Boundary.exists_selected_circle`: **the selected cap.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite
open FusionFieldTheory.Dualizable (HomTransfer)
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type} [Field k] [PerfectField k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] (R : Dualizable.TCReading k B₁)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (cQ : Composite (vectRegular E) P.evaluation Q)
  {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] {p : Fin 2 → B₂}
  (Φ : HomTransfer ![c, vectRegular E] p) {u : c ⟶ vectRegular E} {u' : vectRegular E ⟶ c}

/-- **The selected cap.** Let `u` and `u'` be the halves of a circle `φ`, `ε` whose classes along
a unit and a counit are those of a zigzag, let every cap whose composite with the circle has
non-zero value close it to the identity, and let loops composing as the elements of the group,
with different classes for different elements, act at images of the halves. Then the loops fix a
non-zero transformation out of an invertible `j` into `u ≫ u'`, some cap closes the circle and
has non-zero value at `j`, and every
endomorphism with non-zero transformations fixed by each loop separately is isomorphic to `j`, if
its non-zero transformations split and some cell into `c ≫ ev` has non-zero value at it and value
at most one at the circle. -/
theorem exists_selected_circle [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
    {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {i : X ≅ R.one (vectRegular E)}
    (hu : R.two u = φ ≫ i.hom)
    (hu' : R.two u' ▷ R.one P.evaluation ≫ adj'.counit = i.inv ▷ R.one P.evaluation ≫ ε)
    (hone : ∀ adj₁ : R.one c ⊣ R.one P.evaluation,
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from
            f.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _)
    {τ : FinBimodCat.regular (vect k) ⟶ Q}
    (ht : adj.unit ≫ R.two u ▷ R.one P.evaluation =
      (R.unit _).inv ≫ R.two τ ≫ (R.comp cQ).inv)
    [Simple (τ.toFunctor.obj (𝟙_ (vect k).carrier))]
    {L : Q ⟶ FinBimodCat.regular (vect k)}
    (hL : R.two u' ▷ R.one P.evaluation ≫ adj'.counit =
      (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom) (z : G)
    (hz : finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1)
    (hz' : ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0)
    {β : p 0 ⟶ p 1} {β' : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
    (eu : (Φ.equiv 0 1).functor.obj u ≅ β) (eu' : (Φ.equiv 1 0).functor.obj u' ≅ β')
    (hcomp : ∀ g g', Nonempty (t g ≫ t g' ≅ t (g * g'))) (hid : Nonempty (t 1 ≅ 𝟙 (p 1)))
    (hinj : ∀ g g', Nonempty (t g ≅ t g') → g = g')
    (a : ∀ g, β ≫ t g ⟶ β) (b : ∀ g, β' ⟶ t g ≫ β') [∀ g, IsIso (a g)] [∀ g, IsIso (b g)]
    (hmul : ∀ g g', (β ◁ b g ≫ (Bicategory.associator _ _ _).inv ≫ a g ▷ β') ≫
        (β ◁ b g' ≫ (Bicategory.associator _ _ _).inv ≫ a g' ▷ β') =
      β ◁ b (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ a (g * g') ▷ β') :
    ∃ A : G → (u ≫ u' ⟶ u ≫ u'),
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ b g ≫ (Bicategory.associator _ _ _).inv ≫ a g ▷ β') ≫
            β ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom) ∧
      ∃ (j j' : c ⟶ c) (σ : j ⟶ u ≫ u') (adj₁ : R.one c ⊣ R.one P.evaluation)
        (f₀ : regular (vect k) ⟶ regular (vect k)),
        Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ IsSplitMono σ ∧
        (∀ g, σ ≫ A g = σ) ∧
        adj₁.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _ ∧
        adj₁.unit ≫ R.two j ▷ R.one P.evaluation ≫ adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom ∧
        finrank k ((show FGModuleCat.{0} k from
          f₀.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0 ∧
        ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation),
          (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) →
          (∀ f₁ : regular (vect k) ⟶ regular (vect k),
            η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
                (R.unit (vect k)).inv ≫ R.two f₁ ≫ (R.unit (vect k)).hom →
              finrank k ((show FGModuleCat.{0} k from
                f₁.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≠ 0) →
          (∀ f₁ : regular (vect k) ⟶ regular (vect k),
            η ≫ φ ▷ R.one P.evaluation ≫ ε =
                (R.unit (vect k)).inv ≫ R.two f₁ ≫ (R.unit (vect k)).hom →
              finrank k ((show FGModuleCat.{0} k from
                f₁.toFunctor.obj (𝟙_ (FGModuleCat.{0} k)))) ≤ 1) →
          (∀ g, ∃ τ : l ⟶ u ≫ u', τ ≠ 0 ∧ τ ≫ A g = τ) → Nonempty (l ≅ j) := by
  obtain ⟨A, hA, -, j, j', σ, hj, hj', hσ, hfix, huniq⟩ := exists_selected_pair_loops P R cQ Φ hG hE
    hs hC adj adj' ht hL z hz hz' eu eu' hcomp hid hinj a b hmul
  obtain ⟨adj₁, f₀, hid, h₀, hne⟩ :=
    exists_selected_adjunction R P hE hs hC adj adj' hu hu' hone hj hj' hσ
  exact ⟨A, hA, j, j', σ, adj₁, f₀, hj, hj', hσ, isSplitMono_of_ne_zero R P hE hs hC adj hj hj' hσ,
    hfix, hid, h₀, hne, fun l η hsplit h₁ h₂ h =>
      nonempty_iso_of_fixed_separately R P hE hs hC adj adj' hu hu' hj hj' huniq hsplit h₁ h₂ h⟩

end FusionFieldTheory.Boundary
