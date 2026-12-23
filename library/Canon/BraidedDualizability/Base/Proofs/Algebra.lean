import Canon.Bridge.Proofs.PrTensor.Central
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.CompositeExistence
import Canon.Lemmas.PrTensor.CompositeUniqueness
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Middle

/-!
# A composite of central algebras is a composition in the other part of the library

For a composite of central algebras of `Canon.PrTensor`, the functor of pairs underlying its
balanced product is monoidal, and its balancing at the two units compares the two images of the
middle category. Together with the central isomorphism, taken at a unit in each variable, these
are the data of a composition of central algebras in the library under `Canon.Other`.

## Main definitions

* `BraidedDualizability.algComposition`: the composition given by a composite.

## Main results

* `BraidedDualizability.compositeMiddle_middleBalance`: the middle comparison gives back the
  balancing of the composite.
* `BraidedDualizability.exists_algComposite`: composable central algebras have a composite.
-/

open CategoryTheory Limits MonoidalCategory Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

universe u

namespace BraidedDualizability

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided

variable {k : Type u} [Field k] {A B E : PrTensor.BrTensCat k}

/-- The tensor product of a translated tensor category is additive. -/
local instance (C : PrTensor.CentralAlg A B) : MonoidalPreadditive (alg C).carrier :=
  (alg C).monoidalPreadditive

/-- The tensor product of a translated tensor category is linear. -/
local instance (C : PrTensor.CentralAlg A B) : MonoidalLinear k (alg C).carrier :=
  (alg C).monoidalLinear

/-- The restriction of a central functor to the second category is monoidal. -/
noncomputable local instance (C : PrTensor.CentralAlg A B) : (alg C).rightFunctor.Monoidal :=
  inferInstanceAs (C.right ⋙ Center.forget C.carrier).Monoidal

/-- The restriction of a central functor to the first category is monoidal. -/
noncomputable local instance (C : PrTensor.CentralAlg A B) : (alg C).leftFunctor.Monoidal :=
  inferInstanceAs (C.left ⋙ Center.forget C.carrier).Monoidal

/-- The right action through the central functor is the restricted one. -/
theorem rightAction_eq (C : PrTensor.CentralAlg A B) :
    C.rightAction = Canon.restrictRightAction (alg C).rightFunctor C.carrier := by
  unfold PrTensor.CentralAlg.rightAction Canon.restrictRightAction
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
  congr 2
  funext b b' m m' f g
  exact (tensorHom_def _ _).symm

/-- The left action through the central functor is the restricted one. -/
theorem leftAction_eq (C : PrTensor.CentralAlg A B) :
    C.leftAction = Canon.restrictLeftAction (alg C).leftFunctor C.carrier := by
  unfold PrTensor.CentralAlg.leftAction Canon.restrictLeftAction
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
  congr 2
  funext b b' m m' f g
  exact (tensorHom_def _ _).symm

/-- Being a balanced product depends on the actions only up to equality. -/
theorem isBalancedDeligneKellyProduct_congr {X M N P : Type (u+1)} [Category.{u} X]
    [MonoidalCategory X] [Category.{u} M] [Preadditive M] [Linear k M] [Category.{u} N]
    [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P] [Linear k P]
    {r r' : MonoidalRightAction X M} {l l' : MonoidalLeftAction X N} (hr : r = r') (hl : l = l')
    (B : letI := r; letI := l; Canon.BalancedFunctor k X M N P)
    (B' : letI := r'; letI := l'; Canon.BalancedFunctor k X M N P)
    (hf : (letI := r; letI := l; B.toFunctor) = (letI := r'; letI := l'; B'.toFunctor))
    (hb : HEq (letI := r; letI := l; B.balance) (letI := r'; letI := l'; B'.balance))
    (h : letI := r; letI := l; B.IsBalancedDeligneKellyProduct) :
    letI := r'; letI := l'; B'.IsBalancedDeligneKellyProduct := by
  subst hr hl
  cases B
  cases B'
  cases hf
  cases hb
  exact h

/-- Two conjugated squares in turn. -/
theorem conj_square {K : Type*} [Category K] {X X₀ Y Y₀ X' X₀' Y' Y₀' : K} {m : X ⟶ X₀}
    {n : X₀ ⟶ Y₀} {q : Y ≅ Y₀} {m' : X' ⟶ X₀'} {n' : X₀' ⟶ Y₀'} {q' : Y' ≅ Y₀'} {W : Y ⟶ Y'}
    {W' : Y₀ ⟶ Y₀'} {Z : X ⟶ X'} {Z' : X₀ ⟶ X₀'} (hW : W ≫ q'.hom = q.hom ≫ W')
    (hZ : Z ≫ m' = m ≫ Z') (h : Z' ≫ n' = n ≫ W') :
    (m ≫ n ≫ q.inv) ≫ W = Z ≫ m' ≫ n' ≫ q'.inv := by
  rw [reassoc_of% hZ, reassoc_of% h, ← cancel_mono q'.hom]
  simp [hW]

/-- Three exchanges and a pentagon in a chain of six morphisms. -/
theorem word_comp_aux {K : Type*} [Category K] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₂ y₃ z₁ z₂ : K}
    {u : x₀ ⟶ x₁} {β' : x₁ ⟶ x₂} {g : x₂ ⟶ x₃} {f' : x₃ ⟶ x₄} {β : x₄ ⟶ x₅} {g' : x₅ ⟶ x₆}
    {f'' : x₂ ⟶ y₂} {g'' : y₂ ⟶ x₄} {f₁ : x₁ ⟶ y₃} {β₁ : y₃ ⟶ y₂} {β₂ : y₂ ⟶ z₂}
    {g₁ : z₂ ⟶ x₅} {m : y₃ ⟶ z₁} {n : z₁ ⟶ z₂}
    (e₄ : g ≫ f' = f'' ≫ g'') (e₁ : β' ≫ f'' = f₁ ≫ β₁) (e₂ : g'' ≫ β = β₂ ≫ g₁)
    (e₃ : β₁ ≫ β₂ = m ≫ n) :
    (u ≫ β' ≫ g) ≫ f' ≫ β ≫ g' = u ≫ f₁ ≫ m ≫ n ≫ g₁ ≫ g' := by
  simp only [Category.assoc]
  rw [reassoc_of% e₄, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃]

/-- Two squares under a tensor product of morphisms. -/
theorem middle_tensor_aux {K : Type*} [Category K] {x y z x₀ y₀ z₀ v w v' w' : K} {a : x ⟶ y}
    {b : y ⟶ z} {m₁ : x ⟶ x₀} {m₂ : y ⟶ y₀} {m₃ : z ⟶ z₀} {a₀ : x₀ ⟶ y₀} {b₀ : y₀ ⟶ z₀}
    {p : x₀ ⟶ v} {q : v ⟶ v'} {t : v' ⟶ w'} {r : z₀ ⟶ w} {r' : w ⟶ w'} (ha : a ≫ m₂ = m₁ ≫ a₀)
    (hb : b ≫ m₃ = m₂ ≫ b₀) (h : p ≫ q ≫ t = a₀ ≫ b₀ ≫ r ≫ r') :
    m₁ ≫ p ≫ q ≫ t = a ≫ b ≫ m₃ ≫ r ≫ r' := by
  rw [reassoc_of% hb, reassoc_of% ha, h]

/-- A unitor conjugated by mutually inverse unit constraints cancels. -/
theorem unit_cancel {K : Type*} [Category K] [MonoidalCategory K] {e d Y : K} {h : e ⟶ 𝟙_ K}
    {h' : 𝟙_ K ⟶ e} (hh : h ≫ h' = 𝟙 e) (g : e ⊗ d ⟶ Y) :
    (h ▷ d ≫ (λ_ d).hom) ≫ (λ_ d).inv ≫ h' ▷ d ≫ g = g := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hh, id_whiskerRight,
    Category.id_comp]

/-- A unit constraint, moved past the unitors and cancelled. -/
theorem unit_fst {K : Type*} [Category K] [MonoidalCategory K] {e : K} {h : e ⟶ 𝟙_ K}
    {h' : 𝟙_ K ⟶ e} (hh : h' ≫ h = 𝟙 _) :
    𝟙 (𝟙_ K) ≫ (𝟙 _ ≫ h') ≫ (λ_ e).inv ≫ 𝟙_ K ◁ h ≫ (ρ_ (𝟙_ K)).hom = 𝟙 _ ≫ 𝟙 _ := by
  simp [← unitors_equal, hh]

/-- A unit constraint, moved past the unitors. -/
theorem unit_snd {K : Type*} [Category K] [MonoidalCategory K] {e : K} (h : 𝟙_ K ⟶ e) :
    𝟙 (𝟙_ K) ≫ 𝟙 _ ≫ (λ_ (𝟙_ K)).inv ≫ h ▷ 𝟙_ K ≫ (ρ_ e).hom = 𝟙 _ ≫ 𝟙 _ ≫ h := by
  simp [unitors_inv_equal]

section Incl

variable {K L : Type*} [Category K] [MonoidalCategory K] [Category L] [MonoidalCategory L]

/-- The first component of a tensor constraint under the inclusion of the first factor. -/
theorem inclLeft_μ_fst {x y z : K} (m : x ⊗ y ⟶ z) :
    (μ (Canon.inclLeft K L) x y ≫ (Canon.inclLeft K L).map m).1 = m := by
  rw [prod_comp_fst, Functor.prod'_μ_fst]
  exact Category.id_comp m

/-- The second component of a tensor constraint under the inclusion of the first factor. -/
theorem inclLeft_μ_snd {x y z : K} (m : x ⊗ y ⟶ z) :
    (μ (Canon.inclLeft K L) x y ≫ (Canon.inclLeft K L).map m).2 = (λ_ (𝟙_ L)).hom := by
  rw [prod_comp_snd, Functor.prod'_μ_snd]
  exact Category.comp_id _

/-- The first component of a tensor constraint under the inclusion of the second factor. -/
theorem inclRight_μ_fst {x y z : L} (m : x ⊗ y ⟶ z) :
    (μ (Canon.inclRight K L) x y ≫ (Canon.inclRight K L).map m).1 = (λ_ (𝟙_ K)).hom := by
  rw [prod_comp_fst, Functor.prod'_μ_fst]
  exact Category.comp_id _

/-- The second component of a tensor constraint under the inclusion of the second factor. -/
theorem inclRight_μ_snd {x y z : L} (m : x ⊗ y ⟶ z) :
    (μ (Canon.inclRight K L) x y ≫ (Canon.inclRight K L).map m).2 = m := by
  rw [prod_comp_snd, Functor.prod'_μ_snd]
  exact Category.id_comp m

/-- The first component of a decomposition under the inclusion of the first factor. -/
theorem inclLeft_δ_fst (x y : K) : (δ (Canon.inclLeft K L) x y).1 = 𝟙 (x ⊗ y) := by
  rw [Functor.prod'_δ_fst]
  rfl

/-- The second component of a decomposition under the inclusion of the first factor. -/
theorem inclLeft_δ_snd (x y : K) : (δ (Canon.inclLeft K L) x y).2 = (λ_ (𝟙_ L)).inv := by
  rw [Functor.prod'_δ_snd]
  rfl

end Incl

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CentralAlg.Composite.monoidal

open PrTensor.CentralAlg (balancingHom)

/-- Two composable central algebras have a composite. -/
theorem exists_algComposite (C : PrTensor.CentralAlg A B) (D : PrTensor.CentralAlg B E) :
    ∃ T : PrTensor.CentralAlg A E, Nonempty (PrTensor.CentralAlg.Composite C D T) := by
  have := B.isPrTensor.locallyPresentable
  have := B.isPrTensor.preservesColimits_tensorLeft
  have := B.isPrTensor.preservesColimits_tensorRight
  have := C.toTensCat.isPrTensor.locallyPresentable
  have := D.toTensCat.isPrTensor.locallyPresentable
  have hl := PrTensorLemmas.leftAction_isCocontinuousBilinear D
  have hr := PrTensor.CentralAlg.rightAction_isCocontinuousBilinear C
  have := fun a => (hr.1 a).2.2
  have := fun c => (hr.2 c).2.2
  have := fun a => (hl.1 a).2.2
  have := fun d => (hl.2 d).2.2
  obtain ⟨U⟩ := exists_relativeDeligneKellyProduct (k := k) (A := B.carrier) (M := C.carrier)
    (N := D.carrier)
  obtain ⟨T, -, hT⟩ := PrTensor.CentralAlg.exists_composite U
  exact ⟨T, hT⟩

variable {C : PrTensor.CentralAlg A B} {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- The functor of pairs presenting the underlying category of a composite. -/
noncomputable abbrev compositeProj : C.carrier × D.carrier ⥤ T.carrier :=
  Functor.uncurry.obj c.balanced.functor

/-- A balancing between two morphisms: the word of the projection at an object of the middle
category. -/
noncomputable abbrev balancingWord {X z : C.carrier} {d Y : D.carrier} (b : B.carrier)
    (f : X ⟶ z ⊗ (C.right.obj b).1) (g : (D.left.obj b).1 ⊗ d ⟶ Y) :
    (compositeProj c).obj (X, d) ⟶
      (compositeProj c).obj (z, Y) :=
  Transport.word (compositeProj c) (balancingHom c.balanced b) f g

/-- Equal morphisms give equal words. -/
theorem balancingWord_congr {X z : C.carrier} {d Y : D.carrier} {b : B.carrier}
    {f f' : X ⟶ z ⊗ (C.right.obj b).1} {g g' : (D.left.obj b).1 ⊗ d ⟶ Y}
    (hf : f = f') (hg : g = g') : balancingWord c b f g = balancingWord c b f' g' := by
  rw [hf, hg]

/-- A morphism of pairs before a word is absorbed by it. -/
theorem map_comp_balancingWord {X X' z : C.carrier} {d d' Y : D.carrier} {b : B.carrier}
    (f : X' ⟶ z ⊗ (C.right.obj b).1) (g : (D.left.obj b).1 ⊗ d' ⟶ Y)
    (h : (X, d) ⟶ (X', d')) :
    (compositeProj c).map h ≫ balancingWord c b f g =
      balancingWord c b (h.1 ≫ f) ((D.left.obj b).1 ◁ h.2 ≫ g) :=
  Transport.map_comp_word _ _ (PrTensor.CentralAlg.map_comp_balancingHom c.balanced b) f g h.1 h.2

/-- A morphism of pairs after a word is absorbed by it. -/
theorem balancingWord_comp_map {X z z' : C.carrier} {d Y Y' : D.carrier} {b : B.carrier}
    (f : X ⟶ z ⊗ (C.right.obj b).1) (g : (D.left.obj b).1 ⊗ d ⟶ Y)
    (h : (z, Y) ⟶ (z', Y')) :
    balancingWord c b f g ≫ (compositeProj c).map h =
      balancingWord c b (f ≫ h.1 ▷ (C.right.obj b).1) (g ≫ h.2) :=
  Transport.word_comp_map _ _ (PrTensor.CentralAlg.map_comp_balancingHom c.balanced b) f g h.1 h.2

/-- A word tensored on the right with an object is a word, by the law of
the balancing. -/
theorem balancingWord_whiskerRight {X z : C.carrier} {d Y : D.carrier} {b : B.carrier}
    (f : X ⟶ z ⊗ (C.right.obj b).1) (g : (D.left.obj b).1 ⊗ d ⟶ Y) (W : C.carrier × D.carrier) :
    balancingWord c b f g ▷ (compositeProj c).obj W ≫ μ (compositeProj c) (z, Y) W =
      μ (compositeProj c) (X, d) W ≫ balancingWord c b
        (f ▷ W.1 ≫ (α_ z (C.right.obj b).1 W.1).hom ≫ z ◁ ((C.right.obj b).2.β W.1).hom ≫
          (α_ z W.1 (C.right.obj b).1).inv)
        ((α_ (D.left.obj b).1 d W.2).inv ≫ g ▷ W.2) := by
  simp only [balancingWord, Transport.word, comp_whiskerRight, Category.assoc]
  rw [μ_natural_left]
  erw [reassoc_of% (c.balancing_whiskerRight b z d W), μ_natural_left_assoc]
  congr 1
  refine ((congrArg ((compositeProj c).map _ ≫ ·) (balancingWord_comp_map c _ _ _))).trans
    ((map_comp_balancingWord c _ _ _).trans (balancingWord_congr c ?_ ?_)) <;> simp

/-- A word tensored on the left with an object is a word, by the law of
the balancing. -/
theorem balancingWord_whiskerLeft {X z : C.carrier} {d Y : D.carrier} {b : B.carrier}
    (f : X ⟶ z ⊗ (C.right.obj b).1) (g : (D.left.obj b).1 ⊗ d ⟶ Y) (W : C.carrier × D.carrier) :
    (compositeProj c).obj W ◁ balancingWord c b f g ≫ μ (compositeProj c) W (z, Y) =
      μ (compositeProj c) W (X, d) ≫ balancingWord c b
        (W.1 ◁ f ≫ (α_ W.1 z (C.right.obj b).1).inv)
        (((α_ (D.left.obj b).1 W.2 d).inv ≫ ((D.left.obj b).2.β W.2).hom ▷ d ≫
          (α_ W.2 (D.left.obj b).1 d).hom) ≫ W.2 ◁ g) := by
  simp only [balancingWord, Transport.word, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [μ_natural_right]
  erw [reassoc_of% (c.whiskerLeft_balancing W b z d), μ_natural_right_assoc]
  congr 1
  refine ((congrArg ((compositeProj c).map _ ≫ ·) (balancingWord_comp_map c _ _ _))).trans
    ((map_comp_balancingWord c _ _ _).trans (balancingWord_congr c ?_ ?_)) <;> simp

/-- A morphism of the middle category moves through a word. -/
theorem balancingWord_middle {X z : C.carrier} {d Y : D.carrier} {b b' : B.carrier}
    (f : X ⟶ z ⊗ (C.right.obj b).1) (h : b ⟶ b') (g : (D.left.obj b').1 ⊗ d ⟶ Y) :
    balancingWord c b' (f ≫ z ◁ (C.right.map h).f) g =
      balancingWord c b f ((D.left.map h).f ▷ d ≫ g) :=
  (PrTensor.CentralAlg.word_balancingHom _ _ _ _).trans
    ((PrTensor.CentralAlg.map_comp_balancing_hom_comp_map c.balanced f h d g).trans
      (PrTensor.CentralAlg.word_balancingHom _ _ _ _).symm)

/-- Two words in turn are a word at the tensor product. -/
theorem balancingWord_comp {X z z' : C.carrier} {d Y Y' : D.carrier} {b b' : B.carrier}
    (f : X ⟶ z ⊗ (C.right.obj b').1) (g : (D.left.obj b').1 ⊗ d ⟶ Y)
    (f' : z ⟶ z' ⊗ (C.right.obj b).1) (g' : (D.left.obj b).1 ⊗ Y ⟶ Y') :
    balancingWord c b' f g ≫ balancingWord c b f' g' =
      balancingWord c (b ⊗ b')
        (f ≫ f' ▷ (C.right.obj b').1 ≫ (α_ z' (C.right.obj b).1 (C.right.obj b').1).hom ≫
          z' ◁ (μ C.right b b').f)
        ((δ D.left b b').f ▷ d ≫ (α_ (D.left.obj b).1 (D.left.obj b').1 d).hom ≫
          (D.left.obj b).1 ◁ g ≫ g') := by
  have e₁ := PrTensor.CentralAlg.balancing_hom_comp_map c.balanced f' b' d
  have e₂ := PrTensor.CentralAlg.balancing_hom_comp_map' c.balanced z' b g
  have e₃ := PrTensor.CentralAlg.balancing_hom_comp_balancing_hom c.balanced z' b b' d
  have e₄ := (c.balanced.functor.map f').naturality g
  simp only [balancingWord, PrTensor.CentralAlg.word_balancingHom]
  refine Eq.trans (word_comp_aux e₄ e₁ e₂ e₃) ?_
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  repeat' first | rfl | erw [Category.assoc] | erw [← Functor.map_comp]

/-- A word at the unit is a morphism of pairs. -/
theorem balancingWord_unit {X z : C.carrier} {d Y : D.carrier}
    (f : X ⟶ z ⊗ (C.right.obj (𝟙_ B.carrier)).1) (g : (D.left.obj (𝟙_ B.carrier)).1 ⊗ d ⟶ Y) :
    balancingWord c (𝟙_ B.carrier) f g =
      (c.balanced.functor.map (f ≫ z ◁ (η C.right).f ≫ (ρ_ z).hom)).app d ≫
        (c.balanced.functor.obj z).map ((λ_ d).inv ≫ (ε D.left).f ▷ d ≫ g) := by
  have h := c.balanced.triangle z d
  rw [PrTensor.CentralAlg.rightAction_actionUnitIso_hom,
    PrTensor.CentralAlg.leftAction_actionUnitIso_hom] at h
  have hi : ((η D.left).f ▷ d ≫ (λ_ d).hom) ≫ (λ_ d).inv ≫ (ε D.left).f ▷ d ≫ g = g :=
    unit_cancel (congrArg Center.Hom.f (Functor.Monoidal.η_ε D.left)) g
  refine (PrTensor.CentralAlg.word_balancingHom _ _ _ _).trans ?_
  rw [Functor.map_comp _ f, NatTrans.comp_app, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) h)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Functor.map_comp _ _ _)
  congr 1
  exact hi.symm

/-- The components of `compositeMiddle`: the balancing at the two units. -/
noncomputable def compositeMiddleApp (b : B.carrier) :
    (compositeProj c).obj ((Canon.inclLeft C.carrier D.carrier).obj ((alg C).rightFunctor.obj b)) ≅
      (compositeProj c).obj
         ((Canon.inclRight C.carrier D.carrier).obj ((alg D).leftFunctor.obj b)) :=
  (compositeProj c).mapIso (Iso.prod (λ_ _).symm (Iso.refl _)) ≪≫
    c.balanced.balancing (𝟙_ _) b (𝟙_ _) ≪≫
    (compositeProj c).mapIso (Iso.prod (Iso.refl _) (ρ_ _))

/-- The two images of the middle category in a composite are compared by the balancing at
the units. -/
noncomputable def compositeMiddle :
    (alg C).rightFunctor ⋙ Canon.inclLeft C.carrier D.carrier ⋙ (compositeProj c) ≅
      (alg D).leftFunctor ⋙ Canon.inclRight C.carrier D.carrier ⋙ (compositeProj c) :=
  NatIso.ofComponents (compositeMiddleApp c) fun {b b'} h => by
    change (compositeProj c).map ((C.right.map h).f ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ balancingWord c b' _ _ =
      balancingWord c b _ _ ≫ (compositeProj c).map (𝟙 (𝟙_ C.carrier) ×ₘ (D.left.map h).f)
    refine ((map_comp_balancingWord c _ _ _).trans (Eq.trans ?_ (balancingWord_middle c
      (λ_ (C.right.obj b).1).inv h (ρ_ (D.left.obj b').1).hom))).trans
      (Eq.trans ?_ (balancingWord_comp_map c _ _ _).symm)
    · refine balancingWord_congr c ?_ ?_
      · exact leftUnitor_inv_naturality _
      · simp
        exact Category.id_comp _
    · refine balancingWord_congr c ?_ ?_
      · simp
      · exact rightUnitor_naturality _

/-- The middle comparison commutes with the crossings of pairs. -/
theorem compositeMiddle_crossing (b : B.carrier) (p : C.carrier × D.carrier) :
    Canon.pairCrossing (compositeProj c) ((alg C).central.right.obj b) (𝟙_ _) p ≫
        (compositeProj c).obj p ◁ (compositeMiddle c).hom.app b =
      (compositeMiddle c).hom.app b ▷ (compositeProj c).obj p ≫
        Canon.pairCrossing (compositeProj c) (𝟙_ _) ((alg D).central.left.obj b) p := by
  change (μ (compositeProj c) ((C.right.obj b).1, 𝟙_ D.carrier) p ≫
      (compositeProj c).map (((C.right.obj b).2.β p.1).hom ×ₘ ((λ_ p.2).hom ≫ (ρ_ p.2).inv)) ≫
        δ (compositeProj c) p ((C.right.obj b).1, 𝟙_ D.carrier)) ≫
      (compositeProj c).obj p ◁ balancingWord c b (λ_ (C.right.obj b).1).inv
          (ρ_ (D.left.obj b).1).hom =
    balancingWord c b (λ_ (C.right.obj b).1).inv (ρ_ (D.left.obj b).1).hom ▷
        (compositeProj c).obj p ≫
      μ (compositeProj c) (𝟙_ C.carrier, (D.left.obj b).1) p ≫
        (compositeProj c).map (((λ_ p.1).hom ≫ (ρ_ p.1).inv) ×ₘ ((D.left.obj b).2.β p.2).hom) ≫
          δ (compositeProj c) p (𝟙_ C.carrier, (D.left.obj b).1)
  refine conj_square (q := Functor.Monoidal.μIso (compositeProj c)
      p ((C.right.obj b).1, 𝟙_ D.carrier))
    (q' := Functor.Monoidal.μIso (compositeProj c) p (𝟙_ C.carrier, (D.left.obj b).1))
    (balancingWord_whiskerLeft c _ _ p) (balancingWord_whiskerRight c _ _ p) ?_
  refine (balancingWord_comp_map c _ _ _).trans (Eq.trans ?_ (map_comp_balancingWord c _ _ _).symm)
  refine balancingWord_congr c ?_ ?_
  · simp
  · simp

/-- The middle comparison is monoidal. -/
theorem compositeMiddle_isMonoidal : NatTrans.IsMonoidal (compositeMiddle c).hom where
  unit := by
    change ((ε (compositeProj c) ≫ (compositeProj c).map (ε (Canon.inclLeft C.carrier D.carrier))) ≫
        (compositeProj c).map ((Canon.inclLeft C.carrier D.carrier).map (ε (alg C).rightFunctor))) ≫
          balancingWord c (𝟙_ B.carrier) (λ_ (C.right.obj (𝟙_ B.carrier)).1).inv
            (ρ_ (D.left.obj (𝟙_ B.carrier)).1).hom =
      (ε (compositeProj c) ≫ (compositeProj c).map (ε (Canon.inclRight C.carrier D.carrier))) ≫
        (compositeProj c).map ((Canon.inclRight C.carrier D.carrier).map (ε (alg D).leftFunctor))
    refine (congrArg (_ ≫ ·) (balancingWord_unit c _ _)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans (congrArg (fun t => ε (compositeProj c) ≫ t) ?_)
    refine Eq.trans (congrArg (fun t => (compositeProj c).map
        (ε (Canon.inclLeft C.carrier D.carrier)) ≫ t)
      ((compositeProj c).map_comp _ (Prod.mkHom _ _)).symm) ?_
    refine ((compositeProj c).map_comp _ _).symm.trans
      (Eq.trans (congrArg (compositeProj c).map (Prod.ext ?_ ?_)) ((compositeProj c).map_comp _ _))
    · simp only [prod_comp_fst, Functor.prod'_ε_fst]
      change _ = (ε (Canon.inclRight C.carrier D.carrier)).1 ≫ 𝟙 (𝟙_ C.carrier)
      rw [Functor.prod'_ε_fst]
      change 𝟙 (𝟙_ C.carrier) ≫ (𝟙 (𝟙_ C.carrier) ≫ (ε C.right).f) ≫ (λ_ _).inv ≫
        𝟙_ C.carrier ◁ (η C.right).f ≫ (ρ_ (𝟙_ C.carrier)).hom =
          𝟙 (𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier)
      exact unit_fst (congrArg Center.Hom.f (Functor.Monoidal.ε_η C.right))
    · simp only [prod_comp_snd, Functor.prod'_ε_snd]
      change _ = (ε (Canon.inclRight C.carrier D.carrier)).2 ≫ (𝟙 (𝟙_ D.carrier) ≫ (ε D.left).f)
      rw [Functor.prod'_ε_snd]
      change 𝟙 (𝟙_ D.carrier) ≫ 𝟙 (𝟙_ D.carrier) ≫ (λ_ (𝟙_ D.carrier)).inv ≫
        (ε D.left).f ▷ 𝟙_ D.carrier ≫ (ρ_ _).hom =
          𝟙 (𝟙_ D.carrier) ≫ 𝟙 (𝟙_ D.carrier) ≫ (ε D.left).f
      exact unit_snd _

  tensor b b' := by
    have h₁ := balancingWord_whiskerLeft c (λ_ (C.right.obj b').1).inv
      (ρ_ (D.left.obj b').1).hom ((C.right.obj b).1, 𝟙_ D.carrier)
    have h₂ := balancingWord_whiskerRight c (λ_ (C.right.obj b).1).inv
      (ρ_ (D.left.obj b).1).hom (𝟙_ C.carrier, (D.left.obj b').1)
    change ((μ (compositeProj c) ((C.right.obj b).1, 𝟙_ D.carrier)
          ((C.right.obj b').1, 𝟙_ D.carrier) ≫
          (compositeProj c).map (μ (Canon.inclLeft C.carrier D.carrier) _ _)) ≫
        (compositeProj c).map ((Canon.inclLeft C.carrier D.carrier).map
            (μ (alg C).rightFunctor b b'))) ≫
          balancingWord c (b ⊗ b') (λ_ (C.right.obj (b ⊗ b')).1).inv
            (ρ_ (D.left.obj (b ⊗ b')).1).hom =
      (balancingWord c b (λ_ (C.right.obj b).1).inv (ρ_ (D.left.obj b).1).hom ⊗ₘ
        balancingWord c b' (λ_ (C.right.obj b').1).inv (ρ_ (D.left.obj b').1).hom) ≫
        (μ (compositeProj c) (𝟙_ C.carrier, (D.left.obj b).1) (𝟙_ C.carrier, (D.left.obj b').1) ≫
          (compositeProj c).map (μ (Canon.inclRight C.carrier D.carrier) _ _)) ≫
        (compositeProj c).map ((Canon.inclRight C.carrier D.carrier).map
            (μ (alg D).leftFunctor b b'))
    simp only [tensorHom_def', Category.assoc]
    refine middle_tensor_aux h₁ h₂ ?_
    erw [← Functor.map_comp, ← Functor.map_comp_assoc]
    refine Eq.trans (map_comp_balancingWord c _ _ _) (Eq.trans ?_
      ((congrArg (fun t => t ≫ _) (balancingWord_comp c _ _ _ _)).trans
        (balancingWord_comp_map c _ _ _)).symm |>.trans (Category.assoc _ _ _))
    refine balancingWord_congr c ?_ ?_
    · erw [inclLeft_μ_fst, inclRight_μ_fst]
      refine (congrArg (· ≫ _) (Category.id_comp (μ C.right b b').f)).trans ?_
      exact (Canon.crossBack_middle (C.right.obj b).2 (μ C.right b b').f).symm
    · erw [inclLeft_μ_snd, inclRight_μ_snd]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp (μ D.left b b').f)).symm
      refine (Canon.crossOver_middle (D.left.obj b').2
        ((Center.forget D.carrier).mapIso (Functor.Monoidal.μIso D.left b b')).symm).symm.trans ?_
      exact congrArg (· ≫ _) (Category.assoc _ _ _)

/-- The middle comparison induces the balancing of the composite. -/
theorem compositeMiddle_middleBalance (z : C.carrier) (b : B.carrier) (d : D.carrier) :
    (Canon.middleBalance (compositeMiddle c) z b d).hom = (c.balanced.balancing z b d).hom := by
  change ((compositeProj c).map ((ρ_ (z ⊗ (C.right.obj b).1)).inv ×ₘ (λ_ d).inv) ≫
        δ (compositeProj c) (z ⊗ (C.right.obj b).1, 𝟙_ D.carrier) (𝟙_ C.carrier, d)) ≫
      (((compositeProj c).map (δ (Canon.inclLeft C.carrier D.carrier) z (C.right.obj b).1) ≫
          δ (compositeProj c) (z, 𝟙_ D.carrier) ((C.right.obj b).1, 𝟙_ D.carrier)) ▷
            (compositeProj c).obj (𝟙_ C.carrier, d) ≫ (α_ _ _ _).hom ≫
        (compositeProj c).obj (z, 𝟙_ D.carrier) ◁ (balancingWord c b (λ_ (C.right.obj b).1).inv
            (ρ_ (D.left.obj b).1).hom ▷ (compositeProj c).obj (𝟙_ C.carrier, d) ≫
          μ (compositeProj c) (𝟙_ C.carrier, (D.left.obj b).1) (𝟙_ C.carrier, d) ≫
            (compositeProj c).map (μ (Canon.inclRight C.carrier D.carrier) (D.left.obj b).1 d))) ≫
      μ (compositeProj c) (z, 𝟙_ D.carrier) (𝟙_ C.carrier, (D.left.obj b).1 ⊗ d) ≫
        (compositeProj c).map ((ρ_ z).hom ×ₘ (λ_ ((D.left.obj b).1 ⊗ d)).hom) = _
  refine (Canon.map_split_chain (compositeProj c) (x₀ := (z ⊗ (C.right.obj b).1, d))
    (v' := (z ⊗ (C.right.obj b).1, 𝟙_ D.carrier)) (x := (z, 𝟙_ D.carrier))
    (z := (𝟙_ C.carrier, d)) (w := (𝟙_ C.carrier, (D.left.obj b).1 ⊗ d))
    (w₀ := (z, (D.left.obj b).1 ⊗ d))
    (p := μ (Canon.inclRight C.carrier D.carrier) (D.left.obj b).1 d)
    ((ρ_ (z ⊗ (C.right.obj b).1)).inv ×ₘ (λ_ d).inv)
    (δ (Canon.inclLeft C.carrier D.carrier) z (C.right.obj b).1)
    ((ρ_ z).hom ×ₘ (λ_ ((D.left.obj b).1 ⊗ d)).hom)
    (balancingWord_whiskerRight c _ _ (𝟙_ C.carrier, d))
    ((congrArg (fun t => (compositeProj c).obj (z, 𝟙_ D.carrier) ◁ t ≫ _)
        (balancingWord_comp_map c _ _ _)).trans
      (balancingWord_whiskerLeft c _ _ _))).trans ?_
  refine Eq.trans ?_ (Transport.word_id (compositeProj c) (balancingHom c.balanced b) z d)
  refine (congrArg (_ ≫ ·) (balancingWord_comp_map c _ _ _)).trans
    ((map_comp_balancingWord c _ _ _).trans (balancingWord_congr c ?_ ?_))
  · simp only [prod_comp_fst, Functor.prod'_μ_fst]
    change ((ρ_ _).inv ≫ (δ (Canon.inclLeft C.carrier D.carrier) z _).1 ▷ 𝟙_ C.carrier ≫
        (α_ z (C.right.obj b).1 (𝟙_ C.carrier)).hom) ≫
      (z ◁ (((λ_ (C.right.obj b).1).inv ▷ 𝟙_ C.carrier ≫
          (α_ (𝟙_ C.carrier) (C.right.obj b).1 (𝟙_ C.carrier)).hom ≫
            𝟙_ C.carrier ◁ ((C.right.obj b).2.β (𝟙_ C.carrier)).hom ≫
              (α_ (𝟙_ C.carrier) (𝟙_ C.carrier) (C.right.obj b).1).inv) ≫
            (λ_ (𝟙_ C.carrier)).hom ▷ (C.right.obj b).1) ≫
          (α_ z (𝟙_ C.carrier) (C.right.obj b).1).inv) ≫
        (ρ_ z).hom ▷ (C.right.obj b).1 = _
    rw [inclLeft_δ_fst, Canon.DrinfeldCenter.halfBraiding_unit]
    monoidal
  · simp only [prod_comp_snd, Functor.prod'_μ_snd]
    change (D.left.obj b).1 ◁ ((λ_ d).inv ≫
        (δ (Canon.inclLeft C.carrier D.carrier) z (C.right.obj b).1).2 ▷ d ≫
          (α_ (𝟙_ D.carrier) (𝟙_ D.carrier) d).hom) ≫
      (((α_ (D.left.obj b).1 (𝟙_ D.carrier) (𝟙_ D.carrier ⊗ d)).inv ≫
          ((D.left.obj b).2.β (𝟙_ D.carrier)).hom ▷ (𝟙_ D.carrier ⊗ d) ≫
            (α_ (𝟙_ D.carrier) (D.left.obj b).1 (𝟙_ D.carrier ⊗ d)).hom) ≫
          𝟙_ D.carrier ◁ (((α_ (D.left.obj b).1 (𝟙_ D.carrier) d).inv ≫
            (ρ_ (D.left.obj b).1).hom ▷ d) ≫ 𝟙 _)) ≫ (λ_ ((D.left.obj b).1 ⊗ d)).hom = _
    rw [inclLeft_δ_snd, Canon.DrinfeldCenter.halfBraiding_unit]
    monoidal

/-- The projection of a composite is cocontinuous and linear in each variable. -/
theorem compositeProj_bilinear :
    Canon.IsCocontinuousBilinear k (Functor.curry.obj (compositeProj c)) :=
  (isCocontinuousBilinear_iff.1 c.isRelativeDeligneKellyProduct.isCocontinuousBilinear).of_iso
    (Functor.currying.unitIso.app c.balanced.functor)

/-- The projection, balanced by the middle comparison, is a balanced product. -/
theorem compositeMiddle_universal :
    haveI := compositeMiddle_isMonoidal c
    letI := Canon.restrictRightAction (alg C).rightFunctor C.carrier
    letI := Canon.restrictLeftAction (alg D).leftFunctor D.carrier
    (Canon.middleBalancedFunctor (compositeMiddle c)
      (fun x => ((compositeProj_bilinear c).cocontinuousLinear_left x).isRightExactLinear)
      (fun x => ((compositeProj_bilinear c).cocontinuousLinear_right x).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct := by
  have := compositeMiddle_isMonoidal c
  refine isBalancedDeligneKellyProduct_congr (rightAction_eq C) (leftAction_eq D)
    c.balanced.toOther _ ?_ ?_
    ((isRelativeDeligneKellyProduct_iff c.balanced).1 c.isRelativeDeligneKellyProduct)
  · exact (Functor.curry_obj_uncurry_obj c.balanced.functor).symm
  · exact heq_of_eq (funext fun z => funext fun b => funext fun d =>
      Iso.ext (compositeMiddle_middleBalance c z b d).symm)

/-- A pair of a monoidal functor and one taken at the unit is the monoidal inclusion of the first
factor after it. -/
noncomputable def sectLInclIso {K L : Type (u + 1)} [Category.{u} K] [MonoidalCategory K]
    [Category.{u} L] [MonoidalCategory L] {X Y : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ K) (G : Y ⥤ L)
    [G.Monoidal] :
    Prod.sectL X (𝟙_ Y) ⋙ F.prod G ≅ F ⋙ Canon.inclLeft K L :=
  NatIso.ofComponents (fun x => Iso.prod (Iso.refl (F.obj x)) (Functor.Monoidal.εIso G).symm)
    fun _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (· ≫ η G) (G.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- A pair of a monoidal functor taken at the unit and another is the monoidal inclusion of the
second factor after it. -/
noncomputable def sectRInclIso {K L : Type (u + 1)} [Category.{u} K] [MonoidalCategory K]
    [Category.{u} L] [MonoidalCategory L] {X Y : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ K) (G : Y ⥤ L)
    [F.Monoidal] :
    Prod.sectR (𝟙_ X) Y ⋙ F.prod G ≅ G ⋙ Canon.inclRight K L :=
  NatIso.ofComponents (fun y => Iso.prod (Functor.Monoidal.εIso F).symm (Iso.refl (G.obj y)))
    fun _ => Prod.ext
      ((congrArg (· ≫ η F) (F.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison `sectLInclIso` is monoidal. -/
theorem sectLInclIso_isMonoidal {K L : Type (u + 1)} [Category.{u} K] [MonoidalCategory K]
    [Category.{u} L] [MonoidalCategory L] {X Y : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ K) (G : Y ⥤ L) [F.Monoidal]
    [G.Monoidal] :
    NatTrans.IsMonoidal (sectLInclIso F G).hom where
  unit := Prod.ext
    ((congrArg (fun t => (ε F ≫ t) ≫ 𝟙 _) (F.map_id _)).trans (by
      simp only [Category.comp_id]
      exact ((congrArg (· ≫ ε F) (Functor.prod'_ε_fst _ _)).trans (Category.id_comp _)).symm))
    ((congrArg (fun t => (ε G ≫ t) ≫ η G) (G.map_id _)).trans (by
      simp only [Category.comp_id, Functor.Monoidal.ε_η]
      exact ((congrArg (fun t : 𝟙_ L ⟶ 𝟙_ L => t ≫ 𝟙 _) (Functor.prod'_ε_snd _ _)).trans
        (Category.comp_id _)).symm))
  tensor a b := Prod.ext
    ((congrArg (fun t => (μ F a b ≫ t) ≫ 𝟙 _) (F.map_id _)).trans (by
      simp only [Category.comp_id]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (inclLeft_μ_fst (L := L) (μ F a b))).symm
      exact ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm))
    (((congrArg (· ≫ η G) rfl).trans (Category.assoc _ _ _)).trans (by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (inclLeft_μ_snd (L := L) (μ F a b))).symm
      exact PrTensorLemmas.μ_map_leftUnitor_η G))

/-- The comparison `sectRInclIso` is monoidal. -/
theorem sectRInclIso_isMonoidal {K L : Type (u + 1)} [Category.{u} K] [MonoidalCategory K]
    [Category.{u} L] [MonoidalCategory L] {X Y : Type (u + 1)} [Category.{u} X]
    [MonoidalCategory X] [Category.{u} Y] [MonoidalCategory Y] (F : X ⥤ K) (G : Y ⥤ L) [F.Monoidal]
    [G.Monoidal] :
    NatTrans.IsMonoidal (sectRInclIso F G).hom where
  unit := Prod.ext
    ((congrArg (fun t => (ε F ≫ t) ≫ η F) (F.map_id _)).trans (by
      simp only [Category.comp_id, Functor.Monoidal.ε_η]
      exact ((congrArg (fun t : 𝟙_ K ⟶ 𝟙_ K => t ≫ 𝟙 _) (Functor.prod'_ε_fst _ _)).trans
        (Category.comp_id _)).symm))
    ((congrArg (fun t => (ε G ≫ t) ≫ 𝟙 _) (G.map_id _)).trans (by
      simp only [Category.comp_id]
      exact ((congrArg (· ≫ ε G) (Functor.prod'_ε_snd _ _)).trans (Category.id_comp _)).symm))
  tensor a b := Prod.ext
    (((congrArg (· ≫ η F) rfl).trans (Category.assoc _ _ _)).trans (by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (inclRight_μ_fst (K := K) (μ G a b))).symm
      exact PrTensorLemmas.μ_map_leftUnitor_η F))
    ((congrArg (fun t => (μ G a b ≫ t) ≫ 𝟙 _) (G.map_id _)).trans (by
      simp only [Category.comp_id]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (inclRight_μ_snd (K := K) (μ G a b))).symm
      exact ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm))

/-- The central functor of a composite on the first category is that of the first algebra. -/
noncomputable def compositeLeftIso :
    (alg T).leftFunctor ≅ (alg C).leftFunctor ⋙
      Canon.inclLeft C.carrier D.carrier ⋙ (compositeProj c) :=
  Functor.associator (Prod.sectL A.carrier (𝟙_ E.bop.carrier)) T.functor
      (Center.forget T.carrier) ≪≫
    Functor.isoWhiskerLeft (Prod.sectL A.carrier (𝟙_ E.bop.carrier)) c.centralIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (sectLInclIso (C.left ⋙ Center.forget C.carrier) (D.right ⋙ Center.forget D.carrier))
          (compositeProj c) ≪≫
          Functor.associator _ _ _

/-- The central functor of a composite on the last category is that of the second algebra. -/
noncomputable def compositeRightIso :
    (alg T).rightFunctor ≅ (alg D).rightFunctor ⋙
      Canon.inclRight C.carrier D.carrier ⋙ (compositeProj c) :=
  Functor.associator (Prod.sectR (𝟙_ A.carrier) E.bop.carrier) T.functor
      (Center.forget T.carrier) ≪≫
    Functor.isoWhiskerLeft (Prod.sectR (𝟙_ A.carrier) E.bop.carrier) c.centralIso.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (sectRInclIso (C.left ⋙ Center.forget C.carrier) (D.right ⋙ Center.forget D.carrier))
          (compositeProj c) ≪≫
          Functor.associator _ _ _

/-- `compositeLeftIso` is the inverse central isomorphism followed by a unit constraint. -/
theorem compositeLeftIso_hom_app (a : A.carrier) :
    (compositeLeftIso c).hom.app a = c.centralIso.inv.app (a, 𝟙_ E.bop.carrier) ≫
      (compositeProj c).map (𝟙 _ ×ₘ η (D.right ⋙ Center.forget D.carrier)) :=
  (Category.id_comp _).trans (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- `compositeRightIso` is the inverse central isomorphism followed by a unit constraint. -/
theorem compositeRightIso_hom_app (e : E.carrier) :
    (compositeRightIso c).hom.app e = c.centralIso.inv.app (𝟙_ A.carrier, e) ≫
      (compositeProj c).map (η (C.left ⋙ Center.forget C.carrier) ×ₘ 𝟙 _) :=
  (Category.id_comp _).trans (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The comparison `compositeLeftIso` is monoidal. -/
theorem compositeLeftIso_isMonoidal : NatTrans.IsMonoidal (compositeLeftIso c).hom := by
  have := c.centralIso_isMonoidal
  have := sectLInclIso_isMonoidal (C.left ⋙ Center.forget C.carrier)
    (D.right ⋙ Center.forget D.carrier)
  have h : NatTrans.IsMonoidal
      ((Functor.associator (Prod.sectL A.carrier (𝟙_ E.bop.carrier)) T.functor
          (Center.forget T.carrier)).hom ≫
        Functor.whiskerLeft (Prod.sectL A.carrier (𝟙_ E.bop.carrier)) c.centralIso.inv ≫
          (Functor.associator _ _ (compositeProj c)).inv ≫
            Functor.whiskerRight
              (sectLInclIso (C.left ⋙ Center.forget C.carrier)
                (D.right ⋙ Center.forget D.carrier)).hom (compositeProj c) ≫
              (Functor.associator _ _ _).hom) := inferInstance
  exact h

/-- The comparison `compositeRightIso` is monoidal. -/
theorem compositeRightIso_isMonoidal : NatTrans.IsMonoidal (compositeRightIso c).hom := by
  have := c.centralIso_isMonoidal
  have := sectRInclIso_isMonoidal (C.left ⋙ Center.forget C.carrier)
    (D.right ⋙ Center.forget D.carrier)
  have h : NatTrans.IsMonoidal
      ((Functor.associator (Prod.sectR (𝟙_ A.carrier) E.bop.carrier) T.functor
          (Center.forget T.carrier)).hom ≫
        Functor.whiskerLeft (Prod.sectR (𝟙_ A.carrier) E.bop.carrier) c.centralIso.inv ≫
          (Functor.associator _ _ (compositeProj c)).inv ≫
            Functor.whiskerRight
              (sectRInclIso (C.left ⋙ Center.forget C.carrier)
                (D.right ⋙ Center.forget D.carrier)).hom (compositeProj c) ≫
              (Functor.associator _ _ _).hom) := inferInstance
  exact h

/-- A half-braiding transported along an isomorphism and a morphism of braided objects. -/
theorem crossing_transport {K L : Type*} [Category K] [MonoidalCategory K] [Category L]
    [MonoidalCategory L] (P : K ⥤ L) [P.Monoidal] {Z Z' p : K} {X : L} (e : P.obj Z ≅ X)
    (g : Z ⟶ Z') {β : X ⊗ P.obj p ⟶ P.obj p ⊗ X} {b : Z ⊗ p ⟶ p ⊗ Z} {b' : Z' ⊗ p ⟶ p ⊗ Z'}
    (h : e.hom ▷ P.obj p ≫ β = μ P Z p ≫ P.map b ≫ δ P p Z ≫ P.obj p ◁ e.hom)
    (hb : b ≫ p ◁ g = g ▷ p ≫ b') :
    β ≫ P.obj p ◁ (e.inv ≫ P.map g) =
      (e.inv ≫ P.map g) ▷ P.obj p ≫ μ P Z' p ≫ P.map b' ≫ δ P p Z' := by
  rw [← cancel_epi (e.hom ▷ P.obj p), reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc, δ_natural_right, μ_natural_left_assoc,
    ← P.map_comp_assoc, ← P.map_comp_assoc, hb]

/-- The comparison `compositeLeftIso` carries the half-braiding of the composite to the
crossing of pairs. -/
theorem compositeLeftIso_crossing (a : A.carrier) (p : C.carrier × D.carrier) :
    (((alg T).central.left.obj a).2.β ((compositeProj c).obj p)).hom ≫
        (compositeProj c).obj p ◁ (compositeLeftIso c).hom.app a =
      (compositeLeftIso c).hom.app a ▷ (compositeProj c).obj p ≫
        Canon.pairCrossing (compositeProj c) ((alg C).central.left.obj a)
          (𝟙_ _) p := by
  rw [compositeLeftIso_hom_app]
  refine crossing_transport (compositeProj c)
    (c.centralIso.app (a, 𝟙_ E.bop.carrier))
    ((𝟙 (C.left.obj a).1) ×ₘ η (D.right ⋙ Center.forget D.carrier))
    (c.centralIso_halfBraiding (a, 𝟙_ E.bop.carrier) p.1 p.2) (Prod.ext ?_ ?_)
  · change _ ≫ p.1 ◁ 𝟙 _ = 𝟙 _ ▷ p.1 ≫ _
    simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change _ ≫ p.2 ◁ ((η D.right).f ≫ 𝟙 _) = ((η D.right).f ≫ 𝟙 _) ▷ p.2 ≫ _
    simp only [Category.comp_id]
    exact ((η D.right).comm p.2).symm

/-- The comparison `compositeRightIso` carries the half-braiding of the composite to the
crossing of pairs. -/
theorem compositeRightIso_crossing (e : E.carrier) (p : C.carrier × D.carrier) :
    (((alg T).central.right.obj e).2.β ((compositeProj c).obj p)).hom ≫
        (compositeProj c).obj p ◁ (compositeRightIso c).hom.app e =
      (compositeRightIso c).hom.app e ▷ (compositeProj c).obj p ≫
        Canon.pairCrossing (compositeProj c) (𝟙_ _)
          ((alg D).central.right.obj e) p := by
  rw [compositeRightIso_hom_app]
  refine crossing_transport (compositeProj c)
    (c.centralIso.app (𝟙_ A.carrier, e))
    (η (C.left ⋙ Center.forget C.carrier) ×ₘ 𝟙 (D.right.obj e).1)
    (c.centralIso_halfBraiding (𝟙_ A.carrier, e) p.1 p.2) (Prod.ext ?_ ?_)
  · change _ ≫ p.1 ◁ ((η C.left).f ≫ 𝟙 _) = ((η C.left).f ≫ 𝟙 _) ▷ p.1 ≫ _
    simp only [Category.comp_id]
    exact ((η C.left).comm p.1).symm
  · change _ ≫ p.2 ◁ 𝟙 _ = 𝟙 _ ▷ p.2 ≫ _
    simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A composite of central algebras as a composition in the other part of the library. -/
@[reducible]
noncomputable def algComposition : Canon.CentralAlgebraComposition (alg C) (alg D) (alg T) where
  proj := (compositeProj c)
  monoidal := c.monoidal
  cocontinuousBilinear := compositeProj_bilinear c
  middle := compositeMiddle c
  middle_isMonoidal := compositeMiddle_isMonoidal c
  middle_crossing := compositeMiddle_crossing c
  leftIso := compositeLeftIso c
  leftIso_isMonoidal := compositeLeftIso_isMonoidal c
  leftIso_crossing := compositeLeftIso_crossing c
  rightIso := compositeRightIso c
  rightIso_isMonoidal := compositeRightIso_isMonoidal c
  rightIso_crossing := compositeRightIso_crossing c
  universal := compositeMiddle_universal c

end BraidedDualizability
