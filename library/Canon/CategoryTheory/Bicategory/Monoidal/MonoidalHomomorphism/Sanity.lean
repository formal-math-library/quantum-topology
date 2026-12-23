/-
Tests for monoidal homomorphisms of monoidal bicategories: the double delooping of `ℤ/4`, where
every cell is a number and signs are visible, and monoidal functors between monoidal categories,
where every 1-cell is visible.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.CatSquareAxioms
import Canon.Lemmas.Bicategory.ChaoticHomData
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.PrintedUnitAxiom
import Canon.Lemmas.Bicategory.ThinModelBase
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tests for monoidal homomorphisms

* In the double delooping of `ℤ/4` the data on multiplication by `k` with `ω = w`, `γ = g`,
  `δ = d` have printed cells `-w`, `-g`, `-d` (the cells of Figure 2.5 are the inverses of the
  fields), the two sides of (HTA1) are `π′ + 3ω` and `kπ + 2ω`, those of (HTA2) are
  `μ′ + ω - γ - δ` and `kμ`, and the data are a monoidal homomorphism exactly when
  `ω = kπ - π′` and `γ + δ = ω - kμ + μ′`.
* A monoidal functor `F` is a monoidal homomorphism of locally discrete monoidal bicategories.
  There a 2-cell is an equality of morphisms, so the boundaries of the cells can be read off:
  the three printed cells are the associativity and the two unitalities of `F`, the outer paths
  of (HTA1) are the two composites of the four-fold associativity of `F`.
* In the model of integers with a 1-cell between any two objects the values of `ω`, `γ`, `δ` do
  not depend on the objects: the three are modifications. For cells depending on the objects
  (HTA1) is the cocycle condition on `ω` and (HTA2) compares `ω` at a unit with `γ` and `δ`.
* In the delooping of an arbitrary commutative monoid `G` with 2-cells in an abelian group `A`,
  between structures whose pentagonators and middle 2-unitors are arbitrary functions, (HTA1)
  and (HTA2) are two equations on functions, with every argument visible.
* The inclusion of a skeleton of a monoidal category and the projection to it are monoidal
  homomorphisms of the locally discrete monoidal bicategories.
* Between ordered monoids, where only the identities are equivalences, the map on objects of a
  monoidal homomorphism is additive: `χ` and `ι` are equivalences, not mere transformations.
* In the chaotic bicategory of a free monoid (one object, words as 1-cells) the outer paths of
  the two axioms are read off letter by letter.
-/

namespace CategoryTheory.Bicategory.MonoidalHomomorphismSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section General

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}

/-- The tensor of two identity 2-cells is the identity. -/
theorem tensorHomIso_refl {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorHomIso (Iso.refl f) (Iso.refl g) = Iso.refl _ := by
  ext
  exact S.tensor.map₂_id _

/-- The tensor of invertible 2-cells respects vertical composition. -/
theorem tensorHomIso_trans {X X' Y Y' : M} {f f' f'' : X ⟶ X'} {g g' g'' : Y ⟶ Y'}
    (e₁ : f ≅ f') (e₁' : f' ≅ f'') (e₂ : g ≅ g') (e₂' : g' ≅ g'') :
    S.tensorHomIso e₁ e₂ ≪≫ S.tensorHomIso e₁' e₂' = S.tensorHomIso (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') := by
  ext
  exact (S.tensor.map₂_comp _ _).symm

/-- The tensor of two identity 2-cells between composites of three 1-cells is the identity: the
tensorators on the two sides cancel. -/
theorem tensorIso33_refl {a b c d a' e f g : M} (x₁ : a ⟶ b) (x₂ : b ⟶ c) (x₃ : c ⟶ d)
    (z₁ : a' ⟶ e) (z₂ : e ⟶ f) (z₃ : f ⟶ g) :
    S.tensorIso33 (Iso.refl (x₁ ≫ x₂ ≫ x₃)) (Iso.refl (z₁ ≫ z₂ ≫ z₃)) = Iso.refl _ := by
  unfold TensorAssociator.tensorIso33
  rw [tensorHomIso_refl]
  ext
  simp

/-- The tensor of 2-cells between composites of three 1-cells respects vertical composition:
the tensorators in the middle cancel. -/
theorem tensorIso33_trans {a b c d b' c' b'' c'' a' e f g e' f' e'' f'' : M}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {t₁ : a ⟶ b''} {t₂ : b'' ⟶ c''} {t₃ : c'' ⟶ d}
    {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g}
    {s₁ : a' ⟶ e''} {s₂ : e'' ⟶ f''} {s₃ : f'' ⟶ g}
    (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (e₁' : y₁ ≫ y₂ ≫ y₃ ≅ t₁ ≫ t₂ ≫ t₃)
    (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) (e₂' : w₁ ≫ w₂ ≫ w₃ ≅ s₁ ≫ s₂ ≫ s₃) :
    S.tensorIso33 e₁ e₂ ≪≫ S.tensorIso33 e₁' e₂' = S.tensorIso33 (e₁ ≪≫ e₁') (e₂ ≪≫ e₂') := by
  unfold TensorAssociator.tensorIso33
  rw [← tensorHomIso_trans]
  ext
  simp

/-- The printed `γ` of Figure 2.5 is inverse to the field `γ` of the data. -/
theorem γFig_hom_comp_γ (H : MonoidalHomomorphismData U U') (A : M) :
    (H.γFig A).hom ≫ (H.γ A).hom = 𝟙 _ :=
  (H.γ A).inv_hom_id

/-- In any bicategories, with arbitrary unitors, the printed `δ` gives back the field `δ`: the
inverse of the printed cell, transposed back along `r′ ⊣ r′•` and along `H(r) ⊣ H(r•)`, is the
field. -/
theorem δ_eq_transpose_δFig (H : MonoidalHomomorphismData U U') (A : M) :
    (α_ _ _ _).hom ≫ (H.δ A).hom =
      (H.mapAdjunction (U.rAdjunction A)).homEquiv₂.symm
        ((U'.rAdjunction (H.obj A)).homEquiv₁.symm (H.δFig A).inv) := by
  rw [MonoidalHomomorphismData.δFig_inv, PrintedUnitAxiom.transpose, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

/-- The printed `ω` of Figure 2.5 is inverse to the field `ω` of the data. -/
theorem ωFig_hom_comp_ω (H : MonoidalHomomorphismData U U') (A B C : M) :
    (H.ωFig A B C).hom ≫ (H.ω A B C).hom = 𝟙 _ :=
  (H.ω A B C).inv_hom_id

/-- Inverting the two isomorphisms of a commuting square `e ≫ p = q ≫ e'`. -/
private theorem inv_square {C : Type*} [Category C] {X Y X' Y' : C} (e : X ≅ Y)
    (e' : X' ≅ Y') {p : Y ⟶ Y'} {q : X ⟶ X'} (h : e.hom ≫ p = q ≫ e'.hom) :
    e.inv ≫ q = p ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The printed cells `ω_{a,b,c}` of Figure 2.5 form a modification: they are natural in
`(a, b, c)`. For 1-cells `f : A → A'`, `g : B → B'`, `h : C → C'`, the printed cell at
`(A', B', C')` followed by the naturality cell of its target path `χ⊗I, χ, Hα` is the naturality
cell of its source path `α′, I⊗χ, χ` followed by the printed cell at `(A, B, C)`. -/
theorem ωFig_naturality (H : MonoidalHomomorphismData U U') {A B C A' B' C' : M}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S'.tensorHom (S'.tensorHom (H.map f) (H.map g)) (H.map h) ◁ (H.ωFig A' B' C').hom ≫
        (pasteNat (S'.tensorNat (tensorComparisonNat H.χ.hom f g) (idNat (H.map h)))
          (pasteNat (tensorComparisonNat H.χ.hom (S.tensorHom f g) h)
            (H.toPseudofunctor.mapSquare (S.assocNat f g h)))).hom =
      (pasteNat (S'.assocNat (H.map f) (H.map g) (H.map h))
          (pasteNat (S'.tensorNat (idNat (H.map f)) (tensorComparisonNat H.χ.hom g h))
            (tensorComparisonNat H.χ.hom f (S.tensorHom g h)))).hom ≫
        (H.ωFig A B C).hom ▷ H.map (S.tensorHom f (S.tensorHom g h)) :=
  inv_square (whiskerLeftIso _ (H.ω A' B' C')) (whiskerRightIso (H.ω A B C) _)
    (H.ω_naturality f g h)

end General

section Deloop

open DeloopFour

/-- In the double delooping of `ℤ/4`, the printed `γ` of the data with field `γ = g` is `-g`. -/
theorem γFig_val (k w g d : ZMod 4) : val ((homData k w g d).γFig pt).hom = -g :=
  rfl

/-- In the double delooping of `ℤ/4`, the printed `δ` of the data with field `δ = d` is `-d`:
the mate through the right unitors, whose unit and counit are zero there, inverts the field. -/
theorem δFig_val (k w g d : ZMod 4) : val ((homData k w g d).δFig pt).hom = -d := by
  revert k w g d
  decide +kernel

/-- In the double delooping of `ℤ/4`, the tensor of the 2-cells `a` and `b` between composites
of three 1-cells is `a + b`. -/
theorem tensorIso33_val (a b : ZMod 4) :
    val (tensorAssociator.tensorIso33
      (isoOf a : (𝟙 pt ≫ 𝟙 pt ≫ 𝟙 pt : pt ⟶ pt) ≅ 𝟙 pt ≫ 𝟙 pt ≫ 𝟙 pt)
      (isoOf b : (𝟙 pt ≫ 𝟙 pt ≫ 𝟙 pt : pt ⟶ pt) ≅ 𝟙 pt ≫ 𝟙 pt ≫ 𝟙 pt)).hom = a + b := by
  revert a b
  decide +kernel

/-- The left side of (HTA1) is the pentagonator of the target and three cells `ω`. -/
theorem hta1Left_val (p' k w g d : ZMod 4) :
    val ((homData k w g d).hta1Left (pentagonator p') pt pt pt pt) = p' + 3 * w :=
  (DeloopFour.hta1Left_val p' k w g d).trans (by revert p' w; decide)

/-- The right side of (HTA1) is the image of the pentagonator of the source and two cells
`ω`. -/
theorem hta1Right_val (p k w g d : ZMod 4) :
    val ((homData k w g d).hta1Right (pentagonator p) pt pt pt pt) = k * p + 2 * w :=
  DeloopFour.hta1Right_val p k w g d

/-- The left side of (HTA2) is the middle 2-unitor of the target, `ω`, and the inverses of `γ`
and `δ`; the other two 2-unitors do not enter. -/
theorem hta2Left_val (l' m' r' k w g d : ZMod 4) :
    val ((homData k w g d).hta2Left (twoUnitors l' m' r') pt pt) = m' + w - g - d :=
  DeloopFour.hta2Left_val l' m' r' k w g d

/-- The right side of (HTA2) is the image of the middle 2-unitor of the source. -/
theorem hta2Right_val (l m r k w g d : ZMod 4) :
    val ((homData k w g d).hta2Right (twoUnitors l m r) pt pt) = k * m :=
  DeloopFour.hta2Right_val l m r k w g d

/-- (HTA1) is one equation between the pentagonators and `ω`. -/
theorem hta1_iff (p m p' m' k w g d : ZMod 4) :
    (homData k w g d).HTA1 (monoidal p m) (monoidal p' m') ↔ w = k * p - p' :=
  DeloopFour.hta1_iff p m p' m' k w g d

/-- (HTA2) is one equation between the middle 2-unitors, `ω`, `γ` and `δ`. -/
theorem hta2_iff (p m p' m' k w g d : ZMod 4) :
    (homData k w g d).HTA2 (monoidal p m) (monoidal p' m') ↔ g + d = w - k * m + m' :=
  DeloopFour.hta2_iff p m p' m' k w g d

/-- The printed `ω` of data with field `ω = w` is `-w`. -/
theorem ωFig_val (k w : ZMod 4) :
    val (TensorComparison.ωFig (scaleComparison k).hom (fun _ _ _ => isoOf w) pt pt pt).hom = -w :=
  rfl

/-- The printed `γ` of the cell `γ = g`, read from the components alone, is `-g`. -/
theorem component_γFig_val (k g : ZMod 4) :
    val (TensorComparison.γFig (U := tensorUnit) (U' := tensorUnit) (scaleComparison k).hom
      (𝟙 pt) (fun _ => isoOf g) pt).hom = -g :=
  rfl

/-- The printed `δ` of the cell `δ = d`, read from the components alone, is `-d`. -/
theorem component_δFig_val (k d : ZMod 4) :
    val (TensorComparison.δFig (U := tensorUnit) (U' := tensorUnit) (scaleComparison k).hom
      (𝟙 pt) (fun _ => isoOf d) pt).hom = -d :=
  δFig_val k 0 0 d

/-- The two sides of (HTA1), read from the components alone: `π′ + 3ω` and `kπ + 2ω`. -/
theorem component_hta1_val (p p' k w : ZMod 4) :
    val (TensorComparison.hta1Left (scaleComparison k).hom (fun _ _ _ => isoOf w)
        (pentagonator p') pt pt pt pt) = p' + 3 * w ∧
      val (TensorComparison.hta1Right (scaleComparison k).hom (fun _ _ _ => isoOf w)
        (pentagonator p) pt pt pt pt) = k * p + 2 * w :=
  ⟨hta1Left_val p' k w 0 0, hta1Right_val p k w 0 0⟩

/-- The two sides of (HTA2), read from the components alone: `μ′ + ω - γ - δ` and `kμ`. -/
theorem component_hta2_val (l m r l' m' r' k w g d : ZMod 4) :
    val (TensorComparison.hta2Left (U := tensorUnit) (scaleComparison k).hom (𝟙 pt)
        (fun _ _ _ => isoOf w)
        (fun _ => isoOf g) (fun _ => isoOf d) (twoUnitors l' m' r') pt pt) = m' + w - g - d ∧
      val (TensorComparison.hta2Right (scaleComparison k).hom (twoUnitors l m r) pt pt) = k * m :=
  ⟨hta2Left_val l' m' r' k w g d, hta2Right_val l m r k w g d⟩

/-- The axiom (HTA1), read from the components alone, is one equation between the
pentagonators and `ω`: three cells on one side, two on the other. -/
theorem component_hta1_iff (p p' k w : ZMod 4) :
    TensorComparison.HTA1 (scaleComparison k).hom (fun _ _ _ => isoOf w) (pentagonator p)
      (pentagonator p') ↔ w = k * p - p' :=
  DeloopFour.hta1_iff p 0 p' 0 k w 0 0

/-- The axiom (HTA2), read from the components alone, is one equation between the middle
2-unitors, `ω`, `γ` and `δ`. -/
theorem component_hta2_iff (l m r l' m' r' k w g d : ZMod 4) :
    TensorComparison.HTA2 (U := tensorUnit) (U' := tensorUnit) (scaleComparison k).hom (𝟙 pt)
      (fun _ _ _ => isoOf w) (fun _ => isoOf g) (fun _ => isoOf d) (twoUnitors l m r)
      (twoUnitors l' m' r') ↔ g + d = w - k * m + m' := by
  constructor
  · intro h
    have := congrArg val (h pt pt)
    rw [(component_hta2_val l m r l' m' r' k w g d).1,
      (component_hta2_val l m r l' m' r' k w g d).2] at this
    clear h
    revert this; revert m m' k w g d; decide
  · intro h A B
    cases A; cases B
    refine ((component_hta2_val l m r l' m' r' k w g d).1.trans ?_).trans
      (component_hta2_val l m r l' m' r' k w g d).2.symm
    revert h; revert m m' k w g d; decide

/-- A transformation between the two homomorphisms `(η, θ) ↦ k(η + θ)` has zero cells: the
only 1-cells are identities, at which the unit law fixes the cell. -/
theorem trans_eq_scaleComparison (k : ZMod 4)
    (η : ((scale k).prod (scale k)).comp tensorAssociator.tensor ⟶
      tensorAssociator.tensor.comp (scale k)) : η = (scaleComparison k).hom := by
  obtain ⟨app, nat, h₁, h₂, h₃⟩ := η
  have key : ∀ x : ZMod 4, x + 0 = (k * 0 + k * 0 + 0) + (0 + 0) → x = 0 := fun x h => by
    simpa using h
  obtain rfl : app = fun _ => () := funext fun _ => rfl
  obtain rfl : @nat = fun {a b} (f : a ⟶ b) => (scaleComparison k).hom.naturality f := by
    funext a b f
    obtain ⟨⟨⟩, ⟨⟩⟩ := a
    obtain ⟨⟨⟩, ⟨⟩⟩ := b
    obtain ⟨⟨⟩, ⟨⟩⟩ := f
    exact Iso.ext ((key _ (congrArg val (h₂ (pt, pt)))).trans rfl)
  rfl

/-- The cells of every monoidal homomorphism between two structures of `Deloop` that multiplies
2-cells by `k`, whatever its comparisons are: `ω = kπ - π′` and `γ + δ = ω - kμ + μ′`. -/
theorem val_cells_of_scale (p m p' m' k : ZMod 4)
    (F : MonoidalHomomorphism (monoidal p m) (monoidal p' m'))
    (hF : F.toPseudofunctor = scale k) :
    val (F.ω pt pt pt).hom = k * p - p' ∧
      val (F.γ pt).hom + val (F.δ pt).hom = val (F.ω pt pt pt).hom - k * m + m' := by
  obtain ⟨G, χ, ι, ω, ωn, γ, γn, δ, δn, h₁, h₂⟩ := F
  obtain rfl : G = scale k := hF
  obtain ⟨χ, χi, χu, χc, χt⟩ := χ
  obtain rfl : χ = (scaleComparison k).hom := trans_eq_scaleComparison k χ
  obtain ⟨ι, ιi, ιu, ιc, ιt⟩ := ι
  obtain rfl : ι = 𝟙 pt := rfl
  obtain ⟨w, rfl⟩ : ∃ w, ω = fun _ _ _ => isoOf w :=
    ⟨val (ω pt pt pt).hom, funext fun A => funext fun B => funext fun C => by
      cases A; cases B; cases C; exact Iso.ext rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g, γ = fun _ => isoOf g :=
    ⟨val (γ pt).hom, funext fun A => by cases A; exact Iso.ext rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, δ = fun _ => isoOf d :=
    ⟨val (δ pt).hom, funext fun A => by cases A; exact Iso.ext rfl⟩
  exact ⟨(component_hta1_iff p p' k w).1 h₁, (component_hta2_iff p m p p' m' p' k w g d).1 h₂⟩

/-- The monoidal homomorphism from the structure with pentagonator `p` and middle 2-unitor `m`
to the one with `p'` and `m'` that multiplies 2-cells by `k`: its `ω` is forced, `γ = g` is
free and `δ` is forced by `γ`. -/
def deloopHom (p m p' m' k g : ZMod 4) : MonoidalHomomorphism (monoidal p m) (monoidal p' m') where
  __ := homData k (k * p - p') g (k * p - p' - k * m + m' - g)
  hta1 := (DeloopFour.hta1_iff p m p' m' k _ g _).2 rfl
  hta2 := (DeloopFour.hta2_iff p m p' m' k _ g _).2 (by ring)

/-- The printed cells of `deloopHom`. -/
theorem deloopHom_cells (p m p' m' k g : ZMod 4) :
    val ((deloopHom p m p' m' k g).toMonoidalHomomorphismData.ωFig pt pt pt).hom = p' - k * p ∧
      val ((deloopHom p m p' m' k g).toMonoidalHomomorphismData.γFig pt).hom = -g ∧
        val ((deloopHom p m p' m' k g).toMonoidalHomomorphismData.δFig pt).hom = g - (k * p - p' - k * m + m') := by
  refine ⟨?_, rfl, ?_⟩
  · exact neg_sub (k * p) p'
  · exact (δFig_val k _ g _).trans (by ring)

/-- Which data on multiplication by `k` underlie a monoidal homomorphism. -/
theorem exists_monoidalHomomorphism_iff (p m p' m' k w g d : ZMod 4) :
    (∃ F : MonoidalHomomorphism (monoidal p m) (monoidal p' m'),
        F.toMonoidalHomomorphismData = homData k w g d) ↔
      w = k * p - p' ∧ g + d = w - k * m + m' := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨(DeloopFour.hta1_iff p m p' m' k w g d).1 (hF ▸ F.hta1),
      (DeloopFour.hta2_iff p m p' m' k w g d).1 (hF ▸ F.hta2)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨.ofData (homData k w g d) ((DeloopFour.hta1_iff p m p' m' k w g d).2 h₁)
      ((DeloopFour.hta2_iff p m p' m' k w g d).2 h₂), rfl⟩

/-- The identity with `ω = 1`, `δ = 1` satisfies (HTA2) between the structures with zero cells,
and is no monoidal homomorphism: (HTA1) fails. -/
theorem not_monoidalHomomorphism_of_not_hta1 :
    ¬ ∃ F : MonoidalHomomorphism (monoidal 0 0) (monoidal 0 0),
      F.toMonoidalHomomorphismData = homData 1 1 0 1 := fun h =>
  absurd ((exists_monoidalHomomorphism_iff 0 0 0 0 1 1 0 1).1 h).1 (by decide)

/-- The identity with `γ = 1` satisfies (HTA1) between the structures with zero cells, and is
no monoidal homomorphism: (HTA2) fails. -/
theorem not_monoidalHomomorphism_of_not_hta2 :
    ¬ ∃ F : MonoidalHomomorphism (monoidal 0 0) (monoidal 0 0),
      F.toMonoidalHomomorphismData = homData 1 0 1 0 := fun h =>
  absurd ((exists_monoidalHomomorphism_iff 0 0 0 0 1 0 1 0).1 h).2 (by decide)

/-- The identity homomorphism with zero cells is monoidal from the structure with pentagonator
`p` to the one with pentagonator `p'` only if `p = p'`; with `ω = p - p'` it always is. -/
theorem exists_monoidalHomomorphism_one (p m p' m' : ZMod 4) :
    ((∃ F : MonoidalHomomorphism (monoidal p m) (monoidal p' m'),
        F.toMonoidalHomomorphismData = homData 1 0 0 0) ↔ p = p' ∧ m = m') ∧
      ∃ F : MonoidalHomomorphism (monoidal p m) (monoidal p' m'),
        val (F.ω pt pt pt).hom = p - p' := by
  refine ⟨(exists_monoidalHomomorphism_iff p m p' m' 1 0 0 0).trans ?_,
    deloopHom p m p' m' 1 0, ?_⟩
  · revert p m p' m'
    decide
  · exact (by ring : (1 : ZMod 4) * p - p' = p - p')

end Deloop

section MonoidalFunctor

open MonoidalCategory LocallyDiscrete Functor.LaxMonoidal Functor.Monoidal

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor `F : C ⥤ D` as a monoidal homomorphism of the locally discrete monoidal
bicategories of `C` and `D`: `χ` is the tensorator of `F` and `ι` its unit. -/
def ofMonoidalFunctor : MonoidalHomomorphism (monoidalBicategory C) (monoidalBicategory D) where
  __ := monoidalHomomorphismData F
  hta1 := hta1 F
  hta2 := hta2 F

/-- The printed `ω` of a monoidal functor runs between the two sides of its associativity. -/
theorem ofMonoidalFunctor_ωFig (A B X : C) :
    (α_ (F.obj A) (F.obj B) (F.obj X)).hom ≫ (𝟙 (F.obj A) ⊗ₘ μ F B X) ≫ μ F A (B ⊗ X) =
      (μ F A B ⊗ₘ 𝟙 (F.obj X)) ≫ μ F (A ⊗ B) X ≫ F.map (α_ A B X).hom :=
  Discrete.eq_of_hom ((ofMonoidalFunctor F).toMonoidalHomomorphismData.ωFig ⟨A⟩ ⟨B⟩ ⟨X⟩).hom

/-- The printed `γ` of a monoidal functor runs from `ι ⊗ 1, χ, Fℓ` to the left unitor. -/
theorem ofMonoidalFunctor_γFig (A : C) :
    (ε F ⊗ₘ 𝟙 (F.obj A)) ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom = (λ_ (F.obj A)).hom :=
  Discrete.eq_of_hom ((ofMonoidalFunctor F).toMonoidalHomomorphismData.γFig ⟨A⟩).hom

/-- The printed `δ` of a monoidal functor runs from `F r` to `r′, 1 ⊗ ι, χ`, with `r` the
unitor `X → X ⊗ 1`. -/
theorem ofMonoidalFunctor_δFig (A : C) :
    F.map (ρ_ A).inv = (ρ_ (F.obj A)).inv ≫ (𝟙 (F.obj A) ⊗ₘ ε F) ≫ μ F A (𝟙_ C) :=
  Discrete.eq_of_hom ((ofMonoidalFunctor F).toMonoidalHomomorphismData.δFig ⟨A⟩).hom

/-- The upper outer path of (HTA1) for a monoidal functor: three tensorators, then `F` of the
three associators of the pentagon. -/
theorem ofMonoidalFunctor_hta1Source (A B X Y : C) :
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta1Source ⟨A⟩ ⟨B⟩ ⟨X⟩ ⟨Y⟩).as =
      ((μ F A B ⊗ₘ 𝟙 (F.obj X)) ⊗ₘ 𝟙 (F.obj Y)) ≫ (μ F (A ⊗ B) X ⊗ₘ 𝟙 (F.obj Y)) ≫
        μ F ((A ⊗ B) ⊗ X) Y ≫ F.map ((α_ A B X).hom ⊗ₘ 𝟙 Y) ≫ F.map (α_ A (B ⊗ X) Y).hom ≫
        F.map (𝟙 A ⊗ₘ (α_ B X Y).hom) :=
  rfl

/-- The lower outer path of (HTA1) for a monoidal functor: the two associators of the pentagon
of the target, then three tensorators. -/
theorem ofMonoidalFunctor_hta1Target (A B X Y : C) :
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta1Target ⟨A⟩ ⟨B⟩ ⟨X⟩ ⟨Y⟩).as =
      (α_ (F.obj A ⊗ F.obj B) (F.obj X) (F.obj Y)).hom ≫
        (α_ (F.obj A) (F.obj B) (F.obj X ⊗ F.obj Y)).hom ≫
        (𝟙 (F.obj A) ⊗ₘ (𝟙 (F.obj B) ⊗ₘ μ F X Y)) ≫ (𝟙 (F.obj A) ⊗ₘ μ F B (X ⊗ Y)) ≫
        μ F A (B ⊗ (X ⊗ Y)) :=
  rfl

/-- The four-fold associativity of a monoidal functor: the two outer paths of (HTA1) are equal
morphisms, since the left side of (HTA1) is a 2-cell between them. -/
theorem ofMonoidalFunctor_hta1Left (A B X Y : C) :
    ((μ F A B ⊗ₘ 𝟙 (F.obj X)) ⊗ₘ 𝟙 (F.obj Y)) ≫ (μ F (A ⊗ B) X ⊗ₘ 𝟙 (F.obj Y)) ≫
        μ F ((A ⊗ B) ⊗ X) Y ≫ F.map ((α_ A B X).hom ⊗ₘ 𝟙 Y) ≫ F.map (α_ A (B ⊗ X) Y).hom ≫
        F.map (𝟙 A ⊗ₘ (α_ B X Y).hom) =
      (α_ (F.obj A ⊗ F.obj B) (F.obj X) (F.obj Y)).hom ≫
        (α_ (F.obj A) (F.obj B) (F.obj X ⊗ F.obj Y)).hom ≫
        (𝟙 (F.obj A) ⊗ₘ (𝟙 (F.obj B) ⊗ₘ μ F X Y)) ≫ (𝟙 (F.obj A) ⊗ₘ μ F B (X ⊗ Y)) ≫
        μ F A (B ⊗ (X ⊗ Y)) :=
  Discrete.eq_of_hom
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta1Left (pentagonator D) ⟨A⟩ ⟨B⟩ ⟨X⟩ ⟨Y⟩)

/-- The upper outer path of (HTA2) for a monoidal functor: the tensorator, then `F` of the
three arrows of the triangle, with `r` the unitor `A → A ⊗ 1`. -/
theorem ofMonoidalFunctor_hta2Source (A B : C) :
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta2Source ⟨A⟩ ⟨B⟩).as =
      μ F A B ≫ F.map ((ρ_ A).inv ⊗ₘ 𝟙 B) ≫ F.map (α_ A (𝟙_ C) B).hom ≫
        F.map (𝟙 A ⊗ₘ (λ_ B).hom) :=
  rfl

/-- For a monoidal functor the upper outer path of (HTA2) is the tensorator: `F` sends the
triangle of `C` to an identity. -/
theorem ofMonoidalFunctor_hta2Source_eq (A B : C) :
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta2Source ⟨A⟩ ⟨B⟩).as = μ F A B :=
  Discrete.eq_of_hom
    ((ofMonoidalFunctor F).toMonoidalHomomorphismData.hta2Left (LocallyDiscrete.twoUnitors D) ⟨A⟩ ⟨B⟩)

/-- The tensor comparison of a monoidal functor, as a monoidal homomorphism, is the tensorator,
and the homomorphism on objects is the functor. -/
theorem ofMonoidalFunctor_χApp (A B : C) :
    ((ofMonoidalFunctor F).χApp ⟨A⟩ ⟨B⟩).as = μ F A B ∧
      ((ofMonoidalFunctor F).obj ⟨A⟩).as = F.obj A ∧ (ofMonoidalFunctor F).ι.hom.as = ε F :=
  ⟨rfl, rfl, rfl⟩

end MonoidalFunctor

section Identity

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] (MB : MonoidalBicategory M)

/-- (HTA1) on an arbitrary monoidal bicategory, with nothing strict or commutative: for the
identity data (identity 1-cells for `χ` and `ι`, unit constraints for `ω`, `γ`, `δ`) the two
pastings of the axiom, which contain the pentagonator of `M` on either side, agree. -/
theorem monoidalId_hta1Left_eq_hta1Right (A B C D : M) :
    (SymBicatId.monoidalId MB.tensorUnit).hta1Left MB.pentagonator A B C D =
      (SymBicatId.monoidalId MB.tensorUnit).hta1Right MB.pentagonator A B C D :=
  SymBicatId.monoidalId_hta1 MB A B C D

/-- (HTA2) on an arbitrary monoidal bicategory: for the identity data the two pastings of the
axiom, which contain the middle 2-unitor of `M` on either side, agree. -/
theorem monoidalId_hta2Left_eq_hta2Right (A B : M) :
    (SymBicatId.monoidalId MB.tensorUnit).hta2Left MB.twoUnitors A B =
      (SymBicatId.monoidalId MB.tensorUnit).hta2Right MB.twoUnitors A B :=
  SymBicatId.monoidalId_hta2 MB A B

/-- The identity is a monoidal homomorphism of every monoidal bicategory. -/
theorem exists_monoidalHomomorphism_monoidalId :
    ∃ H : MonoidalHomomorphism MB MB,
      H.toMonoidalHomomorphismData = SymBicatId.monoidalId MB.tensorUnit :=
  ⟨.ofData (SymBicatId.monoidalId MB.tensorUnit) (SymBicatId.monoidalId_hta1 MB)
    (SymBicatId.monoidalId_hta2 MB), rfl⟩

/-- A monoidal homomorphism and the record of its cells determine each other. -/
theorem ofData_toMonoidalHomomorphismData (H : MonoidalHomomorphism MB MB) :
    MonoidalHomomorphism.ofData H.toMonoidalHomomorphismData H.hta1 H.hta2 = H :=
  rfl

end Identity

section Words

open ChaoticSymmetric ChaoticSymmetric.Letter

/-- The upper outer path of (HTA1) for the word data in the chaotic bicategory of the free monoid
passes through three components of `χ`, applies the homomorphism three times, to three associators
of the source, and meets no associator of the target: it goes the long way round the pentagon of
the source. -/
theorem wordHomData_hta1Source_count :
    ([chi, F, a, a'].map fun x =>
      (FreeMonoid.toList (elt (wordHomData.hta1Source (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)))).count
        x) = [3, 3, 3, 0] := by
  decide

/-- The lower outer path of (HTA1) for the word data runs through two associators of the target
and three components of `χ`, under three tensor products of the target in all (`1⊗′(1⊗′χ)` and
`1⊗′χ`), and never applies the homomorphism: it goes the short way round the pentagon of the
target. -/
theorem wordHomData_hta1Target_count :
    ([chi, F, a, a', T'].map fun x =>
      (FreeMonoid.toList (elt (wordHomData.hta1Target (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)))).count
        x) = [3, 0, 0, 2, 3] := by
  decide

/-- The upper outer path of (HTA2) for the word data passes through one component of `χ` and
applies the homomorphism three times, once to each arrow of the triangle: a right unitor, an
associator and a left unitor of the source. -/
theorem wordHomData_hta2Source_count :
    ([chi, F, r, a, l].map fun x =>
      (FreeMonoid.toList (elt (wordHomData.hta2Source (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _)))).count x) = [1, 3, 1, 1, 1] := by
  decide

/-- The two outer paths of (HTA1) are different 1-cells for the word data: the two sides of the
axiom are 2-cells between two paths, not endomorphisms of one. -/
theorem wordHomData_hta1Source_ne_hta1Target :
    elt (wordHomData.hta1Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) ≠
      elt (wordHomData.hta1Target (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The upper outer path of (HTA1) is not the other way round the pentagon of the source, through
the images of two associators only. -/
theorem wordHomData_hta1Source_ne_twoAssociators :
    elt (wordHomData.hta1Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) ≠
      FreeMonoid.ofList [chi, T', T', chi, T', chi, F, a, F, a] :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The lower outer path of (HTA1) is not the other way round the pentagon of the target, through
the three associators `a′⊗′1`, `a′`, `1⊗′a′`. -/
theorem wordHomData_hta1Target_ne_threeAssociators :
    elt (wordHomData.hta1Target (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) ≠
      FreeMonoid.ofList [a', T', a', T', a', T', T', chi, T', chi, chi] :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The upper outer path of (HTA2) is not its lower path `χ` for the word data. -/
theorem wordHomData_hta2Source_ne_χApp :
    elt (wordHomData.hta2Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) ≠
      elt (wordHomData.χApp (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The upper outer path of (HTA2) does not put the unit on the right of the two objects: it is
not `χ` followed by the images of `r_{a⊗b}`, of the associator `(a ⊗ b) ⊗ 1 → a ⊗ (b ⊗ 1)` and
of `1 ⊗ (b ⊗ 1 → b)`, the path round the triangle of the right unit. -/
theorem wordHomData_hta2Source_ne_rightUnitTriangle :
    elt (wordHomData.hta2Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) ≠
      FreeMonoid.ofList [chi, F, r, F, a, F, T] :=
  fun h => absurd (congrArg FreeMonoid.toList h) (by decide)

/-- The upper outer path of (HTA1), letter by letter, for the word data in the chaotic bicategory
of the free monoid (`F w` is the image of `w`, `u T v` and `u T' v` are the tensor products):
`(χ⊗′1)⊗′1`, `χ⊗′1`, `χ`, then the images `F(a⊗1)`, `F(a)`, `F(1⊗a)` of the three associators of
the pentagon, one after the other. -/
theorem wordHomData_hta1Source :
    elt (wordHomData.hta1Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) =
      FreeMonoid.ofList [chi, T', T', chi, T', chi, F, a, T, F, a, F, T, a] :=
  rfl

/-- The lower outer path of (HTA1), letter by letter, for the word data: the two associators
`a′`, `a′` of the target, then `1⊗′(1⊗′χ)`, `1⊗′χ`, `χ`. -/
theorem wordHomData_hta1Target :
    elt (wordHomData.hta1Target (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) =
      FreeMonoid.ofList [a', a', T', T', chi, T', chi, chi] :=
  rfl

/-- The upper outer path of (HTA2), letter by letter, for the word data: `χ`, then the images
`F(r⊗1)`, `F(a)`, `F(1⊗l)` of the three arrows of the triangle, with `r` the unitor
`X → X ⊗ 1`. -/
theorem wordHomData_hta2Source :
    elt (wordHomData.hta2Source (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)) =
      FreeMonoid.ofList [chi, F, r, T, F, a, F, T, l] :=
  rfl

end Words

section Connected

open ConnectedIntegerModel

/-- The cells `ω`, `γ`, `δ` are modifications: in the model of integers, where any two objects
are joined by a 1-cell, a monoidal homomorphism on the identity whose comparison has naturality
cells of value zero has cells of the same value at all objects. -/
theorem val_cells_eq_of_id (F : MonoidalHomomorphism kM kM)
    (hF : F.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ : ∀ {X Y : KObj × KObj} (f : X ⟶ Y), val (F.χ.hom.naturality f).hom = 0) (A B C A' B' C' : KObj) :
    val (F.ω A B C).hom = val (F.ω A' B' C').hom ∧ val (F.γ A).hom = val (F.γ A').hom ∧
      val (F.δ A).hom = val (F.δ A').hom := by
  obtain ⟨G, χ, ι, ω, ωn, γ, γn, δ, δn, h₁, h₂⟩ := F
  obtain rfl : G = Pseudofunctor.id KObj := hF
  let f := oneCell A A' 0
  refine ⟨Eq.symm ?_, Eq.symm ?_, Eq.symm ?_⟩
  · exact ((val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_pasteNat_zero (val_assocNat _ _ _)
      (val_pasteNat_zero (val_tensorNat_zero (val_idNat _) (hχ _)) (hχ _)))).symm.trans
        (congrArg val (ωn f (oneCell B B' 0) (oneCell C C' 0)))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (hχ _) (val_idNat _))
        (val_pasteNat_zero (hχ _) (val_mapSquare_id_zero (val_assocNat _ _ _))))
          (val_whiskerRight_eq rfl _))
  · exact ((val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_pasteNat_zero
      (val_tensorNat_zero rfl (val_idNat _))
        (val_pasteNat_zero (hχ _) (val_mapSquare_id_zero (val_lNat _))))).symm.trans
        (congrArg val (γn f))).trans
      (val_comp_right_eq (val_lNat _) (val_whiskerRight_eq rfl _))
  · exact ((val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_rNat _)).symm.trans
        (congrArg val (δn f))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (val_idNat _) rfl)
        (val_pasteNat_zero (hχ _) (val_mapSquare_id_zero (val_rNat _))))
          (val_whiskerRight_eq rfl _))

variable {a b c d a' b' c' : KObj}

/-- The associators of the model have value zero. -/
private theorem val_α (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).hom = 0 ∧ val (α_ f g h).inv = 0 :=
  ⟨rfl, rfl⟩

/-- The tensor product of invertible 2-cells adds values. -/
private theorem val_tensorHomIso {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (x : f ≅ g) (y : f' ≅ g') : val (kS.tensorHomIso x y).hom = val x.hom + val y.hom ∧
      val (kS.tensorHomIso x y).inv = val x.inv + val y.inv :=
  ⟨rfl, rfl⟩

/-- The naturality cells of the associator of the model have value zero. -/
private theorem val_assocNat_S {a' b' c' : KObj} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') : val (kS.assocNat f g h).hom = 0 :=
  rfl

/-- The composition constraints of the identity have value zero. -/
private theorem val_mapComp₃ (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val ((Pseudofunctor.id KObj).mapComp₃ f g h).inv = 0 :=
  rfl

/-- A tensor product of identity squares has value zero. -/
private theorem val_tensorNat_idNat (f : a ⟶ b) (g : c ⟶ d) :
    val (kS.tensorNat (idNat f) (idNat g).symm).hom = 0 :=
  rfl

/-- The tensorators of the model have value zero. -/
private theorem val_tensorator (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b')
    (g' : b' ⟶ c') : val (tensorator kS.tensor f g f' g').hom = 0 ∧
      val (tensorator kS.tensor f g f' g').inv = 0 :=
  ⟨rfl, rfl⟩

/-- The tensor product of two squares of three 1-cells adds values. -/
private theorem val_tensorIso33 {a b c d b₁ c₁ a' e f g e₁ f₁ : KObj} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b₁} {y₂ : b₁ ⟶ c₁} {y₃ : c₁ ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f}
    {z₃ : f ⟶ g} {w₁ : a' ⟶ e₁} {w₂ : e₁ ⟶ f₁} {w₃ : f₁ ⟶ g}
    (p : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (q : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) :
    val (kS.tensorIso33 p q).hom = val p.hom + val q.hom := by
  simp [TensorAssociator.tensorIso33, val_tensorator, val_tensorHomIso]

/-- The tensor product of two cells into composites of three 1-cells adds values. -/
private theorem val_tensorIso13 {a d b₁ c₁ a' g e₁ f₁ : KObj} {x : a ⟶ d} {y₁ : a ⟶ b₁}
    {y₂ : b₁ ⟶ c₁} {y₃ : c₁ ⟶ d} {z : a' ⟶ g} {w₁ : a' ⟶ e₁} {w₂ : e₁ ⟶ f₁} {w₃ : f₁ ⟶ g}
    (p : x ≅ y₁ ≫ y₂ ≫ y₃) (q : z ≅ w₁ ≫ w₂ ≫ w₃) :
    val (kS.tensorIso13 p q).hom = val p.hom + val q.hom ∧
      val (kS.tensorIso13 p q).inv = val p.inv + val q.inv := by
  simp [TensorAssociator.tensorIso13, val_tensorator, val_tensorHomIso]

/-- On the connected model of integers (HTA1) asks exactly that the values `w` of `ω` form a
3-cocycle, at all quadruples of objects: `w` may depend on each of its arguments. -/
theorem component_hta1_connected_iff (w : ℤ → ℤ → ℤ → ℤ) :
    TensorComparison.HTA1 (F := Pseudofunctor.id KObj) kχ.hom
        (fun A B C => isoOfInt rfl (w A.n B.n C.n)) kM.pentagonator kM.pentagonator ↔
      ∀ a b c d, w a b c + w a (b + c) d + w b c d = w (a + b) c d + w a b (c + d) := by
  have key : ∀ A B C D : KObj,
      TensorComparison.hta1Left (F := Pseudofunctor.id KObj) kχ.hom
          (fun A B C => isoOfInt rfl (w A.n B.n C.n)) kM.pentagonator A B C D =
        TensorComparison.hta1Right (F := Pseudofunctor.id KObj) kχ.hom
          (fun A B C => isoOfInt rfl (w A.n B.n C.n)) kM.pentagonator A B C D ↔
      w A.n B.n C.n + w A.n (B.n + C.n) D.n + w B.n C.n D.n =
        w (A.n + B.n) C.n D.n + w A.n B.n (C.n + D.n) := fun A B C D => by
    refine Iff.trans ⟨congrArg val, hom₂_ext⟩ ?_
    simp [TensorComparison.hta1Left, TensorComparison.hta1Right, bicategoricalComp,
      val_α, val_assocNat_S, val_mapComp₃, val_tensorNat_idNat,
      val_tensorHomIso]
    rw [val_tensorIso33, val_tensorIso33]
    simp
    show 0 + ((0 + 0) + (w A.n B.n C.n + (w A.n (B.n + C.n) D.n + (0 + ((0 + 0) +
      (w B.n C.n D.n + 0)))))) = (0 + 0) + (w (A.n + B.n) C.n D.n + (0 +
        (w A.n B.n (C.n + D.n) + 0))) ↔ _
    simp only [zero_add, add_zero, add_assoc]
  exact ⟨fun h a b c d => (key ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩).1 (h _ _ _ _),
    fun h A B C D => (key A B C D).2 (h _ _ _ _)⟩

/-- The printed `δ` of the cell `δ = d` has the opposite value. -/
private theorem val_δFig (d : ℤ → ℤ) (A : KObj) :
    val (TensorComparison.δFig (U := kM.tensorUnit) (U' := kM.tensorUnit)
      (F := Pseudofunctor.id KObj) kχ.hom (𝟙 _) (fun A => isoOfInt rfl (d A.n)) A).hom =
      -(d A.n) := by
  simp [TensorComparison.δFig, val_α, val_leftUnitor, val_inv]
  show -0 + (-(d A.n) + (0 + 0)) = -d A.n
  omega

/-- On the connected model of integers (HTA2) asks exactly that `ω` at `(a, 0, b)` be the sum of
`γ` at `b` and `δ` at `a`, at all pairs of objects. -/
theorem component_hta2_connected_iff (w : ℤ → ℤ → ℤ → ℤ) (g d : ℤ → ℤ) :
    TensorComparison.HTA2 (U := kM.tensorUnit) (U' := kM.tensorUnit)
        (F := Pseudofunctor.id KObj) kχ.hom (𝟙 _)
        (fun A B C => isoOfInt rfl (w A.n B.n C.n)) (fun A => isoOfInt rfl (g A.n))
        (fun A => isoOfInt rfl (d A.n)) kM.twoUnitors kM.twoUnitors ↔
      ∀ a b, w a 0 b = g b + d a := by
  have key : ∀ A B : KObj,
      TensorComparison.hta2Left (U := kM.tensorUnit) (U' := kM.tensorUnit)
          (F := Pseudofunctor.id KObj) kχ.hom (𝟙 _)
          (fun A B C => isoOfInt rfl (w A.n B.n C.n)) (fun A => isoOfInt rfl (g A.n))
          (fun A => isoOfInt rfl (d A.n)) kM.twoUnitors A B =
        TensorComparison.hta2Right (F := Pseudofunctor.id KObj) kχ.hom kM.twoUnitors A B ↔
      w A.n 0 B.n = g B.n + d A.n := fun A B => by
    refine Iff.trans ⟨congrArg val, hom₂_ext⟩ ?_
    simp [TensorComparison.hta2Left, TensorComparison.hta2Right, bicategoricalComp,
      val_α, val_mapComp₃]
    rw [(val_tensorIso13 _ _).1, (val_tensorIso13 _ _).2]
    simp
    rw [val_δFig]
    show 0 + ((0 + 0) + (-(d A.n) + (0 + 0) + (w A.n 0 B.n + (0 + (0 + ((0 + 0) +
      ((0 + 0 + -(g B.n)) + (0 + 0)))))))) = 0 + 0 + 0 ↔ _
    omega
  exact ⟨fun h a b => (key ⟨a⟩ ⟨b⟩).1 (h _ _), fun h A B => (key A B).2 (h _ _)⟩

end Connected

section Skeleton

open MonoidalCategory LocallyDiscrete

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The inclusion of a skeleton of a monoidal category is a monoidal homomorphism of locally
discrete monoidal bicategories: it satisfies (HTA1) and (HTA2). -/
theorem skeletonInclusion_axioms :
    let H := monoidalHomomorphismData (skeletonEquivalence C).functor
    H.HTA1 (monoidalBicategory (Skeleton C)) (monoidalBicategory C) ∧
      H.HTA2 (monoidalBicategory (Skeleton C)) (monoidalBicategory C) :=
  ⟨(ofMonoidalFunctor (skeletonEquivalence C).functor).hta1, (ofMonoidalFunctor (skeletonEquivalence C).functor).hta2⟩

/-- The projection of a monoidal category to its skeleton is a monoidal homomorphism of locally
discrete monoidal bicategories: it satisfies (HTA1) and (HTA2). -/
theorem skeletonProjection_axioms :
    let H := monoidalHomomorphismData (skeletonEquivalence C).inverse
    H.HTA1 (monoidalBicategory C) (monoidalBicategory (Skeleton C)) ∧
      H.HTA2 (monoidalBicategory C) (monoidalBicategory (Skeleton C)) :=
  ⟨(ofMonoidalFunctor (skeletonEquivalence C).inverse).hta1, (ofMonoidalFunctor (skeletonEquivalence C).inverse).hta2⟩

end Skeleton

section DiscDelooping

open DiscDeloop

universe u w

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A]

/-- In the delooping of `G` with 2-cells in `A` the tensor of two 2-cells between composites of
three 1-cells, between any objects, is the sum of their values. -/
theorem tensorIso33_discDeloop_val {a b c d b' c' a' e f g e' f' : DiscDeloop G A} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {z₁ : a' ⟶ e}
    {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g}
    (p : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (q : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) :
    DiscDeloop.val A ((tensorAssociator G A).tensorIso33 p q).hom =
      DiscDeloop.val A p.hom + DiscDeloop.val A q.hom := by
  simp [TensorAssociator.tensorIso33]

/-- The tensor of two 2-cells into composites of three 1-cells adds values. -/
private theorem tensorIso13_discDeloop_val {a d b' c' a' g e' f' : DiscDeloop G A} {x : a ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {z : a' ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'}
    {w₃ : f' ⟶ g} (e₁ : x ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z ≅ w₁ ≫ w₂ ≫ w₃) :
    DiscDeloop.val A ((tensorAssociator G A).tensorIso13 e₁ e₂).hom =
      DiscDeloop.val A e₁.hom + DiscDeloop.val A e₂.hom := by
  simp [TensorAssociator.tensorIso13]

/-- The counit of the right unitor of the delooping is zero. -/
private theorem rCounitIso_discDeloop_val (X : DiscDeloop G A) :
    DiscDeloop.val A ((DiscDeloop.tensorUnit G A).rCounitIso X).hom = 0 := by
  simp [TensorUnit.rCounitIso, DiscDeloop.tensorUnit, equivOfEq,
    Equivalence.mkOfAdjointifyCounit, adjointifyCounit, bicategoricalIsoComp]

/-- The unit of the right unitor of the delooping is zero. -/
private theorem rUnitIso_discDeloop_val (X : DiscDeloop G A) :
    DiscDeloop.val A ((DiscDeloop.tensorUnit G A).rUnitIso X).hom = 0 := by
  simp [TensorUnit.rUnitIso, DiscDeloop.tensorUnit, equivOfEq, Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit]

/-- The middle 2-unitor, closed up, keeps its value. -/
private theorem μFig_discDeloop_val (l m r : G → G → A) (X Y : DiscDeloop G A) :
    DiscDeloop.val A ((DiscDeloop.twoUnitors A l m r).μFig X Y).hom = m X.pt Y.pt := by
  simp [TwoUnitors.μFig, rCounitIso_discDeloop_val]

/-- The naturality cells of the identity comparison are zero. -/
private theorem idComparison_discDeloop_val {X Y : DiscDeloop G A × DiscDeloop G A} (f : X ⟶ Y) :
    DiscDeloop.val A ((idComparison G A).hom.naturality f).hom = 0 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The printed `δ` of the cells `δ = d` is `-d`. -/
private theorem δFig_discDeloop_val (d : G → A) (X : DiscDeloop G A) :
    DiscDeloop.val A (TensorComparison.δFig (U := DiscDeloop.tensorUnit G A)
      (U' := DiscDeloop.tensorUnit G A) (idComparison G A).hom (𝟙 _)
      (fun a => DiscDeloop.isoOf (d a.pt)) X).hom = -d X.pt := by
  simp [TensorComparison.δFig, rCounitIso_discDeloop_val, rUnitIso_discDeloop_val]

/-- On the identity of the delooping, between arbitrary pentagonators `p` and `p'`, (HTA1) for
`ω = w` equates `p'` and three values of `w` with `p` and two values of `w`, each at the
arguments that the pentagon gives it. -/
theorem component_hta1_discDeloop_iff (p p' : G → G → G → G → A) (w : G → G → G → A) :
    TensorComparison.HTA1 (idComparison G A).hom
        (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt)) (DiscDeloop.pentagonator A p)
        (DiscDeloop.pentagonator A p') ↔
      ∀ a b c d, w a b c + w a (b + c) d + w b c d + p' a b c d =
        p a b c d + w (a + b) c d + w a b (c + d) := by
  have key : ∀ a b c d : G,
      (TensorComparison.hta1Left (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt)) (DiscDeloop.pentagonator A p')
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ =
        TensorComparison.hta1Right (idComparison G A).hom
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt)) (DiscDeloop.pentagonator A p)
          ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) ↔
      w a b c + w a (b + c) d + w b c d + p' a b c d =
        p a b c d + w (a + b) c d + w a b (c + d) := fun a b c d => by
    refine Iff.trans ⟨congrArg (DiscDeloop.val A), DiscDeloop.val_injective⟩ ?_
    simp [TensorComparison.hta1Left, TensorComparison.hta1Right, TensorComparison.ωFig,
      TensorComparison.χNat, tensorComparisonNat, bicategoricalComp, tensorIso33_discDeloop_val,
      idComparison_discDeloop_val]
    set_option backward.isDefEq.respectTransparency false in
      simp [Pseudofunctor.mapComp₃, add_assoc]
  exact ⟨fun h a b c d => (key a b c d).1 (h _ _ _ _), fun h A B C D => (key _ _ _ _).2 (h _ _ _ _)⟩

/-- On the identity of the delooping, between arbitrary 2-unitors, (HTA2) for `ω = w`, `γ = g`,
`δ = d` reads `μ' + ω_{a,0,b} = μ + γ_b + δ_a`. -/
theorem component_hta2_discDeloop_iff (l m r l' m' r' : G → G → A) (w : G → G → G → A)
    (g d : G → A) :
    TensorComparison.HTA2 (U := DiscDeloop.tensorUnit G A) (U' := DiscDeloop.tensorUnit G A)
        (idComparison G A).hom (𝟙 _) (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
        (fun a => DiscDeloop.isoOf (g a.pt)) (fun a => DiscDeloop.isoOf (d a.pt))
        (DiscDeloop.twoUnitors A l m r) (DiscDeloop.twoUnitors A l' m' r') ↔
      ∀ a b, m' a b + w a 0 b = m a b + g b + d a := by
  have key : ∀ a b : G,
      (TensorComparison.hta2Left (U := DiscDeloop.tensorUnit G A)
          (U' := DiscDeloop.tensorUnit G A) (idComparison G A).hom (𝟙 _)
          (fun a b c => DiscDeloop.isoOf (w a.pt b.pt c.pt))
          (fun a => DiscDeloop.isoOf (g a.pt)) (fun a => DiscDeloop.isoOf (d a.pt))
          (DiscDeloop.twoUnitors A l' m' r') ⟨a⟩ ⟨b⟩ =
        TensorComparison.hta2Right (idComparison G A).hom (DiscDeloop.twoUnitors A l m r)
          ⟨a⟩ ⟨b⟩) ↔
      m' a b + w a 0 b = m a b + g b + d a := fun a b => by
    refine Iff.trans ⟨congrArg (DiscDeloop.val A), DiscDeloop.val_injective⟩ ?_
    simp only [TensorComparison.hta2Left, TensorComparison.hta2Right, bicategoricalComp,
      DiscDeloop.val_comp, DiscDeloop.val_id, DiscDeloop.val_whiskerLeft,
      DiscDeloop.val_whiskerRight, BicategoricalCoherence.iso]
    set_option backward.isDefEq.respectTransparency false in
      simp [tensorIso13_discDeloop_val, μFig_discDeloop_val, δFig_discDeloop_val,
        TensorComparison.ωFig, TensorComparison.γFig, TensorComparison.χNat,
        tensorComparisonNat, Pseudofunctor.mapComp₃, idComparison_discDeloop_val]
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;> rw [← h] <;> abel
  exact ⟨fun h a b => (key a b).1 (h _ _), fun h A B => (key _ _).2 (h _ _)⟩

/-- Between equal pentagonators the cochain `w(a, b, c) = a₁ b₂ c₁` on `ℤ × ℤ` satisfies
(HTA1), being a 3-cocycle, and the cochain `w(a, b, c) = a₁²` does not. -/
theorem component_hta1_discDeloop_examples :
    TensorComparison.HTA1 (idComparison (ℤ × ℤ) ℤ).hom
        (fun a b c => DiscDeloop.isoOf (a.pt.1 * b.pt.2 * c.pt.1))
        (DiscDeloop.pentagonator ℤ fun _ _ _ _ => 0) (DiscDeloop.pentagonator ℤ fun _ _ _ _ => 0) ∧
      ¬ TensorComparison.HTA1 (idComparison (ℤ × ℤ) ℤ).hom
        (fun a _ _ => DiscDeloop.isoOf (a.pt.1 * a.pt.1))
        (DiscDeloop.pentagonator ℤ fun _ _ _ _ => 0)
        (DiscDeloop.pentagonator ℤ fun _ _ _ _ => 0) := by
  refine ⟨(component_hta1_discDeloop_iff (G := ℤ × ℤ) (A := ℤ) (fun _ _ _ _ => 0)
    (fun _ _ _ _ => 0) fun a b c => a.1 * b.2 * c.1).2 fun a b c d => ?_, fun h => ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add]; ring
  · exact absurd ((component_hta1_discDeloop_iff (G := ℤ × ℤ) (A := ℤ) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0) fun a _ _ => a.1 * a.1).1 h (1, 0) (1, 0) (0, 0) (0, 0)) (by decide)

end DiscDelooping

section SourceExamples

open ConnectedIntegerModel

/-- In the connected model of integers all objects are equivalent, so that a skeleton has the one
object `0`. This is the homomorphism that projects to the skeleton and includes it again. -/
def skeletalCollapse : KObj ⥤ᵖ KObj where
  obj _ := ⟨0⟩
  map f := oneCell _ _ (deg f)
  map₂ η := ⟨η.eq, val η⟩
  mapId _ := iso₀ rfl
  mapComp _ _ := iso₀ rfl
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by
    intros; apply hom₂_ext; show _ = (0 : ℤ) + (_ + 0); simp; rfl
  map₂_whisker_right := by
    intros; apply hom₂_ext; show _ = (0 : ℤ) + (_ + 0); simp; rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The passage to the skeleton and back is a monoidal homomorphism: the axioms hold, and every
object is sent to an equivalent one, the representative `0`. -/
theorem exists_monoidalHomomorphism_skeletalCollapse :
    ∃ H : MonoidalHomomorphism kM kM, H.toPseudofunctor = skeletalCollapse ∧
      ∀ A : KObj, Nonempty (A ≌ H.obj A) :=
  ⟨{ toPseudofunctor := skeletalCollapse
     χ := kEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
     ι := Bicategory.Equivalence.id _
     ω := fun _ _ _ => isoOfInt rfl 0
     ω_naturality := fun _ _ _ => hom₂_ext rfl
     γ := fun _ => isoOfInt rfl 0
     γ_naturality := fun _ => hom₂_ext rfl
     δ := fun _ => isoOfInt rfl 0
     δ_naturality := fun _ => hom₂_ext rfl
     hta1 := fun _ _ _ _ => hom₂_ext rfl
     hta2 := fun _ _ => hom₂_ext rfl }, rfl,
    fun A => ⟨Equivalence.mkOfAdjointifyCounit (f := oneCell A ⟨0⟩ 0) (g := oneCell ⟨0⟩ A 0)
      (iso₀ rfl) (iso₀ rfl)⟩⟩

/-- The square `C ↦ C × C` of the cartesian monoidal bicategory of categories, whose comparison
`χ` exchanges the middle factors and is no identity, is a monoidal homomorphism. -/
theorem exists_monoidalHomomorphism_catSquare :
    ∃ H : MonoidalHomomorphism CatCartesian.monoidalBicategory.{0, 0}
        CatCartesian.monoidalBicategory.{0, 0},
      ∀ C, H.obj C = CatCartesian.prodObj C C :=
  ⟨CatCartesian.squareMonoidalHom, fun _ => rfl⟩

end SourceExamples

section OrderedMonoid

/-- A monoidal homomorphism between the thin monoidal bicategories of two ordered monoids is
additive on objects: its comparisons `χ` and `ι` are equivalences, which there are equalities. A
monotone map with only `f a + f b ≤ f (a + b)` and `0 ≤ f 0` does not give one. -/
theorem obj_add_of_thin {P Q : Type} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
    [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    (H : MonoidalHomomorphism (ThinModel.monoidal P) (ThinModel.monoidal Q)) :
    (H.obj ⟨0⟩).as = 0 ∧ ∀ a b : P, (H.obj ⟨a + b⟩).as = (H.obj ⟨a⟩).as + (H.obj ⟨b⟩).as :=
  ⟨(ThinModel.eq_of_equivalence H.ι).symm, fun a b =>
    le_antisymm (ThinModel.le_of_hom (H.χ.inv.app (⟨a⟩, ⟨b⟩)))
      (ThinModel.le_of_hom (H.χ.hom.app (⟨a⟩, ⟨b⟩)))⟩

/-- No monoidal homomorphism of the ordered monoid `ℕ` squares the objects, although squaring is
monotone and superadditive. -/
theorem not_exists_thin_square :
    ¬ ∃ H : MonoidalHomomorphism (ThinModel.monoidal ℕ) (ThinModel.monoidal ℕ),
      ∀ a : ℕ, (H.obj ⟨a⟩).as = a * a := fun ⟨H, hH⟩ => by
  have := (obj_add_of_thin H).2 1 1
  rw [hH, hH] at this
  omega

end OrderedMonoid

end CategoryTheory.Bicategory.MonoidalHomomorphismSanity
