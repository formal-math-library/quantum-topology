import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.CircleTurnings
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamSplitClass
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamSqueeze

/-!
# Pairs of pants as whiskered saddles

Let `f` and `f₁` be bordisms out of an empty manifold and `g` one into it, with connected seams. A
framed class from two circles `f ≫ g` and `f₁ ≫ g` to `f ≫ L ≫ g` whose oriented class is that of
a whiskered middle is, below turnings of the two circles, a whiskering of a class over the middle.
The same holds in the other direction, above turnings.

## Main results

* `CobordismLow.exists_product_factor`: two circles to one.
* `CobordismLow.exists_coproduct_factor`: one circle to two.
-/

open Set Topology Filter CategoryTheory

noncomputable section

namespace CobordismLow

open FramedBordism

variable {X Y Z : FramedPoints}

/-- Horizontal composition with an identity commutes with equalities of the middle. -/
theorem hcomp_id_eqToHom_conj {P : Canon.MooreBordism X.orientedPoints Y.orientedPoints}
    {A A' B B' : Canon.MooreBordism Y.orientedPoints Z.orientedPoints} (h : A = A') (t : A' ⟶ B')
    (h' : B' = B) :
    Canon.TwoCell.hcomp (𝟙 P) (eqToHom h ≫ t ≫ eqToHom h') =
      eqToHom (congrArg P.comp h) ≫ Canon.TwoCell.hcomp (𝟙 P) t ≫
        eqToHom (congrArg P.comp h') := by
  subst h h'
  simp

/-- Whiskering a conjugate by equalities on the left. -/
theorem whiskerLeft_eqToHom_conj (M : FramedBordism X Y) {N N₁ N₁' N' : FramedBordism Y Z}
    (h : N = N₁) (a : N₁ ⟶ N₁') (h' : N₁' = N') :
    (FramedTwoCell.whiskerLeft M (eqToHom h ≫ a ≫ eqToHom h') : M.comp N ⟶ M.comp N') =
      eqToHom (congrArg M.comp h) ≫ (FramedTwoCell.whiskerLeft M a : _ ⟶ _) ≫
        eqToHom (congrArg M.comp h') := by
  subst h h'
  simp

variable {f f₁ : FramedBordism X Y} {g : FramedBordism Y X} {L : FramedBordism Y Y}

/-- The bordisms behind two circles, regrouped around the middle. -/
theorem comp_middle_eq :
    f.comp ((g.comp f₁).comp g) = (f.comp g).comp (f₁.comp g) := by
  simp [FramedBordism.comp_assoc]

/-- The oriented bordism of two circles, regrouped around the middle. -/
theorem oriented_comp_middle :
    ((f.comp g).comp (f₁.comp g)).oriented =
      f.oriented.comp ((g.comp f₁).oriented.comp g.oriented) := by
  rw [← comp_middle_eq, oriented_comp f, oriented_comp (g.comp f₁)]

/-- The oriented bordism of a circle with a middle inserted. -/
theorem oriented_comp_line :
    (f.comp (L.comp g)).oriented = f.oriented.comp (L.oriented.comp g.oriented) := by
  rw [oriented_comp f, oriented_comp L]

variable (hX : X.carrier = ∅) (hf₁ : 0 < f₁.length)
  (hconnf : ∀ η > 0, IsPreconnected
    {y : ℝ × Ambient | ((0 : ℝ), y) ∈ f.toSurface.carrier ∧ y.1 ∈ Iio (f.length + η)})
  (hconng : ∀ (a : ℝ), ∀ η > 0, IsPreconnected {y : ℝ × Ambient |
    ((0 : ℝ), y) ∈ (g.toSurface.translate 0 a).carrier ∧ y.1 ∈ Ioi (a - η)})
  (hL : L.length = (g.comp f₁).length)

include hX hf₁ hconnf hconng hL

/-- A class from two circles to one over a whiskered middle is, below turnings of the circles, a
whiskering of a class over the middle. -/
theorem exists_product_factor (x : (f.comp g).comp (f₁.comp g) ⟶ f.comp (L.comp g))
    (s : (g.comp f₁).oriented ⟶ L.oriented)
    (hx : FramedTwoCell.oriented x = eqToHom oriented_comp_middle ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) (Canon.TwoCell.hcomp s (𝟙 g.oriented)) ≫
        eqToHom oriented_comp_line.symm) :
    ∃ (k l : ℤ) (m : g.comp f₁ ⟶ L), FramedTwoCell.oriented m = s ∧
      (FramedTwoCell.whiskerLeft (f.comp g) (rotationHom hX hX (f₁.comp g) l) : _ ⟶ _) ≫
        (FramedTwoCell.whiskerRight (rotationHom hX hX (f.comp g) k) (f₁.comp g) : _ ⟶ _) ≫ x =
      eqToHom comp_middle_eq.symm ≫
        (FramedTwoCell.whiskerLeft f (FramedTwoCell.whiskerRight m g) : _ ⟶ _) := by
  obtain ⟨η₀, hη₀, hR⟩ := exists_isSeamTurning_whiskerRight hX f g (f₁.comp g)
  obtain ⟨η₁, hη₁, hR'⟩ := exists_isSeamTurning_whiskerLeft hX g f₁ hf₁
  have h₁ : f.comp ((g.comp f₁).comp g) = (f.comp g).comp (f₁.comp g) := comp_middle_eq
  have h₂ : (g.comp f₁).comp g = g.comp (f₁.comp g) := g.comp_assoc f₁ g
  obtain ⟨k, m₁, hm₁, hk⟩ := exists_whiskerLeft_below hη₀ (fun η hη ↦ hconnf η hη.1)
    (fun η hη ↦ (hR η hη).congr h₁) (eqToHom h₁ ≫ x)
    (eqToHom ((g.comp f₁).oriented_comp g) ≫ Canon.TwoCell.hcomp s (𝟙 g.oriented) ≫
      eqToHom (L.oriented_comp g).symm) (by
      rw [hcomp_id_eqToHom_conj,
        show FramedTwoCell.oriented (eqToHom h₁ ≫ x) = _ ≫ FramedTwoCell.oriented x from
          FramedTwoCell.oriented_vcomp _ _, FramedTwoCell.oriented_eqToHom, hx]
      simp)
  obtain ⟨σ, η₂, hη₂, hσs, hσ⟩ :=
    exists_rep_agreeOn_afterTime (show L.oriented.length = (g.comp f₁).oriented.length from hL)
      (show 0 < g.length + f₁.length by linarith [g.length_nonneg]) s
  obtain ⟨l, m, hm, hl⟩ := exists_whiskerRight_below hL hη₁ (fun η hη ↦ hconng _ η hη.1)
    (fun η hη ↦ (hR' η hη).congr h₂) m₁ s hη₂ hσs hσ hm₁
  refine ⟨k, l, m, hm, ?_⟩
  replace hk : (eqToHom h₁ ≫
      (FramedTwoCell.whiskerRight (rotationHom hX hX (f.comp g) k) (f₁.comp g) : _ ⟶ _) ≫
      eqToHom h₁.symm) ≫ eqToHom h₁ ≫ x = (FramedTwoCell.whiskerLeft f m₁ : _ ⟶ _) := hk
  have key : @Eq (f.comp ((g.comp f₁).comp g) ⟶ f.comp (L.comp g))
      (FramedTwoCell.whiskerLeft f (FramedTwoCell.whiskerRight m g))
      ((FramedTwoCell.whiskerLeft f (eqToHom h₂ ≫
        (FramedTwoCell.whiskerLeft g (rotationHom hX hX (f₁.comp g) l) : _ ⟶ _) ≫
          eqToHom h₂.symm : (g.comp f₁).comp g ⟶ (g.comp f₁).comp g) : _ ⟶ _) ≫
            (FramedTwoCell.whiskerLeft f m₁ : _ ⟶ _)) := by
    rw [← hl]
    exact FramedTwoCell.whiskerLeft_vcomp _ _ _
  rw [key, whiskerLeft_eqToHom_conj, ← hk, FramedTwoCell.comp_whiskerLeft]
  simp

/-- A class from one circle to two over a whiskered middle is, above turnings of the circles, a
whiskering of a class over the middle. -/
theorem exists_coproduct_factor (x : f.comp (L.comp g) ⟶ (f.comp g).comp (f₁.comp g))
    (s : L.oriented ⟶ (g.comp f₁).oriented)
    (hx : FramedTwoCell.oriented x = eqToHom oriented_comp_line ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) (Canon.TwoCell.hcomp s (𝟙 g.oriented)) ≫
        eqToHom oriented_comp_middle.symm) :
    ∃ (k l : ℤ) (m : L ⟶ g.comp f₁), FramedTwoCell.oriented m = s ∧
      x ≫ (FramedTwoCell.whiskerRight (rotationHom hX hX (f.comp g) k) (f₁.comp g) : _ ⟶ _) ≫
        (FramedTwoCell.whiskerLeft (f.comp g) (rotationHom hX hX (f₁.comp g) l) : _ ⟶ _) =
      (FramedTwoCell.whiskerLeft f (FramedTwoCell.whiskerRight m g) : _ ⟶ _) ≫
        eqToHom comp_middle_eq := by
  obtain ⟨η₀, hη₀, hR⟩ := exists_isSeamTurning_whiskerRight hX f g (f₁.comp g)
  obtain ⟨η₁, hη₁, hR'⟩ := exists_isSeamTurning_whiskerLeft hX g f₁ hf₁
  have h₁ : f.comp ((g.comp f₁).comp g) = (f.comp g).comp (f₁.comp g) := comp_middle_eq
  have h₂ : (g.comp f₁).comp g = g.comp (f₁.comp g) := g.comp_assoc f₁ g
  obtain ⟨k, m₁, hm₁, hk⟩ := exists_whiskerLeft_above hη₀ (fun η hη ↦ hconnf η hη.1)
    (fun η hη ↦ (hR η hη).congr h₁) (x ≫ eqToHom h₁.symm)
    (eqToHom (L.oriented_comp g) ≫ Canon.TwoCell.hcomp s (𝟙 g.oriented) ≫
      eqToHom ((g.comp f₁).oriented_comp g).symm) (by
      rw [hcomp_id_eqToHom_conj,
        show FramedTwoCell.oriented (x ≫ eqToHom h₁.symm) = FramedTwoCell.oriented x ≫ _ from
          FramedTwoCell.oriented_vcomp _ _, FramedTwoCell.oriented_eqToHom, hx]
      simp)
  obtain ⟨σ, η₂, hη₂, hσs, hσ⟩ := exists_rep_agreeOn_afterTime
    (show (g.comp f₁).oriented.length = L.oriented.length from hL.symm)
    (show 0 < L.length by rw [hL, length_comp]; linarith [g.length_nonneg]) s
  obtain ⟨l, m, hm, hl⟩ := exists_whiskerRight_above hL.symm hη₁ (fun η hη ↦ hconng _ η hη.1)
    (fun η hη ↦ hL.symm ▸ (hR' η hη).congr h₂) m₁ s hη₂ hσs hσ hm₁
  refine ⟨k, l, m, hm, ?_⟩
  replace hk : (x ≫ eqToHom h₁.symm) ≫ eqToHom h₁ ≫
      (FramedTwoCell.whiskerRight (rotationHom hX hX (f.comp g) k) (f₁.comp g) : _ ⟶ _) ≫
      eqToHom h₁.symm = (FramedTwoCell.whiskerLeft f m₁ : _ ⟶ _) := hk
  have key : @Eq (f.comp (L.comp g) ⟶ f.comp ((g.comp f₁).comp g))
      (FramedTwoCell.whiskerLeft f (FramedTwoCell.whiskerRight m g))
      ((FramedTwoCell.whiskerLeft f m₁ : _ ⟶ _) ≫ (FramedTwoCell.whiskerLeft f (eqToHom h₂ ≫
        (FramedTwoCell.whiskerLeft g (rotationHom hX hX (f₁.comp g) l) : _ ⟶ _) ≫
          eqToHom h₂.symm : (g.comp f₁).comp g ⟶ (g.comp f₁).comp g) : _ ⟶ _)) := by
    rw [← hl]
    exact FramedTwoCell.whiskerLeft_vcomp _ _ _
  rw [key, whiskerLeft_eqToHom_conj, ← hk, FramedTwoCell.comp_whiskerLeft]
  simp

end CobordismLow
