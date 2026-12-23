import Canon.Lemmas.DefectTQFT.Gray.ClosedBallLaws
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closed balls above, below and beside a sphere

In coherent bordisms, closed balls placed above and below a sphere commute, compose by stacking
and slide through product strips.  Closed balls themselves obey the interchange law, and
identities of balls up to rewritten ends are stated with `HEq`.

## Main results

* `DefectTQFT.GrayBordisms.IsCoherent.before_before`, `after_after`, `after_before`.
* `before_hcompStripRight`, `after_hcompStripRight`, `hcompStripRight_hcompStripRight`,
  `hcompStripRight_id`: balls and strips beside a strip.
* `hcompStripRight_after`: a ball beside a sphere can be stacked below it or above it.
* `vcompBalls_hcompBalls`: interchange of closed balls.
-/

universe w uc v u u₀

open CategoryTheory MonoidalCategory

namespace DefectTQFT.GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] {B : GrayBordisms.{w, uc, v, u, u₀} C}
  {a b : B.Obj} {f g h i : B.Hom₁ a b}

/-- A rewritten ball is the ball. -/
theorem castBall_heq {X Y X' Y' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    (u : 𝟙_ C ⟶ B.sphere X Y) : HEq (B.castBall hX hY u) u := by
  subst hX hY
  simp [castBall]

/-- Product balls on equal cells agree. -/
theorem idBall_heq {X X' : B.Hom₂ f g} (e : X = X') : HEq (B.idBall X) (B.idBall X') := by
  subst e; rfl

/-- Stacking respects rewritten ends. -/
theorem vcompBalls_heq {X Y W X' Y' W' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y') (hW : W = W')
    {u : 𝟙_ C ⟶ B.sphere X Y} {u' : 𝟙_ C ⟶ B.sphere X' Y'} (hu : HEq u u')
    {v : 𝟙_ C ⟶ B.sphere Y W} {v' : 𝟙_ C ⟶ B.sphere Y' W'} (hv : HEq v v') :
    HEq (B.vcompBalls u v) (B.vcompBalls u' v') := by
  subst hX hY hW; cases hu; cases hv; rfl

/-- Juxtaposition respects rewritten ends. -/
theorem hcompBalls_heq {X X' U U' : B.Hom₂ f g} {Y Y' V V' : B.Hom₂ g h} (hX : X = U)
    (hX' : X' = U') (hY : Y = V) (hY' : Y' = V') {p : 𝟙_ C ⟶ B.sphere X X'}
    {p' : 𝟙_ C ⟶ B.sphere U U'} (hp : HEq p p') {q : 𝟙_ C ⟶ B.sphere Y Y'}
    {q' : 𝟙_ C ⟶ B.sphere V V'} (hq : HEq q q') :
    HEq (B.hcompBalls p q) (B.hcompBalls p' q') := by
  subst hX hX' hY hY'; cases hp; cases hq; rfl

variable [BraidedCategory C]

/-- Moving a unit out of the middle, last unit in front. -/
theorem tensorμ_unit₁ (M : C) :
    ((λ_ M).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ (𝟙_ C) M (𝟙_ C) (𝟙_ C) =
      (λ_ (M ⊗ 𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ (M ⊗ 𝟙_ C)) := by
  simp only [tensorμ, braiding_tensorUnit_right]
  monoidal

/-- Moving a unit out of the middle, first unit in front. -/
theorem tensorμ_unit₀ (M : C) :
    ((ρ_ M).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ M (𝟙_ C) (𝟙_ C) (𝟙_ C) =
      (ρ_ (M ⊗ 𝟙_ C)).inv ≫ ((M ⊗ 𝟙_ C) ◁ (λ_ (𝟙_ C)).inv) := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

namespace IsCoherent

variable (hB : B.IsCoherent)
include hB

/-- Two vertical composites side by side are the juxtapositions stacked. -/
theorem vcomp_hcomp {A₁ A₂ B₁ B₂ : C} {X X' X'' : B.Hom₂ f g} {Y Y' Y'' : B.Hom₂ g h}
    (p₁ : A₁ ⟶ B.sphere X X') (p₂ : A₂ ⟶ B.sphere X' X'') (q₁ : B₁ ⟶ B.sphere Y Y')
    (q₂ : B₂ ⟶ B.sphere Y' Y'') :
    (((p₁ ⊗ₘ p₂) ≫ B.vcomp) ⊗ₘ ((q₁ ⊗ₘ q₂) ≫ B.vcomp)) ≫ B.hcomp =
      tensorμ A₁ A₂ B₁ B₂ ≫ (((p₁ ⊗ₘ q₁) ≫ B.hcomp) ⊗ₘ ((p₂ ⊗ₘ q₂) ≫ B.hcomp)) ≫ B.vcomp := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, hB.interchange, tensorμ_natural_assoc,
    tensorHom_comp_tensorHom_assoc]

/-- Interchange of closed balls. -/
theorem vcompBalls_hcompBalls {X X' X'' : B.Hom₂ f g} {Y Y' Y'' : B.Hom₂ g h}
    (u : 𝟙_ C ⟶ B.sphere X X') (u' : 𝟙_ C ⟶ B.sphere X' X'') (v : 𝟙_ C ⟶ B.sphere Y Y')
    (v' : 𝟙_ C ⟶ B.sphere Y' Y'') :
    B.vcompBalls (B.hcompBalls u v) (B.hcompBalls u' v') =
      B.hcompBalls (B.vcompBalls u u') (B.vcompBalls v v') := by
  simp only [vcompBalls, hcompBalls]
  rw [← tensorHom_comp_tensorHom (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).inv ((u ⊗ₘ u') ≫ B.vcomp),
    Category.assoc, hB.vcomp_hcomp, ← Category.assoc (_ ⊗ₘ _) (tensorμ _ _ _ _), tensorμ_unit₁]
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  monoidal

/-- Product balls side by side are the product ball. -/
theorem hcompBalls_idBall (X : B.Hom₂ f g) (Y : B.Hom₂ g h) :
    B.hcompBalls (B.idBall X) (B.idBall Y) = B.idBall (B.comp₂ X Y) :=
  hB.hcomp_idBall X Y

/-- Juxtaposition of closed balls is associative. -/
theorem hcompBalls_assoc {X X' : B.Hom₂ f g} {Y Y' : B.Hom₂ g h} {W W' : B.Hom₂ h i}
    (p : 𝟙_ C ⟶ B.sphere X X') (q : 𝟙_ C ⟶ B.sphere Y Y') (r : 𝟙_ C ⟶ B.sphere W W') :
    B.castBall (hB.comp₂_assoc X Y W) (hB.comp₂_assoc X' Y' W')
        (B.hcompBalls (B.hcompBalls p q) r) = B.hcompBalls p (B.hcompBalls q r) := by
  have e := hB.hcomp_assoc (X := X) (X' := X') (Y := Y) (Y' := Y') (W := W) (W' := W')
    (congrArg₂ B.sphere (hB.comp₂_assoc X Y W) (hB.comp₂_assoc X' Y' W'))
  calc _ = (λ_ _).inv ≫ ((λ_ _).inv ▷ _) ≫ ((p ⊗ₘ q) ⊗ₘ r) ≫ (B.hcomp ▷ _) ≫ B.hcomp ≫
        eqToHom (congrArg₂ B.sphere (hB.comp₂_assoc X Y W) (hB.comp₂_assoc X' Y' W')) := by
        simp only [castBall, hcompBalls, Category.assoc]
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]
    _ = (λ_ _).inv ≫ ((λ_ _).inv ▷ _) ≫ (α_ _ _ _).hom ≫ (p ⊗ₘ (q ⊗ₘ r)) ≫ (_ ◁ B.hcomp) ≫
        B.hcomp := by
        rw [e, associator_naturality_assoc]
    _ = (λ_ _).inv ≫ (_ ◁ (λ_ _).inv) ≫ (p ⊗ₘ (q ⊗ₘ r)) ≫ (_ ◁ B.hcomp) ≫ B.hcomp := by
        monoidal
    _ = _ := by
        simp only [hcompBalls]
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]

/-- An identity strip in front changes no closed ball. -/
theorem idBall_hcompBalls {X Y : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere X Y) :
    HEq (B.hcompBalls (B.idBall (B.id₂ f)) u) u := by
  refine (castBall_heq (hB.id_comp₂ X) (hB.id_comp₂ Y) _).symm.trans (heq_of_eq ?_)
  rw [castBall, hcompBalls, MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc,
    Category.assoc, hB.id_hcomp, leftUnitor_naturality]
  simp

/-- An identity strip behind changes no closed ball. -/
theorem hcompBalls_idBall_id {X Y : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere X Y) :
    HEq (B.hcompBalls u (B.idBall (B.id₂ g))) u := by
  refine (castBall_heq (hB.comp₂_id X) (hB.comp₂_id Y) _).symm.trans (heq_of_eq ?_)
  rw [castBall, hcompBalls, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
    Category.assoc, hB.hcomp_id, rightUnitor_naturality, ← unitors_equal]
  simp

/-- Two closed balls below stack. -/
theorem before_before {X Y Y' W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere Y Y')
    (v : 𝟙_ C ⟶ B.sphere X Y) :
    B.before (W := W) u ≫ B.before v = B.before (B.vcompBalls v u) := by
  calc _ = (λ_ _).inv ≫ (_ ◁ (λ_ _).inv) ≫ (v ⊗ₘ (u ▷ _)) ≫ (_ ◁ B.vcomp) ≫ B.vcomp := by
        simp only [before, leftUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = (λ_ _).inv ≫ (((λ_ _).inv ≫ (v ⊗ₘ u)) ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ B.vcomp) ≫
        B.vcomp := by monoidal
    _ = _ := by
        rw [← hB.vcomp_assoc, ← comp_whiskerRight_assoc, Category.assoc]
        rfl

/-- Two closed balls above stack. -/
theorem after_after {X Y W V : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere Y W)
    (v : 𝟙_ C ⟶ B.sphere W V) :
    B.after (X := X) u ≫ B.after v = B.after (B.vcompBalls u v) := by
  calc _ = (ρ_ _).inv ≫ ((ρ_ _).inv ▷ _) ≫ ((_ ◁ u) ⊗ₘ v) ≫ (B.vcomp ▷ _) ≫ B.vcomp := by
        simp only [after, rightUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = (ρ_ _).inv ≫ (_ ◁ ((λ_ _).inv ≫ (u ⊗ₘ v))) ≫ (α_ _ _ _).inv ≫ (B.vcomp ▷ _) ≫
        B.vcomp := by monoidal
    _ = _ := by
        rw [hB.vcomp_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Category.assoc]
        rfl

/-- A closed ball above and one below commute. -/
theorem after_before {X Y U W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere Y W)
    (v : 𝟙_ C ⟶ B.sphere U X) : B.after u ≫ B.before v = B.before v ≫ B.after u := by
  calc _ = (λ_ _).inv ≫ (_ ◁ (ρ_ _).inv) ≫ (v ⊗ₘ (_ ◁ u)) ≫ (_ ◁ B.vcomp) ≫ B.vcomp := by
        simp only [before, after, leftUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = (λ_ _).inv ≫ (_ ◁ (ρ_ _).inv) ≫ (α_ _ _ _).inv ≫ ((v ▷ _) ⊗ₘ u) ≫ (α_ _ _ _).hom ≫
        (_ ◁ B.vcomp) ≫ B.vcomp := by
        rw [← tensorHom_id, associator_naturality_assoc, Iso.inv_hom_id_assoc, id_tensorHom]
    _ = (ρ_ _).inv ≫ ((λ_ _).inv ▷ _) ≫ ((v ▷ _) ⊗ₘ u) ≫ (α_ _ _ _).hom ≫ (_ ◁ B.vcomp) ≫
        B.vcomp := by monoidal
    _ = _ := by
        rw [← hB.vcomp_assoc]
        simp only [before, after, rightUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]

/-- A product ball below changes nothing. -/
theorem before_idBall (X Y : B.Hom₂ f g) : B.before (W := Y) (B.idBall X) = 𝟙 _ := by
  rw [before, hB.id_vcomp, Iso.inv_hom_id]

/-- A product ball above changes nothing. -/
theorem after_idBall (X Y : B.Hom₂ f g) : B.after (X := X) (B.idBall Y) = 𝟙 _ := by
  rw [after, hB.vcomp_id, Iso.inv_hom_id]

/-- Rewriting the ends of a sphere stacks rewritten product balls on both sides. -/
theorem eqToHom_eq_before_after {X X' Y Y' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    (e : B.sphere X Y = B.sphere X' Y') :
    eqToHom e = B.before (B.castBall hX rfl (B.idBall X)) ≫
      B.after (B.castBall rfl hY (B.idBall Y)) := by
  subst hX hY
  simp [castBall, hB.before_idBall, hB.after_idBall]

/-- A closed ball below, then a strip, is the strip, then the ball with the strip below. -/
theorem before_hcompStripRight {X Y W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere X Y) (Q : B.Hom₂ g h) :
    B.before (W := W) u ≫ B.hcompStripRight Q =
      B.hcompStripRight Q ≫ B.before (B.hcompBalls u (B.idBall Q)) := by
  have hQ : B.idBall Q = (λ_ _).inv ≫ (B.idBall Q ⊗ₘ B.idBall Q) ≫ B.vcomp :=
    (hB.vcompBalls_idBall (B.idBall Q)).symm
  calc _ = (ρ_ _).inv ≫ (B.before u ⊗ₘ B.idBall Q) ≫ B.hcomp := by
        simp only [hcompStripRight, rightUnitor_inv_naturality_assoc, tensorHom_def,
          Category.assoc]
    _ = (ρ_ _).inv ≫ ((λ_ _).inv ⊗ₘ (λ_ _).inv) ≫ tensorμ _ _ _ _ ≫
          (((u ⊗ₘ B.idBall Q) ≫ B.hcomp) ⊗ₘ ((𝟙 _ ⊗ₘ B.idBall Q) ≫ B.hcomp)) ≫ B.vcomp := by
        rw [← hB.vcomp_hcomp, tensorHom_comp_tensorHom_assoc, ← hQ, tensorHom_id]
        rfl
    _ = (ρ_ _).inv ≫ ((_ ◁ B.idBall Q) ≫ B.hcomp) ≫ (λ_ _).inv ≫
          (B.hcompBalls u (B.idBall Q) ▷ _) ≫ B.vcomp := by
        rw [← Category.assoc (_ ⊗ₘ _) (tensorμ _ _ _ _), tensorμ_unit₁]
        simp only [hcompBalls, Category.assoc, leftUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = _ := by simp only [hcompStripRight, before, Category.assoc]

/-- A closed ball above, then a strip, is the strip, then the ball with the strip above. -/
theorem after_hcompStripRight {X Y W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere Y W) (Q : B.Hom₂ g h) :
    B.after (X := X) u ≫ B.hcompStripRight Q =
      B.hcompStripRight Q ≫ B.after (B.hcompBalls u (B.idBall Q)) := by
  have hQ : B.idBall Q = (λ_ _).inv ≫ (B.idBall Q ⊗ₘ B.idBall Q) ≫ B.vcomp :=
    (hB.vcompBalls_idBall (B.idBall Q)).symm
  calc _ = (ρ_ _).inv ≫ (B.after u ⊗ₘ B.idBall Q) ≫ B.hcomp := by
        simp only [hcompStripRight, rightUnitor_inv_naturality_assoc, tensorHom_def,
          Category.assoc]
    _ = (ρ_ _).inv ≫ ((ρ_ _).inv ⊗ₘ (λ_ _).inv) ≫ tensorμ _ _ _ _ ≫
          (((𝟙 _ ⊗ₘ B.idBall Q) ≫ B.hcomp) ⊗ₘ ((u ⊗ₘ B.idBall Q) ≫ B.hcomp)) ≫ B.vcomp := by
        rw [← hB.vcomp_hcomp, tensorHom_comp_tensorHom_assoc, ← hQ, id_tensorHom]
        rfl
    _ = (ρ_ _).inv ≫ ((_ ◁ B.idBall Q) ≫ B.hcomp) ≫ (ρ_ _).inv ≫
          (_ ◁ B.hcompBalls u (B.idBall Q)) ≫ B.vcomp := by
        rw [← Category.assoc (_ ⊗ₘ _) (tensorμ _ _ _ _), tensorμ_unit₀]
        simp only [hcompBalls, Category.assoc, rightUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = _ := by simp only [hcompStripRight, after, Category.assoc]

/-- A ball beside a sphere can be stacked above it or below it. -/
theorem hcompStripRight_after {X X' : B.Hom₂ f g} {V W : B.Hom₂ g h}
    (u : 𝟙_ C ⟶ B.sphere V W) :
    B.hcompStripRight (X := X) (X' := X') V ≫ B.after (B.hcompBalls (B.idBall X') u) =
      B.hcompStripRight W ≫ B.before (B.hcompBalls (B.idBall X) u) := by
  have h₁ := hB.idBall_vcompBalls u
  have h₂ := hB.vcompBalls_idBall u
  simp only [vcompBalls] at h₁ h₂
  have e₁ : B.after (X := X) (B.idBall X') = 𝟙 _ := hB.after_idBall X X'
  have e₂ : B.before (W := X') (B.idBall X) = 𝟙 _ := hB.before_idBall X X'
  simp only [after, before] at e₁ e₂
  trans (ρ_ _).inv ≫ (_ ◁ u) ≫ B.hcomp
  · calc _ = (ρ_ _).inv ≫ ((ρ_ _).inv ⊗ₘ (λ_ _).inv) ≫ tensorμ _ _ _ _ ≫
          (((𝟙 _ ⊗ₘ B.idBall V) ≫ B.hcomp) ⊗ₘ ((B.idBall X' ⊗ₘ u) ≫ B.hcomp)) ≫ B.vcomp := by
          simp only [hcompStripRight, after, hcompBalls,
            ← Category.assoc (_ ⊗ₘ _) (tensorμ _ _ _ _), tensorμ_unit₀, Category.assoc,
            rightUnitor_inv_naturality_assoc]
          simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, Category.comp_id]
      _ = _ := by
          rw [← hB.vcomp_hcomp, tensorHom_comp_tensorHom_assoc, id_tensorHom, h₁, e₁,
            id_tensorHom]
  · calc _ = (ρ_ _).inv ≫ ((λ_ _).inv ⊗ₘ (λ_ _).inv) ≫ tensorμ _ _ _ _ ≫
          (((B.idBall X ⊗ₘ u) ≫ B.hcomp) ⊗ₘ ((𝟙 _ ⊗ₘ B.idBall W) ≫ B.hcomp)) ≫ B.vcomp := by
          rw [← hB.vcomp_hcomp, tensorHom_comp_tensorHom_assoc, tensorHom_id, h₂, e₂,
            id_tensorHom]
      _ = _ := by
          simp only [hcompStripRight, before, hcompBalls,
            ← Category.assoc (_ ⊗ₘ _) (tensorμ _ _ _ _), tensorμ_unit₁, Category.assoc,
            leftUnitor_inv_naturality_assoc]
          simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, Category.comp_id]

/-- A strip of an identity rewrites the ends. -/
theorem hcompStripRight_id (X Y : B.Hom₂ f g) :
    B.hcompStripRight (X := X) (X' := Y) (B.id₂ g) =
      B.before (B.castBall (hB.comp₂_id X).symm rfl (B.idBall X)) ≫
        B.after (B.castBall rfl (hB.comp₂_id Y).symm (B.idBall Y)) := by
  have e := congrArg₂ B.sphere (hB.comp₂_id X) (hB.comp₂_id Y)
  rw [← hB.eqToHom_eq_before_after _ _ e.symm, ← cancel_mono (eqToHom e)]
  simp [hcompStripRight, hB.hcomp_id e]

/-- Two strips on the right are the strip of the composite. -/
theorem hcompStripRight_hcompStripRight {X Y : B.Hom₂ f g} (Q : B.Hom₂ g h) (R : B.Hom₂ h i) :
    B.hcompStripRight (X := X) (X' := Y) Q ≫ B.hcompStripRight R =
      B.hcompStripRight (B.comp₂ Q R) ≫
        B.before (B.castBall (hB.comp₂_assoc X Q R).symm rfl (B.idBall _)) ≫
          B.after (B.castBall rfl (hB.comp₂_assoc Y Q R).symm (B.idBall _)) := by
  have e := congrArg₂ B.sphere (hB.comp₂_assoc X Q R) (hB.comp₂_assoc Y Q R)
  rw [← hB.eqToHom_eq_before_after _ _ e.symm, ← cancel_mono (eqToHom e)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  calc _ = (ρ_ _).inv ≫ ((ρ_ _).inv ▷ _) ≫ ((_ ◁ B.idBall Q) ⊗ₘ B.idBall R) ≫ (B.hcomp ▷ _) ≫
        B.hcomp ≫ eqToHom e := by
        simp only [hcompStripRight, Category.assoc, rightUnitor_inv_naturality_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = (ρ_ _).inv ≫ (_ ◁ ((λ_ _).inv ≫ (B.idBall Q ⊗ₘ B.idBall R))) ≫ (_ ◁ B.hcomp) ≫
        B.hcomp := by
        rw [hB.hcomp_assoc e]
        monoidal
    _ = _ := by
        rw [← whiskerLeft_comp_assoc, Category.assoc, hB.hcomp_idBall]
        rfl

end IsCoherent

end DefectTQFT.GrayBordisms
