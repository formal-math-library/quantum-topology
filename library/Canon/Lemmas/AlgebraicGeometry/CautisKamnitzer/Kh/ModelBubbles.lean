/-
The dots at bubbles at objects made by caps.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubblePoint
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TurnBubble

/-!
# The dots at bubbles at objects made by caps

The objects made by caps from the shifts of the point are bounded coherent, are stable under
shifts and twists and have no maps to their shifts down.  For dots that caps and crossings carry
and that are not zero at the cap of the point, the dot of every bubble at such an object links its
ends: the circle slides to the left end and from there below the last cap.

## Main definitions

* `CautisKamnitzer.IsCapModel`
* `CautisKamnitzer.IsBubbleDots`

## Main results

* `CautisKamnitzer.IsCapModel.hasNoNegativeHom`
* `CautisKamnitzer.IsBubbleDots.linksEnds`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace CautisKamnitzer

attribute [local instance] wordOrder

/-- An exchange equation makes the image of one morphism a copy of the other. -/
def arrowIsoOfExchange {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {X Y : C} (f : X ⟶ Y)
    {Z : D} (σ : F.obj Y ≅ Z) {g : F.obj X ⟶ Z} (h : F.map f ≫ σ.hom = g) :
    F.mapArrow.obj (Arrow.mk f) ≅ Arrow.mk g :=
  Arrow.isoMk' (F.map f) g (Iso.refl _) σ ((Category.id_comp _).trans h.symm)

/-- Isomorphic objects have isomorphic values of a natural transformation of endofunctors. -/
def natTransArrowIso {C : Type*} [Category* C] {S : C ⥤ C} (θ : 𝟭 C ⟶ S) {A B : C} (e : A ≅ B) :
    Arrow.mk (θ.app A) ≅ Arrow.mk (θ.app B) :=
  Arrow.isoMk' _ _ e (S.mapIso e) (θ.naturality e.hom)

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The objects made by caps alone from the shifts and twists of the point. -/
inductive IsCapModel :
    ∀ (n : ℕ) (hn : n ≤ N), DerivedCategory (chartDiagram hn 2 w).Modules → Prop
  | point {s t : ℤ} {X : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} :
      Nonempty (X ≅ pointObject w N s t) → IsCapModel 0 (Nat.zero_le N) X
  | cap {n : ℕ} {hn : n ≤ N} {hn₂ : n + 2 ≤ N} {j : Fin (n + 1)}
      {X : DerivedCategory (chartDiagram hn 2 w).Modules}
      {Y : DerivedCategory (chartDiagram hn₂ 2 w).Modules} :
      IsCapModel n hn X → Nonempty (Y ≅ (capTransform w hn hn₂ j).obj X) →
        IsCapModel (n + 2) hn₂ Y

variable {w}

theorem IsCapModel.isBoundedCoherent {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) :
    GradedRingDiagram.isBoundedCoherent _ X := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact ObjectProperty.prop_of_iso _ e.symm (isBoundedCoherent_shiftTwist_unit w _ _)
  | cap _ e ih =>
    obtain ⟨e⟩ := e
    exact ObjectProperty.prop_of_iso _ e.symm (isBoundedCoherent_capTransform w _ _ _ ih)

/-- **Objects made by caps have no maps to their shifts down.** -/
theorem IsCapModel.hasNoNegativeHom {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) :
    HasNoNegativeHom X := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact ((hasNoNegativeHom_single _).shiftTwist _ _).of_iso e.symm
  | cap hX e ih =>
    obtain ⟨e⟩ := e
    exact (ih.capTransform _ _ _ hX.isBoundedCoherent).of_iso e.symm

/-- Shifts and twists keep them. -/
theorem IsCapModel.shiftTwist {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X) (a b : ℤ) :
    IsCapModel w n hn (((chartDiagram hn 2 w).shiftTwist a b).obj X) := by
  induction h with
  | point e =>
    obtain ⟨e⟩ := e
    exact .point ⟨(GradedRingDiagram.shiftTwist _ a b).mapIso e ≪≫
      (shiftTwistAddIso _ rfl rfl).app _⟩
  | cap _ e ih =>
    obtain ⟨e⟩ := e
    exact .cap ih ⟨(GradedRingDiagram.shiftTwist _ a b).mapIso e ≪≫
      ((kernelTransformShiftTwistIso w _ a b).app _).symm⟩

variable (w) in
/-- What is asked of a family of dots on the rows that fit. -/
structure IsBubbleDots (θ : ∀ (n : ℕ) (hn : n < N), ℕ →
    (𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le)) : Prop where
  /-- A cap carries the dot at the left end. -/
  cap {n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (j : Fin (n + 1)) : 1 ≤ j.val →
    ∀ A, GradedRingDiagram.isBoundedCoherent _ A →
      Nonempty ((capTransform w hn.le hn₂.le j).mapArrow.obj (Arrow.mk ((θ n hn 0).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ 0).app ((capTransform w hn.le hn₂.le j).obj A)))
  /-- A crossing carries the dot on its left, or moves that at its right end one to the left. -/
  crossing {n : ℕ} (hn₂ : n + 2 < N) {i : ℕ} (hi : i < n) :
    ∀ A, GradedRingDiagram.isBoundedCoherent _ A →
      Nonempty ((kernelTransform w (crossingKernel w hn₂.le (crossingType false false false)
          ⟨i + 1, by omega⟩)).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ i).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ i).app ((kernelTransform w (crossingKernel w hn₂.le
          (crossingType false false false) ⟨i + 1, by omega⟩)).obj A))) ∧
      Nonempty ((kernelTransform w (crossingKernel w hn₂.le (crossingType true false true)
          ⟨i, by omega⟩)).mapArrow.obj (Arrow.mk ((θ (n + 2) hn₂ (i + 1)).app A)) ≅
        Arrow.mk ((θ (n + 2) hn₂ i).app ((kernelTransform w (crossingKernel w hn₂.le
          (crossingType true false true) ⟨i, by omega⟩)).obj A)))
  /-- The dot is not zero at the cap of the point. -/
  point (hn₂ : 0 + 2 < N) (s t : ℤ) : (θ (0 + 2) hn₂ 0).app
    ((capTransform w (Nat.zero_le N) hn₂.le 0).obj (pointObject w N s t)) ≠ 0

variable {θ : ∀ (n : ℕ) (hn : n < N), ℕ →
  (𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le)}

/-- The dot at the circle of a bubble, pushed through its cup. -/
abbrev bubbleDot (θ : ∀ (n : ℕ) (hn : n < N), ℕ →
      (𝟭 (DerivedCategory (chartDiagram hn.le 2 w).Modules) ⟶ dotTwistShift w hn.le))
    {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 < N) (i : Fin (n + 1))
    (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Arrow (DerivedCategory (chartDiagram hn 2 w).Modules) :=
  (cupTransform w hn₂.le hn i).mapArrow.obj
    (Arrow.mk ((θ (n + 2) hn₂ i).app ((capTransform w hn hn₂.le i).obj X)))

/-- Isomorphic objects have one bubble. -/
def bubbleDotIso {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 < N) (i : Fin (n + 1))
    {X X' : DerivedCategory (chartDiagram hn 2 w).Modules} (e : X ≅ X') :
    bubbleDot θ hn hn₂ i X ≅ bubbleDot θ hn hn₂ i X' :=
  (cupTransform w hn₂.le hn i).mapArrow.mapIso
    (natTransArrowIso (θ (n + 2) hn₂ i) ((capTransform w hn hn₂.le i).mapIso e))

/-- **The dot of every bubble at an object made by caps links its ends.** -/
theorem IsBubbleDots.linksEnds (hθ : IsBubbleDots w θ) {n : ℕ} {hn : n ≤ N}
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsCapModel w n hn X)
    (hn₂ : n + 2 < N) : ∀ i : Fin (n + 1), LinksEnds (dotTwistShift w hn) (bubbleDot θ hn hn₂ i X)
      (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X) := by
  suffices H : LinksEnds (dotTwistShift w hn) (bubbleDot θ hn hn₂ ⟨0, Nat.succ_pos n⟩ X)
      (((chartDiagram hn 2 w).shiftTwist 1 (-1)).obj X)
      (((chartDiagram hn 2 w).shiftTwist (-1) 1).obj X) by
    rintro ⟨i, hi⟩
    induction i with
    | zero => exact H
    | succ i ih =>
      obtain ⟨e⟩ := nonempty_bubbleArrow_slide w hn hn₂.le (show i < n by omega) (θ (n + 2) hn₂)
        (fun A hA => isBoundedCoherent_dotTwistShift w hn₂.le hA) h.isBoundedCoherent
        (hθ.crossing hn₂ (by omega))
      exact (ih (by omega)).of_iso e
  induction h with
  | @point s t X e =>
    obtain ⟨e⟩ := e
    exact ((linksEnds_circlePoint w hn₂.le s t (hθ.point hn₂ s t)).of_iso
      (bubbleDotIso _ hn₂ _ e.symm)).of_ends ((shiftTwist _ 1 (-1)).mapIso e.symm)
        ((shiftTwist _ (-1) 1).mapIso e.symm)
  | @cap m hm hm₂ j X Y hX e ih =>
    obtain ⟨e⟩ := e
    let C := capTransform w hm hm₂ j
    obtain ⟨u⟩ := nonempty_capTransform_capTransform w hm hm₂ hn₂.le ⟨0, Nat.succ_pos m⟩ j
      (Nat.zero_le _) X
    obtain ⟨d⟩ := nonempty_cupTransform_capTransform_natural w hm hm₂ hn₂.le j
    obtain ⟨c⟩ := hθ.cap (show m + 2 < N by omega) hn₂ ⟨j.val + 2, by omega⟩ (Nat.succ_pos _)
      ((capTransform w hm hm₂ ⟨0, Nat.succ_pos m⟩).obj X)
      (isBoundedCoherent_capTransform w hm hm₂ _ hX.isBoundedCoherent)
    refine (((ih (show m + 2 < N by omega)).map C
      ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hm 2 w)
        (chartDiagram hm₂ 2 w)).app (capKernel w hm hm₂ j))).of_iso ?_).of_ends
      ((kernelTransformShiftTwistIso w _ 1 (-1)).app X ≪≫ (shiftTwist _ 1 (-1)).mapIso e.symm)
      ((kernelTransformShiftTwistIso w _ (-1) 1).app X ≪≫ (shiftTwist _ (-1) 1).mapIso e.symm)
    let U := cupTransform w hn₂.le hm₂ ⟨0, Nat.succ_pos _⟩
    let f := Arrow.mk ((θ (m + 2) (show m + 2 < N by omega) 0).app
      ((capTransform w hm hm₂ ⟨0, Nat.succ_pos m⟩).obj X))
    let g := c ≪≫ natTransArrowIso (θ (m + 2 + 2) hn₂ 0) u
    let c' : (capTransform w hm₂ hn₂.le ⟨j.val + 2, by omega⟩ ⋙ U).mapArrow.obj f ≅
        bubbleDot θ hm₂ hn₂ ⟨0, Nat.succ_pos _⟩ ((capTransform w hm hm₂ j).obj X) :=
      U.mapArrow.mapIso g
    let d' : C.mapArrow.obj (bubbleDot θ hm (show m + 2 < N by omega) ⟨0, Nat.succ_pos m⟩ X) ≅
        bubbleDot θ hm₂ hn₂ ⟨0, Nat.succ_pos _⟩ ((capTransform w hm hm₂ j).obj X) :=
      (((Functor.mapArrowFunctor _ _).mapIso d).app f).symm ≪≫ c'
    exact d' ≪≫ bubbleDotIso hm₂ hn₂ ⟨0, Nat.succ_pos _⟩ e.symm

end CautisKamnitzer

end
