/-
Images of dual pairs and adjoint evaluations under monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Images of dual pairs under monoidal homomorphisms

A monoidal homomorphism `H` carries a 1-cell `e : X ⊗ Y ⟶ I` to `χ ≫ H e ≫ ι•` and a 1-cell
`c : I ⟶ X ⊗ Y` to `ι ≫ H c ≫ χ•`.  The zigzag composites of the images are isomorphic to the
images of the zigzag composites, a pasting of five squares of constraints of `H`; the images of
1-cells with all adjoints have all adjoints, and the comparison 2-cells of the images of two
adjoint 1-cells are mates of each other.

## Main results

* `HasAllAdjoints.map`, `HasAllAdjoints.hom`: pseudofunctors preserve 1-cells with all adjoints,
  and equivalences have all adjoints.
* `Bicategory.mateEquiv_comp_equivalences`: for a composite with adjoint equivalences, the
  counits of the equivalences are mates of each other.
* `MonoidalHomomorphism.mapDualPair`: the image of a dual pair, with the cusp 2-cells carried over.
* `MonoidalHomomorphism.mapEvAdjunction`: the adjunction between the images of adjoint 1-cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The 1-cell of an adjoint equivalence is left adjoint to its inverse. -/
def Equivalence.homAdj {a b : B} (e : a ≌ b) : e.hom ⊣ e.inv where
  unit := e.unit.hom
  counit := e.counit.hom
  left_triangle := e.left_triangle_hom
  right_triangle := e.right_triangle_hom

/-- The inverses of the counit and of the unit of an adjoint equivalence satisfy the first
triangle identity. -/
theorem Equivalence.invLeftTriangle {a b : B} (e : a ≌ b) :
    leftZigzag e.counit.inv e.unit.inv = (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
  have h := congrArg Iso.inv e.right_triangle
  simp [rightZigzagIso, leftZigzag, bicategoricalIsoComp, bicategoricalComp] at h ⊢
  exact h

/-- The inverses of the counit and of the unit of an adjoint equivalence satisfy the second
triangle identity. -/
theorem Equivalence.invRightTriangle {a b : B} (e : a ≌ b) :
    rightZigzag e.counit.inv e.unit.inv = (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
  have h := congrArg Iso.inv e.left_triangle
  simp [leftZigzagIso, rightZigzag, bicategoricalIsoComp, bicategoricalComp] at h ⊢
  exact h

/-- The inverse of an adjoint equivalence is left adjoint to its 1-cell. -/
def Equivalence.invAdj {a b : B} (e : a ≌ b) : e.inv ⊣ e.hom where
  unit := e.counit.inv
  counit := e.unit.inv
  left_triangle := e.invLeftTriangle
  right_triangle := e.invRightTriangle

/-- An equivalence has all adjoints. -/
theorem HasAllAdjoints.hom {a b : B} (e : a ≌ b) : HasAllAdjoints e.hom := by
  refine ⟨fun x y g => ∃ d : x ≌ y, g = d.hom, ?_, e, rfl⟩
  rintro x y _ ⟨d, rfl⟩
  exact ⟨⟨d.inv, ⟨d.symm, rfl⟩, ⟨d.symm.homAdj⟩⟩, d.inv, ⟨d.symm, rfl⟩, ⟨d.homAdj⟩⟩

/-- The inverse of an equivalence has all adjoints. -/
theorem HasAllAdjoints.inv {a b : B} (e : a ≌ b) : HasAllAdjoints e.inv :=
  HasAllAdjoints.hom e.symm

/-- Pseudofunctors preserve 1-cells with all adjoints. -/
theorem HasAllAdjoints.map {A : Type u₁} [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ B) {a b : A}
    {f : a ⟶ b} (hf : HasAllAdjoints f) : HasAllAdjoints (F.map f) := by
  obtain ⟨P, hP, hPf⟩ := hf
  refine ⟨fun x y g => ∃ (c d : A) (k : c ⟶ d), P k ∧
    (⟨x, y, g⟩ : Σ x y : B, x ⟶ y) = ⟨F.obj c, F.obj d, F.map k⟩, ?_, a, b, f, hPf, rfl⟩
  rintro x y g ⟨c, d, k, hk, h⟩
  cases h
  obtain ⟨⟨l, hl, ⟨adjl⟩⟩, r, hr, ⟨adjr⟩⟩ := hP k hk
  exact ⟨⟨F.map l, ⟨d, c, l, hl, rfl⟩, ⟨F.mapAdjunction adjl⟩⟩,
    F.map r, ⟨d, c, r, hr, rfl⟩, ⟨F.mapAdjunction adjr⟩⟩

/-- For adjoint equivalences `e : a ≌ c`, `e' : d' ≌ d` and an adjunction `l ⊣ r`, the counit of
`e'` compares `e ≫ l ≫ e'⁻¹` with `l`, and its mate under the composite adjunction and `l ⊣ r`
is the counit of `e` comparing `(e' ≫ r) ≫ e⁻¹` with `r`. -/
theorem mateEquiv_comp_equivalences {a c d d' : B} (e : a ≌ c) (e' : d' ≌ d) {l : c ⟶ d}
    {r : d ⟶ c} (adj : l ⊣ r) :
    mateEquiv (e.homAdj.comp (adj.comp e'.invAdj)) adj
        (Iso.refl _ ≪⊗≫ whiskerLeftIso (e.hom ≫ l) e'.counit ≪⊗≫ Iso.refl _ :
          (e.hom ≫ l ≫ e'.inv) ≫ e'.hom ≅ e.hom ≫ l).inv =
      (α_ _ _ _ ≪≫ whiskerLeftIso (e'.hom ≫ r) e.counit ≪≫ ρ_ _).hom := by
  rw [mateEquiv_apply']
  simp only [Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit, Equivalence.homAdj,
    Equivalence.invAdj, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
    whiskerLeftIso_hom, Iso.refl_inv]
  calc _ = 𝟙 _ ⊗≫ (e'.hom ≫ r) ◁ ((e.inv ≫ e.hom) ◁ (adj.unit ⊗≫ l ◁ e'.counit.inv ▷ r) ≫
          e.counit.hom ▷ (l ≫ (e'.inv ≫ e'.hom) ≫ r)) ⊗≫
          e'.hom ◁ adj.counit ▷ (e'.inv ≫ e'.hom ≫ r) ⊗≫ e'.unit.inv ▷ (e'.hom ≫ r) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e'.hom ≫ r) ◁ e.counit.hom ⊗≫ (e'.hom ≫ r) ◁ adj.unit ⊗≫
          e'.hom ◁ ((r ≫ l) ◁ e'.counit.inv ≫ adj.counit ▷ (e'.inv ≫ e'.hom)) ▷ r ⊗≫
          e'.unit.inv ▷ (e'.hom ≫ r) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (e'.hom ≫ r) ◁ e.counit.hom ⊗≫ e'.hom ◁ rightZigzag adj.unit adj.counit ⊗≫
          rightZigzag e'.counit.inv e'.unit.inv ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [adj.right_triangle, Equivalence.invRightTriangle]
        bicategory

/-- A square on the 1-cells of two equivalences gives one on their inverses. -/
def invSquareOfHom {A : Type u₁} [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ B) {p q : A} (e : p ≌ q)
    {p' q' : B} (e' : p' ≌ q') (c : p' ⟶ F.obj p) (d : q' ⟶ F.obj q)
    (g : c ≫ F.map e.hom ≅ e'.hom ≫ d) : d ≫ F.map e.inv ≅ e'.inv ≫ c :=
  Iso.refl _ ≪⊗≫ whiskerRightIso e'.counit.symm (d ≫ F.map e.inv) ≪⊗≫
    whiskerLeftIso e'.inv (whiskerRightIso g.symm (F.map e.inv)) ≪⊗≫
    whiskerLeftIso (e'.inv ≫ c)
      ((F.mapComp e.hom e.inv).symm ≪≫ F.map₂Iso e.unit.symm ≪≫ F.mapId p) ≪⊗≫ Iso.refl _

namespace MonoidalHomomorphism

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : MonoidalBicategory A}
  {C' : MonoidalBicategory B} (H : MonoidalHomomorphism C C')

/-- The image `χ ≫ H e ≫ ι•` of a 1-cell `e : X ⊗ Y ⟶ I`. -/
abbrev mapEv {X Y : A} (e : C.tensorObj X Y ⟶ C.tensorUnit.unit) :
    C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit :=
  H.χApp X Y ≫ H.map e ≫ H.ι.inv

/-- The image `ι ≫ H c ≫ χ•` of a 1-cell `c : I ⟶ X ⊗ Y`. -/
abbrev mapCoev {X Y : A} (c : C.tensorUnit.unit ⟶ C.tensorObj X Y) :
    C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y) :=
  H.ι.hom ≫ H.map c ≫ H.χ.inv.app (X, Y)

/-- The comparison `mapEv e ≫ ι ≅ χ ≫ H e`. -/
def mapEvSquare {X Y : A} (e : C.tensorObj X Y ⟶ C.tensorUnit.unit) :
    H.mapEv e ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map e :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (H.χApp X Y ≫ H.map e) H.ι.counit ≪⊗≫ Iso.refl _

/-- The image of a dual pair: the objects, `χ ≫ H ev ≫ ι•` and `ι ≫ H coev ≫ χ•`, and the cusp
2-cells of the images of the cusp 2-cells.  The image of each zigzag composite is compared with
the zigzag composite of the images by five squares: the constraints `γ`, `δ`, `ω` of `H` for the
unitors and the associator, with their mates for the inverses, and the pseudonaturality of `χ`
at `1 ⊗ f` and `f ⊗ 1` for `f` the evaluation and the coevaluation. -/
def mapDualPair (P : C.DualPair) : C'.DualPair :=
  let c (X Y : A) : C'.tensorObj (H.obj X) (H.obj Y) ⟶ H.obj (C.tensorObj X Y) := H.χApp X Y
  let left (X : A) {Y Z : A} {Y' Z' : B} (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y' ⟶ H.obj Y)
      (q : Z' ⟶ H.obj Z) (ε : f' ≫ q ≅ p ≫ H.map f) :
      (C'.tensorHom (𝟙 (H.obj X)) p ≫ c X Y) ≫ H.map (C.tensorHom (𝟙 X) f) ≅
        C'.tensorHom (𝟙 (H.obj X)) f' ≫ C'.tensorHom (𝟙 (H.obj X)) q ≫ c X Z :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (C'.tensorHom (𝟙 (H.obj X)) p)
        (show C'.tensorHom (𝟙 (H.obj X)) (H.map f) ≫ c X Z ≅
            c X Y ≫ H.map (C.tensorHom (𝟙 X) f) from
          whiskerRightIso (C'.tensor.map₂Iso (Iso.prod (H.mapId X).symm (Iso.refl (H.map f)))) _ ≪≫
            tensorComparisonNat H.χ.hom (𝟙 X) f).symm ≪⊗≫
      whiskerRightIso ((C'.tensorCompLeft (H.obj X) p (H.map f)).symm ≪≫
          C'.tensor.map₂Iso (Iso.prod (Iso.refl (𝟙 (H.obj X))) ε.symm) ≪≫
          C'.tensorCompLeft (H.obj X) f' q)
        (c X Z) ≪⊗≫ Iso.refl _
  let right {Y Z : A} {Y' Z' : B} (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y' ⟶ H.obj Y)
      (q : Z' ⟶ H.obj Z) (ε : f' ≫ q ≅ p ≫ H.map f) (X : A) :
      (C'.tensorHom p (𝟙 (H.obj X)) ≫ c Y X) ≫ H.map (C.tensorHom f (𝟙 X)) ≅
        C'.tensorHom f' (𝟙 (H.obj X)) ≫ C'.tensorHom q (𝟙 (H.obj X)) ≫ c Z X :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (C'.tensorHom p (𝟙 (H.obj X)))
        (show C'.tensorHom (H.map f) (𝟙 (H.obj X)) ≫ c Z X ≅
            c Y X ≫ H.map (C.tensorHom f (𝟙 X)) from
          whiskerRightIso (C'.tensor.map₂Iso (Iso.prod (Iso.refl (H.map f)) (H.mapId X).symm)) _ ≪≫
            tensorComparisonNat H.χ.hom f (𝟙 X)).symm ≪⊗≫
      whiskerRightIso ((C'.tensorCompRight p (H.map f) (H.obj X)).symm ≪≫
          C'.tensor.map₂Iso (Iso.prod ε.symm (Iso.refl (𝟙 (H.obj X)))) ≪≫
          C'.tensorCompRight f' q (H.obj X))
        (c Z X) ≪⊗≫ Iso.refl _
  let assoc (X Y W : A) :
      (C'.tensorHom (c X Y) (𝟙 (H.obj W)) ≫ c (C.tensorObj X Y) W) ≫
          H.map (C.assocApp X Y W) ≅
        C'.assocApp (H.obj X) (H.obj Y) (H.obj W) ≫
          C'.tensorHom (𝟙 (H.obj X)) (c Y W) ≫ c X (C.tensorObj Y W) :=
    α_ _ _ _ ≪≫ H.ω X Y W
  let unitLeft (X : A) :
      (C'.tensorHom H.ι.hom (𝟙 (H.obj X)) ≫ c C.tensorUnit.unit X) ≫
          H.map (C.tensorUnit.lApp X) ≅ C'.tensorUnit.lApp (H.obj X) ≫ 𝟙 (H.obj X) :=
    α_ _ _ _ ≪≫ (H.γ X).symm ≪≫ (ρ_ _).symm
  let unitRight (X : A) :
      (C'.tensorHom (𝟙 (H.obj X)) H.ι.hom ≫ c X C.tensorUnit.unit) ≫
          H.map (C.tensorUnit.rApp X) ≅ C'.tensorUnit.rApp (H.obj X) ≫ 𝟙 (H.obj X) :=
    α_ _ _ _ ≪≫ H.δ X ≪≫ (ρ_ _).symm
  let coevSquare : H.mapCoev P.coev ≫ c P.right P.left ≅ H.ι.hom ≫ H.map P.coev :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso (H.ι.hom ≫ H.map P.coev)
        (H.χ.appEquivalence (P.right, P.left)).counit ≪≫ ρ_ _
  let L := P.left
  let R := P.right
  let leftPath : H.map (C.leftCuspPath P.ev P.coev) ≅
      C'.leftCuspPath (H.mapEv P.ev) (H.mapCoev P.coev) :=
    H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
      whiskerLeftIso _ (H.mapComp _ _))) ≪≫ (λ_ _).symm ≪≫
      pasteNat (invSquareOfHom H.toPseudofunctor (C.tensorUnit.rightUnitor.appEquivalence L)
          (C'.tensorUnit.rightUnitor.appEquivalence (H.obj L)) _ _ (unitRight L))
        (pasteNat (left L P.coev _ _ _ coevSquare)
          (pasteNat (invSquareOfHom H.toPseudofunctor (C.associator.appEquivalence ((L, R), L))
              (C'.associator.appEquivalence ((H.obj L, H.obj R), H.obj L)) _ _ (assoc L R L))
            (pasteNat (right P.ev _ _ _ (H.mapEvSquare P.ev) L) (unitLeft L)))) ≪≫
      ρ_ _
  let rightPath : H.map (C.rightCuspPath P.ev P.coev) ≅
      C'.rightCuspPath (H.mapEv P.ev) (H.mapCoev P.coev) :=
    H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
      whiskerLeftIso _ (H.mapComp _ _))) ≪≫ (λ_ _).symm ≪≫
      pasteNat (invSquareOfHom H.toPseudofunctor (C.tensorUnit.leftUnitor.appEquivalence R)
          (C'.tensorUnit.leftUnitor.appEquivalence (H.obj R)) _ _ (unitLeft R))
        (pasteNat (right P.coev _ _ _ coevSquare R)
          (pasteNat (assoc R L R)
            (pasteNat (left R P.ev _ _ _ (H.mapEvSquare P.ev)) (unitRight R)))) ≪≫
      ρ_ _
  { left := H.obj L
    right := H.obj R
    ev := H.mapEv P.ev
    coev := H.mapCoev P.coev
    cuspLeft := leftPath.symm ≪≫ H.map₂Iso P.cuspLeft ≪≫ H.mapId _
    cuspRight := rightPath.symm ≪≫ H.map₂Iso P.cuspRight ≪≫ H.mapId _ }

/-- A monoidal homomorphism takes fully dualizable objects to fully dualizable objects. -/
theorem isFullyDualizableObject_obj {X : A} (h : C.IsFullyDualizableObject X) :
    C'.IsFullyDualizableObject (H.obj X) := by
  obtain ⟨P, rfl, he, hc⟩ := h
  refine ⟨H.mapDualPair P, rfl, ?_, ?_⟩
  · exact (HasAllAdjoints.hom (H.χ.appEquivalence (P.left, P.right))).comp
      ((he.map H.toPseudofunctor).comp (HasAllAdjoints.inv H.ι))
  · exact (HasAllAdjoints.hom H.ι).comp
      ((hc.map H.toPseudofunctor).comp (HasAllAdjoints.inv (H.χ.appEquivalence (P.right, P.left))))

/-- The adjunction between the images of two adjoint 1-cells. -/
def mapEvAdjunction {X Y : A} {e : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {c : C.tensorUnit.unit ⟶ C.tensorObj X Y} (adj : e ⊣ c) :
    H.mapEv e ⊣ (H.ι.hom ≫ H.map c) ≫ H.χ.inv.app (X, Y) :=
  (H.χ.appEquivalence (X, Y)).homAdj.comp
    ((H.toPseudofunctor.mapAdjunction adj).comp H.ι.invAdj)

/-- The comparisons of the images of two adjoint 1-cells with the images under `H`, formed by
the counits of `ι` and of `χ`, are mates of each other. -/
theorem mateEquiv_mapEvSquare {X Y : A} {e : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {c : C.tensorUnit.unit ⟶ C.tensorObj X Y} (adj : e ⊣ c) :
    mateEquiv (H.mapEvAdjunction adj) (H.toPseudofunctor.mapAdjunction adj)
        (H.mapEvSquare e).inv =
      (α_ _ _ _ ≪≫ whiskerLeftIso (H.ι.hom ≫ H.map c) (H.χ.appEquivalence (X, Y)).counit ≪≫
        ρ_ _).hom :=
  Bicategory.mateEquiv_comp_equivalences (H.χ.appEquivalence (X, Y)) H.ι
    (H.toPseudofunctor.mapAdjunction adj)

end MonoidalHomomorphism

end CategoryTheory.Bicategory
