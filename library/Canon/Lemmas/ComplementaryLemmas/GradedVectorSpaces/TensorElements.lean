import Canon.Lemmas.ComplementaryLemmas.GradedVectorSpaces.TensorShift

/-!
# Elements of tensor products of graded vector spaces

The structure maps of the tensor product of graded vector spaces on the products of elements.
-/

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedVectorSpaces

variable {k : Type u} [Field k] {I : Type} [AddCommGroup I] [DecidableEq I] {b : I}

/-- The product of two homogeneous elements. -/
def tmul {X Y : GradedVectorSpaces k b} {i j t : I} (h : i + j = t) (x : X.part i) (y : Y.part j) :
    (X ⊗ Y).part t :=
  (X.summand Y h).hom (x ⊗ₜ[k] y)

theorem linearMap_ext_tmul {X Y : GradedVectorSpaces k b} {t : I} {A : Type u} [AddCommGroup A]
    [Module k A] {f g : (X ⊗ Y).part t →ₗ[k] A}
    (h : ∀ (i j : I) (hij : i + j = t) (x : X.part i) (y : Y.part j),
      f (tmul hij x y) = g (tmul hij x y)) : f = g :=
  congrArg ModuleCat.Hom.hom (tensor_hom_ext (A := .of k A) (f := ModuleCat.ofHom f)
    (g := ModuleCat.ofHom g) fun i j hij => ModuleCat.hom_ext (TensorProduct.ext' (h i j hij)))

theorem linearMap_ext_tmul₃ {X Y Z : GradedVectorSpaces k b} {t : I} {A : Type u} [AddCommGroup A]
    [Module k A] {f g : ((X ⊗ Y) ⊗ Z).part t →ₗ[k] A}
    (h : ∀ (i j l s : I) (hij : i + j = s) (hs : s + l = t) (x : X.part i) (y : Y.part j)
      (z : Z.part l), f (tmul hs (tmul hij x y) z) = g (tmul hs (tmul hij x y) z)) : f = g :=
  linearMap_ext_tmul fun s l hs w z =>
    LinearMap.congr_fun (f := f ∘ₗ ((X ⊗ Y).summand Z hs).hom ∘ₗ (TensorProduct.mk k _ _).flip z)
      (g := g ∘ₗ ((X ⊗ Y).summand Z hs).hom ∘ₗ (TensorProduct.mk k _ _).flip z)
      (linearMap_ext_tmul fun i j hij x y => h i j l s hij hs x y z) w

theorem partMap_whiskerRight_tmul {X X' : GradedVectorSpaces k b} (f : X ⟶ X')
    (Y : GradedVectorSpaces k b) {i j t : I} (h : i + j = t) (x : X.part i) (y : Y.part j) :
    partMap (f ▷ Y) t (tmul h x y) = tmul h (partMap f i x) y :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y)) (summand_whiskerRight f Y h)

theorem summand_whiskerLeft (X : GradedVectorSpaces k b) {Y Y' : GradedVectorSpaces k b}
    (f : Y ⟶ Y') {i j t : I} (h : i + j = t) :
    X.summand Y h ≫ partHom (X ◁ f) t = X.part i ◁ partHom f j ≫ X.summand Y' h :=
  (GradedObject.Monoidal.ι_tensorHom (X₁ := (X : GradedObject I (ModuleCat.{u} k))) (Y₁ := Y)
    (𝟙 X) f i j t h).trans (congrArg (· ≫ _) (id_tensorHom _ _))

theorem partMap_whiskerLeft_tmul (X : GradedVectorSpaces k b) {Y Y' : GradedVectorSpaces k b}
    (f : Y ⟶ Y') {i j t : I} (h : i + j = t) (x : X.part i) (y : Y.part j) :
    partMap (X ◁ f) t (tmul h x y) = tmul h x (partMap f j y) :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y)) (summand_whiskerLeft X f h)

theorem partMap_associator_tmul (X Y Z : GradedVectorSpaces k b) {i j l s r t : I} (hij : i + j = s)
    (hjl : j + l = r) (h : s + l = t) (h' : i + r = t) (x : X.part i) (y : Y.part j)
    (z : Z.part l) :
    partMap (α_ X Y Z).hom t (tmul h (tmul hij x y) z) = tmul h' x (tmul hjl y z) := by
  subst hij hjl
  let X' : GradedObject I (ModuleCat.{u} k) := X
  let Y' : GradedObject I (ModuleCat.{u} k) := Y
  let Z' : GradedObject I (ModuleCat.{u} k) := Z
  exact congrArg (fun g => ModuleCat.Hom.hom g ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (GradedObject.Monoidal.ιTensorObj₃'_associator_hom X' Y' Z' i j l t h)

theorem partMap_leftUnitor_inv (X : GradedVectorSpaces k b) {t : I} (x : X.part t) :
    partMap (λ_ X).inv t x = tmul (zero_add t) ((partUnit rfl).symm 1) x :=
  rfl

theorem partMap_rightUnitor_inv (X : GradedVectorSpaces k b) {t : I} (x : X.part t) :
    partMap (ρ_ X).inv t x = tmul (add_zero t) x ((partUnit rfl).symm 1) :=
  rfl

theorem partMap_commShiftIso_hom (X Y : GradedVectorSpaces k b) (n : ℤ) {i j t : I}
    (h : i + j = t) (x : X.part (i + n • b)) (y : Y.part j) :
    partMap (((tensorRight Y).commShiftIso n).hom.app X) t (tmul (X := X⟦n⟧) h x y) =
      tmul (t := t + n • b) (by rw [← h, add_right_comm]) x y :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y)) (summand_tensorShift X Y n h)

theorem partMap_commShiftIso_inv (X Y : GradedVectorSpaces k b) (n : ℤ) {i j t : I}
    (h : i + j = t) (x : X.part (i + n • b)) (y : Y.part j) :
    partMap (((tensorRight Y).commShiftIso n).inv.app X) t
      (tmul (t := t + n • b) (by rw [← h, add_right_comm]) x y) = tmul (X := X⟦n⟧) h x y :=
  (congrArg _ (partMap_commShiftIso_hom X Y n h x y)).symm.trans <|
    LinearMap.congr_fun (congrArg (partMap · t)
      (((tensorRight Y).commShiftIso n).hom_inv_id_app X)) (tmul (X := X⟦n⟧) h x y)

theorem partEq_partUnit {s t : I} (h : s = t) (hs : s = 0) :
    ((𝟙_ (GradedVectorSpaces k b)).partEq h).hom ((partUnit hs).symm 1) =
      (partUnit (h ▸ hs)).symm 1 := by
  subst h
  rfl

theorem tmul_partEq {X Y : GradedVectorSpaces k b} {i i' j t : I} (hi : i = i') (h : i' + j = t)
    (x : X.part i) (y : Y.part j) : tmul h ((X.partEq hi).hom x) y = tmul (hi ▸ h) x y := by
  subst hi
  rfl

end ComplementaryLemmas.GradedVectorSpaces
