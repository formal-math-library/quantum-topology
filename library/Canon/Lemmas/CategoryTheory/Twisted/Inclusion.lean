/-
The inclusion of a dg category in its twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.FunctorsUnion

/-!
# The inclusion in twisted complexes

A dg symmetric monoidal category `C` is a full subcategory of the formal shifts, of the formal
direct sums and of the twisted objects over `C`.

## Main definitions

* `CategoryTheory.Shifted.inclusion`, `CategoryTheory.Sums.inclusion`,
  `CategoryTheory.Twisted.inclusion`: the inclusions, as monoidal functors with invertible
  comparison maps.
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

namespace Twisted

omit [DGSymmetricMonoidalCategory R C] in
theorem diff_eq_d {X Y : Twisted R C} (hX : X.twist = 0) (hY : Y.twist = 0) (f : X.obj ⟶ Y.obj) :
    diff X Y f = d X.obj Y.obj f := by
  simp [diff, hX, hY]

variable {C} in
theorem tensor_twist_zero (X Y : C) :
    tensorHom (0 : X ⟶ X) (𝟙 Y) + tensorHom (𝟙 X) (0 : Y ⟶ Y) = 0 := by simp

/-- The inclusion of the objects with twist zero. -/
@[simps obj μ]
def inclusion : DGSymmetricMonoidalFunctor R C (Twisted R C) where
  obj := ofObj R C
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf
  map_d {X Y} f := (diff_eq_d R C (X := ofObj R C X) (Y := ofObj R C Y) rfl rfl f).symm
  μ X Y := 𝟙 (tensorObj X Y)
  μ_mem X Y := ⟨id_mem (tensorObj X Y), (diff_eq_d R C (X := (ofObj R C X).tensor (ofObj R C Y))
    (Y := ofObj R C (tensorObj X Y)) (tensor_twist_zero R X Y) rfl _).trans (d_id (tensorObj X Y))⟩
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := id_associativity X Y Z
  symmetry _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

instance (X Y : C) : IsIso ((inclusion R C).μ X Y) :=
  ⟨(inferInstance : IsIso (𝟙 (tensorObj X Y))).out⟩

end Twisted

namespace Shifted

variable {R C}

theorem tensor_zero {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X X' Y Y' 0 0 0 f g = tensorHom f g := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | homogeneous p f hf =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | homogeneous q g hg =>
      rw [tensor_apply (p := p) (q := q) (s := 0) (s' := 0) (t := 0) (by simpa using hf)
        (by simpa using hg)]
      simp

omit [DGSymmetricMonoidalCategory R C] in
theorem d_zero {X Y : C} (f : X ⟶ Y) :
    (((0 : ℤ).negOnePow : ℤ) : R) • d X Y f = d X Y f := by simp

theorem braid_zero (X Y : C) : braid X Y 0 0 = (braiding X Y).hom := by simp [braid]

variable (R C)

/-- The inclusion of the objects with shift zero. -/
@[simps obj μ]
def inclusion : DGSymmetricMonoidalFunctor R C (Shifted C) where
  obj X := ⟨X, 0⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := mem_homDeg (C := C) hf (by simp)
  map_d f := (d_zero f).symm
  μ X Y := 𝟙 (tensorObj X Y)
  μ_mem X Y := ⟨mem_homDeg (C := C) (id_mem (tensorObj X Y))
    (show (0 : ℤ) = 0 + (0 + 0 - 0) by simp), (d_zero (𝟙 (tensorObj X Y))).trans (d_id _)⟩
  μ_natural f g := (Category.comp_id _).trans
    ((tensor_zero f g).trans (Category.id_comp (tensorHom f g)).symm)
  associativity X Y Z := by
    have h := id_associativity X Y Z
    rw [← tensor_id_right (Y := Z) (id_mem (tensorObj X Y)) (add_zero 0) 0,
      ← tensor_id_left (X := X) (id_mem (tensorObj Y Z)) (add_zero 0) 0] at h
    exact h
  symmetry X Y := (Category.comp_id _).trans ((braid_zero X Y).trans (Category.id_comp _).symm)

instance (X Y : C) : IsIso ((inclusion R C).μ X Y) :=
  ⟨(inferInstance : IsIso (𝟙 (tensorObj X Y))).out⟩

end Shifted

namespace Sums

variable {C} {X Y : C}

section Morphisms

omit [DGSymmetricMonoidalCategory R C]

omit [ChainDGCategory R C] in
/-- A morphism between objects of `C`, as a matrix. -/
abbrev ofHom (f : X ⟶ Y) : Mat (of.{t} (R := R) X) (of Y) :=
  diag (U := of X) (V := of Y) id fun _ => f

omit [ChainDGCategory R C] in
theorem ofHom_add (f g : X ⟶ Y) : ofHom.{t} R (f + g) = ofHom R f + ofHom R g :=
  funext fun _ => map_add (single (of (R := R) Y) PUnit.unit) f g

omit [ChainDGCategory R C] in
theorem ofHom_smul (r : R) (f : X ⟶ Y) : ofHom.{t} R (r • f) = r • ofHom R f :=
  funext fun _ => map_smul (single (of (R := R) Y) PUnit.unit) r f

theorem ofHom_mem_bounded (f : X ⟶ Y) : ofHom.{t} R f ∈ bounded (of X) (of Y) := by
  induction f using hom_induction with
  | zero =>
    rw [← zero_smul R 0, ofHom_smul, zero_smul]
    exact zero_mem _
  | add f g hf hg =>
    rw [ofHom_add]
    exact add_mem hf hg
  | homogeneous n f hf => exact matDeg_le_bounded n (diag_mem fun _ => hf)

end Morphisms

/-- The comparison map of the inclusion. -/
abbrev ofTensor (X Y : C) : Mat ((of.{t} (R := R) X).tensor (of Y)) (of (tensorObj X Y)) :=
  diag (U := (of X).tensor (of Y)) (V := of (tensorObj X Y)) (fun _ => PUnit.unit) fun _ => 𝟙 _

theorem matTensor_ofHom {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (fun i => mul (ofTensor.{t} R X' Y') (matTensor (ofHom R f) (ofHom R g) i)) =
      fun i => mul (ofHom R (tensorHom f g)) (ofTensor R X Y i) := by
  have h : matTensor (ofHom.{t} R f) (ofHom R g) = _ := matTensor_diag _ _ _ _
  rw [h, diag_diag, diag_diag]
  simp only [Category.comp_id, Category.id_comp]

theorem ofTensor_associativity (X Y Z : C) :
    (fun i => mul (fun i => mul (ofHom R (associator X Y Z).hom) (ofTensor R (tensorObj X Y) Z i))
      (matTensor (ofTensor.{t} R X Y) (one (of Z)) i)) =
    fun i => mul (fun i => mul (ofTensor R X (tensorObj Y Z))
      (matTensor (one (of X)) (ofTensor R Y Z) i)) (assoc (of X) (of Y) (of Z) i) := by
  have h₁ : matTensor (ofTensor.{t} R X Y) (one (of Z)) = _ := matTensor_diag _ _ id (fun _ => 𝟙 _)
  have h₂ : matTensor (one (of X)) (ofTensor.{t} R Y Z) = _ := matTensor_diag id (fun _ => 𝟙 _) _ _
  rw [h₁, h₂, diag_diag, diag_diag, diag_diag, diag_diag]
  exact funext fun _ => congrArg _ (id_associativity _ _ _)

theorem braid_ofTensor (X Y : C) :
    (fun i => mul (ofTensor.{t} R Y X) (braid (of X) (of Y) i)) =
      fun i => mul (ofHom R (braiding X Y).hom) (ofTensor R X Y i) := by
  rw [diag_diag, diag_diag]
  exact funext fun _ => congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (C)

/-- The inclusion of the objects as sums with one summand. -/
@[simps! obj]
def inclusion : DGSymmetricMonoidalFunctor R C (Sums.{t} R C) where
  obj := of
  map f := ⟨ofHom R f, ofHom_mem_bounded R f⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := Subtype.ext (diag_diag (U := of X) (V := of Y) (W := of Z) id
    (fun _ => f) id fun _ => g).symm
  map_add f g := Subtype.ext (ofHom_add R f g)
  map_smul r f := Subtype.ext (ofHom_smul R r f)
  map_mem hf := diag_mem fun _ => hf
  map_d _ := Subtype.ext (funext fun _ => (rowD_single _ _).symm)
  μ X Y := ⟨ofTensor R X Y, matDeg_le_bounded 0 (diag_mem fun _ => id_mem _)⟩
  μ_mem X Y := ⟨diag_mem fun _ => id_mem _, Subtype.ext (funext (rowD_diag
    (U := (of X).tensor (of Y)) (V := of (tensorObj X Y)) (σ := fun _ => PUnit.unit)
      fun _ => d_id _))⟩
  μ_natural f g := Subtype.ext (matTensor_ofHom R f g)
  associativity X Y Z := Subtype.ext (ofTensor_associativity R X Y Z)
  symmetry X Y := Subtype.ext (braid_ofTensor R X Y)

instance (X Y : C) : IsIso ((inclusion.{t} R C).μ X Y) :=
  (diagIso (U := (of X).tensor (of Y)) (V := of (tensorObj X Y)) (fun _ => PUnit.unit)
    (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => id_mem (tensorObj X Y))
    (fun _ => id_mem (tensorObj X Y)) (fun _ => congrArg _ (Category.id_comp _))
    (fun _ => congrArg _ (Category.id_comp _))).isIso_hom

end Sums

end CategoryTheory
