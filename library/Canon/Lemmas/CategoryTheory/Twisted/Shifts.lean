/-
Formal shifts of the objects of a dg symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Basic
import Canon.Lemmas.CategoryTheory.Twisted.Internal

/-!
# Formal shifts in a dg symmetric monoidal category

The formal shifts `X[s]` of the objects of a dg symmetric monoidal category are the objects of
another one.  A morphism `X[s] ⟶ Y[t]` is a morphism `X ⟶ Y`, with its degree raised by `t - s`.

## Main definitions

* `CategoryTheory.Shifted`: the formal shifts, a dg symmetric monoidal category.
-/

universe w v u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

/-- A formal shift of an object. -/
structure Shifted (C : Type u) where
  /-- The object. -/
  obj : C
  /-- The number of degrees by which it is shifted. -/
  shift : ℤ

namespace Shifted

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

instance : Category.{v} (Shifted C) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

instance : Preadditive (Shifted C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.obj ⟶ Y.obj))
  add_comp X Y Z f f' g := Preadditive.add_comp X.obj Y.obj Z.obj f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add X.obj Y.obj Z.obj f g g'

instance : Linear R (Shifted C) where
  homModule X Y := inferInstanceAs (Module R (X.obj ⟶ Y.obj))
  smul_comp X Y Z r f g := Linear.smul_comp X.obj Y.obj Z.obj r f g
  comp_smul X Y Z f r g := Linear.comp_smul X.obj Y.obj Z.obj f r g

variable [ChainDGCategory R C]

theorem shift_comp {X Y Z : C} {q s t : ℤ} (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : g ∈ homDeg Y Z (q + (s - t))) :
    ((t.negOnePow : ℤ) : R) • d X Z (f ≫ g) = f ≫ (((t.negOnePow : ℤ) : R) • d Y Z g) +
      q.negOnePow • ((((s.negOnePow : ℤ) : R) • d X Y f) ≫ g) := by
  rw [d_comp f hg, Int.negOnePow_add, Int.negOnePow_sub]
  rcases Int.units_eq_one_or q.negOnePow with h | h <;>
    rcases Int.units_eq_one_or s.negOnePow with h' | h' <;>
      rcases Int.units_eq_one_or t.negOnePow with h'' | h'' <;> simp [h, h', h'']

noncomputable instance : ChainDGCategory R (Shifted C) where
  homDeg X Y n := homDeg X.obj Y.obj (n + (X.shift - Y.shift))
  decomposition X Y := (isInternal_add (DirectSum.Decomposition.isInternal (homDeg X.obj Y.obj))
    (X.shift - Y.shift)).chooseDecomposition
  d X Y := ((Y.shift.negOnePow : ℤ) : R) • d X.obj Y.obj
  d_mem {X Y n f} hf := Submodule.smul_mem _ _ (by simpa [sub_add_eq_add_sub] using d_mem hf)
  d_d f := by simp [d_d]
  id_mem X := by
    rw [sub_self, add_zero]
    exact id_mem X.obj
  comp_mem {X Y Z p q f g} hf hg := by
    have h := comp_mem hf hg
    rwa [add_add_add_comm, sub_add_sub_cancel] at h
  d_comp {X Y Z _} f _ hg := shift_comp (X := X.obj) (Y := Y.obj) (Z := Z.obj) f hg

section Monoidal

variable [DGSymmetricMonoidalCategory R C] {X X' X'' Y Y' Y'' Z Z' : C}

/-- The tensor product of morphisms between formal shifts. -/
noncomputable def tensor (X X' Y Y' : C) (s s' t' : ℤ) :
    (X ⟶ X') →ₗ[R] (Y ⟶ Y') →ₗ[R] (tensorObj X Y ⟶ tensorObj X' Y') :=
  (tensorHom (X := X) (X' := X') (Y := Y) (Y' := Y')).compl₁₂
    (gradedScale (fun m => ((((m - (s - s')) * t').negOnePow : ℤ) : R)) X X')
    (gradedScale (fun m => (((s * m).negOnePow : ℤ) : R)) Y Y')

theorem tensor_apply {s s' t t' p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ homDeg X X' (p + (s - s'))) (hg : g ∈ homDeg Y Y' (q + (t - t'))) :
    tensor X X' Y Y' s s' t' f g =
      (p * t' + s * (q + (t - t'))).negOnePow • tensorHom f g := by
  rw [tensor, LinearMap.compl₁₂_apply, gradedScale_apply _ hf, gradedScale_apply _ hg, map_smul,
    map_smul, LinearMap.smul_apply, negOnePow_smul_cast, negOnePow_smul_cast, smul_smul,
    ← Int.negOnePow_add, add_sub_cancel_right, add_comm]

theorem negOnePow_congr {a b : ℤ} (k : ℤ) (h : a = b + 2 * k) : a.negOnePow = b.negOnePow := by
  rw [h, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

omit [DGSymmetricMonoidalCategory R C] in
theorem mem_homDeg {m n : ℤ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y m) (h : m = n) :
    f ∈ homDeg X Y n := h ▸ hf

theorem tensor_mem {s s' t t' p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ homDeg X X' (p + (s - s'))) (hg : g ∈ homDeg Y Y' (q + (t - t'))) :
    tensor X X' Y Y' s s' t' f g ∈
      homDeg (tensorObj X Y) (tensorObj X' Y') (p + q + (s + t - (s' + t'))) := by
  rw [tensor_apply hf hg, Units.smul_def]
  exact zsmul_mem (mem_homDeg (tensorHom_mem hf hg) (by ring)) _

theorem d_tensor {s s' t' p : ℤ} {f : X ⟶ X'} (g : Y ⟶ Y') (hf : f ∈ homDeg X X' (p + (s - s'))) :
    (s' + t').negOnePow • d _ _ (tensor X X' Y Y' s s' t' f g) =
      tensor X X' Y Y' s s' t' (s'.negOnePow • d X X' f) g +
        p.negOnePow • tensor X X' Y Y' s s' t' f (t'.negOnePow • d Y Y' g) := by
  induction g using hom_induction with
  | zero => simp
  | add g g' hg hg' =>
    simp only [map_add, hg, hg', smul_add]
    abel
  | homogeneous q g hg =>
    have hg := mem_homDeg hg (n := q - (0 - t') + (0 - t')) (by ring)
    have hf' := mem_homDeg (d_mem hf) (n := p - 1 + (s - s')) (by ring)
    have hg' := mem_homDeg (d_mem hg) (n := q - (0 - t') - 1 + (0 - t')) (by ring)
    rw [map_negOnePow_smul, map_negOnePow_smul, LinearMap.smul_apply, tensor_apply hf hg,
      tensor_apply hf' hg, tensor_apply hf hg', map_negOnePow_smul, d_tensorHom g hf, smul_add,
      smul_add]
    simp only [smul_smul, ← Int.negOnePow_add]
    refine congrArg₂ _ (congrArg (· • _) (negOnePow_congr t' ?_))
      (congrArg (· • _) (negOnePow_congr s ?_))
    · ring
    · ring

theorem tensor_id (X Y : C) (s t : ℤ) : tensor X X Y Y s s t (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  have h := tensor_apply (mem_homDeg (id_mem X) (n := 0 + (s - s)) (by ring))
    (mem_homDeg (id_mem Y) (n := 0 + (t - t)) (by ring))
  rw [h, tensorHom_id]
  simp

theorem tensor_comp {s s' s'' t' t'' p q : ℤ} {f : X ⟶ X'} (f' : X' ⟶ X'') (g : Y ⟶ Y')
    {g' : Y' ⟶ Y''} (hf : f ∈ homDeg X X' (p + (s - s')))
    (hg' : g' ∈ homDeg Y' Y'' (q + (t' - t''))) :
    tensor X X' Y Y' s s' t' f g ≫ tensor X' X'' Y' Y'' s' s'' t'' f' g' =
      (p * q).negOnePow • tensor X X'' Y Y'' s s'' t'' (f ≫ f') (g ≫ g') := by
  induction g using hom_induction with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, Preadditive.add_comp, h₁, h₂, smul_add]
  | homogeneous r g hg =>
    induction f' using hom_induction with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, Preadditive.comp_add, LinearMap.add_apply, h₁, h₂, smul_add]
    | homogeneous m f' hf' =>
      have hg := mem_homDeg hg (n := r - (0 - t') + (0 - t')) (by ring)
      have hf' := mem_homDeg hf' (n := m - (s' - s'') + (s' - s'')) (by ring)
      have h₁ := mem_homDeg (comp_mem hf hf') (n := p + (m - (s' - s'')) + (s - s'')) (by ring)
      have h₂ := mem_homDeg (comp_mem hg hg') (n := r - (0 - t') + q + (0 - t'')) (by ring)
      rw [tensor_apply hf hg, tensor_apply hf' hg', tensor_apply h₁ h₂]
      simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      simp only [← Units.smul_def, tensorHom_comp f' g hf hg', smul_smul, ← Int.negOnePow_add]
      refine congrArg (· • _) (negOnePow_congr (p * (t' - t'')) ?_)
      ring

theorem tensor_associator (s s' t t' u' : ℤ) (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensor _ _ Z Z' (s + t) (s' + t') u' (tensor X X' Y Y' s s' t' f g) h ≫
        (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ tensor X X' _ _ s s' (t' + u') f (tensor Y Y' Z Z' t t' u' g h) := by
  induction f using hom_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, h₁, h₂]
  | homogeneous p f hf =>
    induction g using hom_induction with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
        Preadditive.comp_add, h₁, h₂]
    | homogeneous q g hg =>
      induction h using hom_induction with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
      | homogeneous r h hh =>
        have hf := mem_homDeg hf (n := p - (s - s') + (s - s')) (by ring)
        have hg := mem_homDeg hg (n := q - (t - t') + (t - t')) (by ring)
        have hh := mem_homDeg hh (n := r - (0 - u') + (0 - u')) (by ring)
        have h₁ := tensorHom_mem hf hg
        have h₂ := tensorHom_mem hg hh
        have h₁ := mem_homDeg h₁ (n := (p - (s - s')) + (q - (t - t')) + (s + t - (s' + t')))
          (by ring)
        have h₂ := mem_homDeg h₂ (n := (q - (t - t')) + (r - (0 - u')) + (t + 0 - (t' + u')))
          (by ring)
        rw [tensor_apply hf hg, tensor_apply hg hh, map_negOnePow_smul, map_negOnePow_smul,
          LinearMap.smul_apply, tensor_apply h₁ hh, tensor_apply hf h₂]
        simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        simp only [← Units.smul_def, associator_naturality, smul_smul, ← Int.negOnePow_add]
        refine congrArg (· • _) (negOnePow_congr 0 ?_)
        ring

theorem tensor_braiding {s s' t t' p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f ∈ homDeg X X' (p + (s - s'))) (hg : g ∈ homDeg Y Y' (q + (t - t'))) :
    tensor X X' Y Y' s s' t' f g ≫ ((s' * t').negOnePow • (braiding X' Y').hom) =
      (p * q).negOnePow • (((s * t).negOnePow • (braiding X Y).hom) ≫
        tensor Y Y' X X' t t' s' g f) := by
  rw [tensor_apply hf hg, tensor_apply hg hf]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  simp only [← Units.smul_def, braiding_naturality hf hg, smul_smul, ← Int.negOnePow_add]
  refine congrArg (· • _) (negOnePow_congr (s * q - s * t' + s' * t' - s' * q) ?_)
  ring

theorem tensor_id_right {s s' : ℤ} {f : X ⟶ X'} (hf : f ∈ homDeg X X' 0) (h : s = s') (t : ℤ) :
    tensor X X' Y Y s s' t f (𝟙 Y) = tensorHom f (𝟙 Y) := by
  rw [tensor_apply (mem_homDeg hf (n := 0 + (s - s')) (by rw [h]; ring))
    (mem_homDeg (id_mem Y) (n := 0 + (t - t)) (by ring))]
  simp

theorem tensor_id_left {t t' : ℤ} {g : Y ⟶ Y'} (hg : g ∈ homDeg Y Y' 0) (h : t = t') (s : ℤ) :
    tensor X X Y Y' s s t' (𝟙 X) g = tensorHom (𝟙 X) g := by
  rw [tensor_apply (mem_homDeg (id_mem X) (n := 0 + (s - s)) (by ring))
    (mem_homDeg hg (n := 0 + (t - t')) (by rw [h]; ring))]
  simp [h]

theorem d_associator (X Y Z : C) : d _ _ (associator X Y Z).hom = 0 := (associator_mem X Y Z).2

omit [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] in
theorem smul_comp_smul (a b : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a.negOnePow • f) ≫ (b.negOnePow • g) = (a + b).negOnePow • (f ≫ g) := by
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  rw [← Units.val_mul, Int.negOnePow_add, mul_comm]

omit [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] in
theorem smul_comp_smul_self (a : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a.negOnePow • f) ≫ (a.negOnePow • g) = f ≫ g := by
  rw [smul_comp_smul, Int.negOnePow_even _ ⟨a, rfl⟩, one_smul]

/-- The exchange of formal shifts. -/
def braid (X Y : C) (s t : ℤ) : tensorObj X Y ⟶ tensorObj Y X :=
  (s * t).negOnePow • (braiding X Y).hom

theorem braid_mem (X Y : C) (s t : ℤ) :
    braid X Y s t ∈ homDeg (tensorObj X Y) (tensorObj Y X) 0 := by
  rw [braid, Units.smul_def]
  exact zsmul_mem (braiding_mem X Y).1 _

theorem d_braid (X Y : C) (s t : ℤ) : d _ _ (braid X Y s t) = 0 := by
  rw [braid, map_negOnePow_smul, (braiding_mem X Y).2, smul_zero]

theorem braid_hexagon (X Y Z : C) (s t u : ℤ) : (associator X Y Z).hom ≫
    braid X (tensorObj Y Z) s (t + u) ≫ (associator Y Z X).hom =
      tensorHom (braid X Y s t) (𝟙 Z) ≫ (associator Y X Z).hom ≫
        tensorHom (𝟙 Y) (braid X Z s u) := by
  have h := hexagon X Y Z
  simp only [braid, map_negOnePow_smul, LinearMap.smul_apply]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, h]
  rw [← Units.val_mul, mul_add, Int.negOnePow_add, mul_comm]

noncomputable instance : DGSymmetricMonoidalCategory R (Shifted C) where
  tensorObj X Y := ⟨tensorObj X.obj Y.obj, X.shift + Y.shift⟩
  tensorHom {X X' Y Y'} := tensor X.obj X'.obj Y.obj Y'.obj X.shift X'.shift Y'.shift
  tensorHom_mem := tensor_mem (C := C)
  d_tensorHom {X X' Y Y' p f} g hf := by
    have h := d_tensor (C := C) (t' := Y'.shift) g hf
    simp only [← negOnePow_smul_cast (R := R)] at h ⊢
    exact h
  tensorHom_id X Y := tensor_id X.obj Y.obj X.shift Y.shift
  tensorHom_comp f' g _ hf hg' := tensor_comp (C := C) f' g hf hg'
  associator X Y Z :=
    { hom := (associator X.obj Y.obj Z.obj).hom
      inv := (associator X.obj Y.obj Z.obj).inv
      hom_inv_id := (associator X.obj Y.obj Z.obj).hom_inv_id
      inv_hom_id := (associator X.obj Y.obj Z.obj).inv_hom_id }
  associator_mem X Y Z := ⟨
    mem_homDeg (C := C) (associator_mem X.obj Y.obj Z.obj).1 (by dsimp; ring),
    (congrArg _ (d_associator X.obj Y.obj Z.obj)).trans (smul_zero _)⟩
  associator_naturality {X X' Y Y' Z Z'} f g h :=
    tensor_associator (C := C) X.shift X'.shift Y.shift Y'.shift Z'.shift f g h
  braiding X Y :=
    { hom := braid X.obj Y.obj X.shift Y.shift
      inv := (X.shift * Y.shift).negOnePow • (braiding X.obj Y.obj).inv
      hom_inv_id := (smul_comp_smul_self _ _ _).trans (braiding X.obj Y.obj).hom_inv_id
      inv_hom_id := (smul_comp_smul_self _ _ _).trans (braiding X.obj Y.obj).inv_hom_id }
  braiding_mem X Y := ⟨mem_homDeg (C := C) (braid_mem X.obj Y.obj _ _) (by dsimp; ring),
    (congrArg _ (d_braid X.obj Y.obj X.shift Y.shift)).trans (smul_zero _)⟩
  braiding_naturality := tensor_braiding (C := C)
  pentagon W X Y Z := by
    have h := pentagon W.obj X.obj Y.obj Z.obj
    rw [← tensor_id_right (associator_mem _ _ _).1 (add_assoc W.shift X.shift Y.shift) Z.shift,
      ← tensor_id_left (associator_mem _ _ _).1 (add_assoc X.shift Y.shift Z.shift) W.shift] at h
    exact h
  hexagon X Y Z := by
    have h := braid_hexagon X.obj Y.obj Z.obj X.shift Y.shift Z.shift
    rw [← tensor_id_right (braid_mem _ _ _ _) (add_comm X.shift Y.shift) Z.shift,
      ← tensor_id_left (braid_mem _ _ _ _) (add_comm X.shift Z.shift) Y.shift] at h
    exact h
  symmetry X Y := by
    have h := smul_comp_smul_self (X.shift * Y.shift) (braiding X.obj Y.obj).hom
      (braiding Y.obj X.obj).hom
    rw [symmetry] at h
    refine Eq.trans (congrArg (fun a : ℤ => braid X.obj Y.obj X.shift Y.shift ≫
      (a.negOnePow • (braiding Y.obj X.obj).hom)) (mul_comm Y.shift X.shift)) h

end Monoidal

end Shifted

end CategoryTheory
