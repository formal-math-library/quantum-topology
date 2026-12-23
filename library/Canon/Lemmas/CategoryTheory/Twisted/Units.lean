/-
Units of dg symmetric monoidal categories and of their twisted complexes.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion

/-!
# Units

## Main definitions

* `CategoryTheory.RightUnit`: an object whose tensor product with all others can be identified with
  them.
* `CategoryTheory.RightUnit.twistedComplexes`: a unit as a unit of twisted complexes.
* `CategoryTheory.StrictUnitalDGSymmetricMonoidalCategory.rightUnit`: a strict unit.

## Main results

* `CategoryTheory.RightUnit.isPreserved_twistedComplexes`
-/

universe t w v v' v'' u u' u''

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

theorem ChainDGCategory.closedDegZero_eqToHom {X Y : C} (h : X = Y) :
    closedDegZero C (eqToHom h) := by
  subst h
  exact (closedDegZero C).id_mem X

section Monoidal

variable [DGSymmetricMonoidalCategory R C]

/-- Natural closed morphisms `x ⊗ u ⟶ x`, compatible with the tensor product. -/
structure RightUnit (u : C) where
  /-- The morphisms. -/
  app (x : C) : tensorObj x u ⟶ x
  app_mem (x : C) : closedDegZero C (app x)
  naturality {x y : C} (g : x ⟶ y) : tensorHom g (𝟙 u) ≫ app y = app x ≫ g
  app_tensor (x y : C) : (associator x y u).hom ≫ tensorHom (𝟙 x) (app y) = app (tensorObj x y)

namespace Shifted

theorem tensor_id_zero {X X' : C} (s s' : ℤ) (f : X ⟶ X') (Y : C) :
    tensor X X' Y Y s s' 0 f (𝟙 Y) = tensorHom f (𝟙 Y) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | homogeneous n f hf =>
    rw [tensor_apply (mem_homDeg hf (n := n - (s - s') + (s - s')) (by ring))
      (mem_homDeg (id_mem Y) (n := 0 + (0 - 0)) (by ring))]
    simp

end Shifted

variable {u : C} (ρ : RightUnit u)

namespace RightUnit

/-- The unit of formal shifts. -/
@[simps]
def shifted : RightUnit (⟨u, 0⟩ : Shifted C) where
  app X := ρ.app X.obj
  app_mem X := ⟨Shifted.mem_homDeg (C := C) (ρ.app_mem X.obj).1
    (n := 0 + (X.shift + 0 - X.shift)) (by ring),
    (congrArg _ (ρ.app_mem X.obj).2).trans (smul_zero _)⟩
  naturality {X Y} g := by
    have h := ρ.naturality (x := X.obj) (y := Y.obj) g
    rw [← Shifted.tensor_id_zero X.shift Y.shift] at h
    exact h
  app_tensor X Y := by
    have h := ρ.app_tensor X.obj Y.obj
    rw [← Shifted.tensor_id_left (ρ.app_mem _).1 (add_zero Y.shift) X.shift] at h
    exact h

/-- The matrix of the morphisms `x ⊗ u ⟶ x`. -/
abbrev mat (X : Sums.{t} R C) : Sums.Mat (X.tensor (Sums.of u)) X :=
  Sums.diag (U := X.tensor (Sums.of u)) (fun i => i.1) fun i => ρ.app (X.obj i.1)

theorem mul_mat {Z : C} {Y : Sums.{t} R C} (r : Sums.Row Z Y) :
    Sums.mul (ρ.mat Y) (Sums.rowTensor Y (Sums.of u) r (Sums.one _ PUnit.unit)) =
      Sums.precomp Y (ρ.app Z) r := by
  refine Sums.lift_ext (F := Sums.mul (ρ.mat Y) ∘ₗ (Sums.rowTensor Y (Sums.of u)).flip
    (Sums.one _ PUnit.unit)) (G := Sums.precomp Y (ρ.app Z)) (fun j a => ?_) r
  exact (congrArg (Sums.mul (ρ.mat Y))
    (Sums.rowTensor_single (V := Sums.of u) j a PUnit.unit (𝟙 u))).trans
      ((Sums.mul_diag (U := Y.tensor (Sums.of u)) _ _ (j, PUnit.unit) _).trans
        ((congrArg _ (ρ.naturality a)).trans (Sums.precomp_single _ _ _).symm))

/-- The unit of formal direct sums. -/
def sums : RightUnit (Sums.of.{t} (R := R) u) where
  app X := ⟨ρ.mat X, Sums.matDeg_le_bounded 0 (Sums.diag_mem fun i => (ρ.app_mem (X.obj i.1)).1)⟩
  app_mem X := ⟨Sums.diag_mem fun i => (ρ.app_mem (X.obj i.1)).1, Subtype.ext (funext
    (Sums.rowD_diag (U := X.tensor (Sums.of u)) (V := X) (σ := fun i => i.1)
      fun i => (ρ.app_mem (X.obj i.1)).2))⟩
  naturality {X Y} g := Subtype.ext (funext fun i => (ρ.mul_mat (g.1 i.1)).trans
    (Sums.mul_single g.1 i.1 _).symm)
  app_tensor X Y := by
    have h₁ : Sums.matTensor (Sums.one X) (ρ.mat Y) = _ :=
      Sums.matTensor_diag id (fun _ => 𝟙 _) _ _
    refine Subtype.ext (Eq.trans (b := fun i => Sums.mul (Sums.matTensor (Sums.one X) (ρ.mat Y))
      (Sums.assoc X Y (Sums.of u) i)) rfl ?_)
    rw [h₁, Sums.diag_diag]
    exact funext fun i => congrArg _ (ρ.app_tensor _ _)

/-- The unit of twisted objects. -/
def twisted : RightUnit (Twisted.ofObj R C u) where
  app X := ρ.app X.obj
  app_mem X := by
    refine ⟨(ρ.app_mem X.obj).1, (Twisted.diff_apply (X := X.tensor (Twisted.ofObj R C u))
      (ρ.app_mem X.obj).1).trans ?_⟩
    show d (tensorObj X.obj u) X.obj (ρ.app X.obj) + ρ.app X.obj ≫ X.twist - Int.negOnePow 0 •
      ((tensorHom X.twist (𝟙 u) + tensorHom (𝟙 X.obj) (0 : u ⟶ u)) ≫ ρ.app X.obj) = 0
    simp [(ρ.app_mem X.obj).2, ρ.naturality]
  naturality g := ρ.naturality g
  app_tensor X Y := ρ.app_tensor X.obj Y.obj

/-- The unit of twisted complexes. -/
def twistedComplexes : RightUnit ((TwistedComplexes.inclusion.{t} R C).obj u) :=
  ρ.shifted.sums.twisted

section Invertible

variable [∀ x, IsIso (ρ.app x)]

instance isIso_shifted (X : Shifted C) : IsIso (ρ.shifted.app X) :=
  ⟨(inferInstance : IsIso (ρ.app X.obj)).out⟩

instance isIso_sums (X : Sums.{t} R C) : IsIso (ρ.sums.app X) :=
  (Sums.diagIso (U := X.tensor (Sums.of u)) (V := X) (fun i => i.1) (fun i => (i, PUnit.unit))
    (fun i => (ρ.app_mem (X.obj i.1)).1)
    (fun i => (closedDegZero_inv _ (ρ.app_mem (X.obj i))).1)
    (fun _ => congrArg _ (IsIso.hom_inv_id _)) fun _ => congrArg _ (IsIso.inv_hom_id _)).isIso_hom

instance isIso_twisted (X : Twisted R C) : IsIso (ρ.twisted.app X) :=
  ⟨(inferInstance : IsIso (ρ.app X.obj)).out⟩

instance isIso_twistedComplexes (X : TwistedComplexes.{t} R C) :
    IsIso (ρ.twistedComplexes.app X) :=
  ρ.shifted.sums.isIso_twisted X

end Invertible

section Functors

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D] {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear R E]
  [ChainDGCategory R E] [DGSymmetricMonoidalCategory R E]

/-- A monoidal functor keeps units. -/
def IsPreserved (F : DGSymmetricMonoidalFunctor R C D) (ρ' : RightUnit (F.obj u)) : Prop :=
  ∀ x, F.μ x u ≫ F.map (ρ.app x) = ρ'.app (F.obj x)

variable {ρ}

theorem IsPreserved.comp {F : DGSymmetricMonoidalFunctor R C D} {ρ' : RightUnit (F.obj u)}
    (h : ρ.IsPreserved F ρ') {G : DGSymmetricMonoidalFunctor R D E}
    {ρ'' : RightUnit (G.obj (F.obj u))} (h' : ρ'.IsPreserved G ρ'') :
    ρ.IsPreserved (F.comp G) ρ'' := fun x => by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h' (F.obj x)))
  exact congrArg _ ((G.map_comp _ _).symm.trans (congrArg G.map (h x)))

variable (ρ)

theorem isPreserved_sums : ρ.IsPreserved (Sums.inclusion.{t} R C) ρ.sums := fun _ =>
  Subtype.ext (funext fun _ => (Sums.mul_diag _ _ _ _).trans (congrArg _ (Category.id_comp _)))

/-- The inclusion in twisted complexes keeps units. -/
theorem isPreserved_twistedComplexes :
    ρ.IsPreserved (TwistedComplexes.inclusion.{t} R C) ρ.twistedComplexes := by
  refine .comp (ρ' := ρ.shifted.sums) (.comp (ρ' := ρ.shifted) ?_ ?_) ?_
  · exact fun x => Category.id_comp (ρ.app x)
  · exact ρ.shifted.isPreserved_sums
  · exact fun X => Category.id_comp (ρ.shifted.sums.app X)

end Functors

end RightUnit

theorem DGSymmetricMonoidalCategory.tensorHom_id_eqToHom (X : C) {Y Y' : C} (h : Y = Y') :
    tensorHom (𝟙 X) (eqToHom h) = eqToHom (congrArg (tensorObj X) h) := by
  subst h
  exact tensorHom_id X Y

end Monoidal

open StrictUnitalDGSymmetricMonoidalCategory in
variable (R C) in
/-- A strict unit. -/
def StrictUnitalDGSymmetricMonoidalCategory.rightUnit
    [StrictUnitalDGSymmetricMonoidalCategory R C] : RightUnit (unit (R := R) (C := C)) where
  app x := eqToHom (tensor_unit x)
  app_mem x := closedDegZero_eqToHom _
  naturality g := tensorHom_unit g
  app_tensor x y := by
    rw [StrictDGSymmetricMonoidalCategory.associator_eq, tensorHom_id_eqToHom, eqToHom_trans]

instance StrictUnitalDGSymmetricMonoidalCategory.isIso_rightUnit
    [StrictUnitalDGSymmetricMonoidalCategory R C] (x : C) : IsIso ((rightUnit R C).app x) :=
  inferInstanceAs (IsIso (eqToHom (tensor_unit x)))

end CategoryTheory

end
