/-
Twisted complexes and dg symmetric monoidal functors.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Functors
import Canon.Lemmas.CategoryTheory.Twisted.SumsUnion

/-!
# Monoidal functors of twisted complexes

A dg symmetric monoidal functor acts on formal shifts, on formal direct sums and on twisted objects
as a dg symmetric monoidal functor.

## Main definitions

* `CategoryTheory.Shifted.mapMonoidal`, `CategoryTheory.Sums.mapMonoidal`,
  `CategoryTheory.Twisted.mapMonoidal`: the functors between formal shifts, formal direct sums and
  twisted objects.
-/

universe t w v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B] (F : DGSymmetricMonoidalFunctor R A B)

instance : IsDGFunctor F.toFunctor where
  map_add := F.map_add _ _
  map_smul f r := F.map_smul r f
  map_mem := F.map_mem
  map_d := F.map_d

namespace Shifted

theorem tensor_map (s s' t t' : ℤ) {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor _ _ _ _ s s' t' (F.map f) (F.map g) ≫ F.μ X' Y' =
      F.μ X Y ≫ F.map (tensor X X' Y Y' s s' t' f g) := by
  induction f using hom_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, F.map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add,
      h₁, h₂]
  | homogeneous p f hf =>
    induction g using hom_induction with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, F.map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
    | homogeneous q g hg =>
      have hf := mem_homDeg hf (n := p - (s - s') + (s - s')) (by ring)
      have hg := mem_homDeg hg (n := q - (t - t') + (t - t')) (by ring)
      rw [tensor_apply hf hg, tensor_apply (F.map_mem hf) (F.map_mem hg)]
      simp only [Units.smul_def, Preadditive.zsmul_comp, F.toFunctor.map_zsmul,
        Preadditive.comp_zsmul, F.μ_natural]

theorem braid_map (X Y : A) (s t : ℤ) :
    braid (F.obj X) (F.obj Y) s t ≫ F.μ Y X = F.μ X Y ≫ F.map (braid X Y s t) := by
  simp only [braid, Units.smul_def, Preadditive.zsmul_comp, F.toFunctor.map_zsmul,
    Preadditive.comp_zsmul, F.symmetry]

/-- The monoidal functor between formal shifts. -/
@[simps! toFunctor μ]
def mapMonoidal : DGSymmetricMonoidalFunctor R (Shifted A) (Shifted B) where
  toFunctor := map F.toFunctor
  map_add _ _ := (map F.toFunctor).map_add
  map_smul r f := (map F.toFunctor).map_smul r f
  map_mem := IsDGFunctor.map_mem (F := map F.toFunctor)
  map_d := IsDGFunctor.map_d (F := map F.toFunctor)
  μ X Y := F.μ X.obj Y.obj
  μ_mem X Y := ⟨
    mem_homDeg (C := B) (F.μ_mem X.obj Y.obj).1 ((zero_add _).trans (sub_self _)).symm,
    (congrArg _ (F.μ_mem X.obj Y.obj).2).trans (smul_zero _)⟩
  μ_natural {X X' Y Y'} f g := tensor_map F X.shift X'.shift Y.shift Y'.shift f g
  associativity X Y Z := by
    have h := F.associativity X.obj Y.obj Z.obj
    rw [← tensor_id_right (F.μ_mem _ _).1 rfl Z.shift, ← tensor_id_left (F.μ_mem _ _).1 rfl X.shift]
      at h
    exact h
  symmetry X Y := braid_map F X.obj Y.obj X.shift Y.shift

instance [∀ X Y, IsIso (F.μ X Y)] (X Y : Shifted A) : IsIso ((mapMonoidal F).μ X Y) :=
  ⟨(inferInstance : IsIso (F.μ X.obj Y.obj)).out⟩

end Shifted

namespace Sums

variable {Z Z' : A} {U U' V V' W : Sums.{t} R A}

variable (U V) in
/-- The comparison map of formal direct sums. -/
abbrev μ : Mat ((mapObj F.toFunctor U).tensor (mapObj F.toFunctor V))
    (mapObj F.toFunctor (U.tensor V)) :=
  diag (U := (mapObj F.toFunctor U).tensor (mapObj F.toFunctor V))
    (V := mapObj F.toFunctor (U.tensor V)) id fun i => F.μ (U.obj i.1) (V.obj i.2)

theorem mul_μ (r : Row Z U) (s : Row Z' V) :
    mul (μ F U V) (rowTensor _ _ (rowMap F.toFunctor U r) (rowMap F.toFunctor V s)) =
      precomp (mapObj F.toFunctor (U.tensor V)) (F.μ Z Z')
        (rowMap F.toFunctor (U.tensor V) (rowTensor U V r s)) := by
  refine lift_ext₂ (F := ((rowTensor (mapObj F.toFunctor U) (mapObj F.toFunctor V)).compl₁₂
      (rowMap F.toFunctor U) (rowMap F.toFunctor V)).compr₂ (mul (μ F U V)))
    (G := (rowTensor U V).compr₂ (precomp (mapObj F.toFunctor (U.tensor V)) (F.μ Z Z') ∘ₗ
      rowMap F.toFunctor (U.tensor V))) (fun j a l b => ?_) r s
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, rowMap_single,
    rowTensor_single]
  rw [rowTensor_single (U := mapObj F.toFunctor U) (V := mapObj F.toFunctor V) j (F.map a) l,
    rowMap_single F.toFunctor (Y := U.tensor V) (j, l), mul_diag]
  exact (congrArg _ (F.μ_natural a b)).trans (precomp_single _ _ _).symm

/-- The map of matrices. -/
abbrev matMap (f : Mat U V) : Mat (mapObj F.toFunctor U) (mapObj F.toFunctor V) :=
  fun i => rowMap F.toFunctor V (f i)

theorem matTensor_map (f : Mat U U') (g : Mat V V') :
    (fun i => mul (μ F U' V') (matTensor (matMap F f) (matMap F g) i)) =
      fun i => mul (matMap F (matTensor f g)) (μ F U V i) :=
  funext fun i => (mul_μ F (f i.1) (g i.2)).trans
    (mul_single (X := mapObj F.toFunctor (U.tensor V)) (matMap F (matTensor f g)) i _).symm

theorem matMap_diag (σ : U.ι → V.ι) (φ : ∀ i, U.obj i ⟶ V.obj (σ i)) : matMap F (diag σ φ) =
    diag (U := mapObj F.toFunctor U) (V := mapObj F.toFunctor V) σ fun i => F.map (φ i) :=
  funext fun _ => rowMap_single _ _ _

theorem μ_associativity (U V W : Sums.{t} R A) :
    (fun i => mul (fun i => mul (matMap F (assoc U V W)) (μ F (U.tensor V) W i))
      (matTensor (μ F U V) (one (mapObj F.toFunctor W)) i)) =
    fun i => mul (fun i => mul (μ F U (V.tensor W))
      (matTensor (one (mapObj F.toFunctor U)) (μ F V W) i))
        (assoc (mapObj F.toFunctor U) (mapObj F.toFunctor V) (mapObj F.toFunctor W) i) := by
  have h₁ : matTensor (μ F U V) (one (mapObj F.toFunctor W)) = _ :=
    matTensor_diag _ _ id (fun _ => 𝟙 _)
  have h₂ : matTensor (one (mapObj F.toFunctor U)) (μ F V W) = _ :=
    matTensor_diag id (fun _ => 𝟙 _) _ _
  rw [h₁, h₂, matMap_diag, diag_diag, diag_diag, diag_diag, diag_diag]
  exact funext fun _ => congrArg _ (F.associativity _ _ _)

theorem μ_symmetry (U V : Sums.{t} R A) :
    (fun i => mul (μ F V U) (braid (mapObj F.toFunctor U) (mapObj F.toFunctor V) i)) =
      fun i => mul (matMap F (braid U V)) (μ F U V i) := by
  rw [matMap_diag, diag_diag, diag_diag]
  exact funext fun _ => congrArg _ (F.symmetry _ _)

/-- The monoidal functor between formal direct sums. -/
@[simps! toFunctor μ]
def mapMonoidal : DGSymmetricMonoidalFunctor R (Sums.{t} R A) (Sums.{t} R B) where
  toFunctor := map F.toFunctor
  map_add _ _ := (map F.toFunctor).map_add
  map_smul r f := (map F.toFunctor).map_smul r f
  map_mem := IsDGFunctor.map_mem (F := map F.toFunctor)
  map_d := IsDGFunctor.map_d (F := map F.toFunctor)
  μ U V := ⟨μ F U V, matDeg_le_bounded 0 (diag_mem fun _ => (F.μ_mem _ _).1)⟩
  μ_mem U V := ⟨diag_mem fun _ => (F.μ_mem _ _).1, Subtype.ext (funext
    (rowD_diag (U := (mapObj F.toFunctor U).tensor (mapObj F.toFunctor V)) (σ := id)
      (V := mapObj F.toFunctor (U.tensor V)) fun _ => (F.μ_mem _ _).2))⟩
  μ_natural f g := Subtype.ext (matTensor_map F f.1 g.1)
  associativity U V W := Subtype.ext (μ_associativity F U V W)
  symmetry U V := Subtype.ext (μ_symmetry F U V)

instance [∀ X Y, IsIso (F.μ X Y)] (U V : Sums.{t} R A) : IsIso ((mapMonoidal F).μ U V) :=
  (diagIso (U := (mapObj F.toFunctor U).tensor (mapObj F.toFunctor V))
    (V := mapObj F.toFunctor (U.tensor V)) id id (fun _ => (F.μ_mem _ _).1)
    (fun i => (closedDegZero_inv _ (F.μ_mem (U.obj i.1) (V.obj i.2))).1)
    (fun _ => congrArg _ (IsIso.hom_inv_id _)) (fun _ => congrArg _ (IsIso.inv_hom_id _))).isIso_hom

end Sums

namespace Twisted

theorem diff_μ (X Y : Twisted R A) : diff ((mapObj F.toFunctor X).tensor (mapObj F.toFunctor Y))
    (mapObj F.toFunctor (X.tensor Y)) (F.μ X.obj Y.obj) = 0 := by
  have h := F.μ_mem X.obj Y.obj
  have h₁ := F.μ_natural X.twist (𝟙 Y.obj)
  have h₂ := F.μ_natural (𝟙 X.obj) Y.twist
  rw [diff_apply h.1, h.2]
  simp only [F.map_id] at h₁ h₂
  simp [F.map_add, h₁, h₂]

/-- The monoidal functor between twisted objects. -/
@[simps! toFunctor μ]
def mapMonoidal : DGSymmetricMonoidalFunctor R (Twisted R A) (Twisted R B) where
  toFunctor := map F.toFunctor
  map_add _ _ := (map F.toFunctor).map_add
  map_smul r f := (map F.toFunctor).map_smul r f
  map_mem := IsDGFunctor.map_mem (F := map F.toFunctor)
  map_d := IsDGFunctor.map_d (F := map F.toFunctor)
  μ X Y := F.μ X.obj Y.obj
  μ_mem X Y := ⟨(F.μ_mem X.obj Y.obj).1, diff_μ F X Y⟩
  μ_natural f g := F.μ_natural f g
  associativity X Y Z := F.associativity X.obj Y.obj Z.obj
  symmetry X Y := F.symmetry X.obj Y.obj

instance [∀ X Y, IsIso (F.μ X Y)] (X Y : Twisted R A) : IsIso ((mapMonoidal F).μ X Y) :=
  ⟨(inferInstance : IsIso (F.μ X.obj Y.obj)).out⟩

end Twisted

end CategoryTheory
