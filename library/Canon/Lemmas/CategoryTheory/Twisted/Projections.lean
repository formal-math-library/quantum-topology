/-
Projections of the complexes of morphisms from a twisted direct sum.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Inclusion
import Canon.Lemmas.CategoryTheory.Twisted.Pieces
import Canon.Lemmas.ChainFactorization.DerivedExtension.Projection

/-!
# Projections of morphisms from a twisted direct sum

Projections of the complexes of morphisms between the summands of two twisted direct sums, which
commute with the twists, make one of the complex of morphisms between the twisted direct sums.

## Main definitions

* `CategoryTheory.Twisted.entrywiseProjection`

## Main results

* `CategoryTheory.Twisted.mem_range_of_opening`: morphisms that are boundaries after an opening.
-/

universe t w v v₁ u

noncomputable section

namespace ChainFactorization.DerivedExtension.GComplex

variable {R : Type w} [CommRing R] {M : GComplex.{w, v} R}

/-- The image of a projection of a triangular product is one. -/
theorem IsProduct.image {I : Type u} {r : I → ℕ} {A : I → GComplex.{w, v₁} R}
    {ev : ∀ i, M.carrier →ₗ[R] (A i).carrier} (h : M.IsProduct r A ev) (P : M.Projection)
    (Q : ∀ i, (A i).Projection) (hPQ : ∀ i x, ev i (P.proj x) = (Q i).proj (ev i x)) :
    P.image.IsProduct r (fun i => (Q i).image) fun i =>
      (ev i).restrict fun x hx => (Q i).mem_range.2 (by rw [← hPQ, P.mem_range.1 hx]) where
  mem hx i := h.mem hx i
  eq_zero hx hx' := Subtype.ext (h.eq_zero hx fun i => congrArg Subtype.val (hx' i))
  exists_mem {n y} hy := by
    obtain ⟨x, hx, hxy⟩ := h.exists_mem (y := fun i => (y i).1) hy
    have hPx : P.proj x = x := by
      rw [← sub_eq_zero]
      refine h.eq_zero (sub_mem (P.proj_mem hx) hx) fun i => ?_
      rw [map_sub, hPQ, hxy, (Q i).mem_range.1 (y i).2, sub_self]
    exact ⟨⟨x, P.mem_range.2 hPx⟩, hx, fun i => Subtype.ext (hxy i)⟩
  ev_d {n x} i hx hx' := Subtype.ext (h.ev_d i hx fun j hj => congrArg Subtype.val (hx' j hj))

end ChainFactorization.DerivedExtension.GComplex

namespace CategoryTheory

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
open scoped DirectSum

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

namespace Sums

variable {X X' Y Y' : Sums.{t} R C}

/-- Linear maps on the entries of matrices. -/
def entrywise (π : ∀ i j, (X.obj i ⟶ Y.obj j) →ₗ[R] (X.obj i ⟶ Y.obj j))
    (hπ : ∀ {i j n f}, f ∈ homDeg (X.obj i) (Y.obj j) n → π i j f ∈ homDeg (X.obj i) (Y.obj j) n) :
    (X ⟶ Y) →ₗ[R] (X ⟶ Y) where
  toFun f := ⟨fun i => DirectSum.lmap (π i) (f.1 i), bounded_induction (P := fun f =>
    (fun i => DirectSum.lmap (π i) (f i)) ∈ bounded X Y) f.2
      (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _)
      (fun f g hf hg => by simp only [Pi.add_apply, map_add]; exact add_mem hf hg)
      fun n f hf => matDeg_le_bounded n fun i j => hπ (hf i j)⟩
  map_add' f g := Subtype.ext (funext fun i => map_add (DirectSum.lmap (π i)) (f.1 i) (g.1 i))
  map_smul' c f := Subtype.ext (funext fun i => map_smul (DirectSum.lmap (π i)) c (f.1 i))

variable {π : ∀ i j, (X.obj i ⟶ Y.obj j) →ₗ[R] (X.obj i ⟶ Y.obj j)}
  {hπ : ∀ {i j n f}, f ∈ homDeg (X.obj i) (Y.obj j) n → π i j f ∈ homDeg (X.obj i) (Y.obj j) n}

theorem entrywise_comp_left {π' : ∀ i j, (X'.obj i ⟶ Y.obj j) →ₗ[R] (X'.obj i ⟶ Y.obj j)}
    {hπ' : ∀ {i j n f}, f ∈ homDeg (X'.obj i) (Y.obj j) n →
      π' i j f ∈ homDeg (X'.obj i) (Y.obj j) n}
    {g : X' ⟶ X} (h : ∀ i k j f, π' i j (g.1 i k ≫ f) = g.1 i k ≫ π k j f) (f : X ⟶ Y) :
    entrywise π' hπ' (g ≫ f) = g ≫ entrywise π hπ f := by
  refine Subtype.ext (funext fun i => ?_)
  let S (k : X.ι) : Submodule R (X'.obj i ⟶ X.obj k) :=
    { carrier := {a | ∀ j b, π' i j (a ≫ b) = a ≫ π k j b}
      add_mem' := fun ha hb j b => by simp only [Preadditive.add_comp, map_add, ha j b, hb j b]
      zero_mem' := fun j b => by simp
      smul_mem' := fun c a ha j b => by simp only [Linear.smul_comp, map_smul, ha j b] }
  refine row_induction (R := R) (P := fun r => DirectSum.lmap (π' i) (mul f.1 r) =
    mul (entrywise π hπ f).1 r) (S := S) (fun k => h i k) (by simp only [map_zero])
    (fun r r' hr hr' => by simp only [map_add, hr, hr']) fun k a ha => ?_
  rw [mul_single, mul_single]
  exact row_ext fun j => ha j _

theorem entrywise_comp_right {π' : ∀ i j, (X.obj i ⟶ Y'.obj j) →ₗ[R] (X.obj i ⟶ Y'.obj j)}
    {hπ' : ∀ {i j n f}, f ∈ homDeg (X.obj i) (Y'.obj j) n →
      π' i j f ∈ homDeg (X.obj i) (Y'.obj j) n}
    {g : Y ⟶ Y'} (h : ∀ i j k f, π' i k (f ≫ g.1 j k) = π i j f ≫ g.1 j k) (f : X ⟶ Y) :
    entrywise π' hπ' (f ≫ g) = entrywise π hπ f ≫ g := by
  refine Subtype.ext (funext fun i => ?_)
  refine lift_ext (F := DirectSum.lmap (π' i) ∘ₗ mul g.1) (G := mul g.1 ∘ₗ DirectSum.lmap (π i))
    (fun j a => ?_) (f.1 i)
  have h₁ : DirectSum.lmap (π i) (single Y j a) = single Y j (π i j a) := by
    classical
    exact DirectSum.lmap_lof _ _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁, mul_single, mul_single]
  exact row_ext fun k => h i j k a

end Sums

namespace Twisted

open Sums

/-- An entry of a morphism to an object. -/
def entryAt (X : Sums.{t} R C) (Z : C) (i : X.ι) : (X ⟶ Sums.of Z) →ₗ[R] (X.obj i ⟶ Z) :=
  component (X.obj i) (Sums.of Z) PUnit.unit ∘ₗ restrict X (Sums.of Z) i

theorem ext_entryAt {X : Sums.{t} R C} {Z : C} {f g : X ⟶ Sums.of Z}
    (h : ∀ i, entryAt X Z i f = entryAt X Z i g) : f = g :=
  Subtype.ext (funext fun i => row_ext fun _ => h i)

/-- The morphisms to an object are a triangular product. -/
theorem isProduct_of {X : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ} (hX : X.HasRank r) (Z : C) :
    (GComplex.hom X (of R Z)).IsProduct r (fun i => GComplex.hom (X.obj.obj i) Z)
      (entryAt X.obj Z) where
  mem hf i := hf i PUnit.unit
  eq_zero _ h := ext_entryAt (g := 0) h
  exists_mem {n y} hy := ⟨⟨fun i => single (Sums.of Z) PUnit.unit (y i),
    matDeg_le_bounded n fun i => single_apply_mem (hy i)⟩, fun i => single_apply_mem (hy i),
      fun i => single_apply_self (Y := Sums.of Z) PUnit.unit (y i)⟩
  ev_d {n f} i hf h := by
    have h₁ := (isProduct hX (of R Z)).ev_d i hf fun j hj => ext_entryAt (g := 0) fun _ => h j hj
    have h₂ := diff_ofObj (Sums.of (X.obj.obj i)) (of R Z) (restrict X.obj (Sums.of Z) i f)
    exact congrArg (component (X.obj.obj i) (Sums.of Z) PUnit.unit) (h₁.trans (h₂.trans
      ((congrArg (d (Sums.of (X.obj.obj i)) (Sums.of Z) (restrict X.obj (Sums.of Z) i f) + ·)
        (Limits.comp_zero (C := Sums.{t} R C))).trans (add_zero _))))

end Twisted

/-- Projections of the complexes of morphisms between the summands that commute with the twists make
a projection of the complex of morphisms. -/
@[simps]
def Twisted.entrywiseProjection (X Y : Twisted R (Sums.{t} R C))
    (P : ∀ i j, (GComplex.hom (X.obj.obj i) (Y.obj.obj j)).Projection)
    (hX : ∀ i k j f, (P i j).proj (X.twist.1 i k ≫ f) = X.twist.1 i k ≫ (P k j).proj f)
    (hY : ∀ i j k f, (P i k).proj (f ≫ Y.twist.1 j k) = (P i j).proj f ≫ Y.twist.1 j k) :
    (GComplex.hom X Y).Projection where
  proj := Sums.entrywise (fun i j => (P i j).proj) fun h => (P _ _).proj_mem h
  proj_proj f := Subtype.ext (funext fun i => Sums.row_ext fun j => (P i j).proj_proj _)
  proj_mem hf i j := (P i j).proj_mem (hf i j)
  d_proj f := by
    let Φ : (X.obj ⟶ Y.obj) →ₗ[R] (X.obj ⟶ Y.obj) :=
      Sums.entrywise (fun i j => (P i j).proj) fun h => (P _ _).proj_mem h
    have hΦ {n : ℤ} {f : X.obj ⟶ Y.obj} (hf : f ∈ homDeg X.obj Y.obj n) :
        Φ f ∈ homDeg X.obj Y.obj n := fun i j => (P i j).proj_mem (hf i j)
    have hd (f : X.obj ⟶ Y.obj) : d X.obj Y.obj (Φ f) = Φ (d X.obj Y.obj f) :=
      Subtype.ext (funext fun i => Sums.row_ext fun j => (P i j).d_proj _)
    show diff X Y (Φ f) = Φ (diff X Y f)
    induction f using hom_induction with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | homogeneous n f hf =>
      rw [diff_apply (X := X) (Y := Y) (hΦ hf), diff_apply (X := X) (Y := Y) hf, map_sub, map_add,
        map_negOnePow_smul, hd, Sums.entrywise_comp_left hX, Sums.entrywise_comp_right hY]

section Tensor

variable [DGSymmetricMonoidalCategory R C]

open DGSymmetricMonoidalCategory

namespace Twisted

open Sums

theorem entryAt_comp {X : Sums.{t} R C} {Y Y' : C} (F : X ⟶ Sums.of Y) (E : Y ⟶ Y') (i : X.ι) :
    entryAt X Y' i (F ≫ (Sums.inclusion R C).map E) = entryAt X Y i F ≫ E :=
  lift_ext (F := DirectSum.component R PUnit _ PUnit.unit ∘ₗ mul (ofHom R E))
    (G := Linear.rightComp R (X.obj i) E ∘ₗ DirectSum.component R PUnit _ PUnit.unit)
    (fun j a => (congrArg (fun r : Row _ (Sums.of Y') => r PUnit.unit)
      (mul_diag (U := Sums.of Y) (V := Sums.of Y') id (fun _ => E) j a)).trans
        ((single_apply_self (Y := Sums.of Y') PUnit.unit (a ≫ E)).trans
          (congrArg (· ≫ E) (single_apply_self (Y := Sums.of Y) PUnit.unit a).symm))) (F.1 i)

theorem tensor_twist_apply (W : C) (X : Twisted R (Sums.{t} R C)) (i j) :
    ((of R W).tensor X).twist.1 i j = tensorHom (𝟙 W) (X.twist.1 i.2 j.2) := by
  have h₁ : ((of R W).tensor X).twist = tensorHom (𝟙 (Sums.of W)) X.twist :=
    (congrArg (· + _) (LinearMap.map_zero₂ tensorHom (𝟙 X.obj))).trans (zero_add _)
  rw [h₁]
  exact (rowTensor_apply (one (Sums.of W) PUnit.unit) (X.twist.1 i.2) PUnit.unit j.2).trans
    (congrArg (fun a => tensorHom a (X.twist.1 i.2 j.2))
      (single_apply_self (Y := Sums.of W) PUnit.unit (𝟙 W)))

theorem entryAt_tensorHom_comp {W W' Y : C} (f : W' ⟶ W) (X : Sums.{t} R C)
    (F : tensorObj (Sums.of W) X ⟶ Sums.of Y) (i) :
    entryAt (tensorObj (Sums.of W') X) Y i
      (tensorHom ((Sums.inclusion R C).map f) (𝟙 X) ≫ F) =
        tensorHom f (𝟙 (X.obj i.2)) ≫ entryAt (tensorObj (Sums.of W) X) Y i F := by
  have h : Sums.matTensor (ofHom.{t} R f) (one X) = _ := matTensor_diag _ _ id fun _ => 𝟙 _
  refine (congrArg (fun g : Mat _ _ => mul F.1 (g i) PUnit.unit) h).trans ?_
  exact congrArg (fun r : Row _ (Sums.of Y) => r PUnit.unit)
    (mul_single (X := tensorObj (Sums.of W) X) F.1 i (tensorHom f (𝟙 (X.obj i.2))))

/-- **Morphisms that are boundaries after an opening.**  Suppose that, for every summand of `X`, the
morphisms to `Y` are those in the image of a projection after composition with `f` and `g`, and that
these projections commute with the twist.  Then a closed morphism from `W ⊗ X` to `Y` is a boundary
if it becomes one after this composition. -/
theorem mem_range_of_opening {X : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ} (hX : X.HasRank r)
    {W W' Y Y' : C} {f : W' ⟶ W} (hf : closedDegZero C f) {g : Y ⟶ Y'} (hg : closedDegZero C g)
    (P : ∀ i, (GComplex.hom (tensorObj W' (X.obj.obj i)) Y').Projection)
    (hP : ∀ i j a, (P i).proj (tensorHom (𝟙 W') (X.twist.1 i j) ≫ a) =
      tensorHom (𝟙 W') (X.twist.1 i j) ≫ (P j).proj a)
    (φ : ∀ i, (tensorObj W (X.obj.obj i) ⟶ Y) →ₗ[R] (P i).image.carrier)
    (hφ : ∀ i a, (φ i a).1 = tensorHom f (𝟙 _) ≫ a ≫ g)
    (h : ∀ i, IsHomologyIso (d _ _) (P i).image.d (φ i))
    {F : tensorObj (of R W) X ⟶ of R Y} (hF : d _ _ F = 0)
    (hFg : tensorHom ((inclusion R _).map ((Sums.inclusion R C).map f)) (𝟙 X) ≫ F ≫
      (inclusion R _).map ((Sums.inclusion R C).map g) ∈ LinearMap.range (d _ _)) :
    F ∈ LinearMap.range (d _ _) := by
  let f' : of.{t} R W' ⟶ of R W := (inclusion R _).map ((Sums.inclusion R C).map f)
  let g' : of.{t} R Y ⟶ of R Y' := (inclusion R _).map ((Sums.inclusion R C).map g)
  have hf' : closedDegZero _ f' :=
    (inclusion R _).closedDegZero_map ((Sums.inclusion R C).closedDegZero_map hf)
  have hg' : closedDegZero _ g' :=
    (inclusion R _).closedDegZero_map ((Sums.inclusion R C).closedDegZero_map hg)
  let Φ₀ : (tensorObj (of R W) X ⟶ of R Y) →ₗ[R] (tensorObj (of R W') X ⟶ of R Y') :=
    Linear.leftComp R _ (tensorHom f' (𝟙 X)) ∘ₗ Linear.rightComp R _ g'
  let Q : (GComplex.hom (tensorObj (of R W') X) (of R Y')).Projection :=
    entrywiseProjection _ _ (fun i _ => P i.2)
      (fun i k _ a => by
        rw [show (tensorObj (of R W') X).twist.1 i k = _ from tensor_twist_apply W' X i k]
        exact hP _ _ a)
      fun i _ _ a => by
        refine (congrArg (P i.2).proj (Limits.comp_zero (C := C))).trans ?_
        exact (map_zero (P i.2).proj).trans (Limits.comp_zero (C := C)).symm
  have hφ' (i) (a : tensorObj (of R W) X ⟶ of R Y) :
      entryAt (tensorObj (of R W') X).obj Y' i (Φ₀ a) =
        (φ i.2 (entryAt (tensorObj (of R W) X).obj Y i a)).1 :=
    (entryAt_tensorHom_comp f X.obj _ i).trans
      ((congrArg (tensorHom f (𝟙 (X.obj.obj i.2)) ≫ ·)
        (entryAt_comp (X := (tensorObj (of R W) X).obj) a g i)).trans (hφ i.2 _).symm)
  have hΦ (a) : Φ₀ a ∈ LinearMap.range Q.proj := Q.mem_range.2 (ext_entryAt fun i =>
    (congrArg (P i.2).proj (hφ' i a)).trans
      (((P i.2).mem_range.1 (φ i.2 _).2).trans (hφ' i a).symm))
  have hf₁ := closedDegZero_tensorHom hf' ((closedDegZero _).id_mem X)
  have hr (V : C) := HasRank.tensor (X := of R V) (r := fun _ => 0) (fun _ _ _ => rfl) hX
  have key : IsHomologyIso (d (tensorObj (of R W) X) (of R Y)) Q.image.d
      (LinearMap.codRestrict _ Φ₀ hΦ) := by
    refine (isProduct_of (hr W) Y).isHomologyIso (N := Q.image)
      ((isProduct_of (hr W') Y').image Q (fun i => P i.2) fun _ _ => rfl)
      (fun hx => comp_mem_of_left hf₁.1 (comp_mem_of_right hx hg'.1))
      (LinearMap.ext fun x => Subtype.ext ?_) (g := fun i => φ i.2) (fun i n x hx => ?_)
      (fun i x _ => Subtype.ext (hφ' i x)) fun i => h i.2
    · exact ((d_comp_of_left hf₁ (x ≫ g')).trans
        (congrArg (tensorHom f' (𝟙 X) ≫ ·) (d_comp_of_right x hg'))).symm
    · have hf₂ := closedDegZero_tensorHom hf ((closedDegZero C).id_mem (X.obj.obj i.2))
      exact (congrArg (· ∈ homDeg _ _ n) (hφ i.2 x)).mpr
        (comp_mem_of_left hf₂.1 (comp_mem_of_right hx hg.1))
  obtain ⟨y, hy⟩ := hFg
  exact key.2.1 F hF ⟨⟨Q.proj y, y, rfl⟩, Subtype.ext ((Q.d_proj y).trans
    ((congrArg Q.proj hy).trans (Q.mem_range.1 (hΦ F))))⟩

end Twisted

end Tensor

end CategoryTheory

end
