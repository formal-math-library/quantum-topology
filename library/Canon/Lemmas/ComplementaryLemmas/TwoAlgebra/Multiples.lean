/-
The pentagon and triangle equations for multiples of 2-cells that preserve marked elements.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Laws
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.OfHom

/-!
# Rescaled associators and unitors

A 2-cell of the Morita bicategory that carries the marked element of its source to a multiple of the
marked element of its target is followed through composites and tensor products. For bimodules of
homomorphisms of algebras the pentagon and the triangle equation become equations between scalars.

## Main results

* `ComplementaryLemmas.TwoAlgebraCells.pentagon_iff`: one side of the pentagon has three associators, the
  other has two.
* `ComplementaryLemmas.TwoAlgebraCells.triangle_iff`: the scalar of the left unitor is that of the
  associator times that of the right unitor.
-/

universe u

open CategoryTheory Bicategory Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebraCells

variable {k : Type u} [CommRing k] {A B C D A' B' C' X Y Z W P Q : Alg2.{u} k}

/-- The 2-cell `η` carries the marked element to `c` times the marked element. -/
class Multiplies {f g : A ⟶ B} [Based f] [Based g] (η : f ⟶ g) (c : outParam k) : Prop where
  map_base : η (Based.base (f := f)) = c • Based.base (f := g)

open Based (base)

namespace Multiplies

variable {f g h : A ⟶ B} [Based f] [Based g] [Based h]

instance (priority := low) of_preserves (η : f ⟶ g) [Preserves η] : Multiplies η 1 :=
  ⟨(Preserves.map_base (η := η)).trans (one_smul k _).symm⟩

instance comp (η : f ⟶ g) (θ : g ⟶ h) (c d : k) [Multiplies η c] [Multiplies θ d] :
    Multiplies (η ≫ θ) (c * d) :=
  ⟨by
    rw [mul_smul, ← map_base (η := θ), ← map_smul θ, ← map_base (η := η)]
    rfl⟩

instance trans (e : f ≅ g) (e' : g ≅ h) (c d : k) [Multiplies e.hom c] [Multiplies e'.hom d] :
    Multiplies (e ≪≫ e').hom (c * d) :=
  comp e.hom e'.hom c d

instance whiskerLeft (l : C ⟶ A) [Based l] (η : f ⟶ g) (c : k) [Multiplies η c] :
    Multiplies (l ◁ η) c :=
  ⟨(congrArg (tmul l.str g.str base) (map_base (η := η))).trans (map_smul _ _ _)⟩

instance whiskerRight (η : f ⟶ g) (l : B ⟶ C) [Based l] (c : k) [Multiplies η c] :
    Multiplies (η ▷ l) c :=
  ⟨(congrArg (fun x => tmul g.str l.str x base) (map_base (η := η))).trans
    (LinearMap.map_smul₂ _ _ _ _)⟩

instance tensorHomIso {f' g' : A' ⟶ B'} [Based f'] [Based g'] (e : f ≅ g) (e' : f' ≅ g') (c d : k)
    [Multiplies e.hom c] [Multiplies e'.hom d] :
    Multiplies ((tensorAssociator k).tensorHomIso e e').hom (c * d) :=
  ⟨(congrArg₂ (fun x y => x ⊗ₜ[k] y) (map_base (η := e.hom)) (map_base (η := e'.hom))).trans
    (TensorProduct.smul_tmul_smul c d _ _)⟩

instance whiskerLeftIso (l : C ⟶ A) [Based l] (e : f ≅ g) (c : k) [Multiplies e.hom c] :
    Multiplies (Bicategory.whiskerLeftIso l e).hom c :=
  whiskerLeft l e.hom c

instance whiskerRightIso (e : f ≅ g) (l : B ⟶ C) [Based l] (c : k) [Multiplies e.hom c] :
    Multiplies (Bicategory.whiskerRightIso e l).hom c :=
  whiskerRight e.hom l c

instance bicategoricalComp {m : A ⟶ B} [Based m] (η : f ⟶ g) (θ : h ⟶ m)
    [BicategoricalCoherence g h]
    [Preserves (BicategoricalCoherence.iso (f := g) (g := h)).hom] (c d : k) [Multiplies η c]
    [Multiplies θ d] : Multiplies (η ⊗≫ θ) (c * d) := by
  have := comp (BicategoricalCoherence.iso (f := g) (g := h)).hom θ 1 d
  rw [one_mul] at this
  exact comp η (_ ≫ θ) c d

instance tensorRightIso₂₃ {x₁ : A ⟶ B} {x₂ : B ⟶ C} {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'} {y₃ : C' ⟶ C}
    [Based x₁] [Based x₂] [Based y₁] [Based y₂] [Based y₃] (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (c : k)
    [Multiplies e.hom c] (Z : Alg2.{u} k) :
    Multiplies ((tensorAssociator k).tensorRightIso₂₃ e Z).hom c := by
  unfold TensorAssociator.tensorRightIso₂₃
  exact ⟨map_base.trans (by simp)⟩

instance tensorLeftIso₂₃ (Z : Alg2.{u} k) {x₁ : A ⟶ B} {x₂ : B ⟶ C} {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'}
    {y₃ : C' ⟶ C} [Based x₁] [Based x₂] [Based y₁] [Based y₂] [Based y₃]
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (c : k) [Multiplies e.hom c] :
    Multiplies ((tensorAssociator k).tensorLeftIso₂₃ Z e).hom c := by
  unfold TensorAssociator.tensorLeftIso₂₃
  exact ⟨map_base.trans (by simp)⟩

instance tensorLeftToId (Z : Alg2.{u} k) {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ A} [Based x] [Based y]
    [Based z] (e : x ≫ y ≫ z ≅ 𝟙 A) (c : k) [Multiplies e.hom c] :
    Multiplies (TwoAlgebraLaws.tensorLeftToId (tensorAssociator k) Z e).hom c := by
  unfold TwoAlgebraLaws.tensorLeftToId
  exact ⟨map_base.trans (by simp)⟩

instance tensorRightToId {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ A} [Based x] [Based y] [Based z]
    (e : x ≫ y ≫ z ≅ 𝟙 A) (c : k) [Multiplies e.hom c] (Z : Alg2.{u} k) :
    Multiplies (TwoAlgebraLaws.tensorRightToId (tensorAssociator k) e Z).hom c := by
  unfold TwoAlgebraLaws.tensorRightToId
  exact ⟨map_base.trans (by simp)⟩

end Multiplies

/-- Multiplication by a unit of the ground ring, as an automorphism of a bimodule. -/
def scale (c : kˣ) (f : A ⟶ B) : f ≅ f :=
  BimoduleCat.isoMk (LinearEquiv.smulOfUnit c)
    ⟨fun a x => (map_smul (f.str.lsmul a) (c : k) x).symm,
      fun b x => (map_smul (f.str.rsmul b) (c : k) x).symm⟩

instance multiplies_scale (c : kˣ) (f : A ⟶ B) [Based f] : Multiplies (scale c f).hom (c : k) :=
  ⟨rfl⟩

/-- Two 2-cells out of a cyclic 1-cell agree if and only if they agree at the marked element. -/
theorem eq_iff_of_multiplies {f g : A ⟶ B} [Based f] [Based g] [Cyclic f] (η θ : f ⟶ g) {c d : k}
    [Multiplies η c] [Multiplies θ d] : η = θ ↔ c • (base : g.carrier) = d • (base : g.carrier) := by
  refine ⟨fun h => ?_, fun h => hom₂_ext_apply fun y => ?_⟩
  · exact (Multiplies.map_base (η := η)).symm.trans
      ((congrArg (fun t : f ⟶ g => t base) h).trans (Multiplies.map_base (η := θ)))
  · obtain ⟨a, rfl⟩ := Cyclic.exists_lsmul (f := f) y
    rw [map_lsmul, map_lsmul, Multiplies.map_base (η := η), Multiplies.map_base (η := θ), h]

/-- The bimodule is that of a homomorphism of algebras, with the marked element `1`. -/
class IsOfHom (f : A ⟶ B) [Based f] : Prop where
  exists_iso : ∃ (h : B.carrier →ₐ[k] A.carrier) (e : f ≅ ofHom h), Preserves e.hom

namespace IsOfHom

instance ofHom (h : B.carrier →ₐ[k] A.carrier) : IsOfHom (TwoAlgebraCells.ofHom h) :=
  ⟨h, Iso.refl _, inferInstance⟩

instance id (A : Alg2.{u} k) : IsOfHom (𝟙 A) :=
  ⟨_, idOfHom A, inferInstance⟩

instance assocApp (A B C : Alg2.{u} k) : IsOfHom ((tensorAssociator k).assocApp A B C) :=
  ⟨_, assocOfHom A B C, inferInstance⟩

instance comp (f : A ⟶ B) (g : B ⟶ C) [Based f] [Based g] [hf : IsOfHom f] [hg : IsOfHom g] :
    IsOfHom (f ≫ g) := by
  obtain ⟨h, e, he⟩ := hf
  obtain ⟨h', e', he'⟩ := hg
  exact ⟨_, Bicategory.whiskerRightIso e g ≪≫ Bicategory.whiskerLeftIso _ e' ≪≫ ofHomComp h h',
    inferInstance⟩

instance tensorHom (f : A ⟶ B) (g : A' ⟶ B') [Based f] [Based g] [hf : IsOfHom f]
    [hg : IsOfHom g] : IsOfHom ((tensorAssociator k).tensorHom f g) := by
  obtain ⟨h, e, he⟩ := hf
  obtain ⟨h', e', he'⟩ := hg
  exact ⟨_, (tensorAssociator k).tensorHomIso e e' ≪≫ ofHomTensor h h', inferInstance⟩

/-- Different multiples of the marked element are different over a faithful algebra. -/
theorem smul_base_inj (f : A ⟶ B) [Based f] [hf : IsOfHom f] [FaithfulSMul k A.carrier] {c d : k} :
    c • (base : f.carrier) = d • (base : f.carrier) ↔ c = d := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨h', e, he⟩ := hf
  have h1 := congrArg (fun x => e.hom x) h
  simp only [map_smul, Preserves.map_base (η := e.hom)] at h1
  refine FaithfulSMul.algebraMap_injective k A.carrier ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h1

end IsOfHom

variable {XY YZ ZW XYZ YZW T : Alg2.{u} k}

section Pentagon

variable {xy : XY ⟶ (tensorAssociator k).tensorObj X Y}
  {yz : YZ ⟶ (tensorAssociator k).tensorObj Y Z} {zw : ZW ⟶ (tensorAssociator k).tensorObj Z W}
  {xy_z : XYZ ⟶ (tensorAssociator k).tensorObj XY Z}
  {x_yz : XYZ ⟶ (tensorAssociator k).tensorObj X YZ}
  {yz_w : YZW ⟶ (tensorAssociator k).tensorObj YZ W}
  {y_zw : YZW ⟶ (tensorAssociator k).tensorObj Y ZW}
  {xyz_w : T ⟶ (tensorAssociator k).tensorObj XYZ W}
  {xy_zw : T ⟶ (tensorAssociator k).tensorObj XY ZW}
  {x_yzw : T ⟶ (tensorAssociator k).tensorObj X YZW}
  [Based xy] [Based yz] [Based zw] [Based xy_z] [Based x_yz] [Based yz_w] [Based y_zw]
  [Based xyz_w] [Based xy_zw] [Based x_yzw] [Cyclic zw] [Cyclic y_zw] [Cyclic x_yzw]
  [IsOfHom xy] [IsOfHom xy_z] [IsOfHom xyz_w] [FaithfulSMul k T.carrier]
  (xyz : x_yz ≫ (tensorAssociator k).tensorHom (𝟙 X) yz ≅
    xy_z ≫ (tensorAssociator k).tensorHom xy (𝟙 Z) ≫ (tensorAssociator k).assocApp X Y Z)
  (yzw : y_zw ≫ (tensorAssociator k).tensorHom (𝟙 Y) zw ≅
    yz_w ≫ (tensorAssociator k).tensorHom yz (𝟙 W) ≫ (tensorAssociator k).assocApp Y Z W)
  (xy_z_w : xy_zw ≫ (tensorAssociator k).tensorHom (𝟙 XY) zw ≅
    xyz_w ≫ (tensorAssociator k).tensorHom xy_z (𝟙 W) ≫ (tensorAssociator k).assocApp XY Z W)
  (x_yz_w : x_yzw ≫ (tensorAssociator k).tensorHom (𝟙 X) yz_w ≅
    xyz_w ≫ (tensorAssociator k).tensorHom x_yz (𝟙 W) ≫ (tensorAssociator k).assocApp X YZ W)
  (x_y_zw : x_yzw ≫ (tensorAssociator k).tensorHom (𝟙 X) y_zw ≅
    xy_zw ≫ (tensorAssociator k).tensorHom xy (𝟙 ZW) ≫ (tensorAssociator k).assocApp X Y ZW)

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 4000000 in
-- the marked element is followed through all 2-cells of the two sides
/-- The pentagon equation for associators that multiply the marked elements by scalars. -/
theorem pentagon_iff {c₁ c₂ c₃ c₄ c₅ : k} [Multiplies xyz.hom c₁] [Multiplies yzw.hom c₂]
    [Multiplies xy_z_w.hom c₃] [Multiplies x_yz_w.hom c₄] [Multiplies x_y_zw.hom c₅] :
    TwoAlgebraLaws.Pentagon (pentagonator k) xyz yzw xy_z_w x_yz_w x_y_zw ↔
      c₂ * (c₄ * c₁) = c₅ * c₃ := by
  unfold TwoAlgebraLaws.Pentagon
  rw [eq_iff_of_multiplies, IsOfHom.smul_base_inj]
  simp only [one_mul, mul_one]

end Pentagon

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 4000000 in
-- the marked element is followed through all 2-cells of the two sides
/-- The triangle equation for an associator and unitors that multiply the marked elements by
scalars. -/
theorem triangle_iff {xy : X ⟶ (tensorAssociator k).tensorObj X Y}
    {yz : Z ⟶ (tensorAssociator k).tensorObj Y Z} {xz : T ⟶ (tensorAssociator k).tensorObj X Z}
    {e : Y ⟶ (tensorUnit k).unit} [Based xy] [Based yz] [Based xz] [Based e] [Cyclic yz] [Cyclic xz]
    [Cyclic e] [IsOfHom xz] [FaithfulSMul k T.carrier]
    (xyz : xz ≫ (tensorAssociator k).tensorHom (𝟙 X) yz ≅
      xz ≫ (tensorAssociator k).tensorHom xy (𝟙 Z) ≫ (tensorAssociator k).assocApp X Y Z)
    (left : yz ≫ (tensorAssociator k).tensorHom e (𝟙 Z) ≫ (tensorUnit k).lApp Z ≅ 𝟙 Z)
    (right : xy ≫ (tensorAssociator k).tensorHom (𝟙 X) e ≫ (tensorUnit k).rApp X ≅ 𝟙 X)
    {c l r : k} [Multiplies xyz.hom c] [Multiplies left.hom l] [Multiplies right.hom r] :
    TwoAlgebraLaws.Triangle (twoUnitors k) xyz left right ↔ l = c * r := by
  unfold TwoAlgebraLaws.Triangle
  rw [eq_iff_of_multiplies, IsOfHom.smul_base_inj]
  simp only [one_mul]

end ComplementaryLemmas.TwoAlgebraCells
