import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Laws

/-!
# Two-cells that multiply by an element of an algebra

A 2-cell between bimodules of homomorphisms of algebras is the multiplication by an element of the
target algebra. This file follows the elements through composites and tensor products. The pentagon
and the triangle equation for products along homomorphisms of algebras become equations between
elements.

## Main definitions

* `ComplementaryLemmas.TwoAlgebra.IsHomCell f φ`: the marked bimodule `f` is that of the homomorphism `φ`.
* `ComplementaryLemmas.TwoAlgebra.MultipliesBy η b`: the 2-cell `η` multiplies the marked element by `b`.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebra

open Based (base)

variable {k : Type u} [CommRing k] {A B C A' B' C' X Y Z W : Alg2.{u} k}

/-- The marked bimodule `f` is isomorphic to the bimodule of the homomorphism `φ` of algebras. -/
class IsHomCell (f : A ⟶ B) [Based f] (φ : outParam (A.carrier →ₐ[k] B.carrier)) : Prop where
  exists_marking : ∃ m : HomMarking f φ, Preserves m.hom

namespace IsHomCell

instance homCell (φ : A.carrier →ₐ[k] B.carrier) : IsHomCell (TwoAlgebra.homCell φ) φ :=
  ⟨.refl φ, inferInstance⟩

instance id (A : Alg2.{u} k) : IsHomCell (𝟙 A) (AlgHom.id k A.carrier) :=
  ⟨.id A, inferInstance⟩

instance comp (f : A ⟶ B) (g : B ⟶ C) [Based f] [Based g] (φ : A.carrier →ₐ[k] B.carrier)
    (ψ : B.carrier →ₐ[k] C.carrier) [hf : IsHomCell f φ] [hg : IsHomCell g ψ] :
    IsHomCell (f ≫ g) (ψ.comp φ) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m.comp n, inferInstance⟩

instance tensorHom (f : A ⟶ B) (g : A' ⟶ B') [Based f] [Based g] (φ : A.carrier →ₐ[k] B.carrier)
    (ψ : A'.carrier →ₐ[k] B'.carrier) [hf : IsHomCell f φ] [hg : IsHomCell g ψ] :
    IsHomCell ((tensorAssociator k).tensorHom f g) (tensorAlgHom φ ψ) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  exact ⟨m.tensor n, inferInstance⟩

instance assocApp (A B C : Alg2.{u} k) :
    IsHomCell ((tensorAssociator k).assocApp A B C) (assocEquiv A B C).toAlgHom :=
  ⟨HomMarking.companion (assocEquiv A B C) rfl, preserves_companionAssoc k A B C⟩

instance lApp (A : Alg2.{u} k) : IsHomCell ((tensorUnit k).lApp A) (leftEquiv A).toAlgHom :=
  ⟨HomMarking.companion (leftEquiv A) rfl, preserves_companionLeft k A⟩

instance rApp (A : Alg2.{u} k) : IsHomCell ((tensorUnit k).rApp A) (rightEquiv A).toAlgHom :=
  ⟨HomMarking.companion (rightEquiv A) rfl, preserves_companionRight k A⟩

variable (f : A ⟶ B) [Based f] {φ : A.carrier →ₐ[k] B.carrier}

/-- The marked element generates the bimodule of a homomorphism as a right module. -/
instance (priority := low) rightCyclic [hf : IsHomCell f φ] : RightCyclic f := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨fun y => ⟨m.hom y, ?_⟩⟩
  rw [← Preserves.map_base (η := m.inv), ← map_rsmul]
  exact (congrArg m.inv (one_mul (M := B.carrier) (m.hom y))).trans (hom_inv_apply m y)

/-- An element of the source algebra moves past the marked element through the homomorphism. -/
theorem lsmul_base [hf : IsHomCell f φ] (a : A.carrier) :
    f.str.lsmul a (base : f.carrier) = f.str.rsmul (op (φ a)) (base : f.carrier) := by
  obtain ⟨m, hm⟩ := hf
  rw [← Preserves.map_base (η := m.inv), ← map_lsmul, ← map_rsmul]
  exact congrArg m.inv ((mul_one (φ a)).trans (one_mul (φ a)).symm)

/-- Different multiples of the marked element are different. -/
theorem rsmul_base_inj [hf : IsHomCell f φ] {b b' : B.carrier} :
    f.str.rsmul (op b) (base : f.carrier) = f.str.rsmul (op b') (base : f.carrier) ↔ b = b' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨m, hm⟩ := hf
  have h' := congrArg (fun x => m.hom x) h
  simp only [map_rsmul, Preserves.map_base (η := m.hom)] at h'
  exact (one_mul b).symm.trans (h'.trans (one_mul b'))

end IsHomCell

/-- The element `b ⊗ b'` of a tensor product of algebras. -/
def tensorElement (b : B.carrier) (b' : B'.carrier) :
    ((tensorAssociator k).tensorObj B B').carrier :=
  b ⊗ₜ[k] b'

/-- The 2-cell `η` carries the marked element to the marked element times `b`. -/
class MultipliesBy {f g : A ⟶ B} [Based f] [Based g] (η : f ⟶ g) (b : outParam B.carrier) :
    Prop where
  map_base : η (base : f.carrier) = g.str.rsmul (op b) (base : g.carrier)

namespace MultipliesBy

variable {f g h : A ⟶ B} [Based f] [Based g] [Based h]

instance (priority := low) of_preserves (η : f ⟶ g) [Preserves η] : MultipliesBy η 1 :=
  ⟨(Preserves.map_base (η := η)).trans (by rw [op_one, map_one]; rfl)⟩

instance comp (η : f ⟶ g) (θ : g ⟶ h) (b c : B.carrier) [MultipliesBy η b] [MultipliesBy θ c] :
    MultipliesBy (η ≫ θ) (c * b) :=
  ⟨by
    rw [op_mul, map_mul]
    refine (congrArg θ (map_base (η := η))).trans ((map_rsmul θ _ _).trans ?_)
    rw [map_base (η := θ)]
    rfl⟩

instance trans (e : f ≅ g) (e' : g ≅ h) (b c : B.carrier) [MultipliesBy e.hom b]
    [MultipliesBy e'.hom c] : MultipliesBy (e ≪≫ e').hom (c * b) :=
  comp e.hom e'.hom b c

instance whiskerLeft (l : C ⟶ A) [Based l] (η : f ⟶ g) (b : B.carrier) [MultipliesBy η b] :
    MultipliesBy (l ◁ η) b :=
  ⟨congrArg (tmul l.str g.str base) (map_base (η := η))⟩

instance whiskerRight (η : f ⟶ g) (l : B ⟶ C) [Based l] (b : B.carrier)
    (ψ : B.carrier →ₐ[k] C.carrier) [MultipliesBy η b] [IsHomCell l ψ] :
    MultipliesBy (η ▷ l) (ψ b) :=
  ⟨(congrArg (fun x => tmul g.str l.str x base) (map_base (η := η))).trans
    ((tmul_rsmul b base base).trans (congrArg (tmul g.str l.str base) (IsHomCell.lsmul_base l b)))⟩

instance whiskerLeftIso (l : C ⟶ A) [Based l] (e : f ≅ g) (b : B.carrier) [MultipliesBy e.hom b] :
    MultipliesBy (Bicategory.whiskerLeftIso l e).hom b :=
  whiskerLeft l e.hom b

instance whiskerRightIso (e : f ≅ g) (l : B ⟶ C) [Based l] (b : B.carrier)
    (ψ : B.carrier →ₐ[k] C.carrier) [MultipliesBy e.hom b] [IsHomCell l ψ] :
    MultipliesBy (Bicategory.whiskerRightIso e l).hom (ψ b) :=
  whiskerRight e.hom l b ψ

instance tensorHomIso {f' g' : A' ⟶ B'} [Based f'] [Based g'] (e : f ≅ g) (e' : f' ≅ g')
    (b : B.carrier) (b' : B'.carrier) [MultipliesBy e.hom b] [MultipliesBy e'.hom b'] :
    MultipliesBy ((tensorAssociator k).tensorHomIso e e').hom (tensorElement b b') :=
  ⟨congrArg₂ (fun x y => x ⊗ₜ[k] y) (map_base (η := e.hom)) (map_base (η := e'.hom))⟩

instance bicategoricalComp {m : A ⟶ B} [Based m] (η : f ⟶ g) (θ : h ⟶ m)
    [BicategoricalCoherence g h]
    [Preserves (BicategoricalCoherence.iso (f := g) (g := h)).hom] (b c : B.carrier)
    [MultipliesBy η b] [MultipliesBy θ c] : MultipliesBy (η ⊗≫ θ) (c * b) := by
  have := comp (BicategoricalCoherence.iso (f := g) (g := h)).hom θ 1 c
  rw [mul_one] at this
  exact comp η (_ ≫ θ) b c

instance tensorRightIso₂₃ {x₁ : A ⟶ B} {x₂ : B ⟶ C} {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'} {y₃ : C' ⟶ C}
    [Based x₁] [Based x₂] [Based y₁] [Based y₂] [Based y₃] (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃)
    (c : C.carrier) [MultipliesBy e.hom c] (Z : Alg2.{u} k) :
    MultipliesBy ((tensorAssociator k).tensorRightIso₂₃ e Z).hom
      (tensorElement c (1 : Z.carrier)) := by
  unfold TensorAssociator.tensorRightIso₂₃
  exact ⟨map_base.trans (by simp)⟩

instance tensorLeftIso₂₃ (Z : Alg2.{u} k) {x₁ : A ⟶ B} {x₂ : B ⟶ C} {y₁ : A ⟶ B'} {y₂ : B' ⟶ C'}
    {y₃ : C' ⟶ C} [Based x₁] [Based x₂] [Based y₁] [Based y₂] [Based y₃]
    (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (c : C.carrier) [MultipliesBy e.hom c] :
    MultipliesBy ((tensorAssociator k).tensorLeftIso₂₃ Z e).hom
      (tensorElement (1 : Z.carrier) c) := by
  unfold TensorAssociator.tensorLeftIso₂₃
  exact ⟨map_base.trans (by simp)⟩

instance tensorLeftToId (Z : Alg2.{u} k) {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ A} [Based x] [Based y]
    [Based z] (e : x ≫ y ≫ z ≅ 𝟙 A) (c : A.carrier) [MultipliesBy e.hom c] :
    MultipliesBy (TwoAlgebraLaws.tensorLeftToId (tensorAssociator k) Z e).hom
      (tensorElement (1 : Z.carrier) c) := by
  unfold TwoAlgebraLaws.tensorLeftToId
  exact ⟨map_base.trans (by simp)⟩

instance tensorRightToId {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ A} [Based x] [Based y] [Based z]
    (e : x ≫ y ≫ z ≅ 𝟙 A) (c : A.carrier) [MultipliesBy e.hom c] (Z : Alg2.{u} k) :
    MultipliesBy (TwoAlgebraLaws.tensorRightToId (tensorAssociator k) e Z).hom
      (tensorElement c (1 : Z.carrier)) := by
  unfold TwoAlgebraLaws.tensorRightToId
  exact ⟨map_base.trans (by simp)⟩

end MultipliesBy

/-- Two 2-cells between bimodules of homomorphisms agree if and only if they multiply by the same
element. -/
theorem eq_iff_of_multipliesBy {f g : A ⟶ B} [Based f] [Based g] [RightCyclic f]
    {φ : A.carrier →ₐ[k] B.carrier} [IsHomCell g φ] (η θ : f ⟶ g) {b c : B.carrier}
    [MultipliesBy η b] [MultipliesBy θ c] : η = θ ↔ b = c := by
  rw [← IsHomCell.rsmul_base_inj g, ← MultipliesBy.map_base (η := η),
    ← MultipliesBy.map_base (η := θ)]
  refine ⟨fun h => h ▸ rfl, fun h => hom₂_ext_apply fun y => ?_⟩
  obtain ⟨d, rfl⟩ := RightCyclic.exists_rsmul (f := f) y
  rw [map_rsmul, map_rsmul, h]

section Pentagon

variable {XY YZ ZW XYZ YZW T : Alg2.{u} k} {xy : XY ⟶ (tensorAssociator k).tensorObj X Y}
  {yz : YZ ⟶ (tensorAssociator k).tensorObj Y Z} {zw : ZW ⟶ (tensorAssociator k).tensorObj Z W}
  {xy_z : XYZ ⟶ (tensorAssociator k).tensorObj XY Z}
  {x_yz : XYZ ⟶ (tensorAssociator k).tensorObj X YZ}
  {yz_w : YZW ⟶ (tensorAssociator k).tensorObj YZ W}
  {y_zw : YZW ⟶ (tensorAssociator k).tensorObj Y ZW}
  {xyz_w : T ⟶ (tensorAssociator k).tensorObj XYZ W}
  {xy_zw : T ⟶ (tensorAssociator k).tensorObj XY ZW}
  {x_yzw : T ⟶ (tensorAssociator k).tensorObj X YZW}
  [Based xy] [Based yz] [Based zw] [Based xy_z] [Based x_yz] [Based yz_w] [Based y_zw]
  [Based xyz_w] [Based xy_zw] [Based x_yzw]
  {φxy : XY.carrier →ₐ[k] ((tensorAssociator k).tensorObj X Y).carrier}
  {φyz : YZ.carrier →ₐ[k] ((tensorAssociator k).tensorObj Y Z).carrier}
  {φzw : ZW.carrier →ₐ[k] ((tensorAssociator k).tensorObj Z W).carrier}
  [IsHomCell xy φxy] [IsHomCell yz φyz] [IsHomCell zw φzw]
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
/-- The pentagon equation for associators that multiply the marked elements by elements of the
algebras: both sides are products in the tensor product of the four algebras. -/
theorem pentagon_iff_mul {b₁ b₂ b₃ b₄ b₅} [MultipliesBy xyz.hom b₁] [MultipliesBy yzw.hom b₂]
    [MultipliesBy xy_z_w.hom b₃] [MultipliesBy x_yz_w.hom b₄] [MultipliesBy x_y_zw.hom b₅]
    [RightCyclic y_zw] [RightCyclic x_yzw]
    {φxy_z : XYZ.carrier →ₐ[k] ((tensorAssociator k).tensorObj XY Z).carrier} [IsHomCell xy_z φxy_z]
    {φxyz_w : T.carrier →ₐ[k] ((tensorAssociator k).tensorObj XYZ W).carrier}
    [IsHomCell xyz_w φxyz_w] :
    TwoAlgebraLaws.Pentagon (pentagonator k) xyz yzw xy_z_w x_yz_w x_y_zw ↔
      tensorAlgHom (AlgHom.id k X.carrier) (assocEquiv Y Z W).toAlgHom
          (assocEquiv X ((tensorAssociator k).tensorObj Y Z) W (tensorElement b₁ 1)) *
        tensorAlgHom (AlgHom.id k X.carrier) (assocEquiv Y Z W).toAlgHom
          (tensorAlgHom (AlgHom.id k X.carrier) (tensorAlgHom φyz (AlgHom.id k W.carrier)) b₄) *
        tensorElement 1 b₂ =
      assocEquiv X Y ((tensorAssociator k).tensorObj Z W)
          (tensorAlgHom φxy (tensorAlgHom (AlgHom.id k Z.carrier) (AlgHom.id k W.carrier)) b₃) *
        tensorAlgHom (AlgHom.id k X.carrier) (tensorAlgHom (AlgHom.id k Y.carrier) φzw) b₅ := by
  unfold TwoAlgebraLaws.Pentagon
  rw [eq_iff_of_multipliesBy]
  simp only [one_mul, mul_one, map_one]
  rfl

end Pentagon

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 4000000 in
-- the marked element is followed through all 2-cells of the two sides
/-- The triangle equation for an associator and unitors that multiply the marked elements by
elements of the algebras. -/
theorem triangle_iff_mul {T : Alg2.{u} k} {xy : X ⟶ (tensorAssociator k).tensorObj X Y}
    {yz : Z ⟶ (tensorAssociator k).tensorObj Y Z} {xz : T ⟶ (tensorAssociator k).tensorObj X Z}
    {e : Y ⟶ (tensorUnit k).unit} [Based xy] [Based yz] [Based xz] [Based e] [RightCyclic yz]
    {φxz : T.carrier →ₐ[k] ((tensorAssociator k).tensorObj X Z).carrier} [IsHomCell xz φxz]
    {ε : Y.carrier →ₐ[k] (tensorUnit k).unit.carrier} [IsHomCell e ε]
    (xyz : xz ≫ (tensorAssociator k).tensorHom (𝟙 X) yz ≅
      xz ≫ (tensorAssociator k).tensorHom xy (𝟙 Z) ≫ (tensorAssociator k).assocApp X Y Z)
    (left : yz ≫ (tensorAssociator k).tensorHom e (𝟙 Z) ≫ (tensorUnit k).lApp Z ≅ 𝟙 Z)
    (right : xy ≫ (tensorAssociator k).tensorHom (𝟙 X) e ≫ (tensorUnit k).rApp X ≅ 𝟙 X)
    {b l r} [MultipliesBy xyz.hom b] [MultipliesBy left.hom l] [MultipliesBy right.hom r] :
    TwoAlgebraLaws.Triangle (twoUnitors k) xyz left right ↔
      tensorElement 1 l = tensorElement r 1 *
        tensorAlgHom (AlgHom.id k X.carrier) (leftEquiv Z).toAlgHom
          (tensorAlgHom (AlgHom.id k X.carrier) (tensorAlgHom ε (AlgHom.id k Z.carrier)) b) := by
  unfold TwoAlgebraLaws.Triangle
  rw [eq_iff_of_multipliesBy]
  simp only [mul_one, map_one]
  rfl

end ComplementaryLemmas.TwoAlgebra
