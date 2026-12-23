/-
The values of the 2-cells of a strict symmetric monoidal homomorphism.
-/
import Canon.Lemmas.Bordism.StrictComposite

/-!
# The values of 2-cells under a strict homomorphism

A strict symmetric monoidal homomorphism `F` takes each operation to the same operation, but the
value of a composite or of a tensor product has the type of one only up to equalities.  Here a
cell `X` is a value of a cell `x` when `F x` is equal to `X` and so are their ends.  The instances
find the values of all operations and of all structure cells from those of their parts.

## Main definitions

* `BordismB.StrictMaps.IsObjValue`, `BordismB.StrictMaps.IsHomValue`,
  `BordismB.StrictMaps.IsCellValue`: values of objects, of 1-cells and of 2-cells.

## Main results

* `BordismB.StrictMaps.IsCellValue.congr`: equal 2-cells have equal values.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace BordismB.StrictMaps

open BicategoryCells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}

/-- The homomorphism takes the object `x` to `X`. -/
class IsObjValue (K : MonoidalCells N M F.obj F.map F.map₂) (x : M.carrier) (X : N.carrier) :
    Prop where
  eq (K) : F.obj x = X

/-- The homomorphism takes the 1-cell `f` to `u`. -/
class IsHomValue (K : MonoidalCells N M F.obj F.map F.map₂) {x y : M.carrier} (f : x ⟶ y)
    {X Y : N.carrier} (u : X ⟶ Y) : Prop where
  goesTo (K) : GoesTo F.map f u

/-- The homomorphism takes the 2-cell `η` to `θ`. -/
class IsCellValue (K : MonoidalCells N M F.obj F.map F.map₂) {x y : M.carrier} {f g : x ⟶ y}
    (η : f ⟶ g) {X Y : N.carrier} {u v : X ⟶ Y} (θ : u ⟶ v) : Prop where
  left : GoesTo F.map f u
  right : GoesTo F.map g v
  heq (K) : HEq (F.map₂ η) θ

variable (K : MonoidalCells N M F.obj F.map F.map₂) {x y z t x' y' z' x'' y'' : M.carrier}
  {X Y Z T X' Y' Z' X'' Y'' : N.carrier}

/-- A 2-cell equal to the image is a value, between values of the ends. -/
theorem IsCellValue.of_heq {f g : x ⟶ y} {η : f ⟶ g} {u v : X ⟶ Y} {θ : u ⟶ v}
    [hf : IsHomValue K f u] [hg : IsHomValue K g v] (h : HEq (F.map₂ η) θ) : IsCellValue K η θ :=
  ⟨hf.goesTo, hg.goesTo, h⟩

variable {K} in
/-- Equal 2-cells have equal values. -/
theorem IsCellValue.congr {f g : x ⟶ y} {η η' : f ⟶ g} {u v : X ⟶ Y} {θ θ' : u ⟶ v}
    (H : IsCellValue K η θ) (H' : IsCellValue K η' θ') (h : η = η') : θ = θ' := by
  subst h
  exact eq_of_heq (H.heq.symm.trans H'.heq)

section Hom

variable {f : x ⟶ x'} {g : y ⟶ y'} {g' : x' ⟶ x''} {u : X ⟶ X'} {v : Y ⟶ Y'} {v' : X' ⟶ X''}

instance [hx : IsObjValue K x X] [hy : IsObjValue K y Y] :
    IsObjValue K (M.monoidal.tensorObj x y) (N.monoidal.tensorObj X Y) :=
  ⟨K.obj_tensorObj hx.eq hy.eq⟩

instance : IsObjValue K M.monoidal.tensorUnit.unit N.monoidal.tensorUnit.unit :=
  ⟨K.map_tensorUnit⟩

instance [hx : IsObjValue K x X] : IsHomValue K (𝟙 x) (𝟙 X) :=
  ⟨goesTo_id K.toBicategoryCells hx.eq⟩

instance [hf : IsHomValue K f u] [hg : IsHomValue K g' v'] : IsHomValue K (f ≫ g') (u ≫ v') :=
  ⟨hf.goesTo.comp K.toBicategoryCells hg.goesTo⟩

instance [hf : IsHomValue K f u] [hg : IsHomValue K g v] :
    IsHomValue K (M.monoidal.tensorHom f g) (N.monoidal.tensorHom u v) :=
  ⟨K.goesTo_tensorHom hf.goesTo hg.goesTo⟩

variable [hx : IsObjValue K x X] [hy : IsObjValue K y Y] [hz : IsObjValue K z Z]

instance : IsHomValue K (M.monoidal.assocApp x y z) (N.monoidal.assocApp X Y Z) :=
  ⟨(K.goesTo_associator hx.eq hy.eq hz.eq).1⟩

instance : IsHomValue K (M.monoidal.assocInvApp x y z) (N.monoidal.assocInvApp X Y Z) :=
  ⟨(K.goesTo_associator hx.eq hy.eq hz.eq).2⟩

instance : IsHomValue K (M.monoidal.tensorUnit.lApp x) (N.monoidal.tensorUnit.lApp X) :=
  ⟨(K.goesTo_leftUnitor hx.eq).1⟩

instance : IsHomValue K (M.monoidal.tensorUnit.rApp x) (N.monoidal.tensorUnit.rApp X) :=
  ⟨(K.goesTo_rightUnitor hx.eq).1⟩

instance : IsHomValue K (M.symmetric.braiding.bApp x y) (N.symmetric.braiding.bApp X Y) :=
  ⟨(K.goesTo_braiding hx.eq hy.eq).1⟩

instance : IsHomValue K (M.symmetric.braiding.bInvApp x y) (N.symmetric.braiding.bInvApp X Y) :=
  ⟨(K.goesTo_braiding hx.eq hy.eq).2⟩

end Hom

section Operations

instance {f : x ⟶ y} {u : X ⟶ Y} [hf : IsHomValue K f u] : IsCellValue K (𝟙 f) (𝟙 u) := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  exact heq_of_eq (F.map₂_id f)

instance {f g h : x ⟶ y} {η : f ⟶ g} {η' : g ⟶ h} {u v w : X ⟶ Y} {θ : u ⟶ v} {θ' : v ⟶ w}
    [hη : IsCellValue K η θ] [hη' : IsCellValue K η' θ'] : IsCellValue K (η ≫ η') (θ ≫ θ') := by
  refine ⟨hη.left, hη'.right, ?_⟩
  obtain ⟨⟨rfl, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, ⟨⟩⟩ := hη
  obtain ⟨-, ⟨-, -, ⟨⟩⟩, ⟨⟩⟩ := hη'
  exact heq_of_eq (F.map₂_comp _ _)

instance {f : x ⟶ y} {u : X ⟶ Y} {g g' : y ⟶ z} {η : g ⟶ g'} {v v' : Y ⟶ Z} {θ : v ⟶ v'}
    [hf : IsHomValue K f u] [hη : IsCellValue K η θ] : IsCellValue K (f ◁ η) (u ◁ θ) := by
  have c := K.toBicategoryCells
  refine ⟨hf.goesTo.comp c hη.left, hf.goesTo.comp c hη.right, ?_⟩
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨⟨-, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, ⟨⟩⟩ := hη
  simp [F.map₂_whisker_left, F.mapComp_eq_eqToIso]

instance {f f' : x ⟶ y} {η : f ⟶ f'} {u u' : X ⟶ Y} {θ : u ⟶ u'} {g : y ⟶ z} {v : Y ⟶ Z}
    [hη : IsCellValue K η θ] [hg : IsHomValue K g v] : IsCellValue K (η ▷ g) (θ ▷ v) := by
  have c := K.toBicategoryCells
  refine ⟨hη.left.comp c hg.goesTo, hη.right.comp c hg.goesTo, ?_⟩
  obtain ⟨⟨rfl, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, ⟨⟩⟩ := hη
  obtain ⟨-, rfl, ⟨⟩⟩ := hg
  simp [F.map₂_whisker_right, F.mapComp_eq_eqToIso]

instance {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ t} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ T}
    [hf : IsHomValue K f u] [hg : IsHomValue K g v] [hh : IsHomValue K h w] :
    IsCellValue K (α_ f g h).hom (α_ u v w).hom := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨-, rfl, ⟨⟩⟩ := hg
  obtain ⟨-, rfl, ⟨⟩⟩ := hh
  simp [F.map₂_associator, F.mapComp_eq_eqToIso]

instance {f : x ⟶ y} {u : X ⟶ Y} [hx : IsObjValue K x X] [hf : IsHomValue K f u] :
    IsCellValue K (λ_ f).hom (λ_ u).hom := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  simp [F.map₂_left_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]

instance {f : x ⟶ y} {u : X ⟶ Y} [hy : IsObjValue K y Y] [hf : IsHomValue K f u] :
    IsCellValue K (ρ_ f).hom (ρ_ u).hom := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  simp [F.map₂_right_unitor, F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso]

instance {f g : x ⟶ y} {η : f ≅ g} {u v : X ⟶ Y} {θ : u ≅ v} [hη : IsCellValue K η.hom θ.hom] :
    IsCellValue K η.inv θ.inv := by
  refine ⟨hη.right, hη.left, ?_⟩
  obtain ⟨⟨rfl, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, h⟩ := hη
  obtain rfl : F.map₂Iso η = θ := Iso.ext (eq_of_heq h)
  exact HEq.rfl

end Operations

section Iso

variable {f g h : x ⟶ y} {η : f ≅ g} {u v w : X ⟶ Y} {θ : u ≅ v}

instance [IsHomValue K f u] : IsCellValue K (Iso.refl f).hom (Iso.refl u).hom :=
  inferInstanceAs (IsCellValue K (𝟙 f) (𝟙 u))

instance [IsCellValue K η.hom θ.hom] : IsCellValue K η.symm.hom θ.symm.hom :=
  inferInstanceAs (IsCellValue K η.inv θ.inv)

instance {η' : g ≅ h} {θ' : v ≅ w} [IsCellValue K η.hom θ.hom] [IsCellValue K η'.hom θ'.hom] :
    IsCellValue K (η ≪≫ η').hom (θ ≪≫ θ').hom :=
  inferInstanceAs (IsCellValue K (η.hom ≫ η'.hom) (θ.hom ≫ θ'.hom))

instance {k : z ⟶ x} {p : Z ⟶ X} [IsHomValue K k p] [IsCellValue K η.hom θ.hom] :
    IsCellValue K (whiskerLeftIso k η).hom (whiskerLeftIso p θ).hom :=
  inferInstanceAs (IsCellValue K (k ◁ η.hom) (p ◁ θ.hom))

instance {k : y ⟶ z} {p : Y ⟶ Z} [IsCellValue K η.hom θ.hom] [IsHomValue K k p] :
    IsCellValue K (whiskerRightIso η k).hom (whiskerRightIso θ p).hom :=
  inferInstanceAs (IsCellValue K (η.hom ▷ k) (θ.hom ▷ p))

end Iso

section Tensor

instance {f g : x ⟶ x'} {η : f ≅ g} {f' g' : y ⟶ y'} {η' : f' ≅ g'} {u v : X ⟶ X'} {θ : u ≅ v}
    {u' v' : Y ⟶ Y'} {θ' : u' ≅ v'} [hη : IsCellValue K η.hom θ.hom]
    [hη' : IsCellValue K η'.hom θ'.hom] :
    IsCellValue K (M.monoidal.tensorHomIso η η').hom (N.monoidal.tensorHomIso θ θ').hom := by
  refine ⟨K.goesTo_tensorHom hη.left hη'.left, K.goesTo_tensorHom hη.right hη'.right, ?_⟩
  obtain ⟨⟨rfl, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, h⟩ := hη
  obtain ⟨⟨rfl, rfl, ⟨⟩⟩, ⟨-, -, ⟨⟩⟩, h'⟩ := hη'
  obtain rfl : F.map₂Iso η = θ := Iso.ext (eq_of_heq h)
  obtain rfl : F.map₂Iso η' = θ' := Iso.ext (eq_of_heq h')
  exact K.map_tensorMap₂ η.hom η'.hom

instance {f : x ⟶ x'} {g : x' ⟶ x''} {f' : y ⟶ y'} {g' : y' ⟶ y''} {u : X ⟶ X'} {v : X' ⟶ X''}
    {u' : Y ⟶ Y'} {v' : Y' ⟶ Y''} [hf : IsHomValue K f u] [hg : IsHomValue K g v]
    [hf' : IsHomValue K f' u'] [hg' : IsHomValue K g' v'] :
    IsCellValue K (tensorator M.monoidal.tensor f g f' g').hom
      (tensorator N.monoidal.tensor u v u' v').hom := by
  suffices h : IsCellValue K (tensorator M.monoidal.tensor f g f' g').symm.hom
      (tensorator N.monoidal.tensor u v u' v').symm.hom from
    inferInstanceAs (IsCellValue K (tensorator M.monoidal.tensor f g f' g').symm.inv
      (tensorator N.monoidal.tensor u v u' v').symm.inv)
  refine ⟨(IsHomValue.goesTo K : GoesTo _ (M.monoidal.tensorHom (f ≫ g) (f' ≫ g')) _),
    (IsHomValue.goesTo K : GoesTo _ (M.monoidal.tensorHom f f' ≫ M.monoidal.tensorHom g g') _), ?_⟩
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨-, rfl, ⟨⟩⟩ := hg
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf'
  obtain ⟨-, rfl, ⟨⟩⟩ := hg'
  exact K.map_tensorMapComp f g f' g'

variable [hx : IsObjValue K x X] [hy : IsObjValue K y Y] [hz : IsObjValue K z Z]

instance : IsCellValue K (M.monoidal.tensorIdIso x y).hom (N.monoidal.tensorIdIso X Y).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  exact K.map_tensorIdIso x y

variable [hx' : IsObjValue K x' X'] [hy' : IsObjValue K y' Y'] {f : x ⟶ x'} {g : y ⟶ y'}
  {u : X ⟶ X'} {v : Y ⟶ Y'} [hf : IsHomValue K f u] [hg : IsHomValue K g v]

instance [hz' : IsObjValue K z' Z'] {h : z ⟶ z'} {w : Z ⟶ Z'} [hh : IsHomValue K h w] :
    IsCellValue K (M.monoidal.assocNat f g h).hom (N.monoidal.assocNat u v w).hom := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hg
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hh
  exact K.map_assocNat f g h

instance :
    IsCellValue K (M.symmetric.braiding.bNat f g).hom (N.symmetric.braiding.bNat u v).hom := by
  refine .of_heq K ?_
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hf
  obtain ⟨rfl, rfl, ⟨⟩⟩ := hg
  exact K.map_braidingNat f g

end Tensor

section Structure

variable [hx : IsObjValue K x X] [hy : IsObjValue K y Y] [hz : IsObjValue K z Z]
  [ht : IsObjValue K t T]

instance : IsCellValue K (M.monoidal.pentagonator.app x y z t).hom
    (N.monoidal.pentagonator.app X Y Z T).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  obtain ⟨⟨⟩⟩ := hz
  obtain ⟨⟨⟩⟩ := ht
  exact K.map_pentagonator x y z t

instance : IsCellValue K (M.monoidal.assocCounitIso x y z).hom
    (N.monoidal.assocCounitIso X Y Z).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  obtain ⟨⟨⟩⟩ := hz
  exact (K.map_associator x y z).2.2.2

instance : IsCellValue K (M.monoidal.twoUnitors.mu x y).hom
    (N.monoidal.twoUnitors.mu X Y).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  exact (K.map_twoUnitors x y).2.1

instance : IsCellValue K (M.symmetric.hexagonators.hexR x y z).hom
    (N.symmetric.hexagonators.hexR X Y Z).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  obtain ⟨⟨⟩⟩ := hz
  exact (K.map_hexagonators x y z).1

instance : IsCellValue K (M.symmetric.hexagonators.hexS x y z).hom
    (N.symmetric.hexagonators.hexS X Y Z).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  obtain ⟨⟨⟩⟩ := hz
  exact (K.map_hexagonators x y z).2

instance : IsCellValue K (M.symmetric.syllepsis.app x y).hom
    (N.symmetric.syllepsis.app X Y).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  exact K.map_syllepsis x y

instance : IsCellValue K (M.symmetric.braiding.bCounitIso x y).hom
    (N.symmetric.braiding.bCounitIso X Y).hom := by
  refine .of_heq K ?_
  obtain ⟨⟨⟩⟩ := hx
  obtain ⟨⟨⟩⟩ := hy
  exact (K.map_braiding x y).2.2.2

end Structure

end BordismB.StrictMaps
