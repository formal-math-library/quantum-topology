import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionCoherence

/-!
# Connes fusion on chosen representatives

A composite of bimodules is usually known only up to an isomorphism with their Connes fusion. A
realisation remembers one such isomorphism; over fixed standard forms realisations carry fused
intertwiners, an associator and unitors, and these obey the laws of a bicategory.

## Main definitions

* `FieldTheoryResults.ConformalNets.Realisation`: a bimodule with an isomorphism from a Connes fusion.
* `FieldTheoryResults.ConformalNets.Realisation.map`, `Realisation.assoc`: composition of intertwiners and
  the associator.

## Main results

* `FieldTheoryResults.ConformalNets.Realisation.pentagon`, `Realisation.triangle`: coherence.
-/

universe u

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {H K L G E : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra G} {O : VonNeumannAlgebra E}
  {S : StandardForm N} {T : StandardForm P} {U : StandardForm Q}

/-- A bimodule `A` presented as the Connes fusion of `X` and `Y` over the standard form `S`. -/
structure Realisation (S : StandardForm N) (X : Bimodule M N) (Y : Bimodule N P)
    (A : Bimodule M P) where
  /-- The fusion. -/
  product : RelativeTensorProduct S X Y
  /-- The identification with the composite. -/
  iso : product.toBimodule ≅ A

namespace Realisation

variable {X X' X'' : Bimodule M N} {Y Y' Y'' : Bimodule N P} {Z Z' : Bimodule P Q}
  {W : Bimodule Q O} {A A' A'' : Bimodule M P}

/-- The composite of two intertwiners between realised composites. -/
def map (r : Realisation S X Y A) (r' : Realisation S X' Y' A') (f : X ⟶ X') (g : Y ⟶ Y') :
    A ⟶ A' :=
  r.iso.inv ≫ fuseHom r.product r'.product f g ≫ r'.iso.hom

/-- The composite of two identities is the identity. -/
theorem map_id (r : Realisation S X Y A) : r.map r (𝟙 X) (𝟙 Y) = 𝟙 A := by
  simp [map, fuseHom_id]

/-- **Interchange** on representatives. -/
theorem map_comp (r : Realisation S X Y A) (r' : Realisation S X' Y' A')
    (r'' : Realisation S X'' Y'' A'') (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    r.map r' f g ≫ r'.map r'' f' g' = r.map r'' (f ≫ f') (g ≫ g') := by
  simp only [map, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← fuseHom_comp r.product r'.product r''.product, Category.assoc]

section Associator

variable {B B' : Bimodule N Q} {C C' : Bimodule M Q} {C₂ C₂' : Bimodule M Q}

/-- The associator between the two realised composites of three bimodules. -/
def assoc (xy : Realisation S X Y A) (xy_z : Realisation T A Z C) (yz : Realisation T Y Z B)
    (x_yz : Realisation S X B C₂) : C ≅ C₂ :=
  let F := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule Z
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X yz.product.toBimodule
  xy_z.iso.symm ≪≫ fuseIso xy_z.product F xy.iso.symm (Iso.refl Z) ≪≫
    fuseAssoc xy.product F yz.product F' ≪≫ fuseIso F' x_yz.product (Iso.refl X) yz.iso ≪≫
      x_yz.iso

/-- The associator can be computed through any fusions of the underlying products. -/
theorem assoc_hom (xy : Realisation S X Y A) (xy_z : Realisation T A Z C)
    (yz : Realisation T Y Z B) (x_yz : Realisation S X B C₂)
    (F : RelativeTensorProduct T xy.product.toBimodule Z)
    (F' : RelativeTensorProduct S X yz.product.toBimodule) :
    (assoc xy xy_z yz x_yz).hom = xy_z.iso.inv ≫ fuseHom xy_z.product F xy.iso.inv (𝟙 Z) ≫
      (fuseAssoc xy.product F yz.product F').hom ≫
        fuseHom F' x_yz.product (𝟙 X) yz.iso.hom ≫ x_yz.iso.hom := by
  let G := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule Z
  let G' := VonNeumannAlgebra.ConnesFusion.fusion S X yz.product.toBimodule
  have h := fuseAssoc_natural xy.product F yz.product F' xy.product G yz.product G'
    (𝟙 X) (𝟙 Y) (𝟙 Z)
  rw [fuseHom_id, fuseHom_id] at h
  show xy_z.iso.inv ≫ fuseHom xy_z.product G xy.iso.inv (𝟙 Z) ≫
    (fuseAssoc xy.product G yz.product G').hom ≫
      fuseHom G' x_yz.product (𝟙 X) yz.iso.hom ≫ x_yz.iso.hom = _
  congr 1
  rw [show fuseHom xy_z.product G xy.iso.inv (𝟙 Z) =
      fuseHom xy_z.product F xy.iso.inv (𝟙 Z) ≫ fuseHom F G (𝟙 _) (𝟙 Z) by
    rw [fuseHom_comp, Category.comp_id, Category.comp_id], Category.assoc, reassoc_of% h]
  congr 2
  rw [← Category.assoc, fuseHom_comp, Category.id_comp, Category.id_comp]

/-- The defining square of the associator. -/
theorem fuse_comp_assoc (xy : Realisation S X Y A) (xy_z : Realisation T A Z C)
    (yz : Realisation T Y Z B) (x_yz : Realisation S X B C₂)
    (F : RelativeTensorProduct T xy.product.toBimodule Z)
    (F' : RelativeTensorProduct S X yz.product.toBimodule) :
    fuseHom F xy_z.product xy.iso.hom (𝟙 Z) ≫ xy_z.iso.hom ≫ (assoc xy xy_z yz x_yz).hom =
      (fuseAssoc xy.product F yz.product F').hom ≫
        fuseHom F' x_yz.product (𝟙 X) yz.iso.hom ≫ x_yz.iso.hom := by
  rw [assoc_hom xy xy_z yz x_yz F F', Iso.hom_inv_id_assoc, ← Category.assoc, fuseHom_comp,
    Iso.hom_inv_id, Category.id_comp, fuseHom_id, Category.id_comp]

/-- An equation of maps out of a realised composite may be checked on the fusion. -/
theorem ext_iso (r : Realisation S X Y A) {V : Bimodule M P} {f g : A ⟶ V}
    (h : r.iso.hom ≫ f = r.iso.hom ≫ g) : f = g :=
  (cancel_epi r.iso.hom).1 h

/-- A composite of intertwiners on the fusion. -/
theorem iso_hom_map (r : Realisation S X Y A) (r' : Realisation S X' Y' A') (f : X ⟶ X')
    (g : Y ⟶ Y') : r.iso.hom ≫ r.map r' f g = fuseHom r.product r'.product f g ≫ r'.iso.hom := by
  simp [map]

/-- **Naturality of the associator** on representatives. -/
theorem assoc_natural (xy : Realisation S X Y A) (xy_z : Realisation T A Z C)
    (yz : Realisation T Y Z B) (x_yz : Realisation S X B C₂)
    (xy' : Realisation S X' Y' A') (xy_z' : Realisation T A' Z' C')
    (yz' : Realisation T Y' Z' B') (x_yz' : Realisation S X' B' C₂')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    xy_z.map xy_z' (xy.map xy' f g) h ≫ (assoc xy' xy_z' yz' x_yz').hom =
      (assoc xy xy_z yz x_yz).hom ≫ x_yz.map x_yz' f (yz.map yz' g h) := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule Z
  let F₁ := VonNeumannAlgebra.ConnesFusion.fusion T xy'.product.toBimodule Z'
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X yz.product.toBimodule
  let F₁' := VonNeumannAlgebra.ConnesFusion.fusion S X' yz'.product.toBimodule
  refine (cancel_epi (fuseIso F xy_z.product xy.iso (Iso.refl Z) ≪≫ xy_z.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% (fuse_comp_assoc xy xy_z yz x_yz F F'), reassoc_of% (iso_hom_map xy_z xy_z' _ h),
    iso_hom_map, ← Category.assoc (fuseHom F _ _ _), fuseHom_comp, iso_hom_map, Category.id_comp,
    ← Category.comp_id h, ← fuseHom_comp F F₁ xy_z'.product, Category.assoc,
    fuse_comp_assoc xy' xy_z' yz' x_yz' F₁ F₁',
    reassoc_of% (fuseAssoc_natural xy.product F yz.product F' xy'.product F₁ yz'.product F₁' f g h)]
  rw [Category.comp_id h, ← Category.assoc (fuseHom F' F₁' _ _), fuseHom_comp,
    ← Category.assoc (fuseHom F' x_yz.product _ _), fuseHom_comp, iso_hom_map, Category.comp_id,
    Category.id_comp]

end Associator

section Units

/-- The left unitor on a realised composite with a bimodule isomorphic to the standard one. -/
def leftUnit {X : Bimodule N N} {C : Bimodule N P} (r : Realisation S X Y C)
    (u : S.toBimodule ≅ X) : C ≅ Y :=
  r.iso.symm ≪≫ fuseIso r.product (VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y)
      u.symm (Iso.refl Y) ≪≫
    fuseLeftUnit _

/-- The right unitor on a realised composite with a bimodule isomorphic to the standard one. -/
def rightUnit {X : Bimodule M N} {Y : Bimodule N N} {C : Bimodule M N}
    (r : Realisation S X Y C) (u : S.toBimodule ≅ Y) : C ≅ X :=
  r.iso.symm ≪≫ fuseIso r.product (VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule)
      (Iso.refl X) u.symm ≪≫
    fuseRightUnit _

/-- The left unitor through any fusion with the standard bimodule. -/
theorem leftUnit_hom {X : Bimodule N N} {C : Bimodule N P} (r : Realisation S X Y C)
    (u : S.toBimodule ≅ X) (F : RelativeTensorProduct S S.toBimodule Y) :
    fuseHom F r.product u.hom (𝟙 Y) ≫ r.iso.hom ≫ (r.leftUnit u).hom = (fuseLeftUnit F).hom := by
  let G := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y
  show fuseHom F r.product u.hom (𝟙 Y) ≫ r.iso.hom ≫ r.iso.inv ≫
    fuseHom r.product G u.inv (𝟙 Y) ≫ (fuseLeftUnit G).hom = _
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, fuseHom_comp, Iso.hom_inv_id, Category.id_comp,
    fuseLeftUnit_natural, Category.comp_id]

/-- The right unitor through any fusion with the standard bimodule. -/
theorem rightUnit_hom {X : Bimodule M N} {Y : Bimodule N N} {C : Bimodule M N}
    (r : Realisation S X Y C) (u : S.toBimodule ≅ Y)
    (F : RelativeTensorProduct S X S.toBimodule) :
    fuseHom F r.product (𝟙 X) u.hom ≫ r.iso.hom ≫ (r.rightUnit u).hom = (fuseRightUnit F).hom := by
  let G := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  show fuseHom F r.product (𝟙 X) u.hom ≫ r.iso.hom ≫ r.iso.inv ≫
    fuseHom r.product G (𝟙 X) u.inv ≫ (fuseRightUnit G).hom = _
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, fuseHom_comp, Iso.hom_inv_id, Category.id_comp,
    fuseRightUnit_natural, Category.comp_id]

/-- **Naturality of the left unitor** on representatives. -/
theorem leftUnit_natural {V : Bimodule N N} {C C' : Bimodule N P} (r : Realisation S V Y C)
    (r' : Realisation S V Y' C') (u : S.toBimodule ≅ V) (g : Y ⟶ Y') :
    r.map r' (𝟙 V) g ≫ (r'.leftUnit u).hom = (r.leftUnit u).hom ≫ g := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y'
  refine (cancel_epi (fuseIso F r.product u (Iso.refl Y) ≪≫ r.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% (leftUnit_hom r u F), reassoc_of% (iso_hom_map r r' (𝟙 V) g),
    ← Category.assoc (fuseHom F _ _ _), fuseHom_comp, Category.comp_id, Category.id_comp,
    ← Category.comp_id g, ← Category.id_comp u.hom, ← fuseHom_comp F F' r'.product, Category.assoc,
    leftUnit_hom r' u F', fuseLeftUnit_natural, Category.comp_id]

/-- **Naturality of the right unitor** on representatives. -/
theorem rightUnit_natural {V : Bimodule N N} {X X' : Bimodule M N} {C C' : Bimodule M N}
    (r : Realisation S X V C) (r' : Realisation S X' V C') (u : S.toBimodule ≅ V) (f : X ⟶ X') :
    r.map r' f (𝟙 V) ≫ (r'.rightUnit u).hom = (r.rightUnit u).hom ≫ f := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X' S.toBimodule
  refine (cancel_epi (fuseIso F r.product (Iso.refl X) u ≪≫ r.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% (rightUnit_hom r u F), reassoc_of% (iso_hom_map r r' f (𝟙 V)),
    ← Category.assoc (fuseHom F _ _ _), fuseHom_comp, Category.comp_id, Category.id_comp,
    ← Category.comp_id f, ← Category.id_comp u.hom, ← fuseHom_comp F F' r'.product, Category.assoc,
    rightUnit_hom r' u F', fuseRightUnit_natural, Category.comp_id]

end Units

section Coherence

variable {A₁ : Bimodule M P} {B₁ : Bimodule N Q} {C₁ : Bimodule P O}
  {D₁ : Bimodule M Q} {D₂ : Bimodule M Q} {D₃ : Bimodule M O} {D₄ : Bimodule M O}
  {D₅ : Bimodule N O} {D₆ : Bimodule N O} {D₇ : Bimodule M O} {D₈ : Bimodule M O}

/-- **Pentagon** for realised composites of four bimodules. -/
theorem pentagon (xy : Realisation S X Y A₁) (yz : Realisation T Y Z B₁)
    (zw : Realisation U Z W C₁) (xy_z : Realisation T A₁ Z D₁) (x_yz : Realisation S X B₁ D₂)
    (xy_zw : Realisation T A₁ C₁ D₃) (xyz_w : Realisation U D₁ W D₄)
    (xyz'_w : Realisation U D₂ W D₇) (yz_w : Realisation U B₁ W D₅)
    (y_zw : Realisation T Y C₁ D₆) (x_yzw : Realisation S X D₅ D₈) {D₉ : Bimodule M O}
    (x_y_zw : Realisation S X D₆ D₉) :
    xyz_w.map xyz'_w (assoc xy xy_z yz x_yz).hom (𝟙 W) ≫ (assoc x_yz xyz'_w yz_w x_yzw).hom ≫
        x_yzw.map x_y_zw (𝟙 X) (assoc yz yz_w zw y_zw).hom =
      (assoc xy_z xyz_w zw xy_zw).hom ≫ (assoc xy xy_zw y_zw x_y_zw).hom := by
  let cxy := (⟨xy.product, Iso.refl _⟩ : Realisation S X Y xy.product.toBimodule)
  let F := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule Z
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X yz.product.toBimodule
  let FW := VonNeumannAlgebra.ConnesFusion.fusion U F.toBimodule W
  let F'W := VonNeumannAlgebra.ConnesFusion.fusion U F'.toBimodule W
  let YW := VonNeumannAlgebra.ConnesFusion.fusion U yz.product.toBimodule W
  let XYW := VonNeumannAlgebra.ConnesFusion.fusion S X YW.toBimodule
  let XZW := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule zw.product.toBimodule
  let YZW := VonNeumannAlgebra.ConnesFusion.fusion T Y zw.product.toBimodule
  let XYZW := VonNeumannAlgebra.ConnesFusion.fusion S X YZW.toBimodule
  let rF : Realisation T xy.product.toBimodule Z F.toBimodule := ⟨F, Iso.refl _⟩
  let rF' : Realisation S X yz.product.toBimodule F'.toBimodule := ⟨F', Iso.refl _⟩
  let ry : Realisation T Y Z yz.product.toBimodule := ⟨yz.product, Iso.refl _⟩
  let rzw : Realisation U Z W zw.product.toBimodule := ⟨zw.product, Iso.refl _⟩
  let rFW : Realisation U F.toBimodule W FW.toBimodule := ⟨FW, Iso.refl _⟩
  let rF'W : Realisation U F'.toBimodule W F'W.toBimodule := ⟨F'W, Iso.refl _⟩
  let rYW : Realisation U yz.product.toBimodule W YW.toBimodule := ⟨YW, Iso.refl _⟩
  let rXYW : Realisation S X YW.toBimodule XYW.toBimodule := ⟨XYW, Iso.refl _⟩
  let rXZW : Realisation T xy.product.toBimodule zw.product.toBimodule XZW.toBimodule :=
    ⟨XZW, Iso.refl _⟩
  let rYZW : Realisation T Y zw.product.toBimodule YZW.toBimodule := ⟨YZW, Iso.refl _⟩
  let rXYZW : Realisation S X YZW.toBimodule XYZW.toBimodule := ⟨XYZW, Iso.refl _⟩
  -- naturality of each of the five associators with respect to the identifications
  let p : F.toBimodule ⟶ D₁ := rF.map xy_z xy.iso.hom (𝟙 Z)
  let q : F'.toBimodule ⟶ D₂ := rF'.map x_yz (𝟙 X) yz.iso.hom
  let r : YW.toBimodule ⟶ D₅ := rYW.map yz_w yz.iso.hom (𝟙 W)
  let t : YZW.toBimodule ⟶ D₆ := rYZW.map y_zw (𝟙 Y) zw.iso.hom
  have hid : ∀ {X₀ : Bimodule M N} {Y₀ : Bimodule N P} {A₀ : Bimodule M P}
      (r₀ : Realisation S X₀ Y₀ A₀),
      (⟨r₀.product, Iso.refl _⟩ : Realisation S X₀ Y₀ r₀.product.toBimodule).map r₀ (𝟙 _) (𝟙 _)
        = r₀.iso.hom := fun r₀ => by simp [map, fuseHom_id]
  have hidT : ∀ {X₀ : Bimodule N P} {Y₀ : Bimodule P Q} {A₀ : Bimodule N Q}
      (r₀ : Realisation T X₀ Y₀ A₀),
      (⟨r₀.product, Iso.refl _⟩ : Realisation T X₀ Y₀ r₀.product.toBimodule).map r₀ (𝟙 _) (𝟙 _)
        = r₀.iso.hom := fun r₀ => by simp [map, fuseHom_id]
  have hidU : ∀ {X₀ : Bimodule P Q} {Y₀ : Bimodule Q O} {A₀ : Bimodule P O}
      (r₀ : Realisation U X₀ Y₀ A₀),
      (⟨r₀.product, Iso.refl _⟩ : Realisation U X₀ Y₀ r₀.product.toBimodule).map r₀ (𝟙 _) (𝟙 _)
        = r₀.iso.hom := fun r₀ => by simp [map, fuseHom_id]
  have n₁ : p ≫ (assoc xy xy_z yz x_yz).hom = (assoc cxy rF ry rF').hom ≫ q := by
    have h := assoc_natural cxy rF ry rF' xy xy_z yz x_yz (𝟙 X) (𝟙 Y) (𝟙 Z)
    rwa [hid xy, hidT yz] at h
  have n₂ : rF'W.map xyz'_w q (𝟙 W) ≫ (assoc x_yz xyz'_w yz_w x_yzw).hom =
      (assoc rF' rF'W rYW rXYW).hom ≫ rXYW.map x_yzw (𝟙 X) r := by
    exact assoc_natural rF' rF'W rYW rXYW x_yz xyz'_w yz_w x_yzw (𝟙 X) yz.iso.hom (𝟙 W)
  have n₃ : r ≫ (assoc yz yz_w zw y_zw).hom = (assoc ry rYW rzw rYZW).hom ≫ t := by
    have h := assoc_natural ry rYW rzw rYZW yz yz_w zw y_zw (𝟙 Y) (𝟙 Z) (𝟙 W)
    rwa [hidT yz, hidU zw] at h
  have n₄ : rFW.map xyz_w p (𝟙 W) ≫ (assoc xy_z xyz_w zw xy_zw).hom =
      (assoc rF rFW rzw rXZW).hom ≫ rXZW.map xy_zw xy.iso.hom zw.iso.hom := by
    have h := assoc_natural rF rFW rzw rXZW xy_z xyz_w zw xy_zw xy.iso.hom (𝟙 Z) (𝟙 W)
    rwa [hidU zw] at h
  have n₅ : rXZW.map xy_zw xy.iso.hom zw.iso.hom ≫ (assoc xy xy_zw y_zw x_y_zw).hom =
      (assoc cxy rXZW rYZW rXYZW).hom ≫ rXYZW.map x_y_zw (𝟙 X) t := by
    have h := assoc_natural cxy rXZW rYZW rXYZW xy xy_zw y_zw x_y_zw (𝟙 X) (𝟙 Y) zw.iso.hom
    rwa [hid xy] at h
  have base : rFW.map rF'W (assoc cxy rF ry rF').hom (𝟙 W) ≫ (assoc rF' rF'W rYW rXYW).hom ≫
      rXYW.map rXYZW (𝟙 X) (assoc ry rYW rzw rYZW).hom =
      (assoc rF rFW rzw rXZW).hom ≫ (assoc cxy rXZW rYZW rXYZW).hom := by
    rw [assoc_hom cxy rF ry rF' F F', assoc_hom rF' rF'W rYW rXYW F'W XYW,
      assoc_hom ry rYW rzw rYZW YW YZW, assoc_hom rF rFW rzw rXZW FW XZW,
      assoc_hom cxy rXZW rYZW rXYZW XZW XYZW]
    simp only [map, cxy, rF, rF', ry, rzw, rFW, rF'W, rYW, rXYW, rXZW, rYZW, rXYZW, Iso.refl_hom,
      Iso.refl_inv, Category.id_comp, Category.comp_id, fuseHom_id]
    exact fuse_pentagon xy.product F yz.product F' FW zw.product XZW YZW XYZW F'W YW XYW
  have hp : IsIso (rFW.map xyz_w p (𝟙 W)) := by
    have hp' : rFW.map xyz_w p (𝟙 W) = (fuseIso FW xyz_w.product
        (fuseIso F xy_z.product xy.iso (Iso.refl Z) ≪≫ xy_z.iso) (Iso.refl W) ≪≫
          xyz_w.iso).hom := by
      simp [map, p, rFW, rF]
    rw [hp']
    infer_instance
  refine (cancel_epi (rFW.map xyz_w p (𝟙 W))).1 ?_
  have s₁ : rFW.map xyz'_w ((assoc cxy rF ry rF').hom ≫ q) (𝟙 W) =
      rFW.map rF'W (assoc cxy rF ry rF').hom (𝟙 W) ≫ rF'W.map xyz'_w q (𝟙 W) := by
    rw [map_comp, Category.comp_id]
  have s₂ : rXYW.map x_y_zw (𝟙 X) ((assoc ry rYW rzw rYZW).hom ≫ t) =
      rXYW.map rXYZW (𝟙 X) (assoc ry rYW rzw rYZW).hom ≫ rXYZW.map x_y_zw (𝟙 X) t := by
    rw [map_comp, Category.comp_id]
  have s₃ : rXYW.map x_yzw (𝟙 X) r ≫ x_yzw.map x_y_zw (𝟙 X) (assoc yz yz_w zw y_zw).hom =
      rXYW.map x_y_zw (𝟙 X) ((assoc ry rYW rzw rYZW).hom ≫ t) := by
    rw [map_comp, Category.comp_id, n₃]
  rw [reassoc_of% (map_comp rFW xyz_w xyz'_w p (assoc xy xy_z yz x_yz).hom (𝟙 W) (𝟙 W)), n₁, s₁,
    Category.assoc, reassoc_of% n₂, s₃, s₂, reassoc_of% base, reassoc_of% n₄, n₅]

/-- **Triangle** for realised composites. -/
theorem triangle {V : Bimodule N N} {D₀ : Bimodule M N} {E₀ : Bimodule N P}
    {C₀ C₀' : Bimodule M P} (xv : Realisation S X V D₀) (vy : Realisation S V Y E₀)
    (xv_y : Realisation S D₀ Y C₀) (x_vy : Realisation S X E₀ C₀') (xy : Realisation S X Y A₁)
    (u : S.toBimodule ≅ V) :
    (assoc xv xv_y vy x_vy).hom ≫ x_vy.map xy (𝟙 X) (vy.leftUnit u).hom =
      xv_y.map xy (xv.rightUnit u).hom (𝟙 Y) := by
  let XS := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  let SY := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y
  let XS_Y := VonNeumannAlgebra.ConnesFusion.fusion S XS.toBimodule Y
  let X_SY := VonNeumannAlgebra.ConnesFusion.fusion S X SY.toBimodule
  let rXS : Realisation S X S.toBimodule XS.toBimodule := ⟨XS, Iso.refl _⟩
  let rSY : Realisation S S.toBimodule Y SY.toBimodule := ⟨SY, Iso.refl _⟩
  let rXS_Y : Realisation S XS.toBimodule Y XS_Y.toBimodule := ⟨XS_Y, Iso.refl _⟩
  let rX_SY : Realisation S X SY.toBimodule X_SY.toBimodule := ⟨X_SY, Iso.refl _⟩
  let p : XS.toBimodule ⟶ D₀ := rXS.map xv (𝟙 X) u.hom
  let q : SY.toBimodule ⟶ E₀ := rSY.map vy u.hom (𝟙 Y)
  have n : rXS_Y.map xv_y p (𝟙 Y) ≫ (assoc xv xv_y vy x_vy).hom =
      (assoc rXS rXS_Y rSY rX_SY).hom ≫ rX_SY.map x_vy (𝟙 X) q :=
    assoc_natural rXS rXS_Y rSY rX_SY xv xv_y vy x_vy (𝟙 X) u.hom (𝟙 Y)
  have hl : q ≫ (vy.leftUnit u).hom = (fuseLeftUnit SY).hom := by
    simpa [q, map, rSY] using leftUnit_hom vy u SY
  have hr : p ≫ (xv.rightUnit u).hom = (fuseRightUnit XS).hom := by
    simpa [p, map, rXS] using rightUnit_hom xv u XS
  have hp : IsIso (rXS_Y.map xv_y p (𝟙 Y)) := by
    have hp' : rXS_Y.map xv_y p (𝟙 Y) = (fuseIso XS_Y xv_y.product
        (fuseIso XS xv.product (Iso.refl X) u ≪≫ xv.iso) (Iso.refl Y) ≪≫ xv_y.iso).hom := by
      simp [map, p, rXS_Y, rXS]
    rw [hp']
    infer_instance
  refine (cancel_epi (rXS_Y.map xv_y p (𝟙 Y))).1 ?_
  rw [reassoc_of% n, map_comp, map_comp, hl, hr, Category.comp_id, Category.comp_id,
    assoc_hom rXS rXS_Y rSY rX_SY XS_Y X_SY]
  simp only [map, rXS, rSY, rXS_Y, rX_SY, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id, fuseHom_id]
  rw [← Category.assoc, fuse_triangle XS XS_Y SY X_SY xy.product]

end Coherence

end Realisation

end FieldTheoryResults.ConformalNets
