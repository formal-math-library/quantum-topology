import Canon.ClassicalLanglands.AlgebraicStack
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Sections of trivial line bundles over square-zero extensions of a field

The trivial line bundles with a section form a category fibred in groupoids over the schemes over
`k`: the prestack of the quotient of the affine line by the multiplicative group. An object is a
scheme with a function, and a map is a map of schemes with an invertible function by which the
two functions differ. This file gives that category, its objects over `Spec k` and over
`Spec (k ⊕ M)`, and the maps between them.

## Main definitions

* `ClassicalLanglands.LineSection k`, `ClassicalLanglands.LineSection.projection k`: the category.
* `ClassicalLanglands.LineSection.origin k`: the zero function on `Spec k`.
* `ClassicalLanglands.LineSection.tangent M m`: the function `m` on `Spec (k ⊕ M)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TrivSqZeroExt

namespace ClassicalLanglands

variable (k : Type u) [Field k]

/-- A scheme over `k` with a section of its trivial line bundle, that is, a function. -/
structure LineSection : Type (u + 1) where
  /-- The scheme. -/
  base : Over (Spec (CommRingCat.of k))
  /-- The function. -/
  sec : Γ(base.left, ⊤)

namespace LineSection

variable {k}

/-- The functions of a scheme over `k`. -/
abbrev functions (T : Over (Spec (CommRingCat.of k))) : Type u :=
  Γ(T.left, ⊤)

/-- The pullback of functions along a map of schemes. -/
abbrev pull {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) : functions T →+* functions S :=
  f.left.appTop.hom

/-- A map of schemes with an invertible function `u`, the pulled back section being `u` times the
section. -/
@[ext]
structure Hom (a b : LineSection k) : Type u where
  /-- The map of schemes. -/
  map : a.base ⟶ b.base
  /-- The isomorphism of line bundles. -/
  unit : (functions a.base)ˣ
  /-- The pulled back section is the section times the invertible function. -/
  pull_sec : pull map b.sec = unit * a.sec

theorem pull_id_apply (T : Over (Spec (CommRingCat.of k))) (r : functions T) :
    pull (𝟙 T) r = r := by
  simp [pull]

theorem pull_comp_apply {R S T : Over (Spec (CommRingCat.of k))} (f : R ⟶ S) (g : S ⟶ T)
    (r : functions T) : pull (f ≫ g) r = pull f (pull g r) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.1 (Scheme.Hom.comp_appTop f.left g.left)) r

instance : Category (LineSection k) where
  Hom := Hom
  id a := ⟨𝟙 _, 1, by simp [pull_id_apply]⟩
  comp φ ψ := ⟨φ.map ≫ ψ.map, Units.map (pull φ.map).toMonoidHom ψ.unit * φ.unit, by
    rw [pull_comp_apply, ψ.pull_sec, map_mul, φ.pull_sec, Units.val_mul, mul_assoc]
    rfl⟩
  id_comp φ := Hom.ext (Category.id_comp _) (Units.ext (by simp [pull_id_apply]))
  comp_id φ := Hom.ext (Category.comp_id _) (Units.ext (by simp))
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _) (Units.ext (by
    simp [pull_comp_apply, mul_assoc]))

variable (k) in
/-- The projection to schemes over `k`. -/
def projection : LineSection k ⥤ Over (Spec (CommRingCat.of k)) where
  obj a := a.base
  map φ := φ.map

@[simp] theorem projection_obj (a : LineSection k) : (projection k).obj a = a.base := rfl

@[simp] theorem projection_map {a b : LineSection k} (φ : a ⟶ b) :
    (projection k).map φ = φ.map := rfl

@[simp] theorem id_map (a : LineSection k) : Hom.map (𝟙 a) = 𝟙 _ := rfl

@[simp] theorem id_unit (a : LineSection k) : Hom.unit (𝟙 a) = 1 := rfl

@[simp] theorem comp_map {a b c : LineSection k} (φ : a ⟶ b) (ψ : b ⟶ c) :
    Hom.map (φ ≫ ψ) = φ.map ≫ ψ.map := rfl

theorem comp_unit {a b c : LineSection k} (φ : a ⟶ b) (ψ : b ⟶ c) :
    Hom.unit (φ ≫ ψ) = Units.map (pull φ.map).toMonoidHom ψ.unit * φ.unit := rfl

/-- Every map is a lift of its map of schemes. -/
theorem isHomLift_map {a b : LineSection k} (φ : a ⟶ b) :
    (projection k).IsHomLift φ.map φ :=
  Functor.IsHomLift.map (p := projection k) φ

/-- A map between two given objects lifts only its map of schemes. -/
theorem map_eq_of_isHomLift {a b : LineSection k} {f : a.base ⟶ b.base} {φ : a ⟶ b}
    (h : (projection k).IsHomLift f φ) : φ.map = f :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ (projection k) a b f φ h).symm

/-- The trivial line bundles with a section are fibred in groupoids over the schemes over `k`. -/
theorem isFiberedInGroupoids_projection : (projection k).IsFiberedInGroupoids where
  exists_lift {a R} f :=
    ⟨⟨R, pull f a.sec⟩, (⟨f, 1, (one_mul _).symm⟩ : Hom _ _),
      isHomLift_map (⟨f, 1, (one_mul _).symm⟩ : Hom ⟨R, pull f a.sec⟩ a)⟩
  isStronglyCartesian {a b} φ := by
    refine { toIsHomLift := isHomLift_map φ, universal_property' := ?_ }
    intro c (g : c.base ⟶ a.base) ψ hψ
    have hmap : ψ.map = g ≫ φ.map := map_eq_of_isHomLift hψ
    refine ⟨⟨g, ψ.unit * (Units.map (pull g).toMonoidHom φ.unit)⁻¹, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have h := ψ.pull_sec
      rw [hmap, pull_comp_apply, φ.pull_sec, map_mul] at h
      rw [Units.val_mul, mul_right_comm, ← h, mul_comm (pull g (φ.unit : functions a.base)),
        mul_assoc]
      simp [← map_mul]
    · exact isHomLift_map (⟨g, _, _⟩ : Hom c a)
    · exact Hom.ext hmap.symm (by
        rw [comp_unit]; exact mul_comm _ _ |>.trans (inv_mul_cancel_right _ _))
    · rintro χ ⟨hχ, rfl⟩
      have hg : χ.map = g := map_eq_of_isHomLift hχ
      subst hg
      exact Hom.ext rfl
        ((mul_inv_cancel_right χ.unit (Units.map (pull χ.map).toMonoidHom φ.unit)).symm.trans
          (congrArg (· * _) (mul_comm _ _)))

section Square

variable (k)

/-- The point `Spec k`. -/
abbrev point : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

variable (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]

/-- The scheme `Spec (k ⊕ M)`. -/
abbrev thickPoint : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))))

/-- The inclusion of the closed point. -/
def closedPoint : point k ⟶ thickPoint k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k M).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.fstHom k k M).toRingHom.comp (algebraMap k (TrivSqZeroExt k M)) =
        RingHom.id k from RingHom.ext (TrivSqZeroExt.fstHom k k M).commutes]
    exact Spec.map_id _)

/-- The projection to the point. -/
def contraction : thickPoint k M ⟶ point k :=
  Over.homMk (thickPoint k M).hom (Category.comp_id _)

variable {M} {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- The map of thickened points of a linear map. -/
def thickMap (f : M →ₗ[k] N) : thickPoint k N ⟶ thickPoint k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.map f).toRingHom.comp (algebraMap k (TrivSqZeroExt k M)) =
        algebraMap k (TrivSqZeroExt k N) from RingHom.ext (TrivSqZeroExt.map f).commutes])

variable {k}

/-- The element of `k` as a function on the point. -/
def scalar : k ≃+* functions (point k) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv

/-- The element of `k ⊕ M` as a function on the thickened point. -/
def thickScalar : TrivSqZeroExt k M ≃+* functions (thickPoint k M) :=
  (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k M))).symm.commRingCatIsoToRingEquiv

/-- Functions pull back along a map of spectra by the ring map. -/
theorem appTop_specMap {R R' : CommRingCat.{u}} (φ : R ⟶ R') (r : R) :
    (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r) =
      (Scheme.ΓSpecIso R').inv.hom (φ.hom r) :=
  (DFunLike.congr_fun (CommRingCat.hom_ext_iff.1 (Scheme.ΓSpecIso_inv_naturality φ)) r).symm

theorem pull_closedPoint (x : TrivSqZeroExt k M) :
    pull (closedPoint k M) (thickScalar x) = scalar x.fst :=
  appTop_specMap (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k M).toRingHom) x

theorem pull_contraction (r : k) :
    pull (contraction k M) (scalar r) = thickScalar (inl r) :=
  appTop_specMap (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))) r

theorem pull_thickMap (f : M →ₗ[k] N) (x : TrivSqZeroExt k M) :
    pull (thickMap k f) (thickScalar x) = thickScalar (TrivSqZeroExt.map f x) :=
  appTop_specMap (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom) x

variable (k) in
/-- The origin: the zero function on the point. -/
abbrev origin : LineSection k := ⟨point k, 0⟩

/-- The function `m` on the thickened point. -/
abbrev tangent (m : M) : LineSection k := ⟨thickPoint k M, thickScalar (inr m)⟩

/-- The map from the origin to `tangent m` over the closed point. -/
def toTangent (m : M) : origin k ⟶ tangent (k := k) m :=
  ⟨closedPoint k M, 1, by simp [pull_closedPoint]⟩

theorem isHomLift_toTangent (m : M) :
    (projection k).IsHomLift (closedPoint k M) (toTangent (k := k) m) :=
  isHomLift_map (toTangent m)

/-- The map from `tangent 0` back to the origin. -/
def ofTangentZero : tangent (k := k) (0 : M) ⟶ origin k :=
  ⟨contraction k M, 1, by simp⟩

theorem isHomLift_ofTangentZero :
    (projection k).IsHomLift (contraction k M) (ofTangentZero (k := k) (M := M)) :=
  isHomLift_map ofTangentZero

theorem closedPoint_contraction : closedPoint k M ≫ contraction k M = 𝟙 (point k) := by
  ext1
  exact Over.w (closedPoint k M)

theorem toTangent_ofTangentZero :
    toTangent (k := k) (0 : M) ≫ ofTangentZero = 𝟙 (origin k) :=
  Hom.ext closedPoint_contraction (by simp [comp_unit, toTangent, ofTangentZero])

theorem closedPoint_thickMap (f : M →ₗ[k] N) :
    closedPoint k N ≫ thickMap k f = closedPoint k M := by
  ext1
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (TrivSqZeroExt.fstHom k k N).toRingHom.comp (TrivSqZeroExt.map f).toRingHom =
      (TrivSqZeroExt.fstHom k k M).toRingHom from RingHom.ext fun x => by simp]

/-- An invertible function carries a section to its multiple. -/
def isoOfUnit {T : Over (Spec (CommRingCat.of k))} {s s' : functions T} (w : (functions T)ˣ)
    (h : s' = w * s) : (⟨T, s⟩ : LineSection k) ≅ ⟨T, s'⟩ where
  hom := ⟨𝟙 _, w, by rw [pull_id_apply, h]⟩
  inv := ⟨𝟙 _, w⁻¹, by rw [pull_id_apply, h, Units.inv_mul_cancel_left]⟩
  hom_inv_id := Hom.ext (Category.comp_id _) (Units.ext (by simp [comp_unit, pull_id_apply]))
  inv_hom_id := Hom.ext (Category.comp_id _) (Units.ext (by simp [comp_unit, pull_id_apply]))

/-- The invertible elements of `k ⊕ M` as invertible functions. -/
def thickUnit : (TrivSqZeroExt k M)ˣ →* (functions (thickPoint k M))ˣ :=
  Units.map thickScalar.toMonoidHom

@[simp] theorem coe_thickUnit (w : (TrivSqZeroExt k M)ˣ) :
    (thickUnit w : functions (thickPoint k M)) = thickScalar (w : TrivSqZeroExt k M) := rfl

/-- Multiplication by an invertible element of `k ⊕ M` fixes the zero section. -/
def scaleTangentZero (w : (TrivSqZeroExt k M)ˣ) :
    tangent (k := k) (0 : M) ≅ tangent (k := k) (0 : M) :=
  isoOfUnit (thickUnit w) (by simp)

end Square

end LineSection

end ClassicalLanglands

end
