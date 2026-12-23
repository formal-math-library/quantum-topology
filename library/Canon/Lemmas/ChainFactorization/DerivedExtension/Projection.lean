/-
Projections of internally graded complexes.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Flat

/-!
# Projections of complexes

The image of a projection of a complex that keeps degrees and commutes with the differential is a
complex.  Quasi-isomorphisms that commute with projections restrict to quasi-isomorphisms of the
images.

## Main definitions

* `ChainFactorization.DerivedExtension.GComplex.Projection`: such projections.
* `ChainFactorization.DerivedExtension.GComplex.Projection.image`: the images.

## Main results

* `ChainFactorization.DerivedExtension.GComplex.Projection.isHomologyIso_restrict`.
-/

universe w v

noncomputable section

namespace ChainFactorization.DerivedExtension.GComplex

open scoped DirectSum

variable {R : Type w} [CommRing R]

/-- A projection of a complex that keeps degrees and commutes with the differential. -/
structure Projection (C : GComplex.{w, v} R) where
  /-- The projection. -/
  proj : C.carrier →ₗ[R] C.carrier
  proj_proj : ∀ x, proj (proj x) = proj x
  proj_mem : ∀ {n : ℤ} {x : C.carrier}, x ∈ C.deg n → proj x ∈ C.deg n
  d_proj : ∀ x, C.d (proj x) = proj (C.d x)

namespace Projection

variable {C D : GComplex.{w, v} R} (P : C.Projection) (Q : D.Projection)

theorem mem_range {x : C.carrier} : x ∈ LinearMap.range P.proj ↔ P.proj x = x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ P.proj_proj y, fun h => ⟨x, h⟩⟩

/-- The homogeneous elements of the image. -/
abbrev deg (n : ℤ) : Submodule R (LinearMap.range P.proj) :=
  (C.deg n).comap (LinearMap.range P.proj).subtype

/-- The homogeneous parts of the projection of an element. -/
def parts : C.carrier →ₗ[R] ⨁ n, P.deg n :=
  DirectSum.toModule R ℤ _ (fun n => DirectSum.lof R ℤ (fun n => P.deg n) n ∘ₗ
    LinearMap.codRestrict _ (P.proj.rangeRestrict ∘ₗ (C.deg n).subtype)
      fun x => P.proj_mem x.2) ∘ₗ C.parts

theorem parts_of_mem {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) : P.parts x =
    DirectSum.lof R ℤ (fun n => P.deg n) n ⟨P.proj.rangeRestrict x, P.proj_mem hx⟩ := by
  rw [parts, LinearMap.comp_apply, C.parts_of_mem hx, DirectSum.toModule_lof]
  rfl

theorem coe_parts (x : C.carrier) :
    DirectSum.coeLinearMap P.deg (P.parts x) = P.proj.rangeRestrict x :=
  LinearMap.congr_fun (C.hom_ext (f := DirectSum.coeLinearMap P.deg ∘ₗ P.parts)
    (g := P.proj.rangeRestrict) fun n x hx => by
      rw [LinearMap.comp_apply, P.parts_of_mem hx, DirectSum.coeLinearMap_lof]) x

theorem rangeRestrict_coe (x : LinearMap.range P.proj) : P.proj.rangeRestrict x.1 = x :=
  Subtype.ext (P.mem_range.1 x.2)

/-- **The image of a projection.** -/
@[reducible]
def image : GComplex.{w, v} R where
  carrier := .of R (LinearMap.range P.proj)
  deg := P.deg
  decomposition := decompositionOfLinearMap (P.parts ∘ₗ Submodule.subtype _)
    (fun x => (P.coe_parts x.1).trans (P.rangeRestrict_coe x))
    fun n x => (P.parts_of_mem x.2).trans (congrArg _ (Subtype.ext (P.rangeRestrict_coe x.1)))
  d := C.d.restrict fun x hx => P.mem_range.2 (by rw [← P.d_proj, P.mem_range.1 hx])
  d_mem h := C.d_mem h
  d_d x := Subtype.ext (C.d_d x.1)

variable {P Q}

/-- Maps that commute with projections respect their images. -/
theorem apply_mem_range {f : C.carrier →ₗ[R] D.carrier} (h : ∀ x, f (P.proj x) = Q.proj (f x)) :
    ∀ x ∈ LinearMap.range P.proj, f x ∈ LinearMap.range Q.proj :=
  fun x hx => Q.mem_range.2 (by rw [← h, P.mem_range.1 hx])

/-- **Quasi-isomorphisms that commute with projections** are quasi-isomorphisms on the images. -/
theorem isHomologyIso_restrict {f : C.carrier →ₗ[R] D.carrier}
    (h : ∀ x, f (P.proj x) = Q.proj (f x)) (hf : IsHomologyIso C.d D.d f) :
    IsHomologyIso P.image.d Q.image.d (f.restrict (apply_mem_range h)) :=
  IsHomologyIso.of_retract (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hf.1 x.1))
    (Submodule.subtype _) P.proj.rangeRestrict (Submodule.subtype _) Q.proj.rangeRestrict
    (fun _ => rfl) (fun x => Subtype.ext (P.d_proj x).symm) (fun _ => rfl)
    (fun y => Subtype.ext (Q.d_proj y).symm) P.rangeRestrict_coe Q.rangeRestrict_coe
    (fun _ => rfl) (fun x => Subtype.ext (h x)) hf

/-- **Quasi-isomorphisms onto the image of a projection** restrict to the images of smaller ones. -/
theorem exists_isHomologyIso_image {S : D.Projection} {f : C.carrier →ₗ[R] S.image.carrier} {c : R}
    (hQ : LinearMap.range Q.proj ≤ LinearMap.range S.proj)
    (h : ∀ x, (f (P.proj x)).1 = Q.proj (f x).1) (hf : IsHomologyIso C.d (c • S.image.d) f) :
    ∃ g : P.image.carrier →ₗ[R] Q.image.carrier, (∀ x, (g x).1 = (f x.1).1) ∧
      IsHomologyIso P.image.d (c • Q.image.d) g := by
  have hmem (x : P.image.carrier) : (f x.1).1 ∈ LinearMap.range Q.proj :=
    Q.mem_range.2 ((h x.1).symm.trans (congrArg (fun y => (f y).1) (P.mem_range.1 x.2)))
  refine ⟨LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ f ∘ₗ Submodule.subtype _) hmem,
    fun _ => rfl, IsHomologyIso.of_retract (LinearMap.ext fun x => Subtype.ext ?_)
      (Submodule.subtype _) P.proj.rangeRestrict (Submodule.inclusion hQ)
      (Q.proj.rangeRestrict ∘ₗ Submodule.subtype _) (fun _ => rfl)
      (fun x => Subtype.ext (P.d_proj x).symm) (fun _ => rfl) (fun y => Subtype.ext ?_)
      P.rangeRestrict_coe (fun y => Q.rangeRestrict_coe y) (fun _ => rfl)
      (fun x => Subtype.ext (h x)) hf⟩
  · have h1 := congrArg Subtype.val (LinearMap.congr_fun hf.1 x.1)
    exact h1
  · exact (map_smul Q.proj c _).trans (congrArg (c • ·) (Q.d_proj y.1).symm)

end Projection

end ChainFactorization.DerivedExtension.GComplex
