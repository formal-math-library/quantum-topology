/-
Pictures read along a continuous injective map.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.UsedPicture

/-!
# Pictures along a map

A picture of a part of a space is read on another space along a continuous injective map whose
range holds the part: the preimage is pictured, with the faces, coordinates, rims and angles
carried back.

## Main definitions

* `Canon.CraneYetter.UsedPicture.comap`: the picture read along a map.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X X' : Type*} [TopologicalSpace X]
  [TopologicalSpace X'] {R : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ}
  {rim : Fin 10 → Set X} {angle : Fin 10 → X → Circle}

/-- A picture read along a continuous injective map whose range holds the pictured part. -/
@[simps]
def UsedPicture.comap (P : UsedPicture B K J R face coord rim angle) {e : X' → X}
    (he : Continuous e) (hei : Function.Injective e) (hR : R ⊆ range e) :
    UsedPicture B K J (e ⁻¹' R) (fun k => e ⁻¹' face k) (fun k => coord k ∘ e)
      (fun j => e ⁻¹' rim j) (fun j => angle j ∘ e) where
  picture := P.picture ∘ e
  continuousOn_picture := P.continuousOn_picture.comp he.continuousOn fun _ hy => hy
  injOn_picture := P.injOn_picture.comp hei.injOn fun _ hy => hy
  image_picture := by
    rw [image_comp, image_preimage_eq_of_subset hR, P.image_picture]
  mem_face_iff k hk y hy := P.mem_face_iff k hk (e y) hy
  picture_face k hk y hy := P.picture_face k hk (e y) hy
  mem_rim_iff j hj y hy := P.mem_rim_iff j hj (e y) hy
  picture_rim j hj y hy := P.picture_rim j hj (e y) hy

end Canon.CraneYetter

end
