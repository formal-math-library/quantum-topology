import Canon.Lemmas.ComplementaryLemmas.Crystal.Topology
import Canon.Lemmas.ComplementaryLemmas.LineStack.Overlaps

/-!
# Overlaps on the crystalline site

* `ComplementaryLemmas.Crystal.overlaps`: the functions on the overlaps of a family of objects of the
  crystalline site are the tensor products.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme TensorProduct

namespace ComplementaryLemmas.Crystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} {T T₁ T₂ : X.Crystalline π}

/-- The functions on `Ŝ`. -/
abbrev functions (T : X.Crystalline π) : CommRingCat.{u} :=
  (crystallineStructurePresheaf X π).obj (op T)

/-- The functions on `Ŝ'` as an algebra over those on `Ŝ`. -/
abbrev algebra (f : T₁ ⟶ T) : Algebra (functions T) (functions T₁) := f.hom.ringHom.hom.toAlgebra

/-- The tensor product of the functions on two objects. -/
theorem isPushout_tensor (f : T₁ ⟶ T) (g : T₂ ⟶ T) :
    letI := algebra f
    letI := algebra g
    IsPushout f.hom.ringHom g.hom.ringHom
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        _ →+* functions T₁ ⊗[functions T] functions T₂))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        _ →+* functions T₁ ⊗[functions T] functions T₂)) :=
  letI := algebra f
  letI := algebra g
  CommRingCat.isPushout_tensorProduct (functions T) (functions T₁) (functions T₂)

variable {ι : Type u} {Y : ι → X.Crystalline π} (f : ∀ i, Y i ⟶ T)

/-- The functions on the overlaps of a family are the tensor products. -/
def overlaps :
    letI (i : ι) := algebra (f i)
    Overlaps (crystallineStructurePresheaf X π) f :=
  letI (i : ι) := algebra (f i)
  { P := fun i j => fibre (isPushout_tensor (f i) (f j))
    fst := fun i j => fibreFst (isPushout_tensor (f i) (f j))
    snd := fun i j => fibreSnd (isPushout_tensor (f i) (f j))
    exists_lift := fun {i j _} a b h =>
      let h' := isPullback_fibre (isPushout_tensor (f i) (f j))
      ⟨h'.lift a b h.symm, h'.lift_fst _ _ _, h'.lift_snd _ _ _⟩
    comp := fun i j => (isPullback_fibre (isPushout_tensor (f i) (f j))).w.symm
    ring := fun _ _ => RingEquiv.refl _
    ring_left := fun _ _ _ => rfl
    ring_right := fun _ _ _ => rfl
    exists_triple := fun k i j =>
      let g := fibreFst (isPushout_tensor (f i) (f j)) ≫ f i
      have h : IsPushout (f k).hom.ringHom g.hom.ringHom _ _ :=
        CommRingCat.isPushout_tensorProduct (functions T) (functions (Y k))
          (functions (Y i) ⊗[functions T] functions (Y j))
      ⟨fibre h, fibreFst h, fibreSnd h, (Category.assoc _ _ _).trans (isPullback_fibre h).w.symm,
        RingHom.id (functions (Y k) ⊗[functions T] (functions (Y i) ⊗[functions T] functions (Y j))),
        fun _ _ h => h, fun _ => rfl, fun _ => rfl⟩ }

end ComplementaryLemmas.Crystal
