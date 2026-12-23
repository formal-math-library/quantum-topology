import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameDiscrete
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameTorsors

/-!
# The universal matrix over a trivial torsor

When the points of `G` are exactly the invertible matrices, the inverse of the matrix of the
universal point over `R ⊗ H` is a universal matrix over the algebra `R`.

## Main result

* `DerivedGeometry.Frame.isUniversal_inv_universalPoint`
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.Frame

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type u} [Fintype ι] [DecidableEq ι]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

include hρ in
/-- **The inverse of the universal point is a universal matrix**, when every invertible matrix is
that of a unique point. -/
theorem isUniversal_inv_universalPoint (hbij : ∀ R, Function.Bijective (ρ R))
    (a : TrivialTorsors k H)
    (g : (resolvedMatrices k ι).obj a.base ⟶
      (resolvedMatrices k ι).obj (Translation.universalObj k H a).base)
    (hb : g.base = (torsorMatrix ρ (Translation.unitHom a)).base)
    (he : g.entries = ((ρ _ (Translation.groupPoint (Translation.universalObj k H a))⁻¹ :
      (Matrix ι ι (Translation.universalObj k H a).base)ˣ) :
        Matrix ι ι (Translation.universalObj k H a).base).map
          (zeroClassIso (Translation.universalObj k H a).base).inv.hom) :
    MatrixAlgebra.Hom.IsUniversal g := by
  let b := Translation.universalObj k H a
  let u := Translation.groupPoint b
  refine ⟨?_, fun B β N hN => ?_⟩
  · rw [he]
    exact ((ρ _ u⁻¹).isUnit).map (zeroClassIso b.base).inv.hom.toRingHom.mapMatrix
  obtain ⟨q, hq⟩ := (hbij B).2 hN.unit⁻¹
  -- a map out of the universal algebra is fixed by its values on the algebra and the point
  have key : ∀ h : b.base ⟶ B,
      (((ρ b.base u⁻¹ : (Matrix ι ι b.base)ˣ) : Matrix ι ι b.base).map h.hom = N ↔
        (affineGroupFunctor k H).map h u = q) := fun h => by
    rw [← hρ h, map_inv, map_inv]
    constructor
    · intro e
      refine (hbij B).1 (Eq.trans ?_ hq.symm)
      rw [← inv_inj, inv_inv]
      exact Units.ext e
    · intro e
      rw [e, hq, inv_inv]
      rfl
  let β₀ : a.base ⟶ B := (zeroClassIso a.base).inv ≫ β
  let qv : H →ₐ[k] B := (show HopfAlgebra.Points k H B from q).val.ofConv
  let h₀ : b.base ⟶ B := CommAlgCat.ofHom
    (Algebra.TensorProduct.lift β₀.hom qv fun _ _ => Commute.all _ _)
  have hinl : ∀ r : a.base, h₀.hom (r ⊗ₜ[k] (1 : H)) = β₀.hom r := fun r => by
    show Algebra.TensorProduct.lift β₀.hom qv (fun _ _ => Commute.all _ _) (r ⊗ₜ[k] (1 : H)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hinr : (affineGroupFunctor k H).map h₀ u = q := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
    show Algebra.TensorProduct.lift β₀.hom qv (fun _ _ => Commute.all _ _) ((1 : a.base) ⊗ₜ[k] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  refine ⟨(zeroClassIso b.base).hom ≫ h₀, ⟨?_, ?_⟩, fun h hh => ?_⟩
  · rw [hb]
    show ((zeroClassIso a.base).hom ≫ (Translation.unitHom a).base ≫ (zeroClassIso b.base).inv) ≫
      (zeroClassIso b.base).hom ≫ h₀ = β
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (zeroClassIso b.base) h₀)))).trans ?_)
    refine (congrArg (_ ≫ ·) (CommAlgCat.hom_ext (AlgHom.ext hinl) :
      (Translation.unitHom a).base ≫ h₀ = β₀)).trans ?_
    exact Iso.hom_inv_id_assoc _ _
  · refine (congrArg (fun M => Matrix.map M _) he).trans (Matrix.map_map.trans ?_)
    refine Eq.trans ?_ ((key h₀).2 hinr)
    exact congrArg (fun f => Matrix.map _ f) (congrArg (fun f : b.base ⟶ B => ⇑f.hom)
      (Iso.inv_hom_id_assoc (zeroClassIso b.base) h₀))
  obtain ⟨h₁, h₂⟩ := hh
  rw [hb] at h₁
  replace h₂ := Matrix.map_map.symm.trans ((congrArg (fun M => Matrix.map M _) he).symm.trans h₂)
  let h' : b.base ⟶ B := (zeroClassIso b.base).inv ≫ h
  have hu : (affineGroupFunctor k H).map h' u = q := (key h').1 h₂
  have hl : (Translation.unitHom a).base ≫ h' = β₀ := by
    show _ = (zeroClassIso a.base).inv ≫ β
    refine Eq.trans ?_ (congrArg ((zeroClassIso a.base).inv ≫ ·) h₁)
    exact (Iso.inv_hom_id_assoc (zeroClassIso a.base) _).symm.trans
      (congrArg (_ ≫ ·) (((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm))
  suffices e : h' = h₀ by
    rw [← e]
    exact ((Iso.hom_inv_id_assoc (zeroClassIso b.base) h)).symm
  refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r x => ?_)
  let φ : a.base ⊗[k] H →ₐ[k] B := h'.hom
  show φ (r ⊗ₜ[k] x) = Algebra.TensorProduct.lift β₀.hom qv (fun _ _ => Commute.all _ _) (r ⊗ₜ[k] x)
  rw [Algebra.TensorProduct.lift_tmul, ← hl,
    show qv = (show HopfAlgebra.Points k H B from (affineGroupFunctor k H).map h' u).val.ofConv
      from congrArg (fun z : HopfAlgebra.Points k H B => z.val.ofConv) hu.symm]
  show _ = φ (r ⊗ₜ[k] (1 : H)) * φ ((1 : a.base) ⊗ₜ[k] x)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end DerivedGeometry.Frame

end
