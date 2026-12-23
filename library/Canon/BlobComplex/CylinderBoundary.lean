/-
The boundary of a cylinder and product fields on its side.
-/
import Canon.BlobComplex.Assembles
import Canon.BlobComplex.BoundaryValue
import Canon.BlobComplex.Cylinder

/-!
# The boundary of a cylinder

The boundary of `Y × [s, t]` is made of two copies of `Y`, the ends, and of the side
`∂Y × [s, t]`.  A field `d` on `∂Y` gives the product field on the side.

## Main definitions

* `BlobComplex.Manifold.side Y h`: the side `∂Y × [s, t]`.
* `BlobComplex.Manifold.cylinderParts Y h`: the ends and the side, mapped to the boundary.
* `BlobComplex.SystemOfFields.sideField S Y d h`: the product field `d × [s, t]`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

namespace Manifold

variable {k : ℕ} {s t : ℝ}

theorem isTopologicalManifold_side : ∀ {k : ℕ} (Y : Manifold k), s < t →
    TopManifold.IsTopologicalManifold k (↥Y.rim × Icc s t)
  | 0, _, _ => TopManifold.isTopologicalManifold_zero_iff.2
      ⟨inferInstance, inferInstance⟩
  | _ + 1, Y, h => (Y.boundary.cylinder h).isTopologicalManifold

/-- The side `∂Y × [s, t]` of the cylinder. -/
def side (Y : Manifold k) (h : s < t) : Manifold k where
  carrier := ↥Y.rim × Icc s t
  compactSpace :=
    have := isCompact_iff_compactSpace.1 Y.isClosed_rim.isCompact
    inferInstance
  isTopologicalManifold := Y.isTopologicalManifold_side h

/-- The inclusion of the side in the boundary of the cylinder. -/
def sideIncl (Y : Manifold k) (h : s < t) : C(Y.side h, (Y.cylinder h).boundary) :=
  ⟨fun p => ⟨(p.1.1, p.2), (Y.mem_boundarySet_cylinder h _).2 (Or.inl p.1.2)⟩,
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _⟩

/-- The end of the cylinder at a boundary point `x` of `[s, t]`. -/
def endIncl (Y : Manifold k) (h : s < t) (x : Icc s t) (hx : (x : ℝ) = s ∨ (x : ℝ) = t) :
    C(Y, (Y.cylinder h).boundary) :=
  ⟨fun y => ⟨(y, x), (Y.mem_boundarySet_cylinder h _).2 (Or.inr hx)⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩

/-- The two ends and the side, mapped to the boundary of the cylinder. -/
def cylinderParts (Y : Manifold k) (h : s < t) :
    (Y.sum Y).sum (Y.side h) → (Y.cylinder h).boundary :=
  Sum.elim (Sum.elim (Y.endIncl h ⟨s, left_mem_Icc.2 h.le⟩ (Or.inl rfl))
    (Y.endIncl h ⟨t, right_mem_Icc.2 h.le⟩ (Or.inr rfl))) (Y.sideIncl h)

end Manifold

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- The product field `d × [s, t]` on the side of the cylinder. -/
def sideField : ∀ {k : ℕ} (Y : Manifold k), k ≤ n → S.BoundaryValue Y →
    ∀ {s t : ℝ} (h : s < t), S.Field (Y.side h)
  | 0, Y, _, _, _, _, h =>
    (S.nonempty_unique_field (Y.side h) (Nat.zero_le n)
      (inferInstanceAs (IsEmpty (↥Y.rim × _)))).some.default
  | _ + 1, Y, hk, d, _, _, h =>
    S.map (Y.boundary.cylinderHomeo h : Y.boundary.prodInterval ≃ₜ Y.side h)
      (S.prod Y.boundary hk d)

end SystemOfFields

end BlobComplex

end
