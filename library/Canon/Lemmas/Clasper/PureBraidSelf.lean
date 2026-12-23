/-
A link is obtained from itself by the insertion of a pure braid only if the trivial braid
represents the braid; on two strands, only if the braid is trivial.
-/
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Clasper.PureBraid

/-!
# Links obtained from themselves by the insertion of a pure braid

If a link is obtained from itself by the insertion of a pure braid `b`, the braid that is put
into the cylinder is the set of vertical segments that was there, so that the trivial geometric
braid represents `b`.  On two strands a geometric braid represents one element of the braid
group only, and `b` is the trivial braid: no link is obtained from itself by the insertion of a
full twist of two strands.

## Main results

* `Clasper.Link.IsBraidInsertion.isGeometricBraidOf_nil_of_self`: a link is obtained from itself
  by the insertion of `b` only if the trivial geometric braid represents `b`.
* `Clasper.Link.IsBraidInsertion.eq_one_of_self_two`: on two strands, only if `b = 1`.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- If a link and a link obtained from it by the insertion of a pure braid `b` have the same
image, the trivial geometric braid represents `b`: both links meet the cylinder in the image of
the vertical segments. -/
theorem IsBraidInsertion.isGeometricBraidOf_nil_of_carrier_eq {γ γ' : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ' b)
    (hc : γ'.carrier = γ.carrier) :
    Braid.IsGeometricBraidOf (b : Braid.BraidGroup n)
      (Braid.geometricBraid ([] : List (Fin (n - 1) × Bool))) := by
  obtain ⟨β, i, hβ, -, -, hinj, h1, h2, -, -⟩ := h
  have himg : i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) = i '' β := by
    rw [← h1, ← h2, hc]
  have h0 : Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) ⊆ Braid.braidBox n :=
    (Braid.isGeometricBraidOf_geometricBraid []).subset_braidBox
  rw [(hinj.image_eq_image_iff h0 hβ.subset_braidBox).1 himg]
  exact hβ

/-- A link is obtained from itself by the insertion of a pure braid `b` only if the trivial
geometric braid represents `b`. -/
theorem IsBraidInsertion.isGeometricBraidOf_nil_of_self {γ : Link I M P c} {n : ℕ}
    {b : Braid.PureBraidGroup n} (h : γ.IsBraidInsertion o γ b) :
    Braid.IsGeometricBraidOf (b : Braid.BraidGroup n)
      (Braid.geometricBraid ([] : List (Fin (n - 1) × Bool))) :=
  h.isGeometricBraidOf_nil_of_carrier_eq rfl

/-- A link is obtained from a link with the same image by the insertion of a pure braid on two
strands only if the braid is trivial. -/
theorem IsBraidInsertion.eq_one_of_carrier_eq_two {γ γ' : Link I M P c}
    {b : Braid.PureBraidGroup 2} (h : γ.IsBraidInsertion o γ' b)
    (hc : γ'.carrier = γ.carrier) : b = 1 := by
  have h1 := Braid.isGeometricBraidOf_two_iff.1 (h.isGeometricBraidOf_nil_of_carrier_eq hc)
  apply Subtype.ext
  rw [← h1]
  rfl

/-- A link is obtained from itself by the insertion of a pure braid on two strands only if the
braid is trivial. -/
theorem IsBraidInsertion.eq_one_of_self_two {γ : Link I M P c} {b : Braid.PureBraidGroup 2}
    (h : γ.IsBraidInsertion o γ b) : b = 1 :=
  h.eq_one_of_carrier_eq_two rfl

end Link

end Clasper
