/-
The spaces of the Turaev–Viro theory as projective limits.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.TuraevViro

/-!
# The Turaev–Viro theory on projective limits

The state sums of the triangulated cylinders on a surface are a projective system.  The space that
the Turaev–Viro theory gives the surface is its limit, and a bordism acts by the map that its state
sums induce on the limits.

## Main results

* `DefectTQFT.IsTuraevViroTQFT.exists_range_eq_projectiveLimit`
-/

open CategoryTheory MonoidalCategory

universe u v₁ u₁

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}} {T : BordismB.TQFT 2 (ModuleCat.{u} k)}

/-- **The Turaev–Viro theory on projective limits.**  The space of a surface is the projective limit
of the state sums of the triangulated cylinders on it, the families `v` of functions on the
colourings of its triangulations that these maps carry to each other.  A bordism acts by the map
that its state sums induce. -/
theorem IsTuraevViroTQFT.exists_range_eq_projectiveLimit (hT : IsTuraevViroTQFT S T) :
    ∃ e : ∀ X, T.obj X →ₗ[k] ∀ τ : OrderedTriangulation X, τ.Colouring k S → k,
      (∀ X, Function.Injective (e X)) ∧
      (∀ X v, v ∈ LinearMap.range (e X) ↔ ∀ (W : BordismB X X) (τ τ' : OrderedTriangulation X)
        (t : BordismTriangulation W τ τ'), BordismB.Hom.mk W = 𝟙 X →
          (t.stateSum S).mulVec (v τ) = v τ') ∧
      ∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y) (τ₁ : OrderedTriangulation X)
        (τ₂ : OrderedTriangulation Y) (t : BordismTriangulation W τ₁ τ₂) (y : T.obj X),
          e Y ((T.map (BordismB.Hom.mk W)).hom y) τ₂ = (t.stateSum S).mulVec (e X y τ₁) := by
  obtain ⟨-, -, -, ι, hinj, hrange, hmap, -⟩ := hT
  have h1 : ∀ (X : BordismB.ClosedOrientedManifold 2) (W : BordismB X X)
      (τ τ' : OrderedTriangulation X) (t : BordismTriangulation W τ τ'),
      BordismB.Hom.mk W = 𝟙 X → ∀ y, (t.stateSum S).mulVec (ι τ y) = ι τ' y :=
    fun X W τ τ' t hW y => by
      refine (hmap X X W τ τ' t y).symm.trans ?_
      rw [hW, T.map_id]
      rfl
  refine ⟨fun X => LinearMap.pi fun τ => ι τ, fun X y y' h => ?_, fun X v => ⟨?_, fun hv => ?_⟩,
    hmap⟩
  · obtain ⟨τ⟩ := nonempty_orderedTriangulation X
    exact hinj X τ (congrFun h τ)
  · rintro ⟨y, rfl⟩ W τ τ' t hW
    exact h1 X W τ τ' t hW y
  · obtain ⟨τ⟩ := nonempty_orderedTriangulation X
    obtain ⟨W, hW⟩ := BordismB.Hom.exists_rep (𝟙 X)
    obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ
    obtain ⟨y, hy⟩ := (hrange X τ W t hW).ge ⟨v τ, hv W τ τ t hW⟩
    refine ⟨y, funext fun τ' => ?_⟩
    obtain ⟨t', -⟩ := exists_bordismTriangulation W τ τ'
    exact (h1 X W τ τ' t' hW y).symm.trans ((congrArg _ hy).trans (hv W τ τ' t' hW))

end DefectTQFT
