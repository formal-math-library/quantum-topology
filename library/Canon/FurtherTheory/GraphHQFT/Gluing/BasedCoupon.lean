import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCoupon

/-!
# A coupon without arcs in the sphere with any base point

* `FurtherTheory.GraphHQFT.basedCoupon`: the sphere with a coupon without arcs, which is coloured by
  the identity, and with the base point `p`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT Set FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

variable (x) in
/-- A coupon without arcs in the sphere with the base point `p` and the constant map. -/
def basedCouponGraph (p : ↥sphereCoupon.supportᶜ) : GGraph X x where
  space := sphereBare.toCobordism
  graph := sphereCoupon
  points := {p.1}
  point_mem := by
    rintro _ rfl
    exact ⟨p.2, (roundLoop.boundary_eq_empty ▸ disjoint_empty _),
      _, (roundLoop.connectedComponent_eq_univ _).ge (mem_univ _),
        .inl (mem_iUnion.2 ⟨(0 : Fin 1), mem_image_of_mem _ (x := (0, 0, 0)) (by simp)⟩)⟩
  existsUnique_point w _ _ := by
    rw [roundLoop.connectedComponent_eq_univ]
    exact ⟨_, ⟨rfl, mem_univ _⟩, fun _ h => h.1⟩
  mapClass := .mk ⟨.const _ x, fun _ _ => rfl⟩

/-- This graph, where the coupon is coloured by the identity. -/
def basedCoupon (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (p : ↥sphereCoupon.supportᶜ) : ColouredXGraph S φ where
  toXGraph := basedCouponGraph x p
  colouring :=
    { colour := fun {_ r} _ => r.elim0
      colour_mem := fun {_ r} _ => r.elim0
      iso := fun {_ _ r} _ _ _ _ _ _ => r.elim0
      iso_refl := fun {_ r} _ => r.elim0
      iso_trans := fun {_ _ _ r} _ _ _ _ _ _ _ => r.elim0
      hom := fun _ => (1 : k) • 𝟙 (𝟙_ C)
      hom_natural := fun _ _ _ _ a _ => smul_id_comp_action S 1 a _ }

end FurtherTheory.GraphHQFT

end
