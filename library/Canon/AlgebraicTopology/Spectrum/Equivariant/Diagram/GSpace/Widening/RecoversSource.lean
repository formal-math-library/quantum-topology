import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.Sanity


universe u
open CategoryTheory Limits HomotopicalAlgebra unitInterval ContAction


namespace GSpaceSanity.SourceRegime

variable {G : Type u} [Group G] [TopologicalSpace G]

def trivialBased (X : Under (TopCat.of PUnit.{u + 1})) : Based G :=
  Under.mk (ObjectProperty.homMk ⟨X.hom, fun _ => rfl⟩ : point G ⟶ trivial G X.right)

theorem forgetAction_trivialBased (X : Under (TopCat.of PUnit.{u + 1})) :
    Nonempty ((Based.Arrows.forgetAction G).obj ⟨trivialBased X⟩ ≅ X) ∧
      ∀ (g : G) (x : X.right), Based.act (trivialBased (G := G) X) g x = x :=
  ⟨⟨Under.isoMk (Iso.refl _) (by ext ⟨⟩; rfl)⟩, fun _ _ => rfl⟩

theorem arrows_iso_trivialBased (Y : Based.Arrows G) :
    Nonempty (Y ≅ (⟨trivialBased ((Based.Arrows.forgetAction G).obj Y)⟩ : Based.Arrows G)) :=
  ⟨{ hom := ⟨ContinuousMap.id _, rfl⟩
     inv := ⟨ContinuousMap.id _, rfl⟩
     hom_inv_id := rfl
     inv_hom_id := rfl }⟩

theorem trivial_off_regime (g : Multiplicative ℤ) (x : Prop) :
    ((trivial (Multiplicative ℤ) (TopCat.of Prop)).obj.ρ g).hom x = x :=
  rfl

theorem collapseCofiber_fixedPoints_of_emptyOffFamily [LocallyCompactSpace G]
    (E : ContAction TopCat.{u} G) (N : Subgroup G)
    (hEF : ∀ K : ClosedSubgroup G, K ∉ ClosedSubgroup.familyNotContaining N →
      IsEmpty {x : E.obj.V // ∀ k ∈ K.toSubgroup, (E.obj.ρ k).hom x = x})
    (H : ClosedSubgroup G) (hH : N ≤ H.toSubgroup) :
    Function.Bijective (fun b : Bool =>
      (⟨Quot.mk _ (Sum.inr b), fun _ _ => rfl⟩ :
        {z : (collapseCofiber G E).right.obj.V // ∀ h ∈ H.toSubgroup, Based.act _ h z = z})) := by
  refine collapseCofiber_fixedPoints_bijective E H.toSubgroup fun x => ?_
  by_contra hx
  exact (hEF H (fun h => h hH)).false
    ⟨x, fun k hk => Classical.byContradiction fun hne => hx ⟨k, hk, hne⟩⟩

end GSpaceSanity.SourceRegime
