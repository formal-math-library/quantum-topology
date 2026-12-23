import Canon.CobordismProgram.Noncompact.Proofs.Oriented.EquivariantComponents

/-!
# Chosen components at one vertex

When every vertex of `P` is connected to a translate of one of them and the chosen components are
carried to one another by the group, an equivariant map out of `P` has all its values in these
components as soon as it has one there.  So with a structure all caps are universal when one is.

## Main definitions

* `CobordismProgram.Oriented.vertexMap a`: the map out of `P` of a vertex of the equivariant maps.

## Main results

* `CobordismProgram.Oriented.valueClasses_eq_preimage`: all values are chosen when one is.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon
open CobordismLow

noncomputable section

namespace CobordismProgram.Oriented

variable {G P Y : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The map of an equivariant map, forgetting that it commutes with the action. -/
def vertexMap (a : (equivariantHom G P Y).toSSet _⦋0⦌) : P ⟶ Y where
  app c := ↾fun p ↦ a.1.app c (c.unop.const ⦋0⦌ 0).op p
  naturality c d θ := by
    ext p
    have hk : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    show a.1.app d (d.unop.const ⦋0⦌ 0).op (P.map θ p) = _
    rw [hk]
    exact ihom_app_map a.1 _ θ p

/-- At vertices this is the value. -/
theorem vertexMap_app (a : (equivariantHom G P Y).toSSet _⦋0⦌) (p : P _⦋0⦌) :
    (vertexMap a).app (op ⦋0⦌) p = (valueAt p).app (op ⦋0⦌) a := by
  have hk : ((op ⦋0⦌).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  show a.1.app _ ((op ⦋0⦌).unop.const ⦋0⦌ 0).op p =
    a.1.app _ (𝟙 _) (P.map ((op ⦋0⦌).unop.const ⦋0⦌ 0).op p)
  rw [hk, Functor.map_id_apply]

/-- **Chosen components at one vertex are chosen components at all.** -/
theorem valueClasses_eq_preimage {W : Set (SSet.π₀ Y)}
    (hW : ∀ (g : G _⦋0⦌) (y : Y _⦋0⦌), SSet.π₀.mk y ∈ W → SSet.π₀.mk (smulApp G Y g y) ∈ W)
    (p₀ : P _⦋0⦌)
    (hP : ∀ p : P _⦋0⦌, ∃ g, SSet.π₀.mk (smulApp G P g p₀) = SSet.π₀.mk p) :
    valueClasses G P W = SSet.mapπ₀ (valueAt (G := G) (P := P) p₀) ⁻¹' W := by
  ext q
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_valueClasses]
  refine ⟨fun h ↦ h p₀, fun h p ↦ ?_⟩
  obtain ⟨g, hg⟩ := hP p
  have he := congrArg (SSet.mapπ₀ (vertexMap a)) hg
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, vertexMap_app a p] at he
  rw [← he]
  refine Eq.subst (motive := fun y ↦ SSet.π₀.mk y ∈ W) ?_ (hW g _ h)
  rw [← vertexMap_app a p₀]
  exact (a.2 (op ⦋0⦌) _ g p₀).symm

end CobordismProgram.Oriented
