import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.ExternalProduct
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.SectionExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs

/-!
# The unit of a lax factorization category

The units of the infinity-categories of a lax factorization category are a factorization algebra:
a section of its total infinity-category with coCartesian edges only.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.isCoCartesianEdge_of_members`: coCartesian edges are tested
  on the members.
* `ComplementaryLemmas.LaxFactorizationCategory.extends_bot`: sections with coCartesian edges extend from
  nothing, so that they are unique up to equivalence.
* `ComplementaryLemmas.exists_coCartesianSection`: the unit.
-/

universe w u

open CategoryTheory SSet Simplicial CartesianMonoidalCategory InfinityCat
open CategoryTheory.Limits

namespace ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}}

/-- The family without members is initial. -/
def PointFamily.isInitialNil : IsInitial (PointFamily.nil P) :=
  IsInitial.ofUniqueHom
    (fun _ =>
      { map := Fin.elim0
        subset {i _} := Fin.elim0 i
        disjoint {i _ _} := Fin.elim0 i })
    fun _ _ => PointFamily.Hom.ext (funext fun i => Fin.elim0 i)

/-- An edge over a morphism to a family is coCartesian if its composites with the projections to the
members are. -/
theorem LaxFactorizationCategory.isCoCartesianEdge_of_members {C : LaxFactorizationCategory P V}
    {a b : C.total _⦋0⦌} (e : Edge a b) {S : PointFamily P} (hb : C.proj.app _ b = S.pt)
    (h : ∀ i, ∃ (c : C.total _⦋0⦌) (g : Edge b c) (f : Edge a c), IsCoCartesianEdge C.proj g.edge ∧
      C.proj.app _ g.edge = (PointFamily.edge (S.member i)).edge ∧
        Nonempty (Edge.CompStruct e g f) ∧ IsCoCartesianEdge C.proj f.edge) :
    IsCoCartesianEdge C.proj e.edge := by
  have hC := C.isCoCartesianFibration_proj
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hC
    (PointFamily.edge (S.member i))
  have key : ∀ {s : (nerve (PointFamily P)) _⦋0⦌}, C.proj.app _ b = s →
      ∀ {t : Fin S.card → (nerve (PointFamily P)) _⦋0⦌} {φ : ∀ i, Edge s (t i)}
        {F : ∀ i, (fibre C.proj s : SSet.{u}) ⟶ fibre C.proj (t i)},
      (∀ i, IsAssociatedFunctor C.proj (φ i) (F i)) → IsEquivalence (Pi.lift F) →
      (∀ i, (φ i).edge = (PointFamily.edge (S.member i)).edge) →
      IsCoCartesianEdge C.proj e.edge := by
    rintro s rfl t φ F hF hE hφ
    refine IsCoCartesianEdge.of_pi_lift hC e hF hE fun i => ?_
    obtain ⟨c, g, f, hg, hgq, hc, hf⟩ := h i
    exact ⟨c, g, f, hg, hgq.trans (hφ i).symm, hc, hf⟩
  exact key hb hF (C.isEquivalence_members S hF) fun _ => rfl

variable (C : LaxFactorizationCategory P V)

/-- Sections of a lax factorization category with coCartesian edges extend from nothing. -/
theorem LaxFactorizationCategory.extends_bot : MarkedPair.Extends C.proj (𝟙 _) ⊥ ⊤ := by
  refine extends_bot_initialObject C.isCoCartesianFibration_proj PointFamily.isInitialNil _
    ((C.isEquivalence_members (PointFamily.nil P) (F := fun i => Fin.elim0 i)
      fun i => Fin.elim0 i).trivialFibrations_toUnit ?_)
  exact fun A B i _ => ⟨fun sq => ⟨⟨⟨Pi.lift fun i => Fin.elim0 i,
    Pi.hom_ext _ _ fun i => Fin.elim0 i, toUnit_unique _ _⟩⟩⟩⟩

/-- **The unit algebra**: the units of `C_S`, as a section with coCartesian edges only. -/
theorem exists_coCartesianSection : ∃ s : nerve (PointFamily P) ⟶ C.total, s ≫ C.proj = 𝟙 _ ∧
    ∀ e, IsCoCartesianEdge C.proj (s.app _ e) :=
  exists_section_of_extends C.extends_bot

end ComplementaryLemmas
