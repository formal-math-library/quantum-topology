import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.Sifted.BinaryCoproducts
import Canon.InfinityCat.SiftedCocompletion
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Proofs.CommaSlice
import Canon.Lemmas.InfinityCat.PullbackSliceColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The elements of a presheaf in the sifted cocompletion form a sifted diagram

Let `C` be a quasicategory with finite coproducts and `X` a presheaf which takes finite coproducts
to products. The elements of `X`, over `C`, form the comma object of the opposite of `X` over the
point; so they have finite coproducts, and hence are sifted.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15 (proof).

## Main results

* `InfinityCat.hasColimitsOfShape_comma_const`
* `InfinityCat.isSifted_comma_const`
* `InfinityCat.isSifted_elements_op`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open InfinityCat.DiscreteDiagram (sset)

namespace InfinityCat

/-- A map which preserves finite coproducts preserves colimits of finite discrete shapes. -/
theorem PreservesFiniteCoproducts.preservesColimitsOfShape {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {F : C ⟶ D} (hF : PreservesFiniteCoproducts F) (K : SSet.{u}) [K.Finite]
    [K.HasDimensionLT 1] : PreservesColimitsOfShape K F := by
  intro h x hh
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh ⊢
  exact (mapsToColimit_iff_isColimitCocone F c).1 (hF K _ c hh.sset)

/-- A quasicategory with finite coproducts has the colimits of finite discrete shapes. -/
theorem HasFiniteCoproducts.hasColimitsOfShape {C : SSet.{u}} [Quasicategory C]
    (hC : HasFiniteCoproducts C) (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] :
    HasColimitsOfShape K C := fun p ↦ by
  obtain ⟨c, hc⟩ := hC K p
  exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩

/-- The comma object over a vertex of a map which preserves finite coproducts has the colimits of
finite discrete shapes. -/
theorem hasColimitsOfShape_comma_const {D Y : SSet.{u}} [Quasicategory D] [Quasicategory Y]
    (hD : HasFiniteCoproducts D) {G : D ⟶ Y} (hG : PreservesFiniteCoproducts G) (x : Y _⦋0⦌)
    (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] :
    HasColimitsOfShape K (comma G (SSet.const (X := (Δ[0] : SSet.{u})) x)) := by
  obtain ⟨b, hb⟩ := exists_isPullback_comma_altSliceOver G x
  exact hasColimitsOfShape_of_isPullback hb (hD.hasColimitsOfShape K)
    (hG.preservesColimitsOfShape K)

/-- A discrete simplicial set on a finite type is finite of dimension less than one. -/
theorem finite_sset (S : Type u) [_root_.Finite S] :
    (sset S).Finite ∧ (sset S).HasDimensionLT 1 := by
  refine ⟨LeftExactCone.finite_discrete S, ⟨fun n hn ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩⟩
  have : Epi ((⦋n⦌ : SimplexCategory).const ⦋0⦌ 0) := by
    rw [SimplexCategory.epi_iff_surjective]
    exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  rw [mem_degenerate_iff]
  exact ⟨0, hn, (⦋n⦌ : SimplexCategory).const ⦋0⦌ 0, inferInstance, x, rfl⟩

/-- The comma object over a vertex of a map which preserves finite coproducts, out of a
quasicategory with finite coproducts, is sifted. -/
theorem isSifted_comma_const {D Y : SSet.{u}} [Quasicategory D] [Quasicategory Y]
    (hD : HasFiniteCoproducts D) {G : D ⟶ Y} (hG : PreservesFiniteCoproducts G) (x : Y _⦋0⦌) :
    IsSifted (comma G (SSet.const (X := (Δ[0] : SSet.{u})) x)) := by
  have := quasicategory_comma_const G x
  obtain ⟨_, _⟩ := finite_sset (PEmpty.{u + 1})
  obtain ⟨_, _⟩ := finite_sset (ULift.{u} Bool)
  obtain ⟨-, e, -, -⟩ := hasColimitsOfShape_comma_const hD hG x (sset PEmpty.{u + 1})
    (DiscreteDiagram.hom PEmpty.elim)
  exact isSifted_of_hasColimitsOfShape_pair ⟨e⟩ (hasColimitsOfShape_comma_const hD hG x _)

/-- For a quasicategory with finite coproducts, the opposite of the elements of a presheaf of the
sifted cocompletion is sifted. -/
theorem isSifted_elements_op {C : SSet.{w + 1}} [Quasicategory C] (hC : HasFiniteCoproducts C)
    {X : (presheaves.{w} C) _⦋0⦌} (hX : X ∈ (siftedCocompletion C).obj (Opposite.op ⦋0⦌)) :
    IsSifted (presheaves.elements X).op := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  have hF : PreservesFiniteCoproducts (opFunctor.map (homOfVertex X)) := by
    exact (vertex_mem_fullSubcomplex_iff (P := {F | PreservesFiniteCoproducts
      (opFunctor.map (homOfVertex F))}) X).1 hX
  obtain ⟨e⟩ := nonempty_comma_const_op_iso kanComplexNerve.point.{w} (homOfVertex X)
  have hC' : HasFiniteCoproducts C.op.op := by rwa [LeftExactCone.op_op]
  exact IsSifted.of_iso e.symm (isSifted_comma_const hC' hF _)

end InfinityCat
