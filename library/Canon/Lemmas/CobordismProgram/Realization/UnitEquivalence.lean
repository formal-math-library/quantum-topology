import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut
import Canon.Lemmas.CobordismProgram.LoopHomotopy
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence

/-!
# The singular complex of the realisation

For a Kan complex, homotopy classes of simplicial maps into it are, by simplicial approximation,
those of continuous maps into its realisation; so the unit of realisation and singular complex is a
homotopy equivalence there.  An anodyne extension into a Kan complex realises to a homotopy
equivalence, so the unit is a weak equivalence at every simplicial set.

## Main results

* `CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit`
-/

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram.Realization

/-- Into the singular complex of the realisation of a Kan complex, each homotopy class is that of
exactly one class of maps into the Kan complex. -/
theorem bijective_postcomp_unit (K Z : SSet.{u}) [SSet.KanComplex K] :
    Function.Bijective (HomotopyClass.postcomp Z (sSetTopAdj.unit.app K)) := by
  have key : ∀ h : Z ⟶ K, h ≫ sSetTopAdj.unit.app K =
      sSetTopAdj.homEquiv Z _ (SSet.toTop.map h) := fun h => by
    rw [Adjunction.homEquiv_unit]
    exact sSetTopAdj.unit.naturality h
  constructor
  · intro c c' e
    obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨h', rfl⟩ := HomotopyClass.mk_surjective c'
    rw [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk, key, key, mk_homEquiv_eq_iff] at e
    obtain ⟨H⟩ := e
    have hr : (SSet.toTop.map h).hom.HomotopicRel (SSet.toTop.map h').hom
        (Set.range (SSet.toTop.map (⊥ : Z.Subcomplex).ι)) := by
      refine ⟨{ toHomotopy := H, prop' := fun r x hx => ?_ }⟩
      obtain ⟨a, -⟩ := hx
      obtain ⟨m, y, -, -⟩ := SSet.exists_simplexMap_eq a
      exact y.2.elim
    obtain ⟨L, h₀, h₁, -⟩ := (SSet.homotopicRel_toTop_map_iff (X := K) ⊥ h h').1 hr
    exact HomotopyClass.mk_eq_of_homotopy
      { h := L
        h₀ := h₀
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · intro c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨f, rfl⟩ := (sSetTopAdj.homEquiv Z _).surjective g
    obtain ⟨h, -, hh⟩ := SSet.exists_hom_homotopicRel (X := K) (⊥ : Z.Subcomplex)
      (SSet.Subcomplex.isInitialBot.to K) f.hom fun a => by
        obtain ⟨m, y, -, -⟩ := SSet.exists_simplexMap_eq a
        exact y.2.elim
    refine ⟨HomotopyClass.mk h, ?_⟩
    rw [HomotopyClass.postcomp_mk, key, mk_homEquiv_eq_iff]
    obtain ⟨H⟩ := hh
    exact ⟨H.toHomotopy.symm⟩

/-- At a Kan complex the unit is a homotopy equivalence. -/
theorem isWeakEquivalence_unit_of_kanComplex (K : SSet.{u}) [SSet.KanComplex K] :
    IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  obtain ⟨c, hc⟩ := (bijective_postcomp_unit K _).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  refine isWeakEquivalence_of_homotopyInverse _ g ((bijective_postcomp_unit K K).1 ?_) hc
  have h := HomotopyClass.mk_comp_congr_right (sSetTopAdj.unit.app K) hc
  simpa using h

/-- The singular map of a homotopy equivalence is a weak equivalence. -/
theorem isWeakEquivalence_toSSet_map_of_isHomotopyEquiv {S T : TopCat.{u}} (f : S ⟶ T)
    (hf : f.hom.IsHomotopyEquiv) : IsWeakEquivalence (TopCat.toSSet.map f) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  refine isWeakEquivalence_of_homotopyInverse _ (TopCat.toSSet.map (TopCat.ofHom g)) ?_ ?_
  · rw [← Functor.map_comp, ← TopCat.toSSet.map_id]
    exact mk_toSSet_eq_of_homotopic h₁
  · rw [← Functor.map_comp, ← TopCat.toSSet.map_id]
    exact mk_toSSet_eq_of_homotopic h₂

/-- **The unit of realisation and singular complex is a weak equivalence** at every simplicial
set. -/
theorem isWeakEquivalence_sSetTopAdj_unit (K : SSet.{u}) :
    IsWeakEquivalence (sSetTopAdj.unit.app K) := by
  obtain ⟨Z, i, p, -, hi, hp⟩ := exists_anodyne_fibration (terminal.from K)
  have : SSet.KanComplex Z :=
    (isFibrant_iff Z).2 ((terminalIsTerminal.hom_ext p (terminal.from Z)) ▸ hp)
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_toSSet_map_of_isHomotopyEquiv (SSet.toTop.map i)
      (isHomotopyEquiv_toTop_map (IsWeakEquivalence.of_anodyneExtensions hi))) ?_
  rw [show sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map i) =
    i ≫ sSetTopAdj.unit.app Z from (sSetTopAdj.unit.naturality i).symm]
  exact (IsWeakEquivalence.of_anodyneExtensions hi).comp (isWeakEquivalence_unit_of_kanComplex Z)

end CobordismProgram.Realization
