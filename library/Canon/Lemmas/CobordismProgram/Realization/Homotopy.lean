import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Topology.Homotopy.Basic

/-!
# Realization of homotopies and of weak equivalences

Simplicial homotopies give homotopies of realizations, as `|Y ⊗ Δ[1]| ≅ |Y| × I`, so the homotopy
classes of maps into a singular simplicial set are the homotopy classes of maps out of the
realization. Hence the realization of a weak equivalence of simplicial sets induces bijections on
homotopy classes of maps into every space, and is a homotopy equivalence.

## Main results

* `homotopic_toTop_map`: homotopic maps have homotopic realizations.
* `mk_homEquiv_eq_iff`: the adjunction on homotopy classes.
* `isHomotopyEquiv_toTop_map`: a weak equivalence realizes to a homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory HigherCat

namespace CobordismProgram.Realization

variable {X Y : SSet.{u}} {T : TopCat.{u}}

/-- Homotopic maps of simplicial sets have homotopic realizations. -/
theorem homotopic_toTop_map {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (SSet.toTop.map f).hom.Homotopic (SSet.toTop.map g).hom := by
  refine ⟨{ toFun := fun q ↦ SSet.toTop.map H.h ((prodInterval X).symm (q.2, q.1))
            continuous_toFun := (SSet.toTop.map H.h).hom.continuous.comp
              ((prodInterval X).symm.continuous.comp continuous_swap)
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_ }⟩
  · dsimp only
    rw [prodInterval_symm_zero]
    exact ConcreteCategory.congr_hom
      ((SSet.toTop.map_comp SSet.ι₀ H.h).symm.trans (congrArg SSet.toTop.map H.h₀)) p
  · dsimp only
    rw [prodInterval_symm_one]
    exact ConcreteCategory.congr_hom
      ((SSet.toTop.map_comp SSet.ι₁ H.h).symm.trans (congrArg SSet.toTop.map H.h₁)) p

/-- Maps out of a realization are homotopic exactly when their adjoints have one homotopy
class. -/
theorem mk_homEquiv_eq_iff (a b : SSet.toTop.obj X ⟶ T) :
    HomotopyClass.mk (sSetTopAdj.homEquiv X T a) = HomotopyClass.mk (sSetTopAdj.homEquiv X T b) ↔
      a.hom.Homotopic b.hom := by
  constructor
  · intro h
    suffices H : ∀ f g : X ⟶ TopCat.toSSet.obj T, HomotopyClass.mk f = HomotopyClass.mk g →
        ((sSetTopAdj.homEquiv X T).symm f).hom.Homotopic
          ((sSetTopAdj.homEquiv X T).symm g).hom by
      simpa only [Equiv.symm_apply_apply] using H _ _ h
    intro f g hfg
    rw [HomotopyClass.mk_eq_mk_iff] at hfg
    induction hfg with
    | rel f g h =>
      obtain ⟨H⟩ := h
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
      exact (ContinuousMap.Homotopic.refl (sSetTopAdj.counit.app T).hom).comp
        (homotopic_toTop_map H)
    | refl f => exact ContinuousMap.Homotopic.refl _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · rintro ⟨H⟩
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact HomotopyClass.mk_eq_of_homotopy
      (homotopyPrecomp _ (TopCat.Homotopy.toSSet (f := a) (g := b) H))

/-- The realization of a weak equivalence of simplicial sets is a homotopy equivalence. -/
theorem isHomotopyEquiv_toTop_map {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    (SSet.toTop.map f).hom.IsHomotopyEquiv := by
  obtain ⟨c, hc⟩ := (hf (TopCat.toSSet.obj (SSet.toTop.obj X))).2
    (HomotopyClass.mk (sSetTopAdj.homEquiv X _ (𝟙 _)))
  obtain ⟨r, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨r, rfl⟩ := (sSetTopAdj.homEquiv Y (SSet.toTop.obj X)).surjective r
  rw [HomotopyClass.precomp_mk, ← Adjunction.homEquiv_naturality_left, mk_homEquiv_eq_iff] at hc
  refine ⟨r.hom, hc, ?_⟩
  have h : (SSet.toTop.map f ≫ r ≫ SSet.toTop.map f).hom.Homotopic (SSet.toTop.map f).hom :=
    (ContinuousMap.Homotopic.refl (SSet.toTop.map f).hom).comp hc
  rw [show SSet.toTop.map f = SSet.toTop.map f ≫ 𝟙 _ from (Category.comp_id _).symm] at h
  refine (mk_homEquiv_eq_iff (r ≫ SSet.toTop.map f) (𝟙 _)).1
    ((hf (TopCat.toSSet.obj (SSet.toTop.obj Y))).1 ?_)
  rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, mk_homEquiv_eq_iff]
  simpa only [Category.assoc, Category.comp_id] using h

end CobordismProgram.Realization
