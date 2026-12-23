/-
Equivalence of homology cylinders and their classes.
-/
import Canon.HomologyCylinder.Basic

/-!
# Equivalence of homology cylinders

Two homology cylinders over `Σ = Σ_{g,1}` are identified when an orientation preserving
homeomorphism intertwines both pairs of embeddings.

## Main definitions

* `HomologyCylinder.Equivalent`: the equivalence.
* `HomologyCylinder.Classes S`: the set `C_{g,1}` of classes.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- Two homology cylinders are **equivalent** when an orientation preserving homeomorphism
between them intertwines both pairs of embeddings.

See more: garoufalidis-levine-tree-level-invariants p.6
Convention: preserving the orientation means carrying the fundamental class to the fundamental class. -/
def Equivalent (M N : HomologyCylinder S) : Prop :=
  ∃ (h : M.carrier ≃ₜ N.carrier) (hp : ∀ x, h (M.plus x) = N.plus x)
    (hm : ∀ x, h (M.minus x) = N.minus x),
    (relativeHomology.map ℤ (h : C(M.carrier, N.carrier)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) (mapsTo_manifoldBoundary h hp hm) 3).hom M.fundamentalClass =
      N.fundamentalClass

/-- Equivalence is reflexive. -/
theorem Equivalent.refl (M : HomologyCylinder S) : Equivalent M M := by
  refine ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
  exact congrArg (fun F => F.hom M.fundamentalClass)
    (relativeHomology.map_id (X := M.carrier) ℤ (subset_univ (manifoldBoundary 3 M.carrier))
      (mapsTo_univ _ _) (fun _ hx => hx) 3)

/-- Equivalence is transitive. -/
theorem Equivalent.trans {M N P : HomologyCylinder S} (e : Equivalent M N) (e' : Equivalent N P) :
    Equivalent M P := by
  obtain ⟨h, hp, hm, hz⟩ := e
  obtain ⟨h', hp', hm', hz'⟩ := e'
  refine ⟨h.trans h', fun x => by simp [hp, hp'], fun x => by simp [hm, hm'], ?_⟩
  refine (congrArg (fun F => F.hom M.fundamentalClass)
    (relativeHomology.map_comp ℤ (h : C(M.carrier, N.carrier)) (h' : C(N.carrier, P.carrier))
      (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_manifoldBoundary h hp hm) (mapsTo_univ _ _) (mapsTo_manifoldBoundary h' hp' hm')
      3)).trans ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hz, hz']

/-- Equivalence is symmetric. -/
theorem Equivalent.symm {M N : HomologyCylinder S} (e : Equivalent M N) : Equivalent N M := by
  obtain ⟨h, hp, hm, hz⟩ := e
  have hp' : ∀ x, h.symm (N.plus x) = M.plus x := fun x => by rw [← hp, h.symm_apply_apply]
  have hm' : ∀ x, h.symm (N.minus x) = M.minus x := fun x => by rw [← hm, h.symm_apply_apply]
  refine ⟨h.symm, hp', hm', ?_⟩
  rw [← hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp]
  have hh : (h.symm : C(N.carrier, M.carrier)).comp (h : C(M.carrier, N.carrier)) =
      ContinuousMap.id M.carrier := by
    ext x
    exact h.symm_apply_apply x
  simp only [hh]
  exact congrArg (fun F => F.hom M.fundamentalClass)
    (relativeHomology.map_id (X := M.carrier) ℤ (subset_univ (manifoldBoundary 3 M.carrier))
      (mapsTo_univ _ _) (fun _ hx => hx) 3)

/-- Equivalence of homology cylinders, as a setoid. -/
instance setoid (S : Surface.OneBoundary g) : Setoid (HomologyCylinder S) :=
  ⟨Equivalent, ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩⟩

/-- The set `C_{g,1}` of equivalence classes of homology cylinders over `Σ`.

See more: garoufalidis-levine-tree-level-invariants p.6
Convention: the classes alone; the product is given by `HomologyCylinder.IsProduct`. -/
abbrev Classes (S : Surface.OneBoundary g) : Type 1 :=
  Quotient (setoid S)

end HomologyCylinder

end
