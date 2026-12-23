/-
Partitions of finite pointed sets give weak equivalences.
-/
import Canon.Lemmas.CircleCore.Fillers.Parts
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Partitions of finite pointed sets

In a symmetric monoidal higher category whose levels are Kan complexes, cells over a finite pointed
set are families of cells over the members of any partition.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_partition`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open Published3 (IsInjectivelyFibrant)

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- **Cells over a finite pointed set are families of cells over its parts**, if the members of the
set are those of the parts. -/
theorem isWeakEquivalence_partition (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) {m : ℕ} {ι : Type} [Finite ι] {k : ι → ℕ}
    (φ : ∀ j, @Quiver.Hom SegalGamma _ m (k j)) {s : ∀ j, Fin (k j) → Fin m}
    (hs : Function.Bijective fun l : Σ j, Fin (k j) => s l.1 l.2)
    (h : ∀ j i, φ j ≫ SegalGamma.segalMorphism (k j) i = SegalGamma.segalMorphism m (s j i))
    (K) : IsWeakEquivalence (Pi.lift fun j => (R.map (φ j)).app K) := by
  let σ := Equiv.ofBijective _ hs
  have (m : ℕ) : SSet.KanComplex ((R.obj m).obj K) := kanComplex_obj hR (m, K)
  have (j : ι) : SSet.KanComplex (∏ᶜ fun _ : Fin (k j) => (R.obj (1 : ℕ)).obj K) :=
    kanComplex_pi _
  let e : (∏ᶜ fun _ : Fin m => (R.obj (1 : ℕ)).obj K) ≅
      ∏ᶜ fun j => ∏ᶜ fun _ : Fin (k j) => (R.obj (1 : ℕ)).obj K :=
    { hom := Pi.lift fun j => Pi.lift fun i => Pi.π _ (s j i)
      inv := Pi.lift fun l => Pi.π (fun j => ∏ᶜ fun _ : Fin (k j) => (R.obj (1 : ℕ)).obj K)
        (σ.symm l).1 ≫ Pi.π _ (σ.symm l).2
      hom_inv_id := by
        refine Pi.hom_ext _ _ fun l => ?_
        simp [show s (σ.symm l).1 (σ.symm l).2 = l from σ.apply_symm_apply l]
      inv_hom_id := by
        refine Pi.hom_ext _ _ fun j => Pi.hom_ext _ _ fun i => ?_
        simp only [Category.assoc, Limits.Pi.lift_π, Category.id_comp]
        exact congrArg (fun l : Σ j, Fin (k j) =>
          Pi.π (fun j => ∏ᶜ fun _ : Fin (k j) => (R.obj (1 : ℕ)).obj K) l.1 ≫ Pi.π _ l.2)
            (σ.symm_apply_apply ⟨j, i⟩) }
  have hq : IsWeakEquivalence (Limits.Pi.map fun j => Pi.lift fun i =>
      (R.map (SegalGamma.segalMorphism (k j) i)).app K) :=
    isWeakEquivalence_pi_map fun j => hR'.2 (k j) K
  refine hq.of_comp_right ?_
  have he : (Pi.lift fun j => (R.map (φ j)).app K) ≫ Limits.Pi.map (fun j => Pi.lift fun i =>
      (R.map (SegalGamma.segalMorphism (k j) i)).app K) =
        (Pi.lift fun i => (R.map (SegalGamma.segalMorphism m i)).app K) ≫ e.hom := by
    refine Pi.hom_ext _ _ fun j => Pi.hom_ext _ _ fun i => ?_
    simp [e, ← h]
  have := e.isIso_hom
  exact he ▸ (hR'.2 m K).comp (isWeakEquivalence_of_isIso e.hom)

end AdditionalLemmas.CircleCore
