import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The fibres of the slice under a constant diagram

The fibre over a vertex `y` of the slice under the constant diagram of shape `W` at `x` is the
space of maps from `W` to the mapping space from `x` to `y`.

## Main results

* `InfinityCat.MapSpace.family_injective`
* `InfinityCat.KanExtensions.isIso_constFibre`
* `InfinityCat.KanExtensions.isWeakEquivalence_ihom_map`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet Limits
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst whiskerLeft_snd)

namespace InfinityCat

namespace MapSpace

variable {E M : SSet.{u}} {a b : E _⦋0⦌}

/-- A map into a mapping space is determined by its family. -/
theorem family_injective {φ ψ : M ⟶ SSet.mapSpace E a b} (h : family φ = family ψ) : φ = ψ := by
  refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine MonoidalClosed.uncurry_injective ?_
  ext m p
  exact congrArg (fun f => f.app m (p.2, p.1)) h

end MapSpace

namespace KanExtensions

variable {E : SSet.{u}} (W : SSet.{u}) (x y : E _⦋0⦌)

/-- The cylinder of the evaluation at the maps into a mapping space. -/
noncomputable def evalCylinder : (W ⊗ (ihom W).obj (SSet.mapSpace E x y)) ⊗ Δ[1] ⟶ E :=
  MapSpace.family ((ihom.ev W).app (SSet.mapSpace E x y))

/-- The maps into a mapping space, in the slice under a constant diagram. -/
noncomputable def constSliceMap :
    (ihom W).obj (SSet.mapSpace E x y) ⟶ altSlice (SSet.const x : W ⟶ E) :=
  altSlice.lift (evalCylinder W x y) (SSet.const y)
    ((MapSpace.ι₀_family _).trans (comp_const _ _).symm)
    ((MapSpace.ι₁_family _).trans (comp_const _ _).symm)

theorem constSliceMap_forget :
    constSliceMap W x y ≫ altSlice.forget _ = SSet.const y :=
  altSlice.lift_forget' _ _ _ _

/-- The maps into a mapping space, in the fibre of the slice under a constant diagram. -/
noncomputable def constFibre : (ihom W).obj (SSet.mapSpace E x y) ⟶
    pullback (altSlice.forget (SSet.const x : W ⟶ E)) (SSet.const y : Δ[0] ⟶ E) :=
  pullback.lift (constSliceMap W x y) (stdSimplex.isTerminalObj₀.from _)
    (by rw [constSliceMap_forget, comp_const])

/-- The fibre of the slice under a constant diagram is the space of maps into the mapping
space. -/
theorem isIso_constFibre : IsIso (constFibre W x y) := by
  let F := pullback (altSlice.forget (SSet.const x : W ⟶ E)) (SSet.const y : Δ[0] ⟶ E)
  obtain ⟨G, v, h₀, h₁, hGv⟩ := altSlice.exists_lift_eq
    (pullback.fst (altSlice.forget (SSet.const x : W ⟶ E)) (SSet.const y : Δ[0] ⟶ E))
  have hv : v = SSet.const y := by
    have h := congrArg (· ≫ altSlice.forget (SSet.const x : W ⟶ E)) hGv
    simp only [altSlice.lift_forget', pullback.condition, comp_const] at h
    exact h
  subst hv
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq G (h₀.trans (comp_const _ _))
    (h₁.trans (comp_const _ _))
  refine ⟨curry φ, ?_, ?_⟩
  · have hcyl : ((W ◁ constFibre W x y) ▷ Δ[1]) ≫ G = evalCylinder W x y := by
      have h := congrArg (constFibre W x y ≫ ·) hGv
      simp only [constFibre, pullback.lift_fst, altSlice.comp_lift] at h
      exact (altSlice.eq_of_lift_eq h).1
    have hev : (W ◁ constFibre W x y) ≫ φ = (ihom.ev W).app _ :=
      MapSpace.family_injective (by rw [MapSpace.family_comp, hφ, hcyl]; rfl)
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, hev, uncurry_id_eq_ev]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, constFibre, pullback.lift_fst, Category.id_comp]
    refine (altSlice.comp_lift _ _ _ _ _).trans (Eq.trans ?_ hGv)
    congr 1
    rw [evalCylinder, ← MapSpace.family_comp, ← uncurry_eq, uncurry_curry, hφ]

/-- A power of a weak equivalence of Kan complexes is one. -/
theorem isWeakEquivalence_ihom_map {S T : SSet.{u}} [KanComplex S] [KanComplex T] {f : S ⟶ T}
    (hf : Canon.IsWeakEquivalence f) : Canon.IsWeakEquivalence ((ihom W).map f) := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopy_inverse
  have key : ∀ {S' : SSet.{u}} [KanComplex S'] {φ ψ : S' ⟶ S'}, Canon.IsHomotopic φ ψ →
      Canon.IsHomotopic ((ihom W).map φ) ((ihom W).map ψ) := by
    intro S' _ φ ψ h
    have e : ∀ χ : S' ⟶ S', (ihom W).map χ = curry ((ihom.ev W).app S' ≫ χ) := fun χ ↦ by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_eq, ihom.ev_naturality]
    rw [e, e]
    exact (h.precomp _).curry
  refine .of_isHomotopic (g := (ihom W).map g) ?_ ?_
  · rw [← Functor.map_comp, ← (ihom W).map_id]
    exact key h₁
  · rw [← Functor.map_comp, ← (ihom W).map_id]
    exact key h₂

end KanExtensions

end InfinityCat
