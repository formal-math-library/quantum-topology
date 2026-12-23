import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.Topology.CompactOpen

/-!
# Suspension spectra and the sphere spectrum

For a pointed space `Z` the suspension spectrum `Σ^∞ Z` has `n`-th space `S^n ∧ Z`, where the
sphere `S^n` is the cube `I^n` with its boundary collapsed to the base point, and structure maps
the identifications `S¹ ∧ (S^n ∧ Z) = S^(n+1) ∧ Z`.  The sphere spectrum is the suspension spectrum
of the two-point space `S⁰`.

## Main definitions

* `SequentialSpectrum.SmashSphere n Z z₀`: the pointed space `S^n ∧ Z`, a quotient of `I^n × Z`.
* `SequentialSpectrum.suspensionSpectrum Z z₀`: the suspension spectrum `Σ^∞ Z`.
* `SequentialSpectrum.suspensionSpectrumMap`: the map of suspension spectra of a based map.
* `SequentialSpectrum.sphereSpectrum`: the sphere spectrum `S = Σ^∞ S⁰`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

section SmashSphere

variable (n : ℕ) (Z : Type u) [TopologicalSpace Z] (z₀ : Z)

/-- The points of `I^n × Z` that are collapsed to the base point of `S^n ∧ Z`: those whose cube
coordinate lies on the boundary of the cube, and those whose `Z`-coordinate is the base point. -/
def smashSphereCollapsed : Set ((Fin n → I) × Z) :=
  {p | p.1 ∈ Cube.boundary (Fin n) ∨ p.2 = z₀}

/-- The equivalence relation on `I^n × Z` that identifies the collapsed points with each other
and identifies nothing else. -/
def smashSphereSetoid : Setoid ((Fin n → I) × Z) where
  r p q := p = q ∨ (p ∈ smashSphereCollapsed n Z z₀ ∧ q ∈ smashSphereCollapsed n Z z₀)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) fun e => Or.inr ⟨e.2, e.1⟩,
    fun h₁ h₂ => h₁.elim (fun e => e ▸ h₂) fun e₁ =>
      h₂.elim (fun e => e ▸ Or.inr e₁) fun e₂ => Or.inr ⟨e₁.1, e₂.2⟩⟩

/-- The space `S^n ∧ Z`, the smash product of the `n`-sphere `I^n / ∂I^n` with the pointed space
`(Z, z₀)`: the quotient of `I^n × Z` in which `∂I^n × Z ∪ I^n × {z₀}` is collapsed to one point.
For `n = 0` it is `Z` itself. -/
def SmashSphere : Type u := Quotient (smashSphereSetoid n Z z₀)

instance : TopologicalSpace (SmashSphere n Z z₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (smashSphereSetoid n Z z₀)))

variable {n Z z₀}

/-- The class `[u, z]` in `S^n ∧ Z` of a point `u` of the cube and a point `z` of `Z`. -/
def SmashSphere.mk (u : Fin n → I) (z : Z) : SmashSphere n Z z₀ :=
  Quotient.mk (smashSphereSetoid n Z z₀) (u, z)

variable (n Z z₀)

/-- The base point of `S^n ∧ Z`: the class of the collapsed points. -/
def SmashSphere.base : SmashSphere n Z z₀ := SmashSphere.mk (fun _ => 0) z₀

/-- The identification `S¹ ∧ (S^n ∧ Z) → S^(n+1) ∧ Z` on `[0, 1] × (S^n ∧ Z)`:
`(t, [u, z]) ↦ [(t, u), z]`, the new coordinate being put first. -/
def SmashSphere.suspend : C(I × SmashSphere n Z z₀, SmashSphere (n + 1) Z z₀) where
  toFun p := Quotient.liftOn p.2
    (fun q => (SmashSphere.mk (Fin.cons p.1 q.1) q.2 : SmashSphere (n + 1) Z z₀))
    (by
      rintro ⟨u, z⟩ ⟨u', z'⟩ (h | ⟨h, h'⟩)
      · rw [h]
      · refine Quotient.sound (Or.inr ⟨?_, ?_⟩)
        · rcases h with ⟨i, hi⟩ | hz
          · exact Or.inl ⟨i.succ, by simpa using hi⟩
          · exact Or.inr hz
        · rcases h' with ⟨i, hi⟩ | hz
          · exact Or.inl ⟨i.succ, by simpa using hi⟩
          · exact Or.inr hz)
  continuous_toFun := by
    refine (isQuotientMap_quotient_mk' (s := smashSphereSetoid n Z z₀)).continuous_lift_prod_right
      (g := fun p : I × SmashSphere n Z z₀ => Quotient.liftOn p.2
        (fun q => (SmashSphere.mk (Fin.cons p.1 q.1) q.2 : SmashSphere (n + 1) Z z₀)) _) ?_
    have h : Continuous fun p : I × ((Fin n → I) × Z) =>
        ((Fin.cons p.1 p.2.1 : Fin (n + 1) → I), p.2.2) :=
      (Continuous.finCons (A := fun _ => I) (f := fun p : I × ((Fin n → I) × Z) => p.1)
        (g := fun p : I × ((Fin n → I) × Z) => p.2.1) continuous_fst
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
    exact continuous_quotient_mk'.comp h

end SmashSphere

section SuspensionSpectrum

variable (Z : Type u) [TopologicalSpace Z] (z₀ : Z)

/-- The suspension spectrum `Σ^∞ Z` of a pointed space `(Z, z₀)`: its `n`-th space is
`S^n ∧ Z`, and its structure maps are the identifications `S¹ ∧ (S^n ∧ Z) = S^(n+1) ∧ Z`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
Convention: the sphere `S^n` is the unit cube `I^n`, the `n`-th power of the closed unit interval `I`, with its boundary collapsed, so that `S^n ∧ Z` is one quotient of `I^n × Z`, and the circle coordinate of a structure map becomes the first cube coordinate. -/
def suspensionSpectrum : SequentialSpectrum.{u} where
  space n := SmashSphere n Z z₀
  base n := SmashSphere.base n Z z₀
  structMap n := SmashSphere.suspend n Z z₀
  structMap_zero n x := by
    induction x using Quotient.inductionOn with
    | _ q => exact Quotient.sound (Or.inr ⟨Or.inl ⟨0, Or.inl rfl⟩, Or.inr rfl⟩)
  structMap_one n x := by
    induction x using Quotient.inductionOn with
    | _ q => exact Quotient.sound (Or.inr ⟨Or.inl ⟨0, Or.inr rfl⟩, Or.inr rfl⟩)
  structMap_base n t := Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)

variable {Z z₀} {W : Type u} [TopologicalSpace W] {w₀ : W}

/-- The map of suspension spectra `Σ^∞ Z → Σ^∞ W` of a based map `g : Z → W`:
`[u, z] ↦ [u, g z]` on every space. -/
def suspensionSpectrumMap (g : C(Z, W)) (hg : g z₀ = w₀) :
    suspensionSpectrum Z z₀ ⟶ suspensionSpectrum W w₀ where
  app n :=
    { toFun := Quotient.map' (fun q : (Fin n → I) × Z => (q.1, g q.2)) (by
        rintro ⟨u, z⟩ ⟨u', z'⟩ (h | ⟨h, h'⟩)
        · exact Or.inl (by rw [h])
        · refine Or.inr ⟨?_, ?_⟩
          · rcases h with hu | hz
            · exact Or.inl hu
            · exact Or.inr ((congrArg g hz).trans hg)
          · rcases h' with hu | hz
            · exact Or.inl hu
            · exact Or.inr ((congrArg g hz).trans hg))
      continuous_toFun := Continuous.quotient_map' (continuous_fst.prodMk
        (g.continuous.comp continuous_snd)) _ }
  app_base n := Quotient.sound (Or.inr ⟨Or.inr hg, Or.inr rfl⟩)
  app_structMap n t x := by
    induction x using Quotient.inductionOn with
    | _ q => rfl

end SuspensionSpectrum

/-- The sphere spectrum `S = Σ^∞ S⁰`, the suspension spectrum of the two-point space `S⁰` with
base point `false`; its `n`-th space is the sphere `S^n ∧ S⁰ = S^n`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
Convention: only the sphere spectrum of degree zero is defined, the suspension spectrum of the two-point space; the spheres of other degrees are its suspensions and desuspensions. -/
def sphereSpectrum : SequentialSpectrum.{u} := suspensionSpectrum (ULift.{u} Bool) ⟨false⟩

end SequentialSpectrum
