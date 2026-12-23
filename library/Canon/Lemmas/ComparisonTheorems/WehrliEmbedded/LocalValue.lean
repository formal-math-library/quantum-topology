/-
Values of decorated cobordisms that respect the local relations.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LiddedCobordism

/-!
# Values that respect the local relations

Any values of the decorated cobordisms between two curves that respect isotopies, the sphere, the dot
and the neck-cutting relation make a local theory.  All of them are combinations of values of one
surface with contractible components.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.IsLocalValue.theory`: the local theory.
* `ComparisonTheorems.WehrliEmbedded.IsLocalValue.exists_lidded`: surfaces with lids span the values.
-/

open Set Metric Function Manifold Filter CategoryTheory BarNatan
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions
open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions.AnnularCobordism

variable {P O₁ O₂ : Set ℂ} {V : Type*} [AddCommGroup V] {v : DecoratedCobordism P O₁ O₂ → V}

/-- The values `v` of the decorated cobordisms between two curves respect isotopies, and in every
ball inside the cylinder the sphere, the dot and the neck-cutting relation. -/
structure IsLocalValue (v : DecoratedCobordism P O₁ O₂ → V) : Prop where
  eq_of_isotopic : ∀ {X Y}, X.Isotopic Y → v X = v Y
  eq_zero : ∀ {e X}, IsBall e → X.LooksLike e sphere ∅ → v X = 0
  eq_of_sphere : ∀ {e X Y p}, IsBall e → X.LooksLike e sphere {p} → Y.LooksLike e ∅ ∅ →
    X.AgreeOff Y e → v X = v Y
  eq_add : ∀ {e X Y Z} {p q : ℂ × ℝ}, IsBall e → 0 < p.2 → q.2 < 0 → X.LooksLike e neck ∅ →
    Y.LooksLike e caps {p} → Z.LooksLike e caps {q} → X.AgreeOff Y e → X.AgreeOff Z e →
      v X = v Y + v Z

/-- **The local theory of decorated cobordisms.**  Its surfaces are the decorated cobordisms between
two curves, and its classes are any values that respect isotopies and the three relations. -/
def IsLocalValue.theory (hv : IsLocalValue v) :
    LocalTheory (interior solidCylinder) (DecoratedCobordism P O₁ O₂) V where
  carrier := DecoratedCobordism.surface
  dots := DecoratedCobordism.dots
  cls := v
  isOpen := isOpen_interior
  ext := DecoratedCobordism.ext
  isClosed W := W.isCobordism.2.2.1.isClosed
  isSurfaceAt W p hp hp' := isSurfaceAt_of_isNeatSurface W.isCobordism.2.2.2.2.1 hp hp'
  finite_dots := DecoratedCobordism.finite_dots
  dots_subset := DecoratedCobordism.dots_subset
  exists_change := DecoratedCobordism.exists_change
  cls_eq_of_isotopy {W W' Θ} hΘ hW hD := by
    refine hv.eq_of_isotopic ⟨Θ, hΘ.1.continuous.continuousOn, fun s _ => ⟨?_,
      fun p hp hp' => hΘ.eq_of_notMem s fun h => ?_⟩, fun p _ => hΘ.2.1 p, hW, hD⟩
    · have hm : ∀ p, Θ s p ∈ solidCylinder ↔ p ∈ solidCylinder := fun p => by
        by_cases hp : p ∈ interior solidCylinder
        · exact iff_of_true (interior_subset (hΘ.mapsTo s hp)) (interior_subset hp)
        · rw [hΘ.eq_of_notMem s hp]
      refine ⟨fun p hp => (hm p).2 hp, (hΘ.bijective s).1.injOn, fun q hq => ?_⟩
      obtain ⟨p, rfl⟩ := (hΘ.bijective s).2 q
      exact ⟨p, (hm p).1 hq, rfl⟩
    · rw [interior_solidCylinder] at h
      rcases hp' with h' | h' | h'
      exacts [(mem_ball_zero_iff.1 h.1).ne h', h.2.1.ne' h', h.2.2.ne h']
  cls_eq_add_of_neck {W W₁ W₂ e p q} he hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    hv.eq_add ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ hp hq ⟨h1, h2⟩
      ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩ ⟨h9, h10⟩
  cls_eq_zero_of_sphere {W e} he h1 h2 :=
    hv.eq_zero ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ ⟨h1, h2⟩
  cls_eq_of_dottedSphere {W W' e p} he h1 h2 h3 h4 h5 h6 :=
    hv.eq_of_sphere ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ ⟨h1, h2⟩
      ⟨h3, h4⟩ ⟨h5, h6⟩

/-- **Decorated cobordisms with contractible components.**  Between two curves there is a surface
whose components are contractible, with a marked part in each component, such that all classes are
combinations of classes of this surface with spheres added, where each marked part carries at most
one dot. -/
theorem IsLocalValue.exists_lidded {P O₁ O₂ : Set ℂ} {V : Type*} [AddCommGroup V]
    {v : DecoratedCobordism P O₁ O₂ → V} (hv : IsLocalValue v) (X₀ : DecoratedCobordism P O₁ O₂)
    {τ : DecoratedCobordism P O₁ O₂ → ℕ → DecoratedCobordism P O₁ O₂}
    (hτ : ∀ (E W : DecoratedCobordism P O₁ O₂) (b : ℂ × ℝ → ℂ × ℝ),
      IsWindow (interior solidCylinder) b → IsCompact (b ⁻¹' hv.theory.carrier W) →
        hv.theory.LooksLike b ∅ ∅ E → hv.theory.AgreeOff b W E →
          hv.theory.cls W ∈ AddSubgroup.closure (range fun n => hv.theory.cls (τ E n))) :
    ∃ (ι : Type) (A : Set (ℂ × ℝ)) (D : ι → Set (ℂ × ℝ)) (x : ι → ℂ × ℝ)
      (E : Set ι → DecoratedCobordism P O₁ O₂), (∀ i, IsPreconnected (D i)) ∧
        (∀ i, D i ⊆ A) ∧ (∀ K ∈ pieces A, ContractibleSpace K ∧ ∃! i, D i ⊆ K) ∧
        (∀ i, x i ∈ D i) ∧ (∀ s, (E s).surface = A) ∧ (∀ s, (E s).dots = x '' s) ∧
        ∀ X, v X ∈ AddSubgroup.closure {w | ∃ s n, v (τ (E s) n) = w} := by
  obtain ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hv.theory.exists_lidded_of_isCobordism (X₀ := X₀) X₀.isCobordism X₀.isVertical hτ
  refine ⟨ι, A, D, x, E, h1, h2, h3, h4, h5, h6, fun X => ?_⟩
  obtain ⟨Y, K, hXY, hK, hKi, hKX⟩ := X.exists_isotopic_eq_off X₀
  rw [hv.eq_of_isotopic hXY]
  exact h7 Y K hK hKi hKX

end ComparisonTheorems.WehrliEmbedded
