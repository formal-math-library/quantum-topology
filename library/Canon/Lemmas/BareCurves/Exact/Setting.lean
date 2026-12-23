/-
Lemmas only: curves for almost complex structures near those of a family.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.GenericPath

/-!
# Families of tame structures with limits of curves

The setting of general position: a Lagrangian threefold, and almost complex structures that depend
on one parameter at most.

## Main definitions

* `BareCurves.IsTamedFamily`: the structures.
* `BareCurves.IsCurveWithin`: curves for structures near them.
* `BareCurves.HasCurveLimits`: such curves have limits.
-/

open AlgebraicTopology Filter Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Set X}

/-- **Curves for structures near `J`**: the map `u` at the parameter `t` in `A` is holomorphic for
the structures `J'`, which are within `ε` of `J t`. -/
structure IsCurveWithin (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J : T → EndoField E X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (m : ℤ) (A : Set T) (ε : ℝ)
    (t : T) (u : BareMap L) (J' : u.carrier → EndoField E X) : Prop where
  mem : t ∈ A
  comp_self : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
  isWithin : ∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))
  isHolomorphic : u.IsHolomorphic J'
  le_eulerCharacteristic : m ≤ eulerCharacteristic u.carrier
  exists_hasClass : ∃ a ∈ 𝒜, HasClass L u.toFun a

/-- **Limits** of curves for structures near `J` exist, and they solve the limit equation. -/
structure HasCurveLimits (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J : T → EndoField E X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (m : ℤ) (A : Set T) (ε : ℝ) :
    Prop where
  isNearlyHolomorphic : ∀ t u J', IsCurveWithin σ J 𝒜 m A ε t u J' →
    IsNearlyHolomorphic (σ t) (J t) u
  eventually_isWithin : ∀ t u J', IsCurveWithin σ J 𝒜 m A ε t u J' → ∀ p,
    ∀ᶠ q : T × X in 𝓝 (t, u.toFun p),
      ∀ B : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
        IsWithin (σ t) (J t) ε q.2 B (J t q.2) →
          IsWithin (σ q.1) (J q.1) (1 / 2) q.2 B (J q.1 q.2) ∧
            ∀ v, (σ q.1).toFun q.2 ![v, J q.1 q.2 v] ≤ 4 * (σ q.1).toFun q.2 ![v, B v]
  exists_tendsto : ∀ {α : Type 1} (l : Ultrafilter α) (s : α → T) (v : α → BareMap L)
    (J' : ∀ k, (v k).carrier → EndoField E X),
    (∀ᶠ k in (l : Filter α), IsCurveWithin σ J 𝒜 m A ε (s k) (v k) (J' k)) →
    ∃ t ∈ A, ∃ (u : BareMap L) (P : Finset u.carrier)
      (l' : Ultrafilter (Σ k, u.carrier → (v k).carrier)), l'.map Sigma.fst = l ∧
        Tendsto (fun q : Σ k, u.carrier → (v k).carrier =>
          (s q.1, (⟨v q.1, q.2⟩ : Σ v : BareMap L, u.carrier → v.carrier))) l'
            (𝓝 t ×ˢ nearly (σ t) (J t) u P) ∧
        m ≤ eulerCharacteristic u.carrier ∧ ∃ a ∈ 𝒜, HasClass L u.toFun a
  eulerCharacteristic_le : ∀ t ∈ A, ∀ (u : BareMap L) (P : Finset u.carrier),
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ J', IsCurveWithin σ J 𝒜 m A ε q.1 q.2.1 J' →
      eulerCharacteristic q.2.1.carrier ≤ eulerCharacteristic u.carrier
  isHolomorphic : ∀ {α : Type 1} (l : Ultrafilter α) (s : α → T) (v : α → BareMap L)
    (J' : ∀ k, (v k).carrier → EndoField E X),
    (∀ᶠ k in (l : Filter α), IsCurveWithin σ J 𝒜 m A ε (s k) (v k) (J' k)) →
    ∀ t ∈ A, ∀ (u : BareMap L) (P : Finset u.carrier) (ψ : ∀ k, u.carrier → (v k).carrier),
    Tendsto (fun k => (s k, (⟨v k, ψ k⟩ : Σ v : BareMap L, u.carrier → v.carrier))) l
      (𝓝 t ×ˢ nearly (σ t) (J t) u P) → ∀ J₁ : u.carrier → EndoField E X,
    (∀ p x, (J₁ p x).comp (J₁ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J₁ q.1 q.2)) →
    (∀ O, IsOpen O → ↑P ⊆ O → ∀ K, IsCompact K → ∀ δ > 0, ∀ᶠ k in (l : Filter α), ∀ p ∉ O,
      let x := (v k).toFun (ψ k p)
      x ∈ K → IsWithin (σ t) (J t) δ x (J' k (ψ k p) x) (J₁ p x)) → u.IsHolomorphic J₁

omit [NormedSpace ℝ T] in
/-- Structures near `J` are tamed along the curves. -/
theorem HasCurveLimits.apply_pos {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {m : ℤ} {A : Set T} {ε : ℝ}
    (h : HasCurveLimits σ J 𝒜 m A ε) {t : T} (ht : (σ t).IsTamed (J t)) {u : BareMap L}
    {J' : u.carrier → EndoField E X} (hu : IsCurveWithin σ J 𝒜 m A ε t u J') (p : u.carrier)
    {B : TangentSpace 𝓘(ℝ, E) (u.toFun p) →L[ℝ] TangentSpace 𝓘(ℝ, E) (u.toFun p)}
    (hB : IsWithin (σ t) (J t) ε (u.toFun p) B (J t (u.toFun p)))
    {v : TangentSpace 𝓘(ℝ, E) (u.toFun p)} (hv : v ≠ 0) :
    0 < (σ t).toFun (u.toFun p) ![v, B v] := by
  linarith [((h.eventually_isWithin t u J' hu p).self_of_nhds B hB).2 v, ht _ v hv]

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]

/-- **A Lagrangian threefold** `i` in a space with structures `J t` that are tamed by forms `σ t`
and depend smoothly on one parameter at most.  The structures `J₀ t`, which a perturbation changes,
are tamed, too, and equal to `J t` on the threefold. -/
structure IsTamedFamily (w : X → V) (σ : T → SymplecticForm 𝓘(ℝ, E) X) (J J₀ : T → EndoField E X)
    (i : M → X) : Prop where
  finrank_le_one : finrank ℝ T ≤ 1
  isSmoothEmbedding : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w
  isSmoothFamily : ∀ t, IsSmoothFamily J t
  isTamed : ∀ t, (σ t).IsTamed (J t)
  isContinuousFamily : IsContinuousFamily σ J
  isLagrangianEmbedding : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i
  isClosed_range : IsClosed (range i)
  exists_isRealVolumeForm : ∀ t, ∃ Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ,
    IsRealVolumeForm (J t) i Ω
  isSmoothFamily' : ∀ t, IsSmoothFamily J₀ t
  isTamed' : ∀ t, (σ t).IsTamed (J₀ t)
  apply_eq : ∀ t m, J₀ t (i m) = J t (i m)

end BareCurves
