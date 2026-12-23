/-
Lemmas only: perturbations that depend on bare maps through labels, exactly at their solutions.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Exact families of perturbations

The almost complex structures of a perturbation are moved by finitely many templates, whose
coefficients are labels.  If the labels are constant on the sheets of the solutions, the solutions
near a given one are curves for a smooth family of structures with finitely many parameters.

## Main definitions

* `BareCurves.IsMapOpen`: open sets of maps.
* `BareCurves.Family.IsChange`: changes of a family of perturbations.
* `BareCurves.Family.IsGivenBy`: the family is given by labels.
* `BareCurves.Family.IsExact`: the labels are constant on the sheets of the solutions.
* `BareCurves.IsTransverseAt`: transverse solutions.
* `BareCurves.IsTransverseWith`: solutions that are transverse with given templates.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Templates `R j` with support in the open sets `W j`, the **windows**, and in `O`. -/
structure IsWindowed (L O : Set X) {N : ℕ} (R : Fin N → EndoField E X) (W : Fin N → Set X) :
    Prop where
  isTemplate : IsTemplate L R
  isOpen : ∀ j, IsOpen (W j)
  exists_support : ∀ j, ∃ C, IsCompact C ∧ C ⊆ W j ∩ O ∧ ∀ x ∉ C, R j x = 0

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {L : Set X}

variable (σ J) in
/-- The set `G` of maps is **open** in the nearly holomorphic maps of one Euler characteristic. -/
def IsMapOpen (G : Set (T × BareMap L)) : Prop :=
  ∀ q ∈ G, ∀ P, ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P,
    eulerCharacteristic q.2.carrier ≤ eulerCharacteristic q'.2.1.carrier → (q'.1, q'.2.1) ∈ G

namespace Family

variable (Λ Λ' : Family σ J J₀ L)
  (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (A : Set T)

/-- The family `Λ'` with the labels `D'` is **a change** of the family `Λ` with the labels `D`, in
`O`, where `ρ` is larger than `1`.  For the parameters in `A` the branches and the fields of the
labels change by at most `ε`.  Each branch of `Λ` gives the same number of branches of `Λ'`. -/
def IsChange (O : Set X) (ρ : T → BareMap L → ℝ) (ε : ℝ) {N N' : ℕ} (R : Fin N → EndoField E X)
    (D : Labels σ J L Λ.number (Fin N → ℝ)) (R' : Fin N' → EndoField E X)
    (D' : Labels σ J L Λ'.number (Fin N' → ℝ)) : Prop :=
  ∃ (m : ℕ) (e : Fin Λ'.number ≃ Fin Λ.number × Fin m), ∀ t u k p x,
    (ρ t u ≤ 1 ∨ x ∉ O → Λ'.branch t u k p x = Λ.branch t u (e k).1 p x) ∧ (t ∈ A →
      IsWithin (σ t) (J t) ε x (Λ'.branch t u k p x) (Λ.branch t u (e k).1 p x) ∧
        IsWithin (σ t) (J t) ε x (∑ j, D'.label t u k p j • R' j x)
          (∑ j, D.label t u (e k).1 p j • R j x))

/-- The family is **given by** the labels `D` where `ρ` is positive: there its branches are the
structures `J₀`, moved by the templates `R`. -/
structure IsGivenBy (O : Set X) (ρ : T → BareMap L → ℝ) {N : ℕ} (R : Fin N → EndoField E X)
    (W : Fin N → Set X) (D : Labels σ J L Λ.number (Fin N → ℝ)) : Prop where
  isWindowed : IsWindowed L O R W
  exists_isUnit : ∃ r > 0, ∀ t u k p c, ‖c - D.label t u k p‖ ≤ r →
    ‖c‖ ≤ r⁻¹ ∧ ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)
  branch_eq : ∀ t u, 0 < ρ t u → ∀ k p, Λ.branch t u k p = movedField R (J₀ t) (D.label t u k p)

/-- The family is **exact** where `ρ` is positive: there it is given by the labels `D`, the
solutions have the Euler characteristic `n`, and near them the labels are locally constant over the
windows. -/
structure IsExact (O : Set X) (ρ : T → BareMap L → ℝ) {N : ℕ} (R : Fin N → EndoField E X)
    (W : Fin N → Set X) (D : Labels σ J L Λ.number (Fin N → ℝ)) : Prop
    extends Λ.IsGivenBy O ρ R W D where
  eulerCharacteristic_eq : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 n t, 0 < ρ t u →
    eulerCharacteristic u.carrier = n
  exists_isMapOpen : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 n t, 0 < ρ t u →
    ∃ G, IsMapOpen σ J G ∧ (t, u) ∈ G ∧ ∀ q ∈ G, ∀ k j p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j

end Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The solution `u` at the parameter `t` is **transverse** in `C`.  Near it the branches that it
solves are almost complex structures `J' k (s - t, κ s v)` of `X`, where `κ` is a continuous
function of maps, and they depend on it in a closed part of `O` only.  The solutions near `u` are
those members `v z` of a chart for which `y z` is `κ (v z)`.  Along the curves in `C` the difference
has a surjective derivative at `u`, and the velocities in its kernel have the property `G`. -/
def IsTransverseAt (Λ : Family σ J J₀ (range i)) {N : ℕ}
    (D : Labels σ J (range i) Λ.number (Fin N → ℝ)) (O : Set X) (t : T)
    (u : BareMap (range i)) (C : Set (BareMap (range i))) (G : (u.carrier → E) → Prop) : Prop :=
  ∃ (m : ℕ) (J' : Fin Λ.number → T × (Fin m → ℝ) → EndoField E X)
    (κ : T → BareMap (range i) → Fin m → ℝ), IsMapContinuous σ J (range i) κ ∧ κ t u = 0 ∧
    ∀ k, u.IsHolomorphic (Λ.branch t u k) →
      (∀ P, ∀ᶠ x in D.near t u k P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
          ∀ p, Λ.branch x.1.1 x.1.2.1 x.2 p (x.1.2.1.toFun p) =
            J' k (x.1.1 - t, κ x.1.1 x.1.2.1) (x.1.2.1.toFun p)) ∧
      (∃ K, IsClosed K ∧ Disjoint K (range i) ∧ K ⊆ O ∧
        ∀ᶠ e in 𝓝 0, ∀ x ∉ K, J' k e x = J₀ (t + e.1) x) ∧
      ∃ (d : ℕ) (r : ℝ) (y : (Fin d → ℝ) → T × (Fin m → ℝ)) (v : (Fin d → ℝ) → BareMap (range i))
        (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier),
        IsChart i u (fun e _ => J' k e) r y v θ ∧
          (Nonempty u.carrier → ∃ a p, familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∉
            range (curveDeriv (E := E) u.toFun p)) ∧
          ∃ B : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ), Surjective B ∧
            HasFDerivWithinAt (fun z => (y z).2 - κ (t + (y z).1) (v z)) B {z | v z ∈ C} 0 ∧
            ∀ a ≠ 0, B a = 0 → G (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a)

/-- The solution `u` at the parameter `t` is **transverse in `C` with templates** `R' k` for the
branch `k` that it solves: near `u` the fields of the labels are those of these templates, with
coefficients `κ` that are continuous functions of maps.  The velocities of the curves near `u` have
all directions at some point.  Compare `IsTransverseAt`. -/
def IsTransverseWith (Λ : Family σ J J₀ (range i)) {N : ℕ} (R : Fin N → EndoField E X)
    (D : Labels σ J (range i) Λ.number (Fin N → ℝ)) (O : Set X) (t : T)
    (u : BareMap (range i)) (C : Set (BareMap (range i))) (G : (u.carrier → E) → Prop) : Prop :=
  ∃ (m : ℕ) (R' : Fin Λ.number → Fin m → EndoField E X)
    (κ : T → BareMap (range i) → Fin m → ℝ), IsMapContinuous σ J (range i) κ ∧
    ∀ k, u.IsHolomorphic (Λ.branch t u k) → (∃ W, IsWindowed (range i) O (R' k) W) ∧
      (∀ P, ∀ᶠ x in D.near t u k P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier → ∀ p,
          ∑ j, D.label x.1.1 x.1.2.1 x.2 p j • R j (x.1.2.1.toFun p) =
            ∑ j, κ x.1.1 x.1.2.1 j • R' k j (x.1.2.1.toFun p)) ∧
      ∃ (d : ℕ) (r : ℝ) (y : (Fin d → ℝ) → T × (Fin m → ℝ)) (v : (Fin d → ℝ) → BareMap (range i))
        (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier),
        IsChart i u (fun e _ => movedField (R' k) (J₀ (t + e.1)) (κ t u + e.2)) r y v θ ∧
          (Nonempty u.carrier → ∃ p ∈ (𝓡∂ 2).interior u.carrier, ∀ x : E, ∃ a,
            x - familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∈
              range (curveDeriv (E := E) u.toFun p)) ∧
          ∃ B : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ), Surjective B ∧
            HasFDerivWithinAt (fun z => κ t u + (y z).2 - κ (t + (y z).1) (v z)) B {z | v z ∈ C} 0 ∧
            ∀ a ≠ 0, B a = 0 → G (familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a)

end BareCurves
