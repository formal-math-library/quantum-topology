/-
Lemmas only: exact families of perturbations whose labels have finitely many values.
-/
import Canon.Lemmas.BareCurves.ChartVelocities
import Canon.Lemmas.BareCurves.Exact.Basic

/-!
# Simple families of perturbations

An exact family of perturbations is simple if its labels are products of functions of maps, the
coefficients, and of labels with finitely many values.  Then the solutions near a given one are
curves for a smooth family of structures, whose parameters are the coefficients.

## Main definitions

* `BareCurves.nearLevel`: the maps near a given one of the same Euler characteristic.
* `BareCurves.Labels.IsDiscreteAt`: labels with finitely many values.
* `BareCurves.Family.IsSimple`: simple families.
* `BareCurves.movedSheets`: the structures near a solution.
* `BareCurves.SolutionChart`: charts of solutions.
* `BareCurves.IsFreeFor`: solutions that move freely at their defects.
* `BareCurves.Family.IsRich`: families with enough templates.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X} {N n : ℕ}

variable (σ J L) in
/-- **The topology of maps** of one Euler characteristic. -/
abbrev levelTopology : TopologicalSpace (T × BareMap L) where
  IsOpen := IsMapOpen σ J
  isOpen_univ _ _ _ := .of_forall fun _ _ => trivial
  isOpen_inter _ _ h h' q hq P := by
    filter_upwards [h q hq.1 P, h' q hq.2 P] with q' h1 h2 hχ using ⟨h1 hχ, h2 hχ⟩
  isOpen_sUnion _ h q := fun ⟨U, hU, hq⟩ P => (h U hU q hq P).mono fun _ h' hχ => ⟨U, hU, h' hχ⟩

variable (σ J) in
/-- The maps **near** `u` with at least the Euler characteristic of `u`. -/
def nearLevel (t : T) (u : BareMap L) : Filter (T × BareMap L) :=
  @nhds _ (levelTopology σ J L) (t, u)

/-- The label `j` is **discrete** at `u`: over the window the maps near `u` have finitely many
labels. -/
def Labels.IsDiscreteAt (a : Labels σ J L n (Fin N → ℝ)) (W : Fin N → Set X) (t : T)
    (u : BareMap L) (j : Fin N) : Prop :=
  ∃ F : Set ℝ, F.Finite ∧ ∀ᶠ q in nearLevel σ J t u, ∀ k p, q.2.toFun p ∈ W j →
    a.label q.1 q.2 k p j ∈ F

/-- **Simple families**: the labels are products of functions `κ` of maps and of labels `a`, which
are discrete near the solutions where `ρ` is at least `c`, unless they have the coefficient zero. -/
structure Family.IsSimple (Λ : Family σ J J₀ L)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (m : ℤ) (A : Set T)
    (O : Set X) (ρ : T → BareMap L → ℝ) (c : ℝ) (R : Fin N → EndoField E X) (W : Fin N → Set X)
    (D a : Labels σ J L Λ.number (Fin N → ℝ)) (κ : T → BareMap L → Fin N → ℝ) : Prop
    extends Λ.IsExact 𝒜 m A O ρ R W D where
  label_eq : ∀ t u k p, D.label t u k p = κ t u * a.label t u k p
  exists_bound : ∃ C, ∀ t u k p, ‖a.label t u k p‖ ≤ C
  isMapContinuous : IsMapContinuous σ J L κ
  nonneg : ∀ t u, 0 ≤ κ t u
  isDiscreteAt : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ j,
    (∀ᶠ q in nearLevel σ J t u, κ q.1 q.2 j = 0) ∨ a.IsDiscreteAt W t u j

/-- **The structures near a solution**: at the time `t + c.1` the templates have the coefficients
`e + f c.2`, each times its label `α`. -/
def movedSheets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Type}
    (R : Fin N → EndoField E X) (J₀ : T → EndoField E X) (t : T) (e : Fin N → ℝ)
    (f : P →L[ℝ] Fin N → ℝ) (α : S → Fin N → ℝ) (c : T × P) (p : S) : EndoField E X :=
  movedField R (J₀ (t + c.1)) ((e + f c.2) * α p)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable (E) in
/-- The points at which a curve without the first `k` defects has to move freely: those of the
defects number `k`, or in the end of the nodes. -/
def tests {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] (i : M → X)
    (k : ℕ) (u : S → X) : Set (Set S) :=
  if k < 6 then defects (E := E) i u k else {nodes i u}

/-- Coordinates that are continued by zero. -/
def extendBy {m : ℕ} (β : Fin m ↪ Fin N) : (Fin m → ℝ) →L[ℝ] Fin N → ℝ :=
  (Function.ExtendByZero.linearMap ℝ β).toContinuousLinearMap

theorem extendBy_apply {m : ℕ} (β : Fin m ↪ Fin N) (c : Fin m → ℝ) (b : Fin m) :
    extendBy β c (β b) = c b :=
  β.injective.extend_apply c (0 : Fin N → ℝ) b

theorem extendBy_apply_eq_zero {m : ℕ} {β : Fin m ↪ Fin N} (c : Fin m → ℝ) {j : Fin N}
    (hj : j ∉ range β) : extendBy β c j = 0 :=
  Function.extend_apply' c (0 : Fin N → ℝ) j hj

/-- **Charts of solutions.**  The curves near `u` solve the equation at the time `t + (y z).1` with
the coefficients `e + (y z).2`; only those with the numbers `β` change.  They have no defects before
the number `k`, and move freely where they may have it. -/
structure SolutionChart (i : M → X) (R : Fin N → EndoField E X) (J₀ : T → EndoField E X)
    (a : Labels σ J (range i) n (Fin N → ℝ)) (k : ℕ) where
  /-- The parameter. -/
  t : T
  /-- The curve. -/
  u : BareMap (range i)
  /-- The branch. -/
  l : Fin n
  /-- The coefficients. -/
  e : Fin N → ℝ
  /-- The number of coefficients that change. -/
  m : ℕ
  /-- The numbers of these coefficients, in their order. -/
  β : Fin m ↪ Fin N
  strictMono : StrictMono β
  /-- The dimension. -/
  d : ℕ
  /-- The radius. -/
  r : ℝ
  /-- The parameters. -/
  y : (Fin d → ℝ) → T × (Fin m → ℝ)
  /-- The curves. -/
  v : (Fin d → ℝ) → BareMap (range i)
  /-- Their parametrisations. -/
  θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier
  isChart : IsChart i u (movedSheets R J₀ t e (extendBy β) (a.label t u l)) r y v θ
  eq_finrank : d = finrank ℝ T + m
  isMapFamily : IsMapFamily (fun z => J₀ (t + (y z).1)) i (ball 0 r) fun z p => (v z).toFun (θ z p)
  defects_eq_empty : ∀ z ∈ ball 0 r, ∀ j < k,
    defects (E := E) i (fun p => (v z).toFun (θ z p)) j = ∅
  hasVelocities : ∀ z ∈ ball 0 r, ∀ Q ∈ tests E i k fun p => (v z).toFun (θ z p),
    HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z Q
  exists_hasVelocities : Nonempty u.carrier → ∃ p ∈ (𝓡∂ 2).interior u.carrier, ∀ z ∈ ball 0 r,
    HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z {p}

variable {i : M → X}

section Curves

variable {R : Fin N → EndoField E X} {a : Labels σ J (range i) n (Fin N → ℝ)} {k : ℕ}
  (α : SolutionChart i R J₀ a k) (z : Fin α.d → ℝ)

/-- The coefficients of the curves of a chart of solutions. -/
def SolutionChart.coeff : Fin N → ℝ :=
  α.e + extendBy α.β (α.y z).2

/-- The solution `v` at `t`, with the branch `l`, **is the curve `z`** of the chart. -/
def SolutionChart.IsCurve (t : T) (v : BareMap (range i)) (l : Fin n) : Prop :=
  α.t + (α.y z).1 = t ∧ ∃ g : (α.v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier,
    BorderedRiemannSurface.IsBiholomorphism g ∧ v.toFun ∘ g = (α.v z).toFun ∧
      ∀ j ∈ range α.β, ∀ p, v.toFun (g (α.θ z p)) ∈ closure {x | R j x ≠ 0} →
        a.label t v l (g (α.θ z p)) j = a.label α.t α.u α.l p j

end Curves

/-- The curve `u` has **enough parameters** to remove the defects number `k`. -/
structure IsFreeFor {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (i : M → X)
    (u : BareMap (range i)) (J' : P → u.carrier → EndoField E X) (k : ℕ) : Prop where
  isOntoFor : IsOntoFor i J' 0 u.toFun
  movesFreely : ∀ Q ∈ tests E i k u.toFun, MovesFreely i J' 0 u.toFun Q
  exists_movesFreely : Nonempty u.carrier → ∃ p ∈ (𝓡∂ 2).interior u.carrier,
    MovesFreely i J' 0 u.toFun {p}

/-- The simple family has **enough templates**: where `ρ` is at least `c`, the coefficients with
`φ j ≠ 0` are enough at each solution, and their labels are discrete. -/
structure Family.IsRich (Λ : Family σ J J₀ (range i))
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (m : ℤ) (A : Set T)
    (ρ : T → BareMap (range i) → ℝ) (c : ℝ) (R : Fin N → EndoField E X) (W : Fin N → Set X)
    (a : Labels σ J (range i) Λ.number (Fin N → ℝ)) (κ φ : T → BareMap (range i) → Fin N → ℝ)
    (k : ℕ) : Prop where
  isMapContinuous : IsMapContinuous σ J (range i) φ
  mem_Icc : ∀ t u, φ t u ∈ Icc 0 1
  isDiscreteAt : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ j,
    (∀ᶠ q in nearLevel σ J t u, φ q.1 q.2 j = 0) ∨ a.IsDiscreteAt W t u j
  ne_zero : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ j, κ t u j ≠ 0 → φ t u j ≠ 0
  isFreeFor : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ l,
    u.IsHolomorphic (Λ.branch t u l) → IsFreeFor i u
      (movedSheets R J₀ t (κ t u) (.mul ℝ (Fin N → ℝ) (φ t u)) (a.label t u l)) k

end BareCurves
