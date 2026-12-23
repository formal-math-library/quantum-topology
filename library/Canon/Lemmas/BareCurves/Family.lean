/-
Families of perturbations of almost complex structures for bare maps, and their solutions.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.BareCurves.Area
import Canon.Lemmas.BareCurves.ExactApproach

/-!
# Families of perturbations

The equation of a holomorphic bare map is perturbed through its almost complex structure, which may
depend on the map and on the point of its domain.  The perturbations here depend on parameters, such
as the time, and are continuous along maps that are nearly holomorphic.

## Main definitions

* `BareCurves.nearly σ J u P`: the nearly holomorphic maps that tend to `u` off `P`.
* `BareCurves.nearbyAt σ J t u`, `BareCurves.mapTopology σ J L`: nearness and the topology of maps
  with a parameter.
* `BareCurves.Family σ J J₀ L`: the families of perturbations of the structures `J₀`.
* `BareCurves.Family.solutions`: their solutions of given classes.
* `BareCurves.Family.IsFrozenNear`: near a solution the branches are almost complex structures of
  the target.
* `BareCurves.IsConfined`: the curves of given classes are bounded.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

variable (E X) in
/-- The fields of endomorphisms of the tangent spaces of `X`. -/
abbrev EndoField : Type :=
  ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x

/-- The equation of a holomorphic map depends on the structures along the map only. -/
theorem isHolomorphic_congr {L : Set X} {u : BareMap L} {J₁ J₂ : u.carrier → EndoField E X}
    (h : ∀ p, J₁ p (u.toFun p) = J₂ p (u.toFun p)) : u.IsHolomorphic J₁ ↔ u.IsHolomorphic J₂ := by
  simp only [BareMap.IsHolomorphic, h]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- For parameters `e` near `e₀` the fields `J' e` are almost complex structures, and they depend
smoothly on `e`. -/
def IsSmoothFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (J' : P → EndoField E X)
    (e₀ : P) : Prop :=
  ∃ O ∈ 𝓝 e₀, (∀ e ∈ O, IsAlmostComplexStructure (J' e)) ∧
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (O ×ˢ univ)

/-- The bare map `u` is **nearly holomorphic**, in the sense of
`SkeinCount.BareMap.IsNearlyHolomorphic`. -/
abbrev IsNearlyHolomorphic (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) {L : Set X}
    (u : BareMap L) : Prop :=
  u.IsNearlyHolomorphic σ J

/-- The partial derivatives of a nearly holomorphic map. -/
theorem IsNearlyHolomorphic.apply_frame {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {L : Set X} {u : BareMap L} (hu : IsNearlyHolomorphic σ J u) (p : u.carrier) :
    let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 1)
    let b : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 1)
    4 * σ.toFun (u.toFun p) ![a - J _ b, J _ (a - J _ b)] ≤ σ.toFun (u.toFun p) ![b, J _ b] ∧
      σ.toFun (u.toFun p) ![b, J _ b] ≤ 4 * σ.toFun (u.toFun p) ![b, a] := by
  have h : !₂[EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1,
      -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0] = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  have h1 := hu.2 p (EuclideanSpace.single 1 1)
  rwa [h] at h1

/-- A map that solves the equation for almost complex structures near `J` is nearly holomorphic. -/
theorem isNearlyHolomorphic_of_isHolomorphic {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {L : Set X} {u : BareMap L} {A : u.carrier → EndoField E X} (hu : u.IsHolomorphic A)
    (hA : ∀ p, (A p (u.toFun p)).comp (A p (u.toFun p)) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u.toFun p)))
    (h : ∀ p, ∀ b : TangentSpace 𝓘(ℝ, E) (u.toFun p),
      4 * σ.toFun (u.toFun p) ![A p _ b - J _ b, J _ (A p _ b - J _ b)] ≤
          σ.toFun (u.toFun p) ![b, J _ b] ∧
        σ.toFun (u.toFun p) ![b, J _ b] ≤ 4 * σ.toFun (u.toFun p) ![b, A p _ b]) :
    IsNearlyHolomorphic σ J u := by
  refine ⟨hu.1, fun p v => ?_⟩
  have key : ∀ (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (B : E →L[ℝ] E),
      D (EuclideanSpace.single 0 1) = B (D (EuclideanSpace.single 1 1)) → B.comp B = -.id ℝ E →
        D !₂[v 1, -v 0] = B (D v) := by
    intro D B h1 h2
    have h3 : !₂[v 1, -v 0] = v 1 • EuclideanSpace.single 0 (1 : ℝ) +
        -v 0 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have h4 : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have h5 (w : E) : B (B w) = -w := DFunLike.congr_fun h2 w
    rw [h3]
    conv_rhs => rw [h4]
    simp only [map_add, map_smul, h1, h5]
    module
  have h1 := key (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) (A p (u.toFun p)) (hu.2 p) (hA p)
  intro a b
  have h2 : a = A p (u.toFun p) b := h1
  rw [h2]
  exact h p b

/-- The nearly holomorphic bare maps that **tend to** `u` off the finite set `P`. -/
def nearly (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) {L : Set X} (u : BareMap L)
    (P : Finset u.carrier) : Filter (Σ v : BareMap L, u.carrier → v.carrier) :=
  u.exactApproach P ⊓ 𝓟 {q | IsNearlyHolomorphic σ J q.1}

/-- The nearly holomorphic bare maps **near** `u`; nodes over finitely many points may be
smoothed. -/
def nearby (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) {L : Set X} (u : BareMap L) :
    Filter (BareMap L) :=
  ⨆ P : Finset u.carrier, (nearly σ J u P).map Sigma.fst

/-- The nearly holomorphic bare maps near `u` at parameters near `t`; nodes may be smoothed. -/
def nearbyAt {T : Type} [TopologicalSpace T] (σ : T → SymplecticForm 𝓘(ℝ, E) X)
    (J : T → EndoField E X) {L : Set X} (t : T) (u : BareMap L) : Filter (T × BareMap L) :=
  ⨆ P : Finset u.carrier, (𝓝 t ×ˢ nearly (σ t) (J t) u P).map
    fun q : T × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1)

theorem nearbyAt_le {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
    {J : T → EndoField E X} {L : Set X} (t : T) (u : BareMap L) :
    nearbyAt σ J t u ≤ 𝓝 t ×ˢ nearby (σ t) (J t) u :=
  iSup_le fun P => tendsto_fst.prodMk ((tendsto_map.comp tendsto_snd).mono_right
    (le_iSup (fun P => (nearly (σ t) (J t) u P).map Sigma.fst) P))

/-- **The topology of maps** with a parameter, for nearly holomorphic maps: a set is open if with
every map it contains the nearly holomorphic maps near it, at the parameters nearby. -/
@[instance_reducible]
def mapTopology {T : Type} [TopologicalSpace T] (σ : T → SymplecticForm 𝓘(ℝ, E) X)
    (J : T → EndoField E X) (L : Set X) : TopologicalSpace (T × BareMap L) where
  IsOpen U := ∀ q ∈ U, ∀ P : Finset q.2.carrier,
    ∀ᶠ q' : T × Σ v : BareMap L, q.2.carrier → v.carrier in
      𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P, (q'.1, q'.2.1) ∈ U
  isOpen_univ _ _ _ := Eventually.of_forall fun _ => mem_univ _
  isOpen_inter _ _ hU hV q hq P := (hU q hq.1 P).and (hV q hq.2 P)
  isOpen_sUnion _ h q := fun ⟨U, hU, hq⟩ P => (h U hU q hq P).mono fun _ hq' => ⟨U, hU, hq'⟩

/-- The forms `σ t` depend continuously on `t`, uniformly on compact sets. -/
def IsContinuousFamily {T : Type} [TopologicalSpace T] (σ : T → SymplecticForm 𝓘(ℝ, E) X)
    (J : T → EndoField E X) : Prop :=
  ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
    |(σ s).toFun x ![v, w] - (σ t).toFun x ![v, w]| ≤
      ε * ((σ t).toFun x ![v, J t x v] + (σ t).toFun x ![w, J t x w])

/-- A **family of perturbations** with the parameters `T`, of the almost complex structures `J₀ t`.
The forms `σ t` and the structures `J t`, which are close to `J₀ t`, only serve to measure.  For one
parameter and `J₀ = J` this is a perturbation in the sense of `SkeinCount.Perturbation`, with
continuity along nearly holomorphic maps. -/
structure Family {T : Type} [TopologicalSpace T] (σ : T → SymplecticForm 𝓘(ℝ, E) X)
    (J J₀ : T → EndoField E X) (L : Set X) where
  /-- The number of branches. -/
  number : ℕ
  number_pos : 0 < number
  /-- The branches. -/
  branch : T → ∀ u : BareMap L, Fin number → u.carrier → EndoField E X
  comp_self : ∀ t u k p x, (branch t u k p x).comp (branch t u k p x) =
    -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
  contMDiff : ∀ t u k, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    fun q : u.carrier × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (branch t u k q.1 q.2)
  exists_support : ∃ K, IsClosed K ∧ Disjoint K L ∧
    ∀ t u k p, ∀ x ∉ K, branch t u k p x = J₀ t x
  continuity : ∀ (t : T) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O →
    ↑P ⊆ O → ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      ∃ π : Equiv.Perm (Fin number), ∀ k, ∀ p ∉ O, ∀ x ∈ K,
        IsWithin (σ t) (J t) ε x (branch q.1 q.2.1 (π k) (q.2.2 p) x) (branch t u k p x)

/-- The curves with a class in `𝒜` and Euler characteristic at least `n`, for structures that differ
from `J` by at most `ε`, lie in `K` and have area at most `a`. -/
def IsConfined (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) {L : Set X}
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (K : Set X)
    (a ε : ℝ) : Prop :=
  ∀ (u : BareMap L) (J' : u.carrier → EndoField E X),
    (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
    n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass L u.toFun A) →
      (∀ p, u.toFun p ∈ K) ∧ area u σ ≤ a

namespace Family

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {L : Set X} (Λ : Family σ J J₀ L)

/-- All branches differ from `J` by at most `ε`. -/
def IsSmall (ε : ℝ) : Prop :=
  ∀ t u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)

/-- **The solutions** at the parameter `t` with a class in `𝒜` and Euler characteristic at least
`n`. -/
def solutions (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (t : T) :
    Set (BareMap L) :=
  {u | (∃ k, u.IsHolomorphic (Λ.branch t u k)) ∧ n ≤ eulerCharacteristic u.carrier ∧
    ∃ A ∈ 𝒜, HasClass L u.toFun A}

/-- On an open set of nearly holomorphic maps round the solution `u` at the parameter `t` the
branches that `u` solves are almost complex structures `J'` of `X`, which depend neither on the map
nor on the point of its domain.  They agree on the component of `X` to which the map sends this
point. -/
def IsFrozenNear (t : T) (u : BareMap L) (J' : Fin Λ.number → T → EndoField E X) : Prop :=
  (∀ k, u.IsHolomorphic (Λ.branch t u k) → ∀ᶠ s in 𝓝 t, IsAlmostComplexStructure (J' k s)) ∧
  ∃ O : Set (T × BareMap L), (t, u) ∈ O ∧
    (∀ q ∈ O, ∀ P, ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P, (q'.1, q'.2.1) ∈ O) ∧
    ∀ q ∈ O, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, u.IsHolomorphic (Λ.branch t u k) →
      ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), Λ.branch q.1 q.2 (π k) p x = J' k q.1 x

end Family

/-- Constant families of almost complex structures are smooth. -/
theorem isSmoothFamily_const {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) (e : P) : IsSmoothFamily (fun _ => J) e :=
  ⟨univ, Filter.univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩

end BareCurves
