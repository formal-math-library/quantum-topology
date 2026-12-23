import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution
import Canon.AlgebraicTopology.InstantonFloer.Cube.TimeCritical
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Order.Real

open Set Filter Topology DirectSum
open scoped Manifold

namespace InstantonFloer

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {N : ℕ}

abbrev CubeParameters (v u : Fin N → ℤ) : Type := {i : Fin N // v i ≠ u i} → ℝ

noncomputable def CubeOfResolutions.cubeShift (C : CubeOfResolutions M N) {v u : Fin N → ℤ}
    (τ : CubeParameters v u) (x : ℝ × M.carrier) : ℝ × M.carrier :=
  (x.1 + ∑ i, (C.ball i.1 '' Metric.closedBall 0 1).indicator (fun _ => τ i) x.2, x.2)

/-- **The family of metrics** `G_vu` on `ℝ × M` of a singular 1-simplex `(v, u)` of the cube: the
metric `ǧ_vu(τ)` for every `τ` in `ℝ^I`, where `I` is the set of the indices `i` with `v i ≠ u i`.

The parts over the balls `Bᵢ`, `i ∈ I`, are cut out of `ℝ × M` with its completed metric and glued
back translated in time; outside of them nothing changes.  The surface has its parts moved in the
same way.  On it the time has one critical point for every `i ∈ I` and no others, and for `ǧ_vu(τ)`
this point lies in `Bᵢ` at the time `τ i`.  This adjusts the parameters by a constant: the critical
point in `Bᵢ` has the time `time i` for the completed metric, and the part over `Bᵢ` is translated
by `τ i - time i`.

So the completed metric determines the family.  That its surface has such critical points is a
condition on the cobordism, not a consequence.  The metrics have cone angle `π` along the moved
surfaces.

See more: standard textbooks
See more: kronheimer-mrowka-unknot-detector p.82
Convention: `M` any oriented 3-manifold; the tangent spaces at a point and at its translate are one space; the metric belonging to `τ = time` is the completed metric. -/
structure CubeMetricFamily {C : CubeOfResolutions M N} {D : CubeSaddleData C} (g : CubeMetrics D)
    (v u : Fin N → ℤ) (h : u < v) (h' : ‖v - u‖ ≤ 1) where
  /-- The metric `ǧ_vu(τ)`. -/
  metric : CubeParameters v u → CylinderForm M
  /-- The time of the critical point in the ball `Bᵢ` for the completed metric. -/
  time : CubeParameters v u
  /-- The place of the critical point in the ball `Bᵢ`. -/
  point : {i : Fin N // v i ≠ u i} → M.carrier
  point_mem : ∀ i, point i ∈ C.ball i.1 '' Metric.closedBall 0 1
  /-- The parts over the balls carry the completed metric, translated. -/
  metric_cubeShift : ∀ τ x, metric τ (C.cubeShift (τ - time) x) = (g.completed v u h.le h').metric x
  /-- The critical points of the time on the moved surface are the points `(τ i, point i)`. -/
  isTimeCritical_iff : ∀ τ p, ComplementaryLemmas.IsTimeCriticalPoint (C.cubeShift (τ - time) ''
    cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u)) p ↔ ∃ i, p = (τ i, point i)

def cubeParametersSplit {w v u : Fin N → ℤ} (hwv : v ≤ w) (hvu : u ≤ v) (τ : CubeParameters w u) :
    CubeParameters w v × CubeParameters v u :=
  (fun i => τ ⟨i.1, fun h => i.2 (le_antisymm (h.trans_le (hvu i.1)) (hwv i.1))⟩,
    fun i => τ ⟨i.1, fun h => i.2 (le_antisymm ((hwv i.1).trans h.le) (hvu i.1))⟩)

def normalizedCubeParameters (v u : Fin N → ℤ) : Set (CubeParameters v u) := {τ | ∑ i, τ i = 0}

noncomputable def brokenCoordinates {n : ℕ} (σ : Fin (n + 1) → Fin N → ℤ)
    (τ : ∀ k : Fin n, CubeParameters (σ k.castSucc) (σ k.succ)) (i j : Fin N) : EReal :=
  let blk := fun i => (Finset.univ.filter fun k : Fin n => σ k.succ i = σ 0 i).card
  let flat := fun i => ∑ k : Fin n, if h : σ k.castSucc i ≠ σ k.succ i then τ k ⟨i, h⟩ else 0
  if blk i = blk j then ((flat i - flat j : ℝ) : EReal) else if blk i < blk j then ⊥ else ⊤

def brokenCubeParameters (v u : Fin N → ℤ) :
    Set ({i // v i ≠ u i} → {i // v i ≠ u i} → EReal) :=
  {d | ∃ (n : ℕ) (σ : Fin (n + 2) → Fin N → ℤ)
    (τ : ∀ k : Fin (n + 1), normalizedCubeParameters (σ k.castSucc) (σ k.succ)),
    ‖v - u‖ ≤ 1 ∧ σ 0 = v ∧ σ (Fin.last _) = u ∧ (∀ k : Fin (n + 1), σ k.succ ≤ σ k.castSucc) ∧
      d = fun i j => brokenCoordinates σ (fun k => (τ k).1) i.1 j.1}

variable {X : OrientedThreeManifold} {I : SingularFloerData} {C : CubeOfResolutions X N}

abbrev CubeCurve.ChainGroup (J : SingularInstantonFunctorW I) (γ : CubeCurve C) (v : Fin N → ℤ) :
    Type :=
  FloerChainGroup (I.Λ (γ.singularLink J v))

def CubeCurve.differential (J : SingularInstantonFunctorW I) (γ : CubeCurve C) (v : Fin N → ℤ) :
    γ.ChainGroup J v →+ γ.ChainGroup J v :=
  floerDifferential (I.floer (γ.singularLink J v))

variable {𝒜 Ω Ω' Ω₂ 𝒢 Z : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜] [AddCommGroup Ω']
  [Module ℝ Ω'] [AddCommGroup Ω₂] [Module ℝ Ω₂] [Group 𝒢] [MulAction 𝒢 𝒜] (𝒢₁ : Subgroup 𝒢)
  {v u : Fin N → ℤ} {A₀ : Z → 𝒜} {L : Z → Submodule ℝ Ω} {F : 𝒜 → Ω₂}
  {proj : CubeParameters v u → Ω₂ →ₗ[ℝ] Ω'} {pert : CubeParameters v u → 𝒜 → Ω'}

variable (A₀ L F proj pert) in
abbrev CubeModuliSpace : Type :=
  Σ z, Cobordism.parametrizedModuliSpace 𝒢₁ (A₀ z) (L z) F proj pert

def IsCubeTranslate (act : ℝ → 𝒜 → 𝒜) (t : ℝ) (m m' : CubeModuliSpace 𝒢₁ A₀ L F proj pert) : Prop :=
  m.1 = m'.1 ∧ m'.2.1.2 = (fun i => m.2.1.2 i - t) ∧
    ∃ (A : connectionSpace (A₀ m.1) (L m.1)) (A' : connectionSpace (A₀ m'.1) (L m'.1)),
      Quotient.mk _ A = m.2.1.1 ∧ Quotient.mk _ A' = m'.2.1.1 ∧ A'.1 = act t A.1

variable (A₀ L F proj pert) in
def QuotientCubeModuliSpace (act : ℝ → 𝒜 → 𝒜) : Type :=
  Quot fun m m' :
      {m : CubeModuliSpace 𝒢₁ A₀ L F proj pert // ∃ t, ¬ IsCubeTranslate 𝒢₁ act t m m} =>
    ∃ t, IsCubeTranslate 𝒢₁ act t m.1 m'.1

noncomputable def QuotientCubeModuliSpace.toNormalized (act : ℝ → 𝒜 → 𝒜)
    (x : QuotientCubeModuliSpace 𝒢₁ A₀ L F proj pert act) : normalizedCubeParameters v u :=
  Quot.lift (fun m => (⟨fun i => m.1.2.1.2 i - (∑ j, m.1.2.1.2 j) /
      Fintype.card {i // v i ≠ u i}, by
        by_cases hc : (Fintype.card {i // v i ≠ u i} : ℝ) = 0
        · have : IsEmpty {i // v i ≠ u i} := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hc)
          simp only [normalizedCubeParameters, Set.mem_ofPred_eq, Finset.univ_eq_empty,
            Finset.sum_empty]
        · simp only [normalizedCubeParameters, Set.mem_ofPred_eq, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_div_cancel₀ _ hc, sub_self]⟩ : normalizedCubeParameters v u))
    (fun m m' ⟨t, _, h, _⟩ => by
      apply Subtype.ext
      funext i
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases hc : (Fintype.card {i // v i ≠ u i} : ℝ) = 0
      · exact ((Fintype.card_eq_zero_iff.1 (by exact_mod_cast hc)).false i).elim
      · rw [sub_div, mul_div_cancel_left₀ _ hc]; ring) x

def quotientCubeModuliSpaceDim {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (act : ℝ → 𝒜 → 𝒜) (D : 𝒜 → E →ₗ[ℝ] E') (d : ℤ) :
    Set (QuotientCubeModuliSpace 𝒢₁ A₀ L F proj pert act) :=
  {x | Quot.lift (fun m => relativeGrading D (A₀ m.1.1) + Fintype.card {i // v i ≠ u i} - 1)
    (fun _ _ h => by obtain ⟨_, h, _⟩ := h; simp only [h]) x = d}

def BrokenCubeModuliSpace (Cr : (Fin N → ℤ) → Type) (Mc : ∀ v u, Cr v → Cr u → Type)
    (v u : Fin N → ℤ) (β : Cr v) (α : Cr u) : Type :=
  Σ (n : ℕ) (p : {p : Fin (n + 2) → Σ w, Cr w // ‖v - u‖ ≤ 1 ∧ p 0 = ⟨v, β⟩ ∧
    p (Fin.last _) = ⟨u, α⟩ ∧ ∀ k : Fin (n + 1), (p k.succ).1 ≤ (p k.castSucc).1}),
    ∀ k : Fin (n + 1), Mc _ _ (p.1 k.castSucc).2 (p.1 k.succ).2

noncomputable def BrokenCubeModuliSpace.toParameters {Cr : (Fin N → ℤ) → Type}
    {Mc : ∀ v u, Cr v → Cr u → Type} (π : ∀ v u β α, Mc v u β α → normalizedCubeParameters v u)
    {β : Cr v} {α : Cr u} (x : BrokenCubeModuliSpace Cr Mc v u β α) (i j : {i // v i ≠ u i}) :
    EReal :=
  brokenCoordinates (fun k => (x.2.1.1 k).1) (fun k => (π _ _ _ _ (x.2.2 k)).1) i.1 j.1

open Classical in
noncomputable def quotientOrientation {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (o : Orientation ℝ (ℝ × V) (Fin (1 + n))) (b : Module.Basis (Fin n) ℝ V) :
    Orientation ℝ V (Fin n) :=
  if (((Module.Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv).orientation = o then
    b.orientation else -b.orientation

def quotientOrientationSign (v u : Fin N → ℤ) : ℤˣ := (-1) ^ (l1Norm (v - u) - 1)

def cubeMap {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
    {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ α, InvolutiveNeg (Λ₀ α)]
    (pts : Cr₁ → Cr₀ → Type) [Fintype (Σ β α, pts β α)] (e : ∀ β α, pts β α → Λ₁ β ≃ Λ₀ α)
    (he : ∀ β α p o, e β α p (-o) = -e β α p o) : FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  Cobordism.OrientedPoints.count (P := Σ β α, pts β α)
    ⟨fun p => p.1, fun p => p.2.1, fun p => e _ _ p.2.2, fun p => he _ _ p.2.2⟩

abbrev CubeComplexGroup (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (v u : Fin N → ℤ) :
    Type :=
  ⨁ w : Finset.Icc u v, Cc w

noncomputable def cubeComplexMap (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (f : ∀ v' u', Cc v' →+ Cc u') (v u : Fin N → ℤ) :
    CubeComplexGroup Cc v u →+ CubeComplexGroup Cc v u :=
  toAddMonoid fun v' => ∑ u' ∈ Finset.univ.filter (fun u' : Finset.Icc u v => ∀ i, u'.1 i ≤ v'.1 i),
    (of (fun w : Finset.Icc u v => Cc w) u').comp (f v' u')

end InstantonFloer
