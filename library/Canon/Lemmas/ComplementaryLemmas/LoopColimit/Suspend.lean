import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.Topology.Category.CompactlyGenerated.Closed
import Canon.Topology.Homotopy.Basic

/-!
# Suspension of loops in a symmetric spectrum

For a symmetric spectrum `T` of weak Hausdorff k-spaces, a based map `γ : Sᵐ → Tₖ` has a suspension
`Sᵐ⁺¹ → Tₖ₊₁`, `(v, t) ↦ σ(γ(v), t)`.  With the k-topologies on the spaces of based maps the
suspension is continuous, and it is a closed embedding when the adjoint structure maps
`Tₖ → ΩTₖ₊₁` are closed embeddings.
-/

open Topology OnePoint Set

universe u

noncomputable section

namespace ComplementaryLemmas.LoopColimit

/-- A map that is continuous on compact Hausdorff spaces is continuous on each compact Hausdorff
space of the lowest universe. -/
theorem continuous_comp_of_compact {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : KContinuous.{u} f) {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {g : K → X} (hg : Continuous g) : Continuous fun t => f (g t) :=
  (hf (i := CompHaus.of (ULift.{u} K)) ⟨fun t => g t.down, hg.comp continuous_uliftDown⟩).comp
    continuous_uliftUp

/-- Juxtaposition `Sᵐ × Sⁿ → Sᵐ⁺ⁿ` is surjective. -/
theorem surjective_sphereSmash (m n : ℕ) : Function.Surjective (sphereSmash m n) := by
  intro p
  induction p using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    refine ⟨((((Fin.appendHomeomorph (X := ℝ) m n).symm v).1 : sphere m),
      (((Fin.appendHomeomorph (X := ℝ) m n).symm v).2 : sphere n)), ?_⟩
    exact congrArg OnePoint.some ((Fin.appendHomeomorph (X := ℝ) m n).apply_symm_apply v)

/-- Juxtaposition with `∞` on the right. -/
theorem sphereSmash_infty_right (m n : ℕ) (p : sphere m) : sphereSmash m n (p, ∞) = ∞ := by
  cases p <;> rfl

variable (T : SymmetricSpectrum.{u}) {m k : ℕ}

/-- The set `ΩᵐTₖ` of based maps `Sᵐ → Tₖ`, with the compact-open topology. -/
abbrev Loops (m k : ℕ) : Type u :=
  ContinuousMap.BasedMap (∞ : sphere m) (T.base k)

variable {T}

/-- A family of based maps is continuous when it is continuous in both variables together. -/
theorem continuous_loops_iff {L : Type*} [TopologicalSpace L] {g : L → Loops T m k} :
    Continuous g ↔ Continuous fun q : L × sphere m => (g q.1).1 q.2 :=
  ⟨fun hg => (continuous_subtype_val.comp (hg.comp continuous_fst)).eval continuous_snd,
    fun hg => Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hg) _⟩

variable (T) in
/-- The suspension of a map `Sᵐ → Tₖ` as a function. -/
def suspendFun (g : sphere m → T.X k) (p : sphere (m + 1)) : T.X (k + 1) :=
  p.elim (T.base (k + 1)) fun v => T.σ k (g ((Fin.init v : Fin m → ℝ) : sphere m))
    ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)

/-- The suspension of `g` takes `(p, t)` to `σ(g(p), t)`. -/
theorem suspendFun_sphereSmash {g : sphere m → T.X k} (hg : g ∞ = T.base k) (p : sphere m)
    (t : sphere 1) : suspendFun T g (sphereSmash m 1 (p, t)) = T.σ k (g p) t := by
  induction p using OnePoint.rec with
  | infty => exact (T.σ_base k t).symm.trans (congrArg (fun x => T.σ k x t) hg.symm)
  | coe a =>
    induction t using OnePoint.rec with
    | infty => exact (T.σ_infty k _).symm
    | coe b =>
      change T.σ k (g ((Fin.init (Fin.append a b) : Fin m → ℝ) : sphere m))
        ((fun _ => (Fin.append a b : Fin (m + 1) → ℝ) (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
      have h1 : (Fin.init (Fin.append a b : Fin (m + 1) → ℝ) : Fin m → ℝ) = a :=
        funext fun i => Fin.append_left a b i
      have h2 : (fun _ => (Fin.append a b : Fin (m + 1) → ℝ) (Fin.last m) : Fin 1 → ℝ) = b :=
        funext fun i => (Fin.append_right a b 0).trans (congrArg b (Subsingleton.elim _ _))
      rw [h1, h2]

/-- The suspension of a continuous family of based maps over a compact Hausdorff space is
continuous. -/
theorem continuous_suspendFun {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    {G : L → sphere m → T.X k} (hG : Continuous fun q : L × sphere m => G q.1 q.2)
    (hG0 : ∀ l, G l ∞ = T.base k) :
    Continuous fun q : L × sphere (m + 1) => suspendFun T (G q.1) q.2 := by
  have hq : IsQuotientMap (Prod.map id (sphereSmash m 1) :
      L × (sphere m × sphere 1) → L × sphere (m + 1)) :=
    (Continuous.isClosedMap (continuous_id.prodMap (sphereSmash m 1).continuous)).isQuotientMap
      (continuous_id.prodMap (sphereSmash m 1).continuous)
      (Function.surjective_id.prodMap (surjective_sphereSmash m 1))
  rw [hq.continuous_iff]
  refine (T.kcont_σ k (i := CompHaus.of (L × (sphere m × sphere 1)))
    ⟨fun q => (G q.1 q.2.1, q.2.2), ?_⟩).congr fun q => ?_
  · exact (hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  · exact (suspendFun_sphereSmash (hG0 q.1) q.2.1 q.2.2).symm

/-- The suspension `Sᵐ⁺¹ → Tₖ₊₁` of a based map `Sᵐ → Tₖ`. -/
def suspend (γ : Loops T m k) : Loops T (m + 1) (k + 1) :=
  ⟨⟨suspendFun T γ.1, (continuous_suspendFun (L := PUnit.{u + 1}) (G := fun _ => γ.1)
    (γ.1.continuous.comp continuous_snd) fun _ => γ.2).comp
      (continuous_const.prodMk continuous_id : Continuous fun p => (PUnit.unit, p))⟩, rfl⟩

/-- The suspension of `γ` takes `(p, t)` to `σ(γ(p), t)`. -/
theorem suspend_sphereSmash (γ : Loops T m k) (p : sphere m) (t : sphere 1) :
    (suspend γ).1 (sphereSmash m 1 (p, t)) = T.σ k (γ.1 p) t :=
  suspendFun_sphereSmash γ.2 p t

/-- A based map with `γ'(v₁, …, vₘ₊₁) = σ(γ(v₁, …, vₘ), vₘ₊₁)` is the suspension of `γ`. -/
theorem eq_suspend {γ : Loops T m k} {γ' : Loops T (m + 1) (k + 1)}
    (h : ∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
      T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) :
    γ' = suspend γ := by
  refine Subtype.ext (ContinuousMap.ext fun p => ?_)
  induction p using OnePoint.rec with
  | infty => exact γ'.2
  | coe v => exact h v

/-- The suspension is continuous on compact Hausdorff families. -/
theorem kContinuous_suspend : KContinuous.{u} (suspend : Loops T m k → Loops T (m + 1) (k + 1)) :=
  fun _ f => continuous_loops_iff.2
    (continuous_suspendFun (continuous_loops_iff.1 f.continuous) fun l => (f l).2)

end ComplementaryLemmas.LoopColimit
