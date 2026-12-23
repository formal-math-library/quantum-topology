import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Canon.AlgebraicTopology.Spectrum.Symmetric.Multimorphism

/-!
# Representatives of naive homotopy classes of a symmetric spectrum

A class in `π̂_k X = colim π_{k+n}(X_n)` is represented by a based map `S^{k+n} → X_n`, here a loop
on the cube of dimension `k + n`. The level `n` is arbitrary: a loop of dimension `0` or `1` also
has a stable class, that of its suspensions.
-/

open CategoryTheory OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

/-- A based map `S^{k+n} → X_n`, given as a loop on the cube of dimension `k + n`. -/
structure LoopRep (X : SymmetricSpectrum.{u}) (k : ℤ) where
  /-- The level `n`. -/
  level : ℕ
  /-- The dimension `k + n`. -/
  dim : ℕ
  dim_eq : (dim : ℤ) = k + level
  /-- The loop. -/
  loop : GenLoop (Fin dim) (X.X level) (X.base level)

namespace LoopRep

variable {X : SymmetricSpectrum.{u}} {k : ℤ}

/-- The suspension `σ ∘ (p ∧ S¹)` of a loop. -/
def stabLoop {d n : ℕ} (p : GenLoop (Fin d) (X.X n) (X.base n)) :
    GenLoop (Fin (d + 1)) (X.X (n + 1)) (X.base (n + 1)) :=
  stabilizationLoop X.base X.σ X.kcont_σ X.σ_base X.σ_infty p

/-- The iterated suspension of a loop. -/
def stabLoops {d n : ℕ} (p : GenLoop (Fin d) (X.X n) (X.base n)) :
    ∀ m : ℕ, GenLoop (Fin (d + m)) (X.X (n + m)) (X.base (n + m))
  | 0 => p
  | m + 1 => stabLoop (stabLoops p m)

/-- The `m`-fold suspension. -/
def stab (p : LoopRep X k) (m : ℕ) : LoopRep X k where
  level := p.level + m
  dim := p.dim + m
  dim_eq := by have := p.dim_eq; omega
  loop := stabLoops p.loop m

/-- The class in `π̂_k X` of a loop, the class of a suspension that lies in the stable range. -/
def cls (p : LoopRep X k) : X.naiveHomotopyGroup k :=
  X.naiveClass k (p.stab ((-k).toNat + 2)).dim_eq (Nat.le_add_left _ _)
    ⟦(p.stab ((-k).toNat + 2)).loop⟧

/-- The loop `γ ∘ p` for a permutation `γ ∈ Σ_n` of the coordinates of the level. -/
def perm (p : LoopRep X k) (γ : Equiv.Perm (Fin p.level)) : LoopRep X k where
  __ := p
  loop := ⟨(ContinuousMap.mk (X.act p.level γ) (X.act p.level γ).continuous).comp p.loop.1,
    fun t ht => (congrArg (X.act p.level γ) (p.loop.2 t ht)).trans (X.act_base _ _)⟩

end LoopRep

/-- The product of loops under a multimorphism `b`: `(t₁, …, tᵣ) ↦ b(p₁(t₁), …, pᵣ(tᵣ))`. -/
def Multimorphism.mulRep {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}
    (b : Multimorphism X Z) {k : Fin r → ℤ} (p : ∀ i, LoopRep (X i) (k i)) :
    LoopRep Z (∑ i, k i) where
  level := ∑ i, (p i).level
  dim := ∑ i, (p i).dim
  dim_eq := by
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (p i).dim_eq
  loop := ⟨⟨fun t => b.map (fun i => (p i).level) _ rfl fun i =>
      (p i).loop fun a => t (finSigmaFinEquiv ⟨i, a⟩), by
    have hg : Continuous fun t : Fin (∑ i, (p i).dim) → unitInterval =>
        fun i => (p i).loop fun a => t (finSigmaFinEquiv ⟨i, a⟩) :=
      continuous_pi fun i => (p i).loop.1.continuous.comp
        (continuous_pi fun _ => continuous_apply _)
    exact (b.kcont_map _ _ rfl
      (i := CompHaus.of (ULift.{u} (Fin (∑ i, (p i).dim) → unitInterval)))
      ⟨_, hg.comp continuous_uliftDown⟩).comp continuous_uliftUp⟩, fun t ⟨c, hc⟩ => by
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    exact b.map_base _ _ _ _ i ((p i).loop.2 _ ⟨a, hc⟩)⟩

end ComplementaryLemmas
