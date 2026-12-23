import Canon.AlgebraicTopology.Spectrum.Pullback.GPrespectrum

universe u

open OnePoint Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Pullback.GPrespectrum

variable (T : SymmetricSpectrum.{u}) (n : ℕ)

/-- The disjoint union of the stages `ΩᵐTₖ`, `n + m = k`, of the colimit `Eₙ`. -/
def Stage : Type u :=
  Σ i : {p : ℕ × ℕ // n + p.1 = p.2}, ContinuousMap.BasedMap (∞ : sphere i.1.1) (T.base i.1.2)

instance : TopologicalSpace (Stage T n) := by unfold Stage; infer_instance

/-- The transition relation `γ' = Ωᵐσ̃ γ` between a point of stage `m + 1` and one of stage `m`. -/
inductive StageRel : Stage T n → Stage T n → Prop
  | step (m k : ℕ) (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k))
      (γ' : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base (k + 1)))
      (hγ : ∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
        T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) :
      StageRel ⟨⟨(m + 1, k + 1), by simp only; omega⟩, γ'⟩ ⟨⟨(m, k), h⟩, γ⟩

/-- The level `Eₙ = colimₘ ΩᵐTₙ₊ₘ`, a colimit in spaces (quotient topology). -/
def Level : Type u := Quot (StageRel T n)

instance : TopologicalSpace (Level T n) := by unfold Level; infer_instance

/-- The cocone map `ι_{n,m} : ΩᵐTₖ → Eₙ`. -/
def ι (m k : ℕ) (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k)) :
    Level T n :=
  Quot.mk _ ⟨⟨(m, k), h⟩, γ⟩

theorem continuous_ι (m k : ℕ) (h : n + m = k) : Continuous (ι T n m k h) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- The constant loop `Sᵐ → Tₖ` at the basepoint. -/
def constLoop (m k : ℕ) : ContinuousMap.BasedMap (∞ : sphere m) (T.base k) :=
  ⟨ContinuousMap.const _ (T.base k), rfl⟩

/-- The basepoint of `Eₙ`, the class of the point `* ∈ Ω⁰Tₙ`. -/
def levelBase : Level T n := ι T n 0 n (Nat.add_zero n) (constLoop T 0 n)

theorem ι_suspend (m k : ℕ) (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k))
    (γ' : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base (k + 1)))
    (hγ : ∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
      T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) :
    ι T n (m + 1) (k + 1) (by omega) γ' = ι T n m k h γ :=
  Quot.sound (StageRel.step m k h γ γ' hγ)

theorem ι_base (m k : ℕ) (h : n + m = k) : ι T n m k h (constLoop T m k) = levelBase T n := by
  induction m generalizing k with
  | zero => subst h; rfl
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨n + m, by omega⟩
    rw [ι_suspend T n m k (by omega) (constLoop T m k) (constLoop T (m + 1) (k + 1))
      fun _ => (T.σ_base k _).symm]
    exact ih k _

/-- The universal property of `Eₙ` in spaces, as in `LoopColimitSpectrum.isColimit`. -/
theorem isColimit (Z : Type u) [TopologicalSpace Z]
    (φ : ∀ m k, n + m = k → ContinuousMap.BasedMap (∞ : sphere m) (T.base k) → Z)
    (hφ : ∀ m k h, Continuous (φ m k h))
    (hc : ∀ m k (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k))
      (γ' : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base (k + 1))),
      (∀ v : Fin (m + 1) → ℝ, γ'.1 (v : sphere (m + 1)) =
        T.σ k (γ.1 (Fin.init v : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) →
      φ (m + 1) (k + 1) (by omega) γ' = φ m k h γ) :
    ∃! e : C(Level T n, Z), ∀ m k h γ, e (ι T n m k h γ) = φ m k h γ := by
  let f : Stage T n → Z := fun x => φ x.1.1.1 x.1.1.2 x.1.2 x.2
  have hf : ∀ a b, StageRel T n a b → f a = f b := by
    rintro _ _ ⟨m, k, h, γ, γ', hγ⟩
    exact hc m k h γ γ' hγ
  refine ⟨⟨Quot.lift f hf, continuous_quot_lift _ (continuous_sigma fun i => hφ i.1.1 i.1.2 i.2)⟩,
    fun _ _ _ _ => rfl, fun e he => ContinuousMap.ext fun x => ?_⟩
  induction x using Quot.ind with
  | mk x => exact he _ _ _ _

end HT.Witnesses.AlgebraicTopology.Spectrum.Pullback.GPrespectrum
