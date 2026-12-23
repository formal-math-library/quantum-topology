/-
Lifts of the gauge action to line bundles over the connections as actions on their total spaces.
-/
import Canon.ChernSimons.Classical.PrequantumBundle

/-!
# Lifts of the gauge action are actions on the total space

A lift of the gauge action to a Hermitian line bundle over the connections of a surface bundle is
given in `ChernSimons.IsInvariantLift` by the maps of lines over each gauge transformation. Such
data are the same as an action on the total space of the line bundle.

* `ChernSimons.isInvariantLift_iff_exists_action`: **the action.**
-/

open Set
open scoped Manifold ContDiff

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : SurfaceBundle I G)
  (L : P.Connection → Type) [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  (unit : ∀ A, Set (L A))
  (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop)
  (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop)
  (Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop)

/-- A connection has one transform by a gauge transformation. -/
theorem SurfaceBundle.IsPullback.eq {P : SurfaceBundle I G} {φ : P.Gauge} {A' A'' A : P.Connection}
    (h : P.IsPullback φ A' A) (h' : P.IsPullback φ A'' A) : A' = A'' :=
  Subtype.ext (h.trans h'.symm)

/-- **A lift of the gauge action is an action on the total space.** The maps of lines that `Q`
relates to the gauge transformations are a lift of their action on the connections to the Hermitian
line bundle `L` that preserves the metric and the connection with transports `R`, if and only if the
gauge transformations act on the total space of `L`, by linear isometries of the lines over their
action on the connections, smoothly and compatibly with parallel transport, and `Q` relates to a
gauge transformation the maps of lines of this action. -/
theorem isInvariantLift_iff_exists_action :
    IsInvariantLift P L unit smooth R Q ↔ IsUnitaryConnection P L unit smooth R ∧
      ∃ ρ : P.Gauge → (Σ A, L A) → Σ A, L A,
        (∀ φ A, ∃ (A' : P.Connection) (Ψ : L A ≃ₗ[ℂ] L A'), P.IsPullback φ A' A ∧
          MapsTo Ψ (unit A) (unit A') ∧ ∀ x, ρ φ ⟨A, x⟩ = ⟨A', Ψ x⟩) ∧
        (∀ φ ψ χ : P.Gauge,
          (∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
            ∀ z, ρ χ z = ρ ψ (ρ φ z)) ∧
        (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (φ : V → P.Gauge) (γ' γ : V → P.Connection) (σ' : ∀ v, L (γ' v)) (σ : ∀ v, L (γ v)),
          ContMDiff (𝓘(ℝ, V).prod P.IQ) P.IQ ∞
            (fun z : V × P.bundle.E => (φ z.1).toDiffeomorph z.2) →
          P.IsSmoothFamily γ' → P.IsSmoothFamily γ →
          (∀ v, ρ (φ v) ⟨γ v, σ v⟩ = ⟨γ' v, σ' v⟩) → smooth V γ σ → smooth V γ' σ') ∧
        (∀ (φ : P.Gauge) (γ' γ : ℝ → P.Connection), P.IsSmoothFamily γ' → P.IsSmoothFamily γ →
          (∀ t, P.IsPullback φ (γ' t) (γ t)) → ∀ a b T T', R γ a b T → R γ' a b T' →
            ∀ x y, ρ φ ⟨γ a, x⟩ = ⟨γ' a, y⟩ → ρ φ ⟨γ b, T x⟩ = ⟨γ' b, T' y⟩) ∧
        ∀ φ A' A Ψ, P.IsPullback φ A' A → (Q φ A' A Ψ ↔ ∀ x, ρ φ ⟨A, x⟩ = ⟨A', Ψ x⟩) := by
  constructor
  · rintro ⟨hR, hA, hQ, hcomp, hsmooth, htrans⟩
    choose f hf using hA
    choose Ψ h₁ h₂ h₃ h₄ using fun φ A => hQ φ (f φ A) A (hf φ A)
    let ρ (φ : P.Gauge) (z : Σ A, L A) : Σ A, L A := ⟨f φ z.1, Ψ φ z.1 z.2⟩
    have key : ∀ φ A' A Φ, P.IsPullback φ A' A → (Q φ A' A Φ ↔ ∀ x, ρ φ ⟨A, x⟩ = ⟨A', Φ x⟩) := by
      intro φ A' A Φ h
      obtain rfl := (hf φ A).eq h
      refine ⟨fun hΦ x => by rw [h₂ φ A Φ hΦ], fun hΦ => ?_⟩
      obtain rfl : Φ = Ψ φ A := LinearMap.ext fun x => (eq_of_heq (Sigma.mk.inj (hΦ x)).2).symm
      exact h₁ φ A
    refine ⟨hR, ρ, fun φ A => ⟨f φ A, LinearEquiv.ofBijective _ (h₃ φ A), hf φ A, h₄ φ A,
      fun _ => rfl⟩, ?_, ?_, ?_, key⟩
    · rintro φ ψ χ h ⟨A, x⟩
      obtain ⟨hp, hc⟩ := hcomp φ ψ χ _ _ A h (hf φ A) (hf ψ _)
      obtain ⟨Φ, hΦ, -⟩ := hQ χ _ A hp
      rw [(key χ _ A Φ hp).1 hΦ x, hc _ _ Φ (h₁ φ A) (h₁ ψ _) hΦ]
      rfl
    · intro V _ _ _ φ γ' γ σ' σ hφ hγ' hγ hσ
      have hp (v : V) : P.IsPullback (φ v) (γ' v) (γ v) := by
        rw [← show f (φ v) (γ v) = γ' v from congrArg Sigma.fst (hσ v)]
        exact hf (φ v) (γ v)
      refine hsmooth V φ γ' γ σ' σ hφ hγ' hγ hp fun v Φ hΦ => ?_
      exact eq_of_heq (Sigma.mk.inj (((key _ _ _ _ (hp v)).1 hΦ (σ v)).symm.trans (hσ v))).2
    · intro φ γ' γ hγ' hγ hp a b T T' hT hT' x y hxy
      obtain ⟨Φa, ha, -⟩ := hQ φ _ _ (hp a)
      obtain ⟨Φb, hb, -⟩ := hQ φ _ _ (hp b)
      have e := LinearMap.congr_fun (htrans φ γ' γ hγ' hγ hp a b T T' Φa Φb hT hT' ha hb) x
      have e' := eq_of_heq (Sigma.mk.inj (((key _ _ _ _ (hp a)).1 ha x).symm.trans hxy)).2
      rw [(key _ _ _ _ (hp b)).1 hb, ← e']
      exact congrArg _ e
  · rintro ⟨hR, ρ, hρ, hcomp, hsmooth, htrans, key⟩
    have hex : ∀ φ A' A, P.IsPullback φ A' A → ∃ Ψ : L A ≃ₗ[ℂ] L A', MapsTo Ψ (unit A) (unit A') ∧
        ∀ x, ρ φ ⟨A, x⟩ = ⟨A', Ψ x⟩ := fun φ A' A h => by
      obtain ⟨A'', Ψ, h', hΨ⟩ := hρ φ A
      obtain rfl := h.eq h'
      exact ⟨Ψ, hΨ⟩
    have hinj {A' A : P.Connection} {Φ Ψ : L A →ₗ[ℂ] L A'}
        (h : ∀ x, (⟨A', Φ x⟩ : Σ A, L A) = ⟨A', Ψ x⟩) : Φ = Ψ :=
      LinearMap.ext fun x => eq_of_heq (Sigma.mk.inj (h x)).2
    refine ⟨hR, fun φ A => ?_, fun φ A' A h => ?_, fun φ ψ χ A'' A' A h hφ hψ => ?_, ?_, ?_⟩
    · obtain ⟨A', -, h, -⟩ := hρ φ A
      exact ⟨A', h⟩
    · obtain ⟨Ψ, hu, hΨ⟩ := hex φ A' A h
      exact ⟨Ψ, (key φ A' A Ψ h).2 hΨ, fun Φ hΦ =>
        hinj fun x => ((key φ A' A Φ h).1 hΦ x).symm.trans (hΨ x), Ψ.bijective, hu⟩
    · have hz (z : Σ A, L A) := hcomp φ ψ χ h z
      have hχ : P.IsPullback χ A'' A := by
        obtain ⟨B, Φ, hB, -, hΦ⟩ := hρ χ A
        obtain ⟨Ψ, -, hΨ⟩ := hex φ A' A hφ
        obtain ⟨Ψ', -, hΨ'⟩ := hex ψ A'' A' hψ
        have e := hz ⟨A, 0⟩
        rw [hΦ, hΨ, hΨ'] at e
        obtain rfl : B = A'' := congrArg Sigma.fst e
        exact hB
      refine ⟨hχ, fun Ψ Ψ' Ψ'' h₁ h₂ h₃ => hinj fun x => ?_⟩
      rw [← (key _ _ _ _ hχ).1 h₃, hz, (key _ _ _ _ hφ).1 h₁, (key _ _ _ _ hψ).1 h₂]
      rfl
    · intro V _ _ _ φ γ' γ σ' σ hφ hγ' hγ hp hσ
      refine hsmooth V φ γ' γ σ' σ hφ hγ' hγ fun v => ?_
      obtain ⟨Ψ, -, hΨ⟩ := hex (φ v) _ _ (hp v)
      rw [hΨ, ← hσ v Ψ ((key _ _ _ _ (hp v)).2 hΨ)]
      rfl
    · intro φ γ' γ hγ' hγ hp a b T T' Ψa Ψb hT hT' ha hb
      refine hinj fun x => ?_
      have := htrans φ γ' γ hγ' hγ hp a b T T' hT hT' x _ ((key _ _ _ _ (hp a)).1 ha x)
      rw [(key _ _ _ _ (hp b)).1 hb] at this
      exact this

end ChernSimons
