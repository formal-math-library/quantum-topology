/-
The second Chern class of a complex vector bundle of rank four from three sections.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.QuotientSection
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ThomFrame
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The second Chern class from three sections

Let `V` be a complex vector bundle of rank four with continuous sections `s₁`, `s₂`, `s₃` of which
the first two are independent everywhere and all three on a set `A`.  The second Chern class of `V`
comes from a class relative to `A`: the obstruction to the independence of the three sections.
Where `V` has a frame `(s₁, s₂, t₀, t₁)`, this class is the pull-back of the class of the complex
orientation of `ℂ²` along the coefficients of `s₃` at `t₀` and `t₁`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_relative_chernClass`.
-/

open AlgebraicTopology Bundle Bundle.canonicalQuotient Module Set

namespace ComparisonTheorems.FramingNumber

variable {X : Type} {F : Type} {V : X → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]

/-- Vectors independent together with `v` are independent modulo `v`. -/
theorem linearIndependent_mkQ {n : ℕ} (p : nonzeroVectors F V) {w : Fin n → V p.1.proj}
    {w' : Fin n → Fiber F V p} (h : LinearIndependent ℂ (Matrix.vecCons p.1.snd w))
    (hw : ∀ i, w' i = mkQ p (w i)) : LinearIndependent ℂ w' := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h0 : mkQ p (∑ i, c i • w i) = 0 := by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, hw]).trans hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((mkQ_eq_zero_iff p _).1 h0)
  refine Fintype.linearIndependent_iff.1 h (Matrix.vecCons (-a) c) ?_ i.succ
  rw [Fin.sum_univ_succ]
  simp [← ha]

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]

/-- **The second Chern class from three sections.**  If `s₁` and `s₂` are independent everywhere and
`s₁`, `s₂`, `s₃` on `A`, the second Chern class comes from a class relative to `A`.  Along a map `g`
with a frame `(s₁, s₂, t₀, t₁)` this class is the pull-back of the class of the complex orientation
of `ℂ²` along the coefficients of `s₃` at `t₀` and `t₁`. -/
theorem exists_relative_chernClass (hF : finrank ℂ F = 4) {c : singularCohomologyB ℤ X ℤ 4}
    (hc : IsChernClass F V 2 c) {s₁ s₂ s₃ : ∀ x, V x}
    (h₁ : Continuous fun x => (⟨x, s₁ x⟩ : TotalSpace F V))
    (h₂ : Continuous fun x => (⟨x, s₂ x⟩ : TotalSpace F V))
    (h₃ : Continuous fun x => (⟨x, s₃ x⟩ : TotalSpace F V))
    (hli : ∀ x, LinearIndependent ℂ ![s₁ x, s₂ x]) {A : Set X}
    (hA : ∀ x ∈ A, LinearIndependent ℂ ![s₁ x, s₂ x, s₃ x]) :
    ∃ e : relativeCohomology ℤ X ℤ A 4, relativeCohomology.forget ℤ X ℤ A 4 e = c ∧
      ∀ {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {S : Set Y} (hg : MapsTo g S A)
        (t : Fin 2 → ∀ y, V (g y))
        (_ : ∀ i, Continuous fun y => (⟨g y, t i y⟩ : TotalSpace F V))
        (_ : ∀ y, LinearIndependent ℂ ![s₁ (g y), s₂ (g y), t 0 y, t 1 y])
        (f : C(Y, Fin 2 → ℂ)) (hf : MapsTo f S {0}ᶜ) (a b : Y → ℂ)
        (_ : ∀ y, s₃ (g y) =
          f y 0 • t 0 y + f y 1 • t 1 y + (a y • s₁ (g y) + b y • s₂ (g y))),
        relativeCohomology.map ℤ ℤ 4 g hg e =
          relativeCohomology.map ℤ ℤ 4 f hf (relativeCohomology.complexGenerator 2) := by
  obtain ⟨k, hk, hc⟩ : ∃ k, finrank ℂ F = 2 + k ∧ IsChernClassOfCorank k F V 2 c :=
    hc.resolve_right fun h => by omega
  obtain rfl : k = 2 := by omega
  obtain ⟨c₀, ⟨c₁, ⟨hfin, u, hu, hu'⟩, hc₁⟩, hc₀⟩ := hc
  have h0₁ : ∀ x, s₁ x ≠ 0 := fun x => (hli x).ne_zero 0
  let σ₁ : C(X, nonzeroVectors F V) := nonzeroMap id s₁ h₁ h0₁
  have hq₂ : Continuous fun x => (⟨σ₁ x, mkQ (σ₁ x) (s₂ x)⟩ :
      TotalSpace (ModelFiber F) (Fiber F V)) := continuous_mkQ h₁ h0₁ h₂
  have hq₃ : Continuous fun x => (⟨σ₁ x, mkQ (σ₁ x) (s₃ x)⟩ :
      TotalSpace (ModelFiber F) (Fiber F V)) := continuous_mkQ h₁ h0₁ h₃
  have h0₂ : ∀ x, mkQ (σ₁ x) (s₂ x) ≠ 0 := fun x =>
    (linearIndependent_mkQ (σ₁ x) (w := ![s₂ x]) (w' := ![mkQ (σ₁ x) (s₂ x)]) (hli x)
      fun i => by fin_cases i; rfl).ne_zero 0
  let σ₂ : C(X, nonzeroVectors (ModelFiber F) (Fiber F V)) :=
    nonzeroMap σ₁ (fun x => mkQ (σ₁ x) (s₂ x)) hq₂ h0₂
  let σ₃ : C(X, TotalSpace (ModelFiber (ModelFiber F)) (Fiber (ModelFiber F) (Fiber F V))) :=
    ⟨fun x => ⟨σ₂ x, mkQ (σ₂ x) (mkQ (σ₁ x) (s₃ x))⟩, continuous_mkQ hq₂ h0₂ hq₃⟩
  have hσ₃ : MapsTo σ₃ A (nonzeroVectors _ _) := fun x hx =>
    (linearIndependent_mkQ (σ₂ x) (w := ![mkQ (σ₁ x) (s₃ x)])
      (w' := ![mkQ (σ₂ x) (mkQ (σ₁ x) (s₃ x))])
      (linearIndependent_mkQ (σ₁ x) (w := ![s₂ x, s₃ x])
        (w' := ![mkQ (σ₁ x) (s₂ x), mkQ (σ₁ x) (s₃ x)]) (hA x hx)
        fun i => by fin_cases i <;> rfl) fun i => by fin_cases i; rfl).ne_zero 0
  refine ⟨relativeCohomology.map ℤ ℤ 4 σ₃ hσ₃ u, ?_, ?_⟩
  · refine (relativeCohomology.forget_map ℤ ℤ 4 σ₃ hσ₃ u).trans ?_
    have h3 : singularCohomologyB.map ℤ ℤ 4 σ₂ c₁ =
        singularCohomologyB.map ℤ ℤ 4 σ₃ (relativeCohomology.forget ℤ _ ℤ _ 4 u) :=
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 4 ⟨π _ _, _⟩ σ₃) c₁).trans
        (congrArg (singularCohomologyB.map ℤ ℤ 4 σ₃) ((hu' c₁).2 rfl))
    have h2 : singularCohomologyB.map ℤ ℤ 4 σ₁ c₀ = singularCohomologyB.map ℤ ℤ 4 σ₂ c₁ :=
      (LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 4 (nonzeroProjection _ _) σ₂) c₀).trans
        (congrArg (singularCohomologyB.map ℤ ℤ 4 σ₂) ((hc₁ c₀).2 rfl))
    have h1 : c = singularCohomologyB.map ℤ ℤ 4 σ₁ c₀ :=
      (LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) c).symm.trans
        ((LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 4 (nonzeroProjection F V) σ₁)
          c).trans (congrArg (singularCohomologyB.map ℤ ℤ 4 σ₁) ((hc₀ c).2 rfl)))
    exact (h1.trans (h2.trans h3)).symm
  · intro Y _ g S hg t ht hlt f hf a b hs
    have hc₂ : ∀ w : ∀ y, V (g y), (Continuous fun y => (⟨g y, w y⟩ : TotalSpace F V)) →
        Continuous fun y => (⟨σ₁ (g y), mkQ (σ₁ (g y)) (w y)⟩ :
          TotalSpace (ModelFiber F) (Fiber F V)) := fun w hw =>
      continuous_mkQ (g := g) (v := fun y => s₁ (g y)) (h₁.comp g.continuous)
        (fun y => h0₁ (g y)) hw
    have hc₃ : ∀ i, Continuous fun y => (⟨σ₂ (g y), mkQ (σ₂ (g y)) (mkQ (σ₁ (g y)) (t i y))⟩ :
        TotalSpace (ModelFiber (ModelFiber F)) (Fiber (ModelFiber F) (Fiber F V))) := fun i =>
      continuous_mkQ (g := fun y => σ₁ (g y)) (v := fun y => mkQ (σ₁ (g y)) (s₂ (g y)))
        (hq₂.comp g.continuous) (fun y => h0₂ (g y)) (hc₂ (t i) (ht i))
    have hli₃ : ∀ y, LinearIndependent ℂ fun i => mkQ (σ₂ (g y)) (mkQ (σ₁ (g y)) (t i y)) :=
      fun y => linearIndependent_mkQ (σ₂ (g y)) (w := fun i => mkQ (σ₁ (g y)) (t i y))
        (linearIndependent_mkQ (σ₁ (g y)) (w := ![s₂ (g y), t 0 y, t 1 y]) (hlt y)
          fun i => by fin_cases i <;> rfl) fun i => rfl
    refine (relativeCohomology.map_map ℤ ℤ 4 σ₃ g hσ₃ hg u (hσ₃.comp hg)).trans
      (((hu u).2 rfl).map_eq (m := 1) hfin (σ₂.continuous.comp g.continuous) hc₃ hli₃ f hf
        (σ₃.comp g) (fun y => ?_) (hσ₃.comp hg))
    refine congrArg (TotalSpace.mk (σ₂ (g y))) ?_
    let L : V (g y) →ₗ[ℂ] Fiber (ModelFiber F) (Fiber F V) (σ₂ (g y)) :=
      (mkQ (σ₂ (g y))).comp (mkQ (σ₁ (g y)))
    have hL₁ : L (s₁ (g y)) = 0 := (congrArg (mkQ (σ₂ (g y))) ((mkQ_eq_zero_iff (σ₁ (g y)) _).2
      (Submodule.mem_span_singleton_self _))).trans (map_zero _)
    have hL₂ : L (s₂ (g y)) = 0 :=
      (mkQ_eq_zero_iff (σ₂ (g y)) _).2 (Submodule.mem_span_singleton_self _)
    change L (s₃ (g y)) = ∑ i, f y i • L (t i y)
    rw [hs, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hL₁, hL₂, smul_zero,
      smul_zero, add_zero, add_zero, Fin.sum_univ_two]

end ComparisonTheorems.FramingNumber
