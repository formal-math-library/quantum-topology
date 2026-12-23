import Canon.Bridge.Proofs.Waldhausen.Basic

/-!
# Layers split by a surface

A layer is cut out of a three-manifold by two regular functions `f₀`, `f₂` with
`{0 ≤ f₀} ⊆ {0 < h}` and `{0 ≤ h} ⊆ {0 < f₂}`: it is the set `f₀ ≤ 0 ≤ f₂`, and the surface
`h = 0` splits it into a lower part `f₀ ≤ 0 ≤ h` and an upper part `h ≤ 0 ≤ f₂`.  A splitting of
the whole manifold is the layer of `f₀ = -1` and `f₂ = 1`.

* `WaldhausenSphere.IsLayer f₀ h f₂`, `WaldhausenSphere.lower`, `WaldhausenSphere.upper`,
  `WaldhausenSphere.body`.
* `WaldhausenSphere.HasPair f₀ h f₂`: disjoint essential curves null in opposite parts.
* `WaldhausenSphere.InjectsIn f A`: loops of `f = 0` null in `A` are null in `f = 0`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Smooth functions regular on their zero sets, each with its closed positive side inside the
open one of the next. -/
structure IsLayer (f₀ h f₂ : N → ℝ) : Prop where
  contMDiff₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  contMDiff₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂
  regular₀ : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  regular₂ : ∀ x, f₂ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₂ x ≠ 0
  pos_of_nonneg₀ : ∀ x, 0 ≤ f₀ x → 0 < h x
  pos_of_nonneg : ∀ x, 0 ≤ h x → 0 < f₂ x

/-- The part of a layer between its first boundary and the surface. -/
def lower (f₀ h : N → ℝ) : Set N := {x | f₀ x ≤ 0 ∧ 0 ≤ h x}

/-- The part of a layer between the surface and its second boundary. -/
def upper (h f₂ : N → ℝ) : Set N := {x | h x ≤ 0 ∧ 0 ≤ f₂ x}

/-- The whole of a layer. -/
def body (f₀ f₂ : N → ℝ) : Set N := {x | f₀ x ≤ 0 ∧ 0 ≤ f₂ x}

/-- Disjoint essential curves of the surface bound discs in the lower and in the upper part. -/
def HasPair (f₀ h f₂ : N → ℝ) : Prop :=
  ∃ a b : Band h, a.IsEssential ∧ b.IsEssential ∧ a.IsNullIn (lower f₀ h) ∧
    b.IsNullIn (upper h f₂) ∧ Disjoint a.core b.core

/-- Loops of the level `f = 0` bounding singular discs in `A` are null-homotopic in the level. -/
def InjectsIn (f : N → ℝ) (A : Set N) : Prop :=
  ∀ (F : ℂ → N) (γ : C(Circle, {x // f x = 0})), ContinuousOn F (closedBall 0 1) →
    MapsTo F (closedBall 0 1) A → (∀ z : Circle, (γ z : N) = F z) → γ.Nullhomotopic

variable {f₀ h f₂ : N → ℝ}

/-- Reversing all signs turns a layer over, exchanging its parts. -/
theorem IsLayer.neg (hl : IsLayer f₀ h f₂) :
    IsLayer (fun x => -f₂ x) (fun x => -h x) (fun x => -f₀ x) where
  contMDiff₀ := hl.contMDiff₂.neg
  contMDiff := hl.contMDiff.neg
  contMDiff₂ := hl.contMDiff₀.neg
  regular₀ x hx hd := hl.regular₂ x (neg_eq_zero.1 hx)
    (neg_eq_zero.1 ((mfderiv_neg (f := f₂) (x := x)).symm.trans hd))
  regular x hx hd := hl.regular x (neg_eq_zero.1 hx)
    (neg_eq_zero.1 ((mfderiv_neg (f := h) (x := x)).symm.trans hd))
  regular₂ x hx hd := hl.regular₀ x (neg_eq_zero.1 hx)
    (neg_eq_zero.1 ((mfderiv_neg (f := f₀) (x := x)).symm.trans hd))
  pos_of_nonneg₀ x hx := neg_pos.2 (not_le.1 fun h0 => (hl.pos_of_nonneg x h0).not_ge
    (neg_nonneg.1 hx))
  pos_of_nonneg x hx := neg_pos.2 (not_le.1 fun h0 => (hl.pos_of_nonneg₀ x h0).not_ge
    (neg_nonneg.1 hx))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The lower part of the reversed layer is the upper part. -/
theorem lower_neg (h f₂ : N → ℝ) :
    lower (fun x => -f₂ x) (fun x => -h x) = upper h f₂ := by
  ext x
  simp [lower, upper, and_comm]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The upper part of the reversed layer is the lower part. -/
theorem upper_neg (f₀ h : N → ℝ) :
    upper (fun x => -h x) (fun x => -f₀ x) = lower f₀ h := by
  ext x
  simp [lower, upper, and_comm]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The reversed layer has the same points. -/
theorem body_neg (f₀ f₂ : N → ℝ) : body (fun x => -f₂ x) (fun x => -f₀ x) = body f₀ f₂ := by
  ext x
  simp [body, and_comm]

/-- A splitting of the whole manifold is weakly reducible when its layer has a pair. -/
theorem hasPair_const_iff :
    HasPair (fun _ => -1) h (fun _ => 1) ↔ IsWeaklyReducible h := by
  simp [HasPair, IsWeaklyReducible, lower, upper]

end WaldhausenSphere
