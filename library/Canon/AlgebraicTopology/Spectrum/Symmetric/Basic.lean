import Canon.Topology.Category.CompactlyGenerated
import Mathlib.Algebra.Group.End
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.ProperSpace


open Topology Filter Set OnePoint

universe u

namespace Equiv.Perm

def coordAct (n : ℕ) : Perm (Fin n) →* ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) where
  toFun γ := (Homeomorph.piCongrLeft (Y := fun _ => ℝ) γ.symm).symm
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

def blockSum (n m : ℕ) : Perm (Fin n) × Perm (Fin m) →* Perm (Fin (n + m)) :=
  (finSumFinEquiv.permCongrHom : Perm (Fin n ⊕ Fin m) ≃* Perm (Fin (n + m))).toMonoidHom.comp
    (sumCongrHom (Fin n) (Fin m))

def blockShuffle (n m : ℕ) : Perm (Fin (n + m)) :=
  (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n))

end Equiv.Perm

namespace OnePoint

abbrev sphere (n : ℕ) : Type := OnePoint (Fin n → ℝ)

def sphereAct (n : ℕ) : Equiv.Perm (Fin n) →* (sphere n ≃ₜ sphere n) where
  toFun γ := (Equiv.Perm.coordAct n γ).onePointCongr
  map_one' := Homeomorph.ext fun p => by cases p <;> rfl
  map_mul' _ _ := Homeomorph.ext fun p => by cases p <;> rfl

def sphereSmash (n m : ℕ) : C(sphere n × sphere m, sphere (n + m)) where
  toFun p := p.1.elim ∞ fun a => p.2.elim ∞ fun b =>
    ((Fin.appendHomeomorph (X := ℝ) n m (a, b) : Fin (n + m) → ℝ) : sphere (n + m))
  continuous_toFun := by
    set e := Fin.appendHomeomorph (X := ℝ) n m
    rw [continuous_iff_continuousAt]
    rintro ⟨p, q⟩
    induction p using OnePoint.rec with
    | infty =>
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
      have hK := (hs.2.image e.symm.continuous).image continuous_fst
      filter_upwards [prod_mem_nhds (hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩) univ_mem]
      rintro ⟨p', q'⟩ ⟨hp, -⟩
      induction p' using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe a => induction q' using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe b =>
          refine Or.inl ⟨e (a, b), fun hs' => ?_, rfl⟩
          obtain ⟨a', ha', h⟩ | h := hp
          · exact ha' (by rw [coe_injective h]; exact ⟨_, ⟨_, hs', e.symm_apply_apply _⟩, rfl⟩)
          · exact coe_ne_infty a h
    | coe a₀ => induction q using OnePoint.rec with
      | infty =>
        refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
        have hK := (hs.2.image e.symm.continuous).image continuous_snd
        filter_upwards [prod_mem_nhds univ_mem (hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩)]
        rintro ⟨p', q'⟩ ⟨-, hq⟩
        induction p' using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe a => induction q' using OnePoint.rec with
          | infty => exact Or.inr rfl
          | coe b =>
            refine Or.inl ⟨e (a, b), fun hs' => ?_, rfl⟩
            obtain ⟨b', hb', h⟩ | h := hq
            · exact hb' (by rw [coe_injective h]; exact ⟨_, ⟨_, hs', e.symm_apply_apply _⟩, rfl⟩)
            · exact coe_ne_infty b h
      | coe b₀ =>
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff
          (x := (a₀, b₀))).1 (continuous_coe.comp e.continuous).continuousAt

end OnePoint

def SymmetricSpectrum.iterStructureMap {X : ℕ → Type u} (base : ∀ n, X n)
    (σ : ∀ n, X n → sphere 1 → X (n + 1)) (n : ℕ) : ∀ m, X n → sphere m → X (n + m)
  | 0, x, p => p.elim (base n) fun _ => x
  | m + 1, x, p => p.elim (base (n + m + 1)) fun v =>
      σ (n + m) (iterStructureMap base σ n m x ((Fin.init v : Fin m → ℝ) : sphere m))
        ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)

structure SymmetricSpectrum where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  cg : ∀ n, CompactlyGeneratedSpace (X n)
  wh : ∀ n (K : CompHaus.{u}) (f : C(K, X n)), IsClosed (range f)
  base : ∀ n, X n
  act : ∀ n, Equiv.Perm (Fin n) →* (X n ≃ₜ X n)
  act_base : ∀ n γ, act n γ (base n) = base n
  σ : ∀ n, X n → sphere 1 → X (n + 1)
  kcont_σ : ∀ n, KContinuous.{u} fun p : X n × sphere 1 => σ n p.1 p.2
  σ_base : ∀ n t, σ n (base n) t = base (n + 1)
  σ_infty : ∀ n x, σ n x ∞ = base (n + 1)
  equivariant : ∀ n m (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) x p,
    SymmetricSpectrum.iterStructureMap base σ n m (act n γ x) (sphereAct m τ p) =
      act (n + m) (Equiv.Perm.blockSum n m (γ, τ))
        (SymmetricSpectrum.iterStructureMap base σ n m x p)

attribute [instance] SymmetricSpectrum.top

structure SymmetricRingSpectrum where
  R : ℕ → Type u
  [top : ∀ n, TopologicalSpace (R n)]
  cg : ∀ n, CompactlyGeneratedSpace (R n)
  wh : ∀ n (K : CompHaus.{u}) (f : C(K, R n)), IsClosed (range f)
  base : ∀ n, R n
  act : ∀ n, Equiv.Perm (Fin n) →* (R n ≃ₜ R n)
  act_base : ∀ n γ, act n γ (base n) = base n
  μ : ∀ n m k, n + m = k → R n → R m → R k
  kcont_μ : ∀ n m k h, KContinuous.{u} fun p : R n × R m => μ n m k h p.1 p.2
  μ_base_left : ∀ n m k h y, μ n m k h (base n) y = base k
  μ_base_right : ∀ n m k h x, μ n m k h x (base m) = base k
  μ_equivariant : ∀ n m k (h : n + m = k) γ τ x y, μ n m k h (act n γ x) (act m τ y) =
    act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ))) (μ n m k h x y)
  ι₀ : C(sphere 0, R 0)
  ι₁ : C(sphere 1, R 1)
  ι₀_infty : ι₀ ∞ = base 0
  ι₁_infty : ι₁ ∞ = base 1
  μ_assoc : ∀ n m p x y z, μ (n + m) p (n + m + p) rfl (μ n m (n + m) rfl x y) z =
    μ n (m + p) (n + m + p) (Nat.add_assoc n m p).symm x (μ m p (m + p) rfl y z)
  μ_unit_left : ∀ n x, μ 0 n n (Nat.zero_add n) (ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) x = x
  μ_unit_right : ∀ n x, μ n 0 n rfl x (ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) = x
  μ_central : ∀ n x t, act (n + 1) (Equiv.Perm.blockShuffle n 1) (μ n 1 (n + 1) rfl x (ι₁ t)) =
    μ 1 n (n + 1) (Nat.add_comm 1 n) (ι₁ t) x

attribute [instance] SymmetricRingSpectrum.top
