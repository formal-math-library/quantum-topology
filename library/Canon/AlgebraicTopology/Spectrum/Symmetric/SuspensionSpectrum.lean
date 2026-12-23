import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.Finsupp.Defs

open CategoryTheory MonoidalCategory OnePoint Topology

universe u v w v₁ u₁ u₂

namespace Equiv.Perm

/-- The shuffle `χ_{m,n} ∈ Σ_{m+n}` transported to `Σ_k` along `m + n = k`.
See more: Schwede, Symmetric spectra, Example 3.45.
Catalogue: ht-con-opposite-ring-2. -/
def blockShuffleTo (m n k : ℕ) (h : m + n = k) : Perm (Fin k) :=
  (finCongr h).permCongr (blockShuffle m n)

end Equiv.Perm

namespace SymmetricRingSpectrum

open Equiv.Perm

/-- Transport of a point of `Sᵃ` to `Sᵇ` along `a = b`.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
private def sphereCast {a b : ℕ} (h : a = b) (x : sphere a) : sphere b := cast (congrArg sphere h) x

/-- The multiplication `μₙ,ₘ : Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ = Sᵏ` of the sphere ring spectrum,
`sphereSmash n m` transported along `n + m = k`.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
private noncomputable def sphereMul (n m k : ℕ) (h : n + m = k) (x : sphere n) (y : sphere m) :
    sphere k :=
  sphereCast h (sphereSmash n m (x, y))

/-- The symmetric sphere spectrum `S`: `Sₙ = Sⁿ` (`OnePoint.sphere n`) with `Σn` permuting
coordinates, multiplication the canonical homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ` (concatenation of
coordinates, `sphereSmash`) and both unit maps `ι₀`, `ι₁` the identity. It is commutative
(`op` of it has the same multiplication, see the sanity module).
See more: Schwede, Symmetric spectra, Example 1.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereSpectrum : SymmetricRingSpectrum.{0} where
  R := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  μ := sphereMul
  kcont_μ n m k h := by
    subst h
    exact Continuous.continuousGeneratedBy (sphereSmash n m).continuous
  μ_base_left n m k h y := by
    subst h
    rfl
  μ_base_right n m k h x := by
    subst h
    cases x <;> rfl
  μ_equivariant n m k h γ τ x y := by
    subst h
    have hL (j : Fin n) : (blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
        Fin.castAdd m (γ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (j : Fin m) : (blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
        Fin.natAdd n (τ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe b =>
        show ((Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) : Fin (n + m) → ℝ) :
          sphere (n + m)) = (((fun i => Fin.append a b ((blockSum n m (γ, τ)).symm i)) :
            Fin (n + m) → ℝ) : sphere (n + m))
        refine congrArg OnePoint.some (funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)
        · rw [Fin.append_left, hL, Fin.append_left]
        · rw [Fin.append_right, hR, Fin.append_right]
  ι₀ := ContinuousMap.id _
  ι₁ := ContinuousMap.id _
  ι₀_infty := rfl
  ι₁_infty := rfl
  μ_assoc n m p x y z := by
    have hc (n m k : ℕ) (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
        sphereMul n m k h (a : sphere n) (b : sphere m) =
          ((fun i => Fin.append a b (Fin.cast h.symm i) : Fin k → ℝ) : sphere k) := by
      subst h
      rfl
    have hl (n m k : ℕ) (h : n + m = k) (y : sphere m) : sphereMul n m k h ∞ y = ∞ := by
      subst h
      rfl
    have hr (n m k : ℕ) (h : n + m = k) (x : sphere n) : sphereMul n m k h x ∞ = ∞ := by
      subst h
      cases x <;> rfl
    induction x using OnePoint.rec with
    | infty => rw [hl, hl, hl]
    | coe a =>
      induction y using OnePoint.rec with
      | infty => rw [hr, hl, hl, hr]
      | coe b =>
        induction z using OnePoint.rec with
        | infty => rw [hr, hr, hr]
        | coe c =>
          rw [hc, hc, hc, hc]
          congr 1
          funext i
          simp only [Fin.cast_eq_self]
          rw [Fin.append_assoc]
          rfl
  μ_unit_left n x := by
    have hc (n m k : ℕ) (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
        sphereMul n m k h (a : sphere n) (b : sphere m) =
          ((fun i => Fin.append a b (Fin.cast h.symm i) : Fin k → ℝ) : sphere k) := by
      subst h
      rfl
    have hl (n m k : ℕ) (h : n + m = k) (y : sphere m) : sphereMul n m k h ∞ y = ∞ := by
      subst h
      rfl
    have hr (n m k : ℕ) (h : n + m = k) (x : sphere n) : sphereMul n m k h x ∞ = ∞ := by
      subst h
      cases x <;> rfl
    induction x using OnePoint.rec with
    | infty => exact hr _ _ _ _ _
    | coe b =>
      show sphereMul 0 n n _ ((0 : Fin 0 → ℝ) : sphere 0) (b : sphere n) = _
      rw [hc]
      congr 1
      funext i
      rw [Fin.append_left_nil _ _ rfl]
      rfl
  μ_unit_right n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      show Fin.append a (0 : Fin 0 → ℝ) i = a i
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  μ_central n x t := by
    have hc (n m k : ℕ) (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
        sphereMul n m k h (a : sphere n) (b : sphere m) =
          ((fun i => Fin.append a b (Fin.cast h.symm i) : Fin k → ℝ) : sphere k) := by
      subst h
      rfl
    have hl (n m k : ℕ) (h : n + m = k) (y : sphere m) : sphereMul n m k h ∞ y = ∞ := by
      subst h
      rfl
    have hr (n m k : ℕ) (h : n + m = k) (x : sphere n) : sphereMul n m k h x ∞ = ∞ := by
      subst h
      cases x <;> rfl
    induction x using OnePoint.rec with
    | infty => exact (hr _ _ _ _ _).symm
    | coe a =>
      induction t using OnePoint.rec with
      | infty => exact (hl _ _ _ _ _).symm
      | coe c =>
        show sphereAct (n + 1) (blockShuffle n 1) (sphereMul n 1 (n + 1) rfl (a : sphere n)
          (c : sphere 1)) = sphereMul 1 n (n + 1) _ (c : sphere 1) (a : sphere n)
        rw [hc, hc]
        refine congrArg OnePoint.some (funext fun i => ?_)
        show Fin.append a c (Fin.cast rfl ((blockShuffle n 1).symm i)) = _
        obtain ⟨j, rfl⟩ := (blockShuffle n 1).surjective i
        rw [Equiv.symm_apply_apply]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply,
            Fin.cast_eq_self, Fin.append_left]
          rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
            (Fin.natAdd 1 j)) = Fin.natAdd 1 j from Fin.ext rfl, Fin.append_right]
        · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply,
            Fin.cast_eq_self, Fin.append_right]
          rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
            (Fin.castAdd n j)) = Fin.castAdd n j from Fin.ext rfl, Fin.append_left]

/-- The opposite ring spectrum `R^op`: the same levels, actions and units, and
`μ^op_{n,m}(x, y) = χ_{m,n} · μ_{m,n}(y, x)` (twist, multiply, shuffle).
See more: Schwede, Symmetric spectra, Example 3.45.
Catalogue: ht-con-opposite-ring-2. -/
noncomputable def op (R : SymmetricRingSpectrum.{u}) : SymmetricRingSpectrum.{u} where
  R := R.R
  top := R.top
  cg := R.cg
  wh := R.wh
  base := R.base
  act := R.act
  act_base := R.act_base
  μ n m k h x y :=
    R.act k (blockShuffleTo m n k ((Nat.add_comm m n).trans h))
      (R.μ m n k ((Nat.add_comm m n).trans h) y x)
  kcont_μ n m k h := ContinuousGeneratedBy.comp
    (Continuous.continuousGeneratedBy (R.act k _).continuous)
    (ContinuousGeneratedBy.comp (R.kcont_μ m n k ((Nat.add_comm m n).trans h))
      (Continuous.continuousGeneratedBy continuous_swap))
  μ_base_left n m k h y := by
    rw [R.μ_base_right, R.act_base]
  μ_base_right n m k h x := by
    rw [R.μ_base_left, R.act_base]
  μ_equivariant n m k h γ τ x y := by
    have hv (a b : ℕ) (i : Fin (a + b)) :
        (blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      obtain ⟨i, hi⟩ := i
      simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    have hT (a b k : ℕ) (h : a + b = k) (i : Fin k) :
        (blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, hv]
    have hS {a b : ℕ} (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin (a + b)) :
        (blockSum a b (γ, τ) i : ℕ) = if h : (i : ℕ) < a then (γ ⟨i, h⟩ : ℕ)
          else a + τ ⟨i - a, by have := i.isLt; omega⟩ := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply,
          Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
      · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply,
          Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
          Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, add_lt_iff_neg_left,
          not_lt_zero, ↓reduceDIte, Nat.add_left_cancel_iff]
        exact congrArg (fun j => (τ j : ℕ)) (Fin.ext (Nat.add_sub_cancel_left a j).symm)
    rw [R.μ_equivariant m n k _ τ γ y x, ← Homeomorph.mul_apply, ← Homeomorph.mul_apply,
      ← map_mul, ← map_mul]
    refine congrArg (fun P => R.act k P _) (Equiv.ext fun i => ?_)
    obtain ⟨j, rfl⟩ := (finCongr ((Nat.add_comm m n).trans h)).surjective i
    refine Fin.addCases (fun a => Fin.ext ?_) (fun b => Fin.ext ?_) j
    all_goals simp only [finCongr_apply, coe_mul, Function.comp_apply, Equiv.permCongr_apply,
      finCongr_symm, Fin.cast_cast, Fin.cast_eq_self, hT, Fin.val_cast, hS, Fin.val_castAdd,
      Fin.val_natAdd, Fin.is_lt, ↓reduceDIte, Fin.eta, ↓reduceIte, add_lt_iff_neg_right,
      add_lt_iff_neg_left, not_lt_zero, add_tsub_cancel_right, add_tsub_cancel_left]
    all_goals omega
  ι₀ := R.ι₀
  ι₁ := R.ι₁
  ι₀_infty := R.ι₀_infty
  ι₁_infty := R.ι₁_infty
  μ_assoc n m p x y z := by
    have hv (a b : ℕ) (i : Fin (a + b)) :
        (blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      obtain ⟨i, hi⟩ := i
      simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    have hT (a b k : ℕ) (h : a + b = k) (i : Fin k) :
        (blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, hv]
    have hS {a b : ℕ} (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin (a + b)) :
        (blockSum a b (γ, τ) i : ℕ) = if h : (i : ℕ) < a then (γ ⟨i, h⟩ : ℕ)
          else a + τ ⟨i - a, by have := i.isLt; omega⟩ := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply,
          Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
      · simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply,
          Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
          Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, add_lt_iff_neg_left,
          not_lt_zero, ↓reduceDIte, Nat.add_left_cancel_iff]
        exact congrArg (fun j => (τ j : ℕ)) (Fin.ext (Nat.add_sub_cancel_left a j).symm)
    have μ_assoc' {n m p a b c : ℕ} (ha : n + m = a) (hb : m + p = b) (hc : a + p = c)
        (hc' : n + b = c) (x : R.R n) (y : R.R m) (z : R.R p) :
        R.μ a p c hc (R.μ n m a ha x y) z = R.μ n b c hc' x (R.μ m p b hb y z) := by
      subst ha hb hc
      exact R.μ_assoc n m p x y z
    have e1 := R.μ_equivariant p (n + m) (n + m + p) (by omega) 1
      (blockShuffleTo m n (n + m) (Nat.add_comm m n)) z (R.μ m n (n + m) (Nat.add_comm m n) y x)
    have e2 := R.μ_equivariant (m + p) n (n + m + p) (by omega)
      (blockShuffleTo p m (m + p) (Nat.add_comm p m)) 1 (R.μ p m (m + p) (Nat.add_comm p m) z y) x
    rw [map_one, Homeomorph.one_apply] at e1 e2
    rw [e1, e2, μ_assoc' (Nat.add_comm p m) (Nat.add_comm m n) (by omega) (by omega) z y x,
      ← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul]
    refine congrArg (fun P => R.act _ P _) (Equiv.ext fun i => Fin.ext ?_)
    have hi := i.isLt
    simp only [Equiv.Perm.mul_apply, hT, Equiv.permCongr_apply, finCongr_apply,
      finCongr_symm, Fin.val_cast, hS, Equiv.Perm.one_apply]
    split_ifs <;> omega
  μ_unit_left n x := by
    have hv (a b : ℕ) (i : Fin (a + b)) :
        (blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      obtain ⟨i, hi⟩ := i
      simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    have hT (a b k : ℕ) (h : a + b = k) (i : Fin k) :
        (blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, hv]
    rw [R.μ_unit_right, show blockShuffleTo n 0 n (Nat.add_zero n) = 1 from
      Equiv.ext fun i => Fin.ext (by simp only [hT, Fin.is_lt, ↓reduceIte, add_zero, coe_one,
        id_eq]), map_one, Homeomorph.one_apply]
  μ_unit_right n x := by
    have hv (a b : ℕ) (i : Fin (a + b)) :
        (blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      obtain ⟨i, hi⟩ := i
      simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    have hT (a b k : ℕ) (h : a + b = k) (i : Fin k) :
        (blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, hv]
    rw [R.μ_unit_left, show blockShuffleTo 0 n n (Nat.zero_add n) = 1 from
      Equiv.ext fun i => Fin.ext (by simp only [hT, not_lt_zero, ↓reduceIte, tsub_zero, coe_one,
        id_eq]), map_one, Homeomorph.one_apply]
  μ_central n x t := by
    have hv (a b : ℕ) (i : Fin (a + b)) :
        (blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      obtain ⟨i, hi⟩ := i
      simp only [blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    have hT (a b k : ℕ) (h : a + b = k) (i : Fin k) :
        (blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
      simp only [blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.val_cast, hv]
    rw [← R.μ_central n x t, ← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul,
      ← map_mul]
    refine congrArg (fun P => R.act (n + 1) P _) (Equiv.ext fun i => Fin.ext ?_)
    have hi := i.isLt
    simp only [Equiv.Perm.mul_apply, hT, hv]
    split_ifs <;> omega

end SymmetricRingSpectrum

section Simplicial

open CartesianMonoidalCategory Opposite Simplicial

namespace SSet

/-- The `k`-simplices of `L ⊗ Δ[1]ⁿ` collapsed in `L ∧ (Δ[1]/∂Δ[1])^∧n`, those with
the basepoint in the first factor or some coordinate in `∂Δ[1]`.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def smashCubeBad (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Set (L.obj k × (Fin n → Δ[1].obj k)) :=
  {p | p.1 = ℓ.app k PUnit.unit ∨ ∃ i, p.2 i ∈ (∂Δ[1]).obj k}

/-- The pointed simplicial set `L ∧ (Δ[1]/∂Δ[1])^∧n`, with `k`-simplices the pairs
`(x, v) ∈ Lₖ × Δ[1]ₖⁿ` modulo collapsing `smashCubeBad` to the basepoint.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def smashCube (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) : SSet.{u} where
  obj k := Quotient (Setoid.collapse (smashCubeBad L ℓ n k))
  map {k k'} θ := TypeCat.ofHom (Quotient.map (fun p => (L.map θ p.1, fun i => Δ[1].map θ (p.2 i)))
    (by
      have hb : ∀ p ∈ smashCubeBad L ℓ n k,
          (L.map θ p.1, fun i => Δ[1].map θ (p.2 i)) ∈ smashCubeBad L ℓ n k' := by
        rintro ⟨x, v⟩ (hx | ⟨i, hi⟩)
        · left
          simp only at hx ⊢
          rw [hx]
          exact (NatTrans.naturality_apply ℓ θ PUnit.unit).symm
        · exact Or.inr ⟨i, (∂Δ[1]).map θ hi⟩
      rintro p q (rfl | ⟨hp, hq⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb p hp, hb q hq⟩))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind
    simp only [TypeCat.ofHom_apply, Quotient.map_mk, Functor.map_id_apply, types_id_apply]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quotient.ind
    simp only [TypeCat.ofHom_apply, Quotient.map_mk, Functor.map_comp_apply, types_comp_apply]

/-- The basepoint of `L ∧ (Δ[1]/∂Δ[1])^∧n`, the collapsed class.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def smashCubeBase (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) : 𝟙_ SSet.{u} ⟶ smashCube L ℓ n where
  app k := TypeCat.ofHom fun _ =>
    Quotient.mk _ (ℓ.app k PUnit.unit, fun _ => stdSimplex.const 1 0 k)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ =>
    Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl (NatTrans.naturality_apply ℓ θ PUnit.unit).symm⟩)

/-- `γ ∈ Σn` permuting the circle coordinates of `L ∧ (Δ[1]/∂Δ[1])^∧n`,
`(x, v) ↦ (x, v ∘ γ⁻¹)`.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def smashCubePerm (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    smashCube L ℓ n ⟶ smashCube L ℓ n where
  app k := TypeCat.ofHom (Quotient.map (fun p => (p.1, fun i => p.2 (γ.symm i))) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hp.imp id fun ⟨i, hi⟩ => ⟨γ i, ?_⟩, hq.imp id fun ⟨i, hi⟩ => ⟨γ i, ?_⟩⟩
      all_goals simpa only [Equiv.symm_apply_apply] using hi))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind
    rfl

/-- `(L ∧ Sⁿ) ∧ S¹ → L ∧ Sⁿ⁺¹`, appending the circle coordinate, `((x, v), t) ↦ (x, v, t)`.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def smashCubeSnoc (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) :
    smashCube L ℓ n ⊗ Δ[1] ⟶ smashCube L ℓ (n + 1) where
  app k := TypeCat.ofHom fun xt => Quotient.map
    (fun p => (p.1, Fin.snoc (α := fun _ => _) p.2 xt.2)) (by
      rintro p q (rfl | ⟨hp, hq⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨hp.imp id fun ⟨i, hi⟩ => ⟨i.castSucc, ?_⟩,
          hq.imp id fun ⟨i, hi⟩ => ⟨i.castSucc, ?_⟩⟩
        all_goals simpa only [Fin.snoc_castSucc] using hi) xt.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    induction x using Quotient.ind with | _ p => ?_
    refine congrArg (Quotient.mk _) (Prod.ext rfl (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => _) (fun i => Δ[1].map θ (p.2 i)) (Δ[1].map θ t)
        (Fin.last n) = Δ[1].map θ (Fin.snoc (α := fun _ => _) p.2 t (Fin.last n))
      rw [Fin.snoc_last, Fin.snoc_last]
    · change Fin.snoc (α := fun _ => _) (fun i => Δ[1].map θ (p.2 i)) (Δ[1].map θ t)
        j.castSucc = Δ[1].map θ (Fin.snoc (α := fun _ => _) p.2 t j.castSucc)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- `f ∧ id : L ∧ Sⁿ → L' ∧ Sⁿ` for a based map `f`, `(x, v) ↦ (f x, v)`.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def smashCubeMapLeft {L L' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'} (n : ℕ)
    (f : L ⟶ L') (hf : ℓ ≫ f = ℓ') : smashCube L ℓ n ⟶ smashCube L' ℓ' n where
  app k := TypeCat.ofHom (Quotient.map (fun p => (f.app k p.1, p.2)) (by
    have hb : ∀ p ∈ smashCubeBad L ℓ n k, (f.app k p.1, p.2) ∈ smashCubeBad L' ℓ' n k := by
      rintro ⟨x, v⟩ (hx | hv)
      · left
        change x = _ at hx
        change f.app k x = ℓ'.app k PUnit.unit
        rw [hx, ← hf]
        rfl
      · exact Or.inr hv
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb p hp, hb q hq⟩))
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext (NatTrans.naturality_apply f θ p.1) rfl)

/-- The based loop simplicial set `Ω L = map_*(Δ[1]/∂Δ[1], L)`, with `k`-simplices the maps
`Δ[k] ⊗ Δ[1] → L` sending `Δ[k] ⊗ ∂Δ[1]` to the basepoint.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def loopLevel (L : SSet.{u}) (ℓ : 𝟙_ SSet.{u} ⟶ L) : SSet.{u} where
  obj k := {f : SSet.stdSimplex.obj k.unop ⊗ Δ[1] ⟶ L //
    SSet.stdSimplex.obj k.unop ◁ (∂Δ[1]).ι ≫ f = toUnit _ ≫ ℓ}
  map {k k'} θ := TypeCat.ofHom fun f => ⟨(SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1, by
    rw [whisker_exchange_assoc, f.2, comp_toUnit_assoc]⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change (SSet.stdSimplex.map (𝟙 k.unop) ▷ Δ[1]) ≫ f.1 = f.1
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{u} k.unop, id_whiskerRight,
      Category.id_comp]
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_
    change (SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ▷ Δ[1]) ≫ f.1 =
      (SSet.stdSimplex.map θ'.unop ▷ Δ[1]) ≫ (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{u}, comp_whiskerRight, Category.assoc]

/-- `Ω f : Ω L → Ω L'`, postcomposition with a based map `f`.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def loopLevelMap {L L' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'} (f : L ⟶ L')
    (hf : ℓ ≫ f = ℓ') : loopLevel L ℓ ⟶ loopLevel L' ℓ' where
  app k := TypeCat.ofHom fun g => ⟨g.1 ≫ f, by rw [← Category.assoc, g.2, Category.assoc, hf]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun g => Subtype.ext (Category.assoc _ _ _)

namespace SymmetricSpectrum

/-- The suspension spectrum `Σ^∞K` of a pointed simplicial set `(K, k₀)`: level `n` is
`K ∧ Sⁿ = K ∧ (Δ[1]/∂Δ[1])^∧n` (pairs `(x, v)`, `x ∈ Kₖ` off the basepoint, `v ∈ Δ[1]ₖⁿ` off
`∂Δ[1]`, and the basepoint), `Σn` permutes the circle coordinates and `σₙ` is the canonical
`(K ∧ Sⁿ) ∧ S¹ ≅ K ∧ Sⁿ⁺¹`, `((x, v), t) ↦ (x, v, t)`.
See more: Schwede, Symmetric spectra, Example 1.13.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-suspension-spectrum. -/
def suspensionSpectrum (K : SSet.{u}) (k₀ : 𝟙_ SSet.{u} ⟶ K) : SymmetricSpectrum.{u} where
  X := smashCube K k₀
  base := smashCubeBase K k₀
  act n :=
    have ha (γ δ : Equiv.Perm (Fin n)) :
        smashCubePerm K k₀ n δ ≫ smashCubePerm K k₀ n γ = smashCubePerm K k₀ n (γ * δ) := by
      ext k x
      induction x using Quotient.ind
      rfl
    have h1 : smashCubePerm K k₀ n 1 = 𝟙 _ := by
      ext k x
      induction x using Quotient.ind
      rfl
    { toFun γ := { hom := smashCubePerm K k₀ n γ, inv := smashCubePerm K k₀ n γ⁻¹
                   hom_inv_id := by rw [ha, inv_mul_cancel, h1]
                   inv_hom_id := by rw [ha, mul_inv_cancel, h1] }
      map_one' := Iso.ext h1
      map_mul' γ δ := Iso.ext (ha γ δ).symm }
  act_base _ _ := rfl
  σ := smashCubeSnoc K k₀
  σ_base n := by
    ext k ⟨_, t⟩
    exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
  σ_boundary n := by
    ext k ⟨x, t⟩
    induction x using Quotient.ind with | _ p => ?_
    refine Quotient.sound (Or.inr ⟨Or.inr ⟨Fin.last n, ?_⟩, Or.inl rfl⟩)
    change Fin.snoc (α := fun _ => _) p.2 t.1 (Fin.last n) ∈ _
    rw [Fin.snoc_last]
    exact t.2
  equivariant n m γ τ k x w := by
    have key : ∀ m p w, iterStructureMap (smashCubeSnoc K k₀) n k m (Quotient.mk _ p) w =
        Quotient.mk _ (p.1, Fin.append p.2 w) := by
      intro m
      induction m with
      | zero =>
        intro p w
        exact congrArg (Quotient.mk _)
          (Prod.ext rfl (funext fun i => (Fin.append_left p.2 w i).symm))
      | succ m ih =>
        intro p w
        change (smashCubeSnoc K k₀ (n + m)).app k
          (iterStructureMap (smashCubeSnoc K k₀) n k m (Quotient.mk _ p) (Fin.init w),
            w (Fin.last m)) = _
        rw [ih]
        exact congrArg (Quotient.mk _) (Prod.ext rfl ((Fin.append_snoc p.2 (Fin.init w)
          (w (Fin.last m))).symm.trans (congrArg (Fin.append p.2) (Fin.snoc_init_self w))))
    have hL (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
        Fin.castAdd m (γ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
        Fin.natAdd n (τ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    induction x using Quotient.ind with | _ p => ?_
    refine (key m (p.1, fun i => p.2 (γ.symm i)) (fun i => w (τ.symm i))).trans ?_
    change _ = (smashCubePerm K k₀ (n + m) (Equiv.Perm.blockSum n m (γ, τ))).app k
      (iterStructureMap (smashCubeSnoc K k₀) n k m (Quotient.mk _ p) w)
    rw [key]
    refine congrArg (Quotient.mk _) (Prod.ext rfl (funext fun i => ?_))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append (fun i => p.2 (γ.symm i)) (fun i => w (τ.symm i)) (Fin.castAdd m j) =
        Fin.append p.2 w ((Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j))
      rw [Fin.append_left, hL, Fin.append_left]
    · change Fin.append (fun i => p.2 (γ.symm i)) (fun i => w (τ.symm i)) (Fin.natAdd n j) =
        Fin.append p.2 w ((Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j))
      rw [Fin.append_right, hR, Fin.append_right]

/-- The structure map of `S¹ ∧ X`, `(x, s) ∧ t ↦ (σₙ(x, t), s)`; it does not touch the
suspension coordinate `s`.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def suspensionσ (X : SymmetricSpectrum.{u}) (n : ℕ) :
    smashCube (X.X n) (X.base n) 1 ⊗ Δ[1] ⟶ smashCube (X.X (n + 1)) (X.base (n + 1)) 1 where
  app k := TypeCat.ofHom fun xt => Quotient.map (fun p => ((X.σ n).app k (p.1, xt.2), p.2)) (by
    have hb : ∀ p ∈ smashCubeBad (X.X n) (X.base n) 1 k,
        ((X.σ n).app k (p.1, xt.2), p.2) ∈ smashCubeBad (X.X (n + 1)) (X.base (n + 1)) 1 k := by
      rintro ⟨x, v⟩ (hx | hv)
      · left
        change x = _ at hx
        change (X.σ n).app k (x, xt.2) = _
        rw [hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_base n) k)
          (@Prod.mk ((𝟙_ SSet.{u}).obj k) (Δ[1].obj k) PUnit.unit xt.2)
      · exact Or.inr hv
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb p hp, hb q hq⟩) xt.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext (NatTrans.naturality_apply (X.σ n) θ
      (@Prod.mk ((X.X n).obj k) (Δ[1].obj k) p.1 t)) rfl)

/-- The suspension `S¹ ∧ X` of a symmetric spectrum of simplicial sets, levelwise
`(S¹ ∧ X)ₙ = S¹ ∧ Xₙ` (stored as `Xₙ ∧ (Δ[1]/∂Δ[1])`, pairs `(x, s)`), with `Σn` acting on `Xₙ`
and the structure maps of `X` applied to `x`; neither touches the suspension coordinate `s`.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def suspension (X : SymmetricSpectrum.{u}) : SymmetricSpectrum.{u} where
  X n := smashCube (X.X n) (X.base n) 1
  base n := smashCubeBase (X.X n) (X.base n) 1
  act n :=
    have hc (γ δ : Equiv.Perm (Fin n)) : smashCubeMapLeft 1 (X.act n δ).hom (X.act_base n δ) ≫
        smashCubeMapLeft 1 (X.act n γ).hom (X.act_base n γ) =
          smashCubeMapLeft 1 (X.act n (γ * δ)).hom (X.act_base n (γ * δ)) := by
      ext k x
      induction x using Quotient.ind with | _ p => ?_
      refine congrArg (Quotient.mk _) (Prod.ext ?_ rfl)
      change (X.act n γ).hom.app k ((X.act n δ).hom.app k p.1) = (X.act n (γ * δ)).hom.app k p.1
      rw [map_mul, Aut.Aut_mul_def]
      rfl
    have h1 : smashCubeMapLeft 1 (X.act n 1).hom (X.act_base n 1) = 𝟙 _ := by
      ext k x
      induction x using Quotient.ind with | _ p => ?_
      refine congrArg (Quotient.mk _) (Prod.ext ?_ rfl)
      change (X.act n 1).hom.app k p.1 = p.1
      rw [map_one]
      rfl
    { toFun γ := { hom := smashCubeMapLeft 1 (X.act n γ).hom (X.act_base n γ)
                   inv := smashCubeMapLeft 1 (X.act n γ⁻¹).hom (X.act_base n γ⁻¹)
                   hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                   inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
      map_one' := Iso.ext h1
      map_mul' γ δ := Iso.ext (hc γ δ).symm }
  act_base n γ := by
    ext k u
    exact Quotient.sound (Or.inr ⟨Or.inl (ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit), Or.inl rfl⟩)
  σ := suspensionσ X
  σ_base n := by
    ext k ⟨_, t⟩
    exact Quotient.sound (Or.inr ⟨Or.inl (ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.σ_base n) k)
      (@Prod.mk ((𝟙_ SSet.{u}).obj k) (Δ[1].obj k) PUnit.unit t)), Or.inl rfl⟩)
  σ_boundary n := by
    ext k ⟨x, t⟩
    induction x using Quotient.ind with | _ p => ?_
    exact Quotient.sound (Or.inr ⟨Or.inl (ConcreteCategory.congr_hom
      (NatTrans.congr_app (X.σ_boundary n) k)
      (@Prod.mk ((X.X n).obj k) ((∂Δ[1] : SSet.{u}).obj k) p.1 t)), Or.inl rfl⟩)
  equivariant n m γ τ k x w := by
    have key : ∀ m p w, iterStructureMap (suspensionσ X) n k m (Quotient.mk _ p) w =
        Quotient.mk _ (iterStructureMap X.σ n k m p.1 w, p.2) := by
      intro m
      induction m with
      | zero => intro p w; rfl
      | succ m ih =>
        intro p w
        change (suspensionσ X (n + m)).app k
          (iterStructureMap (suspensionσ X) n k m (Quotient.mk _ p) (Fin.init w),
            w (Fin.last m)) = _
        rw [ih]
        rfl
    induction x using Quotient.ind with | _ p => ?_
    refine (key m ((X.act n γ).hom.app k p.1, p.2) (fun i => w (τ.symm i))).trans ?_
    change _ = (smashCubeMapLeft 1 (X.act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom
      (X.act_base _ _)).app k (iterStructureMap (suspensionσ X) n k m (Quotient.mk _ p) w)
    rw [key]
    exact congrArg (Quotient.mk _) (Prod.ext (X.equivariant n m γ τ k p.1 w) rfl)

/-- The structure map of `ΩX`, `(ω, t) ↦ ((p, s) ↦ σₙ(ω(p, s), t(p)))`; it does not touch
the loop coordinate `s`.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def loopσ (X : SymmetricSpectrum.{u}) (n : ℕ) :
    loopLevel (X.X n) (X.base n) ⊗ Δ[1] ⟶ loopLevel (X.X (n + 1)) (X.base (n + 1)) where
  app k := TypeCat.ofHom fun ft => ⟨lift ft.1.1 (fst _ _ ≫ yonedaEquiv.symm ft.2) ≫ X.σ n, by
    rw [comp_lift_assoc, ft.1.2, whiskerLeft_fst_assoc, ← lift_whiskerRight_assoc, X.σ_base,
      comp_toUnit_assoc]⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨f, t⟩ => Subtype.ext (by
    change lift ((SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1)
      (fst _ _ ≫ yonedaEquiv.symm (Δ[1].map θ t)) ≫ X.σ n =
        (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ lift f.1 (fst _ _ ≫ yonedaEquiv.symm t) ≫
          X.σ n
    rw [comp_lift_assoc, whiskerRight_fst_assoc, yonedaEquiv_symm_naturality_left]
    rfl)

/-- The loop spectrum `ΩX = X^{S¹}` of a symmetric spectrum of simplicial sets, levelwise
`(ΩX)ₙ = Ω(Xₙ) = map_*(Δ[1]/∂Δ[1], Xₙ)`, with `Σn` acting by postcomposition and the structure
maps of `X` applied pointwise; neither touches the loop coordinate.
See more: Schwede, Symmetric spectra, Example 3.6.
Catalogue: ht-con-suspension-and-loop-of-a-spectrum. -/
def loop (X : SymmetricSpectrum.{u}) : SymmetricSpectrum.{u} where
  X n := loopLevel (X.X n) (X.base n)
  base n :=
    { app k := TypeCat.ofHom fun _ => ⟨toUnit _ ≫ X.base n, by rw [comp_toUnit_assoc]⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
        Subtype.ext (comp_toUnit_assoc _ _).symm }
  act n :=
    have hc (γ δ : Equiv.Perm (Fin n)) : loopLevelMap (X.act n δ).hom (X.act_base n δ) ≫
        loopLevelMap (X.act n γ).hom (X.act_base n γ) =
          loopLevelMap (X.act n (γ * δ)).hom (X.act_base n (γ * δ)) := by
      ext k f
      refine Subtype.ext ?_
      change (f.1 ≫ (X.act n δ).hom) ≫ (X.act n γ).hom = f.1 ≫ (X.act n (γ * δ)).hom
      rw [map_mul, Aut.Aut_mul_def, Category.assoc]
      rfl
    have h1 : loopLevelMap (X.act n 1).hom (X.act_base n 1) = 𝟙 _ := by
      ext k f
      refine Subtype.ext ?_
      change f.1 ≫ (X.act n 1).hom = f.1
      rw [map_one]
      exact Category.comp_id _
    { toFun γ := { hom := loopLevelMap (X.act n γ).hom (X.act_base n γ)
                   inv := loopLevelMap (X.act n γ⁻¹).hom (X.act_base n γ⁻¹)
                   hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                   inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
      map_one' := Iso.ext h1
      map_mul' γ δ := Iso.ext (hc γ δ).symm }
  act_base n γ := by
    ext k u
    exact Subtype.ext (by
      change (toUnit _ ≫ X.base n) ≫ (X.act n γ).hom = toUnit _ ≫ X.base n
      rw [Category.assoc, X.act_base])
  σ := loopσ X
  σ_base n := by
    ext k ⟨_, t⟩
    exact Subtype.ext (by
      change lift (toUnit _ ≫ X.base n) (fst _ _ ≫ yonedaEquiv.symm t) ≫ X.σ n =
        toUnit _ ≫ X.base (n + 1)
      rw [← lift_whiskerRight_assoc, X.σ_base, comp_toUnit_assoc])
  σ_boundary n := by
    ext k ⟨f, t⟩
    exact Subtype.ext (by
      change lift f.1 (fst _ _ ≫ yonedaEquiv.symm ((∂Δ[1]).ι.app k t)) ≫ X.σ n =
        toUnit _ ≫ X.base (n + 1)
      rw [← yonedaEquiv_symm_comp, ← Category.assoc, ← lift_whiskerLeft_assoc, X.σ_boundary,
        comp_toUnit_assoc])
  equivariant n m γ τ k x w := by
    have key : ∀ m (f : (loopLevel (X.X n) (X.base n)).obj k) w (j : SimplexCategoryᵒᵖ) ps,
        (iterStructureMap (loopσ X) n k m f w).1.app j ps =
          iterStructureMap X.σ n j m (f.1.app j ps)
            (fun i => (yonedaEquiv.symm (w i)).app j ps.1) := by
      intro m
      induction m with
      | zero => intro f w j ps; rfl
      | succ m ih =>
        intro f w j ps
        change (X.σ (n + m)).app j ((iterStructureMap (loopσ X) n k m f (Fin.init w)).1.app j ps,
          (yonedaEquiv.symm (w (Fin.last m))).app j ps.1) = _
        rw [ih]
        rfl
    refine Subtype.ext (NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ps => ?_))
    refine (key m _ _ j ps).trans ?_
    change _ = (X.act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app j
      ((iterStructureMap (loopσ X) n k m x w).1.app j ps)
    rw [key]
    exact X.equivariant n m γ τ j (x.1.app j ps)
      (fun i => (yonedaEquiv.symm (w i)).app j ps.1)

end SymmetricSpectrum

/-- A `k`-simplex of `Δ[1]` off `∂Δ[1]` (a surjection `[k] → [1]`), a non-degenerate
coordinate of the simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
abbrev CubeInterior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples in `Δ[1]ₖⁿ` with every coordinate off
`∂Δ[1]`; these are the non-base `k`-simplices of `Sⁿ = Δ[1]ⁿ/∂`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  {v : Fin n → (Δ[1] : SSet.{u}).obj k // ∀ i, CubeInterior k (v i)}

namespace OpenCube

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`, itself if every coordinate is interior, else the
basepoint `none`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{u}).obj k) : Option (OpenCube.{u} n k) :=
  if h : ∀ i, CubeInterior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples applied to `Δ[1]ⁿ/∂`, the basepoint going to the basepoint.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def lift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (x : Option (OpenCube.{u} n k)) : Option (OpenCube.{u} n' k') :=
  x.bind fun v => normalize (F v.1)

/-- Concatenation `Δ[1]ₖⁿ × Δ[1]ₖᵐ → Δ[1]ₖᵖ` of interior tuples, transported along
`n + m = p`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
def append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n k)
    (w : OpenCube.{u} m k) : OpenCube.{u} p k :=
  ⟨fun i => Fin.append v.1 w.1 (Fin.cast h.symm i), fun i =>
    Fin.addCases (motive := fun j => CubeInterior k (Fin.append v.1 w.1 j))
      (fun a => by simpa only [Fin.append_left] using v.2 a)
      (fun b => by simpa only [Fin.append_right] using w.2 b) (Fin.cast h.symm i)⟩

/-- The product `Sⁿ ∧ Sᵐ → Sᵖ` on `k`-simplices, concatenation of interior tuples, the
basepoint absorbing.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
def mul {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k))
    (y : Option (OpenCube.{u} m k)) : Option (OpenCube.{u} p k) :=
  x.bind fun v => y.map fun w => append h v w

end OpenCube

open OpenCube

/-- The simplicial sphere `Sⁿ = (Δ[1]/∂Δ[1])^∧n = Δ[1]ⁿ/∂`, with `k`-simplices the
interior tuples and the basepoint `none`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevel (n : ℕ) : SSet.{u} where
  obj k := Option (OpenCube.{u} n k)
  map θ := TypeCat.ofHom (lift fun v i => (Δ[1] : SSet.{u}).map θ (v i))
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_id_apply, TypeCat.ofHom_apply]
    simp only [Functor.map_id_apply]
    have lift_id (x : Option (OpenCube.{u} n k)) : lift id x = x := by
      cases x with
      | none => rfl
      | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)
    exact lift_id x
  map_comp f g := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
      lift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- `γ ∈ Σn` acting on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelPerm (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    sphereLevel.{u} n ⟶ sphereLevel.{u} n where
  app k := TypeCat.ofHom (lift fun v i => v (γ.symm i))
  naturality k k' θ := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
        (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Equiv.symm_apply_apply] using h (γ i)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (lift_lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v i => v (γ.symm i))
      (interior_of_perm γ) x).trans (lift_lift (fun v i => v (γ.symm i))
        (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- The `Σn`-action on `Sⁿ` by automorphisms.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereLevel.{u} n) :=
  have lift_id {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k)) : lift id x = x := by
    cases x with
    | none => rfl
    | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)
  have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
      (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
      (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
      (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
      (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
    cases x with
    | none => rfl
    | some v =>
      by_cases h : ∀ i, CubeInterior k' (F v.1 i)
      · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
      · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
          (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
  have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
      (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
      (i : Fin n) : CubeInterior k (v i) := by
    simpa only [Equiv.symm_apply_apply] using h (γ i)
  have hc (γ δ : Equiv.Perm (Fin n)) :
      sphereLevelPerm n δ ≫ sphereLevelPerm n γ = sphereLevelPerm n (γ * δ) := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_lift (fun v i => v (δ.symm i)) (fun v i => v (γ.symm i)) (interior_of_perm γ) x
  have h1 : sphereLevelPerm.{u} n 1 = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact lift_id x
  { toFun γ := { hom := sphereLevelPerm n γ, inv := sphereLevelPerm n γ⁻¹
                 hom_inv_id := by rw [hc, inv_mul_cancel, h1]
                 inv_hom_id := by rw [hc, mul_inv_cancel, h1] }
    map_one' := Iso.ext h1
    map_mul' γ δ := Iso.ext (hc γ δ).symm }

/-- `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹`, appending the circle coordinate, `(v, t) ↦ (v₁, …, vₙ, t)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelσ (n : ℕ) : sphereLevel.{u} n ⊗ Δ[1] ⟶ sphereLevel.{u} (n + 1) where
  app k := TypeCat.ofHom fun xt => lift (fun v => Fin.snoc (α := fun _ => _) v xt.2) xt.1
  naturality k k' θ := by
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    have interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (t : (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j)) (i : Fin n) :
        CubeInterior k (v i) := by
      simpa only [Fin.snoc_castSucc] using h i.castSucc
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
    have e1 := lift_lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{u}).map θ t))
      (interior_of_snoc (t := (Δ[1] : SSet.{u}).map θ t)) x
    have e2 := lift_lift (fun v => Fin.snoc (α := fun _ => _) v t)
      (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (fun v h i => interior_of_map θ _ (h i)) x
    exact e1.trans (Eq.trans (congrArg (lift · x) (funext fun v => (Fin.comp_snoc _ v t).symm))
      e2.symm)

/-- `μₙ,ₘ : Sⁿ ∧ Sᵐ → Sᵖ` for `n + m = p`, concatenation of coordinates, first factor
first.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelμ (n m p : ℕ) (h : n + m = p) :
    sphereLevel.{u} n ⊗ sphereLevel.{u} m ⟶ sphereLevel.{u} p where
  app k := TypeCat.ofHom fun xy => mul h xy.1 xy.2
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        normalize (fun i => Fin.append v w (Fin.cast h.symm i)) =
          mul h (normalize v) (normalize w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases normalize v <;> rfl
      · rw [normalize_of_not_interior v hv]
        exact normalize_of_not_interior _ fun h => hv (interior_of_append v w fun j => h j)
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_
    have key : mul h (lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) x)
        (lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) y) =
          lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (mul h x y) := by
      subst h
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine Eq.trans (normalize_append rfl (fun i => (Δ[1] : SSet.{u}).map θ (v.1 i))
            (fun i => (Δ[1] : SSet.{u}).map θ (w.1 i))).symm ?_
          refine congrArg normalize (funext fun i => ?_)
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans (congrArg _ (Fin.append_left v.1 w.1 a)).symm
          · exact (Fin.append_right _ _ b).trans (congrArg _ (Fin.append_right v.1 w.1 b)).symm
    exact key

/-- The unit `ι₀ : S⁰ → S₀`, the non-base vertex (the empty tuple) of `Δ[1]⁰/∂`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelι₀ : 𝟙_ SSet.{u} ⟶ sphereLevel.{u} 0 where
  app _ := TypeCat.ofHom fun _ => Option.some ⟨Fin.elim0, fun i => i.elim0⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    have key : (Option.some ⟨Fin.elim0, fun i => i.elim0⟩ : Option (OpenCube.{u} 0 k')) =
        lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i))
          (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) :=
      have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
          (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
          normalize v = Option.some ⟨v, h⟩ :=
        dif_pos h
      (congrArg Option.some (Subtype.ext (funext fun i => i.elim0))).trans
        (normalize_of_interior _ fun i => i.elim0).symm
    exact key

/-- The unit `ι₁ : S¹ = Δ[1]/∂Δ[1] → S₁`, the quotient map `t ↦ [t]`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereLevelι₁ : Δ[1] ⟶ sphereLevel.{u} 1 where
  app _ := TypeCat.ofHom fun t => normalize fun _ => t
  naturality k k' θ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have lift_normalize {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (hF : ∀ v, (∀ j, CubeInterior k' (F v j)) → ∀ i, CubeInterior k (v i))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) : lift F (normalize v) = normalize (F v) := by
      by_cases h : ∀ i, CubeInterior k (v i)
      · rw [normalize_of_interior v h]
        rfl
      · rw [normalize_of_not_interior v h, normalize_of_not_interior _ fun h' => h (hF v h')]
        rfl
    have interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
        (t : (Δ[1] : SSet.{u}).obj k) (h : CubeInterior k' ((Δ[1] : SSet.{u}).map θ t)) :
        CubeInterior k t :=
      fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht)
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    have key : normalize (fun _ : Fin 1 => (Δ[1] : SSet.{u}).map θ t) =
        lift (fun v i => (Δ[1] : SSet.{u}).map θ (v i)) (normalize fun _ => t) :=
      (lift_normalize _ (fun v h i => interior_of_map θ _ (h i)) _).symm
    exact key

namespace SymmetricSpectrum

/-- The simplicial sphere spectrum `S`: level `n` is `Sⁿ = (Δ[1]/∂Δ[1])^∧n = Δ[1]ⁿ/∂` (interior
tuples in `Δ[1]ₖⁿ` and a basepoint), `Σn` permutes coordinates, `v ↦ v ∘ γ⁻¹`, and
`σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` appends the circle coordinate, `(v, t) ↦ (v₁, …, vₙ, t)`. It is the
underlying spectrum of `SSet.SymmetricRingSpectrum.sphereSpectrum` (`σₙ = μₙ,₁ ∘ (Sⁿ ∧ ι₁)`).
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereSpectrum : SymmetricSpectrum.{u} where
  X := sphereLevel
  base _ := { app _ := TypeCat.ofHom fun _ => none }
  act := sphereLevelAction
  act_base _ _ := rfl
  σ := sphereLevelσ
  σ_base _ := rfl
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine dif_neg fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' t.2
  equivariant n m γ τ k x w := by
    have lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k)) :
        lift id x = x := by
      cases x with
      | none => rfl
      | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)
    have lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
        (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
        (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
        (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
        (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
      cases x with
      | none => rfl
      | some v =>
        by_cases h : ∀ i, CubeInterior k' (F v.1 i)
        · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
        · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
            (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm
    have interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ j, CubeInterior k (v (γ.symm j)))
        (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Equiv.symm_apply_apply] using h (γ i)
    have interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (t : (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j)) (i : Fin n) :
        CubeInterior k (v i) := by
      simpa only [Fin.snoc_castSucc] using h i.castSucc
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have iter : ∀ m (x : (sphereLevel.{u} n).obj k) w,
        iterStructureMap sphereLevelσ n k m x w = lift (fun v => Fin.append v w) x := by
      intro m
      induction m with
      | zero =>
        intro x w
        exact ((congrArg (lift · x) (funext fun v => funext fun i => Fin.append_left v w i)).trans
          (lift_id x)).symm
      | succ m ih =>
        intro x w
        have e1 := congrArg (lift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
          (ih x (Fin.init w))
        have e2 := lift_lift (fun v => Fin.append v (Fin.init w))
          (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
          (interior_of_snoc (t := w (Fin.last m))) x
        exact e1.trans (e2.trans (congrArg (lift · x) (funext fun v =>
          (Fin.append_snoc v (Fin.init w) (w (Fin.last m))).symm.trans
            (congrArg (Fin.append v) (Fin.snoc_init_self w)))))
    have hL (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
        Fin.castAdd m (γ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
        Fin.natAdd n (τ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    rw [iter, iter]
    have e1 := lift_lift (fun v i => v (γ.symm i)) (fun v => Fin.append v fun j => w (τ.symm j))
      (interior_of_append (w := fun j => w (τ.symm j))) x
    have e2 := lift_lift (fun v => Fin.append v w)
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (lift · x) (funext fun v => funext fun i => ?_)) e2.symm)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w) (hL a)).trans
        (Fin.append_left v w _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w) (hR b)).trans
        (Fin.append_right v w _)).symm

end SymmetricSpectrum

namespace SymmetricRingSpectrum

/-- The simplicial symmetric sphere ring spectrum `S`: `Sₙ = Δ[1]ⁿ/∂` with `Σn` permuting
coordinates, multiplication `Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` the concatenation of coordinates (the canonical
isomorphism, first factor first) transported to `k = n + m`, unit `ι₀` the non-base vertex of
`S⁰` and `ι₁ : Δ[1] → Δ[1]/∂Δ[1]` the quotient map. Its underlying symmetric spectrum is
`SSet.SymmetricSpectrum.sphereSpectrum`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-con-symmetric-sphere-spectrum. -/
noncomputable def sphereSpectrum : SymmetricRingSpectrum.{u} where
  R := sphereLevel
  base _ := { app _ := TypeCat.ofHom fun _ => none }
  act := sphereLevelAction
  act_base _ _ := rfl
  μ := sphereLevelμ
  μ_base_left _ _ _ _ := rfl
  μ_base_right n m p h := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => ?_)
    exact mul_none h x
  μ_equivariant n m p h γ τ := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k)
        (h : ∀ j, CubeInterior k (Fin.append v w j)) (i : Fin n) : CubeInterior k (v i) := by
      simpa only [Fin.append_left] using h (Fin.castAdd m i)
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    have normalize_append {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (w : Fin m → (Δ[1] : SSet.{u}).obj k) :
        normalize (fun i => Fin.append v w (Fin.cast h.symm i)) =
          mul h (normalize v) (normalize w) := by
      subst h
      by_cases hv : ∀ i, CubeInterior k (v i)
      · by_cases hw : ∀ i, CubeInterior k (w i)
        · rw [normalize_of_interior v hv, normalize_of_interior w hw]
          exact normalize_of_interior _ _
        · rw [normalize_of_not_interior w hw]
          refine (normalize_of_not_interior _ fun h => hw fun i => ?_).trans ?_
          · simpa only [Fin.cast_eq_self, Fin.append_right] using h (Fin.natAdd n i)
          · cases normalize v <;> rfl
      · rw [normalize_of_not_interior v hv]
        exact normalize_of_not_interior _ fun h => hv (interior_of_append v w fun j => h j)
    subst h
    have hL (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
        Fin.castAdd m (γ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    have hR (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
        Fin.natAdd n (τ.symm j) := by
      rw [Equiv.symm_apply_eq]
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    have key : mul rfl (lift (fun v i => v (γ.symm i)) x) (lift (fun v i => v (τ.symm i)) y) =
        lift (fun v i => v (((finCongr rfl).permCongr (Equiv.Perm.blockSum n m (γ, τ))).symm i))
          (mul (rfl : n + m = n + m) x y) := by
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => exact mul_none _ _
        | some w =>
          refine (normalize_append rfl _ _).symm.trans (congrArg normalize (funext fun i => ?_))
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v.1 w.1) (hL a)).trans
              (Fin.append_left v.1 w.1 _)).symm
          · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v.1 w.1) (hR b)).trans
              (Fin.append_right v.1 w.1 _)).symm
    exact key
  ι₀ := sphereLevelι₀
  ι₁ := sphereLevelι₁
  ι₁_boundary := by
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact normalize_of_not_interior _ fun h => h 0 t.2
  μ_assoc n m p := by
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => ?_)
    have key : mul rfl (mul rfl x y) z = mul (Nat.add_assoc n m p).symm x (mul rfl y z) := by
      cases x with
      | none => rfl
      | some v =>
        cases y with
        | none => rfl
        | some w =>
          cases z with
          | none => exact mul_none _ _
          | some c =>
            refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
            change Fin.append (fun j => Fin.append v.1 w.1 (Fin.cast rfl j)) c.1 (Fin.cast rfl i) =
              Fin.append v.1 (fun j => Fin.append w.1 c.1 (Fin.cast rfl j))
                (Fin.cast (Nat.add_assoc n m p) i)
            simp only [Fin.cast_eq_self]
            rw [Fin.append_assoc]
            rfl
    exact key
  μ_unit_left n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => ?_)
    have key : mul (Nat.zero_add n) (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) x = x := by
      cases x with
      | none => rfl
      | some v =>
        refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
        change Fin.append Fin.elim0 v.1 (Fin.cast (Nat.zero_add n).symm i) = v.1 i
        rw [Fin.append_left_nil _ _ rfl]
        rfl
    exact key
  μ_unit_right n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => ?_)
    have key : mul rfl x (Option.some ⟨Fin.elim0, fun i => i.elim0⟩) = x := by
      cases x with
      | none => rfl
      | some v =>
        refine congrArg Option.some (Subtype.ext (funext fun i => ?_))
        change Fin.append v.1 Fin.elim0 (Fin.cast rfl i) = v.1 i
        rw [Fin.append_right_nil _ _ rfl]
        rfl
    exact key
  μ_central n := by
    have normalize_of_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ∀ i, CubeInterior k (v i)) :
        normalize v = Option.some ⟨v, h⟩ :=
      dif_pos h
    have normalize_of_not_interior {n : ℕ} {k : SimplexCategoryᵒᵖ}
        (v : Fin n → (Δ[1] : SSet.{u}).obj k) (h : ¬∀ i, CubeInterior k (v i)) :
        normalize v = none :=
      dif_neg h
    have mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
        (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
      cases x <;> rfl
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    have key : lift (fun v i => v ((Equiv.Perm.blockShuffle n 1).symm i))
        (mul rfl x (normalize fun _ => t)) = mul (Nat.add_comm 1 n) (normalize fun _ => t) x := by
      cases x with
      | none => exact (mul_none _ _).symm
      | some v =>
        by_cases ht : CubeInterior k t
        · rw [normalize_of_interior (fun _ : Fin 1 => t) fun _ => ht]
          refine Eq.trans ?_ (normalize_of_interior _ (append (Nat.add_comm 1 n)
            ⟨fun _ => t, fun _ => ht⟩ v).2)
          refine congrArg normalize (funext fun i => ?_)
          change Fin.append v.1 (fun _ => t) (Fin.cast rfl ((Equiv.Perm.blockShuffle n 1).symm i)) =
            Fin.append (fun _ => t) v.1 (Fin.cast (Nat.add_comm 1 n).symm i)
          obtain ⟨j, rfl⟩ := (Equiv.Perm.blockShuffle n 1).surjective i
          rw [Equiv.symm_apply_apply]
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
              finCongr_apply, Fin.cast_eq_self, Fin.append_left]
            rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
              (Fin.natAdd 1 j)) = Fin.natAdd 1 j from Fin.ext rfl, Fin.append_right]
          · simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd,
              finCongr_apply, Fin.cast_eq_self, Fin.append_right]
            rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
              (Fin.castAdd n j)) = Fin.castAdd n j from Fin.ext rfl, Fin.append_left]
        · rw [normalize_of_not_interior (fun _ : Fin 1 => t) fun h => ht (h 0)]
          rfl
    exact key

end SymmetricRingSpectrum

end SSet

end Simplicial

namespace CategoryTheory.EnrichedCategory

open Opposite

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type u₂} [EnrichedCategory V C]

/-- The endomorphism monoid `End(X) = Mor(X, X)` of an object of a `V`-enriched category, a monoid
in `V` with unit the identity and product `f · g = f ∘ g` (the braiding followed by the enriched
composition `Mor(X, X) ⊗ Mor(X, X) → Mor(X, X)`, which is diagrammatic). It is the 1-categorical
form of the source's `End_C(X) = Mor_C(X, X)`, where `C` is a stable ∞-category enriched over the
∞-category of spectra. Not claimed: that a stable ∞-category is an instance of
`EnrichedCategory V C`, the `E₁`-ring structure, or `πₙ End_C(X) ≅ Ext⁻ⁿ_C(X, X)`. `V` is only
braided; the product uses the braiding `β`, not its inverse.
See more: Lurie, Higher algebra, Remark 7.1.2.2.
Catalogue: ht-con-endomorphism-ring-spectrum. -/
def endMon (X : C) : Mon V where
  X := X ⟶[V] X
  mon :=
    { one := eId V X
      mul := (β_ _ _).hom ≫ eComp V X X X
      one_mul := by
        rw [← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
        exact EnrichedCategory.id_comp (V := V) (C := Cᵒᵖ) (op X) (op X)
      mul_one := by
        rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
        exact EnrichedCategory.comp_id (V := V) (C := Cᵒᵖ) (op X) (op X)
      mul_assoc := by
        rw [← cancel_epi (α_ _ _ _).inv, Iso.inv_hom_id_assoc]
        exact EnrichedCategory.assoc (V := V) (C := Cᵒᵖ) (op X) (op X) (op X) (op X) }

end CategoryTheory.EnrichedCategory

/-- The reduced `A`-linearization `A[K]` of a pointed space `(K, k₀)`: finite formal sums of points
of `K` with coefficients in the abelian group `A`, modulo the multiples of the basepoint.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-reduced-free-a-module-linearization-of-a-space. -/
noncomputable def ReducedLinearization (A : Type u) [AddCommGroup A] (K : Type v) (k₀ : K) :
    Type (max u v) :=
  (K →₀ A) ⧸ (Finsupp.singleAddHom k₀ : A →+ K →₀ A).range

noncomputable section

namespace ReducedLinearization

variable (A : Type u) [AddCommGroup A] (K : Type v) (k₀ : K)

/-- The abelian group structure of `A[K]`.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-reduced-free-a-module-linearization-of-a-space. -/
instance : AddCommGroup (ReducedLinearization A K k₀) :=
  by unfold ReducedLinearization; infer_instance

/-- The point `a · x` of `A[K]`.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-reduced-free-a-module-linearization-of-a-space. -/
def of (a : A) (x : K) : ReducedLinearization A K k₀ :=
  QuotientAddGroup.mk (Finsupp.single x a)

/-- The topology of `A[K]`: the quotient topology of `(a₁, …, aₙ, x₁, …, xₙ) ↦ Σ aᵢ · xᵢ` on
`∐ₙ Aⁿ × Kⁿ` with `A` discrete, written as a supremum over `n` and `a ∈ Aⁿ`. `Kⁿ` carries
Mathlib's product topology, not the compactly generated (k-ified) product of the source. Not
claimed: agreement with the source's topology when the two products differ.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-reduced-free-a-module-linearization-of-a-space. -/
instance [TopologicalSpace K] : TopologicalSpace (ReducedLinearization A K k₀) :=
  ⨆ (n : ℕ) (a : Fin n → A),
    TopologicalSpace.coinduced (fun x : Fin n → K => ∑ i, of A K k₀ (a i) (x i)) inferInstance

/-- The map `A[f] : A[K] → A[L]`, `Σ aᵢ · xᵢ ↦ Σ aᵢ · f(xᵢ)`, of a based continuous map
`f : (K, k₀) → (L, l₀)`: the functoriality of `A[-]` in `K`.
See more: Schwede, Symmetric spectra, Example 1.14.
Catalogue: ht-con-reduced-free-a-module-linearization-of-a-space. -/
def map {L : Type w} [TopologicalSpace K] [TopologicalSpace L] {l₀ : L} (f : C(K, L))
    (hf : f k₀ = l₀) : ReducedLinearization A K k₀ →+ ReducedLinearization A L l₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, by
      rw [Finsupp.singleAddHom_apply, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.singleAddHom_apply, Finsupp.mapDomain_single, hf]⟩)

end ReducedLinearization

end
