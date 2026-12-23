import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

noncomputable section

open CategoryTheory TensorProduct

variable (R : Type*) [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  (V : Type*) [AddCommGroup V] [Module R V]

/-- Complex conjugation `z ⊗ v ↦ z̄ ⊗ v` on `V(ℂ) = ℂ ⊗_R V`; on an `R`-basis, `Σ aᵢeᵢ ↦ Σ āᵢeᵢ`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge structures), unnumbered, p. 24.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge structures), unnumbered, p. 281.
Catalogue: nt-def-complex-conjugation-on-the-complexification-of-a-real-vector. -/
def TensorProduct.complexConj : ℂ ⊗[R] V →ₗ[R] ℂ ⊗[R] V :=
  TensorProduct.map (AlgEquiv.restrictScalars R Complex.conjAe).toLinearMap LinearMap.id

/-- A Hodge decomposition `V(ℂ) = ⊕_{p,q ∈ ℤ} V^{p,q}` with `V^{q,p}` conjugate to `V^{p,q}`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge structures), unnumbered, p. 24.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge structures), unnumbered, p. 281.
Catalogue: nt-def-hodge-decomposition. -/
structure HodgeStructure where
  /-- The summand `V^{p,q}` of `V(ℂ)`. -/
  component : ℤ × ℤ → Submodule ℂ (ℂ ⊗[R] V)
  /-- `V(ℂ)` is the internal direct sum of the `V^{p,q}`. -/
  isInternal : DirectSum.IsInternal component
  /-- Complex conjugation carries `V^{p,q}` into `V^{q,p}`. -/
  conj_mem : ∀ p q x, x ∈ component (p, q) → TensorProduct.complexConj R V x ∈ component (q, p)

namespace HodgeStructure

variable {R V} (h : HodgeStructure R V)

/-- The type of a Hodge decomposition: the pairs `(p, q)` with `V^{p,q} ≠ 0`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge structures), unnumbered, p. 24.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge structures), unnumbered, p. 281.
Catalogue: nt-def-hodge-decomposition. -/
def type : Set (ℤ × ℤ) := {pq | h.component pq ≠ ⊥}

/-- The weight-`n` component `V_n = {v ∈ V | 1 ⊗ v ∈ ⊕_{p+q=n} V^{p,q}}` of `V`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge structures), unnumbered, p. 24.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge structures), unnumbered, p. 281.
Catalogue: nt-def-weight-decomposition-of-a-hodge-structure. -/
def weightComponent (n : ℤ) : Submodule R V :=
  ((⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h.component pq).restrictScalars R).comap
    (TensorProduct.mk R ℂ V 1)

/-- `V` is a Hodge structure of (pure) weight `n`: `V = V_n`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge structures), unnumbered, p. 24.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge structures), unnumbered, p. 281.
Catalogue: nt-def-weight-decomposition-of-a-hodge-structure. -/
def IsOfWeight (n : ℤ) : Prop := h.weightComponent n = ⊤

variable (R V) in
/-- The Hodge structure on `V` purely of type `(k, k)`: `V(ℂ) = V^{k,k}` (`V ⊗ R(-k)`, `V` trivial).
See more: Milne, *Introduction to Shimura Varieties*, Example 2.6, p. 25.
See more: Clay Math. Proc. 4 (Milne), Example 2.6, p. 282.
Catalogue: nt-def-tate-hodge-structure-q-m. -/
def pureOfType (k : ℤ) : HodgeStructure R V where
  component pq := if pq = (k, k) then ⊤ else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_,
      eq_top_iff.2 (le_iSup_of_le (k, k) (by simp only [↓reduceIte, Std.le_refl]))⟩
    by_cases hi : i = (k, k)
    · exact disjoint_bot_right.mono_right
        (iSup₂_le fun j hj => by simp only [hi ▸ hj, ↓reduceIte, Std.le_refl])
    · simp only [hi, ↓reduceIte, ne_eq, disjoint_bot_left]
  conj_mem p q x hx := by
    by_cases hpq : p = k ∧ q = k
    · simp only [hpq.2, hpq.1, ↓reduceIte, Submodule.mem_top]
    · simp only [Prod.mk.injEq, show x = 0 by
        simpa only [Prod.mk.injEq, hpq, ↓reduceIte, Submodule.mem_bot] using hx, map_zero,
        zero_mem]

variable (R) in
/-- The underlying `R`-module `(2πi)^m R ⊆ ℂ` of the Tate Hodge structure `R(m)`.
See more: Milne, *Introduction to Shimura Varieties*, Example 2.6, p. 25.
See more: Clay Math. Proc. 4 (Milne), Example 2.6, p. 282.
Catalogue: nt-def-tate-hodge-structure-q-m. -/
def tateSpace (m : ℤ) : Submodule R ℂ := R ∙ (2 * Real.pi * Complex.I) ^ m

variable (R) in
/-- The Tate Hodge structure `R(m)` (`ℤ(m)`, `ℚ(m)`, `ℝ(m)`): `(2πi)^m R`, of type `(-m, -m)`.
See more: Milne, *Introduction to Shimura Varieties*, Example 2.6, p. 25.
See more: Clay Math. Proc. 4 (Milne), Example 2.6, p. 282.
Catalogue: nt-def-tate-hodge-structure-q-m. -/
def tate (m : ℤ) : HodgeStructure R (tateSpace R m) := pureOfType R _ (-m)

/-- The homomorphism `h_ℂ : 𝕊(ℂ) = ℂˣ × ℂˣ → GL(V(ℂ))`: `h_ℂ(z₁, z₂)` is multiplication by
`z₁^{-p} z₂^{-q}` on `V^{p,q}` (diagonal on `⊕ V^{p,q}`, transported to `V(ℂ)`).
See more: Milne, *Introduction to Shimura Varieties*, §2, eq. (20)–(23), p. 26.
See more: Clay Math. Proc. 4 (Milne), eq. (19)–(21), p. 282.
Catalogue: nt-def-hodge-structures-as-representations-of-the-deligne-torus. -/
def hodgeActionC : ℂˣ × ℂˣ →* LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[R] V) :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal)).toMonoidHom.comp
    (MonoidHom.mk' (fun z => LinearMap.GeneralLinearGroup.ofLinearEquiv
        (DFinsupp.mapRange.linearEquiv fun pq =>
          LinearEquiv.smulOfUnit (z.1 ^ (-pq.1) * z.2 ^ (-pq.2)))) fun z w => by
      refine Units.ext (LinearMap.ext fun x => DFinsupp.ext fun pq => ?_)
      change (_ : ℂˣ) • x pq = (_ : ℂˣ) • (_ : ℂˣ) • x pq
      rw [← mul_smul, Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_zpow, mul_mul_mul_comm])

/-- The homomorphism `h : 𝕊(ℝ) = ℂˣ → GL(V(ℂ))`, `h(z) = h_ℂ(z, z̄)`: `z^{-p} z̄^{-q}` on `V^{p,q}`;
`h(i)` is the Weil operator.
See more: Milne, *Introduction to Shimura Varieties*, §2, eq. (20)–(23), p. 26.
See more: Clay Math. Proc. 4 (Milne), eq. (19)–(21), p. 282.
Catalogue: nt-def-hodge-structures-as-representations-of-the-deligne-torus. -/
def hodgeAction : ℂˣ →* LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[R] V) :=
  h.hodgeActionC.comp ((MonoidHom.id ℂˣ).prod (Units.map (starRingEnd ℂ : ℂ →* ℂ)))

/-- The cocharacter `μ_h : ℂˣ → GL(V(ℂ))`, `μ_h(z) = h_ℂ(z, 1)`: multiplication by `z^{-p}` on
`V^{p,q}`.
See more: Milne, *Introduction to Shimura Varieties*, §2, eq. (20)–(23), p. 26.
See more: Clay Math. Proc. 4 (Milne), eq. (19)–(21), p. 282.
Catalogue: nt-def-hodge-structures-as-representations-of-the-deligne-torus. -/
def hodgeCocharacter : ℂˣ →* LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[R] V) :=
  h.hodgeActionC.comp (MonoidHom.inl ℂˣ ℂˣ)

/-- `t : V^r → R` is a Hodge tensor: its `ℂ`-multilinear extension `t_ℂ` vanishes on
`V^{p₁,q₁} × ⋯ × V^{p_r,q_r}` unless `Σ pᵢ = Σ qᵢ` (eq. (25)).
See more: Milne, *Introduction to Shimura Varieties*, §2 (Hodge tensors), eq. (25), p. 27.
See more: Clay Math. Proc. 4 (Milne), §2 (Hodge tensors), eq. (24), p. 283.
Catalogue: nt-def-hodge-tensor. -/
def IsHodgeTensor {r : ℕ} (t : MultilinearMap R (fun _ : Fin r => V) R) : Prop :=
  ∃ τ : MultilinearMap ℂ (fun _ : Fin r => ℂ ⊗[R] V) ℂ,
    (∀ v : Fin r → V, τ (fun i => (1 : ℂ) ⊗ₜ v i) = algebraMap R ℂ (t v)) ∧
    ∀ (pq : Fin r → ℤ × ℤ) (x : Fin r → ℂ ⊗[R] V), (∀ i, x i ∈ h.component (pq i)) →
      ∑ i, (pq i).1 ≠ ∑ i, (pq i).2 → τ x = 0

/-- `ψ : V × V → R` polarizes the weight-`n` part: `ψ` is a Hodge tensor there, and with `C = h(i)`,
`ψ(x, Cy)` is symmetric and positive definite on the real points of `⊕_{p+q=n} V^{p,q}`.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Polarizations), unnumbered, p. 28.
Catalogue: nt-def-polarizable-hodge-structure. -/
def IsPolarization (n : ℤ) (ψ : LinearMap.BilinForm R V) : Prop :=
  let C : Module.End ℂ (ℂ ⊗[R] V) := h.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero)
  let W := ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h.component pq
  (∀ p q p' q' x y, p + q = n → p' + q' = n → x ∈ h.component (p, q) →
      y ∈ h.component (p', q') → p + p' ≠ q + q' → ψ.baseChange ℂ x y = 0) ∧
    (∀ x ∈ W, ∀ y ∈ W, ψ.baseChange ℂ x (C y) = ψ.baseChange ℂ y (C x)) ∧
    ∀ x ∈ W, TensorProduct.complexConj R V x = x → x ≠ 0 →
      (ψ.baseChange ℂ x (C x)).im = 0 ∧ 0 < (ψ.baseChange ℂ x (C x)).re

/-- A Hodge structure is polarizable: each weight component `V_n` admits a polarization.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Polarizations), unnumbered, p. 28.
Catalogue: nt-def-polarizable-hodge-structure. -/
def IsPolarizable : Prop := ∀ n : ℤ, ∃ ψ : LinearMap.BilinForm R V, h.IsPolarization n ψ

end HodgeStructure

/-- The `A`-points `GL(W)_T(A)` of the algebraic subgroup of `GL(W)` fixing each `r`-tensor
`t ∈ T`: the `g` with `t_A(gx₁, …, gx_r) = t_A(x₁, …, x_r)`, `t_A` the `A`-multilinear extension.
See more: Milne, *Introduction to Shimura Varieties*, §2 (Reductive groups and tensors), p. 22.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 279.
Catalogue: nt-def-subgroup-of-gl-v-fixing-a-set-of-tensors. -/
def LinearMap.GeneralLinearGroup.tensorStabilizer {k W : Type*} [CommRing k] [AddCommGroup W]
    [Module k W] (T : Set (Σ r : ℕ, MultilinearMap k (fun _ : Fin r => W) k)) (A : Type*)
    [CommRing A] [Algebra k A] : Subgroup (LinearMap.GeneralLinearGroup A (A ⊗[k] W)) where
  carrier := {g | ∀ t ∈ T, ∀ τ : MultilinearMap A (fun _ : Fin t.1 => A ⊗[k] W) A,
    (∀ v, τ (fun i => (1 : A) ⊗ₜ v i) = algebraMap k A (t.2 v)) →
      ∀ x, τ (fun i => (g : Module.End A (A ⊗[k] W)) (x i)) = τ x}
  mul_mem' {g g'} hg hg' t ht τ hτ x := (hg t ht τ hτ _).trans (hg' t ht τ hτ x)
  one_mem' _ _ _ _ _ := rfl
  inv_mem' {g} hg t ht τ hτ x := by
    simpa only [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] using
      (hg t ht τ hτ fun i => (↑g⁻¹ : Module.End A _) (x i)).symm

/-- The Deligne torus `𝕊 = Res_{ℂ/ℝ} 𝔾_m`, `A ↦ (ℂ ⊗_ℝ A)ˣ`; `𝕊(ℝ) = ℂˣ`, `𝕊(ℂ) ≅ ℂˣ × ℂˣ`.
See more: Milne, *Introduction to Shimura Varieties*, §2, unnumbered, p. 26.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.2, p. 126.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 282.
See more: getz-hahn, equation (15.4.1), p. 80.
Catalogue: nt-con-deligne-torus. -/
abbrev AlgebraicTorus.deligneTorus : CommAlgCat.{0} ℝ ⥤ CommGrpCat.{0} := weilRestrictionGm ℂ

/-- The weight homomorphism `w : 𝔾_m → 𝕊`, `r ↦ r⁻¹` (`𝔾_m = Res_{ℝ/ℝ} 𝔾_m`).
See more: Milne, *Introduction to Shimura Varieties*, §2, unnumbered, p. 26.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.2, p. 126.
See more: Clay Math. Proc. 4 (Milne), §2, unnumbered, p. 282.
See more: getz-hahn, equation (15.4.1), p. 80.
Catalogue: nt-con-deligne-torus. -/
def AlgebraicTorus.deligneTorusWeight : weilRestrictionGm (F := ℝ) ℝ ⟶ deligneTorus :=
  weilRestrictionGmMap (Algebra.ofId ℝ ℂ) ≫
    { app := fun _ => CommGrpCat.ofHom invMonoidHom
      naturality := fun _ _ f => CommGrpCat.hom_ext (MonoidHom.ext fun x =>
        (map_inv (AlgebraicTorus.deligneTorus.map f).hom x).symm) }
