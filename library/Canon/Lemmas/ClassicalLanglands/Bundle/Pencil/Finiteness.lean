/-
The sections of a bundle on the projective line form a finitely generated module.
-/
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Finiteness of the sections on the projective line

In the setting of `Canon.Lemmas.ClassicalLanglands.Bundle.Pencil`, let `P` be the image of a
finitely generated projective `R[X]`-module, `X` acting as `t`, and let `Q` be spanned by the
`t⁻ⁱ f` for finitely many `f`, each with a multiple `tᴺ f` in `P`.

* `Pencil.exists_fg_sections_le`: the sections `P ⊓ Q` lie in a finitely generated submodule of
  `P`, as their coordinates have bounded degree.
* `Pencil.finite_inf`: if moreover the same holds on the other side, `L` is projective and
  `P ⊔ Q = ⊤`, then `P ⊓ Q` is a finitely generated `R`-module. No noetherian hypothesis is made.
-/

noncomputable section

open Polynomial

namespace ClassicalLanglands.Pencil

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (t : L ≃ₗ[R] L)
  {P Q : Submodule R L}

/-- A power of `t` moves the image of `Xⁱ • m`. -/
theorem map_X_pow_smul {M : Type*} [AddCommGroup M] [Module R M] [Module R[X] M]
    (j : M →ₗ[R] L) (hjX : ∀ m, j ((X : R[X]) • m) = t (j m)) (i : ℕ) (m : M) :
    j ((X : R[X]) ^ i • m) = (t ^ i) (j m) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ' X, mul_smul, hjX, ih, pow_succ', LinearEquiv.mul_apply]

/-- **Bounded degree.** The sections lie in a finitely generated submodule of the chart. -/
theorem exists_fg_sections_le {M : Type*} [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] [Module.Finite R[X] M] [Module.Projective R[X] M]
    (j : M →ₗ[R] L) (hj : Function.Injective j) (hjP : LinearMap.range j = P)
    (hjX : ∀ m, j ((X : R[X]) • m) = t (j m)) (F : Finset L)
    (hF : Q ≤ Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (t.symm ^ i) f})
    (hN : ∀ f ∈ F, ∃ N : ℕ, (t ^ N) f ∈ P) :
    ∃ M' : Submodule R L, M'.FG ∧ M' ≤ P ∧ sections P Q ≤ M' := by
  classical
  obtain ⟨s, g, σ, -, -, hgσ⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] M
  -- a common shift, and the coordinates of the shifted generators
  choose! N₀ hN₀ using hN
  have hup : ∀ (d : ℕ) {x : L}, x ∈ P → (t ^ d) x ∈ P := fun d x hx ↦ by
    rw [← hjP] at hx ⊢
    obtain ⟨m, rfl⟩ := hx
    exact ⟨(X : R[X]) ^ d • m, map_X_pow_smul t j hjX d m⟩
  set N := F.sup N₀
  have hNF : ∀ f ∈ F, ∃ m, j m = (t ^ N) f := fun f hf ↦ by
    obtain ⟨d, hd⟩ := Nat.le.dest (Finset.le_sup (f := N₀) hf)
    have := hup d (hN₀ f hf)
    rwa [← LinearEquiv.mul_apply, ← pow_add, add_comm, hd, ← hjP] at this
  choose! m hm using hNF
  set D := F.sup fun f ↦ Finset.univ.sup fun l : Fin s ↦ (σ (m f) l).natDegree
  refine ⟨Submodule.span R (Set.range fun p : Fin s × Fin (D + 1) ↦
    j ((X : R[X]) ^ (p.2 : ℕ) • g (Pi.single p.1 1))),
    Submodule.fg_span (Set.finite_range _),
    Submodule.span_le.2 (Set.range_subset_iff.2 fun p ↦ hjP ▸ ⟨_, rfl⟩), fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ : x ∈ LinearMap.range j := hjP ▸ hx.1
  -- far enough up, `x` is a combination of the shifted generators
  obtain ⟨b, hb⟩ : ∃ b, ∀ c, b ≤ c → ∀ l, ∀ i, D + c < i →
      (σ ((X : R[X]) ^ (c + N) • y) l).coeff i = 0 := by
    have key : ∀ z ∈ Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (t.symm ^ i) f},
        ∃ b, ∀ c, b ≤ c → ∃ w, j w = (t ^ (c + N)) z ∧
          ∀ l i, D + c < i → (σ w l).coeff i = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨f, hf, i, rfl⟩ := hz
        refine ⟨i, fun c hc ↦ ⟨(X : R[X]) ^ (c - i) • m f, ?_, fun l e he ↦ ?_⟩⟩
        · rw [map_X_pow_smul t j hjX, hm f hf, ← LinearEquiv.mul_apply, ← pow_add,
            show c + N = c - i + N + i by omega, pow_add _ (c - i + N), LinearEquiv.mul_apply,
            show t.symm = t⁻¹ from rfl, inv_pow]
          exact congrArg (⇑(t ^ (c - i + N))) ((t ^ i).apply_symm_apply f).symm
        · have hdeg : (σ (m f) l).natDegree ≤ D :=
            (Finset.le_sup (f := fun l : Fin s ↦ (σ (m f) l).natDegree) (Finset.mem_univ l)).trans
              (Finset.le_sup (f := fun f ↦ Finset.univ.sup fun l : Fin s ↦
                (σ (m f) l).natDegree) hf)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, coeff_mul_X_pow', if_pos (by omega)]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      | zero => exact ⟨0, fun c _ ↦ ⟨0, by simp, by simp⟩⟩
      | add u v _ _ hu hv =>
        obtain ⟨bu, hu⟩ := hu
        obtain ⟨bv, hv⟩ := hv
        refine ⟨max bu bv, fun c hc ↦ ?_⟩
        obtain ⟨wu, hwu, hu'⟩ := hu c (le_of_max_le_left hc)
        obtain ⟨wv, hwv, hv'⟩ := hv c (le_of_max_le_right hc)
        exact ⟨wu + wv, by rw [map_add, map_add, hwu, hwv],
          fun l i hi ↦ by simp [hu' l i hi, hv' l i hi]⟩
      | smul a u _ hu =>
        obtain ⟨bu, hu⟩ := hu
        refine ⟨bu, fun c hc ↦ ?_⟩
        obtain ⟨w, hw, hw'⟩ := hu c hc
        refine ⟨a • w, by rw [map_smul, map_smul, hw], fun l i hi ↦ ?_⟩
        rw [← IsScalarTower.algebraMap_smul R[X] a w, map_smul, Pi.smul_apply, smul_eq_mul,
          Polynomial.algebraMap_eq, coeff_C_mul, hw' l i hi, mul_zero]
    obtain ⟨b, hb⟩ := key _ (hF hx.2)
    refine ⟨b, fun c hc l i hi ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := hb c hc
    rw [show (X : R[X]) ^ (c + N) • y = w from hj (by rw [map_X_pow_smul t j hjX, hw])]
    exact hw' l i hi
  have hdeg : ∀ l, ∀ i, D < i → (σ y l).coeff i = 0 := fun l i hi ↦ by
    have := hb b le_rfl l (i + (b + N)) (by omega)
    rwa [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, coeff_mul_X_pow] at this
  have hy : y = ∑ l, σ y l • g (Pi.single l 1) := by
    conv_lhs => rw [show y = g (σ y) from (LinearMap.congr_fun hgσ y).symm]
    conv_lhs => rw [show σ y = ∑ l, σ y l • Pi.single l (1 : R[X]) by
      ext l : 1; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum]
  rw [hy, map_sum]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  have hnat : (σ y l).natDegree < D + 1 :=
    Nat.lt_succ_iff.2 (natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ hdeg l i hi)
  conv => enter [2]; rw [(σ y l).as_sum_range_C_mul_X_pow' hnat, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [mul_smul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, ⟨i, Finset.mem_range.1 hi⟩), rfl⟩)

/-- If `L` is projective, `P ⊔ Q = ⊤` and `P ⊓ Q` lies in finitely generated submodules of both
`P` and `Q`, it is finitely generated. -/
theorem finite_inf [Module.Projective R L] (hsup : P ⊔ Q = ⊤) {M₁ M₂ : Submodule R L}
    (h₁ : M₁.FG) (h₁P : M₁ ≤ P) (h₁' : P ⊓ Q ≤ M₁) (h₂ : M₂.FG) (h₂Q : M₂ ≤ Q)
    (h₂' : P ⊓ Q ≤ M₂) : Module.Finite R ↥(P ⊓ Q) := by
  let d : P × Q →ₗ[R] L := P.subtype.coprod (-Q.subtype)
  have hd : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_coprod, LinearMap.range_neg]
    simpa using hsup
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d LinearMap.id (LinearMap.range_eq_top.1 hd)
  have : Module.Finite R M₁ := Module.Finite.iff_fg.2 h₁
  have : Module.Finite R M₂ := Module.Finite.iff_fg.2 h₂
  let i : M₁ × M₂ →ₗ[R] P × Q := (Submodule.inclusion h₁P).prodMap (Submodule.inclusion h₂Q)
  let e : P × Q →ₗ[R] P × Q := LinearMap.id - s ∘ₗ d
  have hr : ∀ z : M₁ × M₂, ((e (i z)).1 : L) ∈ P ⊓ Q := fun z ↦ by
    set z' := e (i z)
    have h0 : d z' = 0 := by
      simp [z', e, ← LinearMap.comp_apply d s, hs]
    have : (z'.1 : L) = z'.2 := by
      rw [← sub_eq_zero]
      simpa [d, sub_eq_add_neg] using h0
    exact ⟨z'.1.2, this ▸ z'.2.2⟩
  refine Module.Finite.of_surjective
    ((P.subtype ∘ₗ LinearMap.fst R P Q ∘ₗ e ∘ₗ i).codRestrict _ hr) fun x ↦
    ⟨(⟨x, h₁' x.2⟩, ⟨x, h₂' x.2⟩), ?_⟩
  apply Subtype.ext
  change ((e (i (⟨x, h₁' x.2⟩, ⟨x, h₂' x.2⟩))).1 : L) = x
  have h0 : d (i (⟨x, h₁' x.2⟩, ⟨x, h₂' x.2⟩)) = 0 := by simp [i, d]
  simp only [e, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h0, map_zero,
    sub_zero]
  rfl

end ClassicalLanglands.Pencil
