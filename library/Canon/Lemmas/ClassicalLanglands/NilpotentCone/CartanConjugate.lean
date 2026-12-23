/-
Conjugacy of diagonalisable abelian subspaces with root vectors, in any characteristic zero field.
-/
import Canon.Lemmas.InvariantTheory.Restriction.Dominant
import Canon.Lemmas.InvariantTheory.Restriction.GenericPoint
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Conjugacy by dominance

Let a group act on a finite-dimensional Lie algebra by automorphisms, realising the exponentials
of the nilpotent root vectors.  For an abelian subspace `c` with root vectors of nonzero roots
that span with it, the regular elements of `c` have `c` as centraliser and their orbits contain
almost all elements.  Two such subspaces are therefore conjugate.

## Main definitions

* `LieAlgebra.IsRootSpanned c e α`: the root vectors `e` with roots `α` of `c`.
* `LieAlgebra.HasExponentials ρ`: every eigenvector of nonzero eigenvalue has exponentials in `ρ`.

## Main results

* `LieAlgebra.IsRootSpanned.mem_of_lie_eq_zero`: the centraliser of a regular element.
* `LieAlgebra.IsRootSpanned.exists_sweep`: the dominant parametrisation.
* `LieAlgebra.IsRootSpanned.exists_map_eq`: conjugacy.
-/

open Module

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The vectors `e l` are root vectors, of nonzero roots `α l`, of the abelian subspace `c`, and
span the Lie algebra with it. -/
structure IsRootSpanned (c : Submodule K L) {m : ℕ} (e : Fin m → L) (α : Fin m → Dual K c) :
    Prop where
  /-- The roots. -/
  lie_eq : ∀ (h : c) l, ⁅(h : L), e l⁆ = α l h • e l
  /-- The subspace is abelian. -/
  lie_eq_zero : ∀ h h' : c, ⁅(h : L), (h' : L)⁆ = 0
  /-- The roots are nonzero. -/
  ne_zero : ∀ l, α l ≠ 0
  /-- The root vectors span with the subspace. -/
  sup_eq_top : Submodule.span K (Set.range e) ⊔ c = ⊤

/-- An action by automorphisms realises the exponentials of the eigenvectors of nonzero
eigenvalue of the brackets. -/
def HasExponentials {Γ : Type*} [Monoid Γ] (ρ : Representation K Γ L) : Prop :=
  ∀ (h x : L) (a : K), a ≠ 0 → ⁅h, x⁆ = a • x → ∃ N : ℕ, (ad K L x) ^ N = 0 ∧
    ∀ s : K, ∃ g, ρ g = ∑ n ∈ Finset.range N, ((n.factorial : K)⁻¹ * s ^ n) • (ad K L x) ^ n

variable {c : Submodule K L} {m : ℕ} {e : Fin m → L} {α : Fin m → Dual K c}

/-- There is a regular element. -/
theorem IsRootSpanned.exists_regular [Infinite K]
    (hc : IsRootSpanned c e α) : ∃ h : c, ∀ l, α l h ≠ 0 := by
  refine Module.Dual.exists_forall_ne_zero_of_forall_exists α fun l => ?_
  by_contra hl
  push Not at hl
  exact hc.ne_zero l (LinearMap.ext hl)

/-- An element killed by the bracket with a regular element lies in the subspace. -/
theorem IsRootSpanned.mem_of_lie_eq_zero (hc : IsRootSpanned c e α) {h : c}
    (hh : ∀ l, α l h ≠ 0) {y : L} (hy : ⁅(h : L), y⁆ = 0) : y ∈ c := by
  obtain ⟨u, hu, h₀, hh₀, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
  rw [lie_add, hc.lie_eq_zero h ⟨h₀, hh₀⟩, add_zero] at hy
  have h0 : u ∈ Module.End.eigenspace (ad K L (h : L)) 0 := by
    simpa [Module.End.mem_eigenspace_iff] using hy
  have hle : Submodule.span K (Set.range e) ≤
      ⨆ a : {a : K // a ≠ 0}, Module.End.eigenspace (ad K L (h : L)) a := by
    rw [Submodule.span_le, Set.range_subset_iff]
    exact fun l => Submodule.mem_iSup_of_mem (⟨α l h, hh l⟩ : {a : K // a ≠ 0})
      (Module.End.mem_eigenspace_iff.2 (hc.lie_eq h l))
  have hdis := (Module.End.eigenspaces_iSupIndep (ad K L (h : L))) 0
  rw [Submodule.disjoint_def.1 hdis u h0 ?_, zero_add]
  · exact hh₀
  · have hle' : (⨆ a : {a : K // a ≠ 0}, Module.End.eigenspace (ad K L (h : L)) a) ≤
        ⨆ (a : K) (_ : a ≠ 0), Module.End.eigenspace (ad K L (h : L)) a :=
      iSup_le fun a => le_iSup_of_le (a : K) (le_iSup_of_le a.2 le_rfl)
    exact hle' (hle hu)

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] {Γ : Type*} [Group Γ]
  {ρ : Representation K Γ L}

omit [FiniteDimensional K L] in
open MvPolynomial in
/-- The product of the exponentials of the root vectors, swept over the subspace, is a polynomial
parametrisation by algebraically independent functions whose values are conjugate to the point of
the subspace in their last coordinates. -/
theorem IsRootSpanned.exists_sweep (hexp : HasExponentials ρ) (hc : IsRootSpanned c e α)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι K L) (bc : Basis κ K c) :
    ∃ Φ : ι → MvPolynomial (Fin m ⊕ κ) K, Function.Injective (aeval (R := K) Φ) ∧
      ∀ z, ∃ g, b.equivFun (ρ g (bc.equivFun.symm fun l => z (Sum.inr l) : c)) =
        fun i => eval z (Φ i) := by
  classical
  obtain ⟨h₀, hh₀⟩ := hc.exists_regular
  let j : (κ → K) →ₗ[K] (ι → K) :=
    b.equivFun.toLinearMap ∘ₗ c.subtype ∘ₗ bc.equivFun.symm.toLinearMap
  let A : Fin m → Module.End K (ι → K) := fun l => b.equivFun.conjAlgEquiv K (ad K L (e l))
  have hex : ∀ l, ∃ N, (ad K L (e l)) ^ N = 0 ∧ ∀ s : K, ∃ g, ρ g =
      ∑ n ∈ Finset.range N, ((n.factorial : K)⁻¹ * s ^ n) • (ad K L (e l)) ^ n := fun l =>
    hexp h₀ (e l) _ (hh₀ l) (hc.lie_eq h₀ l)
  choose Nl hNl hgl using hex
  set N := Finset.univ.sup Nl + 2
  have hA : ∀ l s, ∃ g, ρ g =
      ∑ n ∈ Finset.range N, ((n.factorial : K)⁻¹ * s ^ n) • (ad K L (e l)) ^ n := fun l s => by
    obtain ⟨g, hg⟩ := hgl l s
    refine ⟨g, hg.trans (Finset.sum_subset ?_ fun n _ hn => ?_)⟩
    · exact Finset.range_subset_range.2 ((Finset.le_sup (Finset.mem_univ l)).trans (Nat.le_add_right _ _))
    · rw [pow_eq_zero_of_le (by simpa using hn) (hNl l), smul_zero]
  choose gs hgs using hA
  have hinj : Function.Injective (aeval (R := K) (expSweep A j N)) := by
    refine injective_aeval_expSweep A j (by omega) (bc.equivFun h₀) ?_
    rw [eq_top_iff, ← (LinearEquiv.range b.equivFun), LinearMap.range_eq_map,
      ← hc.sup_eq_top, Submodule.map_sup, sup_le_iff, Submodule.map_le_iff_le_comap,
      Submodule.span_le, Set.range_subset_iff]
    refine ⟨fun l => Submodule.mem_sup_left ?_, le_sup_of_le_right ?_⟩
    · have : b.equivFun (e l) = -(α l h₀)⁻¹ • A l (j (bc.equivFun h₀)) := by
        have h1 : ⁅e l, (h₀ : L)⁆ = -(α l h₀) • e l := by
          rw [← lie_skew, hc.lie_eq, neg_smul]
        simp [A, j, LinearEquiv.conjAlgEquiv_apply, h1, inv_mul_cancel₀ (hh₀ l), ← smul_assoc]
      change b.equivFun (e l) ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨bc.equivFun ⟨x, hx⟩, by simp [j]⟩
  refine ⟨expSweep A j N, hinj, fun z =>
    ⟨((List.finRange m).map fun l => gs l (z (Sum.inl l))).prod, ?_⟩⟩
  rw [eval_expSweep, map_list_prod, List.map_map]
  have hA' : ∀ l, ∑ n ∈ Finset.range N, ((n.factorial : K)⁻¹ * z (Sum.inl l) ^ n) • A l ^ n =
      b.equivFun.conjAlgEquiv K (ρ (gs l (z (Sum.inl l)))) := fun l => by
    rw [hgs, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, map_pow]
  have hl : ((List.finRange m).map fun l =>
      ∑ n ∈ Finset.range N, ((n.factorial : K)⁻¹ * z (Sum.inl l) ^ n) • A l ^ n).prod =
      b.equivFun.conjAlgEquiv K
        (((List.finRange m).map (⇑ρ ∘ fun l => gs l (z (Sum.inl l)))).prod) := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun l _ => hA' l)
  rw [hl]
  simp [j, LinearEquiv.conjAlgEquiv_apply]

open MvPolynomial in
/-- Almost all elements are conjugates of regular elements of the subspace. -/
theorem IsRootSpanned.exists_ne_zero_forall_exists_conj (hexp : HasExponentials ρ)
    (hc : IsRootSpanned c e α) {ι : Type*} [Fintype ι] (b : Basis ι K L) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧ ∀ v : L, MvPolynomial.eval (b.equivFun v) P ≠ 0 →
      ∃ g, ∃ h : c, (∀ l, α l h ≠ 0) ∧ ρ g (h : L) = v := by
  classical
  obtain ⟨h₀, hh₀⟩ := hc.exists_regular
  let bc := Module.finBasis K c
  obtain ⟨Φ, hinj, hfib⟩ := hc.exists_sweep hexp b bc
  let Δ : MvPolynomial (Fin m ⊕ Fin (finrank K c)) K :=
    ∏ l, rename Sum.inr (∑ i, C (α l (bc i)) * X i)
  have hΔ : ∀ z, eval z Δ = ∏ l, α l (bc.equivFun.symm fun i => z (Sum.inr i)) := fun z => by
    simp only [Δ, map_prod, eval_rename, map_sum, map_mul, eval_C, eval_X, Function.comp_apply,
      Basis.equivFun_symm_apply, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨P, hP, hlift⟩ := (aeval (R := K) Φ).exists_forall_exists_comp_eq hinj
    (b := Δ) fun h => by
      have := congrArg (eval (Sum.elim 0 (bc.equivFun h₀))) h
      rw [hΔ, map_zero, Finset.prod_eq_zero_iff] at this
      obtain ⟨l, -, hl⟩ := this
      exact hh₀ l (by simpa using hl)
  refine ⟨P, hP, fun v hv => ?_⟩
  obtain ⟨θ, hθ, hθΔ⟩ := hlift (MvPolynomial.aeval (b.equivFun v))
    (by simpa [aeval_eq_eval] using hv)
  set z : Fin m ⊕ Fin (finrank K c) → K := fun s => θ (X s)
  have hθz : ∀ F, θ F = eval z F := fun F => by
    conv_lhs => rw [aeval_unique θ]
    rfl
  rw [hθz, hΔ] at hθΔ
  obtain ⟨g, hg⟩ := hfib z
  refine ⟨g, bc.equivFun.symm fun i => z (Sum.inr i),
    fun l => Finset.prod_ne_zero_iff.1 hθΔ l (Finset.mem_univ l),
    b.equivFun.injective (hg.trans (_root_.funext fun i => ?_))⟩
  have := DFunLike.congr_fun hθ (X i)
  rw [AlgHom.comp_apply, aeval_X, aeval_X, hθz] at this
  exact this

/-- **Conjugacy**: two root-spanned subspaces are carried to each other by the action. -/
theorem IsRootSpanned.exists_map_eq (hexp : HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆)
    (hc : IsRootSpanned c e α) {c' : Submodule K L} {m' : ℕ} {e' : Fin m' → L}
    {α' : Fin m' → Dual K c'} (hc' : IsRootSpanned c' e' α') :
    ∃ g, ∀ x ∈ c, ρ g x ∈ c' := by
  obtain ⟨P, hP, hlift⟩ := hc.exists_ne_zero_forall_exists_conj hexp (Module.finBasis K L)
  obtain ⟨P', hP', hlift'⟩ := hc'.exists_ne_zero_forall_exists_conj hexp (Module.finBasis K L)
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v (P * P') ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hP hP' (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul, mul_ne_zero_iff] at hv
  obtain ⟨g₁, x₁, -, h₁⟩ := hlift ((Module.finBasis K L).equivFun.symm v) (by rw [LinearEquiv.apply_symm_apply]; exact hv.1)
  obtain ⟨g₂, x₂, hx₂, h₂⟩ := hlift' ((Module.finBasis K L).equivFun.symm v) (by rw [LinearEquiv.apply_symm_apply]; exact hv.2)
  refine ⟨g₂⁻¹ * g₁, fun x hx => hc'.mem_of_lie_eq_zero hx₂ ?_⟩
  have hx₂' : ρ (g₂⁻¹ * g₁) (x₁ : L) = x₂ := by
    rw [map_mul, Module.End.mul_apply, h₁, ← h₂, Representation.inv_self_apply]
  rw [← hx₂', ← hρ, show ⁅(x₁ : L), x⁆ = 0 from hc.lie_eq_zero x₁ ⟨x, hx⟩, map_zero]

end LieAlgebra
