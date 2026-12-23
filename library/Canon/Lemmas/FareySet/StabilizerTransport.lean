/-
A symmetry of a set with a group action and the stabilisers of its points.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group

/-!
# A symmetry of a group action and the stabilisers

A bijection `Φ` of a `G`-set that normalises the action permutes the orbits, so when there are
finitely many of them some iterate carries a point into its own orbit; the generator of the
stabiliser of that point then goes to a conjugate of itself or of its inverse.  For the Farey set
this says that some iterate of a mapping class carries the loop round a puncture to itself or to
its inverse, up to conjugation.

* `FareySet.exists_mulEquiv_of_normalizes`: the automorphism of the group.
* `FareySet.exists_iterate_eq_smul`: the iterate.
* `FareySet.iterate_eq_conj_or_inv_conj`: the image of the generator.
-/

namespace FareySet

variable {G C : Type*} [Group G] [MulAction G C]

/-- A bijection normalising a faithful action is equivariant along an automorphism. -/
theorem exists_mulEquiv_of_normalizes (hfaith : ∀ g : G, (∀ x : C, g • x = x) → g = 1)
    {Φ : C ≃ C} (h₁ : ∀ g : G, ∃ g' : G, ∀ x : C, Φ (g • x) = g' • Φ x)
    (h₂ : ∀ g' : G, ∃ g : G, ∀ x : C, Φ (g • x) = g' • Φ x) :
    ∃ α : G ≃* G, ∀ (g : G) (x : C), Φ (g • x) = α g • Φ x := by
  have huniq : ∀ g g' : G, (∀ x : C, g • x = g' • x) → g = g' := fun g g' h =>
    (inv_mul_eq_one.1 (hfaith (g'⁻¹ * g) fun x => by rw [mul_smul, h, inv_smul_smul])).symm
  choose f hf using h₁
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => huniq _ _ fun x => by
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rw [← hf, mul_smul, hf, hf, mul_smul]
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul) ⟨fun a b hab => huniq _ _ fun x =>
    Φ.injective (?_ : Φ (a • x) = Φ (b • x)), fun g' => ?_⟩, fun g x => hf g x⟩
  · rw [hf, hf]
    exact congrArg (fun u => u • Φ x) hab
  · obtain ⟨g, hg⟩ := h₂ g'
    refine ⟨g, huniq _ _ fun x => ?_⟩
    obtain ⟨y, rfl⟩ := Φ.surjective x
    exact (hf g y).symm.trans (hg y)

/-- With finitely many orbits, some positive iterate carries a point into its orbit. -/
theorem exists_iterate_eq_smul [Finite (MulAction.orbitRel.Quotient G C)] {Φ : C ≃ C}
    (α : G ≃* G) (hα : ∀ (g : G) (x : C), Φ (g • x) = α g • Φ x) (c : C) :
    ∃ k, 0 < k ∧ ∃ h : G, Φ^[k] c = h • c := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => (Quotient.mk (MulAction.orbitRel G C) (Φ^[n] c))
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  obtain ⟨a, ha⟩ := Quotient.exact heq.symm
  refine ⟨j - i, by omega, α.symm^[i] a, Φ.injective.iterate i ?_⟩
  have hcomm : ∀ (n : ℕ) (g : G) (x : C), Φ^[n] (g • x) = (α^[n] g) • Φ^[n] x := by
    intro n g x
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, hα]
  have hinv : α^[i] (α.symm^[i] a) = a :=
    Function.LeftInverse.iterate α.apply_symm_apply i a
  rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, hcomm, hinv]
  exact ha.symm

/-- If an iterate carries the point `c` to `h • c` and `g`, of infinite order, generates the
stabiliser of `c`, the iterate of the automorphism carries `g` to `h g h⁻¹` or `h g⁻¹ h⁻¹`. -/
theorem iterate_eq_conj_or_inv_conj {Φ : C ≃ C} (α : G ≃* G)
    (hα : ∀ (g : G) (x : C), Φ (g • x) = α g • Φ x) {c : C} {g : G}
    (hgen : MulAction.stabilizer G c = Subgroup.zpowers g)
    (hinf : ∀ n : ℤ, g ^ n = 1 → n = 0) {k : ℕ} {h : G} (hk : Φ^[k] c = h • c) :
    α^[k] g = h * g * h⁻¹ ∨ α^[k] g = h * g⁻¹ * h⁻¹ := by
  have hcomm : ∀ (g : G) (x : C), Φ^[k] (g • x) = (α^[k] g) • Φ^[k] x := fun g x => by
    clear hk
    induction k with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, hα]
  have hmem : ∀ u : G, u ∈ Subgroup.zpowers g ↔ h⁻¹ * α^[k] u * h ∈ Subgroup.zpowers g := by
    intro u
    rw [← hgen, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      inv_smul_eq_iff, ← hk, ← hcomm]
    exact ((Φ.injective.iterate k).eq_iff).symm
  obtain ⟨m, hm⟩ := (hmem g).1 (Subgroup.mem_zpowers g)
  obtain ⟨u, hu⟩ : ∃ u, h⁻¹ * α^[k] u * h = g := by
    refine ⟨α.symm^[k] (h * g * h⁻¹), ?_⟩
    rw [Function.LeftInverse.iterate α.apply_symm_apply k]
    group
  obtain ⟨n, hn⟩ := (hmem u).2 (hu ▸ Subgroup.mem_zpowers g)
  simp only at hm hn
  have hpow : ∀ l : ℤ, α^[k] (g ^ l) = α^[k] g ^ l := fun l => by
    have : ∀ n : ℕ, ∀ x : G, α^[n] (x ^ l) = α^[n] x ^ l := fun n x => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zpow]
    exact this k g
  have hg : α^[k] g = h * g ^ m * h⁻¹ := by rw [hm]; group
  have h1 : g ^ (m * n - 1) = 1 := by
    rw [← hn, hpow, hg, conj_zpow, ← zpow_mul] at hu
    rw [zpow_sub_one, mul_inv_eq_one]
    refine Eq.trans ?_ hu
    group
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.1 (hinf _ h1)) with rfl | rfl
  · exact Or.inl (by rw [hg, zpow_one])
  · exact Or.inr (by rw [hg, zpow_neg_one])

end FareySet
