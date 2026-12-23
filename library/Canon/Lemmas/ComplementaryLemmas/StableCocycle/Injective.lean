/-
The spectrum that represents stable rational cocycles is injective.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Loop
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Extension
import Canon.Lemmas.SSet.CocycleLoop
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Germ.Basic

/-!
# The spectrum that represents stable rational cocycles is injective

Let `A → B` be an injective level equivalence. A stable cocycle of `A` extends to `B` up to any
given level: extend the cocycle of this level, average over the permutations and integrate along
the structure maps. A linear limit of these extensions is an extension on all levels.

## Main statements

* `ComplementaryLemmas.StableCocycle.isInjective_space`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Filter
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

variable {V : Type u} [AddCommGroup V] {A B : SSet.SymmetricSpectrum.{u}} {n : ℕ}

/-- An additive map takes linear combinations of sequences to linear combinations. -/
theorem sum_smul_limit (l : (ℕ → V) →+ V) {m : ℕ} (a : Fin m → ℕ → V) :
    ∑ j : Fin m, (-1 : ℤ) ^ (j : ℕ) • l (a j) =
      l fun N => ∑ j : Fin m, (-1 : ℤ) ^ (j : ℕ) • a j N := by
  simp_rw [← map_zsmul, ← map_sum]
  exact congrArg l (funext fun N => by simp)

/-- An extension of one cocycle of a stable cocycle gives extensions on all lower levels. -/
theorem exists_descent (i : A ⟶ B) (c : cocycles V A) (N : ℕ) :
    ∀ b ∈ levelCocycles V B N, pullCochain (Hom.app i N) b = c.1 N →
      ∃ f : ∀ n, (B.X n) _⦋n⦌ → V, f N = b ∧ (∀ n ≤ N, f n ∈ levelCocycles V B n ∧
        pullCochain (Hom.app i n) (f n) = c.1 n) ∧ ∀ n < N, desc V B n (f (n + 1)) = f n := by
  induction N with
  | zero =>
    intro b hb hc
    refine ⟨Function.update 0 0 b, Function.update_self .., fun n hn => ?_, fun n hn => ?_⟩
    · obtain rfl : n = 0 := by omega
      rw [Function.update_self]
      exact ⟨hb, hc⟩
    · omega
  | succ N ih =>
    intro b hb hc
    obtain ⟨f, hf, h, h'⟩ := ih (desc V B N b) (desc_mem hb) (by
      rw [← desc_pullCochain, hc, c.2.2])
    have e (n : ℕ) (hn : n ≤ N) : Function.update f (N + 1) b n = f n :=
      Function.update_of_ne (by omega) ..
    refine ⟨Function.update f (N + 1) b, Function.update_self .., fun n hn => ?_, fun n hn => ?_⟩
    · rcases Nat.le_succ_iff.1 hn with hn | rfl
      · rw [e n hn]
        exact h n hn
      · rw [Function.update_self]
        exact ⟨hb, hc⟩
    · rw [e n (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [e (n + 1) (by omega)]
        exact h' n hn
      · rw [Function.update_self, hf]

variable [Module ℚ V]

variable (V) in
/-- There is an additive limit for all sequences that depends only on the late terms and gives
constant sequences their value. -/
theorem exists_limit : ∃ l : (ℕ → V) →+ V, (∀ a b : ℕ → V, a =ᶠ[atTop] b → l a = l b) ∧
    ∀ v, l (fun _ => v) = v := by
  let c : V →ₗ[ℚ] Germ (atTop : Filter ℕ) V :=
    { toFun v := (v : Germ (atTop : Filter ℕ) V)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨l, hl⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun _ _ h => Germ.const_inj.1 h)
  exact ⟨l.toAddMonoidHom.comp (Germ.coeAddHom atTop), fun a b h => congrArg l (Germ.coe_eq.2 h),
    LinearMap.congr_fun hl⟩

/-- The average of a cochain over the permutations, with signs. -/
def average (b : (B.X n) _⦋n⦌ → V) : (B.X n) _⦋n⦌ → V :=
  fun x => (Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹ •
    ∑ γ : Equiv.Perm (Fin n), Equiv.Perm.sign γ • b (mv γ x)

/-- The average changes with the sign of a permutation. -/
theorem average_mv (b : (B.X n) _⦋n⦌ → V) (δ : Equiv.Perm (Fin n)) (x : (B.X n) _⦋n⦌) :
    average b (mv δ x) = Equiv.Perm.sign δ • average b x := by
  rw [average, average, smul_comm (Equiv.Perm.sign δ)]
  refine congrArg (fun v : V => (Fintype.card (Equiv.Perm (Fin n)) : ℚ)⁻¹ • v) ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
  rw [mv_mv, smul_smul, Equiv.coe_mulRight, map_mul, mul_comm _ (_ * _), mul_assoc,
    Int.units_mul_self, mul_one]
  rfl

/-- The average of a cocycle is a cocycle. -/
theorem coboundary_average {b : (B.X n) _⦋n⦌ → V} (hb : coboundary b = 0) :
    coboundary (average b) = 0 := by
  funext y
  have h (γ : Equiv.Perm (Fin n)) :
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • b (mv γ ((B.X n).δ j y)) = 0 := by
    refine Eq.trans ?_ (congrFun hb (mv γ y))
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • b ·) (map_mv γ _ y).symm
  simp only [coboundary, average, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ => ?_
  simp only [smul_comm ((-1 : ℤ) ^ _)]
  rw [← Finset.smul_sum, ← Finset.smul_sum, h, smul_zero, smul_zero]

/-- Averaging does nothing to a cochain that changes with the sign of a permutation. -/
theorem average_eq {b : (B.X n) _⦋n⦌ → V} {x : (B.X n) _⦋n⦌} {v : V}
    (h : ∀ γ : Equiv.Perm (Fin n), b (mv γ x) = Equiv.Perm.sign γ • v) : average b x = v := by
  simp only [average, h, smul_smul, Int.units_mul_self, one_smul, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- A cocycle of a level extends along an injective weak equivalence. -/
theorem exists_levelCocycle (i : A ⟶ B) (hi : Mono (Hom.app i n))
    (hi' : SSet.IsWeakEquivalence (Hom.app i n)) {c : (A.X n) _⦋n⦌ → V}
    (hc : c ∈ levelCocycles V A n) :
    ∃ b ∈ levelCocycles V B n, pullCochain (Hom.app i n) b = c := by
  have := cocycleSpace.kanComplex V n
  obtain ⟨g, hg⟩ := CobordismProgram.Extension.exists_extension (Hom.app i n)
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 hi') (cocycleSpace.lift c hc.2.1)
  let b := pullCochain g cocycleSpace.gen
  have hb (x : (A.X n) _⦋n⦌) : b ((Hom.app i n).app _ x) = c x := by
    have h := congrArg (fun f => pullCochain f cocycleSpace.gen) hg
    exact (congrFun h x).trans (congrFun (cocycleSpace.pullCochain_lift c hc.2.1) x)
  have hx (x : (A.X n) _⦋n⦌) : average b ((Hom.app i n).app _ x) = c x :=
    average_eq fun γ => by rw [← hom_mv, hb, hc.2.2]
  exact ⟨average b, ⟨((congrArg (average b) (hom_pt i n _)).symm.trans (hx _)).trans hc.1,
    coboundary_average (cocycleSpace.coboundary_pullCochain_gen g), average_mv b⟩, funext hx⟩

/-- Stable cocycles extend along injective level equivalences. -/
theorem exists_pull_eq (i : A ⟶ B) (hi : ∀ n, Mono (Hom.app i n))
    (hi' : ∀ n, SSet.IsWeakEquivalence (Hom.app i n)) (c : cocycles V A) :
    ∃ b : cocycles V B, pull i b = c := by
  have h (N : ℕ) : ∃ f : ∀ n, (B.X n) _⦋n⦌ → V, (∀ n ≤ N, f n ∈ levelCocycles V B n ∧
        pullCochain (Hom.app i n) (f n) = c.1 n) ∧ ∀ n < N, desc V B n (f (n + 1)) = f n := by
    obtain ⟨b, hb, hb'⟩ := exists_levelCocycle i (hi N) (hi' N) (c.2.1 N)
    obtain ⟨f, -, hf⟩ := exists_descent i c N b hb hb'
    exact ⟨f, hf⟩
  choose f hf hf' using h
  obtain ⟨l, hl, hl'⟩ := exists_limit V
  have late (n : ℕ) {a b : ℕ → V} (h : ∀ N, n ≤ N → a N = b N) : l a = l b :=
    hl a b (eventually_atTop.2 ⟨n, h⟩)
  refine ⟨⟨fun n x => l fun N => f N n x, fun n => ⟨?_, ?_, fun γ x => ?_⟩, fun n => ?_⟩, ?_⟩
  · exact (late n fun N hN => (hf N n hN).1.1).trans (map_zero l)
  · funext y
    refine (sum_smul_limit l _).trans ((late n fun N hN => ?_).trans (map_zero l))
    exact congrFun (hf N n hN).1.2.1 y
  · rw [Units.smul_def, ← map_zsmul]
    exact late n fun N hN => (hf N n hN).1.2.2 γ x
  · funext x
    refine (sum_smul_limit l _).trans (late (n + 1) fun N hN => ?_)
    exact congrFun (hf' N n hN) x
  · refine Subtype.ext (funext fun n => funext fun x => ?_)
    exact (late n fun N hN => congrFun (hf N n hN).2 x).trans (hl' _)

variable (V) in
/-- The spectrum that represents stable rational cocycles is injective. -/
theorem isInjective_space : IsInjective (space V) := fun A B i hi hi' g => by
  obtain ⟨b, hb⟩ := exists_pull_eq i hi hi' (pull g (univ V))
  refine ⟨classify b, space_hom_ext ?_⟩
  rw [← pull_pull, pull_classify, hb]

end ComplementaryLemmas.StableCocycle
