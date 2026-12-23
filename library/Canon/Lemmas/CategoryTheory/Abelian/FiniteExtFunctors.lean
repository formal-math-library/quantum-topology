import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Finite groups of extensions

Let every object of a class be the quotient of an object that has only finitely many extensions by
`L` in each degree, with a kernel in the class. Then the objects of the class have only finitely
many extensions by `L`.

This applies to an object `K` with a resolution by the values of exact functors `T i`, such as the
restrictions of a sheaf to the objects of a cover, extended by zero.

## Main results

* `CategoryTheory.finite_ext_of_epi`: dimension shifting.
* `CategoryTheory.finite_ext_of_functors`: finiteness from exact functors that cover the identity.
-/

universe w v u

namespace CategoryTheory

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {L : C}

namespace ShortComplex.ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}

include hS

/-- The quotient in a short exact sequence has finitely many extensions by `L`, if the other objects
have. -/
theorem finite_ext_X₃ (h₂ : Finite (Ext S.X₂ L n)) (h₁ : ∀ m, m + 1 = n → Finite (Ext S.X₁ L m)) :
    Finite (Ext S.X₃ L n) := by
  cases n with
  | zero =>
    have := hS.epi_g
    exact .of_injective _ (Ext.precomp_mk₀_injective_of_epi L S.g)
  | succ n =>
    have h₁ := h₁ n rfl
    exact (Ext.contravariant_sequence_exact₃' hS L n _ (add_comm 1 n)).ab_finite

/-- The subobject in a short exact sequence has finitely many extensions by `L`, if the other
objects have. -/
theorem finite_ext_X₁ (h₂ : Finite (Ext S.X₂ L n)) (h₃ : Finite (Ext S.X₃ L (n + 1))) :
    Finite (Ext S.X₁ L n) :=
  (Ext.contravariant_sequence_exact₁' hS L n _ (add_comm 1 n)).ab_finite

end ShortComplex.ShortExact

theorem finite_ext_of_iso {K K' : C} (e : K ≅ K') {n : ℕ} (h : Finite (Ext K L n)) :
    Finite (Ext K' L n) :=
  have : Finite (((extFunctor n).obj (.op K)).obj L) := h
  .of_surjective _ (((extFunctor n).mapIso e.symm.op).app L).addCommGroupIsoToAddEquiv.surjective

/-- A finite direct sum has finitely many extensions by `L`, if the summands have. -/
theorem Limits.Bicone.IsBilimit.finite_ext {ι : Type*} [Finite ι] {K : ι → C} {c : Bicone K}
    (hc : c.IsBilimit) {n : ℕ} (h : ∀ i, Finite (Ext (K i) L n)) : Finite (Ext c.pt L n) :=
  have := Fintype.ofFinite ι
  .of_injective _ (Ext.biproductAddEquiv hc L n).injective

/-- Let every object of a class be the quotient of an object with finitely many extensions by `L`,
with a kernel in the class. Then the objects of the class have finitely many extensions by `L`. -/
theorem finite_ext_of_epi {P : ObjectProperty C} (hP : ∀ K, P K → ∃ (M : C) (f : M ⟶ K),
      Epi f ∧ P (kernel f) ∧ ∀ n, Finite (Ext M L n)) {K : C} (hK : P K) (n : ℕ) :
    Finite (Ext K L n) := by
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    obtain ⟨M, f, hf, hf', hM⟩ := hP K hK
    have hS : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_kernel f }
    exact hS.finite_ext_X₃ (hM n) fun m hm ↦ ih m (by omega) hf'

/-- Let exact functors `T i` be given, with maps to the identity functor, finitely many of which
cover every object, such that `T i ⋙ T j` is one of the functors. If all `T i K` have
finitely many extensions by `L`, then `K` has. -/
theorem finite_ext_of_functors {ι : Type*} {κ : Type} [Finite κ] (T : ι → C ⥤ C)
    [∀ i, (T i).Additive] [∀ i, PreservesFiniteLimits (T i)] [∀ i, PreservesFiniteColimits (T i)]
    (a : κ → ι) (ε : ∀ i, T (a i) ⟶ 𝟭 C)
    (hε : ∀ {K M : C} (f : K ⟶ M), (∀ i, (ε i).app K ≫ f = 0) → f = 0)
    (hT : ∀ i j, ∃ l, Nonempty (T (a i) ⋙ T j ≅ T l)) {K : C}
    (hK : ∀ i n, Finite (Ext ((T i).obj K) L n)) (n : ℕ) : Finite (Ext K L n) := by
  have := Fintype.ofFinite κ
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine finite_ext_of_epi (P := fun K ↦ ∀ i n, Finite (Ext ((T i).obj K) L n)) (fun K hK ↦ ?_) hK n
  let B := biproduct.bicone fun i ↦ (T (a i)).obj K
  have hB : B.IsBilimit := biproduct.isBilimit _
  let f : B.pt ⟶ K := biproduct.desc fun i ↦ (ε i).app K
  have hf : Epi f := Preadditive.epi_of_cancel_zero _ fun g hg ↦ hε g fun i ↦ by
    have := B.ι i ≫= hg
    simpa [f, B] using this
  have hS : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  refine ⟨_, f, hf, fun j n ↦ (hS.map_of_exact (T j)).finite_ext_X₁ ?_ (hK j (n + 1)),
    fun n ↦ hB.finite_ext fun i ↦ hK (a i) n⟩
  refine (isBilimitOfPreserves (T j) hB).finite_ext fun i ↦ ?_
  obtain ⟨l, ⟨e⟩⟩ := hT i j
  exact finite_ext_of_iso (e.app K).symm (hK l n)

end CategoryTheory
