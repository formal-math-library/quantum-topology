/-
The criterion of leading terms of lifts, for tensor products.
-/
import Canon.Lemmas.Algebra.LeadingLift
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of algebras with leading terms of lifts

`Skein.GradedDomain.noZeroDivisors_of_leading_lift` shows that an algebra has no zero divisors
from data on a family of lifts of a basis.  Having no zero divisors does not pass to tensor
products, the data does: this file bundles them as `Skein.GradedDomain.LeadingLift k A` and
shows that

* the ground ring carries them (`LeadingLift.base`),
* they pass to isomorphic and to opposite algebras (`LeadingLift.map`, `LeadingLift.op`),
* they pass to tensor products (`LeadingLift.tensor`): vectors are paired, degrees and keys are
  paired in lexicographic order.
-/

open Submodule
open scoped TensorProduct

noncomputable section

namespace Skein.GradedDomain

/-- The hypotheses of `Skein.GradedDomain.noZeroDivisors_of_leading_lift` on an algebra `A` over
`R`, as one bundle: a basis, a family of lifts with vectors, a degree, a key and the automorphisms
that carry finitely many members of the basis into the distinguished ones. -/
structure LeadingLift (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A] where
  /-- The index type of the basis. -/
  ι : Type
  /-- The type of the lifts. -/
  L : Type
  /-- The vectors of the lifts. -/
  V : Type
  /-- The degrees. -/
  D : Type
  /-- The keys. -/
  K : Type
  [addV : AddCommMonoid V]
  [ordV : PartialOrder V]
  [cancelV : IsOrderedCancelAddMonoid V]
  [addD : AddCommMonoid D]
  [ordD : LinearOrder D]
  [cancelD : IsOrderedCancelAddMonoid D]
  [addK : AddCommMonoid K]
  [ordK : LinearOrder K]
  [cancelK : IsOrderedCancelAddMonoid K]
  /-- The basis. -/
  b : Module.Basis ι R A
  /-- The family of lifts. -/
  c : L → A
  /-- The vector of a lift. -/
  vec : L → V
  /-- The essential lifts. -/
  ess : Set L
  /-- The class of an essential lift. -/
  cls : L → ι
  c_eq : ∀ t ∈ ess, c t = b (cls t)
  exists_ess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t
  exists_prod : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
    c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'})
  /-- The degree of a vector. -/
  deg : V → D
  deg_add : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s')
  deg_lt : ∀ t s, vec t < vec s → deg (vec t) < deg (vec s)
  /-- The degree of a member of the basis. -/
  d : ι → D
  d_le : ∀ t ∈ ess, d (cls t) ≤ deg (vec t)
  exists_lift : ∀ i, ∃ t ∈ ess, cls t = i ∧ deg (vec t) = d i
  /-- The distinguished vectors. -/
  M : Set V
  /-- The vectors that a multiple of the vector of `base` brings into `M`. -/
  M' : Set V
  subset : M ⊆ M'
  add_mem_M : ∀ k ∈ M, ∀ k' ∈ M, k + k' ∈ M
  mem_ess : ∀ s, vec s ∈ M' → s ∈ ess
  le_d : ∀ s, vec s ∈ M → deg (vec s) ≤ d (cls s)
  /-- The key. -/
  key : V → K
  key_add : ∀ k k', key (k + k') = key k + key k'
  key_eq : ∀ s s', vec s ∈ M → vec s' ∈ M → cls s = cls s' → key (vec s) = key (vec s')
  cls_eq : ∀ s s', vec s ∈ M' → vec s' ∈ M' → key (vec s) = key (vec s') → cls s = cls s'
  /-- The lift by whose powers the basis is moved. -/
  pivot : L
  pivot_mem : vec pivot ∈ M'
  exists_nsmul_mem : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec pivot + g ∈ M
  exists_aut : ∀ s : Finset ι, ∃ (e : A ≃ₐ[R] A) (σ : ι → ι),
    (∀ i, ∃ r : R, e (b i) = r • b (σ i)) ∧ ∀ i ∈ s, ∃ t, vec t ∈ M' ∧ cls t = σ i

attribute [local instance] LeadingLift.addV LeadingLift.ordV LeadingLift.cancelV LeadingLift.addD
  LeadingLift.ordD LeadingLift.cancelD LeadingLift.addK LeadingLift.ordK LeadingLift.cancelK

namespace LeadingLift

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- An algebra over a domain with leading terms of lifts has no zero divisors. -/
theorem noZeroDivisors [NoZeroDivisors R] (X : LeadingLift R A) : NoZeroDivisors A :=
  noZeroDivisors_of_leading_lift X.b X.c X.vec X.ess X.cls X.c_eq X.exists_ess X.exists_prod X.deg
    X.deg_add X.deg_lt X.d X.d_le X.exists_lift X.M X.M' X.subset X.add_mem_M X.mem_ess X.le_d
    X.key X.key_add X.key_eq X.cls_eq X.pivot X.pivot_mem X.exists_nsmul_mem X.exists_aut

/-- The degree is monotone on the vectors of the lifts. -/
theorem deg_mono (X : LeadingLift R A) {t s : X.L} (h : X.vec t ≤ X.vec s) :
    X.deg (X.vec t) ≤ X.deg (X.vec s) :=
  h.lt_or_eq.elim (fun h => (X.deg_lt t s h).le) fun h => (congrArg X.deg h).le

variable (R) in
/-- The ground ring, with the single lift `1`. -/
def base [Nontrivial R] : LeadingLift R R where
  ι := Unit
  L := Unit
  V := ℕ
  D := ℕ
  K := ℕ
  b := Module.Basis.singleton Unit R
  c _ := 1
  vec _ := 0
  ess := Set.univ
  cls _ := ()
  c_eq _ _ := (Module.Basis.singleton_apply _ _ _).symm
  exists_ess _ := ⟨(), trivial, le_rfl, 1, (one_smul R _).symm⟩
  exists_prod _ _ := ⟨(), rfl, 1, one_ne_zero, by simp⟩
  deg := id
  deg_add _ _ := rfl
  deg_lt _ _ h := h
  d _ := 0
  d_le _ _ := le_rfl
  exists_lift _ := ⟨(), trivial, rfl, rfl⟩
  M := Set.univ
  M' := Set.univ
  subset := le_rfl
  add_mem_M _ _ _ _ := trivial
  mem_ess _ _ := trivial
  le_d _ _ := le_rfl
  key := id
  key_add _ _ := rfl
  key_eq _ _ _ _ _ := rfl
  cls_eq _ _ _ _ _ := rfl
  pivot := ()
  pivot_mem := trivial
  exists_nsmul_mem _ _ := ⟨0, fun _ _ => trivial⟩
  exists_aut _ := ⟨AlgEquiv.refl, id, fun _ => ⟨1, (one_smul R _).symm⟩,
    fun _ _ => ⟨(), trivial, rfl⟩⟩

/-- The data carried along an isomorphism of algebras. -/
def map (X : LeadingLift R A) (e : A ≃ₐ[R] B) : LeadingLift R B where
  __ := X
  b := X.b.map e.toLinearEquiv
  c t := e (X.c t)
  c_eq t ht := congrArg e (X.c_eq t ht)
  exists_ess s := by
    obtain ⟨t, ht, hle, r, hr⟩ := X.exists_ess s
    exact ⟨t, ht, hle, r, by rw [hr, map_smul]⟩
  exists_prod s s' := by
    obtain ⟨s'', hv, a, ha, h⟩ := X.exists_prod s s'
    refine ⟨s'', hv, a, ha, ?_⟩
    have h' := mem_map_of_mem (f := e.toLinearMap) h
    rw [map_span, ← Set.image_comp] at h'
    simpa [map_sub, map_smul, map_mul, Function.comp_def] using h'
  exists_aut s := by
    obtain ⟨f, σ, hf, hσ⟩ := X.exists_aut s
    refine ⟨(e.symm.trans f).trans e, σ, fun i => ?_, hσ⟩
    obtain ⟨r, hr⟩ := hf i
    exact ⟨r, by simp [hr]⟩

/-- The data of the opposite algebra. -/
def op (X : LeadingLift R A) : LeadingLift R Aᵐᵒᵖ where
  __ := X
  b := X.b.map (MulOpposite.opLinearEquiv R)
  c t := MulOpposite.op (X.c t)
  c_eq t ht := congrArg MulOpposite.op (X.c_eq t ht)
  exists_ess s := by
    obtain ⟨t, ht, hle, r, hr⟩ := X.exists_ess s
    exact ⟨t, ht, hle, r, by rw [hr, MulOpposite.op_smul]⟩
  exists_prod s s' := by
    obtain ⟨s'', hv, a, ha, h⟩ := X.exists_prod s' s
    refine ⟨s'', hv.trans (add_comm _ _), a, ha, ?_⟩
    have h' := mem_map_of_mem (f := (MulOpposite.opLinearEquiv R (M := A)).toLinearMap) h
    rw [map_span, ← Set.image_comp, add_comm] at h'
    simpa [map_sub, MulOpposite.op_mul, Function.comp_def] using h'
  exists_aut s := by
    obtain ⟨f, σ, hf, hσ⟩ := X.exists_aut s
    refine ⟨AlgEquiv.op f, σ, fun i => ?_, hσ⟩
    obtain ⟨r, hr⟩ := hf i
    exact ⟨r, by simp [hr]⟩

/-- Tensors of two combinations of lifts are combinations of tensors of lifts. -/
theorem tmul_mem_span {M N L L' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {f : L → M} {f' : L' → N} {s : Set L} {s' : Set L'} {U : Set (L × L')} {x : M}
    {y : N} (hx : x ∈ span R (f '' s)) (hy : y ∈ span R (f' '' s'))
    (hU : ∀ t ∈ s, ∀ t' ∈ s', (t, t') ∈ U) :
    x ⊗ₜ[R] y ∈ span R ((fun p : L × L' => f p.1 ⊗ₜ[R] f' p.2) '' U) := by
  have h := apply_mem_map₂ (TensorProduct.mk R M N) hx hy
  rw [map₂_span_span] at h
  refine span_mono ?_ h
  rintro _ ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, rfl⟩
  exact ⟨(t, t'), hU t ht t' ht', rfl⟩

variable [NoZeroDivisors R]

/-- The product of two lifts of a tensor product, up to smaller ones. -/
theorem exists_prod_tensor (X : LeadingLift R A) (Y : LeadingLift R B) (s s' : X.L × Y.L) :
    ∃ s'' : X.L × Y.L,
      (X.vec s''.1, Y.vec s''.2) = (X.vec s.1, Y.vec s.2) + (X.vec s'.1, Y.vec s'.2) ∧
      ∃ a : R, a ≠ 0 ∧
        (X.c s.1 ⊗ₜ[R] Y.c s.2) * (X.c s'.1 ⊗ₜ[R] Y.c s'.2) - a • (X.c s''.1 ⊗ₜ[R] Y.c s''.2) ∈
          span R ((fun p : X.L × Y.L => X.c p.1 ⊗ₜ[R] Y.c p.2) ''
            {t | (t.1 ∈ X.ess ∧ t.2 ∈ Y.ess) ∧
              (X.vec t.1, Y.vec t.2) < (X.vec s.1, Y.vec s.2) + (X.vec s'.1, Y.vec s'.2)}) := by
  obtain ⟨u, hu, a, ha, hr⟩ := X.exists_prod s.1 s'.1
  obtain ⟨v, hv, a', ha', hr'⟩ := Y.exists_prod s.2 s'.2
  obtain ⟨u₀, hu₀, hle, ρ, hρ⟩ := X.exists_ess u
  obtain ⟨v₀, hv₀, hle', ρ', hρ'⟩ := Y.exists_ess v
  refine ⟨(u, v), Prod.ext hu hv, a * a', mul_ne_zero ha ha', ?_⟩
  set r := X.c s.1 * X.c s'.1 - a • X.c u with hr₀
  set r' := Y.c s.2 * Y.c s'.2 - a' • Y.c v with hr₀'
  have e : (X.c s.1 ⊗ₜ[R] Y.c s.2) * (X.c s'.1 ⊗ₜ[R] Y.c s'.2) -
      (a * a') • (X.c u ⊗ₜ[R] Y.c v) =
        r ⊗ₜ[R] r' + (a' * ρ') • (r ⊗ₜ[R] Y.c v₀) + (a * ρ) • (X.c u₀ ⊗ₜ[R] r') := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,
      show X.c s.1 * X.c s'.1 = r + a • X.c u by rw [hr₀]; abel,
      show Y.c s.2 * Y.c s'.2 = r' + a' • Y.c v by rw [hr₀']; abel, hρ, hρ']
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    match_scalars <;> ring
  rw [e]
  have hu' : X.vec u₀ ≤ X.vec s.1 + X.vec s'.1 := hu ▸ hle
  have hv' : Y.vec v₀ ≤ Y.vec s.2 + Y.vec s'.2 := hv ▸ hle'
  refine add_mem (add_mem ?_ (smul_mem _ _ ?_)) (smul_mem _ _ ?_)
  · exact tmul_mem_span hr hr' fun t ht t' ht' =>
      ⟨⟨ht.1, ht'.1⟩, Prod.mk_lt_mk_of_lt_of_le ht.2 ht'.2.le⟩
  · exact tmul_mem_span (s' := {v₀}) hr (subset_span ⟨v₀, rfl, rfl⟩) fun t ht t' ht' =>
      ⟨⟨ht.1, ht' ▸ hv₀⟩, Prod.mk_lt_mk_of_lt_of_le ht.2 (ht' ▸ hv')⟩
  · exact tmul_mem_span (s := {u₀}) (subset_span ⟨u₀, rfl, rfl⟩) hr' fun t ht t' ht' =>
      ⟨⟨ht ▸ hu₀, ht'.1⟩, Prod.mk_lt_mk_of_le_of_lt (ht ▸ hu') ht'.2⟩

/-- The data of a tensor product. -/
def tensor (X : LeadingLift R A) (Y : LeadingLift R B) : LeadingLift R (A ⊗[R] B) where
  ι := X.ι × Y.ι
  L := X.L × Y.L
  V := X.V × Y.V
  D := X.D ×ₗ Y.D
  K := X.K ×ₗ Y.K
  b := X.b.tensorProduct Y.b
  c p := X.c p.1 ⊗ₜ[R] Y.c p.2
  vec p := (X.vec p.1, Y.vec p.2)
  ess := {p | p.1 ∈ X.ess ∧ p.2 ∈ Y.ess}
  cls p := (X.cls p.1, Y.cls p.2)
  c_eq t ht := by rw [Module.Basis.tensorProduct_apply, ← X.c_eq _ ht.1, ← Y.c_eq _ ht.2]
  exists_ess s := by
    obtain ⟨t, ht, hle, r, hr⟩ := X.exists_ess s.1
    obtain ⟨t', ht', hle', r', hr'⟩ := Y.exists_ess s.2
    exact ⟨(t, t'), ⟨ht, ht'⟩, ⟨hle, hle'⟩, r * r',
      by rw [hr, hr', TensorProduct.smul_tmul_smul]⟩
  exists_prod := exists_prod_tensor X Y
  deg v := toLex (X.deg v.1, Y.deg v.2)
  deg_add s s' := congrArg toLex (Prod.ext (X.deg_add _ _) (Y.deg_add _ _))
  deg_lt t s h := by
    rcases Prod.lt_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (X.deg_lt _ _ h1))
    · rcases (X.deg_mono h1).lt_or_eq with h | h
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h, Y.deg_lt _ _ h2⟩)
  d i := toLex (X.d i.1, Y.d i.2)
  d_le t ht := Prod.Lex.toLex_mono ⟨X.d_le _ ht.1, Y.d_le _ ht.2⟩
  exists_lift i := by
    obtain ⟨t, ht, hc, hd⟩ := X.exists_lift i.1
    obtain ⟨t', ht', hc', hd'⟩ := Y.exists_lift i.2
    exact ⟨(t, t'), ⟨ht, ht'⟩, Prod.ext hc hc', congrArg toLex (Prod.ext hd hd')⟩
  M := X.M ×ˢ Y.M
  M' := X.M' ×ˢ Y.M'
  subset := Set.prod_mono X.subset Y.subset
  add_mem_M _ hk _ hk' := ⟨X.add_mem_M _ hk.1 _ hk'.1, Y.add_mem_M _ hk.2 _ hk'.2⟩
  mem_ess _ hs := ⟨X.mem_ess _ hs.1, Y.mem_ess _ hs.2⟩
  le_d _ hs := Prod.Lex.toLex_mono ⟨X.le_d _ hs.1, Y.le_d _ hs.2⟩
  key v := toLex (X.key v.1, Y.key v.2)
  key_add k k' := congrArg toLex (Prod.ext (X.key_add _ _) (Y.key_add _ _))
  key_eq s s' hs hs' e := congrArg toLex (Prod.ext
    (X.key_eq _ _ hs.1 hs'.1 (congrArg Prod.fst e)) (Y.key_eq _ _ hs.2 hs'.2 (congrArg Prod.snd e)))
  cls_eq s s' hs hs' e := Prod.ext
    (X.cls_eq _ _ hs.1 hs'.1 (congrArg (fun z => (ofLex z).1) e))
    (Y.cls_eq _ _ hs.2 hs'.2 (congrArg (fun z => (ofLex z).2) e))
  pivot := (X.pivot, Y.pivot)
  pivot_mem := ⟨X.pivot_mem, Y.pivot_mem⟩
  exists_nsmul_mem g hg := by
    obtain ⟨N, hN⟩ := X.exists_nsmul_mem g.1 hg.1
    obtain ⟨N', hN'⟩ := Y.exists_nsmul_mem g.2 hg.2
    exact ⟨max N N', fun n hn =>
      ⟨hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn)⟩⟩
  exists_aut s := by
    classical
    obtain ⟨e, σ, he, hσ⟩ := X.exists_aut (s.image Prod.fst)
    obtain ⟨e', σ', he', hσ'⟩ := Y.exists_aut (s.image Prod.snd)
    refine ⟨Algebra.TensorProduct.congr e e', Prod.map σ σ', fun i => ?_, fun i hi => ?_⟩
    · obtain ⟨r, hr⟩ := he i.1
      obtain ⟨r', hr'⟩ := he' i.2
      refine ⟨r * r', ?_⟩
      rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply']
      simp [hr, hr', ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    · obtain ⟨t, ht, hc⟩ := hσ i.1 (Finset.mem_image_of_mem _ hi)
      obtain ⟨t', ht', hc'⟩ := hσ' i.2 (Finset.mem_image_of_mem _ hi)
      exact ⟨(t, t'), ⟨ht, ht'⟩, Prod.ext hc hc'⟩

end LeadingLift

end Skein.GradedDomain
