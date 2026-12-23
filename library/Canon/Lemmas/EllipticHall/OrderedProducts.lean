/-
Ordered products of a family on the lattice which has the bracket.
-/
import Canon.Lemmas.EllipticHall.BracketBases
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Straightening

Let a family `w` on the lattice have the bracket `[w_x, w_y] = (s^D - s^(-D)) w_(x+y)`,
`D = det x y`.  The bracket rewrites every product of members as a combination of ordered ones, over
any ring of coefficients.  So an algebra which the family generates, and in which the ordered
products are independent, has no other relations.

## Main results

* `Supplements.span_pairwise_eq_top`: ordered products span an algebra which the family generates.
* `Supplements.existsUnique_algHom_of_bracket`: the universal property, if they are independent.
-/

noncomputable section

namespace Supplements

open EllipticHall

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {s : Rˣ} {w : ℤ × ℤ → A}
  (hw : ∀ x y, SatisfiesBracket s w x y) (r : ℤ × ℤ → ℤ × ℤ → Prop) [DecidableRel r] [Std.Total r]
  [IsTrans (ℤ × ℤ) r]

include hw

/-- Every product is a combination of ordered products that are no longer. -/
theorem prod_mem_span_pairwise (l : List (ℤ × ℤ)) :
    (l.map w).prod ∈ Submodule.span R ((fun m : List (ℤ × ℤ) => (m.map w).prod) ''
      {m | m.Pairwise r ∧ m.length ≤ l.length}) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    set S := Submodule.span R ((fun m : List (ℤ × ℤ) => (m.map w).prod) ''
      {m | m.Pairwise r ∧ m.length ≤ n})
    have hperm : ∀ {a b : List (ℤ × ℤ)}, a.Perm b → ∀ p q : List (ℤ × ℤ),
        (p ++ a ++ q).length ≤ n →
        ((p ++ a ++ q).map w).prod - ((p ++ b ++ q).map w).prod ∈ S := by
      intro a b hab
      induction hab with
      | nil => intro p q _; rw [sub_self]; exact zero_mem _
      | @cons z a b _ ih' =>
        intro p q hl
        simpa using ih' (p ++ [z]) q (by simpa using hl)
      | @swap z z' t =>
        intro p q hl
        have e : ((p ++ z' :: z :: t ++ q).map w).prod - ((p ++ z :: z' :: t ++ q).map w).prod =
            qDiff s (det z' z) • ((p ++ (z' + z) :: t ++ q).map w).prod := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc,
            ← hw z' z]
          noncomm_ring
        rw [e]
        simp only [List.length_append, List.length_cons] at hl
        refine Submodule.smul_mem _ _ ?_
        have hle : (p ++ (z' + z) :: t ++ q).length ≤ n := by simp; omega
        have hlt : (p ++ (z' + z) :: t ++ q).length < n := by simp; omega
        refine Submodule.span_mono (Set.image_mono ?_) (ih _ hlt _ rfl)
        rintro m ⟨hm1, hm2⟩
        exact ⟨hm1, hm2.trans hle⟩
      | @trans a b c hab' _ h1 h2 =>
        intro p q hl
        have := add_mem (h1 p q hl) (h2 p q (by simpa [hab'.length_eq] using hl))
        simpa using this
    have := hperm (List.perm_insertionSort r l).symm [] [] (by simp [hn])
    simp only [List.nil_append, List.append_nil] at this
    refine (sub_add_cancel (l.map w).prod _).symm ▸ add_mem this
      (Submodule.subset_span ⟨_, ⟨List.pairwise_insertionSort r l, ?_⟩, rfl⟩)
    simp [hn]

/-- Ordered products without the vector zero span an algebra which the family generates. -/
theorem span_pairwise_eq_top (h0 : w 0 = 0) (hgen : Algebra.adjoin R (Set.range w) = ⊤) :
    Submodule.span R (Set.range fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map w).prod) = ⊤ := by
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← hgen, Algebra.adjoin_eq_span, Submodule.span_le]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  obtain ⟨l, rfl⟩ : t ∈ Set.range (List.map w) := by
    rw [Set.range_list_map]
    exact ht
  refine Submodule.span_le.2 ?_ (prod_mem_span_pairwise hw r l)
  rintro _ ⟨m, ⟨hm, -⟩, rfl⟩
  by_cases h : (0 : ℤ × ℤ) ∈ m
  · have : (m.map w).prod = 0 := List.prod_eq_zero (List.mem_map.2 ⟨0, h, h0⟩)
    simp [this]
  · exact Submodule.subset_span ⟨⟨m, hm, h⟩, rfl⟩

/-- A homomorphism under which the images of the ordered products are independent is injective. -/
theorem injective_of_linearIndependent (h0 : w 0 = 0) (hgen : Algebra.adjoin R (Set.range w) = ⊤)
    {M : Type*} [AddCommGroup M] [Module R M] (f : A →ₗ[R] M)
    (hf : LinearIndependent R fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      f (l.1.map w).prod) : Function.Injective f := by
  have hd := Submodule.range_ker_disjoint hf
  rw [span_pairwise_eq_top hw r h0 hgen, top_disjoint] at hd
  exact LinearMap.ker_eq_bot.1 hd

/-- **The universal property**: the bracket is the only relation of a family which generates and
whose ordered products are independent. -/
theorem existsUnique_algHom_of_bracket (h0 : w 0 = 0)
    (hgen : Algebra.adjoin R (Set.range w) = ⊤)
    (hind : LinearIndependent R fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map w).prod) {B : Type*} [Ring B] [Algebra R B] {w' : ℤ × ℤ → B} (h0' : w' 0 = 0)
    (hw' : ∀ x y, SatisfiesBracket s w' x y) : ∃! φ : A →ₐ[R] B, ∀ x, φ (w x) = w' x := by
  -- the graph of the homomorphism is generated by the pairs of members
  let C := Algebra.adjoin R (Set.range fun x => (w x, w' x))
  let u : ℤ × ℤ → C := fun x => ⟨(w x, w' x), Algebra.subset_adjoin ⟨x, rfl⟩⟩
  have hu : ∀ x y, SatisfiesBracket s u x y := fun x y =>
    Subtype.ext (Prod.ext (hw x y) (hw' x y))
  have hgu : Algebra.adjoin R (Set.range u) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := R) (s := Set.range fun x => (w x, w' x))]
    congr 1
    ext c
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let f : C →ₐ[R] A := (AlgHom.fst R A B).comp C.val
  have hf : Function.Injective f := by
    refine injective_of_linearIndependent hu r (Subtype.ext (Prod.ext h0 h0')) hgu f.toLinearMap ?_
    have e : (fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
        f.toLinearMap (l.1.map u).prod) = fun l => (l.1.map w).prod := funext fun l => by
      rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
      rfl
    rwa [e]
  have hf' : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, rfl⟩
  let e := AlgEquiv.ofBijective f ⟨hf, hf'⟩
  have hφ : ∀ x, (((AlgHom.snd R A B).comp C.val).comp e.symm.toAlgHom) (w x) = w' x := fun x =>
    congrArg (fun c : C => (c : A × B).2) (e.symm_apply_eq.2 rfl : e.symm (w x) = u x)
  refine ⟨_, hφ, fun ψ hψ => AlgHom.ext_of_adjoin_eq_top hgen ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [hψ, hφ]

end Supplements
