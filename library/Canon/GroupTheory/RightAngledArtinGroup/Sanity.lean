import Canon.GroupTheory.RightAngledArtinGroup
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for right-angled Artin groups

* the universal property: the homomorphisms out of the group are the families of elements that
  commute along the edges;
* two generators commute exactly when they are equal or adjacent;
* the two extreme graphs: no edge gives the free group, all edges give a commutative group, and
  a single edge gives `ℤ × ℤ`;
* the generators are distinct, have infinite order and generate;
* the path with three vertices is not commutative, the empty graph on no vertex gives the
  trivial group;
* the group of the graph of the braid group, with `σᵢ σₖ = σₖ σᵢ` for `|i - k| ≥ 2` only.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The universal property: a family of elements of a group that commute along the edges extends
in exactly one way to a homomorphism on the right-angled Artin group. -/
theorem rightAngledArtinGroup_existsUnique_hom {H : Type*} [Group H] (f : V → H)
    (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u) :
    ∃! φ : G.RightAngledArtinGroup →* H, ∀ v, φ (G.artinGenerator v) = f v := by
  refine ⟨PresentedGroup.toGroup (f := f) (rels := G.edgeCommutators) ?_, fun v => ?_,
    fun ψ hψ => ?_⟩
  · rintro r ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [hf u v huv, mul_inv_cancel_right, mul_inv_cancel]
  · exact PresentedGroup.toGroup.of _
  · exact PresentedGroup.ext fun v => (hψ v).trans (PresentedGroup.toGroup.of _).symm

/-- The generators at the ends of an edge commute. -/
theorem artinGenerator_commute_of_adj {u v : V} (h : G.Adj u v) :
    Commute (G.artinGenerator u) (G.artinGenerator v) := by
  have e := PresentedGroup.one_of_mem (rels := G.edgeCommutators)
    (show FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ ∈
      G.edgeCommutators from ⟨u, v, h, rfl⟩)
  simp only [map_mul, map_inv] at e
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)

/-- Two generators commute exactly when their vertices are equal or adjacent. -/
theorem artinGenerator_commute_iff (u v : V) :
    Commute (G.artinGenerator u) (G.artinGenerator v) ↔ u = v ∨ G.Adj u v := by
  classical
  constructor
  · intro h
    by_contra hne
    simp only [not_or] at hne
    have hf : ∀ x y, G.Adj x y →
        (if x = u then Equiv.swap (0 : Fin 3) 1 else if x = v then Equiv.swap 1 2 else 1) *
            (if y = u then Equiv.swap (0 : Fin 3) 1 else if y = v then Equiv.swap 1 2 else 1) =
          (if y = u then Equiv.swap (0 : Fin 3) 1 else if y = v then Equiv.swap 1 2 else 1) *
            (if x = u then Equiv.swap (0 : Fin 3) 1 else if x = v then Equiv.swap 1 2 else 1) := by
      intro x y hxy
      by_cases hxu : x = u <;> by_cases hyu : y = u <;> by_cases hxv : x = v <;>
        by_cases hyv : y = v <;> simp_all [G.adj_comm]
    obtain ⟨φ, hφ, -⟩ := rightAngledArtinGroup_existsUnique_hom G _ hf
    have e : φ (G.artinGenerator u * G.artinGenerator v) =
        φ (G.artinGenerator v * G.artinGenerator u) := congrArg φ h
    simp only [map_mul, hφ, if_pos, if_neg (Ne.symm hne.1)] at e
    revert e
    decide
  · rintro (rfl | h)
    · exact Commute.refl _
    · exact artinGenerator_commute_of_adj G h

/-- The generators generate the group. -/
theorem closure_range_artinGenerator : Subgroup.closure (Set.range G.artinGenerator) = ⊤ :=
  PresentedGroup.closure_range_of G.edgeCommutators

/-- A generator has infinite order. -/
theorem artinGenerator_zpow_eq_one_iff (v : V) (k : ℤ) :
    G.artinGenerator v ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  obtain ⟨φ, hφ, -⟩ := rightAngledArtinGroup_existsUnique_hom G
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) fun _ _ _ => rfl
  have e := congrArg (fun x => Multiplicative.toAdd (φ x)) h
  simpa [hφ] using e

/-- Different vertices have different generators. -/
theorem artinGenerator_injective : Function.Injective G.artinGenerator := by
  classical
  intro u v h
  by_contra hne
  obtain ⟨φ, hφ, -⟩ := rightAngledArtinGroup_existsUnique_hom G
    (fun x => Multiplicative.ofAdd (if x = u then (1 : ℤ) else 0)) fun _ _ _ => mul_comm _ _
  have e := congrArg φ h
  simp [hφ, Ne.symm hne] at e

/-- Without edges the group is free on the vertices. -/
theorem rightAngledArtinGroup_bot_equiv_freeGroup :
    ∃ e : (⊥ : SimpleGraph V).RightAngledArtinGroup ≃* FreeGroup V,
      ∀ v, e ((⊥ : SimpleGraph V).artinGenerator v) = FreeGroup.of v := by
  obtain ⟨φ, hφ, -⟩ := rightAngledArtinGroup_existsUnique_hom (⊥ : SimpleGraph V) FreeGroup.of
    fun _ _ h => (bot_adj _ _).mp h |>.elim
  refine ⟨MonoidHom.toMulEquiv φ (FreeGroup.lift (⊥ : SimpleGraph V).artinGenerator) ?_ ?_, hφ⟩
  · refine PresentedGroup.ext fun v => ?_
    show FreeGroup.lift _ (φ ((⊥ : SimpleGraph V).artinGenerator v)) = _
    rw [hφ, FreeGroup.lift_apply_of]
    rfl
  · refine FreeGroup.ext_hom _ _ fun v => ?_
    simp [hφ]

/-- With all edges the group is commutative. -/
theorem rightAngledArtinGroup_top_comm (x y : (⊤ : SimpleGraph V).RightAngledArtinGroup) :
    x * y = y * x := by
  let t := (⊤ : SimpleGraph V)
  have hgen : ∀ u v, Commute (t.artinGenerator u) (t.artinGenerator v) := fun u v =>
    (artinGenerator_commute_iff t u v).mpr ((em (u = v)).imp_right fun h => (top_adj u v).mpr h)
  have h1 : ∀ u z, Commute (t.artinGenerator u) z := by
    intro u z
    have : z ∈ Subgroup.closure (Set.range t.artinGenerator) := by
      rw [closure_range_artinGenerator]; trivial
    induction this using Subgroup.closure_induction with
    | mem z hz => obtain ⟨v, rfl⟩ := hz; exact hgen u v
    | one => exact Commute.one_right _
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | inv _ _ ha => exact ha.inv_right
  have : x ∈ Subgroup.closure (Set.range t.artinGenerator) := by
    rw [closure_range_artinGenerator]; trivial
  induction this using Subgroup.closure_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h1 v y
  | one => simp
  | mul _ _ _ _ ha hb => exact Commute.mul_left ha hb
  | inv _ _ ha => exact Commute.inv_left ha

/-- A single edge gives `ℤ × ℤ`, the generators going to the two unit vectors. -/
theorem rightAngledArtinGroup_edge_equiv_prod :
    ∃ e : (⊤ : SimpleGraph Bool).RightAngledArtinGroup ≃*
        Multiplicative ℤ × Multiplicative ℤ,
      e ((⊤ : SimpleGraph Bool).artinGenerator true) = (Multiplicative.ofAdd 1, 1) ∧
        e ((⊤ : SimpleGraph Bool).artinGenerator false) = (1, Multiplicative.ofAdd 1) := by
  let t := (⊤ : SimpleGraph Bool)
  obtain ⟨φ, hφ, -⟩ := rightAngledArtinGroup_existsUnique_hom t
    (fun b => if b then ((Multiplicative.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ)
      else (1, Multiplicative.ofAdd 1)) fun _ _ _ => mul_comm _ _
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* t.RightAngledArtinGroup :=
    { toFun := fun p => t.artinGenerator true ^ p.1.toAdd * t.artinGenerator false ^ p.2.toAdd
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        rw [mul_assoc, mul_assoc, ← mul_assoc (t.artinGenerator true ^ q.1.toAdd),
          rightAngledArtinGroup_top_comm (t.artinGenerator true ^ q.1.toAdd)
            (t.artinGenerator false ^ p.2.toAdd), mul_assoc] }
  refine ⟨MonoidHom.toMulEquiv φ ψ ?_ ?_, hφ true, hφ false⟩
  · refine PresentedGroup.ext fun b => ?_
    show ψ (φ (t.artinGenerator b)) = t.artinGenerator b
    rw [hφ]
    cases b <;> simp [ψ]
  · refine MonoidHom.ext fun p => ?_
    simp [ψ, hφ, ← ofAdd_zsmul]

/-- The path with three vertices does not give a commutative group, although its middle
generator is central. -/
theorem rightAngledArtinGroup_path_not_comm :
    ¬ ∀ x y : (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3)).RightAngledArtinGroup,
      x * y = y * x := by
  intro h
  rcases (artinGenerator_commute_iff _ 0 2).mp (h _ _) with h' | h'
  · exact absurd h' (by decide)
  · simp at h'

/-- In the right-angled Artin group attached to the braid group, `σᵢ` and `σₖ` commute exactly
when they are equal or at least two apart; in particular neighbours do not. -/
theorem rightAngledArtinGroup_braid_commute_iff (n : ℕ) (i k : Fin n) :
    Commute ((fromRel fun a b : Fin n => a.val + 2 ≤ b.val).artinGenerator i)
        ((fromRel fun a b : Fin n => a.val + 2 ≤ b.val).artinGenerator k) ↔
      i = k ∨ i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val := by
  rw [artinGenerator_commute_iff, fromRel_adj]
  by_cases h : i = k <;> simp [h]

/-- No vertex gives the trivial group. -/
theorem rightAngledArtinGroup_subsingleton [IsEmpty V] :
    ∀ x : G.RightAngledArtinGroup, x = 1 := by
  intro x
  have : x ∈ Subgroup.closure (Set.range G.artinGenerator) := by
    rw [closure_range_artinGenerator]; trivial
  simpa [Set.range_eq_empty] using this

end SimpleGraph
