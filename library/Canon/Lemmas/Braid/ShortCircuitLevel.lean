/-
The lower central series of the union of the pure braid groups, level by level.
-/
import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.Combing.Basic

/-!
# The lower central series of `P_∞` at a finite level

The group `P_∞` is the union of the pure braid groups on `1, 3, 5, …` strands. Forgetting the
last strand of a pure braid is a homomorphism that undoes the addition of a straight strand, so
every group `P_{2j+1}` is a retract of the groups above it. Hence a relation between two pure
braids modulo the term `γ_n` of the lower central series of `P_∞` already holds in the pure braid
group on the larger of their two numbers of strands.

## Main definitions

* `Braid.PureBraidGroup.forgetLast n`: the homomorphism from `P_{n+1}` to `P_n` that forgets the
  last strand.

## Main results

* `Braid.InfinitePureBraidGroup.exists_retraction`: `P_{2i+1}` is a retract of `P_{2j+1}` for
  `i ≤ j`.
* `Braid.InfinitePureBraidGroup.exists_of_mem_lowerCentralSeries`: an element of a term of the
  lower central series of `P_∞` comes from the same term for some `P_{2m+1}`.
* `Braid.InfinitePureBraidGroup.stabiliseLE_mul_inv_mem`: the relation at a finite level.
-/

open scoped commutatorElement

namespace Braid

namespace PureBraidGroup

/-- The homomorphism from the pure braid group on `n + 1` strands to the pure braid group on `n`
strands that forgets the last strand: the projection of the combing
`P_{n+1} ≃ F_n ⋊ P_n` to its second factor. -/
noncomputable def forgetLast (n : ℕ) : ↥(PureBraidGroup (n + 1)) →* ↥(PureBraidGroup n) :=
  SemidirectProduct.rightHom.comp (combing n).toMonoidHom

/-- Forgetting the straight strand that was added after the last strand gives back the braid. -/
theorem forgetLast_inclSucc (n : ℕ) (p : ↥(PureBraidGroup n)) :
    forgetLast n (inclSucc n p) = p := by
  have e : inclSucc n p = (combing n).symm (SemidirectProduct.inr p) :=
    Subtype.ext (combing_symm_inr n p).symm
  show SemidirectProduct.rightHom (combing n (inclSucc n p)) = p
  rw [e, MulEquiv.apply_symm_apply, SemidirectProduct.rightHom_inr]

end PureBraidGroup

namespace InfinitePureBraidGroup

open PureBraidGroup

/-- A homomorphism of groups takes each term of the lower central series into the same term. -/
theorem map_mem_lowerCentralSeries {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ)
    {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries n) :
    f x ∈ (⊤ : Subgroup H).lowerCentralSeries n := by
  induction n generalizing x with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hx ⊢
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨p, hp, q, -, rfl⟩ := hy
      exact Subgroup.subset_closure ⟨f p, ih hp, f q, Subgroup.mem_top _,
        (map_commutatorElement f p q).symm⟩
    | one => rw [map_one]; exact one_mem _
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
    | inv y _ hy => rw [map_inv]; exact inv_mem hy

/-- The homomorphism from the pure braid group on `2 * k + 3` strands to the pure braid group on
`2 * k + 1` strands that forgets the last two strands. -/
noncomputable def destabilise (k : ℕ) :
    ↥(PureBraidGroup (2 * (k + 1) + 1)) →* ↥(PureBraidGroup (2 * k + 1)) :=
  (forgetLast (2 * k + 1)).comp (forgetLast (2 * k + 1 + 1))

/-- Forgetting the two straight strands that the stabilisation adds gives the braid back. -/
theorem destabilise_stabilise (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    destabilise k (stabilise k x) = x := by
  show forgetLast _ (forgetLast _ (inclSucc _ (inclSucc _ x))) = x
  rw [forgetLast_inclSucc, forgetLast_inclSucc]

/-- The iterated stabilisation over no step is the identity. -/
theorem stabiliseLE_self (i : ℕ) (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE (le_refl i) x = x := by
  simp [stabiliseLE]

/-- The iterated stabilisation over one more step is followed by one stabilisation. -/
theorem stabiliseLE_step {i j : ℕ} (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE (Nat.le_succ_of_le h) x = stabilise j (stabiliseLE h x) := by
  simp only [stabiliseLE]
  rw [Nat.leRec_succ _ _ h]
  rfl

/-- The pure braid group on `2 * i + 1` strands is a retract of the pure braid group on
`2 * j + 1` strands for `i ≤ j`: some homomorphism undoes the iterated stabilisation. -/
theorem exists_retraction {i j : ℕ} (h : i ≤ j) :
    ∃ r : ↥(PureBraidGroup (2 * j + 1)) →* ↥(PureBraidGroup (2 * i + 1)),
      ∀ x, r (stabiliseLE h x) = x := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨MonoidHom.id _, fun x => stabiliseLE_self i x⟩
  | succ m hm ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.comp (destabilise m), fun x => ?_⟩
    rw [stabiliseLE_step hm]
    show r (destabilise m (stabilise m (stabiliseLE hm x))) = x
    rw [destabilise_stabilise, hr]

/-- The iterated stabilisation is injective. -/
theorem injective_stabiliseLE {i j : ℕ} (h : i ≤ j) : Function.Injective (stabiliseLE h) := by
  obtain ⟨r, hr⟩ := exists_retraction h
  intro x y hxy
  rw [← hr x, ← hr y, hxy]

/-- A pure braid and its iterated stabilisation give the same element of `P_∞`. -/
theorem of_apply_stabiliseLE {i j : ℕ} (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))) :
    of j (stabiliseLE h x) = of i x :=
  (DirectLimit.eq_of_le (F := fun k : ℕ => ↥(PureBraidGroup (2 * k + 1)))
    (f := fun _ _ h => stabiliseLE h) ⟨i, x⟩ j h).symm

/-- The iterated stabilisations compose. -/
theorem stabiliseLE_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE hjk (stabiliseLE hij x) = stabiliseLE (hij.trans hjk) x :=
  DirectedSystem.map_map (f := fun _ _ h => ⇑(stabiliseLE h)) hij hjk x

/-- An element of the term `n` of the lower central series of `P_∞` comes from an element of the
term `n` of the lower central series of the pure braid group on `2 * m + 1` strands, for some
`m`. -/
theorem exists_of_mem_lowerCentralSeries (n : ℕ) {x : InfinitePureBraidGroup}
    (hx : x ∈ (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries n) :
    ∃ (m : ℕ) (c : ↥(PureBraidGroup (2 * m + 1))),
      c ∈ (⊤ : Subgroup ↥(PureBraidGroup (2 * m + 1))).lowerCentralSeries n ∧ of m c = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨k, y, rfl⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h => stabiliseLE h) x
    exact ⟨k, y, Subgroup.mem_top _, rfl⟩
  | succ n ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨p, hp, q, -, rfl⟩ := hy
      obtain ⟨m, c, hc, rfl⟩ := ih hp
      obtain ⟨m', d, rfl⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h => stabiliseLE h) q
      refine ⟨max m m', ⁅stabiliseLE (le_max_left m m') c, stabiliseLE (le_max_right m m') d⁆,
        ?_, ?_⟩
      · exact Subgroup.commutator_mem_commutator (map_mem_lowerCentralSeries _ n hc)
          (Subgroup.mem_top _)
      · rw [map_commutatorElement, of_apply_stabiliseLE, of_apply_stabiliseLE]
        rfl
    | one => exact ⟨0, 1, one_mem _, map_one _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨m, c, hc, rfl⟩ := hy
      obtain ⟨m', d, hd, rfl⟩ := hz
      refine ⟨max m m', stabiliseLE (le_max_left m m') c * stabiliseLE (le_max_right m m') d,
        mul_mem (map_mem_lowerCentralSeries _ _ hc) (map_mem_lowerCentralSeries _ _ hd), ?_⟩
      rw [map_mul, of_apply_stabiliseLE, of_apply_stabiliseLE]
    | inv y _ hy =>
      obtain ⟨m, c, hc, rfl⟩ := hy
      exact ⟨m, c⁻¹, inv_mem hc, map_inv _ _⟩

/-- **A relation modulo the lower central series of `P_∞` holds at a finite level.** Let `x` and
`y` be pure braids on `2 * i + 1` and `2 * j + 1` strands with `i ≤ j`, and let the elements of
`P_∞` that they give differ by an element of the term `n` of the lower central series of `P_∞`.
Then `x`, with straight strands added, and `y` differ by an element of the term `n` of the lower
central series of the pure braid group on `2 * j + 1` strands. -/
theorem stabiliseLE_mul_inv_mem (n : ℕ) {i j : ℕ} (hij : i ≤ j)
    (x : ↥(PureBraidGroup (2 * i + 1))) (y : ↥(PureBraidGroup (2 * j + 1)))
    (h : of i x * (of j y)⁻¹ ∈ (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries n) :
    stabiliseLE hij x * y⁻¹ ∈
      (⊤ : Subgroup ↥(PureBraidGroup (2 * j + 1))).lowerCentralSeries n := by
  obtain ⟨m, c, hc, hcx⟩ := exists_of_mem_lowerCentralSeries n h
  have hjM : j ≤ max j m := le_max_left j m
  have hmM : m ≤ max j m := le_max_right j m
  obtain ⟨r, hr⟩ := exists_retraction hjM
  have e1 : of (max j m) (stabiliseLE hmM c) =
      of (max j m) (stabiliseLE (hij.trans hjM) x * (stabiliseLE hjM y)⁻¹) := by
    rw [map_mul, map_inv, of_apply_stabiliseLE, of_apply_stabiliseLE, of_apply_stabiliseLE, hcx]
  have e2 : stabiliseLE hmM c = stabiliseLE (hij.trans hjM) x * (stabiliseLE hjM y)⁻¹ :=
    DirectLimit.mk_injective (f := fun _ _ h => stabiliseLE h)
      (fun _ _ h => injective_stabiliseLE h) (max j m) e1
  have e3 : r (stabiliseLE hmM c) = stabiliseLE hij x * y⁻¹ := by
    rw [e2, map_mul, map_inv, hr, ← stabiliseLE_comp hij hjM, hr]
  rw [← e3]
  exact map_mem_lowerCentralSeries r n (map_mem_lowerCentralSeries _ n hc)

end InfinitePureBraidGroup

end Braid
