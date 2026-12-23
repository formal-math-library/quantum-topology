import Canon.GroupTheory.GraphOfGroups
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tests for graphs of groups

The examples are the amalgam graph `A ← C → B` with one edge, the graph with one vertex `ℤ` and
one loop whose two homomorphisms are the identity and multiplication by `2`, the infinite
sequence `ℤ → ℤ → ℤ → ⋯` with multiplication by `n`, the star graph with trivial central group
and the graph `F₁ ← ℤ → F₂` of the closed surface of genus two.  A graph without edges has one
vertex only, an edge group embeds in the groups at both ends of its edge and its order divides
their orders, and a homomorphism that kills a non-trivial edge group is not allowed.
-/

namespace BassSerre.GraphOfGroups

universe u

open Function

/-! ### The amalgam graph `A ← C → B` -/

/-- The groups at the two vertices of the amalgam graph: `A` at the first and `B` at the
second. -/
@[instance_reducible]
def amalgamGroup (A B : Type u) [Group A] [Group B] : ∀ x : ULift.{u} Bool, Group (cond x.down A B)
  | ⟨true⟩ => ‹Group A›
  | ⟨false⟩ => ‹Group B›

/-- The graph of groups `A ← C → B` of two monomorphisms `φ : C → A` and `ψ : C → B`: two
vertices with groups `A` and `B`, joined by one edge with group `C`. -/
def amalgam {A B C : Type u} [Group A] [Group B] [Group C] (φ : C →* A) (ψ : C →* B)
    (hφ : Injective φ) (hψ : Injective ψ) : GraphOfGroups.{u} where
  V := ULift.{u} Bool
  E := PUnit.{u + 1}
  tail _ := ⟨true⟩
  head _ := ⟨false⟩
  nonempty := ⟨⟨true⟩⟩
  connected := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · exact .refl
    · exact .single ⟨⟨⟩, .inr ⟨rfl, rfl⟩⟩
    · exact .single ⟨⟨⟩, .inl ⟨rfl, rfl⟩⟩
    · exact .refl
  vertexGroup x := cond x.down A B
  edgeGroup _ := C
  vertexGroupGroup := amalgamGroup A B
  α _ := φ
  ω _ := ψ
  α_injective _ := hφ
  ω_injective _ := hψ

/-- In the amalgam graph the edge group is `C`, the group at its tail is `A` and the group at
its head is `B`, with the given homomorphisms. -/
theorem amalgam_apply {A B C : Type u} [Group A] [Group B] [Group C] (φ : C →* A) (ψ : C →* B)
    (hφ : Injective φ) (hψ : Injective ψ) (c : C) :
    (amalgam φ ψ hφ hψ).α ⟨⟩ c = φ c ∧ (amalgam φ ψ hφ hψ).ω ⟨⟩ c = ψ c :=
  ⟨rfl, rfl⟩

/-- There is a graph of groups with two vertices joined by one edge. -/
theorem exists_two_vertices_one_edge : ∃ Γ : GraphOfGroups.{0},
    Nonempty (Γ.V ≃ Fin 2) ∧ Nonempty (Γ.E ≃ Fin 1) ∧ ∀ e, Γ.tail e ≠ Γ.head e :=
  ⟨amalgam (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ)) injective_id
      injective_id,
    ⟨Equiv.ulift.trans finTwoEquiv.symm⟩, ⟨(Equiv.ofUnique PUnit.{1} (Fin 1) : PUnit.{1} ≃ Fin 1)⟩,
    fun _ h => Bool.noConfusion (congrArg ULift.down h)⟩

/-! ### One vertex `ℤ` and one loop: the identity and multiplication by `2` -/

/-- Multiplication by `n` on the integers, written multiplicatively. -/
def mulHom (n : ℤ) : Multiplicative ℤ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft n)

/-- Multiplication by `n` sends `k` to `n * k`. -/
theorem mulHom_apply (n k : ℤ) : mulHom n (Multiplicative.ofAdd k) = Multiplicative.ofAdd (n * k) :=
  rfl

/-- Multiplication by a non-zero integer is injective. -/
theorem mulHom_injective {n : ℤ} (hn : n ≠ 0) : Injective (mulHom n) := fun _ _ h =>
  Multiplicative.toAdd.injective (mul_left_cancel₀ hn (congrArg Multiplicative.toAdd h))

/-- The graph of groups with one vertex, with group `ℤ`, and one loop, with group `ℤ`, mapped to
the vertex group by the identity at its tail and by multiplication by `2` at its head. -/
def loopTwo : GraphOfGroups.{0} where
  V := Unit
  E := Unit
  tail _ := ()
  head _ := ()
  nonempty := ⟨()⟩
  connected _ _ := .refl
  vertexGroup _ := Multiplicative ℤ
  edgeGroup _ := Multiplicative ℤ
  α _ := MonoidHom.id _
  ω _ := mulHom 2
  α_injective _ := injective_id
  ω_injective _ := mulHom_injective two_ne_zero

/-- In the loop graph, the element `3` of the edge group goes to `3` at the tail and to `6` at
the head. -/
theorem loopTwo_apply :
    loopTwo.α () (Multiplicative.ofAdd (3 : ℤ) : Multiplicative ℤ)
        = (Multiplicative.ofAdd (3 : ℤ) : Multiplicative ℤ) ∧
      loopTwo.ω () (Multiplicative.ofAdd (3 : ℤ) : Multiplicative ℤ)
        = (Multiplicative.ofAdd (6 : ℤ) : Multiplicative ℤ) :=
  ⟨rfl, rfl⟩

/-- Loops are allowed: there is a graph of groups with one vertex and an edge. -/
theorem exists_loop : ∃ Γ : GraphOfGroups.{0}, Nonempty (Γ.V ≃ Fin 1) ∧ Nonempty Γ.E :=
  ⟨loopTwo, ⟨(Equiv.ofUnique Unit (Fin 1) : Unit ≃ Fin 1)⟩,
    ⟨(() : Unit)⟩⟩

/-! ### The infinite sequence `ℤ → ℤ → ℤ → ⋯` with multiplication by `n` -/

/-- The graph of groups `ℤ → ℤ → ℤ → ⋯`: vertices `0, 1, 2, …` with group `ℤ`, an edge from `k`
to `k + 1` for every `k`, with group `ℤ` mapped by the identity to the group of `k` and by
multiplication by `n` to the group of `k + 1`. -/
def sequence (n : ℤ) (hn : n ≠ 0) : GraphOfGroups.{0} where
  V := ℕ
  E := ℕ
  tail k := k
  head k := k + 1
  nonempty := ⟨0⟩
  connected := by
    have hs : Std.Symm fun a b : ℕ => ∃ e : ℕ, (e = a ∧ e + 1 = b) ∨ (e = b ∧ e + 1 = a) :=
      ⟨fun a b ⟨e, h⟩ => ⟨e, h.symm⟩⟩
    have h0 : ∀ k : ℕ, Relation.ReflTransGen
        (fun a b : ℕ => ∃ e : ℕ, (e = a ∧ e + 1 = b) ∨ (e = b ∧ e + 1 = a)) 0 k := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih => exact ih.tail ⟨k, .inl ⟨rfl, rfl⟩⟩
    exact fun x y => (Std.Symm.symm _ _ (h0 x)).trans (h0 y)
  vertexGroup _ := Multiplicative ℤ
  edgeGroup _ := Multiplicative ℤ
  α _ := MonoidHom.id _
  ω _ := mulHom n
  α_injective _ := injective_id
  ω_injective _ := mulHom_injective hn

/-- In the sequence with multiplication by `3`, the generator of the group of the edge from `5`
to `6` goes to `1` in the group of `5` and to `3` in the group of `6`. -/
theorem sequence_apply :
    (sequence 3 (by norm_num)).tail (5 : ℕ) = (5 : ℕ) ∧
      (sequence 3 (by norm_num)).head (5 : ℕ) = (6 : ℕ) ∧
      (sequence 3 (by norm_num)).α (5 : ℕ) (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)
        = (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ∧
      (sequence 3 (by norm_num)).ω (5 : ℕ) (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)
        = (Multiplicative.ofAdd (3 : ℤ) : Multiplicative ℤ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The star graph with trivial central group -/

/-- The groups at the vertices of the star graph: the trivial group at the centre and `G i` at
the vertex `i`. -/
@[instance_reducible]
def starGroup {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)] :
    ∀ x : Option ι, Group (x.elim PUnit G)
  | none => inferInstanceAs (Group PUnit)
  | some i => inferInstanceAs (Group (G i))

/-- The star graph of a family of groups `G i`: a central vertex with the trivial group, a
vertex with group `G i` for every `i`, and an edge with trivial group from the centre to each of
them. -/
def star {ι : Type u} (G : ι → Type u) [∀ i, Group (G i)] : GraphOfGroups.{u} where
  V := Option ι
  E := ι
  tail _ := none
  head i := some i
  nonempty := ⟨none⟩
  connected := by
    have h0 : ∀ x : Option ι, Relation.ReflTransGen
        (fun a b : Option ι => ∃ e : ι, (none = a ∧ some e = b) ∨ (none = b ∧ some e = a))
        none x := by
      rintro (_ | i)
      · exact .refl
      · exact .single ⟨i, .inl ⟨rfl, rfl⟩⟩
    have hs : Std.Symm fun a b : Option ι =>
        ∃ e : ι, (none = a ∧ some e = b) ∨ (none = b ∧ some e = a) :=
      ⟨fun a b ⟨e, h⟩ => ⟨e, h.symm⟩⟩
    exact fun x y => (Std.Symm.symm _ _ (h0 x)).trans (h0 y)
  vertexGroup x := x.elim PUnit G
  edgeGroup _ := PUnit
  vertexGroupGroup := starGroup G
  α _ := 1
  ω _ := 1
  α_injective _ := fun _ _ _ => rfl
  ω_injective _ := fun _ _ _ => rfl

/-- An edge group may be trivial while the group at its head is not: the star graph of the
family consisting of the group `ℤ` alone. -/
theorem exists_trivial_edgeGroup : ∃ (Γ : GraphOfGroups.{0}) (e : Γ.E),
    Subsingleton (Γ.edgeGroup e) ∧ Nontrivial (Γ.vertexGroup (Γ.head e)) :=
  ⟨star fun _ : Unit => Multiplicative ℤ, (() : Unit), inferInstanceAs (Subsingleton PUnit),
    inferInstanceAs (Nontrivial (Multiplicative ℤ))⟩

/-! ### The graph `F₁ ← ℤ → F₂` of the closed surface of genus two -/

/-- The commutator `a b a⁻¹ b⁻¹` of the two generators of the free group on two letters. -/
def freeCommutator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- The commutator of the two generators of the free group is not trivial: two transpositions
of three letters do not commute. -/
theorem freeCommutator_ne_one : freeCommutator ≠ 1 := by
  intro h
  have h1 := congrArg
    (FreeGroup.lift fun i : Fin 2 => if i = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2) h
  simp only [freeCommutator, map_mul, map_inv, FreeGroup.lift_apply_of, map_one] at h1
  revert h1
  decide

/-- The homomorphism `ℤ → F` sending the generator to the commutator `a b a⁻¹ b⁻¹` is
injective. -/
theorem zpowersHom_freeCommutator_injective :
    Injective (zpowersHom (FreeGroup (Fin 2)) freeCommutator) := by
  have h : Injective fun n : ℤ => freeCommutator ^ n :=
    injective_zpow_iff_not_isOfFinOrder.2 fun hfin =>
      freeCommutator_ne_one ((isOfFinOrder_iff_eq_one _).1 hfin)
  exact fun a b hab => Multiplicative.toAdd.injective (h hab)

/-- The graph of groups `F₁ ← ℤ → F₂` of the closed surface of genus two, cut along a
separating circle: two free groups on two letters, and the group `ℤ` of the circle mapped to
the commutator of the generators on either side. -/
def surfaceTwo : GraphOfGroups.{0} :=
  amalgam (zpowersHom (FreeGroup (Fin 2)) freeCommutator)
    (zpowersHom (FreeGroup (Fin 2)) freeCommutator) zpowersHom_freeCommutator_injective
    zpowersHom_freeCommutator_injective

/-- In the graph of the surface of genus two, the generator of the edge group goes to the
commutator of the generators at both ends. -/
theorem surfaceTwo_apply :
    surfaceTwo.α ⟨⟩ (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = freeCommutator ∧
      surfaceTwo.ω ⟨⟩ (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = freeCommutator :=
  ⟨zpow_one freeCommutator, zpow_one freeCommutator⟩

/-! ### First properties -/

/-- A graph of groups has a vertex, with its group. -/
theorem exists_vertexGroup (Γ : GraphOfGroups.{u}) : ∃ x : Γ.V, Nonempty (Γ.vertexGroup x) :=
  Γ.nonempty.elim fun x => ⟨x, ⟨1⟩⟩

/-- A graph of groups without edges has only one vertex: two vertices with no edge between them
do not form a connected graph. -/
theorem subsingleton_V_of_isEmpty_E (Γ : GraphOfGroups.{u}) [IsEmpty Γ.E] : Subsingleton Γ.V := by
  refine ⟨fun x y => ?_⟩
  induction Γ.connected x y with
  | refl => rfl
  | tail _ hbc _ => exact (IsEmpty.false hbc.choose).elim

/-- The group of an edge embeds in the group at the tail of the edge. -/
theorem exists_injective_tail (Γ : GraphOfGroups.{u}) (e : Γ.E) :
    ∃ f : Γ.edgeGroup e →* Γ.vertexGroup (Γ.tail e), Injective f :=
  ⟨Γ.α e, Γ.α_injective e⟩

/-- The group of an edge embeds in the group at the head of the edge. -/
theorem exists_injective_head (Γ : GraphOfGroups.{u}) (e : Γ.E) :
    ∃ f : Γ.edgeGroup e →* Γ.vertexGroup (Γ.head e), Injective f :=
  ⟨Γ.ω e, Γ.ω_injective e⟩

/-- Only a trivial edge group is sent to the unit of the group at the tail: the homomorphism
`ℤ → ℤ` of multiplication by `0` cannot occur. -/
theorem subsingleton_edgeGroup_of_α_eq_one (Γ : GraphOfGroups.{u}) (e : Γ.E)
    (h : ∀ g, Γ.α e g = 1) : Subsingleton (Γ.edgeGroup e) :=
  ⟨fun a b => Γ.α_injective e ((h a).trans (h b).symm)⟩

/-- Only a trivial edge group is sent to the unit of the group at the head. -/
theorem subsingleton_edgeGroup_of_ω_eq_one (Γ : GraphOfGroups.{u}) (e : Γ.E)
    (h : ∀ g, Γ.ω e g = 1) : Subsingleton (Γ.edgeGroup e) :=
  ⟨fun a b => Γ.ω_injective e ((h a).trans (h b).symm)⟩

/-- The group of an edge is isomorphic to a subgroup of the group at the tail and to a subgroup
of the group at the head. -/
theorem nonempty_mulEquiv_range (Γ : GraphOfGroups.{u}) (e : Γ.E) :
    Nonempty (Γ.edgeGroup e ≃* (Γ.α e).range) ∧ Nonempty (Γ.edgeGroup e ≃* (Γ.ω e).range) :=
  ⟨⟨MonoidHom.ofInjective (Γ.α_injective e)⟩, ⟨MonoidHom.ofInjective (Γ.ω_injective e)⟩⟩

/-- The order of the group of an edge divides the orders of the groups at its two ends. -/
theorem card_edgeGroup_dvd (Γ : GraphOfGroups.{u}) (e : Γ.E) :
    Nat.card (Γ.edgeGroup e) ∣ Nat.card (Γ.vertexGroup (Γ.tail e)) ∧
      Nat.card (Γ.edgeGroup e) ∣ Nat.card (Γ.vertexGroup (Γ.head e)) := by
  constructor
  · rw [Nat.card_congr (MonoidHom.ofInjective (Γ.α_injective e)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  · rw [Nat.card_congr (MonoidHom.ofInjective (Γ.ω_injective e)).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _

/-- No edge with a group of order `3` ends at a vertex with a group of order `4`. -/
theorem not_card_three_four (Γ : GraphOfGroups.{u}) (e : Γ.E) :
    ¬ (Nat.card (Γ.edgeGroup e) = 3 ∧ Nat.card (Γ.vertexGroup (Γ.head e)) = 4) := by
  rintro ⟨h3, h4⟩
  have h := (card_edgeGroup_dvd Γ e).2
  rw [h3, h4] at h
  omega

end BassSerre.GraphOfGroups
