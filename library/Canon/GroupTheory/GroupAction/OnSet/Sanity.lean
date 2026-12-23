import Canon.GroupTheory.GroupAction.OnSet
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Int.Defs

/-!
# Tests for `GroupActionOnSet`

The structure corresponds bijectively to Mathlib's `MulAction` and to the homomorphisms from the
group into the permutations of the set. The isotropy group of a point is shown to be a subgroup,
freeness is compared with the triviality of all isotropy groups, and both are computed for the
permutations of three points, for left multiplication, for conjugation and for the trivial
action. Right multiplication on a non-commutative group and constant maps are not left actions.
-/

namespace GroupActionOnSet

variable {G : Type*} [Group G] {S : Type*}

/-- Acting by `g⁻¹` undoes acting by `g`. -/
theorem act_inv_act (a : GroupActionOnSet G S) (g : G) (s : S) : a.act g⁻¹ (a.act g s) = s := by
  rw [← a.mul_act, inv_mul_cancel, a.one_act]

/-- Acting by `g` undoes acting by `g⁻¹`. -/
theorem act_act_inv (a : GroupActionOnSet G S) (g : G) (s : S) : a.act g (a.act g⁻¹ s) = s := by
  rw [← a.mul_act, mul_inv_cancel, a.one_act]

/-- Every group element acts by a bijection of the set. -/
theorem act_bijective (a : GroupActionOnSet G S) (g : G) : Function.Bijective (a.act g) :=
  ⟨fun s t h ↦ by rw [← a.act_inv_act g s, h, a.act_inv_act],
    fun s ↦ ⟨a.act g⁻¹ s, a.act_act_inv g s⟩⟩

/-! ### Comparison with Mathlib's actions and with homomorphisms into the permutations -/

/-- Left actions of `G` on `S` are the same as structures of Mathlib's `MulAction G S`, with
`g • s` the action map. -/
def equivMulAction : GroupActionOnSet G S ≃ MulAction G S where
  toFun a := { smul := a.act, one_smul := a.one_act, mul_smul := a.mul_act }
  invFun _ := { act := fun g s ↦ g • s, one_act := one_smul G, mul_act := mul_smul }
  left_inv _ := rfl
  right_inv _ := MulAction.ext rfl

/-- Left actions of `G` on `S` are the same as group homomorphisms from `G` to the group of
permutations of `S`: the homomorphism sends `g` to the bijection `s ↦ g s`. -/
def equivPermHom : GroupActionOnSet G S ≃ (G →* Equiv.Perm S) where
  toFun a :=
    { toFun := fun g ↦ ⟨a.act g, a.act g⁻¹, a.act_inv_act g, a.act_act_inv g⟩
      map_one' := Equiv.ext a.one_act
      map_mul' := fun g' g ↦ Equiv.ext (a.mul_act g' g) }
  invFun ρ :=
    { act := fun g s ↦ ρ g s
      one_act := fun s ↦ by rw [map_one, Equiv.Perm.one_apply]
      mul_act := fun g' g s ↦ by rw [map_mul, Equiv.Perm.mul_apply] }
  left_inv _ := rfl
  right_inv _ := MonoidHom.ext fun _ ↦ Equiv.ext fun _ ↦ rfl

/-- The homomorphism attached to an action evaluates as the action map. -/
theorem equivPermHom_apply (a : GroupActionOnSet G S) (g : G) (s : S) :
    equivPermHom a g s = a.act g s :=
  rfl

/-! ### Isotropy groups and free actions -/

/-- The isotropy group of the point `s`: the subgroup of those `g` with `g s = s`. That it is
closed under products and inverses uses both laws of an action. -/
def isotropy (a : GroupActionOnSet G S) (s : S) : Subgroup G where
  carrier := {g | a.act g s = s}
  mul_mem' {g h} hg hh := by
    change a.act (g * h) s = s
    rw [a.mul_act, show a.act h s = s from hh, show a.act g s = s from hg]
  one_mem' := a.one_act s
  inv_mem' {g} hg := by
    change a.act g⁻¹ s = s
    calc a.act g⁻¹ s = a.act g⁻¹ (a.act g s) := by rw [show a.act g s = s from hg]
      _ = s := a.act_inv_act g s

/-- Membership in the isotropy group. -/
theorem mem_isotropy (a : GroupActionOnSet G S) (s : S) (g : G) :
    g ∈ a.isotropy s ↔ a.act g s = s :=
  Iff.rfl

/-- The action is free when `g s = s` forces `g` to be the identity element. -/
def IsFree (a : GroupActionOnSet G S) : Prop :=
  ∀ (g : G) (s : S), a.act g s = s → g = 1

/-- An action is free exactly when the isotropy group of every point is trivial. -/
theorem isFree_iff_isotropy_eq_bot (a : GroupActionOnSet G S) :
    a.IsFree ↔ ∀ s : S, a.isotropy s = ⊥ := by
  constructor
  · intro h s
    exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ h g s hg
  · intro h g s hg
    have : g ∈ a.isotropy s := hg
    rwa [h s, Subgroup.mem_bot] at this

/-- The isotropy group is the stabilizer of Mathlib for the corresponding `MulAction`. -/
theorem isotropy_eq_stabilizer (a : GroupActionOnSet G S) (s : S) :
    a.isotropy s = @MulAction.stabilizer G S _ (equivMulAction a) s :=
  rfl

/-- The isotropy group of a translate `g s` is the conjugate of the isotropy group of `s`. -/
theorem mem_isotropy_act_iff (a : GroupActionOnSet G S) (g h : G) (s : S) :
    h ∈ a.isotropy (a.act g s) ↔ g⁻¹ * h * g ∈ a.isotropy s := by
  rw [mem_isotropy, mem_isotropy, a.mul_act, a.mul_act]
  constructor
  · intro hh
    rw [hh, a.act_inv_act]
  · intro hh
    have h1 := congrArg (a.act g) hh
    rwa [a.act_act_inv] at h1

/-- A point is fixed by the whole group exactly when its isotropy group is the whole group. -/
theorem isotropy_eq_top_iff (a : GroupActionOnSet G S) (s : S) :
    a.isotropy s = ⊤ ↔ ∀ g : G, a.act g s = s :=
  (Subgroup.eq_top_iff' _).trans Iff.rfl

/-- A free action is faithful on a non-empty set: the attached homomorphism to the permutations
is injective. -/
theorem IsFree.equivPermHom_injective [Nonempty S] {a : GroupActionOnSet G S} (h : a.IsFree) :
    Function.Injective (equivPermHom a) := by
  intro g g' hgg'
  obtain ⟨s⟩ := ‹Nonempty S›
  have h1 : a.act g s = a.act g' s := congrArg (fun ρ : Equiv.Perm S ↦ ρ s) hgg'
  have h2 : g'⁻¹ * g = 1 := h (g'⁻¹ * g) s (by rw [a.mul_act, h1, a.act_inv_act])
  exact (inv_mul_eq_one.mp h2).symm

/-! ### Examples -/

/-- The permutations of a set act on it by evaluation. -/
def perm (S : Type*) : GroupActionOnSet (Equiv.Perm S) S where
  act σ s := σ s
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Under the action by evaluation, the transposition of `0` and `1` moves `0` to `1`. -/
theorem perm_act_swap : (perm (Fin 3)).act (Equiv.swap 0 1) 0 = 1 :=
  Equiv.swap_apply_left 0 1

/-- In the permutations of three points, the isotropy group of `0` consists of the identity and
the transposition of the other two points. -/
theorem mem_isotropy_perm_zero (σ : Equiv.Perm (Fin 3)) :
    σ ∈ (perm (Fin 3)).isotropy 0 ↔ σ = 1 ∨ σ = Equiv.swap 1 2 := by
  rw [mem_isotropy]
  change σ 0 = 0 ↔ _
  revert σ
  decide

/-- The permutations of three points do not act freely on them. -/
theorem not_isFree_perm : ¬ (perm (Fin 3)).IsFree := fun h ↦
  absurd (h (Equiv.swap 1 2) 0 (by decide)) (by decide)

/-- A group acts on itself by left multiplication. -/
def leftMul (G : Type*) [Group G] : GroupActionOnSet G G where
  act g s := g * s
  one_act := one_mul
  mul_act := mul_assoc

/-- Left multiplication is a free action. -/
theorem isFree_leftMul : (leftMul G).IsFree := fun _ _ h ↦ mul_eq_right.mp h

/-- The integers act on themselves by translation, and `3` moves `4` to `7`. -/
theorem leftMul_multiplicative_int :
    (leftMul (Multiplicative ℤ)).act (Multiplicative.ofAdd 3) (Multiplicative.ofAdd 4) =
      Multiplicative.ofAdd 7 :=
  rfl

/-- A group acts on itself by conjugation. -/
def conj (G : Type*) [Group G] : GroupActionOnSet G G where
  act g s := g * s * g⁻¹
  one_act s := by rw [one_mul, inv_one, mul_one]
  mul_act g' g s := by simp only [mul_inv_rev, mul_assoc]

/-- Under conjugation, the isotropy group of `s` consists of the elements commuting with `s`. -/
theorem mem_isotropy_conj (g s : G) : g ∈ (conj G).isotropy s ↔ g * s = s * g :=
  mul_inv_eq_iff_eq_mul

/-- Conjugation is a free action only for the trivial group: the identity element is fixed by
every group element. -/
theorem isFree_conj_iff : (conj G).IsFree ↔ Subsingleton G := by
  constructor
  · intro h
    refine ⟨fun g g' ↦ ?_⟩
    rw [h g 1 (by simp [conj]), h g' 1 (by simp [conj])]
  · intro h g s _
    exact Subsingleton.elim g 1

/-- Every group acts on every set by fixing all points. -/
def trivial (G : Type*) [Group G] (S : Type*) : GroupActionOnSet G S where
  act _ s := s
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Under the trivial action every isotropy group is the whole group. -/
theorem isotropy_trivial (s : S) : (trivial G S).isotropy s = ⊤ :=
  (isotropy_eq_top_iff _ s).mpr fun _ ↦ rfl

/-! ### Maps that are not left actions -/

/-- Right multiplication `(g, s) ↦ s g` on the permutations of three points is not a left action:
it reverses the order in the compatibility law. -/
theorem not_mul_right (a : GroupActionOnSet (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))) :
    ¬ ∀ g s : Equiv.Perm (Fin 3), a.act g s = s * g := by
  intro h
  have h1 := a.mul_act (Equiv.swap 0 1) (Equiv.swap 1 2) 1
  rw [h, h, h] at h1
  revert h1
  decide

/-- A constant map is not an action on a set with two points: the identity element must fix
both. -/
theorem not_const (a : GroupActionOnSet G Bool) : ¬ ∀ (g : G) (s : Bool), a.act g s = false :=
  fun h ↦ Bool.noConfusion ((a.one_act true).symm.trans (h 1 true))

end GroupActionOnSet
