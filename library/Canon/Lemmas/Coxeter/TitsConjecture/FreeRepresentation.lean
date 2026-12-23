import Canon.Lemmas.Coxeter.ArtinTits
import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The representation of a small-type Artin group by automorphisms of a free group

Let `G` be a simple graph on a linearly ordered set `V`, standing for the pairs with entry `3` of
a Coxeter matrix of small type. Crisp and Paris let the Artin group act on the fundamental
groupoid of a surface by Dehn twists and compute the images of the free generators. Here these
formulas define automorphisms of the free group on the symbols `α s` and `β r s`; the braid
relations are checked on the generators, so no surface is needed.

## Main definitions

* `CoxeterMatrix.Tits.twist G t m`: the `m`-th power of the twist at `t`.
* `CoxeterMatrix.Tits.representation`: the representation of a small-type Artin group.
-/

namespace CoxeterMatrix

namespace Tits

variable {V : Type*}

/-- The loop at the vertex `s`, as an element of the free group on loops and paths. -/
abbrev α (s : V) : FreeGroup (V ⊕ V × V) := FreeGroup.of (Sum.inl s)

/-- The path from the vertex `r` to the vertex `s`, as an element of the free group on loops and
paths. -/
abbrev β (r s : V) : FreeGroup (V ⊕ V × V) := FreeGroup.of (Sum.inr (r, s))

variable [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The factor that the power `m` of the twist at `t` puts to the left of a generator starting
at `r`. -/
def leftFactor (t r : V) (m : ℤ) : FreeGroup (V ⊕ V × V) :=
  if r < t ∧ G.Adj r t then β r t * α t ^ m * (β r t)⁻¹ else 1

/-- The factor that the power `m` of the twist at `t` puts to the right of a generator ending
at `s`. -/
def rightFactor (t s : V) (m : ℤ) : FreeGroup (V ⊕ V × V) :=
  if t < s ∧ G.Adj s t then (β t s)⁻¹ * α t ^ (-m) * β t s else 1

/-- The images of the generators under the power `m` of the twist at `t`. -/
def twistGen (t : V) (m : ℤ) : V ⊕ V × V → FreeGroup (V ⊕ V × V) :=
  Sum.elim (fun s => leftFactor G t s m * α s * rightFactor G t s m) fun p =>
    if p.1 < t ∧ t < p.2 then leftFactor G t p.1 m * β p.1 p.2 * rightFactor G t p.2 m
    else β p.1 p.2

/-- The endomorphism of the free group given by the power `m` of the twist at `t`. -/
def twistHom (t : V) (m : ℤ) : FreeGroup (V ⊕ V × V) →* FreeGroup (V ⊕ V × V) :=
  FreeGroup.lift (twistGen G t m)

/-- The image of a loop under a power of a twist. -/
theorem twistHom_α (t : V) (m : ℤ) (s : V) :
    twistHom G t m (α s) = leftFactor G t s m * α s * rightFactor G t s m :=
  FreeGroup.lift_apply_of ..

/-- The image of a path under a power of a twist. -/
theorem twistHom_β (t : V) (m : ℤ) (r s : V) :
    twistHom G t m (β r s) =
      if r < t ∧ t < s then leftFactor G t r m * β r s * rightFactor G t s m else β r s :=
  FreeGroup.lift_apply_of ..

/-- The twist at `t` fixes the loop at `t`. -/
theorem twistHom_α_self (t : V) (m : ℤ) : twistHom G t m (α t) = α t := by
  simp [twistHom_α, leftFactor, rightFactor]

/-- The twist at `t` fixes the loop of every vertex not joined to `t`. -/
theorem twistHom_α_of_not_adj {t s : V} (m : ℤ) (h : ¬G.Adj s t) :
    twistHom G t m (α s) = α s := by
  simp [twistHom_α, leftFactor, rightFactor, h]

/-- The twist at `t` fixes its own left factors. -/
theorem twistHom_leftFactor (t r : V) (m n : ℤ) :
    twistHom G t m (leftFactor G t r n) = leftFactor G t r n := by
  unfold leftFactor
  split_ifs with h
  · simp [map_zpow, twistHom_α_self, twistHom_β]
  · exact map_one _

/-- The twist at `t` fixes its own right factors. -/
theorem twistHom_rightFactor (t s : V) (m n : ℤ) :
    twistHom G t m (rightFactor G t s n) = rightFactor G t s n := by
  unfold rightFactor
  split_ifs with h
  · simp [map_zpow, twistHom_α_self, twistHom_β]
  · exact map_one _

/-- Left factors are additive in the exponent. -/
theorem leftFactor_add (t r : V) (m n : ℤ) :
    leftFactor G t r (n + m) = leftFactor G t r n * leftFactor G t r m := by
  unfold leftFactor
  split_ifs with h
  · rw [zpow_add]; group
  · simp

/-- Right factors are additive in the exponent, in the reverse order. -/
theorem rightFactor_add (t s : V) (m n : ℤ) :
    rightFactor G t s (n + m) = rightFactor G t s m * rightFactor G t s n := by
  unfold rightFactor
  split_ifs with h
  · group
  · simp

/-- Composition of two powers of the same twist adds the exponents. -/
theorem twistHom_comp (t : V) (m n : ℤ) :
    (twistHom G t m).comp (twistHom G t n) = twistHom G t (n + m) := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro (s | ⟨r, s⟩)
  · change twistHom G t m (twistHom G t n (α s)) = twistHom G t (n + m) (α s)
    simp [twistHom_α, twistHom_leftFactor, twistHom_rightFactor, leftFactor_add,
      rightFactor_add, mul_assoc]
  · change twistHom G t m (twistHom G t n (β r s)) = twistHom G t (n + m) (β r s)
    by_cases h : r < t ∧ t < s
    · simp [twistHom_β, twistHom_leftFactor, twistHom_rightFactor, leftFactor_add,
        rightFactor_add, h, mul_assoc]
    · simp only [twistHom_β, if_neg h]

/-- The power zero of a twist is the identity. -/
theorem twistHom_zero (t : V) : twistHom G t 0 = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro (s | ⟨r, s⟩)
  · change twistHom G t 0 (α s) = α s
    simp [twistHom_α, leftFactor, rightFactor]
  · change twistHom G t 0 (β r s) = β r s
    simp [twistHom_β, leftFactor, rightFactor]

/-- The power `m` of the twist at `t`, as an automorphism of the free group. -/
def twist (t : V) (m : ℤ) : MulAut (FreeGroup (V ⊕ V × V)) :=
  MonoidHom.toMulEquiv (twistHom G t m) (twistHom G t (-m))
    (by rw [twistHom_comp, add_neg_cancel, twistHom_zero])
    (by rw [twistHom_comp, neg_add_cancel, twistHom_zero])

/-- The automorphism `twist` acts as `twistHom`. -/
theorem twist_apply (t : V) (m : ℤ) (x : FreeGroup (V ⊕ V × V)) :
    twist G t m x = twistHom G t m x :=
  rfl

/-- Powers of the same twist multiply by adding exponents. -/
theorem twist_add (t : V) (m n : ℤ) : twist G t (n + m) = twist G t m * twist G t n :=
  MulEquiv.ext fun x => by
    rw [MulAut.mul_apply, twist_apply, twist_apply, twist_apply, ← twistHom_comp]
    rfl

/-- The power zero of a twist is the identity automorphism. -/
theorem twist_zero (t : V) : twist G t 0 = 1 :=
  MulEquiv.ext fun x => by rw [twist_apply, twistHom_zero]; rfl

/-- The powers of the twist at `t` are the integer powers of the twist. -/
theorem twist_zpow (t : V) (m : ℤ) : twist G t 1 ^ m = twist G t m := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, twist_zero]
  | succ i ih => rw [zpow_add_one, ih, add_comm, twist_add]
  | pred i ih =>
    rw [zpow_sub_one, ih]
    refine mul_inv_eq_of_eq_mul ?_
    rw [← twist_add]
    congr 1
    ring

/-- Twists at two vertices that are not joined commute (first vertex smaller). -/
theorem twistHom_commute_gen {t u : V} (h : ¬G.Adj t u) (htu : t < u) :
    (twistHom G t 1).comp (twistHom G u 1) = (twistHom G u 1).comp (twistHom G t 1) := by
  have hut : ¬G.Adj u t := fun h' => h h'.symm
  refine FreeGroup.ext_hom _ _ ?_
  rintro (s | ⟨r, s⟩)
  · change twistHom G t 1 (twistHom G u 1 (α s)) = twistHom G u 1 (twistHom G t 1 (α s))
    rcases lt_trichotomy s t with h1 | h1 | h1
    · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
        simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.trans htu,
          h1.not_gt, (h1.trans htu).not_gt, htu, htu.not_gt, mul_assoc]
    · subst h1
      simp [twistHom_α, leftFactor, rightFactor, h]
    · rcases lt_trichotomy s u with h2 | h2 | h2
      · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
          simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.not_gt,
            h2, h2.not_gt, htu, htu.not_gt, mul_assoc]
      · subst h2
        simp [twistHom_α, leftFactor, rightFactor, hut]
      · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
          simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.not_gt,
            h2, h2.not_gt, htu, htu.not_gt, mul_assoc]
  · change twistHom G t 1 (twistHom G u 1 (β r s)) = twistHom G u 1 (twistHom G t 1 (β r s))
    by_cases h1 : r < t <;> by_cases h2 : r < u <;> by_cases h3 : t < s <;>
      by_cases h4 : u < s <;> by_cases a1 : G.Adj r t <;> by_cases a2 : G.Adj r u <;>
      by_cases a3 : G.Adj s t <;> by_cases a4 : G.Adj s u <;>
      first
        | exact absurd (h1.trans htu) h2
        | exact absurd (htu.trans h4) h3
        | simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, a3, a4, h, hut, h1, h2,
            h3, h4, htu, htu.not_gt, mul_assoc]

set_option maxHeartbeats 1000000 in
-- the braid relation is checked on each position of a path relative to the two twists
/-- The twists at the two ends of an edge satisfy the braid relation of length three. -/
theorem twistHom_braid {t u : V} (h : G.Adj t u) (htu : t < u) :
    (twistHom G t 1).comp ((twistHom G u 1).comp (twistHom G t 1)) =
      (twistHom G u 1).comp ((twistHom G t 1).comp (twistHom G u 1)) := by
  have hut : G.Adj u t := h.symm
  refine FreeGroup.ext_hom _ _ ?_
  rintro (s | ⟨r, s⟩)
  · change twistHom G t 1 (twistHom G u 1 (twistHom G t 1 (α s))) =
      twistHom G u 1 (twistHom G t 1 (twistHom G u 1 (α s)))
    rcases lt_trichotomy s t with h1 | h1 | h1
    · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
        simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.trans htu,
          h1.not_gt, (h1.trans htu).not_gt, htu, htu.not_gt, mul_assoc]
    · subst h1
      simp [twistHom_α, twistHom_β, leftFactor, rightFactor, h, hut, htu, htu.not_gt, mul_assoc]
    · rcases lt_trichotomy s u with h2 | h2 | h2
      · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
          simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.not_gt,
            h2, h2.not_gt, htu, htu.not_gt, mul_assoc]
      · subst h2
        simp [twistHom_α, twistHom_β, leftFactor, rightFactor, h, hut, htu, htu.not_gt, mul_assoc]
      · by_cases a1 : G.Adj s t <;> by_cases a2 : G.Adj s u <;>
          simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, h, hut, h1, h1.not_gt,
            h2, h2.not_gt, htu, htu.not_gt, mul_assoc]
  · change twistHom G t 1 (twistHom G u 1 (twistHom G t 1 (β r s))) =
      twistHom G u 1 (twistHom G t 1 (twistHom G u 1 (β r s)))
    by_cases h1 : r < t <;> by_cases h2 : r < u <;> by_cases h3 : t < s <;>
      by_cases h4 : u < s <;> by_cases a1 : G.Adj r t <;> by_cases a2 : G.Adj r u <;>
      by_cases a3 : G.Adj s t <;> by_cases a4 : G.Adj s u <;>
      first
        | exact absurd (h1.trans htu) h2
        | exact absurd (htu.trans h4) h3
        | simp [twistHom_α, twistHom_β, leftFactor, rightFactor, a1, a2, a3, a4, h, hut, h1, h2,
            h3, h4, htu, htu.not_gt, mul_assoc]

/-- Twists at two vertices that are not joined commute. -/
theorem twist_commute {t u : V} (h : ¬G.Adj t u) : Commute (twist G t 1) (twist G u 1) := by
  refine MulEquiv.ext fun x => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply, twist_apply, twist_apply, twist_apply, twist_apply]
  rcases lt_trichotomy t u with htu | htu | htu
  · exact DFunLike.congr_fun (twistHom_commute_gen G h htu) x
  · rw [htu]
  · exact DFunLike.congr_fun (twistHom_commute_gen G (fun h' => h h'.symm) htu).symm x

/-- The twists at the two ends of an edge satisfy the braid relation, as automorphisms. -/
theorem twist_braid {t u : V} (h : G.Adj t u) :
    twist G t 1 * twist G u 1 * twist G t 1 = twist G u 1 * twist G t 1 * twist G u 1 := by
  refine MulEquiv.ext fun x => ?_
  simp only [MulAut.mul_apply, twist_apply]
  rcases lt_or_gt_of_ne h.ne with htu | htu
  · exact DFunLike.congr_fun (twistHom_braid G h htu) x
  · exact DFunLike.congr_fun (twistHom_braid G h.symm htu).symm x

variable (M : CoxeterMatrix V)

/-- The representation of a small-type Artin group by twists, `G` being the graph of the entries
`3`. -/
def representation (hM : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3)
    (hG : ∀ i j, G.Adj i j ↔ M i j = 3) :
    M.BraidGroup →* MulAut (FreeGroup (V ⊕ V × V)) :=
  BraidGroup.lift (fun i => twist G i 1) fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    rcases hM i j hij with h | h <;>
      simp only [CoxeterSystem.braidWord, h, (M.symmetric j i).trans h,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    · exact twist_commute G fun h' => absurd ((hG i j).1 h') (by omega)
    · exact (twist_braid G ((hG i j).2 h)).symm

end Tits

end CoxeterMatrix
