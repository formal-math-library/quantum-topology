/-
Lie superalgebras as Lie algebras with a module and a symmetric equivariant map.
-/
import Canon.LieSuper.Basic
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Mathlib.Algebra.Lie.Submodule
import Mathlib.LinearAlgebra.Prod

/-!
# Lie superalgebras from Lie algebras and their modules

Let `A` be a Lie algebra, `V` a module over it and `q : V × V → A` a bilinear map.  On `A × V`,
with `A` even and `V` odd, consider the bracket

`[(a, v), (b, w)] = ([a, b] + q v w, a w - b v)`.

It is the bracket of a Lie superalgebra exactly when `q` is symmetric and equivariant and the
cyclic sum `q u v · w + q v w · u + q w u · v` vanishes.  Over a field of characteristic zero
every Lie superalgebra is of this form.

## Main results

* `Checks.LieSuper.exists_pairBracket_iff`: the criterion.
* `Checks.LieSuper.exists_isIsomorphic_pair`: every Lie superalgebra arises so.
-/

namespace Checks.LieSuper

section Pair

variable {R : Type*} {A : Type*} {V : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
  [AddCommGroup V] [Module R V] [LieRingModule A V] [LieModule R A V]

/-- The bracket `[(a, v), (b, w)] = ([a, b] + q v w, a w - b v)` on the sum of a Lie algebra and a
module over it, for a bilinear map `q` from the module to the Lie algebra. -/
def pairBracket (q : V →ₗ[R] V →ₗ[R] A) : A × V →ₗ[R] A × V →ₗ[R] A × V :=
  LinearMap.mk₂ R (fun x y => (⁅x.1, y.1⁆ + q x.2 y.2, ⁅x.1, y.2⁆ - ⁅y.1, x.2⁆))
    (fun x x' y => by
      ext
      · simp [add_lie]; abel
      · simp [add_lie]; abel)
    (fun c x y => by
      ext
      · simp [smul_add]
      · simp [smul_sub])
    (fun x y y' => by
      ext
      · simp [lie_add]; abel
      · simp [add_lie]; abel)
    (fun c x y => by
      ext
      · simp [smul_add]
      · simp [smul_sub])

/-- The formula for the bracket on `A × V`. -/
theorem pairBracket_apply (q : V →ₗ[R] V →ₗ[R] A) (x y : A × V) :
    pairBracket q x y = (⁅x.1, y.1⁆ + q x.2 y.2, ⁅x.1, y.2⁆ - ⁅y.1, x.2⁆) :=
  rfl

variable (R A V) in
/-- The even part `A × 0` and the odd part `0 × V` of the sum of a Lie algebra and a module. -/
def pairPart (i : ZMod 2) : Submodule R (A × V) :=
  if i = 0 then LinearMap.ker (LinearMap.snd R A V) else LinearMap.ker (LinearMap.fst R A V)

omit [LieRingModule A V] [LieModule R A V] in
/-- The even elements of `A × V` are the pairs `(a, 0)`. -/
theorem mem_pairPart_zero {x : A × V} : x ∈ pairPart R A V 0 ↔ x.2 = 0 := by
  simp [pairPart]

omit [LieRingModule A V] [LieModule R A V] in
/-- The odd elements of `A × V` are the pairs `(0, v)`. -/
theorem mem_pairPart_one {x : A × V} : x ∈ pairPart R A V 1 ↔ x.1 = 0 := by
  simp [pairPart]

/-- The bracket on `A × V` is that of a Lie superalgebra with the even part `A` and the odd part
`V` exactly when the bilinear map `q : V × V → A` is symmetric, is equivariant under `A`, and has
a vanishing cyclic sum `q u v · w + q v w · u + q w u · v`. -/
theorem exists_pairBracket_iff (q : V →ₗ[R] V →ₗ[R] A) :
    (∃ g : LieSuperalgebraB R (A × V), g.part = pairPart R A V ∧ g.bracket = pairBracket q) ↔
      (∀ v w, q v w = q w v) ∧ (∀ (a : A) (v w : V), ⁅a, q v w⁆ = q ⁅a, v⁆ w + q v ⁅a, w⁆) ∧
        ∀ u v w, ⁅q u v, w⁆ + ⁅q v w, u⁆ + ⁅q w u, v⁆ = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · rintro ⟨g, hp, hb⟩
    have he : ∀ a : A, ((a, 0) : A × V) ∈ g.part 0 := fun a => by
      rw [hp, mem_pairPart_zero]
    have ho : ∀ v : V, ((0, v) : A × V) ∈ g.part 1 := fun v => by
      rw [hp, mem_pairPart_one]
    have hsymm : ∀ v w, q v w = q w v := fun v w => by
      have h := congrArg Prod.fst (g.bracket_skew 1 1 _ _ (ho v) (ho w))
      simpa [hb, pairBracket_apply, ZMod.val_one] using h
    refine ⟨hsymm, fun a v w => ?_, fun u v w => ?_⟩
    · have h := congrArg Prod.fst (g.jacobi 0 1 1 _ _ _ (he a) (ho v) (ho w))
      simp only [hb, pairBracket_apply, ZMod.val_one, ZMod.val_zero] at h
      simp at h
      rw [hsymm w] at h
      rw [← sub_eq_zero, ← h]
      abel
    · have h := congrArg Prod.snd (g.jacobi 1 1 1 _ _ _ (ho u) (ho v) (ho w))
      simp [hb, pairBracket_apply, ZMod.val_one] at h
      rw [← h]
      abel
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨pairPart R A V, ?_, pairBracket q, ?_, ?_, ?_⟩, rfl, rfl⟩
    · have h := (LinearMap.isCompl_range_inl_inr (R := R) (M := A) (M₂ := V))
      rw [LinearMap.range_inl, LinearMap.range_inr] at h
      simpa [pairPart] using h
    · rintro i j ⟨a, v⟩ ⟨b, w⟩ hx hy
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
        simp only [mem_pairPart_zero, mem_pairPart_one, add_zero, zero_add, h11] at hx hy ⊢ <;>
        subst hx <;> subst hy <;> simp [pairBracket_apply]
    · rintro i j ⟨a, v⟩ ⟨b, w⟩ hx hy
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
        simp only [mem_pairPart_zero, mem_pairPart_one] at hx hy <;>
        subst hx <;> subst hy <;> simp [pairBracket_apply, ZMod.val_one]
      exact h1 v w
    · rintro i j k ⟨a, v⟩ ⟨b, w⟩ ⟨c, u⟩ hx hy hz
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
        rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
        simp only [mem_pairPart_zero, mem_pairPart_one] at hx hy hz <;>
        subst hx <;> subst hy <;> subst hz <;> simp [pairBracket_apply, ZMod.val_one]
      · rw [← lie_jacobi a b c]
        abel
      · rw [h2, h1 u]
        abel
      · abel
      · rw [h2, h1 v]
        abel
      · rw [h2, h1 w]
        abel
      · rw [← h3 v w u]
        abel

end Pair

/-- Over a field of characteristic zero every Lie superalgebra `g` is built from the Lie algebra
`g₀`, its module `g₁` and the bracket of odd elements. -/
theorem exists_isIsomorphic_pair {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L]
    [Module K L] (g : LieSuperalgebraB K L) :
    ∃ (q : g.partLieSubmodule 1 →ₗ[K] g.partLieSubmodule 1 →ₗ[K] g.part 0)
      (g' : LieSuperalgebraB K (g.part 0 × g.partLieSubmodule 1)),
      g'.part = pairPart K (g.part 0) (g.partLieSubmodule 1) ∧ g'.bracket = pairBracket q ∧
        g'.IsIsomorphic g := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hodd : ∀ x y : L, x ∈ g.part 1 → y ∈ g.part 1 → g.bracket x y ∈ g.part 0 :=
    fun x y hx hy => h11 ▸ g.bracket_mem 1 1 x y hx hy
  let q : g.partLieSubmodule 1 →ₗ[K] g.partLieSubmodule 1 →ₗ[K] g.part 0 :=
    LinearMap.mk₂ K (fun v w => ⟨g.bracket v w, hodd v w v.2 w.2⟩)
      (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
      (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
  have hq : ∀ v w, ((q v w : g.part 0) : L) = g.bracket v w := fun _ _ => rfl
  have hlie : ∀ (a : g.part 0) (v : g.partLieSubmodule 1), ((⁅a, v⁆ : g.partLieSubmodule 1) : L) =
      g.bracket a v := fun _ _ => rfl
  have h1 : ∀ v w, q v w = q w v := fun v w => Subtype.ext (by
    simpa [hq, ZMod.val_one] using g.bracket_skew 1 1 v w v.2 w.2)
  have h2 : ∀ (a : g.part 0) (v w : g.partLieSubmodule 1),
      ⁅a, q v w⁆ = q ⁅a, v⁆ w + q v ⁅a, w⁆ := fun a v w => Subtype.ext (by
    simpa [hq, hlie] using g.bracket_bracket_of_mem_part_zero a.2 v w)
  have h3 : ∀ u v w : g.partLieSubmodule 1, ⁅q u v, w⁆ + ⁅q v w, u⁆ + ⁅q w u, v⁆ = 0 :=
    fun u v w => Subtype.ext (by
      have h := g.jacobi 1 1 1 u v w u.2 v.2 w.2
      have e1 := g.bracket_skew 1 0 u (g.bracket v w) u.2 (hodd v w v.2 w.2)
      have e2 := g.bracket_skew 1 0 v (g.bracket w u) v.2 (hodd w u w.2 u.2)
      have e3 := g.bracket_skew 1 0 w (g.bracket u v) w.2 (hodd u v u.2 v.2)
      simp only [ZMod.val_one, ZMod.val_zero, mul_one, mul_zero, pow_one, pow_zero, one_smul,
        neg_smul] at h e1 e2 e3
      rw [e1, e2, e3] at h
      simp only [neg_neg] at h
      simp only [LieSubmodule.coe_add, hlie, hq, LieSubmodule.coe_zero]
      rw [← h]
      abel)
  obtain ⟨g', hp, hb⟩ := (exists_pairBracket_iff q).2 ⟨h1, h2, h3⟩
  let e : (g.part 0 × g.partLieSubmodule 1) ≃ₗ[K] L :=
    (g.part 0).prodEquivOfIsCompl (g.part 1) g.isCompl
  have he : ∀ x, e x = (x.1 : L) + x.2 := fun _ => rfl
  refine ⟨q, g', hp, hb, e, fun i x hx => ?_, fun x y => ?_⟩
  · rw [hp] at hx
    rw [he]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [mem_pairPart_zero] at hx
      simp [hx]
    · rw [mem_pairPart_one] at hx
      rw [hx, Submodule.coe_zero, zero_add]
      exact x.2.2
  · have hskew := g.bracket_skew 1 0 x.2 y.1 x.2.2 y.1.2
    simp only [ZMod.val_one, ZMod.val_zero, mul_zero, pow_zero, one_smul] at hskew
    rw [hb, pairBracket_apply, he, he, he]
    simp only [map_add, LinearMap.add_apply, hskew, Submodule.coe_add, LieSubmodule.coe_sub,
      LieSuperalgebraB.coe_lie_even, hq, hlie]
    abel

end Checks.LieSuper
