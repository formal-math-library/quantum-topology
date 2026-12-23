import Canon.Homfly.SkeinTower
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Lemmas.Braid.Stabilisation

/-!
# Tests for the tower of HOMFLY skein algebras

The tower maps keep the index of every generator, are functorial, agree with the inclusion of
braid groups that adds a straight strand after the last one, correspond to the tower maps of the
Hecke algebras under the standard isomorphisms, are injective for `t ≠ 0` and not always for
`t = 0`, and miss the last generator.  The inductive limit receives every stage injectively and
is their union.
-/

namespace Homfly.SkeinTowerSanity

open Braid.BraidGroup

variable {K : Type*} [Field K] (t x : K)

/-- The tower map sends the class of a generator to the class of the generator with the same
index. -/
theorem incl_generator {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) (j : Fin (n - 1))
    (hij : j.val = i.val) :
    SkeinAlgebra.incl t x h (SkeinAlgebra.ofBraid t x (σ i)) = SkeinAlgebra.ofBraid t x (σ j) := by
  rw [SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid, MonoidHom.comp_apply,
    Braid.BraidGroup.lift_σ]
  exact congrArg (fun l => SkeinAlgebra.ofBraid t x (σ l)) (Fin.ext hij.symm)

/-- The tower map from an algebra to itself is the identity. -/
theorem incl_self (n : ℕ) (y : SkeinAlgebra K t x n) :
    SkeinAlgebra.incl t x (le_refl n) y = y := by
  have h : SkeinAlgebra.incl t x (le_refl n) = AlgHom.id K _ :=
    SkeinAlgebra.algHom_ext t x fun i => incl_generator t x _ i i rfl
  rw [h]
  rfl

/-- Tower maps compose. -/
theorem incl_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) (y : SkeinAlgebra K t x l) :
    SkeinAlgebra.incl t x h' (SkeinAlgebra.incl t x h y) = SkeinAlgebra.incl t x (h.trans h') y := by
  have key : (SkeinAlgebra.incl t x h').comp (SkeinAlgebra.incl t x h) =
      SkeinAlgebra.incl t x (h.trans h') :=
    SkeinAlgebra.algHom_ext t x fun i => by
      have hi := i.isLt
      rw [AlgHom.comp_apply, incl_generator t x h i ⟨i.val, by omega⟩ rfl,
        incl_generator t x h' ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ rfl,
        incl_generator t x (h.trans h') i ⟨i.val, by omega⟩ rfl]
  exact congrArg (fun f => f y) key

/-- The tower map to the next stage is induced by the inclusion of braid groups that adds one
straight strand after the last strand. -/
theorem incl_succ_ofBraid (n : ℕ) (β : Braid.BraidGroup n) :
    SkeinAlgebra.incl t x (Nat.le_succ n) (SkeinAlgebra.ofBraid t x β) =
      SkeinAlgebra.ofBraid t x (inclSucc n β) := by
  have key : ((SkeinAlgebra.incl t x (Nat.le_succ n) : SkeinAlgebra K t x n →* _).comp
      (SkeinAlgebra.ofBraid t x)) = (SkeinAlgebra.ofBraid t x).comp (inclSucc n) :=
    monoidHom_ext fun i => by
      have hi := i.isLt
      change SkeinAlgebra.incl t x (Nat.le_succ n) (SkeinAlgebra.ofBraid t x (σ i)) =
        SkeinAlgebra.ofBraid t x (inclSucc n (σ i))
      exact (incl_generator t x (Nat.le_succ n) i ⟨i.val, by omega⟩ rfl).trans
        (congrArg (SkeinAlgebra.ofBraid t x) (inclSucc_σ n i).symm)
  exact congrArg (fun f => f β) key

/-- The tower map is the only algebra map that keeps the index of every generator. -/
theorem incl_unique {m n : ℕ} (h : m ≤ n) (φ : SkeinAlgebra K t x m →ₐ[K] SkeinAlgebra K t x n)
    (hφ : ∀ (i : Fin (m - 1)) (j : Fin (n - 1)), j.val = i.val →
      φ (SkeinAlgebra.ofBraid t x (σ i)) = SkeinAlgebra.ofBraid t x (σ j)) :
    φ = SkeinAlgebra.incl t x h :=
  SkeinAlgebra.algHom_ext t x fun i => by
    have hi := i.isLt
    rw [hφ i ⟨i.val, by omega⟩ rfl, incl_generator t x h i ⟨i.val, by omega⟩ rfl]

/-- Under the isomorphisms with the Hecke algebras, `T i ↦ c • σ_i`, the tower maps of the skein
algebras are the tower maps of the Hecke algebras. -/
theorem heckeEquiv_incl (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) {m n : ℕ} (h : m ≤ n) (y : HeckeAlgebraB K a b m) :
    SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb n (HeckeAlgebraB.incl a b h y) =
      SkeinAlgebra.incl t x h (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb m y) := by
  have key : (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb n : _ →ₐ[K] _).comp
      (HeckeAlgebraB.incl a b h) = (SkeinAlgebra.incl t x h).comp
        (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb m : _ →ₐ[K] _) :=
    HeckeAlgebraB.algHom_ext a b fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, HeckeAlgebraB.incl_T]
      change SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb n (HeckeAlgebraB.T a b _) =
        SkeinAlgebra.incl t x h
          (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb m (HeckeAlgebraB.T a b i))
      rw [SkeinAlgebra.heckeEquiv_T, SkeinAlgebra.heckeEquiv_T, map_smul,
        incl_generator t x h i (Fin.castLE (Nat.sub_le_sub_right h 1) i) rfl]
  exact congrArg (fun f => f y) key

/-- For `t ≠ 0` the tower maps are injective: the smaller algebra is included in the larger. -/
theorem incl_injective (ht : t ≠ 0) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (SkeinAlgebra.incl t x h) := by
  have ha : x * t⁻¹ * t = 1 * x := by rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, one_mul]
  have hb : t⁻¹ * t⁻¹ * (t * t) = 1 * 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ ht, one_mul]
  intro y z hyz
  obtain ⟨y', rfl⟩ :=
    (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb m).surjective y
  obtain ⟨z', rfl⟩ :=
    (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb m).surjective z
  rw [← heckeEquiv_incl, ← heckeEquiv_incl] at hyz
  rw [HeckeAlgebraB.incl_injective _ _ h
    ((SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb n).injective hyz)]

/-- For `t ≠ 0` the class of the last generator on `n + 2` strands does not come from `n + 1`
strands: the inclusions are proper. -/
theorem incl_ne_last_generator (ht : t ≠ 0) (n : ℕ) (y : SkeinAlgebra K t x (n + 1)) :
    SkeinAlgebra.incl t x (Nat.le_succ (n + 1)) y ≠
      SkeinAlgebra.ofBraid t x (σ (n := n + 2) (Fin.last n)) := by
  have ha : x * t⁻¹ * t = 1 * x := by rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, one_mul]
  have hb : t⁻¹ * t⁻¹ * (t * t) = 1 * 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ ht, one_mul]
  intro hy
  obtain ⟨y', rfl⟩ :=
    (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb (n + 1)).surjective y
  have hT := SkeinAlgebra.heckeEquiv_T t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb
    (k := n + 2) (Fin.last n)
  rw [one_smul] at hT
  rw [← heckeEquiv_incl, ← hT] at hy
  exact HeckeAlgebraB.T_last_notMem_range_incl (x * t⁻¹) (t⁻¹ * t⁻¹) n
    ⟨y', (SkeinAlgebra.heckeEquiv t x ht 1 one_ne_zero (x * t⁻¹) (t⁻¹ * t⁻¹) ha hb
      (n + 2)).injective hy⟩

/-- For `t = 0` and `x ≠ 0` the skein algebra on two strands is zero and the one on one strand
is not, so the tower map from one strand to two is not injective. -/
theorem incl_not_injective_of_t_eq_zero (hx : x ≠ 0) :
    ¬ Function.Injective (SkeinAlgebra.incl (0 : K) x (show 1 ≤ 2 by decide)) := by
  intro hinj
  have h := SkeinAlgebra.ofBraid_skein (0 : K) x (k := 2) (0 : Fin (2 - 1))
  rw [zero_smul, inv_zero, zero_smul, sub_zero] at h
  have h2 : (1 : SkeinAlgebra K 0 x 2) = 0 := by
    have h3 := congrArg (fun y => x⁻¹ • y) h
    simpa [smul_smul, inv_mul_cancel₀ hx] using h3.symm
  have h1 : (1 : SkeinAlgebra K 0 x 1) = 0 :=
    hinj (by rw [map_one, map_zero, h2])
  let χ : SkeinAlgebra K 0 x 1 →ₐ[K] K :=
    SkeinAlgebra.lift 0 x (1 : Braid.BraidGroup 1 →* K) (fun i => absurd i.isLt (by omega))
  have h0 := congrArg χ h1
  rw [map_one, map_zero] at h0
  exact one_ne_zero h0

/-- The canonical maps to the inductive limit are compatible with the tower maps. -/
theorem toSkeinLimit_incl {m n : ℕ} (h : m ≤ n) (y : SkeinAlgebra K t x m) :
    SkeinAlgebra.toSkeinLimit t x n (SkeinAlgebra.incl t x h y) =
      SkeinAlgebra.toSkeinLimit t x m y :=
  DirectLimit.Algebra.of_f (f := fun _ _ h => SkeinAlgebra.incl t x h) h y

/-- Every element of the inductive limit comes from a finite stage: the limit is the union of
the tower. -/
theorem exists_toSkeinLimit_eq (z : SkeinLimit K t x) :
    ∃ (n : ℕ) (y : SkeinAlgebra K t x n), SkeinAlgebra.toSkeinLimit t x n y = z := by
  induction z using DirectLimit.induction with
  | ih n y => exact ⟨n, y, rfl⟩

/-- For `t ≠ 0` every stage of the tower embeds in the inductive limit. -/
theorem toSkeinLimit_injective (ht : t ≠ 0) (n : ℕ) :
    Function.Injective (SkeinAlgebra.toSkeinLimit t x n) := by
  intro y z hyz
  obtain ⟨l, hm, hn, h⟩ := Quotient.eq.mp hyz
  exact incl_injective t x ht hm h

/-- In the inductive limit the generators with the same index of two stages have the same
image. -/
theorem toSkeinLimit_generator {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1))
    (hij : i.val = j.val) :
    SkeinAlgebra.toSkeinLimit t x m (SkeinAlgebra.ofBraid t x (σ i)) =
      SkeinAlgebra.toSkeinLimit t x n (SkeinAlgebra.ofBraid t x (σ j)) := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 := incl_generator t x (le_max_left m n) i ⟨i.val, by omega⟩ rfl
  have h2 := incl_generator t x (le_max_right m n) j ⟨i.val, by omega⟩ hij
  rw [← toSkeinLimit_incl t x (le_max_left m n), ← toSkeinLimit_incl t x (le_max_right m n),
    h1, h2]

end Homfly.SkeinTowerSanity
