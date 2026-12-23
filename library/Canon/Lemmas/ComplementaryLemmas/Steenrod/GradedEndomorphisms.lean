import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the endomorphisms of a graded vector space

A function `deg` on the standard basis of `K^ι` grades the ring `End(K^ι)`: an endomorphism has
degree `n` if it takes the basis vector `e_j` to a combination of the `e_i` of degree `n + deg j`.

Every ring has the grading in which all elements have degree `0`.
-/

noncomputable section

namespace ComplementaryLemmas

namespace GradedEnd

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] (deg : ι → ℤ)

/-- The endomorphisms of degree `n`. -/
def degree (n : ℤ) : AddSubgroup (Module.End K (ι → K)) where
  carrier := {f | ∀ i j, deg i ≠ n + deg j → f (Pi.single j 1) i = 0}
  add_mem' hf hg i j h := by
    rw [LinearMap.add_apply, Pi.add_apply, hf i j h, hg i j h, add_zero]
  zero_mem' _ _ _ := rfl
  neg_mem' hf i j h := by rw [LinearMap.neg_apply, Pi.neg_apply, hf i j h, neg_zero]

omit [Fintype ι] in
/-- Membership in the endomorphisms of degree `n`. -/
theorem mem_degree {n : ℤ} {f : Module.End K (ι → K)} :
    f ∈ degree deg n ↔ ∀ i j, deg i ≠ n + deg j → f (Pi.single j 1) i = 0 :=
  Iff.rfl

/-- Two endomorphisms with the same matrix are equal. -/
theorem ext_single {f g : Module.End K (ι → K)}
    (h : ∀ i j, f (Pi.single j 1) i = g (Pi.single j 1) i) : f = g :=
  LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun i => h i j)

/-- The part of degree `n` of an endomorphism. -/
def part (n : ℤ) : Module.End K (ι → K) →+ degree (K := K) deg n where
  toFun f := ⟨LinearMap.pi fun i => ∑ j, if deg i = n + deg j then
      f (Pi.single j 1) i • LinearMap.proj j else 0, fun i j h => by
    rw [LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · have : k ≠ j := fun e => h (e ▸ hk)
      simp [this]
    · rfl⟩
  map_zero' := Subtype.ext (LinearMap.ext fun v => funext fun i => by simp)
  map_add' f g := Subtype.ext (ext_single fun i j => by
    simp only [AddSubgroup.coe_add, LinearMap.add_apply, Pi.add_apply, LinearMap.pi_apply,
      LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [add_mul])

/-- The matrix of the part of degree `n`. -/
theorem part_apply (n : ℤ) (f : Module.End K (ι → K)) (i j : ι) :
    (part deg n f : Module.End K (ι → K)) (Pi.single j 1) i =
      if deg i = n + deg j then f (Pi.single j 1) i else 0 := by
  simp only [part, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.pi_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
  · split_ifs <;> simp
  · split_ifs <;> simp [hk]

/-- The degrees that occur. -/
def degrees : Finset ℤ := Finset.univ.image fun x : ι × ι => deg x.1 - deg x.2

/-- The identity has degree `0`, and degrees add up in products. -/
theorem gradedMonoid : SetLike.GradedMonoid (degree (K := K) deg) where
  one_mem i j h := by
    have : i ≠ j := by rintro rfl; simp at h
    simp [this]
  mul_mem m n f g hf hg i j h := by
    have hs : g (Pi.single j 1) = ∑ k, g (Pi.single j 1) k • (Pi.single k 1 : ι → K) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [Module.End.mul_apply, hs, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : deg k = n + deg j
    · rw [hf i k (fun h2 => h (by omega)), mul_zero]
    · rw [hg k j h1, zero_mul]

/-- The map to the direct sum of the degrees. -/
def parts : Module.End K (ι → K) →+ DirectSum ℤ fun n => degree (K := K) deg n :=
  ∑ k ∈ degrees deg, (DirectSum.of (fun n => degree (K := K) deg n) k).comp (part deg k)

/-- The ring of endomorphisms is graded. -/
abbrev gradedRing : GradedRing (degree (K := K) deg) where
  toGradedMonoid := gradedMonoid deg
  toDecomposition := .ofAddHom _ (parts deg)
    (AddMonoidHom.ext fun f => ext_single fun i j => by
      simp only [parts, AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, map_sum,
        DirectSum.coeAddMonoidHom_of, LinearMap.sum_apply, Finset.sum_apply, part_apply]
      rw [Finset.sum_eq_single (deg i - deg j)]
      · simp
      · exact fun k _ hk => if_neg fun h => hk (by omega)
      · exact fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))) h)
    (DirectSum.addHom_ext fun n x => by
      have hx (k : ℤ) : part deg k (x : Module.End K (ι → K)) = if h : k = n then h ▸ x else 0 := by
        refine Subtype.ext (ext_single fun i j => ?_)
        rw [part_apply]
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · exact x.2 i j fun h => h2 (by omega)
        · subst h2; exact (x.2 i j h1).symm
        · rfl
      simp only [parts, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.finsetSum_apply, hx, AddMonoidHom.id_apply]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk
        rw [dif_neg hk, map_zero]
      · intro h
        have : x = 0 := Subtype.ext (ext_single fun i j => x.2 i j fun h' => h
          (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, by simp [h']⟩))
        simp [this])

end GradedEnd

namespace DegreeZero

variable (A : Type*) [Ring A]

/-- The grading of a ring in which all elements have degree `0`. -/
def degree (n : ℤ) : AddSubgroup A := if n = 0 then ⊤ else ⊥

/-- Every element has degree `0`. -/
theorem mem_degree_zero (a : A) : a ∈ degree A 0 := by simp [degree]

/-- The ring is graded by the grading in which all elements have degree `0`. -/
abbrev gradedRing : GradedRing (degree A) where
  one_mem := mem_degree_zero A 1
  mul_mem m n a b ha hb := by
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm hn; exact mem_degree_zero A _
      · rw [degree, if_neg hn, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
    · rw [degree, if_neg hm, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]; exact zero_mem _
  toDecomposition := .ofAddHom _ ((DirectSum.of (fun n => degree A n) 0).comp
      ((AddMonoidHom.id A).codRestrict _ (mem_degree_zero A)))
    (AddMonoidHom.ext fun a => by simp)
    (DirectSum.addHom_ext fun n x => by
      by_cases hn : n = 0
      · subst hn; simp
      · have : x = 0 := Subtype.ext (by simpa [degree, hn] using x.2)
        rw [this, map_zero, map_zero, map_zero])

end DegreeZero

end ComplementaryLemmas

end
