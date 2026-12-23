import Canon.Lemmas.Braid.DualGerm
import Canon.Lemmas.FurtherTheory.OrthoschemeSplitting.Column
import Canon.Lemmas.Geometry.OrthoschemeComplex.Steps
import Mathlib.Topology.Homotopy.Contractible

/-!
# The orthoscheme complex of the braid group is contractible

The complex is pushed down below `1` through the meets `v ⊓ δ ^ j` of its vertices with the powers
of `δ`, for `j` from infinity down to `0`. What lies below `1` is then pushed up to `1` through the
meets `v δ ^ j ⊓ 1`, for `j` from `0` to infinity.

## Main results

* `Braid.OrthoschemeComplex.contractibleSpace`: the complex is contractible.
-/

open FurtherTheory.OrthoschemeSplitting Geometry.OrthoschemeComplex

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

/-- A quotient is simple when the second braid lies between the first one and its product
with `δ`. -/
theorem inv_mul_mem_simples_iff {x y : BraidGroup n} :
    x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) ↔
      dualPrefixLE x y ∧ dualPrefixLE y (x * dualGarside n) := by
  refine and_congr_right fun _ => ?_
  rw [dualPrefixLE, show (x⁻¹ * y)⁻¹ * dualGarside n = y⁻¹ * (x * dualGarside n) by group]
  rfl

/-- The simplices are the finite sets of braids any two of which differ by a simple element. -/
theorem mem_faces_iff {t : Finset (BraidGroup n)} : t ∈ (dualComplex n).faces ↔ t.Nonempty ∧
    ∀ x ∈ t, ∀ y ∈ t, x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) ∨
      y⁻¹ * x ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  refine ⟨fun ht => ⟨((dualComplex n).isRelLowerSet_faces ht).1, fun x hx y hy =>
    mem_simples_or_mem_simples ht hx hy⟩, fun ⟨hne, h⟩ => ?_⟩
  have htot : ∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x :=
    fun x hx y hy => (h x hx y hy).imp And.left And.left
  obtain ⟨a, ha, hle⟩ := exists_least_of_chain hne htot
  obtain ⟨b, hb, hge⟩ := exists_greatest_of_chain hne htot
  refine ⟨htot, a, ha, b, hb, fun x hx => ⟨hle x hx, hge x hx⟩, ?_⟩
  rcases h a ha b hb with h' | h'
  · exact h'
  · have hab : a = b := by
      refine eq_of_dualPrefixLE_of_dualRank_eq (hle b hb) (le_antisymm
        (dualRank_le_of_dualPrefixLE (hle b hb)) (dualRank_le_of_dualPrefixLE h'.1))
    rwa [hab] at h' ⊢

/-- For two braids that differ by a simple element, the heights tell which one comes first. -/
theorem inv_mul_mem_simples_of_dualRank_le {x y : BraidGroup n}
    (h : x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) ∨
      y⁻¹ * x ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hr : dualRank x ≤ dualRank y) :
    x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  rcases h with h | h
  · exact h
  · obtain rfl : y = x := eq_of_dualPrefixLE_of_dualRank_eq h.1
      (le_antisymm (dualRank_le_of_dualPrefixLE h.1) hr)
    exact h

/-- Maps of the braids form a step when they keep simple quotients, each by itself and both
together in the order given by the heights. -/
theorem isStep_of_forall {h : BraidGroup n → ℤ} {F G : BraidGroup n → BraidGroup n}
    (hF : ∀ x y, x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) →
      (F x)⁻¹ * F y ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hG : ∀ x y, x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) →
      (G x)⁻¹ * G y ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hFG : ∀ x y, (x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) ∨
      y⁻¹ * x ∈ Garside.simples (bandGenerators n) (dualGarside n)) → h x ≤ h y →
        (F x)⁻¹ * G y ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    IsStep (dualComplex n) h F G := by
  classical
  intro a b hab hle
  obtain ⟨hne, hnear⟩ := mem_faces_iff.1 hab
  have ha : ∀ x ∈ a, x ∈ a ∪ b := fun x hx => Finset.mem_union_left _ hx
  have hb : ∀ x ∈ b, x ∈ a ∪ b := fun x hx => Finset.mem_union_right _ hx
  refine mem_faces_iff.2 ⟨?_, fun u hu v hv => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_union.1 hx with h | h
    exacts [⟨F x, Finset.mem_union_left _ (Finset.mem_image_of_mem F h)⟩,
      ⟨G x, Finset.mem_union_right _ (Finset.mem_image_of_mem G h)⟩]
  · rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv <;>
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    · exact (hnear x (ha x hx) y (ha y hy)).imp (hF x y) (hF y x)
    · exact Or.inl (hFG x y (hnear x (ha x hx) y (hb y hy)) (hle x hx y hy))
    · exact Or.inr (hFG y x (hnear y (ha y hy) x (hb x hx)) (hle y hy x hx))
    · exact (hnear x (hb x hx) y (hb y hy)).imp (hG x y) (hG y x)

/-- The meet of two braids for the prefix order. -/
noncomputable def meet (x y : BraidGroup n) : BraidGroup n := (DualGarside.exists_glb x y).choose

theorem meet_le_left (x y : BraidGroup n) : dualPrefixLE (meet x y) x :=
  (DualGarside.exists_glb x y).choose_spec.1

theorem meet_le_right (x y : BraidGroup n) : dualPrefixLE (meet x y) y :=
  (DualGarside.exists_glb x y).choose_spec.2.1

theorem le_meet {x y z : BraidGroup n} (hx : dualPrefixLE z x) (hy : dualPrefixLE z y) :
    dualPrefixLE z (meet x y) :=
  (DualGarside.exists_glb x y).choose_spec.2.2 z hx hy

/-- Braids that precede each other are equal. -/
theorem eq_of_le_of_le {x y : BraidGroup n} (h : dualPrefixLE x y) (h' : dualPrefixLE y x) :
    x = y :=
  eq_of_dualPrefixLE_of_dualRank_eq h
    (le_antisymm (dualRank_le_of_dualPrefixLE h) (dualRank_le_of_dualPrefixLE h'))

/-- Meets keep simple quotients. -/
theorem inv_meet_mul_meet_mem_simples {x y z w : BraidGroup n}
    (hxy : x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hzw : z⁻¹ * w ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (meet x z)⁻¹ * meet y w ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  rw [inv_mul_mem_simples_iff] at hxy hzw ⊢
  refine ⟨le_meet (dualPrefixLE_trans (meet_le_left x z) hxy.1)
    (dualPrefixLE_trans (meet_le_right x z) hzw.1), ?_⟩
  have h : dualPrefixLE (meet y w * dualGarside n ^ (-1 : ℤ)) (meet x z) := by
    refine le_meet ?_ ?_
    · simpa using le_mul_zpow (dualPrefixLE_trans (meet_le_left y w) hxy.2) (-1)
    · simpa using le_mul_zpow (dualPrefixLE_trans (meet_le_right y w) hzw.2) (-1)
  simpa using le_mul_zpow h 1

/-- A braid precedes the large powers of `δ`, and its products with them are positive. -/
theorem exists_forall_le_zpow (x : BraidGroup n) :
    ∃ m : ℤ, ∀ j, m ≤ j → dualPrefixLE x (dualGarside n ^ j) ∧
      dualPrefixLE 1 (x * dualGarside n ^ j) := by
  have hpow : ∀ {a b : ℤ}, a ≤ b → dualPrefixLE (dualGarside n ^ a) (dualGarside n ^ b) :=
    fun {a b} hab => by
      simpa [← zpow_add] using le_self_mul_zpow (dualGarside n ^ a) (sub_nonneg.2 hab)
  obtain ⟨k, Q, hQ, hx⟩ := exists_zpow_mul_mem_bandSubmonoid x
  obtain ⟨l, R, hR, hx'⟩ := exists_zpow_mul_mem_bandSubmonoid x⁻¹
  have h1 : dualPrefixLE (dualGarside n ^ k) x := by
    rwa [dualPrefixLE, hx, inv_mul_cancel_left]
  have h2 : dualPrefixLE (x * dualGarside n ^ l) 1 := by
    rwa [dualPrefixLE, mul_one, mul_inv_rev, hx', inv_mul_cancel_left]
  refine ⟨max (-k) (-l), fun j hj => ⟨?_, ?_⟩⟩
  · refine dualPrefixLE_trans ?_ (hpow ((le_max_right _ _).trans hj))
    simpa [mul_assoc, ← zpow_add] using le_mul_zpow h2 (-l)
  · refine dualPrefixLE_trans ?_ (le_mul_zpow h1 j)
    rw [← zpow_add, ← zpow_zero (dualGarside n)]
    exact hpow (by have := (le_max_left (-k) (-l)).trans hj; omega)

/-- **The orthoscheme complex of the braid group is contractible.** -/
theorem contractibleSpace (n : ℕ) : ContractibleSpace (OrthoschemeComplex n) := by
  classical
  have hδ : ∀ x : BraidGroup n,
      x⁻¹ * (x * dualGarside n) ∈ Garside.simples (bandGenerators n) (dualGarside n) := fun x =>
    inv_mul_mem_simples_iff.2 ⟨by simpa using le_self_mul_zpow x zero_le_one, dualPrefixLE_refl _⟩
  have h1 : ∀ x : BraidGroup n,
      x⁻¹ * x ∈ Garside.simples (bandGenerators n) (dualGarside n) := fun x =>
    inv_mul_mem_simples_iff.2 ⟨dualPrefixLE_refl _, by simpa using le_self_mul_zpow x zero_le_one⟩
  have hpow : ∀ (x : BraidGroup n) (j : ℤ),
      x * dualGarside n ^ j * dualGarside n = x * dualGarside n * dualGarside n ^ j := fun x j => by
    rw [mul_assoc, mul_assoc, ← zpow_add_one, add_comm, zpow_one_add]
  have hmul : ∀ (x y : BraidGroup n) (j : ℤ),
      x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) →
        (x * dualGarside n ^ j)⁻¹ * (y * dualGarside n ^ j) ∈
          Garside.simples (bandGenerators n) (dualGarside n) := fun x y j h => by
    rw [inv_mul_mem_simples_iff] at h ⊢
    exact ⟨le_mul_zpow h.1 j, by rw [hpow]; exact le_mul_zpow h.2 j⟩
  -- the vertices are pushed down below `1`
  let F : ℤ → BraidGroup n → BraidGroup n := fun j x => meet x (dualGarside n ^ j)
  have hF : ∀ j, IsStep (dualComplex n) dualRank (F j) (F (j + 1)) := fun j =>
    isStep_of_forall (fun x y h => inv_meet_mul_meet_mem_simples h (h1 _))
      (fun x y h => inv_meet_mul_meet_mem_simples h (h1 _)) fun x y h hr =>
        inv_meet_mul_meet_mem_simples (inv_mul_mem_simples_of_dualRank_le h hr)
          (by rw [zpow_add_one]; exact hδ _)
  -- and then up to `1`
  let E : ℤ → BraidGroup n → BraidGroup n := fun j x => meet (x * dualGarside n ^ j) 1
  have hE : ∀ j, IsStep (dualComplex n) (fun x => -dualRank x) (E j) (E (j + 1)) := fun j =>
    isStep_of_forall (fun x y h => inv_meet_mul_meet_mem_simples (hmul x y j h) (h1 _))
      (fun x y h => inv_meet_mul_meet_mem_simples (hmul x y (j + 1) h) (h1 _)) fun x y h hr => by
        refine inv_meet_mul_meet_mem_simples ?_ (h1 _)
        have h' := inv_mul_mem_simples_iff.1
          (inv_mul_mem_simples_of_dualRank_le h.symm (neg_le_neg_iff.1 hr))
        rw [inv_mul_mem_simples_iff, zpow_add_one, ← mul_assoc]
        refine ⟨?_, ?_⟩
        · rw [hpow]
          exact le_mul_zpow h'.2 j
        · rw [hpow, hpow]
          simpa [mul_assoc, ← zpow_one_add] using le_mul_zpow h'.1 (1 + j)
  have hinj := fun t (ht : t ∈ (dualComplex n).faces) => injOn_dualRank ht
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_homotopic_of_steps hinj (fun _ => card_le) finite_neighbours
    hF (F' := id) (fun x => by
      obtain ⟨m, hm⟩ := exists_forall_le_zpow x
      exact ⟨m, fun j hj => eq_of_le_of_le (meet_le_left _ _)
        (le_meet (dualPrefixLE_refl x) (hm j hj).1)⟩) 0
  obtain ⟨f', g', hf', hg', hfg'⟩ := exists_homotopic_of_steps hinj (fun _ => card_le)
    finite_neighbours hE (F' := fun _ => 1) (fun x => by
      obtain ⟨m, hm⟩ := exists_forall_le_zpow x
      exact ⟨m, fun j hj => eq_of_le_of_le (meet_le_right _ _)
        (le_meet (hm j hj).2 (dualPrefixLE_refl 1))⟩) 0
  have h0 : f = f' := ContinuousMap.ext fun p => Point.ext (by simp [hf, hf', F, E])
  have h2 : g = ContinuousMap.id _ := ContinuousMap.ext fun p => Point.ext (by simp [hg])
  have h3 : g' = ContinuousMap.const _ (vertex (dualComplex n) dualRank 1) :=
    ContinuousMap.ext fun p => Point.ext (by
      rw [hg']
      refine (Finsupp.single_finsetSum _ _ _).symm.trans ?_
      exact congrArg (Finsupp.single 1) p.sum_weight)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, h2 ▸ h3 ▸ hfg.symm.trans (h0 ▸ hfg')⟩

end Braid.OrthoschemeComplex
