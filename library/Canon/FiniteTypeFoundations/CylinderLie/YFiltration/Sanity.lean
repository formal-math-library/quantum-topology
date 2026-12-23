/-
Tests for the Y-filtration of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.GroupTheory.Congruence.Filtration.Sanity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SideTwist
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FurtherTheory.HomologyCylinders.CommutatorOrder
import Canon.Lemmas.FurtherTheory.HomologyCylinders.InfiniteOrder
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.Descent
import Canon.Lemmas.FurtherTheory.HomologyCylinders.YSurgeryOrder

/-!
# Tests for the Y-filtration of homology cylinders
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie.YFiltrationSanity

open CongruenceFiltration
open scoped commutatorElement

/-- The product lies in every `C[k]`. -/
theorem one_mem_yTerm (g k : ℕ) : (1 : Cylinder g) ∈ yTerm g k :=
  Relation.EqvGen.refl _

/-- Membership is by surgeries from the product: one surgery on it gives an element of `C[k]`. -/
theorem mem_yTerm_of_surgery {g k : ℕ} {N : Cobordism g g} (hN : N.IsHomologyCylinder)
    (h : (Cobordism.identity g).IsYkSurgery k N) : Cylinder.mk N hN ∈ yTerm g k :=
  .symm _ _ (.rel _ _ ⟨_, N, rfl, rfl, h⟩)

/-- It does not matter which cobordism of the class of the product the surgery starts from. -/
theorem mem_yTerm_of_surgery_class {g k : ℕ} {M N : Cobordism g g} (hM : M.IsHomologyCylinder)
    (hN : N.IsHomologyCylinder) (h1 : Cylinder.mk M hM = 1) (h : M.IsYkSurgery k N) :
    Cylinder.mk N hN ∈ yTerm g k :=
  .symm _ _ (.rel _ _ ⟨M, N, congrArg Subtype.val h1, rfl, h⟩)

/-- **Real example**: over the disc `C[1]` has more than the product in it. -/
theorem exists_mem_yTerm_one_ne : ∃ x ∈ yTerm 0 1, x ≠ (1 : Cylinder 0) := by
  obtain ⟨M, N, hM, hN, h1, h, hne⟩ := exists_discCylinder_surgery
  exact ⟨.mk N hN, mem_yTerm_of_surgery_class hM hN (Subtype.ext h1) h,
    fun e => hne ((congrArg Subtype.val e).trans h1.symm)⟩

/-- **Real example**: over the disc `C[2]` has more than the product in it. -/
theorem exists_mem_yTerm_two_ne : ∃ x ∈ yTerm 0 2, x ≠ (1 : Cylinder 0) := by
  obtain ⟨M, N, hM, hN, h1, h, hne⟩ := exists_discCylinder_surgery_two
  exact ⟨.mk N hN, mem_yTerm_of_surgery_class hM hN (Subtype.ext h1) h,
    fun e => hne ((congrArg Subtype.val e).trans h1.symm)⟩

/-- `C[0]`, outside the range of the source, is the unit alone. -/
theorem yTerm_zero (g : ℕ) : yTerm g 0 = {1} := by
  ext x
  refine ⟨fun h => ?_, fun h => by rw [h]; exact one_mem_yTerm g 0⟩
  have key : ∀ a b : CobordismClass g g, YkEquivalent 0 a b → a = b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨M, N, -, -, P, G, hG, hA, hn, -⟩ := hab
      obtain ⟨z, hz⟩ := hG.nonempty
      obtain ⟨i, -⟩ := hA.2 z hz
      exact (Fin.cast hn i).elim0
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact Subtype.ext (key _ _ h)

theorem mem_yTerm_iff {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (k : ℕ+) (x : Cylinder g) : T.rel k x 1 ↔ x ∈ yTerm g k :=
  h.2 k x 1

theorem eq_of_isYFiltration {g : ℕ} {T T' : CongruenceFiltration (Cylinder g)}
    (h : IsYFiltration T) (h' : IsYFiltration T') : T = T' := by
  have e : T.rel = T'.rel := funext fun k => by
    rcases k with _ | k
    · rw [h.1, h'.1]
    · exact Con.ext fun x y =>
        (h.2 ⟨k + 1, k.succ_pos⟩ x y).trans (h'.2 ⟨k + 1, k.succ_pos⟩ x y).symm
  cases T; cases T'; cases e; rfl

theorem mem_add {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (i j : ℕ+) (x y : Cylinder g) (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j) :
    YEquivalent ((i : ℕ) + j) (x * y) (y * x) := by
  have hi := i.pos
  have hj := j.pos
  have := T.rel_mul_comm ((i : ℕ) - 1) ((j : ℕ) - 1) x y
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at this
  refine (h.2 (i + j) _ _).1 ?_
  convert this ((h.2 i _ _).2 hx) ((h.2 j _ _).2 hy) using 2
  rw [PNat.add_coe]; omega

/-- **`C[k]` is decreasing** from `k = 1` on, whether or not the filtration exists. -/
theorem yTerm_anti {g i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : yTerm g j ⊆ yTerm g i := fun _ h =>
  FurtherTheory.HomologyCylinders.ykEquivalent_of_le hi hij h

/-- **`C[k]` is closed under stacking**, whether or not the filtration exists. -/
theorem mul_mem_yTerm {g k : ℕ} {x y : Cylinder g} (hx : x ∈ yTerm g k) (hy : y ∈ yTerm g k) :
    x * y ∈ yTerm g k := by
  rcases k with _ | k
  · rw [yTerm_zero, Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy, mul_one]
  · simpa [yTerm] using yEquivalent_mul ⟨k + 1, k.succ_pos⟩ hx hy

/-- **`C[k]` is a submonoid of `C` and a union of classes**: with a cylinder it has every cylinder
that is `Y_k`-equivalent to it. -/
theorem exists_submonoid (g k : ℕ) : ∃ S : Submonoid (Cylinder g),
    (S : Set (Cylinder g)) = yTerm g k ∧ ∀ x y, YEquivalent k x y → (x ∈ S ↔ y ∈ S) :=
  ⟨{ carrier := yTerm g k
     mul_mem' := mul_mem_yTerm
     one_mem' := one_mem_yTerm g k }, rfl, fun _ _ h =>
    ⟨fun hx => .trans _ _ _ (.symm _ _ h) hx, fun hy => .trans _ _ _ h hy⟩⟩

/-- The powers of an element of `C[k]` stay in it. -/
theorem pow_mem_yTerm {g k : ℕ} {x : Cylinder g} (hx : x ∈ yTerm g k) :
    ∀ n : ℕ, x ^ n ∈ yTerm g k
  | 0 => by simpa using one_mem_yTerm g k
  | n + 1 => by rw [pow_succ]; exact mul_mem_yTerm (pow_mem_yTerm hx n) hx

/-- `C[k]` is closed under conjugation by an invertible cylinder. -/
theorem conj_mem_yTerm {g k : ℕ} {x : Cylinder g} (hx : x ∈ yTerm g k) (u : (Cylinder g)ˣ) :
    (u : Cylinder g) * x * ↑u⁻¹ ∈ yTerm g k := by
  rcases k with _ | k
  · rw [yTerm_zero, Set.mem_singleton_iff] at hx ⊢
    rw [hx, mul_one, u.mul_inv]
  · have h := yEquivalent_mul ⟨k + 1, k.succ_pos⟩ (yEquivalent_mul ⟨k + 1, k.succ_pos⟩
      (Relation.EqvGen.refl (u : Cylinder g).1) hx) (Relation.EqvGen.refl (↑u⁻¹ : Cylinder g).1)
    simpa [yTerm] using h

/-- The inverse of an invertible element of `C[k]` lies in `C[k]`. -/
theorem inv_mem_yTerm {g k : ℕ} {u : (Cylinder g)ˣ} (hu : (u : Cylinder g) ∈ yTerm g k) :
    (↑u⁻¹ : Cylinder g) ∈ yTerm g k := by
  rcases k with _ | k
  · rw [yTerm_zero, Set.mem_singleton_iff, Units.val_eq_one] at hu ⊢
    rw [hu, inv_one]
  · have h := yEquivalent_mul ⟨k + 1, k.succ_pos⟩ hu (Relation.EqvGen.refl (↑u⁻¹ : Cylinder g).1)
    rw [u.mul_inv, one_mul] at h
    exact .symm _ _ h

/-- A surgery along a graph with `k` nodes joins congruent cylinders in the Y-filtration. -/
theorem rel_of_isYkSurgery {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (k : ℕ+) {M N : Cobordism g g} (hM : M.IsHomologyCylinder) (hN : N.IsHomologyCylinder)
    (hS : M.IsYkSurgery k N) : T.rel k (Cylinder.mk M hM) (Cylinder.mk N hN) :=
  (h.2 k _ _).2 (.rel _ _ ⟨M, N, rfl, rfl, hS⟩)

/-- Modulo `Y_l` every element has an inverse: the quotient `C/Y_l` is a group. -/
theorem exists_inverse {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (k : ℕ+) (x : Cylinder g) :
    ∃ y, YEquivalent ((k : ℕ) + 1) (x * y) 1 := by
  obtain ⟨y, hy⟩ := Aux.unitsMk_surjective T k (T.unitsMk k x)⁻¹
  refine ⟨y, (h.2 (k + 1) _ _).1 (Aux.unitsMk_eq_iff.1 ?_)⟩
  rw [map_mul, hy, mul_inv_cancel, map_one]

/-- Elements of `C[k]` commute modulo `Y_{k+1}`: the group `C[k]/Y_{k+1}` is abelian. -/
theorem yEquivalent_mul_comm {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (k : ℕ+) {x y : Cylinder g} (hx : x ∈ yTerm g k) (hy : y ∈ yTerm g k) :
    YEquivalent ((k : ℕ) + 1) (x * y) (y * x) :=
  (h.2 (k + 1) _ _).1 (T.rel_antitone
    (by have := k.pos; simp only [PNat.add_coe, PNat.one_coe]; omega)
    ((h.2 (k + k) _ _).2 (mem_add h k k x y hx hy)))

/-- **The groups `C[1]/Y_{n+1}` are nilpotent** of class at most `n`. -/
theorem lowerCentralSeries_eq_bot {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
    (h : IsYFiltration T) (n : ℕ+) (H : Subgroup (T.rel ((n : ℕ) + 1)).Quotientˣ)
    (hH : ∀ u ∈ H, ∃ x ∈ yTerm g 1, T.unitsMk n x = u) : H.lowerCentralSeries n = ⊥ :=
  CongruenceFiltrationSanity.lowerCentralSeries_eq_bot T n H fun u hu => by
    obtain ⟨x, hx, e⟩ := hH u hu
    exact ⟨x, e, (h.2 1 x 1).2 hx⟩

/-- The commutator of invertible elements of `C[i]` and `C[j]` lies in `C[i + j]`. -/
theorem commutator_mem_yTerm {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (h : IsYFiltration T)
    (i j : ℕ+) {u v : (Cylinder g)ˣ} (hu : (u : Cylinder g) ∈ yTerm g i)
    (hv : (v : Cylinder g) ∈ yTerm g j) : (↑⁅u, v⁆ : Cylinder g) ∈ yTerm g (i + j) := by
  have h1 := yEquivalent_mul (i + j) (mem_add h i j u v hu hv)
    (Relation.EqvGen.refl (↑(v * u)⁻¹ : Cylinder g).1)
  rw [← Units.val_mul v u, Units.mul_inv, ← Units.val_mul, ← Units.val_mul, mul_inv_rev,
    ← mul_assoc] at h1
  exact h1

/-- **The lower central series** of a group of invertible cylinders in `C[1]`, such as the Torelli
group: its term `k`, counted from `0`, lies in `C[k + 1]`. -/
theorem mem_yTerm_of_mem_lowerCentralSeries {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
    (h : IsYFiltration T) {H : Subgroup (Cylinder g)ˣ}
    (hH : ∀ u ∈ H, (u : Cylinder g) ∈ yTerm g 1) (k : ℕ) :
    ∀ u ∈ H.lowerCentralSeries k, (u : Cylinder g) ∈ yTerm g (k + 1) := by
  induction k with
  | zero => exact hH
  | succ k ih =>
    intro u hu
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hu
    induction hu using Subgroup.closure_induction with
    | one => exact one_mem_yTerm g _
    | mul a b _ _ ha hb => exact mul_mem_yTerm ha hb
    | inv a _ ha => exact inv_mem_yTerm ha
    | mem a ha =>
      obtain ⟨p, hp, q, hq, rfl⟩ := ha
      exact commutator_mem_yTerm h k.succPNat 1 (ih p hp) (hH q hq)

/-- In the Y-filtration of the disc a class other than the product is congruent to it modulo
`Y_1`. -/
theorem exists_rel_one_ne {T : CongruenceFiltration (Cylinder 0)} (h : IsYFiltration T) :
    ∃ x : Cylinder 0, x ≠ 1 ∧ T.rel 1 x 1 := by
  obtain ⟨x, hx, hne⟩ := exists_mem_yTerm_one_ne
  exact ⟨x, hne, (mem_yTerm_iff h 1 x).2 hx⟩

/-- In the Y-filtration of the disc the second step is not trivial either. -/
theorem exists_rel_two_ne {T : CongruenceFiltration (Cylinder 0)} (h : IsYFiltration T) :
    ∃ x : Cylinder 0, x ≠ 1 ∧ T.rel 2 x 1 := by
  obtain ⟨x, hx, hne⟩ := exists_mem_yTerm_two_ne
  exact ⟨x, hne, (mem_yTerm_iff h 2 x).2 hx⟩

/-- **Non-example**: from genus two on there is a cylinder none of whose powers lies in `C[2]`, nor
in a later term. -/
theorem exists_pow_notMem_yTerm {g : ℕ} (hg : 2 ≤ g) :
    ∃ x : Cylinder g, ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → x ^ n ∉ yTerm g k :=
  FurtherTheory.HomologyCylinders.exists_forall_pow_not_yEquivalent hg

/-- **The second step is strict** from genus three on: some element of `C[1]` has no power in
`C[2]`, nor in a later term. -/
theorem exists_mem_yTerm_one_forall_pow_notMem {g : ℕ} (hg : 3 ≤ g) :
    ∃ x ∈ yTerm g 1, ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → x ^ n ∉ yTerm g k :=
  FurtherTheory.HomologyCylinders.exists_yEquivalent_one_forall_pow_not_yEquivalent hg

/-- From genus two on the groups `C/Y_k` of the Y-filtration, `k ≥ 2`, are infinite: one cylinder
has infinite order in all of them. -/
theorem exists_pow_not_rel {g : ℕ} (hg : 2 ≤ g) {T : CongruenceFiltration (Cylinder g)}
    (h : IsYFiltration T) :
    ∃ x : Cylinder g, ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → ¬ T.rel k (x ^ n) 1 := by
  obtain ⟨x, hx⟩ := exists_pow_notMem_yTerm hg
  exact ⟨x, fun n hn k hk hr => hx n hn k hk ((mem_yTerm_iff h ⟨k, by omega⟩ _).1 hr)⟩

/-- From genus two on the groups `C/Y_k` of the Y-filtration, `k ≥ 3`, are not commutative. -/
theorem exists_not_rel_mul_comm {g : ℕ} (hg : 2 ≤ g) {T : CongruenceFiltration (Cylinder g)}
    (h : IsYFiltration T) : ∃ x y : Cylinder g, ∀ k, 3 ≤ k → ¬ T.rel k (x * y) (y * x) := by
  obtain ⟨x, y, hxy⟩ :=
    FurtherTheory.HomologyCylinders.exists_commutator_forall_pow_not_yEquivalent hg
  refine ⟨x, y, fun k hk hc => hxy 1 one_ne_zero k hk ?_⟩
  have h1 := (T.rel k).mul hc ((T.rel k).refl ↑(y * x)⁻¹)
  rw [← Units.val_mul y x, Units.mul_inv, ← Units.val_mul, ← Units.val_mul, mul_inv_rev,
    ← mul_assoc] at h1
  rw [pow_one]
  exact (h.2 ⟨k, by omega⟩ _ _).1 h1

/-- **Non-example**: the filtration with one class in each degree is not the Y-filtration. -/
theorem not_isYFiltration_of_rel_eq_top {g : ℕ} (hg : 2 ≤ g) {T : CongruenceFiltration (Cylinder g)}
    (hT : ∀ k, T.rel k = ⊤) : ¬ IsYFiltration T := fun h => by
  obtain ⟨x, hx⟩ := exists_pow_not_rel hg h
  exact hx 1 one_ne_zero 2 le_rfl (by rw [hT]; trivial)

/-- **Non-example**: a class outside `C[0]`, the product with the side turned once. -/
theorem exists_notMem_yTerm_zero {g : ℕ} (i : Fin g) : ∃ x : Cylinder g, x ∉ yTerm g 0 := by
  obtain ⟨N, hN, hne⟩ := exists_sideTurned i
  refine ⟨.mk N hN, fun h => hne ?_⟩
  rw [yTerm_zero] at h
  exact Cobordism.equivalent_of_mk_eq (congrArg Subtype.val (h : Cylinder.mk N hN = 1))

end FiniteTypeFoundations.CylinderLie.YFiltrationSanity

end
