import Canon.Lemmas.BMW.MarkovModel.Basic
import Canon.Lemmas.BMW.MinusSpan
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The levels of a model of the Birman–Murakami–Wenzl tower

The relations of a model, read with natural numbers as indices; membership of the generators and
of their inverses in the levels; the level of `n` strands commutes with the generators of index
at least `n`; and the level of `n + 2` strands is spanned by the products `u * c * v` with `u`,
`v` from the level below and `c` one of `1`, the last crossing and the last cup over a cap.
-/

namespace BMW

/-- The number `q - q⁻¹`. -/
noncomputable abbrev eta (q : ℂˣ) : ℂ := (q : ℂ) - (q : ℂ)⁻¹

/-- The value `x` of a closed loop. -/
noncomputable abbrev loop (r q : ℂˣ) : ℂ := BWMAlgebra.loopValue (r : ℂ) q

/-- `x (q - q⁻¹) = r - r⁻¹ + (q - q⁻¹)`. -/
theorem loop_mul_eta {r q : ℂˣ} (hη : eta q ≠ 0) :
    loop r q * eta q = (r : ℂ) - (r : ℂ)⁻¹ + eta q := by
  have h : loop r q = ((r : ℂ) - (r : ℂ)⁻¹) / eta q + 1 := rfl
  rw [h, add_mul, one_mul, div_mul_cancel₀ _ hη]

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B)

/-! ### The relations -/

/-- `e i * e i = x e i`. -/
theorem E_mul_E (i : ℕ) : M.E i * M.E i = loop r q • M.E i :=
  (M.relations (i + 2)).e_mul_e ⟨i, by omega⟩

/-- The braid relation. -/
theorem braid (i : ℕ) :
    (M.G i : B) * M.G (i + 1) * M.G i = M.G (i + 1) * M.G i * M.G (i + 1) :=
  (M.relations (i + 3)).braid ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl

/-- Distant crossings commute. -/
theorem G_comm {i j : ℕ} (h : i + 2 ≤ j) : Commute (M.G i : B) (M.G j) :=
  (M.relations (j + 2)).g_comm ⟨i, by omega⟩ ⟨j, by omega⟩ h

/-- A crossing commutes with a distant cup over a cap. -/
theorem G_comm_E {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) : Commute (M.G i : B) (M.E j) :=
  (M.relations (i + j + 2)).g_e_comm ⟨i, by omega⟩ ⟨j, by omega⟩ (by
    simp only [Nat.dist]; omega)

/-- Distant cups over caps commute. -/
theorem E_comm {i j : ℕ} (h : i + 2 ≤ j) : Commute (M.E i) (M.E j) :=
  (M.relations (j + 2)).e_comm ⟨i, by omega⟩ ⟨j, by omega⟩ h

/-- `e (i + 1) * e i * e (i + 1) = e (i + 1)`. -/
theorem E_succ_mul_E_mul (i : ℕ) : M.E (i + 1) * M.E i * M.E (i + 1) = M.E (i + 1) :=
  (M.relations (i + 3)).e_e_e ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (by simp [Nat.dist])

/-- `g i * g (i + 1) * e i = e (i + 1) * e i`. -/
theorem G_mul_G_succ_mul_E (i : ℕ) :
    (M.G i : B) * M.G (i + 1) * M.E i = M.E (i + 1) * M.E i :=
  (M.relations (i + 3)).g_g_e ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Nat.dist])

/-- `g (i + 1) * g i * e (i + 1) = e i * e (i + 1)`. -/
theorem G_succ_mul_G_mul_E (i : ℕ) :
    (M.G (i + 1) : B) * M.G i * M.E (i + 1) = M.E i * M.E (i + 1) :=
  (M.relations (i + 3)).g_g_e ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (by simp [Nat.dist])

/-- `e (i + 1) * g i * g (i + 1) = e (i + 1) * e i`. -/
theorem E_succ_mul_G_mul_G (i : ℕ) :
    M.E (i + 1) * (M.G i : B) * M.G (i + 1) = M.E (i + 1) * M.E i :=
  (M.relations (i + 3)).e_g_g ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (by simp [Nat.dist])

/-- `e i * g (i + 1) * g i = e i * e (i + 1)`. -/
theorem E_mul_G_succ_mul_G (i : ℕ) :
    M.E i * (M.G (i + 1) : B) * M.G i = M.E i * M.E (i + 1) :=
  (M.relations (i + 3)).e_g_g ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Nat.dist])

/-- `g i * e i = r⁻¹ e i`. -/
theorem G_mul_E (i : ℕ) : (M.G i : B) * M.E i = (r : ℂ)⁻¹ • M.E i := by
  have h := (M.relations (i + 2)).g_mul_e ⟨i, by omega⟩
  rwa [Units.val_inv_eq_inv_val] at h

/-- `e i * g i = r⁻¹ e i`. -/
theorem E_mul_G (i : ℕ) : M.E i * (M.G i : B) = (r : ℂ)⁻¹ • M.E i := by
  have h := (M.relations (i + 2)).e_mul_g ⟨i, by omega⟩
  rwa [Units.val_inv_eq_inv_val] at h

/-- `e (i + 1) * g i * e (i + 1) = r e (i + 1)`. -/
theorem E_succ_mul_G_mul_E (i : ℕ) :
    M.E (i + 1) * (M.G i : B) * M.E (i + 1) = (r : ℂ) • M.E (i + 1) :=
  (M.relations (i + 3)).e_g_e ⟨i + 1, by omega⟩ ⟨i, by omega⟩ (by simp [Nat.dist])

/-- The inverse of a crossing, by the skein relation. -/
theorem G_inv_eq (i : ℕ) :
    (((M.G i)⁻¹ : Bˣ) : B) = (M.G i : B) - eta q • 1 + eta q • M.E i := by
  have h := (M.relations (i + 2)).skein ⟨i, by omega⟩
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at h
  rw [← h]
  simp only [eta]
  module

/-- A crossing squared. -/
theorem G_mul_self (i : ℕ) :
    (M.G i : B) * M.G i = 1 + eta q • (M.G i : B) - (eta q * (r : ℂ)⁻¹) • M.E i := by
  have h := congrArg (fun t => (M.G i : B) * t) (M.G_inv_eq i)
  simp only [Units.mul_inv, mul_add, mul_sub, mul_smul_comm, mul_one, G_mul_E, smul_smul] at h
  rw [h]
  module

/-- A cup over a cap is a combination of a crossing and its inverse. -/
theorem E_eq (hη : eta q ≠ 0) (i : ℕ) :
    M.E i = 1 + (eta q)⁻¹ • ((((M.G i)⁻¹ : Bˣ) : B) - M.G i) := by
  rw [G_inv_eq, show (M.G i : B) - eta q • (1 : B) + eta q • M.E i - M.G i =
    eta q • (M.E i - 1) by module, smul_smul, inv_mul_cancel₀ hη, one_smul]
  abel

/-- What commutes with a crossing commutes with the cup over a cap at the same place. -/
theorem commute_E_of_commute_G (hη : eta q ≠ 0) {i : ℕ} {a : B}
    (h : Commute a (M.G i : B)) : Commute a (M.E i) := by
  rw [M.E_eq hη]
  exact (Commute.one_right a).add_right ((h.units_inv_right.sub_right h).smul_right _)

/-! ### The levels -/

/-- A crossing of index `i` belongs to the levels of more than `i + 1` strands. -/
theorem G_mem {i n : ℕ} (h : i + 1 < n) : (M.G i : B) ∈ M.level n :=
  Algebra.subset_adjoin (Or.inl ⟨i, h, rfl⟩)

/-- A cup over a cap of index `i` belongs to the levels of more than `i + 1` strands. -/
theorem E_mem {i n : ℕ} (h : i + 1 < n) : M.E i ∈ M.level n :=
  Algebra.subset_adjoin (Or.inr ⟨i, h, rfl⟩)

/-- The inverse of a crossing belongs to the level of the crossing. -/
theorem G_inv_mem {i n : ℕ} (h : i + 1 < n) : (((M.G i)⁻¹ : Bˣ) : B) ∈ M.level n := by
  rw [G_inv_eq]
  exact add_mem (sub_mem (M.G_mem h) (Subalgebra.smul_mem _ (one_mem _) _))
    (Subalgebra.smul_mem _ (M.E_mem h) _)

/-- The levels increase. -/
theorem level_mono {m n : ℕ} (h : m ≤ n) : M.level m ≤ M.level n := by
  refine Algebra.adjoin_mono (Set.union_subset_union ?_ ?_) <;>
    exact Set.image_mono fun i hi => lt_of_lt_of_le hi h

/-- An element of one level belongs to every higher one. -/
theorem mem_level_of_le {m n : ℕ} (h : m ≤ n) {a : B} (ha : a ∈ M.level m) : a ∈ M.level n :=
  M.level_mono h ha

/-- Induction along the elements of a level. -/
theorem level_induction {n : ℕ} {p : B → Prop} (halg : ∀ c : ℂ, p (algebraMap ℂ B c))
    (hG : ∀ i, i + 1 < n → p (M.G i)) (hE : ∀ i, i + 1 < n → p (M.E i))
    (hadd : ∀ a b, p a → p b → p (a + b)) (hmul : ∀ a b, p a → p b → p (a * b))
    {a : B} (ha : a ∈ M.level n) : p a := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    exacts [hG i hi, hE i hi]
  | algebraMap c => exact halg c
  | add a b _ _ ha hb => exact hadd a b ha hb
  | mul a b _ _ ha hb => exact hmul a b ha hb

/-- With at most one strand there are only scalars. -/
theorem exists_eq_smul_one {n : ℕ} (hn : n ≤ 1) {a : B} (ha : a ∈ M.level n) :
    ∃ c : ℂ, a = c • 1 := by
  refine M.level_induction (p := fun a => ∃ c : ℂ, a = c • 1) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun c => ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · exact fun i hi => absurd hi (by omega)
  · exact fun i hi => absurd hi (by omega)
  · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, (add_smul _ _ _).symm⟩
  · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c * d, by rw [smul_mul_smul_comm, mul_one]⟩

/-- The level of `n` strands commutes with the crossings of index at least `n`. -/
theorem commute_G_of_mem {n m : ℕ} (h : n ≤ m) {a : B} (ha : a ∈ M.level n) :
    Commute a (M.G m : B) := by
  refine M.level_induction (p := fun a => Commute a (M.G m : B)) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun c => Algebra.commute_algebraMap_left c _
  · exact fun i hi => M.G_comm (by omega)
  · exact fun i hi => (M.G_comm_E (Or.inr (by omega))).symm
  · exact fun a b ha hb => ha.add_left hb
  · exact fun a b ha hb => ha.mul_left hb

/-- The level of `n` strands commutes with the inverses of the crossings of index at least
`n`. -/
theorem commute_G_inv_of_mem {n m : ℕ} (h : n ≤ m) {a : B} (ha : a ∈ M.level n) :
    Commute a (((M.G m)⁻¹ : Bˣ) : B) :=
  (M.commute_G_of_mem h ha).units_inv_right

/-- The level of `n` strands commutes with the cups over caps of index at least `n`. -/
theorem commute_E_of_mem {n m : ℕ} (h : n ≤ m) {a : B} (ha : a ∈ M.level n) :
    Commute a (M.E m) := by
  refine M.level_induction (p := fun a => Commute a (M.E m)) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun c => Algebra.commute_algebraMap_left c _
  · exact fun i hi => M.G_comm_E (Or.inl (by omega))
  · exact fun i hi => M.E_comm (by omega)
  · exact fun a b ha hb => ha.add_left hb
  · exact fun a b ha hb => ha.mul_left hb

/-- The map of the presented algebra on `n` strands to the model. -/
noncomputable def ofPresented (n : ℕ) :
    BWMAlgebra ℂ r (loop r q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] B :=
  BWMAlgebra.lift (M.relations n)

/-- The image of the presented algebra on `n` strands is the level of `n` strands. -/
theorem range_ofPresented (n : ℕ) : (M.ofPresented n).range = M.level n := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    show M.ofPresented n x ∈ M.level n
    induction x using BWMAlgebra.induction with
    | halg c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | hg i => exact (BWMAlgebra.lift_g (M.relations n) i).symm ▸ M.G_mem (by omega)
    | hginv i => exact (BWMAlgebra.lift_g_inv (M.relations n) i).symm ▸ M.G_inv_mem (by omega)
    | he i => exact (BWMAlgebra.lift_e (M.relations n) i).symm ▸ M.E_mem (by omega)
    | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
    | hmul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  · rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, BWMAlgebra.lift_g (M.relations n) (⟨i, by simp at hi; omega⟩ : Fin (n - 1))⟩
    · exact ⟨_, BWMAlgebra.lift_e (M.relations n) (⟨i, by simp at hi; omega⟩ : Fin (n - 1))⟩

/-- Induction along the last strand: a property of the elements of the level of `n + 2` strands
which holds for the products `u * v`, `u * g n * v` and `u * e n * v`, with `u`, `v` from the
level below, and is linear, holds everywhere. -/
theorem level_induction_last {n : ℕ} {p : B → Prop}
    (hone : ∀ u ∈ M.level (n + 1), ∀ v ∈ M.level (n + 1), p (u * v))
    (hG : ∀ u ∈ M.level (n + 1), ∀ v ∈ M.level (n + 1), p (u * M.G n * v))
    (hE : ∀ u ∈ M.level (n + 1), ∀ v ∈ M.level (n + 1), p (u * M.E n * v))
    (hadd : ∀ a b, p a → p b → p (a + b)) (hsmul : ∀ (c : ℂ) a, p a → p (c • a))
    {a : B} (ha : a ∈ M.level (n + 2)) : p a := by
  rw [← M.range_ofPresented] at ha
  obtain ⟨x, rfl⟩ := ha
  have hι : ∀ u, M.ofPresented (n + 2) (BWMAlgebra.ι u) = M.ofPresented (n + 1) u := by
    intro u
    have h : (M.ofPresented (n + 2)).comp
        (BWMAlgebra.incl r (loop r q) ((q : ℂ)⁻¹ - q) (Nat.le_succ (n + 1))) =
        M.ofPresented (n + 1) :=
      BWMAlgebra.algHom_ext
        (fun i => by simp [ofPresented, AlgHom.comp_apply])
        (fun i => by simp [ofPresented, AlgHom.comp_apply])
    exact DFunLike.congr_fun h u
  have hm : ∀ u, M.ofPresented (n + 1) u ∈ M.level (n + 1) := fun u =>
    M.range_ofPresented (n + 1) ▸ ⟨u, rfl⟩
  have hg : M.ofPresented (n + 2) (BWMAlgebra.gLast r (loop r q) ((q : ℂ)⁻¹ - q) n) = M.G n :=
    BWMAlgebra.lift_g (M.relations (n + 2)) (Fin.last n)
  have he : M.ofPresented (n + 2) (BWMAlgebra.eLast r (loop r q) ((q : ℂ)⁻¹ - q) n) = M.E n :=
    BWMAlgebra.lift_e (M.relations (n + 2)) (Fin.last n)
  show p (M.ofPresented (n + 2) x)
  induction x using BWMAlgebra.induction_last with
  | hone u v => rw [map_mul, hι, hι]; exact hone _ (hm u) _ (hm v)
  | hg u v => rw [map_mul, map_mul, hι, hι, hg]; exact hG _ (hm u) _ (hm v)
  | he u v => rw [map_mul, map_mul, hι, hι, he]; exact hE _ (hm u) _ (hm v)
  | hadd x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | hsmul c x hx => rw [map_smul]; exact hsmul _ _ hx

end MarkovModel

end BMW
