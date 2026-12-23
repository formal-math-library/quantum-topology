/-
The stable pure braid group as a union of pure braid groups.
-/
import Canon.Braid.StablePureBraidGroup
import Canon.Lemmas.Braid.PureInclusion
import Canon.Lemmas.Braid.ExponentSum

/-!
# The stable pure braid group as a union

The stable pure braid group `P_∞` for `m` components is the union of the pure braid groups on
`(2k + 1)m` strands: every element comes from one of them, each of them injects, and two pure
braids give the same element exactly when they agree after stabilization. Maps and homomorphisms
out of `P_∞` are the families of maps and homomorphisms out of the groups `P_{(2k+1)m}` that are
compatible with the stabilization maps. For one component, `P_∞` is the group
`Braid.InfinitePureBraidGroup`.
-/

namespace Braid

namespace PureBraidGroup

variable {m : ℕ}

/-- The stabilization map is injective. -/
theorem injective_stabilization (m k : ℕ) : Function.Injective (stabilization m k) :=
  inclLE_injective _

/-- The iterated stabilization over no step is the identity. -/
theorem stabilizationLE_self (m i : ℕ) (x : ↥(PureBraidGroup ((2 * i + 1) * m))) :
    stabilizationLE m (le_refl i) x = x := by
  simp [stabilizationLE]

/-- The iterated stabilization over one more step is followed by one stabilization. -/
theorem stabilizationLE_succ (m : ℕ) {i j : ℕ} (h : i ≤ j) {h' : i ≤ j + 1}
    (x : ↥(PureBraidGroup ((2 * i + 1) * m))) :
    stabilizationLE m h' x = stabilization m j (stabilizationLE m h x) := by
  simp only [stabilizationLE]
  rw [Nat.leRec_succ _ _ h]
  rfl

/-- The iterated stabilization over one step is the stabilization. -/
theorem stabilizationLE_one (m k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    stabilizationLE m (Nat.le_succ k) x = stabilization m k x := by
  rw [stabilizationLE_succ m (le_refl k), stabilizationLE_self]

/-- The iterated stabilizations are injective. -/
theorem injective_stabilizationLE (m : ℕ) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (stabilizationLE m h) := by
  induction j, h using Nat.le_induction with
  | base =>
    intro x y hxy
    rwa [stabilizationLE_self, stabilizationLE_self] at hxy
  | succ n hn ih =>
    intro x y hxy
    rw [stabilizationLE_succ m hn, stabilizationLE_succ m hn] at hxy
    exact ih (injective_stabilization m n hxy)

/-- For one component the stabilization map is the stabilisation used for
`InfinitePureBraidGroup`, up to the identification of the numbers of strands. -/
theorem cast_stabilization_one_eq (k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * 1))) :
    MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 3))
        (stabilization 1 k x) =
      InfinitePureBraidGroup.stabilise k
        (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x) := by
  have h := cast_inclLE (Nat.mul_one (2 * k + 1)) (Nat.mul_one (2 * k + 3))
    (Nat.mul_le_mul_right 1 (by omega)) (Nat.le_add_right (2 * k + 1) 2) x
  exact h.trans (DFunLike.congr_fun (inclLE_add_two _) _)

end PureBraidGroup

namespace StablePureBraidGroup

open PureBraidGroup

variable {m : ℕ}

/-- A pure braid and its iterated stabilizations give the same element of `P_∞`. -/
theorem of_stabilizationLE (m : ℕ) {i j : ℕ} (h : i ≤ j)
    (x : ↥(PureBraidGroup ((2 * i + 1) * m))) :
    of m j (stabilizationLE m h x) = of m i x :=
  (DirectLimit.eq_of_le (F := fun k : ℕ => ↥(PureBraidGroup ((2 * k + 1) * m)))
    (f := fun _ _ h => stabilizationLE m h) ⟨i, x⟩ j h).symm

/-- A pure braid and its stabilization give the same element of `P_∞`. -/
theorem of_stabilization (m k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    of m (k + 1) (stabilization m k x) = of m k x := by
  rw [← stabilizationLE_one, of_stabilizationLE]

/-- Every element of `P_∞` comes from a pure braid on `(2k + 1)m` strands for some `k`. -/
theorem exists_of_eq (x : StablePureBraidGroup m) :
    ∃ (k : ℕ) (y : ↥(PureBraidGroup ((2 * k + 1) * m))), of m k y = x := by
  obtain ⟨k, y, rfl⟩ :=
    DirectLimit.exists_eq_mk (f := fun _ _ h => stabilizationLE m h) x
  exact ⟨k, y, rfl⟩

/-- Any two elements of `P_∞` come from pure braids on the same number of strands. -/
theorem exists_of_eq_of_eq (x y : StablePureBraidGroup m) :
    ∃ (k : ℕ) (a b : ↥(PureBraidGroup ((2 * k + 1) * m))), of m k a = x ∧ of m k b = y := by
  obtain ⟨k, a, b, rfl, rfl⟩ :=
    DirectLimit.exists_eq_mk₂ (f := fun _ _ h => stabilizationLE m h) x y
  exact ⟨k, a, b, rfl, rfl⟩

/-- Each group `P_{(2k+1)m}` injects into `P_∞`. -/
theorem of_injective (m k : ℕ) : Function.Injective (of m k) :=
  DirectLimit.mk_injective (f := fun _ _ h => stabilizationLE m h)
    (fun _ _ h => injective_stabilizationLE m h) k

/-- Two pure braids give the same element of `P_∞` exactly when they become equal after
straight strands have been added to both. -/
theorem of_eq_of_iff {i j : ℕ} (x : ↥(PureBraidGroup ((2 * i + 1) * m)))
    (y : ↥(PureBraidGroup ((2 * j + 1) * m))) :
    of m i x = of m j y ↔
      ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k), stabilizationLE m hi x = stabilizationLE m hj y := by
  constructor
  · intro h
    exact Quotient.eq.mp h
  · rintro ⟨k, hi, hj, h⟩
    rw [← of_stabilizationLE m hi x, ← of_stabilizationLE m hj y, h]

/-- A family of maps on the groups `P_{(2k+1)m}` that is compatible with the stabilization maps
is compatible with the iterated stabilizations. -/
theorem apply_stabilizationLE {T : Sort*} (f : ∀ k : ℕ, ↥(PureBraidGroup ((2 * k + 1) * m)) → T)
    (hf : ∀ k x, f (k + 1) (stabilization m k x) = f k x) {i j : ℕ} (h : i ≤ j)
    (x : ↥(PureBraidGroup ((2 * i + 1) * m))) :
    f j (stabilizationLE m h x) = f i x := by
  induction j, h using Nat.le_induction with
  | base => rw [stabilizationLE_self]
  | succ n hn ih => rw [stabilizationLE_succ m hn, hf, ih]

/-- Maps out of `P_∞` are the families of maps on the groups `P_{(2k+1)m}` that are compatible
with the stabilization maps. -/
theorem existsUnique_map {T : Type*} (f : ∀ k : ℕ, ↥(PureBraidGroup ((2 * k + 1) * m)) → T)
    (hf : ∀ k x, f (k + 1) (stabilization m k x) = f k x) :
    ∃! F : StablePureBraidGroup m → T, ∀ k x, F (of m k x) = f k x := by
  refine ⟨DirectLimit.lift (fun _ _ h => stabilizationLE m h) f
    (fun i j h x => (apply_stabilizationLE f hf h x).symm), fun k x => rfl, fun G hG => ?_⟩
  funext z
  obtain ⟨k, y, rfl⟩ := exists_of_eq z
  rw [hG]
  rfl

/-- Homomorphisms out of `P_∞` are the families of homomorphisms on the groups `P_{(2k+1)m}`
that are compatible with the stabilization maps. -/
theorem existsUnique_monoidHom {G : Type*} [Group G]
    (f : ∀ k : ℕ, ↥(PureBraidGroup ((2 * k + 1) * m)) →* G)
    (hf : ∀ k, (f (k + 1)).comp (stabilization m k) = f k) :
    ∃! F : StablePureBraidGroup m →* G, ∀ k, F.comp (of m k) = f k := by
  have hf' : ∀ k x, f (k + 1) (stabilization m k x) = f k x :=
    fun k x => DFunLike.congr_fun (hf k) x
  obtain ⟨F, hF, -⟩ := existsUnique_map (fun k => ⇑(f k)) hf'
  refine ⟨⟨⟨F, ?_⟩, ?_⟩, fun k => MonoidHom.ext (hF k), fun G' hG' => ?_⟩
  · rw [← map_one (of m 0), hF, map_one]
  · intro x y
    obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_eq_of_eq x y
    show F (of m k a * of m k b) = F (of m k a) * F (of m k b)
    rw [← map_mul, hF, hF, hF, map_mul]
  · ext z
    obtain ⟨k, y, rfl⟩ := exists_of_eq z
    exact (DFunLike.congr_fun (hG' k) y).trans (hF k y).symm

/-- For one component a pure braid and its stabilization give the same element of
`InfinitePureBraidGroup`. -/
theorem infinite_of_cast_stabilization_one (k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * 1))) :
    InfinitePureBraidGroup.of (k + 1)
        (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 3))
          (stabilization 1 k x)) =
      InfinitePureBraidGroup.of k
        (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x) := by
  rw [cast_stabilization_one_eq]
  have h := InfinitePureBraidGroup.of_apply_stabiliseLE (Nat.le_succ k)
    (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x)
  rw [InfinitePureBraidGroup.stabiliseLE_step (le_refl k),
    InfinitePureBraidGroup.stabiliseLE_self] at h
  exact h

/-- For one component the stable pure braid group is the group `InfinitePureBraidGroup`: some
isomorphism takes the element of a pure braid on `(2k + 1) * 1` strands to the element of the same
braid on `2k + 1` strands. -/
theorem exists_mulEquiv_infinitePureBraidGroup :
    ∃ e : StablePureBraidGroup 1 ≃* InfinitePureBraidGroup,
      ∀ (k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * 1))),
        e (of 1 k x) = InfinitePureBraidGroup.of k
          (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x) := by
  obtain ⟨F, hF, -⟩ := existsUnique_monoidHom (m := 1)
    (fun k => (InfinitePureBraidGroup.of k).comp
      (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1))).toMonoidHom)
    (fun k => MonoidHom.ext fun x => infinite_of_cast_stabilization_one k x)
  have hF' : ∀ (k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * 1))),
      F (of 1 k x) = InfinitePureBraidGroup.of k
        (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x) :=
    fun k x => DFunLike.congr_fun (hF k) x
  have hinj : ∀ k, Function.Injective (InfinitePureBraidGroup.of k) := fun k =>
    DirectLimit.mk_injective (f := fun _ _ h => InfinitePureBraidGroup.stabiliseLE h)
      (fun _ _ h => InfinitePureBraidGroup.injective_stabiliseLE h) k
  refine ⟨MulEquiv.ofBijective F ⟨fun a b hab => ?_, fun z => ?_⟩, hF'⟩
  · obtain ⟨k, x, y, rfl, rfl⟩ := exists_of_eq_of_eq a b
    rw [hF', hF'] at hab
    rw [(MulEquiv.cast (M := fun n => ↥(PureBraidGroup n))
      (Nat.mul_one (2 * k + 1))).injective (hinj k hab)]
  · obtain ⟨k, y, rfl⟩ :=
      DirectLimit.exists_eq_mk (f := fun _ _ h => InfinitePureBraidGroup.stabiliseLE h) z
    refine ⟨of 1 k ((MulEquiv.cast (M := fun n => ↥(PureBraidGroup n))
      (Nat.mul_one (2 * k + 1))).symm y), ?_⟩
    rw [hF', MulEquiv.apply_symm_apply]
    rfl

/-- For a positive number of components the stable pure braid group is not commutative: the
pure braids `A 0 2` and `A 1 2` on `3m` strands give two elements that do not commute. -/
theorem exists_mul_ne_mul (hm : 0 < m) : ∃ a b : StablePureBraidGroup m, a * b ≠ b * a := by
  have h3 : 3 ≤ (2 * 1 + 1) * m := by omega
  refine ⟨of m 1 ⟨A ⟨0, by omega⟩ ⟨2, by omega⟩, A_mem _ _⟩,
    of m 1 ⟨A ⟨1, by omega⟩ ⟨2, by omega⟩, A_mem _ _⟩, fun e => ?_⟩
  rw [← map_mul, ← map_mul] at e
  exact A_zero_two_mul_A_one_two_ne h3 (congrArg Subtype.val (of_injective m 1 e))

/-- Without components the stable pure braid group is trivial. -/
theorem subsingleton_zero : Subsingleton (StablePureBraidGroup 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨k, x, y, rfl, rfl⟩ := exists_of_eq_of_eq a b
  have h0 : Subsingleton (BraidGroup ((2 * k + 1) * 0)) :=
    BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
  rw [Subtype.ext (Subsingleton.elim (x : BraidGroup ((2 * k + 1) * 0)) y)]

end StablePureBraidGroup

end Braid
