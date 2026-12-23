/-
Tests of `Group.augmentationGraded`: the product and the unit on classes, the degree zero
part, the classes of the elements `g - 1` in degree one, the cyclic group of order two, the
infinite cyclic group and the trivial group.
-/
import Canon.GroupTheory.AugmentationGradedRing
import Canon.Lemmas.GroupAlgebra.Augmentation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the associated graded ring of the augmentation filtration

All names are in the namespace `Group`; `A_k(G)` is `Group.augmentationGraded.piece G k`.

* `of_mk_mul_of_mk`, `one_eq_of_mk`: in the ring `⨁ k, A_k(G)` the product of the classes of
  `x ∈ JᵃG` and `y ∈ JᵇG` is the class of `xy` in degree `a + b`, and the unit is the class of
  `1` in degree `0`.
* `exists_piece_zero_addEquiv`: the augmentation induces an isomorphism of
  `A_0(G) = ℤG / JG` with `ℤ`.
* `degreeOne_mul`, `degreeOne_pow`: the classes of the elements `g - 1` in `A_1(G) = JG / J²G`
  are additive in `g`.
* `degreeOne_ne_zero_of_hom`: the class of `g - 1` in `A_1(G)` is not zero as soon as some
  homomorphism from `G` to the additive group of a commutative ring does not vanish at `g`.
* `two_nsmul_degreeOne_zmod_two`, `degreeOne_zmod_two_ne_zero`,
  `card_piece_one_zmod_two`: for the cyclic group of order two the class of
  `g - 1`, `g` the generator, is a nonzero element of `A_1` killed by `2`, and `A_1` has exactly
  two elements.
* `nsmul_degreeOne_int_ne_zero`: for the infinite cyclic group the class of `t - 1`, `t` the
  generator, has infinite order in `A_1`.
* `subsingleton_piece_succ`: for the trivial group `A_k = 0` for `k ≥ 1`.
-/

namespace Group

open MonoidAlgebra

noncomputable section

variable {G : Type*} [Group G]

/-- In the associated graded ring the product of the class of `x ∈ JᵃG` and the class of
`y ∈ JᵇG` is the class of `xy` in degree `a + b`. -/
theorem of_mk_mul_of_mk {a b : ℕ} (x : ↥(augmentationPow G a)) (y : ↥(augmentationPow G b)) :
    DirectSum.of (augmentationGraded.piece G) a (Submodule.Quotient.mk x) *
        DirectSum.of (augmentationGraded.piece G) b (Submodule.Quotient.mk y) =
      DirectSum.of (augmentationGraded.piece G) (a + b)
        (Submodule.Quotient.mk ⟨x.1 * y.1, mul_mem_augmentationPow x.2 y.2 le_rfl⟩) :=
  DirectSum.of_mul_of _ _

/-- The unit of the associated graded ring is the class of `1` in degree `0`. -/
theorem one_eq_of_mk (h : (1 : MonoidAlgebra ℤ G) ∈ augmentationPow G 0) :
    (1 : DirectSum ℕ (augmentationGraded.piece G)) =
      DirectSum.of (augmentationGraded.piece G) 0 (Submodule.Quotient.mk ⟨1, h⟩) :=
  rfl

/-- The augmentation `ℤG → ℤ` induces an isomorphism of `A_0(G) = ℤG / JG` with `ℤ`. -/
theorem exists_piece_zero_addEquiv :
    ∃ e : augmentationGraded.piece G 0 ≃+ ℤ, ∀ x : ↥(augmentationPow G 0),
      e (Submodule.Quotient.mk x) = MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) x.1 := by
  let f : ↥(augmentationPow G 0) →+ ℤ :=
    (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom.toAddMonoidHom.comp
      (Submodule.subtype (augmentationPow G 0)).toAddMonoidHom
  have hmem : ∀ x : ↥(augmentationPow G 0),
      x ∈ Submodule.comap (Submodule.subtype (augmentationPow G 0)) (augmentationPow G (0 + 1)) ↔
        f x = 0 := fun x => by
    rw [Submodule.mem_comap, augmentationPow, zero_add, Submodule.pow_one]
    exact mem_augmentationIdeal
  let F : augmentationGraded.piece G 0 →+ ℤ :=
    QuotientAddGroup.lift _ f fun x hx => (hmem x).1 hx
  have hF : ∀ x : ↥(augmentationPow G 0), F (Submodule.Quotient.mk x) = f x := fun _ => rfl
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun q hq => by
    induction q using Submodule.Quotient.induction_on with | H x => ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem x).2 hq)
  have hsurj : Function.Surjective F := fun n => by
    have h1 : (1 : MonoidAlgebra ℤ G) ∈ augmentationPow G 0 := by
      rw [augmentationPow, Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    refine ⟨n • Submodule.Quotient.mk ⟨1, h1⟩, ?_⟩
    rw [map_zsmul, hF]
    change n • MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) 1 = n
    rw [map_one, smul_eq_mul, mul_one]
  exact ⟨AddEquiv.ofBijective F ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- The class in `A_1(G) = JG / J²G` of the element `g - 1` of the augmentation ideal. -/
def degreeOne (g : G) : augmentationGraded.piece G 1 :=
  Submodule.Quotient.mk ⟨single g 1 - 1, by
    rw [augmentationPow, Submodule.pow_one]
    exact single_sub_one_mem_augmentationIdeal g⟩

/-- The classes of the elements `g - 1` are additive: `gh - 1 = (g - 1) + (h - 1)` modulo
`J²G`, the difference being `(g - 1)(h - 1)`. -/
theorem degreeOne_mul (g h : G) : degreeOne (g * h) = degreeOne g + degreeOne h := by
  refine (Submodule.Quotient.eq _).2 ?_
  rw [Submodule.mem_comap]
  have h1 : ∀ a : G, single a (1 : ℤ) - 1 ∈ augmentationPow G 1 := fun a => by
    rw [augmentationPow, Submodule.pow_one]
    exact single_sub_one_mem_augmentationIdeal a
  have h2 : (single (g * h) (1 : ℤ) - 1 : MonoidAlgebra ℤ G) -
      ((single g 1 - 1) + (single h 1 - 1)) = (single g 1 - 1) * (single h 1 - 1) := by
    rw [show (single (g * h) (1 : ℤ) : MonoidAlgebra ℤ G) = single g 1 * single h 1 by
      rw [MonoidAlgebra.single_mul_single, mul_one]]
    noncomm_ring
  change (single (g * h) (1 : ℤ) - 1 : MonoidAlgebra ℤ G) -
      ((single g 1 - 1) + (single h 1 - 1)) ∈ augmentationPow G (1 + 1)
  rw [h2]
  exact mul_mem_augmentationPow (h1 g) (h1 h) le_rfl

/-- The class of `1 - 1` is zero. -/
theorem degreeOne_one : degreeOne (1 : G) = 0 := by
  have h := degreeOne_mul (1 : G) 1
  rw [mul_one] at h
  exact left_eq_add.1 h

/-- The class of `gⁿ - 1` is `n` times the class of `g - 1`. -/
theorem degreeOne_pow (g : G) (n : ℕ) : degreeOne (g ^ n) = n • degreeOne g := by
  induction n with
  | zero => rw [pow_zero, zero_smul, degreeOne_one]
  | succ n ih => rw [pow_succ, degreeOne_mul, ih, succ_nsmul]

/-- The class of `g - 1` in `A_1(G)` is not zero when a homomorphism `χ` from `G` to the
additive group of a commutative ring `R` does not vanish at `g`: the ring homomorphism from
`ℤG` to the dual numbers `R[ε]` sending `h` to `1 + χ(h) ε` kills `J²G` and sends `g - 1` to
`χ(g) ε`. -/
theorem degreeOne_ne_zero_of_hom {R : Type*} [CommRing R] (χ : G →* Multiplicative R) {g : G}
    (hg : χ g ≠ 1) : degreeOne g ≠ 0 := by
  let φ : G →* DualNumber R :=
    { toFun := fun h => 1 + TrivSqZeroExt.inr (Multiplicative.toAdd (χ h))
      map_one' := by rw [map_one, toAdd_one, TrivSqZeroExt.inr_zero, add_zero]
      map_mul' := fun a b => by
        rw [map_mul, toAdd_mul]
        ext <;> simp [add_comm] }
  let ψ : MonoidAlgebra ℤ G →+* DualNumber R := (MonoidAlgebra.lift ℤ (DualNumber R) G φ).toRingHom
  have hψ : ∀ h : G, ψ (single h 1 - 1) = TrivSqZeroExt.inr (Multiplicative.toAdd (χ h)) :=
    fun h => by
      change MonoidAlgebra.lift ℤ (DualNumber R) G φ (single h 1 - 1) = _
      rw [map_sub, MonoidAlgebra.lift_single, one_smul, map_one]
      exact add_sub_cancel_left _ _
  have hJ : augmentationIdealB ℤ G ≤
      RingHom.ker ((TrivSqZeroExt.fstHom R R R).toRingHom.comp ψ) := by
    rw [augmentationIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨h, rfl⟩
    change TrivSqZeroExt.fst (ψ (single h 1 - 1)) = 0
    rw [hψ, TrivSqZeroExt.fst_inr]
  have hJ2 : augmentationPow G (1 + 1) ≤ RingHom.ker ψ := by
    rw [augmentationPow, Ideal.IsTwoSided.pow_add, Submodule.pow_one, Ideal.mul_le]
    intro a ha b hb
    have ha' : TrivSqZeroExt.fst (ψ a) = 0 := hJ ha
    have hb' : TrivSqZeroExt.fst (ψ b) = 0 := hJ hb
    change ψ (a * b) = 0
    rw [map_mul]
    ext <;> simp [ha', hb']
  intro h0
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [Submodule.mem_comap] at hmem
  have hz : ψ (single g 1 - 1) = 0 := hJ2 hmem
  rw [hψ] at hz
  exact hg (TrivSqZeroExt.inr_injective hz)

/-- For the cyclic group of order two, twice the class of `g - 1` vanishes in `A_1`, `g` being
the generator: `2 (g - 1) = -(g - 1)²`. -/
theorem two_nsmul_degreeOne_zmod_two :
    2 • degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
  rw [← degreeOne_pow, show Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 by decide, degreeOne_one]

/-- For the cyclic group of order two the class of `g - 1` in `A_1` is not zero, `g` being the
generator: `A_1` is the group itself. -/
theorem degreeOne_zmod_two_ne_zero : degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 :=
  degreeOne_ne_zero_of_hom (MonoidHom.id (Multiplicative (ZMod 2))) (by decide)

/-- For the cyclic group of order two the group `A_1 = JG / J²G` has exactly two elements, the
classes of `0` and of `g - 1`: the augmentation ideal consists of the integer multiples of
`g - 1`, and `2 (g - 1)` lies in `J²G`. -/
theorem card_piece_one_zmod_two :
    Nat.card (augmentationGraded.piece (Multiplicative (ZMod 2)) 1) = 2 := by
  have hall : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have hspan : ∀ y ∈ Submodule.span ℤ (Set.range fun a : Multiplicative (ZMod 2) =>
      (single a (1 : ℤ) - 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2)))),
      ∃ n : ℤ, y = n • (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ) - 1) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rcases hall a with rfl | rfl
      · refine ⟨0, ?_⟩
        change (single 1 (1 : ℤ) - 1 : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) = _
        rw [zero_smul, ← MonoidAlgebra.one_def, sub_self]
      · exact ⟨1, (one_smul _ _).symm⟩
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨n, rfl⟩ := hy
      obtain ⟨m, rfl⟩ := hz
      exact ⟨n + m, (add_smul _ _ _).symm⟩
    | smul c y _ hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨c * n, (mul_smul _ _ _).symm⟩
  have h2 : (2 : ℤ) • degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact two_nsmul_degreeOne_zmod_two
  rw [Nat.card_eq_two_iff]
  refine ⟨0, degreeOne (Multiplicative.ofAdd (1 : ZMod 2)), degreeOne_zmod_two_ne_zero.symm,
    Set.eq_univ_of_forall fun q => ?_⟩
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  have hx : x.1 ∈ augmentationIdealB ℤ (Multiplicative (ZMod 2)) := by
    have hx' : x.1 ∈ augmentationIdealB ℤ (Multiplicative (ZMod 2)) ^ 1 := x.2
    rwa [Submodule.pow_one] at hx'
  obtain ⟨n, hn⟩ := hspan x.1 (by
    rw [← augmentationIdeal_restrictScalars_eq_span]
    exact hx)
  have hmk : (Submodule.Quotient.mk x : augmentationGraded.piece (Multiplicative (ZMod 2)) 1) =
      n • degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) := by
    rw [degreeOne, ← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext hn)
  have hmod : n • degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) =
      (n % 2) • degreeOne (Multiplicative.ofAdd (1 : ZMod 2)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
    rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  rw [hmk, hmod, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact Or.inl (by rw [h, zero_smul])
  · exact Or.inr (by rw [h, one_smul])

/-- For the infinite cyclic group the class of `t - 1` has infinite order in `A_1`, `t` being
the generator. -/
theorem nsmul_degreeOne_int_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n • degreeOne (Multiplicative.ofAdd (1 : ℤ)) ≠ 0 := by
  rw [← degreeOne_pow]
  refine degreeOne_ne_zero_of_hom (MonoidHom.id (Multiplicative ℤ)) ?_
  rw [MonoidHom.id_apply, ← ofAdd_nsmul, nsmul_one]
  exact fun h => hn (Nat.cast_eq_zero.1 (Multiplicative.ofAdd.injective h))

/-- For the trivial group the augmentation ideal is zero, so `A_k = 0` for `k ≥ 1`. -/
theorem subsingleton_piece_succ [Subsingleton G] (k : ℕ) :
    Subsingleton (augmentationGraded.piece G (k + 1)) := by
  have hbot : augmentationPow G (k + 1) = ⊥ := by
    refine le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.le_add_left 1 k)).trans ?_)
    rw [Submodule.pow_one]
    exact le_of_eq (augmentationIdeal_eq_bot_iff.2 inferInstance)
  have hzero : ∀ x : ↥(augmentationPow G (k + 1)), x = 0 := fun x =>
    Subtype.ext ((Submodule.mem_bot _).1 (by rw [← hbot]; exact x.2))
  have hsub : Subsingleton ↥(augmentationPow G (k + 1)) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

end

end Group
