import Canon.GroupTheory.Congruence.Filtration
import Canon.GroupTheory.DimensionSeries
import Canon.GroupTheory.Nilpotent.Filtration
import Canon.Lemmas.FurtherTheory.FreeGroupGraded
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

open scoped commutatorElement

namespace CongruenceFiltrationSanity

/-- The integer Heisenberg group. -/
@[ext] structure Heis where
  /-- first coordinate -/
  a : ℤ
  /-- second coordinate -/
  b : ℤ
  /-- central coordinate -/
  c : ℤ

/-- The Heisenberg product `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`. -/
def Heis.mul (x y : Heis) : Heis := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

/-- The inverse in the Heisenberg group. -/
def Heis.inv (x : Heis) : Heis := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

instance : Group Heis where
  mul := Heis.mul
  one := ⟨0, 0, 0⟩
  inv := Heis.inv
  mul_assoc x y z := by
    change Heis.mul (Heis.mul x y) z = Heis.mul x (Heis.mul y z)
    ext <;> simp only [Heis.mul] <;> ring
  one_mul x := by
    change Heis.mul ⟨0, 0, 0⟩ x = x
    ext <;> simp only [Heis.mul] <;> ring
  mul_one x := by
    change Heis.mul x ⟨0, 0, 0⟩ = x
    ext <;> simp only [Heis.mul] <;> ring
  inv_mul_cancel x := by
    change Heis.mul (Heis.inv x) x = ⟨0, 0, 0⟩
    ext <;> simp only [Heis.mul, Heis.inv] <;> ring

/-- The generators. -/
def e₁ : Heis := ⟨1, 0, 0⟩
/-- The generators. -/
def e₂ : Heis := ⟨0, 1, 0⟩
/-- The central generator. -/
def e₃ : Heis := ⟨0, 0, 1⟩

/-- The abelianisation `(a,b,c) ↦ (a,b)`. -/
def heisAb : Heis →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The lower central series of `H` as congruences. -/
def heisRel (k : ℕ) : Con Heis :=
  if k ≤ 1 then ⊤ else if k = 2 then Con.ker heisAb else Con.ker (MonoidHom.id Heis)

/-- The lower central series of `H` as a `CongruenceFiltration`: a non-degenerate instance over a
group, with `C̄_1 = H/[H,H] ≅ ℤ²`, `C̄_2 = [H,H] ≅ ℤ` and `[e₁, e₂] = e₃` (checked below). -/
noncomputable def heisFiltration : CongruenceFiltration Heis where
  rel := heisRel
  rel_zero := if_pos (Nat.zero_le 1)
  rel_antitone := antitone_nat_of_succ_le fun k => by
    unfold heisRel
    split_ifs <;> first | exact le_rfl | exact le_top | omega |
      exact fun x y h => (Con.ker_rel _).2 (congrArg heisAb ((Con.ker_rel _).1 h))
  isUnit _ x := Group.isUnit x
  rel_mul_comm i j x y hx hy := by
    have hcomm : ∀ u v : Heis, heisRel 2 u 1 → u * v = v * u := by
      intro u v hu
      rw [heisRel, if_neg (by omega), if_pos rfl, Con.ker_rel, map_one] at hu
      have ha : u.a = 0 := congrArg (fun p => (Multiplicative.toAdd p).1) hu
      have hb : u.b = 0 := congrArg (fun p => (Multiplicative.toAdd p).2) hu
      change Heis.mul u v = Heis.mul v u
      ext <;> simp only [Heis.mul, ha, hb] <;> ring
    have hto2 : ∀ (l : ℕ) (u : Heis), 2 ≤ l → heisRel l u 1 → heisRel 2 u 1 := by
      intro l u hl hu
      rw [heisRel, if_neg (by omega)] at hu
      split_ifs at hu with hl2
      · subst hl2; exact hu
      · rw [Con.ker_rel, MonoidHom.id_apply] at hu
        rw [hu]; exact (heisRel 2).refl 1
    change heisRel (i + j + 2) (x * y) (y * x)
    rcases Nat.eq_zero_or_pos (i + j) with hij | hij
    · rw [heisRel, if_neg (by omega), if_pos (by omega), Con.ker_rel, map_mul, map_mul, mul_comm]
    · rw [heisRel, if_neg (by omega), if_neg (by omega), Con.ker_rel, MonoidHom.id_apply,
        MonoidHom.id_apply]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · exact (hcomm y x (hto2 (j + 1) y (by omega) hy)).symm
      · exact hcomm x y (hto2 (i + 1) x (by omega) hx)

/-- Every element of `H` is `A_1`-equivalent to `1`. -/
theorem heis_rel_one (g : Heis) : heisFiltration.rel ((1 : ℕ+) : ℕ) g 1 := by
  change heisRel 1 g 1
  rw [heisRel, if_pos le_rfl]
  trivial

/-- `A_1` is total, so `C̄_1 = C_1/A_2` is the whole group `H/[H,H]`. -/
theorem heis_gradedPiece_one_eq_top : heisFiltration.gradedPiece 1 = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨g, rfl⟩ := CongruenceFiltration.Aux.unitsMk_surjective heisFiltration 1 a
  exact ⟨g, rfl, heis_rel_one g⟩

/-- The class of `e₃` lies in `C̄_2 = C_2/A_3`. -/
theorem heis_e₃_mem_gradedPiece_two :
    heisFiltration.unitsMk 2 e₃ ∈ heisFiltration.gradedPiece 2 := by
  refine ⟨e₃, rfl, ?_⟩
  change heisRel 2 e₃ 1
  rw [heisRel, if_neg (by omega), if_pos rfl, Con.ker_rel]
  rfl

/-- `C̄_2 = C_2/A_3` is nontrivial: the class of the central generator `e₃` is a nonzero element. -/
theorem heis_exists_ne_one_mem_gradedPiece_two :
    ∃ a ∈ heisFiltration.gradedPiece 2, a ≠ 1 := by
  refine ⟨heisFiltration.unitsMk 2 e₃, heis_e₃_mem_gradedPiece_two, ?_⟩
  intro h
  rw [← map_one (heisFiltration.unitsMk 2), CongruenceFiltration.Aux.unitsMk_eq_iff] at h
  change heisRel 3 e₃ 1 at h
  rw [heisRel, if_neg (by omega), if_neg (by omega), Con.ker_rel, MonoidHom.id_apply,
    MonoidHom.id_apply] at h
  exact one_ne_zero (congrArg Heis.c h : (1 : ℤ) = 0)

/-- `⁅e₁, e₂⁆ = e₃` in `H`. -/
theorem heis_commutatorElement_e₁_e₂ : ⁅e₁, e₂⁆ = e₃ := by
  rw [commutatorElement_def]
  change Heis.mul (Heis.mul (Heis.mul e₁ e₂) (Heis.inv e₁)) (Heis.inv e₂) = e₃
  ext <;> simp only [Heis.mul, Heis.inv, e₁, e₂, e₃] <;> ring

/-- `⁅e₁⁻¹, e₂⁆ = e₃⁻¹` in `H`. -/
theorem heis_commutatorElement_inv_e₁_e₂ : ⁅e₁⁻¹, e₂⁆ = e₃⁻¹ := by
  rw [commutatorElement_def]
  change Heis.mul (Heis.mul (Heis.mul (Heis.inv e₁) e₂) (Heis.inv (Heis.inv e₁))) (Heis.inv e₂) =
    Heis.inv e₃
  ext <;> simp only [Heis.mul, Heis.inv, e₁, e₂, e₃] <;> ring

/-- The bracket of the classes of `e₁` and `e₂` in `C̄_1` is the class of `e₃` in `C̄_2` (not of
`e₃⁻¹`), whatever representatives are chosen. -/
theorem heis_gradedBracket_e₁_e₂ (a b : heisFiltration.gradedPiece 1)
    (ha : (a : (heisFiltration.rel (((1 : ℕ+) : ℕ) + 1)).Quotientˣ) = heisFiltration.unitsMk 1 e₁)
    (hb : (b : (heisFiltration.rel (((1 : ℕ+) : ℕ) + 1)).Quotientˣ) = heisFiltration.unitsMk 1 e₂) :
    ((heisFiltration.gradedBracket a b : heisFiltration.gradedPiece (1 + 1)) :
      (heisFiltration.rel (((1 + 1 : ℕ+) : ℕ) + 1)).Quotientˣ) =
      heisFiltration.unitsMk (1 + 1) e₃ := by
  rw [CongruenceFiltration.Aux.coe_gradedBracket a b ha.symm (heis_rel_one e₁) hb.symm,
    ← map_commutatorElement, heis_commutatorElement_e₁_e₂]

/-- Over the group `H`, inverses: the bracket of the classes of `e₁⁻¹` and `e₂` in `C̄_1` is the
class of `e₃⁻¹` in `C̄_2`, whatever representatives are chosen. -/
theorem heis_gradedBracket_inv_e₁_e₂ (a b : heisFiltration.gradedPiece 1)
    (ha : (a : (heisFiltration.rel (((1 : ℕ+) : ℕ) + 1)).Quotientˣ) =
      heisFiltration.unitsMk 1 e₁⁻¹)
    (hb : (b : (heisFiltration.rel (((1 : ℕ+) : ℕ) + 1)).Quotientˣ) = heisFiltration.unitsMk 1 e₂) :
    ((heisFiltration.gradedBracket a b : heisFiltration.gradedPiece (1 + 1)) :
      (heisFiltration.rel (((1 + 1 : ℕ+) : ℕ) + 1)).Quotientˣ) =
      heisFiltration.unitsMk (1 + 1) e₃⁻¹ := by
  rw [CongruenceFiltration.Aux.coe_gradedBracket a b ha.symm (heis_rel_one e₁⁻¹) hb.symm,
    ← map_commutatorElement, heis_commutatorElement_inv_e₁_e₂]

/-- Over a group the units of the quotient add no second inverse: the inverse of the unit
`unitsMk n g` is, in `H / A_{n+1}`, the inverse of Mathlib's `Con.group`. -/
theorem heis_val_inv_unitsMk (n : ℕ+) (g : Heis) :
    (((heisFiltration.unitsMk n g)⁻¹ : (heisFiltration.rel ((n : ℕ) + 1)).Quotientˣ) :
      (heisFiltration.rel ((n : ℕ) + 1)).Quotient) =
      ((g : (heisFiltration.rel ((n : ℕ) + 1)).Quotient))⁻¹ :=
  Units.val_inv_eq_inv_val _

/-- The class of `g` as an element of the degree-`1` summand of `C̄`. -/
noncomputable def heisOf (g : Heis) : heisFiltration.AssociatedGraded :=
  DirectSum.of (fun n => Additive (heisFiltration.gradedPiece n)) 1
    (Additive.ofMul ⟨heisFiltration.unitsMk 1 g, heis_gradedPiece_one_eq_top ▸ Subgroup.mem_top _⟩)

/-- The degree-`1` summand of `C̄ = ⊕_{k ≥ 1} C̄_k` is `C̄_1`, and the class of `e₁` is a nonzero
element of `C̄` placed there. -/
theorem heis_of_e₁_ne_zero : heisOf e₁ ≠ (0 : heisFiltration.AssociatedGraded) := by
  intro h
  have h0 := congrArg (fun g : heisFiltration.AssociatedGraded => g 1) h
  simp only [heisOf, DirectSum.of_eq_same, DirectSum.zero_apply, ofMul_eq_zero] at h0
  have h1 := congrArg Subtype.val h0
  rw [OneMemClass.coe_one, ← map_one (heisFiltration.unitsMk 1),
    CongruenceFiltration.Aux.unitsMk_eq_iff] at h1
  change heisRel 2 e₁ 1 at h1
  rw [heisRel, if_neg (by omega), if_pos rfl, Con.ker_rel, map_one] at h1
  exact one_ne_zero (congrArg (fun p => (Multiplicative.toAdd p).1) h1 : (1 : ℤ) = 0)

/-- In the Lie ring `C̄`, `⁅e₁, e₂⁆ = e₃` in degree `2 = 1 + 1`: the bracket on the direct sum
extends the commutator bracket of the homogeneous pieces. -/
theorem heis_lie_of_e₁_of_e₂ :
    ⁅heisOf e₁, heisOf e₂⁆ = DirectSum.of (fun n => Additive (heisFiltration.gradedPiece n)) 2
      (Additive.ofMul ⟨heisFiltration.unitsMk 2 e₃, heis_e₃_mem_gradedPiece_two⟩) := by
  change heisFiltration.bracketHom (heisOf e₁) (heisOf e₂) = _
  rw [heisOf, heisOf, CongruenceFiltration.Aux.bracketHom_of_of]
  congr 2
  apply Subtype.ext
  exact heis_gradedBracket_e₁_e₂ _ _ rfl rfl

/-- Antisymmetry on a pair: `⁅e₂, e₁⁆ = -e₃` in `C̄` (so the bracket is not symmetric). -/
theorem heis_lie_of_e₂_of_e₁ :
    ⁅heisOf e₂, heisOf e₁⁆ = -DirectSum.of (fun n => Additive (heisFiltration.gradedPiece n)) 2
      (Additive.ofMul ⟨heisFiltration.unitsMk 2 e₃, heis_e₃_mem_gradedPiece_two⟩) := by
  rw [← lie_skew, heis_lie_of_e₁_of_e₂]

/-- Depth is a genuine condition: the central generator's class in `H / A_3` has depth `2`
(rules out the value ⸤always False⸥), while the class of `e₁` in `H / A_2` has no representative
`A_2`-equivalent to `1`, so it does not have depth `2` (rules out the value ⸤always True⸥). -/
theorem heis_deep_e₃_two_not_deep_e₁_two :
    CongruenceFiltration.Aux.Deep heisFiltration 2 2 (heisFiltration.unitsMk 2 e₃) ∧
      ¬ CongruenceFiltration.Aux.Deep heisFiltration 1 2 (heisFiltration.unitsMk 1 e₁) := by
  refine ⟨⟨e₃, rfl, ?_⟩, ?_⟩
  · change heisRel 2 e₃ 1
    rw [heisRel, if_neg (by omega), if_pos rfl, Con.ker_rel]
    rfl
  · rintro ⟨x, hx, hx1⟩
    have h1 : heisRel 2 x e₁ := CongruenceFiltration.Aux.unitsMk_eq_iff.1 hx
    have h2 : heisRel 2 x 1 := hx1
    rw [heisRel, if_neg (by omega), if_pos rfl, Con.ker_rel] at h1 h2
    rw [map_one] at h2
    have h := h1.symm.trans h2
    exact one_ne_zero (congrArg (fun p => (Multiplicative.toAdd p).1) h : (1 : ℤ) = 0)

/-- The first relation need not be total: on the group of order two equality in every degree
`k ≥ 1`, that is the trivial subgroup from `G₁` on, is a congruence filtration. -/
theorem exists_proper_first_term :
    ∃ T : CongruenceFiltration (Multiplicative (ZMod 2)), ∀ k, 1 ≤ k → T.rel k = ⊥ := by
  let R : ℕ → Con (Multiplicative (ZMod 2)) := fun k => if k = 0 then ⊤ else ⊥
  exact ⟨⟨R, if_pos rfl,
    antitone_nat_of_succ_le fun k => le_of_eq_of_le (if_neg k.succ_ne_zero) bot_le,
    fun _ x => Group.isUnit x,
    fun i j x y _ _ => by rw [mul_comm]; exact (R (i + j + 2)).refl _⟩,
    fun k hk => if_neg (by omega)⟩

/-- No filtration of the Heisenberg group has everything in degree `1` and only the unit in every
degree above: `e₁` and `e₂` would have to commute. -/
theorem no_heis_jump :
    ¬ ∃ T : CongruenceFiltration Heis, T.rel 1 = ⊤ ∧ ∀ k, 2 ≤ k → T.rel k = ⊥ := by
  rintro ⟨T, h₁, h₂⟩
  have h := T.rel_mul_comm 0 0 e₁ e₂ (by rw [h₁]; trivial) (by rw [h₁]; trivial)
  rw [h₂ 2 le_rfl] at h
  have hc : (e₁ * e₂).c = (e₂ * e₁).c := congrArg Heis.c h
  change (Heis.mul e₁ e₂).c = (Heis.mul e₂ e₁).c at hc
  simp [Heis.mul, e₁, e₂] at hc

/-- The monoid of natural numbers with equality in every degree above `1` is no congruence
filtration: it is cancellative, but no group. -/
theorem no_nat_trivial :
    ¬ ∃ T : CongruenceFiltration (Multiplicative ℕ), ∀ k, 2 ≤ k → T.rel k = ⊥ := by
  rintro ⟨T, h⟩
  obtain ⟨u, hu⟩ := T.isUnit 1 ((T.rel 2).mk' (Multiplicative.ofAdd 1))
  obtain ⟨v, hv⟩ := (T.rel 2).mk'_surjective (u⁻¹ : (T.rel 2).Quotientˣ)
  have e : T.rel 2 (Multiplicative.ofAdd 1 * v) 1 := (Con.eq _).1
    (show (T.rel 2).mk' (Multiplicative.ofAdd 1 * v) = (T.rel 2).mk' 1 by
      rw [map_mul, hv, ← hu, Units.mul_inv, map_one])
  rw [h 2 le_rfl] at e
  have e' : (1 : ℕ) + Multiplicative.toAdd v = 0 := congrArg Multiplicative.toAdd e
  omega

/-- The relations get finer: equality in degree `2` forces equality in degree `3`. -/
theorem no_increasing :
    ¬ ∃ T : CongruenceFiltration (Multiplicative (ZMod 2)), T.rel 2 = ⊥ ∧ T.rel 3 = ⊤ := by
  rintro ⟨T, h₁, h₂⟩
  have h := T.rel_antitone (show 2 ≤ 3 by omega)
    (show T.rel 3 (Multiplicative.ofAdd 1) 1 by rw [h₂]; trivial)
  rw [h₁] at h
  exact absurd (congrArg Multiplicative.toAdd h : (1 : ZMod 2) = 0) (by decide)

/-- Reduction modulo `2` of the natural numbers. -/
def parity : Multiplicative ℕ →* Multiplicative (ZMod 2) :=
  (Nat.castAddMonoidHom (ZMod 2)).toMultiplicative

/-- The class of `k` modulo `2` in every degree from `2` on, and everything below. -/
def parityRel (k : ℕ) : Con (Multiplicative ℕ) :=
  if k ≤ 1 then ⊤ else Con.ker parity

/-- A monoid that is no group: on `ℕ`, everything in degree `1` and parity above. -/
noncomputable def parityFiltration : CongruenceFiltration (Multiplicative ℕ) where
  rel := parityRel
  rel_zero := if_pos (Nat.zero_le 1)
  rel_antitone := antitone_nat_of_succ_le fun k => by
    unfold parityRel
    split_ifs <;> first | exact le_rfl | exact le_top | omega
  isUnit k x := by
    induction x using Con.induction_on with
    | _ g =>
      have h : parityRel (k + 1) (g * g) 1 := by
        unfold parityRel
        split_ifs
        · trivial
        · rw [Con.ker_rel, map_mul, map_one]
          exact congrArg Multiplicative.ofAdd
            ((by decide : ∀ a : ZMod 2, a + a = 0) (parity g).toAdd)
      exact isUnit_iff_exists.2 ⟨(parityRel (k + 1)).mk' g, (Con.eq _).2 h, (Con.eq _).2 h⟩
  rel_mul_comm _ _ x y _ _ := by rw [mul_comm]; exact (parityRel _).refl _

/-- The degree `1` piece of `parityFiltration` is not trivial: the class of `1` is not `0`. -/
theorem parity_gradedPiece_one_nontrivial :
    ∃ a ∈ parityFiltration.gradedPiece 1, a ≠ 1 := by
  refine ⟨parityFiltration.unitsMk 1 (Multiplicative.ofAdd 1), ⟨_, rfl, ?_⟩, ?_⟩
  · change parityRel 1 _ _
    rw [parityRel, if_pos le_rfl]
    trivial
  intro h
  rw [← map_one (parityFiltration.unitsMk 1), CongruenceFiltration.Aux.unitsMk_eq_iff] at h
  change parityRel 2 _ _ at h
  rw [parityRel, if_neg (by omega), Con.ker_rel] at h
  exact absurd h (by decide)

/-- The natural numbers, which are no group, have a congruence filtration in which `1` and `0`
differ in degree `2`. -/
theorem exists_parity_filtration :
    ∃ T : CongruenceFiltration (Multiplicative ℕ), ¬ T.rel 2 (Multiplicative.ofAdd 1) 1 := by
  refine ⟨parityFiltration, fun h => ?_⟩
  change parityRel 2 _ _ at h
  rw [parityRel, if_neg (by omega), Con.ker_rel] at h
  exact absurd h (by decide)

/-- For a group the classes of the unit are descending normal subgroups with
`[N i, N j] ≤ N (i + j)`, and every such series is the one of a filtration. -/
theorem nSeries_iff {G : Type*} [Group G] (N : ℕ → Subgroup G) [hN : ∀ k, (N k).Normal] :
    (∃ T : CongruenceFiltration G, ∀ k, 1 ≤ k → T.rel k = QuotientGroup.con (N k)) ↔
      (∀ k, 1 ≤ k → N (k + 1) ≤ N k) ∧
        ∀ i j, 1 ≤ i → 1 ≤ j → ⁅N i, N j⁆ ≤ N (i + j) := by
  have hmem : ∀ k (x : G), QuotientGroup.con (N k) x 1 ↔ x ∈ N k := fun k x => by
    show QuotientGroup.leftRel (N k) x 1 ↔ _
    rw [QuotientGroup.leftRel_apply, mul_one, Subgroup.inv_mem_iff]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun k hk x hx => (hmem k x).1 ?_,
      fun i j hi hj => Subgroup.commutator_le.2 fun x hx y hy => (hmem _ _).1 ?_⟩
    · rw [← hT k hk]
      refine T.rel_antitone (Nat.le_succ k) ?_
      rw [hT _ (by omega)]
      exact (hmem _ _).2 hx
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h := T.rel_mul_comm i j x y
        (by rw [hT _ (by omega), hmem, add_comm]; exact hx)
        (by rw [hT _ (by omega), hmem, add_comm]; exact hy)
      rw [hT _ (by omega)] at h
      have e : 1 + i + (1 + j) = i + j + 2 := by omega
      rw [e]
      have := (QuotientGroup.con (N (i + j + 2))).mul h
        ((QuotientGroup.con (N (i + j + 2))).refl (x⁻¹ * y⁻¹))
      simpa [commutatorElement_def, mul_assoc] using this
  · rintro ⟨hle, hcomm⟩
    let R : ℕ → Con G := fun k => if k = 0 then ⊤ else QuotientGroup.con (N k)
    have hR : ∀ k, 1 ≤ k → R k = QuotientGroup.con (N k) := fun k hk => if_neg (by omega)
    refine ⟨⟨R, if_pos rfl, antitone_nat_of_succ_le fun k => ?_, fun k x => ?_,
      fun i j x y hx hy => ?_⟩, hR⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_top
      · rw [hR _ hk, hR _ (by omega)]
        intro x y h
        exact QuotientGroup.leftRel_apply.2 (hle k hk (QuotientGroup.leftRel_apply.1 h))
    · induction x using Con.induction_on with
      | _ g => exact (Group.isUnit g).map (Con.mk' _)
    · rw [hR _ (by omega), hmem] at hx hy
      rw [hR _ (by omega)]
      refine QuotientGroup.leftRel_apply.2 ?_
      have h := hcomm (j + 1) (i + 1) (by omega) (by omega)
        (Subgroup.commutator_mem_commutator ((N _).inv_mem hy) ((N _).inv_mem hx))
      rw [show i + j + 2 = j + 1 + (i + 1) by omega]
      simpa [commutatorElement_def, mul_assoc] using h

/-- The lower central series of the Heisenberg group is a filtration with everything in degree `1`
in which `e₃` is not the unit in degree `3`. -/
theorem exists_heis_filtration :
    ∃ T : CongruenceFiltration Heis, T.rel 1 = ⊤ ∧ ¬ T.rel 3 e₃ 1 := by
  refine ⟨heisFiltration, show heisRel 1 = ⊤ from if_pos le_rfl, fun h => ?_⟩
  change heisRel 3 e₃ 1 at h
  rw [heisRel, if_neg (by omega), if_neg (by omega), Con.ker_rel, MonoidHom.id_apply,
    MonoidHom.id_apply] at h
  exact one_ne_zero (congrArg Heis.c h : (1 : ℤ) = 0)

/-- The filtration has no data beyond the congruences in the degrees of the source, `k ≥ 1`. -/
theorem eq_of_rel_eq_of_pos {M : Type*} [Monoid M] {T T' : CongruenceFiltration M}
    (h : ∀ k, 1 ≤ k → T.rel k = T'.rel k) : T = T' := by
  have e : T.rel = T'.rel := funext fun k => by
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [T.rel_zero, T'.rel_zero]
    · exact h k hk
  cases T; cases T'; cases e; rfl

/-! ### Groups -/

/-- On a group a congruence filtration whose first relation is total is the same as an N-series, the
terms of the series being the classes of `1`. -/
theorem exists_equiv_nSeries (G : Type*) [Group G] :
    ∃ e : {T : CongruenceFiltration G // T.rel 1 = ⊤} ≃ NSeries G,
      ∀ T k x, x ∈ (e T).series k ↔ T.1.rel k x 1 := by
  -- a congruence of a group is known from the class of `1`
  have rel_iff : ∀ (R : Con G) (x y : G), R x y ↔ R (x⁻¹ * y) 1 := fun R x y =>
    ⟨fun h => by simpa using R.symm (R.mul (R.refl x⁻¹) h),
      fun h => by simpa using R.symm (R.mul (R.refl x) h)⟩
  have ext₁ : ∀ T T' : CongruenceFiltration G, (∀ k x, T.rel k x 1 ↔ T'.rel k x 1) → T = T' := by
    rintro ⟨R, _, _, _, _⟩ ⟨R', _, _, _, _⟩ h
    obtain rfl : R = R' := funext fun k => Con.ext fun {x y} => by
      rw [rel_iff, rel_iff (R' k)]
      exact h k _
    rfl
  have ext₂ : ∀ N N' : NSeries G, (∀ k x, x ∈ N.series k ↔ x ∈ N'.series k) → N = N' := by
    rintro ⟨S, _, _, _⟩ ⟨S', _, _, _⟩ h
    obtain rfl : S = S' := funext fun k => Subgroup.ext (h k)
    rfl
  have comm_iff : ∀ (R : Con G) (x y : G), R (x * y) (y * x) ↔ R ⁅x, y⁆ 1 := fun R x y =>
    ⟨fun h => by simpa [commutatorElement_def, mul_assoc] using R.mul h (R.refl (x⁻¹ * y⁻¹)),
      fun h => by simpa [commutatorElement_def, mul_assoc] using R.mul h (R.refl (y * x))⟩
  have central : ∀ (R : Con G) (x y : G), R y 1 → R (x * y) (y * x) := fun R x y h => by
    have h₁ := R.mul (R.refl x) h
    have h₂ := R.mul h (R.refl x)
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    exact R.trans h₁ (R.symm h₂)
  have normal : ∀ (N : NSeries G) (k), (N.series k).Normal := fun N k => ⟨fun x hx g => by
    have h := N.commutator_le 0 k (Subgroup.commutator_mem_commutator
      (N.antitone zero_le_one (N.one_eq_top ▸ Subgroup.mem_top g) : g ∈ N.series 0) hx)
    rw [zero_add, commutatorElement_def] at h
    simpa using mul_mem h hx⟩
  have mem_iff : ∀ (N : Subgroup G) [N.Normal] (x : G), QuotientGroup.con N x 1 ↔ x ∈ N :=
    fun N _ x => by
      show QuotientGroup.leftRel N x 1 ↔ _
      rw [QuotientGroup.leftRel_apply, mul_one, Subgroup.inv_mem_iff]
  refine ⟨{
    toFun := fun ⟨T, h₁⟩ => {
      series := fun k =>
        { carrier := {x | T.rel k x 1}
          one_mem' := (T.rel k).refl 1
          mul_mem' := fun hx hy => by simpa using (T.rel k).mul hx hy
          inv_mem' := fun hx => by simpa using (T.rel k).inv hx }
      one_eq_top := eq_top_iff.2 fun x _ => show T.rel 1 x 1 by rw [h₁]; trivial
      antitone := fun i j hij x hx => T.rel_antitone hij hx
      commutator_le := fun p q => Subgroup.commutator_le.2 fun x hx y hy => by
        have hx' : T.rel p x 1 := hx
        have hy' : T.rel q y 1 := hy
        show T.rel (p + q) ⁅x, y⁆ 1
        rw [← comm_iff]
        obtain _ | p := p
        · rw [zero_add]
          exact central _ x y hy'
        obtain _ | q := q
        · rw [add_zero]
          exact (T.rel (p + 1)).symm (central _ y x hx')
        · rw [show p + 1 + (q + 1) = p + q + 2 by omega]
          exact T.rel_mul_comm p q x y hx' hy' }
    invFun := fun N => ⟨{
      rel := fun k => haveI := normal N k; QuotientGroup.con (N.series k)
      rel_zero := eq_top_iff.2 fun x y _ => (rel_iff _ x y).2 ((@mem_iff _ (normal N 0) _).2
        (N.antitone zero_le_one (N.one_eq_top ▸ Subgroup.mem_top _)))
      rel_antitone := fun i j hij x y h => (rel_iff _ x y).2 ((@mem_iff _ (normal N i) _).2
        (N.antitone hij ((@mem_iff _ (normal N j) _).1 ((rel_iff _ x y).1 h))))
      isUnit := fun k x => Group.isUnit x
      rel_mul_comm := fun i j x y hx hy => by
        have := normal N
        rw [comm_iff, mem_iff, show i + j + 2 = i + 1 + (j + 1) by omega]
        exact N.commutator_le _ _ (Subgroup.commutator_mem_commutator ((mem_iff _ _).1 hx)
          ((mem_iff _ _).1 hy)) },
      eq_top_iff.2 fun x y _ => (rel_iff _ x y).2 ((@mem_iff _ (normal N 1) _).2
        (N.one_eq_top ▸ Subgroup.mem_top _))⟩
    left_inv := fun T => Subtype.ext (ext₁ _ _ fun k x => @mem_iff _ (normal _ k) x)
    right_inv := fun N => ext₂ _ _ fun k x => @mem_iff _ (normal N k) x }, fun T k x => Iff.rfl⟩

/-- On a group the congruence filtrations are the extended N-series that begin with the whole group:
the descending series `G = K₀ ⊇ K₁ ⊇ ⋯` of subgroups with `[K_i, K_j] ⊆ K_{i + j}` for all `i` and
`j`, the index `0` included.  The terms are the classes of `1`. -/
theorem exists_equiv_extendedNSeries (G : Type*) [Group G] :
    ∃ e : CongruenceFiltration G ≃ {K : ℕ → Subgroup G //
        K 0 = ⊤ ∧ Antitone K ∧ ∀ i j, ⁅K i, K j⁆ ≤ K (i + j)},
      ∀ T k x, x ∈ (e T).1 k ↔ T.rel k x 1 := by
  -- a congruence of a group is known from the class of `1`
  have rel_iff : ∀ (R : Con G) (x y : G), R x y ↔ R (x⁻¹ * y) 1 := fun R x y =>
    ⟨fun h => by simpa using R.symm (R.mul (R.refl x⁻¹) h),
      fun h => by simpa using R.symm (R.mul (R.refl x) h)⟩
  have ext₁ : ∀ T T' : CongruenceFiltration G, (∀ k x, T.rel k x 1 ↔ T'.rel k x 1) → T = T' := by
    rintro ⟨R, _, _, _, _⟩ ⟨R', _, _, _, _⟩ h
    obtain rfl : R = R' := funext fun k => Con.ext fun {x y} => by
      rw [rel_iff, rel_iff (R' k)]
      exact h k _
    rfl
  have comm_iff : ∀ (R : Con G) (x y : G), R (x * y) (y * x) ↔ R ⁅x, y⁆ 1 := fun R x y =>
    ⟨fun h => by simpa [commutatorElement_def, mul_assoc] using R.mul h (R.refl (x⁻¹ * y⁻¹)),
      fun h => by simpa [commutatorElement_def, mul_assoc] using R.mul h (R.refl (y * x))⟩
  have central : ∀ (R : Con G) (x y : G), R y 1 → R (x * y) (y * x) := fun R x y h => by
    have h₁ := R.mul (R.refl x) h
    have h₂ := R.mul h (R.refl x)
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    exact R.trans h₁ (R.symm h₂)
  have mem_iff : ∀ (N : Subgroup G) [N.Normal] (x : G), QuotientGroup.con N x 1 ↔ x ∈ N :=
    fun N _ x => by
      show QuotientGroup.leftRel N x 1 ↔ _
      rw [QuotientGroup.leftRel_apply, mul_one, Subgroup.inv_mem_iff]
  -- the classes of `1`
  let S : CongruenceFiltration G → ℕ → Subgroup G := fun T k =>
    { carrier := {x | T.rel k x 1}
      one_mem' := (T.rel k).refl 1
      mul_mem' := fun hx hy => by simpa using (T.rel k).mul hx hy
      inv_mem' := fun hx => by simpa using (T.rel k).inv hx }
  have hS : ∀ T, S T 0 = ⊤ ∧ Antitone (S T) ∧ ∀ i j, ⁅S T i, S T j⁆ ≤ S T (i + j) := fun T =>
    ⟨eq_top_iff.2 fun x _ => show T.rel 0 x 1 by rw [T.rel_zero]; trivial,
      fun i j hij x hx => T.rel_antitone hij hx,
      fun p q => Subgroup.commutator_le.2 fun x hx y hy => by
        have hx' : T.rel p x 1 := hx
        have hy' : T.rel q y 1 := hy
        show T.rel (p + q) ⁅x, y⁆ 1
        rw [← comm_iff]
        obtain _ | p := p
        · rw [zero_add]
          exact central _ x y hy'
        obtain _ | q := q
        · rw [add_zero]
          exact (T.rel (p + 1)).symm (central _ y x hx')
        · rw [show p + 1 + (q + 1) = p + q + 2 by omega]
          exact T.rel_mul_comm p q x y hx' hy'⟩
  have normal : ∀ K : {K : ℕ → Subgroup G // K 0 = ⊤ ∧ Antitone K ∧ ∀ i j, ⁅K i, K j⁆ ≤ K (i + j)},
      ∀ k, (K.1 k).Normal := fun ⟨K, h₀, _, hK⟩ k => ⟨fun x hx g => by
    have h := hK 0 k (Subgroup.commutator_mem_commutator (h₀ ▸ Subgroup.mem_top g : g ∈ K 0) hx)
    rw [zero_add, commutatorElement_def] at h
    simpa using mul_mem h hx⟩
  exact ⟨{
    toFun := fun T => ⟨S T, hS T⟩
    invFun := fun K => {
      rel := fun k => haveI := normal K k; QuotientGroup.con (K.1 k)
      rel_zero := eq_top_iff.2 fun x y _ => (rel_iff _ x y).2
        ((@mem_iff _ (normal K 0) _).2 (by rw [K.2.1]; exact Subgroup.mem_top _))
      rel_antitone := fun i j hij x y h => (rel_iff _ x y).2 ((@mem_iff _ (normal K i) _).2
        (K.2.2.1 hij ((@mem_iff _ (normal K j) _).1 ((rel_iff _ x y).1 h))))
      isUnit := fun k x => Group.isUnit x
      rel_mul_comm := fun i j x y hx hy => by
        have := normal K
        rw [comm_iff, mem_iff, show i + j + 2 = i + 1 + (j + 1) by omega]
        exact K.2.2.2 _ _ (Subgroup.commutator_mem_commutator ((mem_iff _ _).1 hx)
          ((mem_iff _ _).1 hy)) }
    left_inv := fun T => ext₁ _ _ fun k x => @mem_iff (S T k) (normal ⟨S T, hS T⟩ k) x
    right_inv := fun K => Subtype.ext (funext fun k => Subgroup.ext fun x =>
      @mem_iff _ (normal K k) x) }, fun T k x => Iff.rfl⟩

/-- The dimension series of a group over a ring is a congruence filtration. -/
theorem exists_rel_iff_dimensionSeries (R G : Type*) [Ring R] [Group G] :
    ∃ T : CongruenceFiltration G, ∀ k x, T.rel k x 1 ↔ x ∈ Group.dimensionSeries R G k := by
  obtain ⟨e, he⟩ := exists_equiv_nSeries G
  have h₁ : ∀ x : G, MonoidAlgebra.of R G x - 1 ∈ Group.augmentationIdeal R G := fun x => by
    rw [RingHom.mem_ker, map_sub, map_one, Group.augmentation]
    simp
  refine ⟨(e.symm
    { series := Group.dimensionSeries R G
      one_eq_top := eq_top_iff.2 fun x _ => ?_
      antitone := fun i j hij x hx => Ideal.pow_le_pow_right hij hx
      commutator_le := fun p q => Subgroup.commutator_le.2 fun x hx y hy => ?_ }).1,
    fun k x => by rw [← he, e.apply_symm_apply]⟩
  · show MonoidAlgebra.of R G x - 1 ∈ Group.augmentationIdeal R G ^ 1
    rw [Submodule.pow_one]
    exact h₁ x
  · have hm : ∀ {p q : ℕ} {a b : MonoidAlgebra R G}, a ∈ Group.augmentationIdeal R G ^ p →
        b ∈ Group.augmentationIdeal R G ^ q → a * b ∈ Group.augmentationIdeal R G ^ (p + q) :=
      fun ha hb => Ideal.IsTwoSided.pow_add (I := Group.augmentationIdeal R G) _ _ ▸
        Ideal.mul_mem_mul ha hb
    have e₁ : MonoidAlgebra.of R G ⁅x, y⁆ - 1 =
        ((MonoidAlgebra.of R G x - 1) * (MonoidAlgebra.of R G y - 1) -
          (MonoidAlgebra.of R G y - 1) * (MonoidAlgebra.of R G x - 1)) *
            MonoidAlgebra.of R G (x⁻¹ * y⁻¹) := by
      have e₂ : ∀ a b : MonoidAlgebra R G, (a - 1) * (b - 1) - (b - 1) * (a - 1) = a * b - b * a :=
        fun a b => by noncomm_ring
      rw [e₂, sub_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, commutatorElement_def]
      rw [show x * y * (x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ by group,
        show y * x * (x⁻¹ * y⁻¹) = 1 by group, map_one]
    show MonoidAlgebra.of R G ⁅x, y⁆ - 1 ∈ Group.augmentationIdeal R G ^ (p + q)
    rw [e₁]
    exact Ideal.mul_mem_right _ _ (sub_mem (hm hx hy) (add_comm q p ▸ hm hy hx))

/-- The lower central series of any group is a congruence filtration: its terms, numbered from `0`,
are the classes of `1`. -/
theorem exists_rel_iff_lowerCentralSeries (G : Type*) [Group G] :
    ∃ T : CongruenceFiltration G,
      ∀ k x, T.rel (k + 1) x 1 ↔ x ∈ (⊤ : Subgroup G).lowerCentralSeries k :=
  ⟨Subgroup.lowerCentralFiltration G, fun _ _ => Subgroup.lowerCentralFiltration_rel_one_iff⟩

/-- The first term may be a proper subgroup: the lower central series of a normal subgroup of `G`,
such as the Torelli group of a mapping class group, is a congruence filtration of `G`. -/
theorem exists_rel_iff_lowerCentralSeries_of_normal {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] :
    ∃ T : CongruenceFiltration G, ∀ k x, T.rel (k + 1) x 1 ↔ x ∈ N.lowerCentralSeries k := by
  have normal : ∀ k, (N.lowerCentralSeries k).Normal := fun k => by
    induction k with
    | zero => assumption
    | succ k ih => exact Subgroup.commutator_normal _ _
  obtain ⟨T, hT⟩ := (nSeries_iff fun k => N.lowerCentralSeries (k - 1)).2
    ⟨fun k _ => N.lowerCentralSeries_antitone (by omega), fun i j hi hj => by
      have h := N.commutator_lowerCentralSeries_le (i - 1) (j - 1)
      rwa [show i - 1 + (j - 1) + 1 = i + j - 1 by omega] at h⟩
  refine ⟨T, fun k x => ?_⟩
  rw [hT (k + 1) (by omega)]
  show QuotientGroup.leftRel _ x 1 ↔ _
  rw [QuotientGroup.leftRel_apply, mul_one, Subgroup.inv_mem_iff, Nat.add_sub_cancel]

/-- The filtration restricts along a homomorphism from a group. -/
theorem exists_rel_iff_map {G M : Type*} [Group G] [Monoid M] (T : CongruenceFiltration M)
    (f : G →* M) : ∃ S : CongruenceFiltration G, ∀ k x y, S.rel k x y ↔ T.rel k (f x) (f y) :=
  ⟨{ rel := fun k => (T.rel k).comap f (map_mul f)
     rel_zero := by rw [T.rel_zero]; rfl
     rel_antitone := fun i j hij x y h => T.rel_antitone hij h
     isUnit := fun k x => Group.isUnit x
     rel_mul_comm := fun i j x y hx hy => by
       have hx' : T.rel (i + 1) (f x) (f 1) := hx
       have hy' : T.rel (j + 1) (f y) (f 1) := hy
       have h : T.rel (i + j + 2) (f x * f y) (f y * f x) := by
         rw [map_one] at hx' hy'
         exact T.rel_mul_comm i j _ _ hx' hy'
       rwa [← map_mul, ← map_mul] at h }, fun _ _ _ => Iff.rfl⟩

/-- A homomorphism from a group into the first term of the filtration sends the lower central series
of the group into the filtration (the terms of the series are numbered from `0`). -/
theorem rel_map_of_mem_lowerCentralSeries {M G : Type*} [Monoid M] [Group G]
    (T : CongruenceFiltration M) (f : G →* M) (hf : ∀ g, T.rel 1 (f g) 1) (k : ℕ) {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k) : T.rel (k + 1) (f g) 1 := by
  induction k generalizing g with
  | zero => exact hf g
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | one => rw [map_one]; exact (T.rel _).refl 1
    | mul x y _ _ hx hy => simpa using (T.rel (k + 1 + 1)).mul hx hy
    | inv x _ hx =>
      have h := (T.rel (k + 1 + 1)).mul ((T.rel _).refl (f x⁻¹)) hx
      rw [← map_mul, inv_mul_cancel, map_one, mul_one] at h
      exact (T.rel _).symm h
    | mem x hx =>
      obtain ⟨p, hp, q, -, rfl⟩ := hx
      have h := (T.rel (k + 2)).mul (T.rel_mul_comm k 0 (f p) (f q) (ih hp) (hf q))
        ((T.rel (k + 2)).refl (f (p⁻¹ * q⁻¹)))
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
      rw [commutatorElement_def]
      simpa [mul_assoc] using h

/-! ### The free group -/

/-- For the lower central series of a free group the graded Lie ring is the free Lie ring on the
generators, which go to their classes in degree `1`. -/
theorem exists_freeLieAlgebra_equiv (X : Type*) :
    ∃ (T : CongruenceFiltration (FreeGroup X))
      (e : FreeLieAlgebra ℤ X ≃ₗ⁅ℤ⁆ T.AssociatedGraded),
      (∀ k x, T.rel (k + 1) x 1 ↔ x ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) ∧
        ∀ x, ∃ h, e (FreeLieAlgebra.of ℤ x) =
          DirectSum.of (fun k => Additive (T.gradedPiece k)) 1
            (Additive.ofMul ⟨T.unitsMk 1 (FreeGroup.of x), h⟩) := by
  have h : ∀ x : X, (Subgroup.lowerCentralFiltration (FreeGroup X)).rel ((1 : ℕ+) : ℕ)
      (FreeGroup.of x) 1 := fun x =>
    (Subgroup.lowerCentralFiltration_rel_one_iff (k := 0)).mpr (Subgroup.mem_top _)
  exact ⟨Subgroup.lowerCentralFiltration (FreeGroup X),
    LieEquiv.ofBijective (FreeGroup.gradedClassLie X)
      ⟨FreeGroup.gradedClassLie_injective, FreeGroup.gradedClassLie_surjective⟩,
    fun k x => Subgroup.lowerCentralFiltration_rel_one_iff, fun x => ⟨⟨_, rfl, h x⟩,
      (FreeLieAlgebra.lift_of_apply _ _).trans (FreeGroup.gradedClass_eq_of (h x))⟩⟩

/-! ### Monoids -/

/-- In the group `M / A_{n+1}` the classes of elements of degree `1` form a nilpotent group, of
class at most `n`. -/
theorem lowerCentralSeries_eq_bot {M : Type*} [Monoid M] (T : CongruenceFiltration M) (n : ℕ+)
    (H : Subgroup (T.rel ((n : ℕ) + 1)).Quotientˣ)
    (hH : ∀ u ∈ H, ∃ x, T.unitsMk n x = u ∧ T.rel 1 x 1) : H.lowerCentralSeries n = ⊥ := by
  -- the term `k` of the lower central series consists of classes of elements of degree `k + 1`
  have key : ∀ k : ℕ, k ≤ n → ∀ u ∈ H.lowerCentralSeries k,
      ∃ x, T.unitsMk n x = u ∧ T.rel (k + 1) x 1 := by
    intro k
    induction k with
    | zero => exact fun _ u hu => hH u hu
    | succ k ih =>
      intro hk u hu
      rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hu
      induction hu using Subgroup.closure_induction with
      | one => exact ⟨1, map_one _, (T.rel _).refl 1⟩
      | mul a b _ _ ha hb =>
        obtain ⟨x, rfl, hx⟩ := ha
        obtain ⟨y, rfl, hy⟩ := hb
        exact ⟨x * y, map_mul _ x y, by simpa using (T.rel _).mul hx hy⟩
      | inv a _ ha =>
        obtain ⟨x, rfl, hx⟩ := ha
        obtain ⟨y, hy⟩ := CongruenceFiltration.Aux.unitsMk_surjective T n (T.unitsMk n x)⁻¹
        have hxy : T.rel ((n : ℕ) + 1) (x * y) 1 := CongruenceFiltration.Aux.unitsMk_eq_iff.1
          (by rw [map_mul, hy, mul_inv_cancel, map_one])
        exact ⟨y, hy, (T.rel _).trans
          ((T.rel _).symm (by simpa using (T.rel _).mul hx ((T.rel _).refl y)))
          (T.rel_antitone (by omega) hxy)⟩
      | mem a ha =>
        obtain ⟨p, hp, q, hq, rfl⟩ := ha
        exact CongruenceFiltration.Aux.Deep.commutatorElement (p := k.succPNat) (q := 1)
          (ih (by omega) p hp) (hH q hq)
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
  obtain ⟨x, rfl, hx⟩ := key n le_rfl u hu
  rw [← map_one (T.unitsMk n)]
  exact CongruenceFiltration.Aux.unitsMk_eq_iff.2 hx

/-- If everything is `A_1`-equivalent, then the group `M / A_{n+1}` is nilpotent, of class at most
`n`. -/
theorem lowerCentralSeries_top_eq_bot {M : Type*} [Monoid M] (T : CongruenceFiltration M)
    (h₁ : T.rel 1 = ⊤) (n : ℕ+) :
    (⊤ : Subgroup (T.rel ((n : ℕ) + 1)).Quotientˣ).lowerCentralSeries n = ⊥ :=
  lowerCentralSeries_eq_bot T n ⊤ fun u _ => by
    obtain ⟨x, hx⟩ := CongruenceFiltration.Aux.unitsMk_surjective T n u
    exact ⟨x, hx, by rw [h₁]; trivial⟩

/-- The classes of degree `k` commute modulo `A_{k+1}`. -/
theorem mul_comm_of_mem_gradedPiece {M : Type*} [Monoid M] (T : CongruenceFiltration M) (k : ℕ+)
    {a b : (T.rel ((k : ℕ) + 1)).Quotientˣ} (ha : a ∈ T.gradedPiece k) (hb : b ∈ T.gradedPiece k) :
    a * b = b * a :=
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : T.gradedPiece k) ⟨b, hb⟩)

/-- The commutation law, for a monoid, in the groups `M / R l`: if the quotients are groups, then
elements of `C i` and `C j` commute modulo `R (i + j)` exactly when in every `M / R l` with
`l ≥ i + j` the commutators of their classes are classes of elements of `C (i + j)`. -/
theorem exists_iff_commutator {M : Type*} [Monoid M] (R : ℕ → Con M) (h₀ : R 0 = ⊤)
    (hR : Antitone R) (hu : ∀ (k : ℕ) (x : (R (k + 1)).Quotient), IsUnit x) :
    (∃ T : CongruenceFiltration M, T.rel = R) ↔
      ∀ i j l : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ l → ∀ x y x' y' : M, R i x 1 → R j y 1 →
        R l (x * x') 1 → R l (y * y') 1 → R (i + j) (x * y * x' * y') 1 := by
  constructor
  · rintro ⟨T, rfl⟩ i j l hi hj hl x y x' y' hx hy hx' hy'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    have e : 1 + i + (1 + j) = i + j + 2 := by omega
    have h := T.rel_mul_comm i j x y (by rwa [add_comm]) (by rwa [add_comm])
    rw [e] at hl ⊢
    have h₁ := (T.rel (i + j + 2)).mul ((T.rel (i + j + 2)).mul h ((T.rel _).refl x'))
      ((T.rel _).refl y')
    refine (T.rel _).trans h₁ ?_
    have h₂ := (T.rel (i + j + 2)).mul ((T.rel _).mul ((T.rel _).refl y)
      (T.rel_antitone hl hx')) ((T.rel _).refl y')
    rw [mul_one] at h₂
    rw [mul_assoc y x x']
    exact (T.rel _).trans h₂ (T.rel_antitone hl hy')
  · intro h
    refine ⟨⟨R, h₀, hR, hu, fun i j x y hx hy => ?_⟩, rfl⟩
    -- inverses modulo `i + j + 2`
    have inv : ∀ z : M, ∃ z', R (i + j + 2) (z * z') 1 ∧ R (i + j + 2) (z' * z) 1 := fun z => by
      obtain ⟨u, hz⟩ := hu (i + j + 1) ((R (i + j + 2)).mk' z)
      obtain ⟨v, hv⟩ := (R (i + j + 2)).mk'_surjective (u⁻¹ : (R (i + j + 2)).Quotientˣ)
      refine ⟨v, (Con.eq _).1 ?_, (Con.eq _).1 ?_⟩
      · show (R (i + j + 2)).mk' (z * v) = (R (i + j + 2)).mk' 1
        rw [map_mul, hv, ← hz, Units.mul_inv, map_one]
      · show (R (i + j + 2)).mk' (v * z) = (R (i + j + 2)).mk' 1
        rw [map_mul, hv, ← hz, Units.inv_mul, map_one]
    obtain ⟨x', hx₁, hx₂⟩ := inv x
    obtain ⟨y', hy₁, hy₂⟩ := inv y
    have hc := h (i + 1) (j + 1) (i + j + 2) (by omega) (by omega) (by omega) x y x' y' hx hy
      hx₁ hy₁
    rw [show i + 1 + (j + 1) = i + j + 2 by omega] at hc
    -- multiply by `y x` on the right
    have h₁ := (R (i + j + 2)).mul hc ((R _).refl (y * x))
    rw [one_mul] at h₁
    refine (R _).trans ((R _).symm ?_) h₁
    have h₂ := (R (i + j + 2)).mul ((R _).mul ((R _).refl (x * y * x')) hy₂) ((R _).refl x)
    have h₃ := (R (i + j + 2)).mul ((R _).refl (x * y)) hx₂
    simp only [mul_assoc, mul_one] at h₂ h₃ ⊢
    exact (R _).trans h₂ h₃

/-! ### Ring elements congruent to `1` -/

/-- The multiplicative monoid of the elements of a ring that are congruent to `1` modulo `n`. -/
def congruentToOne (A : Type*) [Ring A] (n : ℤ) : Submonoid A where
  carrier := {x | ∃ c, x = 1 + n • c}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b + n • (a * b), by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_smul_comm, smul_smul]
      abel⟩

/-- Congruence modulo `n ^ k`. -/
def congruentRel (A : Type*) [Ring A] (n : ℤ) (k : ℕ) : Con (congruentToOne A n) where
  r x y := ∃ c : A, (x : A) - y = n ^ k • c
  iseqv := ⟨fun x => ⟨0, by simp⟩, fun ⟨c, h⟩ => ⟨-c, by rw [smul_neg, ← h, neg_sub]⟩,
    fun ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, by rw [smul_add, ← h, ← h', sub_add_sub_cancel]⟩⟩
  mul' := by
    rintro x y z w ⟨c, h⟩ ⟨d, h'⟩
    refine ⟨c * z + y * d, ?_⟩
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← h, ← h', sub_mul, mul_sub]
    exact (sub_add_sub_cancel _ _ _).symm

/-- The elements congruent to `1` modulo `n`, with congruence modulo the powers of `n`.  They are
no group in general, but each is invertible modulo every power of `n`. -/
def congruentFiltration (A : Type*) [Ring A] (n : ℤ) :
    CongruenceFiltration (congruentToOne A n) where
  rel := congruentRel A n
  rel_zero := eq_top_iff.2 fun x y _ => ⟨(x : A) - y, by simp⟩
  rel_antitone i j hij x y := fun ⟨c, h⟩ =>
    ⟨n ^ (j - i) • c, by rw [h, smul_smul, ← pow_add, Nat.add_sub_cancel' hij]⟩
  isUnit k x := by
    induction x using Con.induction_on with
    | _ g =>
      obtain ⟨g, c, rfl⟩ := g
      have hp : (-(n • c)) ^ (k + 1) = n ^ (k + 1) • (-c) ^ (k + 1) := by
        rw [← smul_neg, smul_pow]
      let s : congruentToOne A n := ⟨∑ i ∈ Finset.range (k + 1), (-(n • c)) ^ i,
        -(c * ∑ i ∈ Finset.range k, (-(n • c)) ^ i), by
          rw [geom_sum_succ, add_comm, smul_neg, ← smul_mul_assoc, neg_mul]⟩
      refine isUnit_iff_exists.2
        ⟨(congruentRel A n (k + 1)).mk' s, (Con.eq _).2 ?_, (Con.eq _).2 ?_⟩
      · refine ⟨-(-c) ^ (k + 1), ?_⟩
        have h := mul_neg_geom_sum (-(n • c)) (k + 1)
        rw [sub_neg_eq_add] at h
        show (1 + n • c) * ∑ i ∈ Finset.range (k + 1), (-(n • c)) ^ i - 1 = _
        rw [h, hp, smul_neg]
        abel
      · refine ⟨-(-c) ^ (k + 1), ?_⟩
        have h := geom_sum_mul_neg (-(n • c)) (k + 1)
        rw [sub_neg_eq_add] at h
        show (∑ i ∈ Finset.range (k + 1), (-(n • c)) ^ i) * (1 + n • c) - 1 = _
        rw [h, hp, smul_neg]
        abel
  rel_mul_comm i j x y := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    refine ⟨a * b - b * a, ?_⟩
    have e : (x : A) * y - y * x = (x - 1) * (y - 1) - (y - 1) * (x - 1) := by noncomm_ring
    have ha' : (x : A) - 1 = n ^ (i + 1) • a := ha
    have hb' : (y : A) - 1 = n ^ (j + 1) • b := hb
    show (x : A) * y - y * x = _
    rw [e, ha', hb', smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add, smul_sub,
      show i + 1 + (j + 1) = i + j + 2 by omega, show j + 1 + (i + 1) = i + j + 2 by omega]

/-- The element `1 + n ^ k c`, `k ≥ 1`. -/
def oneAdd {A : Type*} [Ring A] (n : ℤ) (k : ℕ+) (c : A) : congruentToOne A n :=
  ⟨1 + n ^ (k : ℕ) • c, n ^ ((k : ℕ) - 1) • c, by
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel k.pos]⟩

/-- The bracket comes from the commutators of the ring: the classes of `1 + n ^ i a` and
`1 + n ^ j b` have the class of `1 + n ^ (i + j) (a b - b a)` as bracket. -/
theorem gradedBracket_oneAdd {A : Type*} [Ring A] (n : ℤ) {i j : ℕ+} (a b : A)
    (α : (congruentFiltration A n).gradedPiece i) (β : (congruentFiltration A n).gradedPiece j)
    (hα : (congruentFiltration A n).unitsMk i (oneAdd n i a) = α)
    (hβ : (congruentFiltration A n).unitsMk j (oneAdd n j b) = β) :
    (((congruentFiltration A n).gradedBracket α β : (congruentFiltration A n).gradedPiece (i + j)) :
        ((congruentFiltration A n).rel (((i + j : ℕ+) : ℕ) + 1)).Quotientˣ) =
      (congruentFiltration A n).unitsMk (i + j) (oneAdd n (i + j) (a * b - b * a)) := by
  have h₁ : (congruentFiltration A n).rel i (oneAdd n i a) 1 :=
    ⟨a, show 1 + n ^ (i : ℕ) • a - 1 = _ by abel⟩
  rw [CongruenceFiltration.Aux.coe_gradedBracket α β hα h₁ hβ, commutatorElement_def,
    mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, ← map_mul,
    CongruenceFiltration.Aux.unitsMk_eq_iff]
  -- `x y - z y x = n ^ (i + j) (a b - b a) (1 - y x)`, and `n` divides `1 - y x`
  obtain ⟨d, hd⟩ := (oneAdd n j b * oneAdd n i a).2
  have hd' : (1 + n ^ (j : ℕ) • b) * (1 + n ^ (i : ℕ) • a) = 1 + n • d := hd
  refine ⟨-((a * b - b * a) * d), ?_⟩
  have e : ∀ p q : A, (1 + p) * (1 + q) - (1 + q) * (1 + p) = p * q - q * p := fun p q => by
    noncomm_ring
  have e' := e (n ^ (i : ℕ) • a) (n ^ (j : ℕ) • b)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (n ^ (j : ℕ)), ← smul_sub, ← pow_add,
    ← PNat.add_coe, hd', sub_eq_iff_eq_add] at e'
  have e'' : ∀ p q : A, p + (1 + q) - (1 + p) * (1 + q) = -(p * q) := fun p q => by noncomm_ring
  show (1 + n ^ (i : ℕ) • a) * (1 + n ^ (j : ℕ) • b) -
    (1 + n ^ ((i + j : ℕ+) : ℕ) • (a * b - b * a)) * (1 + n ^ (j : ℕ) • b) *
      (1 + n ^ (i : ℕ) • a) = _
  rw [mul_assoc, hd', e', e'', smul_mul_smul_comm, smul_neg, pow_succ]

/-- For the integral matrices of size two modulo `3` the monoid is no group and the bracket is not
zero: the classes of `1 + 3 E₁₂` and `1 + 3 E₂₁` do not commute. -/
theorem exists_not_isUnit_and_gradedBracket_ne_one :
    (∃ x : congruentToOne (Matrix (Fin 2) (Fin 2) ℤ) 3, ¬ IsUnit x) ∧
      ∃ α β : (congruentFiltration (Matrix (Fin 2) (Fin 2) ℤ) 3).gradedPiece 1,
        (congruentFiltration (Matrix (Fin 2) (Fin 2) ℤ) 3).gradedBracket α β ≠ 1 := by
  refine ⟨⟨oneAdd 3 1 1, fun h => ?_⟩, ?_⟩
  · obtain ⟨y, hy, -⟩ := isUnit_iff_exists.1 h
    have e : ((1 + (3 : ℤ) ^ ((1 : ℕ+) : ℕ) • 1 : Matrix (Fin 2) (Fin 2) ℤ) * y.1) 0 0 = 1 :=
      congrArg (fun z : congruentToOne (Matrix (Fin 2) (Fin 2) ℤ) 3 => z.1 0 0) hy
    have e₁ : (1 + (3 : ℤ) ^ ((1 : ℕ+) : ℕ) • 1 : Matrix (Fin 2) (Fin 2) ℤ) * y.1 =
        (4 : ℤ) • y.1 := by
      rw [PNat.one_coe, pow_one, add_mul, one_mul, smul_mul_assoc, one_mul]
      module
    rw [e₁, Matrix.smul_apply, smul_eq_mul] at e
    omega
  · have h : ∀ c : Matrix (Fin 2) (Fin 2) ℤ,
        (congruentFiltration (Matrix (Fin 2) (Fin 2) ℤ) 3).rel ((1 : ℕ+) : ℕ) (oneAdd 3 1 c) 1 :=
      fun c => ⟨c, show 1 + (3 : ℤ) ^ ((1 : ℕ+) : ℕ) • c - 1 = _ by abel⟩
    refine ⟨⟨_, oneAdd 3 1 !![0, 1; 0, 0], rfl, h _⟩, ⟨_, oneAdd 3 1 !![0, 0; 1, 0], rfl, h _⟩,
      fun e => ?_⟩
    have e' := congrArg Subtype.val e
    rw [gradedBracket_oneAdd 3 !![0, 1; 0, 0] !![0, 0; 1, 0] _ _ rfl rfl, OneMemClass.coe_one,
      ← map_one ((congruentFiltration (Matrix (Fin 2) (Fin 2) ℤ) 3).unitsMk (1 + 1)),
      CongruenceFiltration.Aux.unitsMk_eq_iff] at e'
    obtain ⟨c, hc⟩ := e'
    have hc' := congrFun (congrFun hc 0) 0
    simp [oneAdd] at hc'
    omega

end CongruenceFiltrationSanity
