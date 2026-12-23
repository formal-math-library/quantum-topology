import Canon.AlgebraicGeometry.Group.Reductive.Split
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SplitExample

section Characters

variable (k : Type u) [CommRing k]

/-- The points of `𝔾_m` commute (helper, for `toCommGrp`). -/
theorem multiplicativeGroup_mul_comm (R : CommAlgCat.{u} k) (a b : (multiplicativeGroup k).obj R) :
    a * b = b * a :=
  mul_comm (G := Rˣ) a b

/-- The points of `𝔾_m^n` commute (helper, for `toCommGrp`). -/
theorem splitTorus_mul_comm (n : ℕ) (R : CommAlgCat.{u} k) (a b : (splitTorus k n).obj R) :
    a * b = b * a :=
  mul_comm (G := Fin n → Rˣ) a b

/-- Characterisation: the lift of a group functor with commutative points, followed by
`forget₂`, is the functor itself, by `rfl`; so `characterGroup T` and the `χ` argument of
`characterPairing` at `toCommGrp T hT` agree definitionally. Catches a lift that changes the
points or the maps of `T`.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem toCommGrp_comp_forget₂ (T : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (hT : ∀ R (a b : T.obj R), a * b = b * a) :
    toCommGrp T hT ⋙ forget₂ CommGrpCat GrpCat = T :=
  rfl

/-- The family `Rˣ → Rˣ`: the identity where `3 = 0`, trivial elsewhere. -/
def mod3Family (R : Type u) [CommRing R] : Rˣ →* Rˣ := by
  classical exact if (3 : R) = 0 then MonoidHom.id Rˣ else 1

/-- `mod3Family` is the identity on `ℤ/3`. -/
theorem mod3Family_zmod : mod3Family (ZMod 3) = MonoidHom.id _ :=
  if_pos (by decide)

/-- `mod3Family` is trivial on `ℤ`. -/
theorem mod3Family_int : mod3Family ℤ = 1 :=
  if_neg (by norm_num)

/-- The identity `ℤ → ℤ/3` as a morphism of `ℤ`-algebras. -/
abbrev toZMod3 : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (ZMod 3) :=
  CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 3))

/-- `-1 ≠ 1` in `(ℤ/3)ˣ` after `Units.map`. -/
theorem units_map_neg_one_ne_one :
    (Units.map (Algebra.ofId ℤ (ZMod 3) : ℤ →* ZMod 3) (-1) : (ZMod 3)ˣ) ≠ 1 := fun h => by
  have h1 := congrArg Units.val h
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_neg, Units.val_one, map_neg,
    map_one] at h1
  exact absurd h1 (by decide)

/-- Every power map `x ↦ x^r` is a character of `𝔾_m`. Catches a naturality condition
written against the wrong map (an inverse, or `φ` on the wrong side).
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem zpow_mem_characterGroup (r : ℤ) :
    (fun R : CommAlgCat.{u} k => (zpowGroupHom r : Rˣ →* Rˣ)) ∈
      characterGroup (multiplicativeGroup k) :=
  fun R S φ x => (map_zpow (Units.map (φ.hom : R →* S)) x r).symm

/-- Non-instance: a family of homomorphisms `𝔾_m(R) → Rˣ` that is not natural in `R` is not a
character. Catches the naturality requirement dropped (characters as arbitrary families).
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem mod3Family_not_mem_characterGroup :
    ((fun R => mod3Family R) : ∀ R : CommAlgCat.{0} ℤ, (multiplicativeGroup ℤ).obj R →* Rˣ) ∉
      characterGroup (multiplicativeGroup ℤ) := fun h => by
  have h1 := h _ _ toZMod3 (-1 : ℤˣ)
  change mod3Family (ZMod 3) (Units.map (Algebra.ofId ℤ (ZMod 3) : ℤ →* ZMod 3) (-1)) =
    Units.map (Algebra.ofId ℤ (ZMod 3) : ℤ →* ZMod 3) (mod3Family ℤ (-1)) at h1
  rw [mod3Family_zmod, mod3Family_int, MonoidHom.id_apply, MonoidHom.one_apply, map_one] at h1
  exact units_map_neg_one_ne_one h1

/-- Non-instance: a non-natural family `Rˣ → 𝔾_m(R)` is not a cocharacter. Catches the
naturality requirement dropped.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem mod3Family_not_mem_cocharacterGroup :
    ((fun R => mod3Family R) : ∀ R : CommAlgCat.{0} ℤ,
        Rˣ →* (toCommGrp (multiplicativeGroup ℤ) (multiplicativeGroup_mul_comm ℤ)).obj R) ∉
      cocharacterGroup (toCommGrp (multiplicativeGroup ℤ) (multiplicativeGroup_mul_comm ℤ)) :=
    fun h => by
  have h1 := h _ _ toZMod3 (-1 : ℤˣ)
  change mod3Family (ZMod 3) (Units.map (Algebra.ofId ℤ (ZMod 3) : ℤ →* ZMod 3) (-1)) =
    Units.map (Algebra.ofId ℤ (ZMod 3) : ℤ →* ZMod 3) (mod3Family ℤ (-1)) at h1
  rw [mod3Family_zmod, mod3Family_int, MonoidHom.id_apply, MonoidHom.one_apply, map_one] at h1
  exact units_map_neg_one_ne_one h1

/-- Degenerate: the rank-`0` split torus `𝔾_m^0` (the trivial group) has only the trivial
character, `X(𝔾_m^0) = ℤ^0`. Catches a character group larger than `Hom(T, 𝔾_m)`.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem subsingleton_characterGroup_splitTorus_zero :
    Subsingleton (characterGroup (splitTorus k 0)) :=
  ⟨fun χ ψ => Subtype.ext <| funext fun R => MonoidHom.ext fun g => by
    have hg : g = 1 := funext fun i => i.elim0
    rw [hg, map_one, map_one]⟩

/-- Degenerate: the rank-`0` split torus `𝔾_m^0`, lifted by `toCommGrp`, has only the trivial
cocharacter, `Y(𝔾_m^0) = ℤ^0`. Catches a cocharacter group larger than `Hom(𝔾_m, T)`.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem subsingleton_cocharacterGroup_splitTorus_zero :
    Subsingleton (cocharacterGroup (toCommGrp (splitTorus k 0) (splitTorus_mul_comm k 0))) :=
  ⟨fun _ _ => Subtype.ext <| funext fun _ => MonoidHom.ext fun _ => funext fun i => i.elim0⟩

end Characters

section Pairing

variable (K : Type u) [Field K]

/-- The identity character of `𝔾_m`. -/
def idChar : characterGroup (multiplicativeGroup K) :=
  ⟨fun R => MonoidHom.id Rˣ, fun _ _ _ _ => rfl⟩

/-- The identity cocharacter of `𝔾_m`, lifted by `toCommGrp`. -/
def idCochar :
    cocharacterGroup (toCommGrp (multiplicativeGroup K) (multiplicativeGroup_mul_comm K)) :=
  ⟨fun R => MonoidHom.id Rˣ, fun _ _ _ _ => rfl⟩

/-- The `i`-th coordinate character `x ↦ x_i` of `𝔾_m^n`. -/
def coordChar (n : ℕ) (i : Fin n) : characterGroup (splitTorus K n) :=
  ⟨fun R => Pi.evalMonoidHom (fun _ => Rˣ) i, fun _ _ _ _ => rfl⟩

/-- The `j`-th coordinate cocharacter `x ↦ (1, …, x, …, 1)` of `𝔾_m^n`, lifted by `toCommGrp`. -/
def coordCochar (n : ℕ) (j : Fin n) :
    cocharacterGroup (toCommGrp (splitTorus K n) (splitTorus_mul_comm K n)) :=
  ⟨fun R => MonoidHom.mulSingle (fun _ => Rˣ) j, fun R S φ x => funext fun i =>
    (Pi.apply_mulSingle (fun _ => Units.map (φ.hom : R →* S)) (fun _ => map_one _) j x i).symm⟩

/-- Over a field, `r ↦ (x ↦ x^r)` is injective: test on `t ∈ K[t, t⁻¹]ˣ`. -/
theorem zpowFamily_injective :
    Function.Injective fun (r : ℤ) (R : CommAlgCat.{u} K) => (zpowGroupHom r : Rˣ →* Rˣ) := by
  intro r s h
  let f := (MonoidAlgebra.of K (Multiplicative ℤ)).toHomUnits
  have e : ∀ n : ℤ, f (Multiplicative.ofAdd 1) ^ n = f (Multiplicative.ofAdd n) := fun n => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have h2 : f (Multiplicative.ofAdd 1) ^ r = f (Multiplicative.ofAdd 1) ^ s :=
    DFunLike.congr_fun (congrFun h (.of K (MonoidAlgebra K (Multiplicative ℤ)))) _
  rw [e, e] at h2
  have h3 : MonoidAlgebra.of K (Multiplicative ℤ) (Multiplicative.ofAdd r) =
      MonoidAlgebra.of K (Multiplicative ℤ) (Multiplicative.ofAdd s) := by
    simpa only [f, MonoidHom.coe_toHomUnits] using congrArg Units.val h2
  exact Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective h3)

/-- `⟨χ, η⟩ = r` as soon as `χ(η(x)) = x^r` on all points. -/
theorem characterPairing_eq {T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}}
    (χ : characterGroup (T ⋙ forget₂ CommGrpCat GrpCat)) (η : cocharacterGroup T) (r : ℤ)
    (h : ∀ (R : CommAlgCat.{u} K) (x : Rˣ), χ.1 R (η.1 R x) = x ^ r) :
    characterPairing χ η = r := by
  have e : (fun R : CommAlgCat.{u} K => (χ.1 R).comp (η.1 R)) =
      fun R : CommAlgCat.{u} K => (zpowGroupHom r : Rˣ →* Rˣ) :=
    funext fun R => MonoidHom.ext fun x => h R x
  unfold characterPairing
  rw [e]
  exact Function.leftInverse_invFun (zpowFamily_injective K) r

/-- On `𝔾_m`, `⟨id, id⟩ = 1`. Catches a sign flip (`χ ∘ η = x^{-r}`) or an off-by-one
exponent convention.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem characterPairing_id_id : characterPairing (idChar K) (idCochar K) = 1 :=
  characterPairing_eq K _ _ 1 fun _ x => (zpow_one x).symm

/-- `⟨id, η⁻¹⟩ = -1` for `η = id`: inversion in `Y(𝔾_m)` is pointwise. Catches a group law
on `Y(T)` other than the pointwise one, and the sign of the pairing.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem characterPairing_id_inv : characterPairing (idChar K) (idCochar K)⁻¹ = -1 :=
  characterPairing_eq K _ _ (-1) fun _ x => (zpow_neg_one x).symm

/-- `⟨id, η²⟩ = 2` for `η = id` (`x ↦ x²`): the pairing is additive in `Y(T)`. Catches a
product on `Y(T)` given by composition (which would give `1`).
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem characterPairing_id_sq : characterPairing (idChar K) (idCochar K * idCochar K) = 2 :=
  characterPairing_eq K _ _ 2 fun _ x => (zpow_two x).symm

/-- On the split torus `𝔾_m^n`, through `toCommGrp`, `⟨x_i, e_i⟩ = 1` for the `i`-th
coordinate character and cocharacter. Catches a pairing that is not the exponent of `χ ∘ η` on a
torus of higher rank.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem characterPairing_coord_self (n : ℕ) (i : Fin n) :
    characterPairing (coordChar K n i) (coordCochar K n i) = 1 :=
  characterPairing_eq K _ _ 1 fun R x => by
    show Pi.mulSingle (M := fun _ => (R : Type u)ˣ) i x i = x ^ (1 : ℤ)
    rw [Pi.mulSingle_eq_same, zpow_one]

/-- For `i ≠ j`, pairing the `i`-th coordinate character with the `j`-th coordinate
cocharacter gives `0`.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
theorem characterPairing_coord_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    characterPairing (coordChar K n i) (coordCochar K n j) = 0 :=
  characterPairing_eq K _ _ 0 fun R x => by
    show Pi.mulSingle (M := fun _ => (R : Type u)ˣ) j x i = x ^ (0 : ℤ)
    rw [Pi.mulSingle_eq_of_ne hij, zpow_zero]

end Pairing

section Chambers

/-- `(x, y) ↦ x y` is a perfect pairing on `ℝ`. -/
theorem isPerfPair_mul_real : (LinearMap.mul ℝ ℝ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℝ`, for `c ≠ 0`. -/
def unitsScaleReal (c : ℝ) (hc : c ≠ 0) : ℤˣ ↪ ℝ :=
  ⟨fun u => c * ((u : ℤ) : ℝ), fun _ _ h => Units.ext (Int.cast_injective (mul_left_cancel₀ hc h))⟩

/-- Evaluation of `unitsScaleReal`. -/
@[simp] theorem unitsScaleReal_apply (c : ℝ) (hc : c ≠ 0) (u : ℤˣ) :
    unitsScaleReal c hc u = c * ((u : ℤ) : ℝ) := rfl

/-- The root system `A₁` in `ℝ`: roots `±1`, coroots `±2`, indexed by `ℤˣ`. -/
def rootSystemA1 : RootPairing ℤˣ ℝ ℝ ℝ where
  toLinearMap := LinearMap.mul ℝ ℝ
  isPerfPair_toLinearMap := isPerfPair_mul_real
  root := unitsScaleReal 1 one_ne_zero
  coroot := unitsScaleReal 2 two_ne_zero
  root_coroot_two u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [unitsScaleReal_apply]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num [unitsScaleReal_apply]
  reflectionPerm_coroot u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      norm_num [unitsScaleReal_apply]

/-- The regular set of `A₁` is `ℝ ∖ {0}`. -/
theorem regular_rootSystemA1 :
    {x : ℝ | ∀ i, rootSystemA1.coroot' i x ≠ 0} = {x | x ≠ 0} := by
  ext x
  have key : ∀ i : ℤˣ, rootSystemA1.coroot' i x = x * (2 * ((i : ℤ) : ℝ)) := fun i => by
    simp [rootSystemA1, unitsScaleReal_apply]
  show (∀ i, rootSystemA1.coroot' i x ≠ 0) ↔ x ≠ 0
  simp only [key]
  exact ⟨fun h hx => h 1 (by simp [hx]),
    fun hx i => mul_ne_zero hx (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr i.ne_zero))⟩

/-- The empty root pairing on `ℝ`. -/
def emptyRootPairing : RootPairing Empty ℝ ℝ ℝ where
  toLinearMap := LinearMap.mul ℝ ℝ
  isPerfPair_toLinearMap := isPerfPair_mul_real
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The positive half-line `(0, ∞)` is a Weyl chamber of `A₁`. Catches a chamber taken to
be the whole complement of the hyperplanes rather than one connected component.
Catalogue: nt-def-weyl-chamber-2. -/
theorem isWeylChamber_Ioi : rootSystemA1.IsWeylChamber (Set.Ioi 0) := by
  refine ⟨1, ?_, ?_⟩
  · have : (1 : ℝ) ∈ {x : ℝ | ∀ i, rootSystemA1.coroot' i x ≠ 0} := by
      rw [regular_rootSystemA1]; exact one_ne_zero
    exact this
  rw [regular_rootSystemA1]
  refine Set.Subset.antisymm (isPreconnected_Ioi.subset_connectedComponentIn
    (Set.mem_Ioi.mpr one_pos) fun x hx => (Set.mem_Ioi.mp hx).ne') fun y hy => ?_
  have h1 : (1 : ℝ) ∈ connectedComponentIn {x : ℝ | x ≠ 0} 1 :=
    mem_connectedComponentIn (show (1 : ℝ) ≠ 0 from one_ne_zero)
  have hy0 : y ≠ 0 := connectedComponentIn_subset _ _ hy
  by_contra hneg
  have hlt : y < 0 := lt_of_le_of_ne (not_lt.mp hneg) hy0
  exact connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.Icc_subset hy h1 ⟨hlt.le, zero_le_one⟩) rfl

/-- Non-instance: `ℝ ∖ {0}`, the whole regular set of `A₁`, is not a Weyl chamber (it is not
connected). Catches the connected-component clause dropped.
Catalogue: nt-def-weyl-chamber-2. -/
theorem not_isWeylChamber_ne_zero : ¬ rootSystemA1.IsWeylChamber {x | x ≠ 0} := by
  rintro ⟨v, -, h⟩
  rw [regular_rootSystemA1] at h
  have hc : _root_.IsPreconnected {x : ℝ | x ≠ 0} := by
    rw [h]; exact isPreconnected_connectedComponentIn
  exact hc.Icc_subset (a := -1) (b := 1) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ rfl

/-- Degenerate: with no roots, the whole space is a Weyl chamber. Catches a definition with no
chamber (or the empty chamber) for the empty root system.
Catalogue: nt-def-weyl-chamber-2. -/
theorem isWeylChamber_univ_empty : emptyRootPairing.IsWeylChamber Set.univ := by
  have h : {x : ℝ | ∀ i : Empty, emptyRootPairing.coroot' i x ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ i => i.elim
  refine ⟨0, fun i => i.elim, ?_⟩
  rw [h, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

end Chambers

end AlgebraicGeometry.AffineGroupScheme.SplitExample
