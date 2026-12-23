/-
Tests for compact simple simply connected groups of matrices.
-/
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.TwoComponents
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Tests for `Gauge.IsCompactSimplyConnectedSimple`

* The group `SU(2)` is a compact simple simply connected Lie group.
* Such a group is a closed subgroup of the general linear group: it is a closed set, and it
  contains the inverse of each of its matrices.
* The trivial group is not one: its Lie algebra is zero, hence abelian.
* The circle group `U(1)` is not one: its Lie algebra is abelian.
* The rotation group `SO(3)` is not one, although it is compact and its Lie algebra is simple:
  it is not simply connected.
* The group of the unitary `2 × 2` matrices with determinant `1` or `-1` is not one, although it is
  compact, has the Lie algebra of `SU(2)`, and every loop in it is contractible: it has two
  components.
* The product `SU(2) × SU(2)`, the group of the block diagonal matrices with two blocks in
  `SU(2)`, is not one, although it is compact and simply connected: the matrices of its Lie
  algebra with second block zero form an ideal.
* The cone over `SU(2)`, the matrices `s • U` with `0 ≤ s ≤ 1` and `U` in `SU(2)`, is not one,
  although it is compact, simply connected and has the Lie algebra of `SU(2)`: it contains the
  zero matrix.
* The matrices `s • U` with `s ≥ 1` and `U` in `SU(2)` are not one, although they are invertible
  and form a simply connected set closed under products, with the Lie algebra of `SU(2)`: this
  set is not compact.
* The monoid of all matrices is not one: the zero matrix is not invertible.
* The two conditions on the Lie algebra say that it is simple in the sense of Mathlib
  (`LieAlgebra.IsSimple`), for every real Lie subalgebra of the matrices with that underlying
  set.
-/

namespace Gauge.SimpleGroupSanity

open scoped Matrix.Norms.L2Operator
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The group `SU(2)` -/

/-- The group `SU(2)` is a compact simple simply connected Lie group. -/
theorem isCompactSimplyConnectedSimple_specialUnitaryGroup_two :
    IsCompactSimplyConnectedSimple (specialUnitaryGroup (Fin 2) ℂ) where
  isUnit := fun _ hg => isUnit_of_mem_specialUnitaryGroup hg
  isCompact := isCompact_specialUnitaryGroup
  simplyConnectedSpace := simplyConnectedSpace_specialUnitaryGroup_two
  exists_mul_ne_mul := exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup_two
  eq_bot_or_eq_of_ideal := eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup_two

/-! ### Such a group is a closed subgroup of the general linear group -/

/-- A compact simple simply connected Lie group of matrices is closed under inverses: with each
matrix `g` it contains a matrix `h` with `h g = 1` and `g h = 1`. -/
theorem exists_inv_mem {G : Submonoid (Matrix n n ℂ)} (h : IsCompactSimplyConnectedSimple G)
    {g : Matrix n n ℂ} (hg : g ∈ G) : ∃ h ∈ G, h * g = 1 ∧ g * h = 1 :=
  exists_inv_mem_of_isCompact h.isUnit h.isCompact hg

/-- A compact simple simply connected Lie group of matrices is a closed set of matrices. -/
theorem isClosed {G : Submonoid (Matrix n n ℂ)} (h : IsCompactSimplyConnectedSimple G) :
    IsClosed (G : Set (Matrix n n ℂ)) :=
  h.isCompact.isClosed

/-! ### Groups with an abelian Lie algebra -/

/-- The trivial group is not a compact simple simply connected Lie group: its Lie algebra is
zero, so that it is abelian. -/
theorem not_isCompactSimplyConnectedSimple_bot :
    ¬ IsCompactSimplyConnectedSimple (⊥ : Submonoid (Matrix n n ℂ)) := by
  intro h
  obtain ⟨X, hX, Y, hY, hne⟩ := h.exists_mul_ne_mul
  rw [lieAlgebra_bot, Set.mem_singleton_iff] at hX hY
  rw [hX, hY] at hne
  exact hne rfl

/-- The circle group `U(1)` is not a compact simple simply connected Lie group: its Lie algebra
is abelian. -/
theorem not_isCompactSimplyConnectedSimple_unitaryGroup_one :
    ¬ IsCompactSimplyConnectedSimple (unitaryGroup (Fin 1) ℂ) := by
  intro h
  obtain ⟨X, -, Y, -, hne⟩ := h.exists_mul_ne_mul
  apply hne
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-! ### A simple group that is not simply connected -/

/-- The rotation group `SO(3)`, as the group of the complex matrices that are real and special
orthogonal, is not a compact simple simply connected Lie group: it is not simply connected. -/
theorem not_isCompactSimplyConnectedSimple_specialOrthogonalGroup_three :
    ¬ IsCompactSimplyConnectedSimple ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) :=
  fun h => not_simplyConnectedSpace_map_specialOrthogonalGroup_three h.simplyConnectedSpace

/-- The rotation group `SO(3)` is a compact group of invertible matrices with a simple Lie
algebra: it fails to be simply connected only. -/
theorem specialOrthogonalGroup_three :
    (∀ g ∈ (specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ),
        IsUnit g) ∧
      IsCompact (((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) :
          Submonoid (Matrix (Fin 3) (Fin 3) ℂ)) : Set (Matrix (Fin 3) (Fin 3) ℂ)) ∧
      (∃ X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
        ∃ Y ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
          (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
          X * Y ≠ Y * X) ∧
      ∀ I : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ),
        (I : Set (Matrix (Fin 3) (Fin 3) ℂ)) ⊆ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
          (Complex.ofRealHom.mapMatrix :
            Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) →
        (∀ X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
          (Complex.ofRealHom.mapMatrix :
            Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
          ∀ Y ∈ I, X * Y - Y * X ∈ I) →
        I = ⊥ ∨ (I : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
          lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
            (Complex.ofRealHom.mapMatrix :
              Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) :=
  ⟨fun _ hg => isUnit_of_mem_map_specialOrthogonalGroup_three hg,
    isCompact_map_specialOrthogonalGroup_three,
    exists_mul_ne_mul_lieAlgebra_map_specialOrthogonalGroup_three,
    eq_bot_or_eq_of_ideal_lieAlgebra_map_specialOrthogonalGroup_three⟩

/-! ### A simple group with two components -/

/-- The group of the unitary `2 × 2` matrices with determinant `1` or `-1` is not a compact simple
simply connected Lie group: it is not connected. -/
theorem not_isCompactSimplyConnectedSimple_unitaryDetSign :
    ¬ IsCompactSimplyConnectedSimple unitaryDetSign := fun h =>
  not_simplyConnectedSpace_unitaryDetSign h.simplyConnectedSpace

/-- The unitary `2 × 2` matrices with determinant `1` or `-1` are a compact group of invertible
matrices with the Lie algebra of `SU(2)`, which is simple, and paths in it with the same ends are
homotopic: the group fails to be connected only. -/
theorem unitaryDetSign_spec :
    (∀ g ∈ unitaryDetSign, IsUnit g) ∧
      IsCompact (unitaryDetSign : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      lieAlgebra unitaryDetSign = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ {g h : unitaryDetSign} (p q : Path g h), p.Homotopic q :=
  ⟨fun _ hg => isUnit_of_mem_unitaryDetSign hg, isCompact_unitaryDetSign,
    lieAlgebra_unitaryDetSign, homotopic_unitaryDetSign⟩

/-! ### A simply connected group that is not simple -/

/-- The product `SU(2) × SU(2)`, as the group of the block diagonal matrices with two blocks
in `SU(2)`, is not a compact simple simply connected Lie group: the matrices of its Lie algebra
whose second block is zero form an ideal other than zero and the Lie algebra itself. -/
theorem not_isCompactSimplyConnectedSimple_specialUnitaryGroup_two_prod :
    ¬ IsCompactSimplyConnectedSimple
      ((Submonoid.pi Set.univ fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ).map
        (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)) := by
  intro h
  obtain ⟨I, hI, hid, hbot, hne⟩ :=
    exists_ideal_lieAlgebra_blockDiagonal_specialUnitaryGroup_two _
      (mem_map_blockDiagonalRingHom_pi fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ)
  rcases h.eq_bot_or_eq_of_ideal I hI hid with h1 | h1
  · exact hbot h1
  · exact hne h1

/-- The product `SU(2) × SU(2)` is a compact and simply connected group of invertible matrices
with a Lie algebra that is not abelian: it fails to be simple only. -/
theorem specialUnitaryGroup_two_prod :
    (∀ g ∈ (Submonoid.pi Set.univ fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ).map
        (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ), IsUnit g) ∧
      IsCompact (((Submonoid.pi Set.univ fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ).map
        (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ) :
          Submonoid (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
            Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
      SimplyConnectedSpace ((Submonoid.pi Set.univ fun _ : Fin 2 =>
        specialUnitaryGroup (Fin 2) ℂ).map (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)) ∧
      ∃ X ∈ lieAlgebra ((Submonoid.pi Set.univ fun _ : Fin 2 =>
        specialUnitaryGroup (Fin 2) ℂ).map (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)),
        ∃ Y ∈ lieAlgebra ((Submonoid.pi Set.univ fun _ : Fin 2 =>
          specialUnitaryGroup (Fin 2) ℂ).map (blockDiagonalRingHom (Fin 2) (Fin 2) ℂ)),
          X * Y ≠ Y * X := by
  have hmem := mem_map_blockDiagonalRingHom_pi fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ
  refine ⟨?_, ?_, ?_, exists_mul_ne_mul_lieAlgebra_blockDiagonal_specialUnitaryGroup_two _ hmem⟩
  · intro Z hZ
    obtain ⟨g, hg, rfl⟩ := (hmem Z).mp hZ
    exact isUnit_of_mem_unitaryGroup
      (blockDiagonal_mem_unitaryGroup fun k => (mem_specialUnitaryGroup_iff.mp (hg k)).1)
  · exact isCompact_blockDiagonal _ (fun _ => isCompact_specialUnitaryGroup) _ hmem
  · have := simplyConnectedSpace_specialUnitaryGroup_two
    exact simplyConnectedSpace_blockDiagonal (fun _ : Fin 2 => specialUnitaryGroup (Fin 2) ℂ)
      (fun _ => isCompact_specialUnitaryGroup) _ hmem

/-! ### Sets of matrices that are not compact groups -/

/-- The cone over `SU(2)`, the matrices `s • U` with `0 ≤ s ≤ 1` and `U` in `SU(2)`, is not a
compact simple simply connected Lie group: the zero matrix belongs to it. -/
theorem not_isCompactSimplyConnectedSimple_specialUnitaryCone :
    ¬ IsCompactSimplyConnectedSimple specialUnitaryCone := fun h =>
  not_isUnit_zero (h.isUnit 0 zero_mem_specialUnitaryCone)

/-- The cone over `SU(2)` is compact and simply connected, closed under products, and its Lie
algebra is that of `SU(2)`, which is simple: it fails to consist of invertible matrices only. -/
theorem specialUnitaryCone_spec :
    IsCompact (specialUnitaryCone : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      SimplyConnectedSpace specialUnitaryCone ∧
      lieAlgebra specialUnitaryCone = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨isCompact_specialUnitaryCone, simplyConnectedSpace_specialUnitaryCone,
    lieAlgebra_specialUnitaryCone⟩

/-- The set of the matrices `s • U` with `s ≥ 1` and `U` in `SU(2)` is not a compact simple
simply connected Lie group: it is not compact. -/
theorem not_isCompactSimplyConnectedSimple_specialUnitaryRay :
    ¬ IsCompactSimplyConnectedSimple specialUnitaryRay := fun h =>
  not_isCompact_specialUnitaryRay h.isCompact

/-- The matrices `s • U` with `s ≥ 1` and `U` in `SU(2)` are invertible and form a simply
connected set, closed under products, whose Lie algebra is that of `SU(2)`, which is simple: it
fails to be compact only. -/
theorem specialUnitaryRay_spec :
    (∀ g ∈ specialUnitaryRay, IsUnit g) ∧ SimplyConnectedSpace specialUnitaryRay ∧
      lieAlgebra specialUnitaryRay = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  have := simplyConnectedSpace_specialUnitaryGroup_two
  exact ⟨fun _ hg => isUnit_of_mem_specialUnitaryRay hg, simplyConnectedSpace_specialUnitaryRay,
    lieAlgebra_specialUnitaryRay⟩

/-- The monoid of all matrices is not a compact simple simply connected Lie group: the zero
matrix is not invertible. -/
theorem not_isCompactSimplyConnectedSimple_top [Nonempty n] :
    ¬ IsCompactSimplyConnectedSimple (⊤ : Submonoid (Matrix n n ℂ)) := fun h =>
  not_isUnit_zero (h.isUnit 0 (Submonoid.mem_top _))

/-! ### The Lie algebra is simple in the sense of Mathlib -/

section IsSimple

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Link with Mathlib's simple Lie algebras.**  Let `𝔤` be a real Lie subalgebra of the
matrices whose underlying set is the Lie algebra of `G`.  Then the last two conditions of
`Gauge.IsCompactSimplyConnectedSimple`, that the Lie algebra of `G` is not abelian and has no
ideals other than zero and itself, say exactly that `𝔤` is simple in the sense of Mathlib. -/
theorem isSimple_iff_of_coe_eq_lieAlgebra (G : Submonoid (Matrix n n ℂ))
    (𝔤 : LieSubalgebra ℝ (Matrix n n ℂ)) (h𝔤 : (𝔤 : Set (Matrix n n ℂ)) = lieAlgebra G) :
    LieAlgebra.IsSimple ℝ 𝔤 ↔
      (∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X) ∧
      ∀ I : Submodule ℝ (Matrix n n ℂ), (I : Set (Matrix n n ℂ)) ⊆ lieAlgebra G →
        (∀ X ∈ lieAlgebra G, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
        I = ⊥ ∨ (I : Set (Matrix n n ℂ)) = lieAlgebra G := by
  have hmem : ∀ X : Matrix n n ℂ, X ∈ lieAlgebra G ↔ X ∈ 𝔤 := fun X => by
    rw [← h𝔤]; rfl
  constructor
  · intro hs
    refine ⟨?_, fun I hI hideal => ?_⟩
    · by_contra! hab
      refine hs.non_abelian ⟨fun x y => ?_⟩
      apply Subtype.ext
      have := hab x ((hmem _).mpr x.2) y ((hmem _).mpr y.2)
      show (x : Matrix n n ℂ) * y - y * x = 0
      rw [this, sub_self]
    · let J : LieIdeal ℝ 𝔤 :=
        { toSubmodule := I.comap 𝔤.toSubmodule.subtype
          lie_mem := fun {x y} hy => hideal x ((hmem _).mpr x.2) y hy }
      rcases hs.eq_bot_or_eq_top J with hJ | hJ
      · left
        rw [Submodule.eq_bot_iff]
        intro Y hY
        have hY' : (⟨Y, (hmem Y).mp (hI hY)⟩ : 𝔤) ∈ J := hY
        rw [hJ, LieSubmodule.mem_bot] at hY'
        exact congrArg Subtype.val hY'
      · right
        refine Set.Subset.antisymm hI fun Y hY => ?_
        have hY' : (⟨Y, (hmem Y).mp hY⟩ : 𝔤) ∈ J := by rw [hJ]; exact LieSubmodule.mem_top _
        exact hY'
  · rintro ⟨⟨X, hX, Y, hY, hXY⟩, hideal⟩
    refine ⟨fun J => ?_, fun hab => hXY ?_⟩
    · have hJ := hideal ((J : Submodule ℝ 𝔤).map 𝔤.toSubmodule.subtype) ?_ ?_
      · rcases hJ with hJ | hJ
        · left
          rw [LieSubmodule.eq_bot_iff]
          intro y hy
          have : (y : Matrix n n ℂ) ∈ (J : Submodule ℝ 𝔤).map 𝔤.toSubmodule.subtype :=
            ⟨y, hy, rfl⟩
          rw [hJ, Submodule.mem_bot] at this
          exact Subtype.ext this
        · right
          refine eq_top_iff.mpr fun y _ => ?_
          have : (y : Matrix n n ℂ) ∈
              (((J : Submodule ℝ 𝔤).map 𝔤.toSubmodule.subtype : Submodule ℝ (Matrix n n ℂ)) :
                Set (Matrix n n ℂ)) := by
            rw [hJ]; exact (hmem _).mpr y.2
          obtain ⟨y', hy', hyy'⟩ := this
          have : y' = y := Subtype.ext hyy'
          rw [← this]
          exact hy'
      · rintro _ ⟨y, -, rfl⟩
        exact (hmem _).mpr y.2
      · rintro X hX _ ⟨y, hy, rfl⟩
        exact ⟨⁅(⟨X, (hmem X).mp hX⟩ : 𝔤), y⁆, J.lie_mem hy, rfl⟩
    · have h0 : ⁅(⟨X, (hmem X).mp hX⟩ : 𝔤), (⟨Y, (hmem Y).mp hY⟩ : 𝔤)⁆ = 0 :=
        hab.trivial _ _
      have h1 : X * Y - Y * X = 0 := congrArg Subtype.val h0
      exact sub_eq_zero.mp h1

/-- The Lie algebra of a compact simple simply connected group of matrices, as a real Lie
subalgebra of the matrices, is simple in the sense of Mathlib. -/
theorem isSimple_of_coe_eq_lieAlgebra {G : Submonoid (Matrix n n ℂ)}
    (hG : IsCompactSimplyConnectedSimple G) (𝔤 : LieSubalgebra ℝ (Matrix n n ℂ))
    (h𝔤 : (𝔤 : Set (Matrix n n ℂ)) = lieAlgebra G) : LieAlgebra.IsSimple ℝ 𝔤 :=
  (isSimple_iff_of_coe_eq_lieAlgebra G 𝔤 h𝔤).mpr ⟨hG.exists_mul_ne_mul, hG.eq_bot_or_eq_of_ideal⟩

end IsSimple

end Gauge.SimpleGroupSanity
