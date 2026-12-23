import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

namespace SignGradingExample

open CategoryTheory MonoidalCategory Limits

/-- The scalar `u ∈ {1, -1} ⊆ ℚ` attached to a unit `u` of `ℤ`. -/
def sgnQ (u : ℤˣ) : ℚ := ((u : ℤ) : ℚ)

/-- The scalar attached to a unit is multiplicative. -/
theorem sgnQ_mul (u v : ℤˣ) : sgnQ (u * v) = sgnQ u * sgnQ v := by
  simp [sgnQ]

/-- The scalar attached to a unit squares to `1`. -/
theorem sgnQ_mul_self (u : ℤˣ) : sgnQ u * sgnQ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [sgnQ]

/-- The action of `-1` commutes with the action of every element (the group is abelian). -/
theorem rho_comm (X : Rep ℚ ℤˣ) (g : ℤˣ) (x : X.V) :
    X.ρ (-1) (X.ρ g x) = X.ρ g (X.ρ (-1) x) := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_comm, Rep.ρ_mul, LinearMap.comp_apply]

/-- The full subcategory of representations on which `-1` acts by the scalar `u`. -/
def signComp (u : ℤˣ) : ObjectProperty (Rep ℚ ℤˣ) :=
  fun X => ∀ x : X.V, X.ρ (-1) x = sgnQ u • x

/-- The eigenspace of `-1` for the eigenvalue `u`. -/
def eig (X : Rep ℚ ℤˣ) (u : ℤˣ) : Submodule ℚ X.V where
  carrier := {x | X.ρ (-1) x = sgnQ u • x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul, hx, smul_comm]

/-- The eigenspaces of `-1` are stable under the group. -/
theorem eig_le_comap (X : Rep ℚ ℤˣ) (u : ℤˣ) (g : ℤˣ) :
    eig X u ≤ (eig X u).comap (X.ρ g) :=
  fun x (hx : X.ρ (-1) x = sgnQ u • x) => by
    show X.ρ (-1) (X.ρ g x) = sgnQ u • X.ρ g x
    rw [rho_comm, hx, map_smul]

/-- The `u`-eigenspace of `-1` in `X`, as a subrepresentation. -/
abbrev summand (X : Rep ℚ ℤˣ) (u : ℤˣ) : Rep ℚ ℤˣ :=
  X.subrepresentation (eig X u) (eig_le_comap X u)

/-- On the `u`-eigenspace, `-1` acts by `u`. -/
theorem summand_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) : signComp u (summand X u) :=
  fun y => Subtype.ext y.2

/-- The projection `x ↦ (x + u·(-1)x)/2` onto the `u`-eigenspace, as a linear map. -/
def projLin (X : Rep ℚ ℤˣ) (u : ℤˣ) : X.V →ₗ[ℚ] X.V :=
  (1 / 2 : ℚ) • (LinearMap.id + sgnQ u • X.ρ (-1))

/-- The value of the projection onto the `u`-eigenspace. -/
theorem projLin_apply (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) :
    projLin X u x = (1 / 2 : ℚ) • (x + sgnQ u • X.ρ (-1) x) := rfl

/-- The projection lands in the `u`-eigenspace. -/
theorem projLin_mem (X : Rep ℚ ℤˣ) (u : ℤˣ) (x : X.V) : projLin X u x ∈ eig X u := by
  show X.ρ (-1) (projLin X u x) = sgnQ u • projLin X u x
  have hsq : X.ρ (-1) (X.ρ (-1) x) = x := by
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul]
    simp
  have key : (sgnQ u * sgnQ u) • X.ρ (-1) x = X.ρ (-1) x := by rw [sgnQ_mul_self, one_smul]
  rw [projLin_apply, map_smul, map_add, map_smul, hsq]
  linear_combination (norm := module) (-(1 / 2 : ℚ)) • key

/-- There is no nonzero map from a representation on which `-1` acts by `u` to one on which it
acts by `v ≠ u`. -/
theorem comp_hom_eq_zero {u v : ℤˣ} (huv : u ≠ v) {X Y : Rep ℚ ℤˣ} (hX : signComp u X)
    (hY : signComp v Y) (f : X ⟶ Y) : f = 0 := by
  have hne : sgnQ u - sgnQ v ≠ 0 := by
    obtain rfl := Int.units_ne_iff_eq_neg.1 huv
    rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num [sgnQ]
  ext x
  have h := Rep.hom_comm_apply f (-1) x
  rw [hX, hY, map_smul] at h
  have h' : (sgnQ u - sgnQ v) • f.hom x = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left hne

/-- The category `Rep_ℚ({±1})` is abelian, hence has finite biproducts. -/
instance hasFiniteBiproducts_rep_units : HasFiniteBiproducts (Rep ℚ ℤˣ) :=
  Abelian.hasFiniteBiproducts

/-- The projection of `X` onto its `u`-eigenspace for `-1`, as a map of representations. -/
def eigProj (X : Rep ℚ ℤˣ) (u : ℤˣ) : X ⟶ summand X u :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (eig X u) (projLin X u) (projLin_mem X u)
      isIntertwining' := fun g => by
        ext x
        show projLin X u (X.ρ g x) = X.ρ g (projLin X u x)
        rw [projLin_apply, projLin_apply, map_smul, map_add, map_smul, rho_comm] }

/-- Every representation of `{±1}` over `ℚ` is the biproduct of its two eigenspaces for `-1`. -/
def isoBiproduct (X : Rep ℚ ℤˣ) :
    X ≅ ⨁ (fun i : (Finset.univ : Finset ℤˣ) => summand X i) where
  hom := biproduct.lift fun i => eigProj X i
  inv := biproduct.desc fun i => Rep.subtype X (eig X i) (eig_le_comap X i)
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ
        (fun u => eigProj X u ≫ Rep.subtype X (eig X u) (eig_le_comap X u)),
      UnitsInt.univ, Finset.sum_pair (Int.units_ne_iff_eq_neg.2 (neg_neg 1).symm)]
    ext x
    show projLin X 1 x + projLin X (-1) x = x
    simp only [projLin_apply, sgnQ, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    module
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : j = i
    · subst h
      rw [biproduct.ι_π_self]
      ext y
      have hy : X.ρ (-1) (y : X.V) = sgnQ j • (y : X.V) := y.2
      show projLin X j (y : X.V) = y
      rw [projLin_apply, hy, smul_smul, sgnQ_mul_self, one_smul]
      module
    · rw [biproduct.ι_π_ne _ h]
      exact comp_hom_eq_zero (fun h' => h (Subtype.ext h')) (summand_mem X j)
        (summand_mem X i) _

/-- The grading of `Rep_ℚ({±1})` by the character group `{±1}`: the component `C_u` is the full
subcategory of representations on which `-1` acts by `u`. -/
def signGrading : MonoidalCategory.GroupGrading ℤˣ (Rep ℚ ℤˣ) where
  component := signComp
  isClosedUnderIsomorphisms u := ⟨fun {X Y} e hX y => by
    rw [← Rep.hom_inv_apply (e := e) (x := y), ← Rep.hom_comm_apply, hX, map_smul]⟩
  containsZero _ := ⟨⟨Rep.trivial ℚ ℤˣ PUnit, (Rep.isZero_iff (M := _)).2 inferInstance,
    fun _ => Subsingleton.elim _ _⟩⟩
  hom_eq_zero := comp_hom_eq_zero
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => summand X i, fun i => summand_mem X i, ⟨isoBiproduct X⟩⟩
  tensor_mem {g h X Y} hX hY := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      show TensorProduct.map (X.ρ (-1)) (Y.ρ (-1)) (x ⊗ₜ y) = _
      rw [TensorProduct.map_tmul, hX, hY, TensorProduct.smul_tmul_smul, sgnQ_mul]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]

/-- The one-dimensional representation `g ↦ g^e` of `{±1}` on `ℚ`: trivial for `e = 0`, the sign
representation for `e = 1`. -/
def charRep (e : ℕ) : Representation ℚ ℤˣ ℚ where
  toFun g := (sgnQ g ^ e) • LinearMap.id
  map_one' := by ext; simp [sgnQ]
  map_mul' g h := by ext; simp [sgnQ_mul, mul_pow, mul_comm]

/-- The trivial representation of `{±1}` on `ℚ`. -/
abbrev trivRep : Rep ℚ ℤˣ := Rep.of (charRep 0)

/-- The sign representation of `{±1}` on `ℚ`: `-1` acts by `-1`. -/
abbrev signRep : Rep ℚ ℤˣ := Rep.of (charRep 1)

/-- A one-dimensional representation of `{±1}` on `ℚ` is not the zero object. -/
theorem not_isZero_charRep (e : ℕ) : ¬ IsZero (Rep.of (charRep e)) := fun h => by
  have := (Rep.isZero_iff (M := _)).1 h
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The trivial component of the sign grading is computed: it is the full subcategory of the
representations on which `-1` acts trivially, (not proved here: equivalent to the
category of all ℚ-vector spaces, of any dimension). -/
theorem trivialComponent_signGrading :
    signGrading.trivialComponent = fun X : Rep ℚ ℤˣ => ∀ x : X.V, X.ρ (-1) x = x := by
  funext X
  apply propext
  show (∀ x : X.V, X.ρ (-1) x = sgnQ 1 • x) ↔ _
  simp only [sgnQ, Units.val_one, Int.cast_one, one_smul]

/-- The trivial representation lies in the trivial component of the sign grading. -/
theorem trivRep_mem_trivialComponent : signGrading.trivialComponent trivRep := fun x => by
  show (sgnQ (-1) ^ 0) • x = sgnQ 1 • x
  simp [sgnQ]

/-- The sign representation lies in the component `C_{-1}` of the sign grading. -/
theorem signRep_mem_component_neg_one : signGrading.component (-1) signRep := fun x => by
  show (sgnQ (-1) ^ 1) • x = sgnQ (-1) • x
  rw [pow_one]

/-- The sign representation, a nonzero object, does not lie in the trivial component: `-1` acts on
it by `-1 ≠ 1`. -/
theorem signRep_not_mem_trivialComponent : ¬ signGrading.trivialComponent signRep := fun h => by
  have h1 : (sgnQ (-1) ^ 1) • (1 : ℚ) = sgnQ 1 • (1 : ℚ) := h (1 : ℚ)
  norm_num [sgnQ] at h1

/-- The trivial component of the sign grading is a proper subcategory: `C_1 ≠ C`. -/
theorem trivialComponent_signGrading_ne_top : signGrading.trivialComponent ≠ ⊤ := fun h =>
  signRep_not_mem_trivialComponent (by rw [h]; trivial)

/-- `Rep_ℚ({±1})` is a graded extension, by `{±1}`, of its full subcategory of representations on
which `-1` acts trivially (a proper subcategory: the sign representation is not in it). -/
theorem isGradedExtension_invariants :
    IsGradedExtension ℤˣ (fun X : Rep ℚ ℤˣ => ∀ x : X.V, X.ρ (-1) x = x) :=
  ⟨signGrading, trivialComponent_signGrading⟩

/-- The sign grading is faithful: `C_1` contains the trivial representation and `C_{-1}` the sign
representation, both nonzero. -/
theorem signGrading_isFaithful : signGrading.IsFaithful := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨trivRep, trivRep_mem_trivialComponent, not_isZero_charRep 0⟩
  · exact ⟨signRep, signRep_mem_component_neg_one, not_isZero_charRep 1⟩

/-- The grading of `Rep_ℚ({±1})` by `{±1}` with `C_1` everything and `C_{-1}` the zero objects
only: every axiom of a grading holds. -/
def unitGrading : MonoidalCategory.GroupGrading ℤˣ (Rep ℚ ℤˣ) where
  component u X := u = 1 ∨ IsZero X
  isClosedUnderIsomorphisms _ := ⟨fun e h => h.imp id fun hz => hz.of_iso e.symm⟩
  containsZero _ := ⟨⟨Rep.trivial ℚ ℤˣ PUnit, (Rep.isZero_iff (M := _)).2 inferInstance,
    Or.inr ((Rep.isZero_iff (M := _)).2 inferInstance)⟩⟩
  hom_eq_zero := by
    intro g h hgh X Y hX hY f
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact absurd rfl hgh
      · exact hY.eq_of_tgt _ _
    · exact hX.eq_of_src _ _
  exists_iso_biproduct X := ⟨{1}, fun _ => X, fun i => Or.inl (Finset.mem_singleton.1 i.2),
    ⟨{ hom := biproduct.lift fun _ => 𝟙 X
       inv := biproduct.π _ ⟨1, Finset.mem_singleton_self _⟩
       inv_hom_id := biproduct.hom_ext _ _ fun j => by
         obtain rfl : j = ⟨1, Finset.mem_singleton_self _⟩ :=
           Subtype.ext (Finset.mem_singleton.1 j.2)
         simp only [Category.assoc, biproduct.lift_π, Category.comp_id, Category.id_comp] }⟩⟩
  tensor_mem := by
    intro g h X Y hX hY
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact Or.inl (one_mul 1)
      · refine Or.inr ?_
        rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
          MonoidalPreadditive.whiskerLeft_zero]
    · refine Or.inr ?_
      rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
        MonoidalPreadditive.zero_whiskerRight]

/-- Near miss: the grading of `Rep_ℚ({±1})` by `{±1}` with `C_{-1} = 0` is not faithful. -/
theorem not_unitGrading_isFaithful : ¬ unitGrading.IsFaithful := fun hf => by
  obtain ⟨X, hX, hnz⟩ := hf (-1)
  rcases hX with h1 | hz
  · exact units_ne_neg_self 1 h1.symm
  · exact hnz hz

/-- The sign representation lies in the trivial component of `unitGrading`; that it is not in
`signGrading`'s is `signRep_not_mem_trivialComponent` -/
theorem unitGrading_trivialComponent_signRep : unitGrading.trivialComponent signRep :=
  Or.inl rfl

end SignGradingExample
