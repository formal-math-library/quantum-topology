import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.BraidRep.TemperleyLieb
import Canon.Lemmas.GradedLines.Basic
import Canon.Lemmas.PropertyF.Basic
import Canon.Lemmas.JonesRep.Density
import Canon.Lemmas.JonesRep.JointSector
import Canon.Lemmas.JonesRep.Universal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Braid group representations of an object: scalar braidings and isomorphic objects

Lemmas behind the tests of braiding universality of an object of a braided category.

* Representations in which every element acts by a scalar: the irreducible subrepresentations
  are lines, and the closure of the image of such a line contains the special unitary group
  when the scalars have modulus one.
* A linear equivalence that intertwines the actions of the Artin generators is an equivalence
  of representations of the braid group; one that carries each generator to the flipped
  generator gives an equivalence as well, the flip being conjugation by the Garside element.
* An object `X` of a `ℂ`-linear braided monoidal category with `c_{X,X} = q • 𝟙`: every Artin
  generator acts on `Hom(Y, X^{⊗n})` by the scalar `q`.
* Isomorphic objects have equivalent representations on `Hom(Y, X^{⊗n})`, in `X` and in `Y`.
* The spaces `End(X^{⊗n})`: when the identity of `X^{⊗n}` is a finite sum of morphisms through
  simple objects, the irreducible subrepresentations of `End(X^{⊗n})` and those of the spaces
  `Hom(Y, X^{⊗n})`, `Y` simple, are the same up to equivalence.
* Density from a model: if the representations on the spaces `Hom(Y, X^{⊗n})`, for
  representatives `Y` of the simple objects, are equivalent to representations whose closed
  images contain the special unitary groups, the same holds for every irreducible
  subrepresentation of the spaces of `X`.
* An object `X` of which two copies of the unit object are a retract: the space `Hom(𝟙, X^{⊗n})`
  contains a copy of the permutation representation of the braid group on `ℂ^n`, hence for
  `n ≥ 3` an irreducible subrepresentation with finite image and dimension at least two.
* On at most one strand every irreducible subrepresentation is a line; in the plane of complex
  vector spaces there are irreducible subrepresentations of dimension at least two with finite
  image.
* If the identity of `X` is a finite sum of morphisms through the unit object, so is the
  identity of every tensor power of `X`; the plane of complex vector spaces is of this kind.
* Objects with a path basis: for a self-dual object whose braiding is of Kauffman bracket form
  at the number `A` of the path model, a basis of `Hom(W, V^{⊗(n+1)})` indexed by walks in
  which the Temperley–Lieb generators act by the matrices of the path model identifies this
  space with a sector of the path model.
* Graded lines over a field: the simple-object instance; the braiding of a graded line with
  itself is a scalar.
-/

namespace JonesRep

open Representation

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- A representation on a line is irreducible. -/
theorem isIrreducible_of_finrank_eq_one (h1 : Module.finrank ℂ V = 1) : ρ.IsIrreducible := by
  have hs : IsSimpleOrder (Submodule ℂ V) :=
    (isSimpleModule_iff ℂ V).1 (isSimpleModule_iff_finrank_eq_one.2 h1)
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := fun h =>
    bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)
  exact
    { exists_pair_ne := ⟨⊥, ⊤, hbt⟩
      eq_bot_or_eq_top := fun S => by
        rcases hs.eq_bot_or_eq_top S.toSubmodule with h | h
        · exact Or.inl (Subrepresentation.toSubmodule_injective h)
        · exact Or.inr (Subrepresentation.toSubmodule_injective h) }

/-- In a representation by scalars the line spanned by a vector is a subrepresentation. -/
def lineSubrepresentation (hρ : ∀ g, ∃ c : ℂ, ρ g = c • LinearMap.id) (v : V) :
    Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ {v}
  apply_mem_toSubmodule g w hw := by
    obtain ⟨c, hc⟩ := hρ g
    rw [hc]
    exact Submodule.smul_mem _ c hw

/-- The line spanned by a nonzero vector in a representation by scalars is irreducible. -/
theorem isIrreducible_lineSubrepresentation (hρ : ∀ g, ∃ c : ℂ, ρ g = c • LinearMap.id) {v : V}
    (hv : v ≠ 0) : (lineSubrepresentation hρ v).toRepresentation.IsIrreducible :=
  isIrreducible_of_finrank_eq_one (finrank_span_singleton hv)

/-- An irreducible subrepresentation of a representation by scalars is a line. -/
theorem finrank_eq_one_of_isIrreducible_of_forall_eq_smul
    (hρ : ∀ g, ∃ c : ℂ, ρ g = c • LinearMap.id) (W : Subrepresentation ρ)
    (hW : W.toRepresentation.IsIrreducible) : Module.finrank ℂ W.toSubmodule = 1 := by
  have hne := toSubmodule_ne_bot_of_isIrreducible W hW
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hρW : ∀ g, ∃ c : ℂ, W.toRepresentation g = c • LinearMap.id := fun g => by
    obtain ⟨c, hc⟩ := hρ g
    refine ⟨c, LinearMap.ext fun v => Subtype.ext ?_⟩
    change ρ g v = c • (v : V)
    rw [hc]
    rfl
  have hw0' : (⟨w, hw⟩ : W.toSubmodule) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  have hS : lineSubrepresentation hρW ⟨w, hw⟩ = ⊤ := by
    rcases hW.eq_bot_or_eq_top (lineSubrepresentation hρW ⟨w, hw⟩) with h | h
    · exfalso
      have h1 : (⟨w, hw⟩ : W.toSubmodule) ∈ (lineSubrepresentation hρW ⟨w, hw⟩).toSubmodule :=
        Submodule.mem_span_singleton_self _
      rw [h] at h1
      exact hw0' ((Submodule.mem_bot ℂ).1 h1)
    · exact h
  have hspan : Submodule.span ℂ {(⟨w, hw⟩ : W.toSubmodule)} = ⊤ :=
    congrArg Subrepresentation.toSubmodule hS
  exact finrank_eq_one _ hw0' fun v => Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top)

/-- Every irreducible subrepresentation of a representation by scalars of modulus one satisfies
`ClosureContainsSU`: it is a line on which the representation is unitary. -/
theorem closureContainsSU_subrepresentation_of_forall_eq_smul
    (hρ : ∀ g, ∃ c : ℂ, ‖c‖ = 1 ∧ ρ g = c • LinearMap.id) (W : Subrepresentation ρ)
    (hW : W.toRepresentation.IsIrreducible) : ClosureContainsSU W.toRepresentation := by
  have h1 : Module.finrank ℂ W.toSubmodule = 1 :=
    finrank_eq_one_of_isIrreducible_of_forall_eq_smul
      (fun g => (hρ g).imp fun _ h => h.2) W hW
  have : Module.Finite ℂ W.toSubmodule := Module.finite_of_finrank_pos (by omega)
  refine closureContainsSU_of_unitary_of_le_one _ (Module.finBasisOfFinrankEq ℂ W.toSubmodule h1)
    (fun g => ?_) le_rfl
  obtain ⟨c, hc, hg⟩ := hρ g
  have hgW : W.toRepresentation g = c • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ρ g v = c • (v : V)
    rw [hg]
    rfl
  have hcc : c * star c = 1 := by
    change c * (starRingEnd ℂ) c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [hgW, map_smul, LinearMap.toMatrix_id, Matrix.mem_unitaryGroup_iff, star_smul, star_one,
    smul_mul_smul_comm, mul_one, hcc, one_smul]

section Generators

open Braid

variable {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (BraidGroup n) V} {ρ' : Representation ℂ (BraidGroup n) V'}

/-- A linear equivalence that intertwines the actions of the Artin generators is an equivalence
of representations of the braid group. -/
def equivOfGenerators (e : V ≃ₗ[ℂ] V')
    (h : ∀ (i : Fin (n - 1)) (v : V), e (ρ (BraidGroup.σ i) v) = ρ' (BraidGroup.σ i) (e v)) :
    ρ.Equiv ρ' :=
  Representation.Equiv.mk e fun b => by
    have hb : b ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) := by
      rw [BraidGroup.closure_range_σ]
      trivial
    induction hb using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact LinearMap.ext fun v => h i v
    | one => rw [map_one, map_one]; rfl
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
    | inv x _ hx =>
      ext v
      have h1 : ρ' x (e (ρ x⁻¹ v)) = e v := by
        have := LinearMap.congr_fun hx (ρ x⁻¹ v)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
        rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl

/-- A linear equivalence that carries the action of each Artin generator `σ_i` to the action of
the flipped generator `σ_{n-i}` gives an equivalence of representations of the braid group: the
flip of the generators is conjugation by the Garside element. -/
theorem nonempty_equiv_of_generators_rev (e : V ≃ₗ[ℂ] V')
    (h : ∀ (i : Fin (n - 1)) (v : V),
      e (ρ (BraidGroup.σ i) v) = ρ' (BraidGroup.σ i.rev) (e v)) :
    Nonempty (ρ.Equiv ρ') := by
  have hΔ : ρ' (garside n)⁻¹ * ρ' (garside n) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hΔ' : ρ' (garside n) * ρ' (garside n)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  let d : V' ≃ₗ[ℂ] V' :=
    { toLinearMap := ρ' (garside n)⁻¹
      invFun := ρ' (garside n)
      left_inv := fun v => LinearMap.congr_fun hΔ' v
      right_inv := fun v => LinearMap.congr_fun hΔ v }
  refine ⟨equivOfGenerators (e.trans d) fun i v => ?_⟩
  change ρ' (garside n)⁻¹ (e (ρ (BraidGroup.σ i) v)) =
    ρ' (BraidGroup.σ i) (ρ' (garside n)⁻¹ (e v))
  rw [h, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, garside_mul_σ, mul_assoc, mul_inv_cancel, mul_one]

end Generators

end JonesRep

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

section Scalar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- If the braiding of `X` with itself is the scalar `q`, every generator of the braid group
acts on the tensor powers of `X` by the scalar `q`. -/
theorem gen_hom_of_braiding_eq_smul {X : C} {q : ℂ} (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ) (i : Fin n), (gen X n i).hom = q • 𝟙 (tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [gen_zero, braidFirst_hom, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
      rfl
    | succ j =>
      rw [gen_succ]
      change X ◁ (gen X n j).hom = _
      rw [gen_hom_of_braiding_eq_smul h n j, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id]
      rfl

/-- If the braiding of `X` with itself is the scalar `q`, every Artin generator acts on
`Hom(Y, X^{⊗(n+1)})` by the scalar `q`. -/
theorem homRep_σ_of_braiding_eq_smul {X : C} {q : ℂ} (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) (Y : C)
    (n : ℕ) (i : Fin n) :
    homRep ℂ Y X (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) = q • LinearMap.id := by
  ext f
  rw [homRep_apply, rep_σ, gen_hom_of_braiding_eq_smul h n i, Linear.comp_smul, Category.comp_id]
  rfl

/-- If the braiding of `X` with itself is the scalar `q ≠ 0`, every braid acts on
`Hom(Y, X^{⊗n})` by a scalar, a power of `q`. -/
theorem exists_homRep_eq_smul_of_braiding_eq_smul {X : C} {q : ℂ} (hq : q ≠ 0)
    (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) (Y : C) (n : ℕ) (b : Braid.BraidGroup n) :
    ∃ m : ℤ, homRep ℂ Y X n b = q ^ m • LinearMap.id := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain _ | n := n
    · exact i.elim0
    · exact ⟨1, by rw [zpow_one]; exact homRep_σ_of_braiding_eq_smul h Y n i⟩
  | one => exact ⟨0, by rw [map_one, zpow_zero, one_smul]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    refine ⟨a + c, ?_⟩
    rw [map_mul, ha, hc, zpow_add₀ hq]
    ext f
    simp [smul_smul, mul_comm]
  | inv x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a, ?_⟩
    have h1 : homRep ℂ Y X n x⁻¹ * homRep ℂ Y X n x = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [ha] at h1
    have hqa : q ^ a ≠ 0 := zpow_ne_zero a hq
    ext f
    have h2 : q ^ a • homRep ℂ Y X n x⁻¹ f = f := by
      have := LinearMap.congr_fun h1 f
      simpa using this
    calc homRep ℂ Y X n x⁻¹ f = (q ^ a)⁻¹ • (q ^ a • homRep ℂ Y X n x⁻¹ f) := by
          rw [smul_smul, inv_mul_cancel₀ hqa, one_smul]
      _ = (q ^ (-a) • LinearMap.id) f := by
          rw [h2, zpow_neg]
          rfl

/-- If the braiding of `X` with itself is a scalar of modulus one, every braid acts on
`Hom(Y, X^{⊗n})` by a scalar of modulus one. -/
theorem exists_norm_eq_one_homRep_eq_smul {X : C} {q : ℂ} (hq : ‖q‖ = 1)
    (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) (Y : C) (n : ℕ) (b : Braid.BraidGroup n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ homRep ℂ Y X n b = c • LinearMap.id := by
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at hq
  obtain ⟨m, hm⟩ := exists_homRep_eq_smul_of_braiding_eq_smul hq0 h Y n b
  exact ⟨q ^ m, by rw [norm_zpow, hq, one_zpow], hm⟩

/-- If the braiding of `X` with itself is the scalar zero, there is no nonzero morphism into a
tensor power `X^{⊗n}` with `n ≥ 2`: the scalar is the image of an invertible braid. -/
theorem eq_zero_of_braiding_eq_zero {X : C} (h : (β_ X X).hom = (0 : ℂ) • 𝟙 (X ⊗ X)) {Y : C}
    {n : ℕ} (f : Y ⟶ tensorPow X (n + 2)) : f = 0 := by
  have h1 := homRep_σ_of_braiding_eq_smul h Y (n + 1) 0
  have h2 : homRep ℂ Y X (n + 2) (Braid.BraidGroup.σ (n := n + 2) (0 : Fin (n + 1)))⁻¹ *
      homRep ℂ Y X (n + 2) (Braid.BraidGroup.σ (n := n + 2) (0 : Fin (n + 1))) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [h1, zero_smul, mul_zero] at h2
  exact (LinearMap.congr_fun h2 f).symm

/-- If the braiding of `X` with itself is a scalar, every irreducible subrepresentation of the
braid group in a space `Hom(Y, X^{⊗n})` is a line: the braid group acts by scalars. -/
theorem finrank_eq_one_of_isIrreducible_of_braiding_eq_smul {X : C} {q : ℂ}
    (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) (Y : C) (n : ℕ)
    (W : Subrepresentation (homRep ℂ Y X n)) (hW : W.toRepresentation.IsIrreducible) :
    Module.finrank ℂ W.toSubmodule = 1 := by
  by_cases hq : q = 0
  · rcases Nat.lt_or_ge n 2 with hn | hn
    · have := Braid.BraidGroup.subsingleton_of_le_one (n := n) (by omega)
      exact JonesRep.finrank_eq_one_of_isIrreducible_of_forall_eq_id
        (fun b => by rw [Subsingleton.elim b 1, map_one]; rfl) W hW
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1
        (JonesRep.toSubmodule_ne_bot_of_isIrreducible W hW)
      exact absurd (eq_zero_of_braiding_eq_zero (hq ▸ h) w) hw0
  · exact JonesRep.finrank_eq_one_of_isIrreducible_of_forall_eq_smul
      (fun b => (exists_homRep_eq_smul_of_braiding_eq_smul hq h Y n b).elim
        fun m hm => ⟨q ^ m, hm⟩) W hW

end Scalar

section Iso

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

omit [Preadditive C] [Linear ℂ C] in
/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_tensorUnit_self : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- Isomorphic objects have equivalent braid group representations on the spaces
`Hom(Y, X^{⊗n})`. -/
def homRepEquivOfIso (Y : C) {X X' : C} (e : X ≅ X') (n : ℕ) :
    (homRep ℂ Y X n).Equiv (homRep ℂ Y X' n) :=
  Representation.Equiv.mk
    { toFun := fun g => g ≫ tensorPowMap e.hom n
      map_add' := fun g g' => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c g => Linear.smul_comp _ _ _ _ _ _
      invFun := fun g => g ≫ tensorPowMap e.inv n
      left_inv := fun g => by
        change (g ≫ tensorPowMap e.hom n) ≫ tensorPowMap e.inv n = g
        rw [Category.assoc, ← tensorPowMap_comp, e.hom_inv_id, tensorPowMap_id, Category.comp_id]
      right_inv := fun g => by
        change (g ≫ tensorPowMap e.inv n) ≫ tensorPowMap e.hom n = g
        rw [Category.assoc, ← tensorPowMap_comp, e.inv_hom_id, tensorPowMap_id,
          Category.comp_id] }
    fun b => LinearMap.ext fun g => (homRep_comp_tensorPowMap ℂ Y e.hom n b g).symm

/-- Isomorphic objects `Y`, `Y'` give equivalent braid group representations on the spaces
`Hom(Y, X^{⊗n})` and `Hom(Y', X^{⊗n})`. -/
def homRepEquivOfIsoLeft {Y Y' : C} (e : Y ≅ Y') (X : C) (n : ℕ) :
    (homRep ℂ Y X n).Equiv (homRep ℂ Y' X n) :=
  Representation.Equiv.mk
    { toFun := fun g => e.inv ≫ g
      map_add' := fun g g' => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c g => Linear.comp_smul _ _ _ _ _ _
      invFun := fun g => e.hom ≫ g
      left_inv := fun g => by
        change e.hom ≫ e.inv ≫ g = g
        rw [e.hom_inv_id_assoc]
      right_inv := fun g => by
        change e.inv ≫ e.hom ≫ g = g
        rw [e.inv_hom_id_assoc] }
    fun b => LinearMap.ext fun g => (homRep_comp ℂ X n b e.inv g).symm

/-- Density from a model. Let `Y t` be simple objects that represent all simple objects up to
isomorphism, and let the representations of the braid groups on the spaces
`Hom(Y t, X^{⊗n})` be equivalent, from `N` strands on, to representations `ρ n t` whose closed
images contain the special unitary groups, with spaces of dimension at least two for
arbitrarily large `n`. Then irreducible subrepresentations other than lines occur in the spaces
`Hom(Z, X^{⊗n})`, `Z` simple, for arbitrarily large `n`, and from `N` strands on the closed
image of the braid group contains the special unitary group of every irreducible
subrepresentation of these spaces. -/
theorem exists_isIrreducible_and_closureContainsSU_of_equiv {ι : Type*} {V : ℕ → ι → Type*}
    [∀ n t, AddCommGroup (V n t)] [∀ n t, Module ℂ (V n t)]
    {ρ : ∀ n t, Representation ℂ (Braid.BraidGroup n) (V n t)} (X : C) (Y : ι → C)
    (hY : ∀ t, Simple (Y t)) (hs : ∀ Z : C, Simple Z → ∃ t, Nonempty (Z ≅ Y t)) {N : ℕ}
    (e : ∀ n, N ≤ n → ∀ t, Nonempty ((homRep ℂ (Y t) X n).Equiv (ρ n t)))
    (h1 : ∀ n, N ≤ n → ∀ t, JonesRep.ClosureContainsSU (ρ n t))
    (h2 : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∃ t, 2 ≤ Module.finrank ℂ (V n t)) :
    (∀ m : ℕ, ∃ n : ℕ, ∃ Z : C, Simple Z ∧ ∃ W : Subrepresentation (homRep ℂ Z X (m + n)),
      W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1) ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ Z : C, Simple Z →
      ∀ W : Subrepresentation (homRep ℂ Z X n), W.toRepresentation.IsIrreducible →
        JonesRep.ClosureContainsSU W.toRepresentation := by
  have hc : ∀ n, N ≤ n → ∀ t, JonesRep.ClosureContainsSU (homRep ℂ (Y t) X n) := fun n hn t => by
    obtain ⟨φ⟩ := e n hn t
    exact JonesRep.ClosureContainsSU.of_equiv φ.symm (h1 n hn t)
  refine ⟨(JonesRep.forall_exists_add_iff (P := fun n => ∃ Z : C, Simple Z ∧
    ∃ W : Subrepresentation (homRep ℂ Z X n), W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1)).2 fun m => ?_, N, fun n hn Z hZ W hW => ?_⟩
  · obtain ⟨n, hn, t, hdim⟩ := h2 (max m N)
    obtain ⟨φ⟩ := e n (le_trans (le_max_right _ _) hn) t
    exact ⟨n, le_trans (le_max_left _ _) hn, Y t, hY t,
      JonesRep.exists_isIrreducible_finrank_ne_one_of_closureContainsSU
        (hc n (le_trans (le_max_right _ _) hn) t)
        ((JonesRep.finrank_eq_of_equiv φ).symm ▸ hdim)⟩
  · obtain ⟨t, ⟨i⟩⟩ := hs Z hZ
    exact JonesRep.closureContainsSU_subrepresentation_of_equiv
      (homRepEquivOfIsoLeft i X n).symm
      (fun W' hW' => JonesRep.closureContainsSU_subrepresentation (hc n hn t) W' hW') W hW

/-- Composition before a morphism `r : A ⟶ A'` intertwines the braid group representations on
`Hom(A', X^{⊗n})` and on `Hom(A, X^{⊗n})`. -/
def homRepPrecomp {A A' : C} (r : A ⟶ A') (X : C) (n : ℕ) :
    Representation.IntertwiningMap (homRep ℂ A' X n) (homRep ℂ A X n) where
  toLinearMap := Linear.leftComp ℂ (tensorPow X n) r
  isIntertwining' := fun b => LinearMap.ext fun f => (homRep_comp ℂ X n b r f).symm

/-- If the identity of `X^{⊗n}` is a finite sum of morphisms through objects `Y j`, every
irreducible subrepresentation of the braid group in `End(X^{⊗n})` is equivalent to a
subrepresentation of one of the spaces `Hom(Y j, X^{⊗n})`. -/
theorem exists_equiv_subrepresentation_homRep_of_sum_comp_eq_id {X : C} {n : ℕ} {ι : Type*}
    [Fintype ι] {Y : ι → C} (f : ∀ j, Y j ⟶ tensorPow X n) (g : ∀ j, tensorPow X n ⟶ Y j)
    (hfg : ∑ j, g j ≫ f j = 𝟙 (tensorPow X n))
    (W : Subrepresentation (homRep ℂ (tensorPow X n) X n))
    (hW : W.toRepresentation.IsIrreducible) :
    ∃ (j : ι) (W' : Subrepresentation (homRep ℂ (Y j) X n)),
      Nonempty (W.toRepresentation.Equiv W'.toRepresentation) := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1
    (JonesRep.toSubmodule_ne_bot_of_isIrreducible W hW)
  obtain ⟨j, hj⟩ : ∃ j, f j ≫ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw0
    have h1 : 𝟙 (tensorPow X n) ≫ w = w := Category.id_comp w
    rw [← h1, ← hfg, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hcon j, Limits.comp_zero]
  obtain ⟨W', hW'⟩ := JonesRep.exists_equiv_subrepresentation_of_intertwiningMap
    (homRepPrecomp (f j) X n) W hW hw hj
  exact ⟨j, W', hW'⟩

/-- If the identity of `X^{⊗n}` is a finite sum of morphisms through simple objects `Y j`, every
irreducible subrepresentation of the braid group in a space `Hom(Z, X^{⊗n})`, `Z` simple, is
equivalent to a subrepresentation of `End(X^{⊗n})`: a nonzero morphism from `Z` to `X^{⊗n}`
has a retraction, by Schur's lemma. -/
theorem exists_equiv_subrepresentation_end_of_sum_comp_eq_id [Limits.HasKernels C] {X : C}
    {n : ℕ} {ι : Type*} [Fintype ι] {Y : ι → C} (hY : ∀ j, Simple (Y j))
    (f : ∀ j, Y j ⟶ tensorPow X n) (g : ∀ j, tensorPow X n ⟶ Y j)
    (hfg : ∑ j, g j ≫ f j = 𝟙 (tensorPow X n)) {Z : C} (hZ : Simple Z)
    (W : Subrepresentation (homRep ℂ Z X n)) (hW : W.toRepresentation.IsIrreducible) :
    ∃ W' : Subrepresentation (homRep ℂ (tensorPow X n) X n),
      Nonempty (W.toRepresentation.Equiv W'.toRepresentation) := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1
    (JonesRep.toSubmodule_ne_bot_of_isIrreducible W hW)
  obtain ⟨j, hj⟩ : ∃ j, w ≫ g j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw0
    have h1 : w ≫ 𝟙 (tensorPow X n) = w := Category.comp_id w
    rw [← h1, ← hfg, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hcon j, Limits.zero_comp]
  have := hY j
  have hiso : IsIso (w ≫ g j) := isIso_of_hom_simple hj
  have hr : w ≫ (g j ≫ inv (w ≫ g j)) = 𝟙 Z := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  refine JonesRep.exists_equiv_subrepresentation_of_intertwiningMap
    (homRepPrecomp (g j ≫ inv (w ≫ g j)) X n) W hW hw fun h0 => hw0 ?_
  have h2 : w ≫ ((g j ≫ inv (w ≫ g j)) ≫ w) = w := by
    rw [← Category.assoc, hr, Category.id_comp]
  have h3 : (g j ≫ inv (w ≫ g j)) ≫ w = 0 := h0
  rw [← h2, h3, Limits.comp_zero]

end Iso

section Retract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the first two factors exchanges two morphisms from the unit object. -/
theorem unitTensor_braidFirst {X Y : C} (f g : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ Y) :
    ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h)))) ≫ (braidFirst X Y).hom =
      (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ h))) := by
  have h1 : ∀ a b : 𝟙_ C ⟶ X, a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (b ⊗ₘ h)) =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (a ⊗ₘ (b ⊗ₘ h)) := fun a b => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1 f g, h1 g f, braidFirst_hom]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality, braiding_tensorUnit_self, Category.id_comp,
    associator_naturality, Iso.inv_hom_id_assoc]

variable {X : C} (ι : Fin 2 → (𝟙_ C ⟶ X))

/-- The morphism `ι 0 ⊗ ⋯ ⊗ ι 0` from the unit object to `X^{⊗n}`. -/
def vacHom : (n : ℕ) → (𝟙_ C ⟶ tensorPow X n)
  | 0 => 𝟙 _
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom n)

/-- The morphism from the unit object to `X^{⊗n}` with `ι 1` in the factor `i` and `ι 0` in
the other factors. -/
def oneHom : (n : ℕ) → Fin n → (𝟙_ C ⟶ tensorPow X n)
  | 0, i => i.elim0
  | n + 1, i =>
    Fin.cases ((λ_ (𝟙_ C)).inv ≫ (ι 1 ⊗ₘ vacHom ι n))
      (fun j => (λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ oneHom n j)) i

omit [BraidedCategory C] in
/-- The vacuum of `n + 1` factors is `ι 0` next to that of `n` factors. -/
theorem vacHom_succ (n : ℕ) : vacHom ι (n + 1) = (λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom ι n) := rfl

omit [BraidedCategory C] in
/-- The state with `ι 1` in the first factor is `ι 1` next to the vacuum. -/
theorem oneHom_zero (n : ℕ) :
    oneHom ι (n + 1) 0 = (λ_ (𝟙_ C)).inv ≫ (ι 1 ⊗ₘ vacHom ι n) := rfl

omit [BraidedCategory C] in
/-- The state with `ι 1` in a later factor is `ι 0` next to the state of the remaining factors. -/
theorem oneHom_succ (n : ℕ) (j : Fin n) :
    oneHom ι (n + 1) j.succ = (λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ oneHom ι n j) := rfl

/-- The generators of the braid group fix `ι 0 ⊗ ⋯ ⊗ ι 0`. -/
theorem vacHom_gen : ∀ (n : ℕ) (j : Fin n), vacHom ι (n + 1) ≫ (gen X n j).hom = vacHom ι (n + 1)
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      rw [gen_zero, vacHom_succ, vacHom_succ]
      exact unitTensor_braidFirst (ι 0) (ι 0) (vacHom ι n)
    | succ j =>
      rw [gen_succ, vacHom_succ]
      change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom ι (n + 1))) ≫ X ◁ (gen X n j).hom = _
      rw [Category.assoc, tensorHom_comp_whiskerLeft, vacHom_gen n j]

/-- The generator `j` of the braid group exchanges the morphisms with `ι 1` in the factors
`j` and `j + 1` and fixes the others. -/
theorem oneHom_gen : ∀ (n : ℕ) (j : Fin n) (i : Fin (n + 1)),
    oneHom ι (n + 1) i ≫ (gen X n j).hom = oneHom ι (n + 1) (Equiv.swap j.castSucc j.succ i)
  | 0, j, _ => j.elim0
  | n + 1, j, i => by
    induction j using Fin.cases with
    | zero =>
      rw [gen_zero]
      induction i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, Equiv.swap_apply_left, oneHom_zero, vacHom_succ, oneHom_succ,
          oneHom_zero]
        exact unitTensor_braidFirst (ι 1) (ι 0) (vacHom ι n)
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Equiv.swap_apply_right, oneHom_zero, vacHom_succ, oneHom_succ,
            oneHom_zero]
          exact unitTensor_braidFirst (ι 0) (ι 1) (vacHom ι n)
        | succ i =>
          have hs : Equiv.swap (Fin.castSucc (0 : Fin (n + 1))) (Fin.succ 0) i.succ.succ =
              i.succ.succ :=
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
          rw [hs, oneHom_succ, oneHom_succ]
          exact unitTensor_braidFirst (ι 0) (ι 0) (oneHom ι n i)
    | succ j =>
      rw [gen_succ]
      change _ ≫ X ◁ (gen X n j).hom = _
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_of_ne_of_ne, oneHom_zero, Category.assoc,
          tensorHom_comp_whiskerLeft, vacHom_gen]
        · rw [← Fin.succ_castSucc]
          exact (Fin.succ_ne_zero _).symm
        · exact (Fin.succ_ne_zero _).symm
      | succ i =>
        rw [oneHom_succ, Category.assoc, tensorHom_comp_whiskerLeft, oneHom_gen n j i,
          ← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply, oneHom_succ]

end Retract

section Functionals

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {X : C} (ι : Fin 2 → (𝟙_ C ⟶ X)) (π : Fin 2 → (X ⟶ 𝟙_ C))

/-- The morphism `π 0 ⊗ ⋯ ⊗ π 0` from `X^{⊗n}` to the unit object. -/
def covacHom : (n : ℕ) → (tensorPow X n ⟶ 𝟙_ C)
  | 0 => 𝟙 _
  | n + 1 => (π 0 ⊗ₘ covacHom n) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism from `X^{⊗n}` to the unit object with `π 1` in the factor `i` and `π 0` in
the other factors. -/
def cooneHom : (n : ℕ) → Fin n → (tensorPow X n ⟶ 𝟙_ C)
  | 0, i => i.elim0
  | n + 1, i =>
    Fin.cases ((π 1 ⊗ₘ covacHom π n) ≫ (λ_ (𝟙_ C)).hom)
      (fun j => (π 0 ⊗ₘ cooneHom n j) ≫ (λ_ (𝟙_ C)).hom) i

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Tensor products of morphisms out of and into the unit compose factor by factor. -/
theorem unitTensor_comp {Y Z : C} (f : 𝟙_ C ⟶ Y) (g : 𝟙_ C ⟶ Z) (p : Y ⟶ 𝟙_ C) (q : Z ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ≫ (p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ ((f ≫ p) ⊗ₘ (g ≫ q)) ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc]

variable (h : ∀ a b, ι a ≫ π b = if a = b then 𝟙 (𝟙_ C) else 0)

include h

omit [MonoidalPreadditive C] in
/-- The vacuum followed by the covacuum is the identity. -/
theorem vacHom_covacHom : ∀ n : ℕ, vacHom ι n ≫ covacHom π n = 𝟙 (𝟙_ C)
  | 0 => Category.comp_id _
  | n + 1 => by
    change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom ι n)) ≫ (π 0 ⊗ₘ covacHom π n) ≫ (λ_ (𝟙_ C)).hom = _
    rw [unitTensor_comp, h, if_pos rfl, vacHom_covacHom n, id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id]

/-- The vacuum followed by a one-state covector is zero. -/
theorem vacHom_cooneHom : ∀ (n : ℕ) (j : Fin n), vacHom ι n ≫ cooneHom π n j = 0
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom ι n)) ≫ (π 1 ⊗ₘ covacHom π n) ≫
        (λ_ (𝟙_ C)).hom = _
      rw [unitTensor_comp, h, if_neg (by decide), MonoidalPreadditive.zero_tensor, Limits.zero_comp,
        Limits.comp_zero]
    | succ j =>
      change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ vacHom ι n)) ≫ (π 0 ⊗ₘ cooneHom π n j) ≫
        (λ_ (𝟙_ C)).hom = _
      rw [unitTensor_comp, vacHom_cooneHom n j, MonoidalPreadditive.tensor_zero, Limits.zero_comp,
        Limits.comp_zero]

/-- The one-states and the one-state covectors are dual to each other. -/
theorem oneHom_cooneHom : ∀ (n : ℕ) (i j : Fin n),
    oneHom ι n i ≫ cooneHom π n j = if i = j then 𝟙 (𝟙_ C) else 0
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        change ((λ_ (𝟙_ C)).inv ≫ (ι 1 ⊗ₘ vacHom ι n)) ≫ (π 1 ⊗ₘ covacHom π n) ≫
          (λ_ (𝟙_ C)).hom = _
        rw [unitTensor_comp, h, if_pos rfl, vacHom_covacHom ι π h n, id_tensorHom_id,
          Category.id_comp, Iso.inv_hom_id, if_pos rfl]
      | succ j =>
        change ((λ_ (𝟙_ C)).inv ≫ (ι 1 ⊗ₘ vacHom ι n)) ≫ (π 0 ⊗ₘ cooneHom π n j) ≫
          (λ_ (𝟙_ C)).hom = _
        rw [unitTensor_comp, vacHom_cooneHom ι π h n j, MonoidalPreadditive.tensor_zero,
          Limits.zero_comp, Limits.comp_zero, if_neg (Fin.succ_ne_zero j).symm]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ oneHom ι n i)) ≫ (π 1 ⊗ₘ covacHom π n) ≫
          (λ_ (𝟙_ C)).hom = _
        rw [unitTensor_comp, h, if_neg (by decide), MonoidalPreadditive.zero_tensor,
          Limits.zero_comp, Limits.comp_zero, if_neg (Fin.succ_ne_zero i)]
      | succ j =>
        change ((λ_ (𝟙_ C)).inv ≫ (ι 0 ⊗ₘ oneHom ι n i)) ≫ (π 0 ⊗ₘ cooneHom π n j) ≫
          (λ_ (𝟙_ C)).hom = _
        rw [unitTensor_comp, h, if_pos rfl, oneHom_cooneHom n i j]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos (congrArg Fin.succ hij), id_tensorHom_id, Category.id_comp,
            Iso.inv_hom_id]
        · rw [if_neg hij, if_neg fun h' => hij (Fin.succ_injective _ h'),
            MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero]

end Functionals

section Permutation

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] {X : C} (ι : Fin 2 → (𝟙_ C ⟶ X))
  (π : Fin 2 → (X ⟶ 𝟙_ C))

/-- The linear map from `ℂ^n` to `Hom(𝟙, X^{⊗n})` that sends the coordinate vector `i` to the
morphism with `ι 1` in the factor `i` and `ι 0` in the other factors. -/
def permHom (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (𝟙_ C ⟶ tensorPow X n) :=
  ∑ i, (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ).smulRight (oneHom ι n i)

omit [MonoidalPreadditive C] [BraidedCategory C] in
/-- The map `permHom` sends coefficients to the combination of the one-states. -/
theorem permHom_apply (n : ℕ) (c : Fin n → ℂ) : permHom ι n c = ∑ i, c i • oneHom ι n i := by
  simp [permHom]

omit [BraidedCategory C] in
/-- The coordinates are recovered by the dual morphisms. -/
theorem permHom_comp_cooneHom (h : ∀ a b, ι a ≫ π b = if a = b then 𝟙 (𝟙_ C) else 0) (n : ℕ)
    (c : Fin n → ℂ) (j : Fin n) : permHom ι n c ≫ cooneHom π n j = c j • 𝟙 (𝟙_ C) := by
  rw [permHom_apply, Preadditive.sum_comp]
  simp only [Linear.smul_comp, oneHom_cooneHom ι π h]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro i _ hij
    rw [if_neg hij, smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [BraidedCategory C] in
/-- The map `permHom` is injective when the identity of the unit object is not zero. -/
theorem permHom_injective (h : ∀ a b, ι a ≫ π b = if a = b then 𝟙 (𝟙_ C) else 0)
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (n : ℕ) : Function.Injective (permHom (X := X) ι n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext j
  have hj := permHom_comp_cooneHom ι π h n c j
  rw [hc, Limits.zero_comp] at hj
  exact (smul_eq_zero.1 hj.symm).resolve_right h1

omit [MonoidalPreadditive C] in
/-- The map `permHom` intertwines the permutation representation of the braid group with its
representation on `Hom(𝟙, X^{⊗n})`. -/
theorem permHom_permRep (n : ℕ) (b : Braid.BraidGroup n) (c : Fin n → ℂ) :
    permHom ι n (JonesRep.permRep n b c) = homRep ℂ (𝟙_ C) X n b (permHom ι n c) := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hb using Subgroup.closure_induction generalizing c with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain _ | n := n
    · exact j.elim0
    · rw [homRep_apply, rep_σ, permHom_apply, permHom_apply, Preadditive.sum_comp]
      simp only [Linear.smul_comp, oneHom_gen, JonesRep.permRep_apply]
      have hperm : Braid.BraidGroup.toPerm (n + 1) (Braid.BraidGroup.σ (n := n + 1) j) =
          Equiv.swap j.castSucc j.succ := Braid.BraidGroup.toPerm_σ_eq_swap (n := n + 1) j
      rw [hperm, Equiv.swap_inv]
      exact ((Equiv.sum_comp (Equiv.swap j.castSucc j.succ)
        (fun i => c i • oneHom ι (n + 1) (Equiv.swap j.castSucc j.succ i))).symm.trans
        (Finset.sum_congr rfl fun i _ => by rw [Equiv.swap_apply_self])).symm
  | one => rw [map_one, map_one]; rfl
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]
  | inv x _ hx =>
    have h2 := hx (JonesRep.permRep n x⁻¹ c)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h2
    rw [h2, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- If two copies of the unit object are a retract of `X` and the identity of the unit object
is not zero, then for `n ≥ 3` the space `Hom(𝟙, X^{⊗n})` has an irreducible subrepresentation
of the braid group of dimension at least two that does not satisfy `ClosureContainsSU`: a copy
of the vectors of `ℂ^n` with coordinate sum zero, on which the braid group acts through the
symmetric group. -/
theorem exists_subrepresentation_not_closureContainsSU
    (h : ∀ a b, ι a ≫ π b = if a = b then 𝟙 (𝟙_ C) else 0) (h1 : 𝟙 (𝟙_ C) ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ W : Subrepresentation (homRep ℂ (𝟙_ C) X n), W.toRepresentation.IsIrreducible ∧
      2 ≤ Module.finrank ℂ W.toSubmodule ∧
      ¬ JonesRep.ClosureContainsSU W.toRepresentation := by
  let f : Representation.IntertwiningMap (JonesRep.sumZero n).toRepresentation
      (homRep ℂ (𝟙_ C) X n) :=
    { toLinearMap := permHom ι n ∘ₗ (JonesRep.sumZero n).toSubmodule.subtype
      isIntertwining' := fun b => LinearMap.ext fun c => permHom_permRep ι n b c }
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (permHom_injective ι π h h1 n hxy)
  have e := JonesRep.equivRangeOfInjective f hf
  have h2 : 2 ≤ Module.finrank ℂ (JonesRep.sumZero n).toSubmodule :=
    le_trans (by omega) (JonesRep.le_finrank_sumZero n)
  exact ⟨f.range, JonesRep.isIrreducible_of_equiv e (JonesRep.isIrreducible_sumZero (by omega)),
    h2.trans_eq (JonesRep.finrank_eq_of_equiv e),
    fun hW => JonesRep.not_closureContainsSU_sumZero hn
      (JonesRep.ClosureContainsSU.of_equiv e.symm hW)⟩

end Permutation

section FewStrands

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- On at most one strand the braid group is trivial, so every irreducible subrepresentation of
a space `Hom(Y, X^{⊗n})` is a line and satisfies `ClosureContainsSU`. -/
theorem closureContainsSU_subrepresentation_homRep_of_le_one (Y X : C) {n : ℕ} (hn : n ≤ 1)
    (W : Subrepresentation (homRep ℂ Y X n)) (hW : W.toRepresentation.IsIrreducible) :
    JonesRep.ClosureContainsSU W.toRepresentation := by
  have := Braid.BraidGroup.subsingleton_of_le_one hn
  exact JonesRep.closureContainsSU_subrepresentation_of_forall_eq_id
    (fun b => by rw [Subsingleton.elim b 1, map_one]; rfl) W hW

end FewStrands

section SumUnit

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- If the identity of `X` is a finite sum of morphisms through the unit object, so is the
identity of every tensor power of `X`. -/
theorem exists_sum_comp_eq_id_tensorPow {α : Type} [Fintype α] {X : C} (ι : α → (𝟙_ C ⟶ X))
    (π : α → (X ⟶ 𝟙_ C)) (h : ∑ a, π a ≫ ι a = 𝟙 X) :
    ∀ n : ℕ, ∃ (β : Type) (_ : Fintype β) (f : β → (𝟙_ C ⟶ tensorPow X n))
      (g : β → (tensorPow X n ⟶ 𝟙_ C)), ∑ j, g j ≫ f j = 𝟙 (tensorPow X n)
  | 0 => by
    refine ⟨Unit, inferInstance, fun _ => 𝟙 (𝟙_ C), fun _ => 𝟙 (𝟙_ C), ?_⟩
    change ∑ _j : Unit, 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    rw [Fintype.sum_unique, Category.comp_id]
  | n + 1 => by
    obtain ⟨β, _, f, g, hfg⟩ := exists_sum_comp_eq_id_tensorPow ι π h n
    refine ⟨α × β, inferInstance, fun p => (λ_ (𝟙_ C)).inv ≫ (ι p.1 ⊗ₘ f p.2),
      fun p => (π p.1 ⊗ₘ g p.2) ≫ (λ_ (𝟙_ C)).hom, ?_⟩
    change ∑ p : α × β, ((π p.1 ⊗ₘ g p.2) ≫ (λ_ (𝟙_ C)).hom) ≫
      ((λ_ (𝟙_ C)).inv ≫ (ι p.1 ⊗ₘ f p.2)) = 𝟙 (X ⊗ tensorPow X n)
    have h1 : ∀ p : α × β, ((π p.1 ⊗ₘ g p.2) ≫ (λ_ (𝟙_ C)).hom) ≫
        ((λ_ (𝟙_ C)).inv ≫ (ι p.1 ⊗ₘ f p.2)) = (π p.1 ≫ ι p.1) ⊗ₘ (g p.2 ≫ f p.2) := fun p => by
      rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    have h2 : ∀ a : α, ∑ j, (π a ≫ ι a) ⊗ₘ (g j ≫ f j) = (π a ≫ ι a) ⊗ₘ 𝟙 (tensorPow X n) :=
      fun a => by rw [← tensor_sum, hfg]
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← sum_tensor, h]
    exact id_tensorHom_id X (tensorPow X n)

end SumUnit

section Plane

/-- The unit object of the category of complex vector spaces, the line `ℂ`, is simple. -/
theorem simple_tensorUnit_moduleCat : Simple (𝟙_ (ModuleCat.{0} ℂ)) :=
  inferInstanceAs (Simple (ModuleCat.of ℂ ℂ))

/-- For `n ≥ 3` the braid group `B_n` acting on `Hom(ℂ, (ℂ²)^{⊗n})` in the symmetric category of
complex vector spaces has an irreducible subrepresentation of dimension at least two that does
not satisfy `ClosureContainsSU`: the two coordinate vectors make two copies of the unit object
a retract of the plane. -/
theorem exists_subrepresentation_plane {n : ℕ} (hn : 3 ≤ n) :
    ∃ W : Subrepresentation
        (homRep ℂ (𝟙_ (ModuleCat.{0} ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ)) n),
      W.toRepresentation.IsIrreducible ∧ 2 ≤ Module.finrank ℂ W.toSubmodule ∧
        ¬ JonesRep.ClosureContainsSU W.toRepresentation := by
  have := simple_tensorUnit_moduleCat
  refine exists_subrepresentation_not_closureContainsSU (C := ModuleCat.{0} ℂ)
    (fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (Fin 2 → ℂ) (Pi.single a 1)))
    (fun b => ModuleCat.ofHom (LinearMap.proj b)) (fun a b => ?_)
    (id_nonzero (𝟙_ (ModuleCat.{0} ℂ))) hn
  ext
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- The identity of the plane `ℂ²` is the sum of its two coordinate projections followed by
the inclusions of the coordinate lines. -/
theorem sum_comp_eq_id_plane :
    ∑ a : Fin 2, ModuleCat.ofHom (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a) ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (Fin 2 → ℂ) (Pi.single a 1)) =
      𝟙 (ModuleCat.of ℂ (Fin 2 → ℂ)) := by
  ext v x
  fin_cases v <;> fin_cases x <;> simp

/-- The identity of every tensor power of the plane `ℂ²` is a finite sum of morphisms through
the unit object, the line `ℂ`. -/
theorem exists_sum_comp_eq_id_tensorPow_plane (n : ℕ) :
    ∃ (β : Type) (_ : Fintype β)
      (f : β → (𝟙_ (ModuleCat.{0} ℂ) ⟶ tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n))
      (g : β → (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n ⟶ 𝟙_ (ModuleCat.{0} ℂ))),
      ∑ j, g j ≫ f j = 𝟙 (tensorPow (ModuleCat.of ℂ (Fin 2 → ℂ)) n) :=
  exists_sum_comp_eq_id_tensorPow (C := ModuleCat.{0} ℂ)
    (fun a : Fin 2 => ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (Fin 2 → ℂ) (Pi.single a 1)))
    (fun a => ModuleCat.ofHom (LinearMap.proj a)) sum_comp_eq_id_plane n

end Plane

section PathModel

open JonesRep

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- A path basis identifies a space of morphisms with a sector of the path model. Let `V` be
an object with an exact pairing with itself whose braiding is of Kauffman bracket form
`A⁻¹ + A U` for the number `A = kauffmanA r` of the path model, and let a linear equivalence
from the functions on the walks of `n + 1` steps from `1` to `ℓ` to `Hom(W, V^{⊗(n+1)})` carry
the Temperley–Lieb matrix at the sites `k, k + 1, k + 2` to composition with the
Temperley–Lieb generator `U_i`, `k + 1 + i = n`. Then the representation of the braid group on
`Hom(W, V^{⊗(n+1)})` is equivalent to the sector `ℓ` of the path model. -/
theorem nonempty_equiv_sectorRep {V : C} [ExactPairing V V] {r : ℕ} {A : ℂ}
    (hA : A = (kauffmanA r)⁻¹)
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (W : C) (n ℓ : ℕ)
    (e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ⟶ tensorPow V (n + 1)))
    (he : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
      e v ≫ tl V n i =
        e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) :
    Nonempty ((homRep ℂ W V (n + 1)).Equiv (sectorRep r (n + 1) ℓ)) := by
  refine (nonempty_equiv_of_generators_rev (ρ := sectorRep r (n + 1) ℓ)
    (ρ' := homRep ℂ W V (n + 1)) e fun j v => ?_).map Representation.Equiv.symm
  have hj := he (Fin.rev j) j (by rw [Fin.val_rev]; omega) v
  rw [sectorRep_σ, Matrix.toLin'_apply, braidMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul, map_smul, ← hj]
  rw [homRep_σ_eq hβ, hA, inv_inv]
  exact add_comm _ _

end PathModel

end BraidRep

namespace GradedLines

open CategoryTheory MonoidalCategory

universe u w

section Field

variable {A : Type u} [AddCommMonoid A] {k : Type w} [Field k] {χ : A →+ A →+ Additive kˣ}

/-- Over a field every graded line is a simple object, as an instance. -/
instance Lines.instSimple (Y : Lines χ) : Simple Y :=
  Lines.simple_of_field Y

/-- Between graded lines of equal degree there is a nonzero morphism. -/
theorem Lines.exists_hom_ne_zero {X Y : Lines χ} (h : X.deg = Y.deg) : ∃ f : X ⟶ Y, f ≠ 0 :=
  ⟨Lines.ofScalar h 1, fun h0 => one_ne_zero (α := k) (congrArg Lines.scalar h0)⟩

end Field

section Ring

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k] {χ : A →+ A →+ Additive kˣ}

/-- The braiding of a graded line with itself is the scalar `χ(a, a)`. -/
theorem Lines.braiding_self_hom (X : Lines χ) :
    (β_ X X).hom = (braidUnit χ X.deg X.deg : k) • 𝟙 (X ⊗ X) :=
  Lines.hom_ext (by rw [Lines.scalar_braiding_hom, Lines.scalar_smul, Lines.scalar_id, mul_one])

end Ring

end GradedLines
