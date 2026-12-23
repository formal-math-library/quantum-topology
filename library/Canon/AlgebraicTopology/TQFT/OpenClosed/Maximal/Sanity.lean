import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.FDRep

open CategoryTheory CategoryTheory.Idempotents
open scoped CategoryTheory.Idempotents.Karoubi

noncomputable section

universe u v w

namespace MaximalSanity

/-- Boundary conditions `B₀`, every `O_ab = K`, product multiplication, `θ_a = c a • id`. -/
abbrev lineSector (K : Type) [Field K] (B₀ : Type) (c : B₀ → K) (hc : ∀ a, c a ≠ 0) :
    OpenSectorAlgebra.{0} K B₀ where
  O _ _ := K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul K K
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace a := c a • LinearMap.id
  finite _ := inferInstance
  nondegenerate a :=
    ⟨fun x hx => by simpa [hc a] using hx 1, fun y hy => by simpa [hc a] using hy 1⟩

/-- `Bool`, `θ_true = 1·`, `θ_false = 2·`. -/
abbrev unevenSector : OpenSectorAlgebra.{0} ℚ Bool :=
  lineSector ℚ Bool (fun b => if b then 1 else 2) fun b => by cases b <;> norm_num

/-- One boundary condition, `O = ℚ`, `θ = id`. -/
abbrev unitSector : OpenSectorAlgebra.{0} ℚ Unit :=
  lineSector ℚ Unit (fun _ => 1) fun _ => one_ne_zero

/-- The boundary conditions `true`, `false` of `unevenSector` and `()` of `unitSector`, typed as
objects of `B` (not of the preorder categories on `Bool` and `Unit`). -/
abbrev bTrue : unevenSector.BoundaryCondition := true

@[inherit_doc bTrue] abbrev bFalse : unevenSector.BoundaryCondition := false

@[inherit_doc bTrue] abbrev pt : unitSector.BoundaryCondition := ()

/-- No boundary conditions. -/
abbrev emptySector : OpenSectorAlgebra.{0} ℚ Empty :=
  lineSector ℚ Empty Empty.elim fun a => a.elim

/-- The trivial representation of a finite group `G` over `ℂ`: `End = ℂ`, `θ = |G|⁻¹ tr`. -/
abbrev repSector (G : Type) [Group G] [Fintype G] : OpenSectorAlgebra.{0} ℂ Unit :=
  lineSector ℂ Unit (fun _ => (Fintype.card G : ℂ)⁻¹)
    fun _ => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- One boundary condition with `O = 0`. -/
abbrev zeroSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := PUnit
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := 0
  one _ := PUnit.unit
  mul_assoc _ _ _ _ _ _ _ := rfl
  one_mul _ _ _ := rfl
  mul_one _ _ _ := rfl
  trace _ := 0
  finite _ := inferInstance
  nondegenerate _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- For constant `θ = k ·` (`k ≠ 0`), `θ` is a Calabi–Yau trace on `lineSector`. -/
def lineCalabiYau (K : Type) [Field K] (B₀ : Type) (k : K) (hk : k ≠ 0) :
    CalabiYauTrace K (lineSector K B₀ (fun _ => k) fun _ => hk).BoundaryCondition where
  trace X := (lineSector K B₀ (fun _ => k) fun _ => hk).trace X
  trace_comp f g := by
    change k • LinearMap.mul K K g f = k • LinearMap.mul K K f g
    rw [LinearMap.mul_apply', LinearMap.mul_apply', mul_comm g]
  isPerfPair X Y := by
    have : FiniteDimensional K (X ⟶ Y) := (inferInstance : FiniteDimensional K K)
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
      ((injective_iff_map_eq_zero _).2 fun g hg => ?_)
    · have h := LinearMap.congr_fun hf ((1 : K) : Y ⟶ X)
      change k • LinearMap.mul K K (1 : K) f = 0 at h
      simpa [hk] using h
    · have h := LinearMap.congr_fun hg ((1 : K) : X ⟶ Y)
      change k • LinearMap.mul K K g (1 : K) = 0 at h
      simpa [hk] using h

/-- The trivial representation of a finite group `G`, with `θ(φ) = |G|⁻¹ tr φ`, carries a
Calabi–Yau trace.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem repSector_calabiYau (G : Type) [Group G] [Fintype G] :
    ∃ T : CalabiYauTrace ℂ (repSector G).BoundaryCondition,
      ∀ X, T.trace X = (repSector G).trace X :=
  ⟨lineCalabiYau ℂ Unit (Fintype.card G : ℂ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)), fun _ => rfl⟩

/-- Non-instance: `θ_true = 1·`, `θ_false = 2·` on `O_ab = ℚ` is not cyclic
(`θ_true(1 ≫ 1) = 1 ≠ 2 = θ_false(1 ≫ 1)`), although every pairing is perfect.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem unevenSector_not_calabiYau :
    ¬ ∃ T : CalabiYauTrace ℚ unevenSector.BoundaryCondition,
      ∀ X, T.trace X = unevenSector.trace X := by
  rintro ⟨T, hT⟩
  have h := T.trace_comp (X := bTrue) (Y := bFalse) ((1 : ℚ) : bTrue ⟶ bFalse)
    ((1 : ℚ) : bFalse ⟶ bTrue)
  rw [hT, hT] at h
  change (1 : ℚ) • LinearMap.mul ℚ ℚ (1 : ℚ) 1 = (2 : ℚ) • LinearMap.mul ℚ ℚ (1 : ℚ) 1 at h
  norm_num at h

/-- Two boundary conditions, every `O_ab = ℚ`, `θ = id`. -/
abbrev codiscreteSector : OpenSectorAlgebra.{0} ℚ Bool :=
  lineSector ℚ Bool (fun _ => 1) fun _ => one_ne_zero

/-- Instance with two objects and nonzero off-diagonal homs: on `codiscreteSector`
(`O_ab = ℚ` for all `a, b ∈ Bool`), `θ = id` is a Calabi–Yau trace, and every `Hom(a, b)`,
`a ≠ b` included, is nonzero.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem codiscreteSector_calabiYau :
    (∃ T : CalabiYauTrace ℚ codiscreteSector.BoundaryCondition,
      ∀ X, T.trace X = codiscreteSector.trace X) ∧
      ∀ a b : codiscreteSector.BoundaryCondition, ∃ f : a ⟶ b, f ≠ 0 :=
  ⟨⟨lineCalabiYau ℚ Bool 1 one_ne_zero, fun _ => rfl⟩,
    fun _ _ => ⟨(1 : ℚ), one_ne_zero (α := ℚ)⟩⟩

/-- `O_ab ⊆ ℚ` for `triSector`: zero for `(a, b) = (false, true)`, all of `ℚ` otherwise. -/
def triSpace (a b : Bool) : Submodule ℚ ℚ := if a = false ∧ b = true then ⊥ else ⊤

theorem mem_triSpace {a b : Bool} (h : ¬ (a = false ∧ b = true)) (x : ℚ) :
    x ∈ triSpace a b := by
  simp [triSpace, h]

theorem triSpace_mul_mem (a b c : Bool) (x : triSpace a b) (y : triSpace b c) :
    (x : ℚ) * y ∈ triSpace a c := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  cases a <;> cases b <;> cases c <;> simp only [triSpace] at hx hy ⊢ <;> simp_all

/-- The product `O_ab × O_bc → O_ac` of `triSector`, the product of `ℚ`. -/
def triMul (a b c : Bool) : triSpace a b →ₗ[ℚ] triSpace b c →ₗ[ℚ] triSpace a c :=
  LinearMap.mk₂ ℚ (fun x y => ⟨x * y, triSpace_mul_mem a b c x y⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))

/-- Two boundary conditions, `O_aa = ℚ`, `O_{true,false} = ℚ`, `O_{false,true} = 0`, `θ = id`:
`Hom(false, true) = ℚ` and `Hom(true, false) = 0`. -/
abbrev triSector : OpenSectorAlgebra.{0} ℚ Bool where
  O a b := triSpace a b
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul := triMul
  one _ := ⟨1, mem_triSpace (by simp) 1⟩
  mul_assoc _ _ _ _ x y z := Subtype.ext (mul_assoc (x : ℚ) y z)
  one_mul _ _ x := Subtype.ext (one_mul (x : ℚ))
  mul_one _ _ x := Subtype.ext (mul_one (x : ℚ))
  trace a := (triSpace a a).subtype
  finite _ := inferInstance
  nondegenerate _ := by
    refine ⟨fun x hx => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · have h := hx ⟨1, mem_triSpace (by simp) 1⟩
      change (x : ℚ) * 1 = 0 at h
      simpa using h
    · have h := hy ⟨1, mem_triSpace (by simp) 1⟩
      change 1 * (y : ℚ) = 0 at h
      simpa using h

/-- Non-instance: on `triSector`, `θ = id` is cyclic and its pairing on every `End(a) = ℚ` is
perfect, but `Hom(false, true) × Hom(true, false) = ℚ × 0 → ℚ` is not perfect.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem triSector_not_calabiYau :
    ¬ ∃ T : CalabiYauTrace ℚ triSector.BoundaryCondition,
      ∀ X, T.trace X = triSector.trace X := by
  rintro ⟨T, -⟩
  let X : triSector.BoundaryCondition := false
  let Y : triSector.BoundaryCondition := true
  have := T.isPerfPair X Y
  have hinj := (LinearMap.IsPerfPair.bijective_left
    ((Linear.comp (S := ℚ) X Y X).compr₂ (T.trace X))).1
  have h0 : ∀ g : Y ⟶ X, g = 0 := fun g => by
    have hg := (show triSpace false true from g).2
    exact Subtype.ext ((Submodule.mem_bot ℚ).1 (by simpa [triSpace] using hg))
  have h1 : (⟨1, mem_triSpace (by simp) 1⟩ : X ⟶ Y) = 0 :=
    hinj (LinearMap.ext fun g => by simp [h0 g])
  exact one_ne_zero (congrArg Subtype.val h1)

section FDRep

variable {G : Type} [Group G]

/-- The underlying linear map of a morphism of `FDRep ℂ G`, as a `ℂ`-linear map of hom spaces. -/
def fdRepHomLinear (X Y : FDRep ℂ G) : (X ⟶ Y) →ₗ[ℂ] (X →ₗ[ℂ] Y) where
  toFun f := f.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fdRepHomLinear_comp {X Y Z : FDRep ℂ G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fdRepHomLinear X Z (f ≫ g) = fdRepHomLinear Y Z g ∘ₗ fdRepHomLinear X Y f := rfl

theorem fdRepHomLinear_injective (X Y : FDRep ℂ G) : Function.Injective (fdRepHomLinear X Y) :=
  fun _ _ h => Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext h))

theorem fdRepHomLinear_comm {X Y : FDRep ℂ G} (f : X ⟶ Y) (s : G) :
    fdRepHomLinear X Y f ∘ₗ X.ρ s = Y.ρ s ∘ₗ fdRepHomLinear X Y f :=
  congrArg (fun φ => φ.hom.hom) (f.comm s)

/-- The morphism of `FDRep ℂ G` given by a `G`-equivariant linear map. -/
def fdRepHomMk {X Y : FDRep ℂ G} (φ : X →ₗ[ℂ] Y) (h : ∀ s, φ ∘ₗ X.ρ s = Y.ρ s ∘ₗ φ) :
    X ⟶ Y :=
  ⟨InducedCategory.homMk (ModuleCat.ofHom φ), fun s => by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    exact h s⟩

theorem fdRep_ρ_mul_apply (X : FDRep ℂ G) (a b : G) (v : X) :
    X.ρ a (X.ρ b v) = X.ρ (a * b) v := by
  rw [map_mul]; rfl

/-- The (unnormalised) `G`-average `Σ_s ρ_Y(s) ∘ φ ∘ ρ_X(s⁻¹)` of a linear map `φ : X → Y`. -/
def fdRepAverage [Fintype G] {X Y : FDRep ℂ G} (φ : X →ₗ[ℂ] Y) : X →ₗ[ℂ] Y :=
  ∑ s, Y.ρ s ∘ₗ φ ∘ₗ X.ρ s⁻¹

theorem fdRepAverage_comm [Fintype G] {X Y : FDRep ℂ G} (φ : X →ₗ[ℂ] Y) (t : G) :
    fdRepAverage φ ∘ₗ X.ρ t = Y.ρ t ∘ₗ fdRepAverage φ := by
  ext v
  simp only [fdRepAverage, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft t)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Equiv.coe_mulLeft, fdRep_ρ_mul_apply, fdRep_ρ_mul_apply,
    show (t * u)⁻¹ * t = u⁻¹ by group]

/-- Every nonzero `f : X ⟶ Y` in `FDRep ℂ G` has a `g : Y ⟶ X` with `tr (g ∘ f) ≠ 0`. -/
theorem fdRep_exists_trace_ne_zero [Fintype G] {X Y : FDRep ℂ G} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, LinearMap.trace ℂ X (fdRepHomLinear Y X g ∘ₗ fdRepHomLinear X Y f) ≠ 0 := by
  set F := fdRepHomLinear X Y f
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! h
    exact hf (fdRepHomLinear_injective X Y (LinearMap.ext fun x => by simpa using h x))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ Y, ℓ (F x) ≠ 0 := by
    by_contra! h
    exact hx ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  refine ⟨fdRepHomMk (fdRepAverage (ℓ.smulRight x)) (fdRepAverage_comm _), ?_⟩
  have hterm : ∀ s : G,
      LinearMap.trace ℂ X ((X.ρ s ∘ₗ ℓ.smulRight x ∘ₗ Y.ρ s⁻¹) ∘ₗ F) = ℓ (F x) := fun s => by
    have h1 : (Y.ρ s⁻¹ ∘ₗ F) ∘ₗ X.ρ s = F := LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply F,
        fdRepHomLinear_comm, LinearMap.comp_apply, fdRep_ρ_mul_apply, inv_mul_cancel, map_one]
      rfl
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, h1, show ℓ.smulRight x ∘ₗ F = (ℓ ∘ₗ F).smulRight x from rfl,
      LinearMap.trace_smulRight]
    rfl
  have hsum : (∑ s, X.ρ s ∘ₗ ℓ.smulRight x ∘ₗ Y.ρ s⁻¹) ∘ₗ F =
      ∑ s, (X.ρ s ∘ₗ ℓ.smulRight x ∘ₗ Y.ρ s⁻¹) ∘ₗ F :=
    LinearMap.ext fun v => by simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  change LinearMap.trace ℂ X (fdRepAverage (ℓ.smulRight x) ∘ₗ F) ≠ 0
  rw [fdRepAverage, hsum, map_sum, Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hℓ

/-- The Calabi–Yau trace `θ_M = |G|⁻¹ tr` on `FDRep ℂ G`. -/
def fdRepCalabiYau [Fintype G] : CalabiYauTrace ℂ (FDRep ℂ G) where
  trace X := (Fintype.card G : ℂ)⁻¹ • (LinearMap.trace ℂ X ∘ₗ fdRepHomLinear X X)
  trace_comp f g := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, fdRepHomLinear_comp]
    rw [LinearMap.trace_comp_comm']
  isPerfPair X Y := by
    have hG : (Fintype.card G : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
      ((injective_iff_map_eq_zero _).2 fun g hg => ?_)
    · by_contra h
      obtain ⟨g, hg⟩ := fdRep_exists_trace_ne_zero f h
      have := LinearMap.congr_fun hf g
      simp only [LinearMap.compr₂_apply, Linear.comp_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, smul_eq_zero, hG, false_or] at this
      exact hg this
    · by_contra h
      obtain ⟨f, hf⟩ := fdRep_exists_trace_ne_zero g h
      have := LinearMap.congr_fun hg f
      simp only [LinearMap.compr₂_apply, Linear.comp_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, smul_eq_zero, hG, false_or,
        LinearMap.flip_apply] at this
      exact hf (by rw [← LinearMap.trace_comp_comm']; exact this)

/-- `FDRep ℂ G`, the finite-dimensional complex representations of a finite group `G`,
with `θ_M(φ) = |G|⁻¹ tr φ`, is a Calabi–Yau (Frobenius) category.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem fdRep_calabiYau [Fintype G] :
    ∃ T : CalabiYauTrace ℂ (FDRep ℂ G), ∀ (M : FDRep ℂ G) (f : M ⟶ M),
      T.trace M f = (Fintype.card G : ℂ)⁻¹ * LinearMap.trace ℂ M f.hom.hom.hom :=
  ⟨fdRepCalabiYau, fun _ _ => rfl⟩

end FDRep

/-- Non-instance: the zero trace is cyclic but its pairing `End(pt) × End(pt) → ℚ` is not perfect.
Catalogue: qt-def-calabi-yau-category-3. -/
theorem zeroTrace_not_calabiYau :
    ¬ ∃ T : CalabiYauTrace ℚ unitSector.BoundaryCondition, ∀ X, T.trace X = 0 := by
  rintro ⟨T, hT⟩
  have := T.isPerfPair pt pt
  have hinj := (LinearMap.IsPerfPair.bijective_left
    ((Linear.comp (S := ℚ) pt pt pt).compr₂ (T.trace pt))).1
  have h1 : ((1 : ℚ) : pt ⟶ pt) = 0 :=
    hinj (LinearMap.ext fun g => by simp [hT])
  exact one_ne_zero (α := ℚ) h1

/-- Split idempotents: every completion is idempotent complete.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem completion_isIdempotentComplete {K : Type w} [Field K] {B₀ : Type v}
    (A : OpenSectorAlgebra.{u} K B₀) : IsIdempotentComplete A.Completion :=
  inferInstance

/-- Direct sums: every completion has finite biproducts (including the empty one).
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem completion_hasFiniteBiproducts {K : Type w} [Field K] {B₀ : Type v}
    (A : OpenSectorAlgebra.{u} K B₀) : Limits.HasFiniteBiproducts A.Completion :=
  inferInstance

/-- The direct sum `true ⊕ false` in `Mat_ B` for `unevenSector`. -/
abbrev unevenMat : Mat_ unevenSector.BoundaryCondition := { ι := Bool, X := fun b => b }

/-- The object `true ⊕ false` of the completion (identity idempotent). -/
abbrev unevenSum : unevenSector.Completion := ⟨unevenMat, 𝟙 unevenMat, by simp⟩

/-- `image(0)` on `true ⊕ false`: the zero idempotent. -/
abbrev unevenZero : unevenSector.Completion := ⟨unevenMat, 0, by simp⟩

/-- Test (2.17): `θ_{a⊕b}(1_{a⊕b}) = θ_a(1_a) + θ_b(1_b)`; for `θ_true = 1·`, `θ_false = 2·`
this is `3`.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem completionTrace_sum : unevenSector.completionTrace unevenSum (𝟙 unevenSum) = 3 := by
  change ∑ i : Bool, unevenSector.trace i ((𝟙 unevenMat : unevenMat ⟶ unevenMat) i i) = 3
  rw [Fintype.sum_bool, Mat_.id_apply_self, Mat_.id_apply_self]
  change (1 : ℚ) • (1 : ℚ) + (2 : ℚ) • (1 : ℚ) = 3
  norm_num

/-- `K`-homogeneity of (2.17): `θ_{a⊕b}(c · 1_{a⊕b}) = c (θ_a(1_a) + θ_b(1_b))`; for
`θ_true = 1·`, `θ_false = 2·` this is `3c`.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem completionTrace_smul (c : ℚ) :
    unevenSector.completionTrace unevenSum (c • 𝟙 unevenSum) = 3 * c := by
  change ∑ i : Bool, unevenSector.trace i (c • (𝟙 unevenMat : unevenMat ⟶ unevenMat) i i) =
    3 * c
  rw [Fintype.sum_bool, Mat_.id_apply_self, Mat_.id_apply_self]
  change (1 : ℚ) • (c • (1 : ℚ)) + (2 : ℚ) • (c • (1 : ℚ)) = 3 * c
  simp only [smul_eq_mul]
  ring

/-- The summand `image(0)` is a zero object: the trace of its identity is `0`.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem completionTrace_imageZero :
    unevenSector.completionTrace unevenZero (𝟙 unevenZero) = 0 := by
  change ∑ i : Bool, unevenSector.trace i 0 = 0
  simp

/-- `Cl₁`: `(x, y) = x + yε` with `ε² = 1`. -/
def cliffordMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1))
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)

/-- One boundary condition, `O = Cl₁`, `θ(x + yε) = x`. -/
abbrev cliffordSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := ℚ × ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := cliffordMul
  one _ := (1, 0)
  mul_assoc _ _ _ _ x y z := by ext <;> simp [cliffordMul] <;> ring
  one_mul _ _ x := by ext <;> simp [cliffordMul]
  mul_one _ _ x := by ext <;> simp [cliffordMul]
  trace _ := LinearMap.fst ℚ ℚ ℚ
  finite _ := inferInstance
  nondegenerate _ := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h1 := hx (1, 0)
      have h2 := hx (0, 1)
      simp [cliffordMul] at h1 h2
      exact Prod.ext h1 h2
    · have h1 := hy (1, 0)
      have h2 := hy (0, 1)
      simp [cliffordMul] at h1 h2
      exact Prod.ext h1 h2

instance cliffordSector_isPerfPair : (cliffordSector.pairing () ()).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      (cliffordSector.nondegenerate ()).1 x fun y => LinearMap.congr_fun hx y)
    ((injective_iff_map_eq_zero _).2 fun y hy =>
      (cliffordSector.nondegenerate ()).2 y fun x => LinearMap.congr_fun hy x)

/-- The parity grading of `Cl₁`: `ℚ` even, `ℚε` odd. -/
def cliffordGrading : ZMod 2 → Submodule ℚ (ℚ × ℚ) := fun i =>
  if i = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else LinearMap.range (LinearMap.inr ℚ ℚ ℚ)

theorem zmod_two_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide

theorem cliffordGrading_isInternal : DirectSum.IsInternal cliffordGrading := by
  rw [DirectSum.isInternal_submodule_iff_isCompl cliffordGrading (i := 0) (j := 1) (by decide)
    (Set.eq_univ_of_forall fun k => by simpa using zmod_two_cases k).symm]
  simpa [cliffordGrading] using LinearMap.isCompl_range_inl_inr

instance : DirectSum.Decomposition cliffordGrading :=
  cliffordGrading_isInternal.chooseDecomposition

theorem even_mem : ((1, 0) : ℚ × ℚ) ∈ cliffordGrading 0 := by
  show ((1, 0) : ℚ × ℚ) ∈ LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  exact ⟨1, rfl⟩

theorem odd_mem : ((0, 1) : ℚ × ℚ) ∈ cliffordGrading 1 := by
  show ((0, 1) : ℚ × ℚ) ∈ LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  exact ⟨1, rfl⟩

theorem koszulSign_one_one : DirectSum.koszulSign ℚ (AddMonoidHom.id (ZMod 2)) 1 1 = -1 := by
  show (-1 : ℚ) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) = -1
  rw [show (1 : ZMod 2).val = 1 from rfl]
  norm_num

theorem koszulSign_zero_left (j : ZMod 2) :
    DirectSum.koszulSign ℚ (AddMonoidHom.id (ZMod 2)) 0 j = 1 := by
  show (-1 : ℚ) ^ ((0 : ZMod 2).val * j.val) = 1
  rw [ZMod.val_zero, zero_mul, pow_zero]

theorem koszulSign_zero_right (d : ZMod 2) :
    DirectSum.koszulSign ℚ (AddMonoidHom.id (ZMod 2)) d 0 = 1 := by
  show (-1 : ℚ) ^ (d.val * (0 : ZMod 2).val) = 1
  rw [ZMod.val_zero, mul_zero, pow_zero]

/-- The Koszul twist by `d` multiplies a homogeneous element of degree `j` by `(-1)^{dj}`.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem koszulTwist_of_mem {d j : ZMod 2} {x : ℚ × ℚ} (hx : x ∈ cliffordGrading j) :
    DirectSum.koszulTwist cliffordGrading (AddMonoidHom.id (ZMod 2)) d x =
      DirectSum.koszulSign ℚ (AddMonoidHom.id (ZMod 2)) d j • x := by
  show DirectSum.toModule ℚ (ZMod 2) (ℚ × ℚ) _ (DirectSum.decompose cliffordGrading x) = _
  rw [DirectSum.decompose_of_mem cliffordGrading hx, ← DirectSum.lof_eq_of ℚ,
    DirectSum.toModule_lof]
  rfl

/-- For a homogeneous basis `ψ_μ` (of degrees `deg μ`) with left dual family `ψ^μ` (2.18),
`θ_a (ψ^ν x) = ψ_ν`-coordinate of `x`, the graded Cardy map is (2.19) verbatim:
`π(x) = Σ_μ ψ_μ · tw_{deg μ}(x) · ψ^μ`, `tw_d(x) = (-1)^{d · deg x} x` on homogeneous `x`.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem gradedCardyMap_apply {K : Type} [Field K] {B₀ : Type} (A : OpenSectorAlgebra.{0} K B₀)
    (p : ZMod 2 →+ ZMod 2) (𝒪 : ∀ a b : B₀, ZMod 2 → Submodule K (A.O a b))
    [∀ a b, DirectSum.Decomposition (𝒪 a b)] {a b : B₀} [(A.pairing a b).IsPerfPair]
    {ι' : Type} [Fintype ι'] (ψ : Module.Basis ι' K (A.O b a)) (deg : ι' → ZMod 2)
    (hdeg : ∀ μ, ψ μ ∈ 𝒪 b a (deg μ)) (ψ' : ι' → A.O a b)
    (hψ' : ∀ ν x, A.pairing a b (ψ' ν) x = ψ.coord ν x) (x : A.O a a) :
    A.gradedCardyMap p 𝒪 ψ x = ∑ μ, A.mul b a b (A.mul b a a (ψ μ)
      (DirectSum.koszulTwist (𝒪 a a) p (deg μ) x)) (ψ' μ) := by
  have hd : ∀ ν, (A.pairing a b).toPerfPair.symm (ψ.coord ν) = ψ' ν := fun ν =>
    (A.pairing a b).toPerfPair.symm_apply_eq.2 (LinearMap.ext fun y => (hψ' ν y).symm)
  rw [OpenSectorAlgebra.gradedCardyMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [LinearMap.comp_apply, hd, DirectSum.decompose_of_mem _ (hdeg μ), ← DirectSum.lof_eq_of K,
    DirectSum.toModule_lof]
  rfl

theorem clifford_homogeneous (μ : Fin 2) :
    Module.Basis.finTwoProd ℚ μ ∈ cliffordGrading (![0, 1] μ) := by
  fin_cases μ
  · simpa using even_mem
  · simpa using odd_mem

/-- The basis `1, ε` of `Cl₁` is its own left dual: `θ(ψ_ν x)` is the `ν`-th coordinate of `x`. -/
theorem clifford_dual (ν : Fin 2) (x : ℚ × ℚ) :
    cliffordSector.pairing () () (Module.Basis.finTwoProd ℚ ν) x =
      (Module.Basis.finTwoProd ℚ).coord ν x := by
  fin_cases ν <;> simp [OpenSectorAlgebra.pairing, cliffordMul, Module.Basis.coord_apply]

/-- Test (2.19) in `Cl₁`: `π(ε) = 1·ε·1 + (-1)^{1·1} ε·ε·ε = ε - ε = 0` (the ungraded formula
gives `2ε`).
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem clifford_gradedCardy_odd :
    cliffordSector.gradedCardyMap (AddMonoidHom.id (ZMod 2)) (fun _ _ => cliffordGrading)
      (a := ()) (b := ()) (Module.Basis.finTwoProd ℚ) ((0, 1) : ℚ × ℚ) = 0 := by
  rw [gradedCardyMap_apply cliffordSector (AddMonoidHom.id (ZMod 2)) (fun _ _ => cliffordGrading)
    (a := ()) (b := ()) (Module.Basis.finTwoProd ℚ) ![0, 1] clifford_homogeneous
    (fun μ => Module.Basis.finTwoProd ℚ μ) clifford_dual ((0, 1) : ℚ × ℚ)]
  erw [Fin.sum_univ_two, koszulTwist_of_mem odd_mem, koszulTwist_of_mem odd_mem,
    koszulSign_zero_left, koszulSign_one_one]
  ext <;> simp [cliffordMul]

/-- Test (2.19) in `Cl₁`: `π(1) = 1·1·1 + ε·1·ε = 2` (a sign `(-1)^{deg ψ_μ}` alone gives `0`).
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem clifford_gradedCardy_one :
    cliffordSector.gradedCardyMap (AddMonoidHom.id (ZMod 2)) (fun _ _ => cliffordGrading)
      (a := ()) (b := ()) (Module.Basis.finTwoProd ℚ) ((1, 0) : ℚ × ℚ) = (2, 0) := by
  rw [gradedCardyMap_apply cliffordSector (AddMonoidHom.id (ZMod 2)) (fun _ _ => cliffordGrading)
    (a := ()) (b := ()) (Module.Basis.finTwoProd ℚ) ![0, 1] clifford_homogeneous
    (fun μ => Module.Basis.finTwoProd ℚ μ) clifford_dual ((1, 0) : ℚ × ℚ)]
  erw [Fin.sum_univ_two, koszulTwist_of_mem even_mem, koszulTwist_of_mem even_mem,
    koszulSign_zero_right]
  ext <;> simp [cliffordMul]
  norm_num

/-- The supertrace `str M = M₀₀ - M₁₁` on `End(ℚ^{1|1})`. -/
def supertrace : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  Matrix.entryLinearMap ℚ ℚ 0 0 - Matrix.entryLinearMap ℚ ℚ 1 1

/-- One boundary condition, `O = End(ℚ^{1|1})`, `θ = str`. -/
abbrev superSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := Matrix (Fin 2) (Fin 2) ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := supertrace
  finite _ := inferInstance
  nondegenerate _ := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · ext i j
      have h := hx (Matrix.single j i 1)
      fin_cases i <;> fin_cases j <;>
        simpa [supertrace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using h
    · ext i j
      have h := hy (Matrix.single j i 1)
      fin_cases i <;> fin_cases j <;>
        simpa [supertrace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using h

instance superSector_isPerfPair : (superSector.pairing () ()).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      (superSector.nondegenerate ()).1 x fun y => LinearMap.congr_fun hx y)
    ((injective_iff_map_eq_zero _).2 fun y hy =>
      (superSector.nondegenerate ()).2 y fun x => LinearMap.congr_fun hy x)

/-- The parity grading of `End(ℚ^{1|1})`: diagonal matrices even, off-diagonal ones odd. -/
def superGrading : ZMod 2 → Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := fun i =>
  if i = 0 then
    LinearMap.ker (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (1 : Fin 2)) ⊓
      LinearMap.ker (Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2))
  else
    LinearMap.ker (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)) ⊓
      LinearMap.ker (Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (1 : Fin 2))

theorem superGrading_isInternal : DirectSum.IsInternal superGrading := by
  rw [DirectSum.isInternal_submodule_iff_isCompl superGrading (i := 0) (j := 1) (by decide)
    (Set.eq_univ_of_forall fun k => by simpa using zmod_two_cases k).symm]
  refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun x hx hy => ?_, codisjoint_iff.2 ?_⟩
  · simp [superGrading] at hx hy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy]
  · refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2
      ⟨!![x 0 0, 0; 0, x 1 1], by simp [superGrading], !![0, x 0 1; x 1 0, 0],
        by simp [superGrading], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

instance : DirectSum.Decomposition superGrading :=
  superGrading_isInternal.chooseDecomposition

theorem super_even_mem {x : Matrix (Fin 2) (Fin 2) ℚ} (h01 : x 0 1 = 0) (h10 : x 1 0 = 0) :
    x ∈ superGrading 0 := by
  simp [superGrading, h01, h10]

/-- The Koszul twist fixes even elements of `End(ℚ^{1|1})`. -/
theorem superTwist_of_even {d : ZMod 2} {x : Matrix (Fin 2) (Fin 2) ℚ}
    (hx : x ∈ superGrading 0) :
    DirectSum.koszulTwist superGrading (AddMonoidHom.id (ZMod 2)) d x = x := by
  show DirectSum.toModule ℚ (ZMod 2) _ _ (DirectSum.decompose superGrading x) = _
  rw [DirectSum.decompose_of_mem superGrading hx, ← DirectSum.lof_eq_of ℚ,
    DirectSum.toModule_lof]
  change DirectSum.koszulSign ℚ (AddMonoidHom.id (ZMod 2)) d 0 • x = x
  rw [koszulSign_zero_right, one_smul]

/-- The parity of `E_ij`: even on the diagonal, odd off it. -/
def superDeg (μ : Fin 2 × Fin 2) : ZMod 2 := if μ.1 = μ.2 then 0 else 1

theorem super_homogeneous (μ : Fin 2 × Fin 2) :
    Matrix.stdBasis ℚ (Fin 2) (Fin 2) μ ∈ superGrading (superDeg μ) := by
  obtain ⟨i, j⟩ := μ
  rw [Matrix.stdBasis_eq_single]
  fin_cases i <;> fin_cases j <;> simp [superDeg, superGrading]

/-- The left dual of `E_ij` under the supertrace: `ψ^{ij} = ± E_ji` (sign `+` for `j = 0`). -/
def superDual (μ : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  (if μ.2 = 0 then (1 : ℚ) else -1) • Matrix.single μ.2 μ.1 1

theorem super_dual (ν : Fin 2 × Fin 2) (x : Matrix (Fin 2) (Fin 2) ℚ) :
    superSector.pairing () () (superDual ν) x =
      (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).coord ν x := by
  refine LinearMap.congr_fun ((Matrix.stdBasis ℚ (Fin 2) (Fin 2)).ext fun μ => ?_) x
  obtain ⟨i, j⟩ := ν
  obtain ⟨k, l⟩ := μ
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Matrix.stdBasis_eq_single]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [superDual, OpenSectorAlgebra.pairing, supertrace]

/-- Test (2.19) with the left dual (2.18) on `End(ℚ^{1|1})`, `θ = str`: the graded Cardy map
is `ι ∘ ι^a` for `C = ℚ`, `ι(1) = 1`, `ι^a = str`, so `π(E₀₀) = str(E₀₀) · 1 = 1` and
`π(1) = str(1) · 1 = 0`. (With the right dual, `θ(ψ_μ ψ^ν) = δ`, `π(E₀₀) = diag(1, -1)`.)
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem superMatrix_gradedCardy :
    superSector.gradedCardyMap (AddMonoidHom.id (ZMod 2)) (fun _ _ => superGrading)
        (a := ()) (b := ()) (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
        (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) = (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      superSector.gradedCardyMap (AddMonoidHom.id (ZMod 2)) (fun _ _ => superGrading)
        (a := ()) (b := ()) (Matrix.stdBasis ℚ (Fin 2) (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℚ) = (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  constructor
  · rw [gradedCardyMap_apply superSector (AddMonoidHom.id (ZMod 2)) (fun _ _ => superGrading)
      (a := ()) (b := ()) _ superDeg super_homogeneous superDual super_dual]
    simp only [superTwist_of_even (super_even_mem (x := Matrix.single 0 0 1) (by simp) (by simp))]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, superDual, Matrix.stdBasis_eq_single,
        Matrix.single_apply]
  · rw [gradedCardyMap_apply superSector (AddMonoidHom.id (ZMod 2)) (fun _ _ => superGrading)
      (a := ()) (b := ()) _ superDeg super_homogeneous superDual super_dual]
    simp only [superTwist_of_even (super_even_mem (x := 1) (by simp) (by simp))]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, superDual, Matrix.stdBasis_eq_single]

/-- Non-instance: `ℚ[ℤ/2]` graded by `ℤ/2` is commutative but not graded-commutative (the odd
`x = single 1 1` has `x² = 1 ≠ 0`), so it carries no graded closed string algebra structure.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem groupAlgebra_not_gradedClosed :
    IsEmpty (GradedClosedStringAlgebra ℚ (AddMonoidHom.id (ZMod 2))
      (AddMonoidAlgebra.grade ℚ : ZMod 2 → Submodule ℚ (AddMonoidAlgebra ℚ (ZMod 2)))) := by
  refine ⟨fun T => ?_⟩
  have h := T.mul_comm (AddMonoidAlgebra.single_mem_grade (1 : ZMod 2) (1 : ℚ))
    (AddMonoidAlgebra.single_mem_grade (1 : ZMod 2) (1 : ℚ))
  rw [koszulSign_one_one] at h
  have h2 : (2 : ℚ) • (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℚ) *
      AddMonoidAlgebra.single 1 1) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [neg_one_smul, neg_add_cancel]
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_eq_zero] at h3
  norm_num at h3

section Torus

open Matrix

/-- Graded commutativity of exterior algebras, one generator: `y ι v = (-1)^j ι v y`. -/
theorem exterior_mul_ι_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (v : M)
    {j : ℕ} {y : ExteriorAlgebra R M} (hy : y ∈ ⋀[R]^j M) :
    y * ExteriorAlgebra.ι R v = (-1 : R) ^ j • (ExteriorAlgebra.ι R v * y) := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add x y i _ _ hx hy => rw [add_mul, hx, hy, mul_add, smul_add]
  | mem_mul m hm i x _ hx =>
    obtain ⟨w, rfl⟩ := hm
    rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) w v), neg_mul,
      pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Graded commutativity of exterior algebras: `y x = (-1)^{ij} x y` on `⋀^i × ⋀^j`. -/
theorem exterior_mul_comm_of_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {i j : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M) (hy : y ∈ ⋀[R]^j M) :
    y * x = (-1 : R) ^ (i * j) • (x * y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add a b i _ _ ha hb => rw [mul_add, ha, hb, add_mul, smul_add]
  | mem_mul m hm i a _ ha =>
    obtain ⟨w, rfl⟩ := hm
    rw [← mul_assoc, exterior_mul_ι_comm w hy, smul_mul_assoc, mul_assoc, ha, mul_smul_comm,
      smul_smul, ← mul_assoc, Nat.succ_mul, pow_add, mul_comm ((-1 : R) ^ j)]

/-- The cohomology ring of the 2-torus, `H^*(T²; ℚ) = Λ(ℚ²)`, graded by degree. -/
abbrev TorusCohomology : Type := ExteriorAlgebra ℚ (Fin 2 → ℚ)

/-- Left multiplication by `c₀ + c₁e₀ + c₂e₁ + c₃e₀e₁` in the basis `1, e₀, e₁, e₀e₁`. -/
def torusLmat (c : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![c 0, 0, 0, 0; c 1, c 0, 0, 0; c 2, 0, c 0, 0; c 3, -c 2, c 1, c 0]

theorem torusLmat_mul (c d : Fin 4 → ℚ) :
    torusLmat c * torusLmat d = torusLmat (torusLmat c *ᵥ d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusLmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  all_goals ring

theorem torusLmat_apply_zero (c : Fin 4 → ℚ) (k : Fin 4) : torusLmat c k 0 = c k := by
  fin_cases k <;> simp [torusLmat]

/-- Left multiplication by `v₀e₀ + v₁e₁`. -/
def torusGen : (Fin 2 → ℚ) →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℚ where
  toFun v := torusLmat ![0, v 0, v 1, 0]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusLmat]
    all_goals ring
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [torusLmat]

theorem torusGen_sq (v : Fin 2 → ℚ) : torusGen v * torusGen v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusGen, torusLmat, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

/-- The regular representation of `Λ(ℚ²)` on itself, in the basis `1, e₀, e₁, e₀e₁`. -/
def torusRep : TorusCohomology →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ :=
  ExteriorAlgebra.lift ℚ ⟨torusGen, torusGen_sq⟩

/-- The coordinates of `x` in the basis `1, e₀, e₁, e₀e₁`: the first column of `torusRep x`. -/
def torusCol : TorusCohomology →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.pi fun k => Matrix.entryLinearMap ℚ ℚ k (0 : Fin 4) ∘ₗ torusRep.toLinearMap

theorem torusCol_apply (x : TorusCohomology) (k : Fin 4) : torusCol x k = torusRep x k 0 := rfl

theorem torusRep_eq (x : TorusCohomology) : torusRep x = torusLmat (torusCol x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torusCol_apply, torusLmat, Algebra.algebraMap_eq_smul_one]
  | ι v =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusCol_apply, torusRep, torusGen, torusLmat]
  | mul a b ha hb =>
    rw [map_mul, ha, hb, torusLmat_mul]
    congr 1
    ext k
    rw [torusCol_apply, map_mul, ha, hb, torusLmat_mul, torusLmat_apply_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb, map_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torusLmat]
    all_goals ring

theorem torusCol_mul (x y : TorusCohomology) :
    torusCol (x * y) = torusLmat (torusCol x) *ᵥ torusCol y := by
  ext k
  rw [torusCol_apply, map_mul, torusRep_eq x, torusRep_eq y, torusLmat_mul, torusLmat_apply_zero]

/-- The generators `e₀, e₁` of `H^1(T²; ℚ)`. -/
abbrev torusE (i : Fin 2) : TorusCohomology := ExteriorAlgebra.ι ℚ (Pi.single i 1)

theorem torusCol_ι (v : Fin 2 → ℚ) :
    torusCol (ExteriorAlgebra.ι ℚ v) = ![0, v 0, v 1, 0] := by
  ext k; fin_cases k <;> simp [torusCol_apply, torusRep, torusGen, torusLmat]

theorem torusCol_one : torusCol 1 = ![1, 0, 0, 0] := by
  ext k; fin_cases k <;> simp [torusCol_apply]

theorem torusCol_e0 : torusCol (torusE 0) = ![0, 1, 0, 0] := by
  rw [torusCol_ι]; simp

theorem torusCol_e1 : torusCol (torusE 1) = ![0, 0, 1, 0] := by
  rw [torusCol_ι]; simp

theorem torusCol_e01 : torusCol (torusE 0 * torusE 1) = ![0, 0, 0, 1] := by
  rw [torusCol_mul, torusCol_e0, torusCol_e1]
  ext k; fin_cases k <;> simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem torusCol_surjective : Function.Surjective torusCol := fun c =>
  ⟨c 0 • 1 + c 1 • torusE 0 + c 2 • torusE 1 + c 3 • (torusE 0 * torusE 1), by
    simp only [map_add, map_smul, torusCol_one, torusCol_e0, torusCol_e1, torusCol_e01]
    ext k; fin_cases k <;> simp⟩

instance : Module.Finite ℚ TorusCohomology :=
  Module.Finite.of_basis (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra

theorem torusCohomology_finrank : Module.finrank ℚ TorusCohomology = 4 := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra]
  simp

theorem torusCol_injective : Function.Injective torusCol :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [torusCohomology_finrank])).2 torusCol_surjective

/-- The degrees of `1, e₀, e₁, e₀e₁`. -/
def torusDeg : Fin 4 → ℕ := ![0, 1, 1, 2]

theorem torusCol_of_mem {i : ℕ} {x : TorusCohomology} (hx : x ∈ ⋀[ℚ]^i (Fin 2 → ℚ)) :
    ∀ k, torusDeg k ≠ i → torusCol x k = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro k hk
    fin_cases k <;> simp_all [torusDeg, torusCol_apply, Algebra.algebraMap_eq_smul_one]
  | add a b i _ _ ha hb =>
    intro k hk
    rw [map_add, Pi.add_apply, ha k hk, hb k hk, add_zero]
  | mem_mul m hm i a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    intro k hk
    have h0 : i ≠ 0 → torusCol a 0 = 0 := fun h => ha 0 (by simp [torusDeg]; omega)
    have h1 : i ≠ 1 → torusCol a 1 = 0 := fun h => ha 1 (by simp [torusDeg]; omega)
    have h2 : i ≠ 1 → torusCol a 2 = 0 := fun h => ha 2 (by simp [torusDeg]; omega)
    rw [torusCol_mul, torusCol_ι]
    fin_cases k <;> simp [torusDeg] at hk
    · simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0 hk]
    · simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0 hk]
    · simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1 hk, h2 hk]

/-- Integration over `T²`: the coefficient of `e₀e₁ ∈ H^2(T²; ℚ)`. -/
def torusTrace : TorusCohomology →ₗ[ℚ] ℚ := LinearMap.proj (3 : Fin 4) ∘ₗ torusCol

theorem torusPairing_apply (x y : TorusCohomology) :
    ((LinearMap.mul ℚ TorusCohomology).compr₂ torusTrace) x y =
      torusCol x 3 * torusCol y 0 - torusCol x 2 * torusCol y 1 +
        torusCol x 1 * torusCol y 2 + torusCol x 0 * torusCol y 3 := by
  simp [torusTrace, torusCol_mul, torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem koszulSign_natCast (i j : ℕ) :
    DirectSum.koszulSign ℚ (Nat.castAddMonoidHom (ZMod 2)) i j = (-1) ^ (i * j) := by
  change (-1 : ℚ) ^ ((i : ZMod 2).val * (j : ZMod 2).val) = _
  rw [ZMod.val_natCast, ZMod.val_natCast, neg_one_pow_eq_pow_mod_two, ← Nat.mul_mod,
    ← neg_one_pow_eq_pow_mod_two]

/-- `H^*(T²; ℚ) = Λ(ℚ²)`, graded by degree, with trace integration over `T²` (of degree `-2`). -/
def torusAlgebra : GradedClosedStringAlgebra ℚ (Nat.castAddMonoidHom (ZMod 2))
    (fun n : ℕ => ⋀[ℚ]^n (Fin 2 → ℚ)) where
  anomaly := 2
  trace := torusTrace
  mul_comm hx hy := by rw [koszulSign_natCast]; exact exterior_mul_comm_of_mem hx hy
  trace_eq_zero {i x} hi hx := torusCol_of_mem hx 3 (by simpa [torusDeg] using Ne.symm hi)
  finite := inferInstance
  nondegenerate := by
    refine ⟨fun x hx => torusCol_injective ?_, fun y hy => torusCol_injective ?_⟩
    · have h0 := hx 1
      have h1 := hx (torusE 0)
      have h2 := hx (torusE 1)
      have h3 := hx (torusE 0 * torusE 1)
      simp only [torusPairing_apply, torusCol_one, torusCol_e0, torusCol_e1, torusCol_e01]
        at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      ext k; fin_cases k <;> simp [h0, h1, h2, h3]
    · have h0 := hy 1
      have h1 := hy (torusE 0)
      have h2 := hy (torusE 1)
      have h3 := hy (torusE 0 * torusE 1)
      simp only [torusPairing_apply, torusCol_one, torusCol_e0, torusCol_e1, torusCol_e01]
        at h0 h1 h2 h3
      simp at h0 h1 h2 h3
      ext k; fin_cases k <;> simp [h0, h1, h2, h3]

/-- Inhabitant: the cohomology ring `H^*(T²; ℚ) = Λ(ℚ²)`, graded by degree, with integration over
`T²` (the coefficient of `e₀e₁`) as trace of degree `-2`, is a graded closed string algebra; its
odd generators anticommute, `e₁e₀ = -e₀e₁ ≠ e₀e₁`.
Catalogue: qt-con-graded-commutative-closed-string-algebra-and-the-graded-card. -/
theorem torusCohomology_gradedClosed : Nonempty (GradedClosedStringAlgebra ℚ
    (Nat.castAddMonoidHom (ZMod 2)) (fun n : ℕ => ⋀[ℚ]^n (Fin 2 → ℚ))) :=
  ⟨torusAlgebra⟩

end Torus

section Inhabitants

/-- The Calabi–Yau trace `θ_M = |G|⁻¹ tr` on the finite-dimensional complex representations of
the cyclic group of order two, `G = ℤ/2` written multiplicatively — the source's Example of §2.5,
specialised to `G = ℤ/2`: two simple objects, the trivial and the sign representation, and the
rank-2 regular representation `regularTwo`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2.5, p. 13, Example.
Catalogue: qt-def-calabi-yau-category-3. -/
def fdRepTwoCalabiYau : CalabiYauTrace ℂ (FDRep ℂ (Multiplicative (ZMod 2))) :=
  fdRepCalabiYau

/-- `ℂ[ℤ/2]` is finite-dimensional (basis the group elements). -/
instance : Module.Finite ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℂ)

/-- The regular representation `ℂ[ℤ/2]` of `ℤ/2` as an object of `FDRep ℂ (ℤ/2)` (rank 2). -/
def regularTwo : FDRep ℂ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.leftRegular ℂ (Multiplicative (ZMod 2)))

theorem finrank_regularTwo : Module.finrank ℂ regularTwo = 2 := by
  show Module.finrank ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) = 2
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℂ),
    Fintype.card_multiplicative, ZMod.card]

/-- The regular representation has rank 2: the (unnormalised) trace of its identity is `2`. -/
theorem trace_regularTwo_id : LinearMap.trace ℂ regularTwo LinearMap.id = 2 := by
  rw [LinearMap.trace_id, finrank_regularTwo]; norm_num

/-- On the regular representation `ℂ[ℤ/2]` the Calabi–Yau trace of the identity is
`|G|⁻¹ · dim ℂ[ℤ/2] = 2⁻¹ · 2 = 1` (the source's normalisation `θ_M(ψ) = |G|⁻¹ tr ψ`). -/
theorem fdRepTwoCalabiYau_trace_id :
    fdRepTwoCalabiYau.trace regularTwo (𝟙 regularTwo) = 1 := by
  have h : fdRepHomLinear regularTwo regularTwo (𝟙 regularTwo) = LinearMap.id :=
    LinearMap.ext fun _ => rfl
  show (Fintype.card (Multiplicative (ZMod 2)) : ℂ)⁻¹ •
    LinearMap.trace ℂ regularTwo (fdRepHomLinear regularTwo regularTwo (𝟙 regularTwo)) = 1
  rw [h, trace_regularTwo_id, Fintype.card_multiplicative, ZMod.card, smul_eq_mul]
  norm_num

/-- The odd generators of `H^*(T²; ℚ)` anticommute, `e₁ e₀ = -e₀ e₁`. -/
theorem torusE_anticomm : torusE 1 * torusE 0 = -(torusE 0 * torusE 1) := by
  apply torusCol_injective
  rw [torusCol_mul, torusCol_e0, torusCol_e1, map_neg, torusCol_e01]
  ext k; fin_cases k <;> simp [torusLmat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `H^*(T²; ℚ)` is graded-commutative but not commutative, `e₁ e₀ ≠ e₀ e₁`
(characteristic `0`, so `-e₀e₁ ≠ e₀e₁`). -/
theorem torusE_not_comm : torusE 1 * torusE 0 ≠ torusE 0 * torusE 1 := by
  intro h
  have h1 : torusCol (torusE 1 * torusE 0) 3 = -1 := by
    rw [torusE_anticomm, map_neg, torusCol_e01]; simp
  have h2 : torusCol (torusE 0 * torusE 1) 3 = 1 := by rw [torusCol_e01]; simp
  rw [h] at h1
  rw [h1] at h2
  norm_num at h2

/-- The trace of `torusAlgebra` is integration over `T²`: `∫ e₀e₁ = 1`. -/
theorem torusAlgebra_trace_e01 : torusAlgebra.trace (torusE 0 * torusE 1) = 1 := by
  show torusTrace (torusE 0 * torusE 1) = 1
  simp [torusTrace, torusCol_e01]

/-- The trace of `torusAlgebra` has degree `-2`: it vanishes on `1 ∈ H^0`. -/
theorem torusAlgebra_trace_one : torusAlgebra.trace 1 = 0 := by
  show torusTrace 1 = 0
  simp [torusTrace, torusCol_one]

end Inhabitants

/-- `(ℚ, id)`, the closed string algebra of the trivial theory. -/
abbrev ratClosedAlg : ClosedStringAlgebra.{0} ℚ where
  carrier := ℚ
  form := LinearMap.id
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 hI⟩

/-- `(0, 0)`, the zero closed string algebra. -/
abbrev zeroClosedAlg : ClosedStringAlgebra.{0} ℚ where
  carrier := PUnit
  form := 0
  isFrobeniusForm :=
    ⟨inferInstance, fun I _ => (Submodule.eq_bot_iff I).2 fun _ _ => Subsingleton.elim _ _⟩

/-- The trace of an endomorphism of a zero space is `0`. -/
theorem trace_eq_zero_of_subsingleton {M : Type} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (f : M →ₗ[ℚ] M) : LinearMap.trace ℚ M f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ => Subsingleton.elim _ _, map_zero]

/-- Rectangular matrix product `M_{l×m}(ℚ) ⊗ M_{m×n}(ℚ) → M_{l×n}(ℚ)` as a bilinear map. -/
abbrev rectMul (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℚ →ₗ[ℚ] Matrix (Fin m) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin l) (Fin n) ℚ :=
  LinearMap.mk₂ ℚ (· * ·) Matrix.add_mul (fun c x y => Matrix.smul_mul c x y) Matrix.mul_add
    (fun c x y => Matrix.mul_smul x c y)

/-- The trace form `(x, y) ↦ tr(x y)` on `M_k(ℚ)` is nondegenerate. -/
theorem rectMul_trace_nondegenerate (k : ℕ) :
    ((rectMul k k k).compr₂ (Matrix.traceLinearMap (Fin k) ℚ ℚ)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Matrix.ext_iff_trace_mul_right]
    intro z; simpa using hx z
  · rw [Matrix.ext_iff_trace_mul_left]
    intro z; simpa using hy z

/-- The trace pairing on rectangular matrices separates the left factor. -/
theorem rectMul_trace_eq_zero_left {l m : ℕ} (x : Matrix (Fin l) (Fin m) ℚ)
    (hx : ∀ y : Matrix (Fin m) (Fin l) ℚ, (x * y).trace = 0) : x = 0 := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro z; simpa using hx z

/-- The trace pairing on rectangular matrices separates the right factor. -/
theorem rectMul_trace_eq_zero_right {l m : ℕ} (y : Matrix (Fin m) (Fin l) ℚ)
    (hy : ∀ x : Matrix (Fin l) (Fin m) ℚ, (x * y).trace = 0) : y = 0 := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro z; simpa using hy z

/-- Brane dimensions on `Option Unit`: `1` at `none` (the brane `ℚ`), `0` at `some ()`. -/
abbrev pointDim : Option Unit → ℕ
  | none => 1
  | some _ => 0

/-- Boundary conditions `Option Unit`, `O_ab` the `pointDim a × pointDim b` matrices over `ℚ`,
product the matrix product, `θ_a = tr`. -/
abbrev pointSector : OpenSectorAlgebra.{0} ℚ (Option Unit) where
  O a b := Matrix (Fin (pointDim a)) (Fin (pointDim b)) ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := rectMul _ _ _
  one _ := 1
  mul_assoc _ _ _ _ x y z := Matrix.mul_assoc x y z
  one_mul _ _ x := Matrix.one_mul x
  mul_one _ _ x := Matrix.mul_one x
  trace a := Matrix.traceLinearMap (Fin (pointDim a)) ℚ ℚ
  finite _ := inferInstance
  nondegenerate a := rectMul_trace_nondegenerate (pointDim a)

/-- The rectangular trace pairings of `pointSector` are perfect and cyclic. -/
theorem pointSector_hasPerfectPairing : pointSector.HasPerfectPairing where
  isPerfPair a b := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      rectMul_trace_eq_zero_left x fun y => ?_) ((injective_iff_map_eq_zero _).2 fun y hy =>
        rectMul_trace_eq_zero_right y fun x => ?_)
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hx y
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hy x
  symm a b x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      Matrix.traceLinearMap_apply]
    exact Matrix.trace_mul_comm x y

/-- `ι_a(φ) = φ · 1_a`, `ι^a = tr` over `(ℚ, id)` on `pointSector`. -/
def pointTransition : OpenClosedTransition ratClosedAlg pointSector where
  closedToOpen a := Algebra.linearMap ℚ (Matrix (Fin (pointDim a)) (Fin (pointDim a)) ℚ)
  openToClosed a := Matrix.traceLinearMap (Fin (pointDim a)) ℚ ℚ
  map_mul _ φ₁ φ₂ := by simp
  map_one _ := by simp
  central _ _ φ ψ := by simp [Algebra.algebraMap_eq_smul_one]
  adjoint _ ψ φ := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The Cardy condition holds on `pointSector`: on `O_{none,none} = M₁(ℚ)` the map `x ↦ χ x ψ`
is multiplication by `χ ψ`, of trace `tr χ · tr ψ`; every other `O_ba` is zero. -/
theorem pointSector_cardy : pointSector.CardyCondition pointTransition := by
  intro a b ψ χ
  cases a <;> cases b
  · have hf : (pointSector.mul none none none).flip ψ ∘ₗ pointSector.mul none none none χ =
        (χ 0 0 * ψ 0 0) • LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
      ring
    rw [hf, map_smul, LinearMap.trace_id]
    simp [pointTransition, Matrix.trace, Algebra.algebraMap_eq_smul_one, Module.finrank_matrix]
    ring
  all_goals
    rw [trace_eq_zero_of_subsingleton]
    simp [pointTransition, Matrix.trace]
    try rfl

/-- `pointSector` over `(ℚ, id)` as an open and closed algebra. -/
def pointAlgebra : OpenClosedAlgebra ℚ ratClosedAlg (Option Unit) where
  A := pointSector
  perfect := pointSector_hasPerfectPairing
  T := pointTransition
  cardy := pointSector_cardy

/-- The functor sending the one boundary condition to the zero brane `some ()`. -/
def toPointFunctor (𝒯 : OpenClosedAlgebra ℚ ratClosedAlg Unit) :
    𝒯.A.BoundaryCondition ⥤ pointAlgebra.A.BoundaryCondition where
  obj _ := (some () : Option Unit)
  map _ := (0 : Matrix (Fin 0) (Fin 0) ℚ)
  map_id _ := Matrix.ext fun i => i.elim0
  map_comp _ _ := Matrix.ext fun i => i.elim0

/-- Any open and closed algebra over `(ℚ, id)` on one boundary condition with zero spaces `O` is
enlarged by `pointAlgebra`, the old boundary condition going to the zero brane. -/
def zeroEnlargement (𝒯 : OpenClosedAlgebra ℚ ratClosedAlg Unit)
    (h0 : ∀ a b : Unit, Subsingleton (𝒯.A.O a b)) : 𝒯.Enlargement where
  B₀' := Option Unit
  𝒯' := pointAlgebra
  F := toPointFunctor 𝒯
  full := ⟨fun _ => ⟨0, Matrix.ext fun i => i.elim0⟩⟩
  faithful := ⟨fun {a b} _ _ _ => (h0 b a).elim _ _⟩
  trace_map a f := by
    rw [(h0 a a).elim f 0, map_zero]
    exact Matrix.trace_fin_zero (0 : Matrix (Fin 0) (Fin 0) ℚ)
  closedToOpen_map _ _ := Matrix.ext fun i => i.elim0
  openToClosed_map a f := by
    rw [(h0 a a).elim f 0, map_zero]
    exact Matrix.trace_fin_zero (0 : Matrix (Fin 0) (Fin 0) ℚ)

/-- The zero open sector over `(ℚ, id)`: `zeroSector` with `ι = 0`, `ι^ = 0`. -/
def zeroOverRat : OpenClosedAlgebra ℚ ratClosedAlg Unit where
  A := zeroSector
  perfect :=
    { isPerfPair := fun _ _ => LinearMap.IsPerfPair.of_injective
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      symm := fun _ _ _ _ => rfl }
  T :=
    { closedToOpen := fun _ => 0
      openToClosed := fun _ => 0
      map_mul := fun _ _ _ => rfl
      map_one := fun _ => rfl
      central := fun _ _ _ _ => rfl
      adjoint := fun _ _ _ => by simp }
  cardy _ _ _ _ := by
    rw [trace_eq_zero_of_subsingleton]
    rfl

/-- The zero open sector over the zero closed algebra: `zeroSector` with `ι = 0`, `ι^ = 0`. -/
def zeroOverZero : OpenClosedAlgebra ℚ zeroClosedAlg Unit where
  A := zeroSector
  perfect :=
    { isPerfPair := fun _ _ => LinearMap.IsPerfPair.of_injective
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      symm := fun _ _ _ _ => rfl }
  T :=
    { closedToOpen := fun _ => 0
      openToClosed := fun _ => 0
      map_mul := fun _ _ _ => rfl
      map_one := fun _ => rfl
      central := fun _ _ _ _ => rfl
      adjoint := fun _ _ _ => rfl }
  cardy _ _ _ _ := by
    rw [trace_eq_zero_of_subsingleton]
    rfl

/-- The coordinates of a matrix in the standard basis are its entries. -/
theorem matrixStdBasis_repr_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) : (Matrix.stdBasis ℚ (Fin m) (Fin n)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

/-- The Cardy trace on rectangular matrices: `x ↦ χ x ψ` on `M_{m×n}(ℚ)` has trace
`tr χ · tr ψ`. -/
theorem rectMul_cardy_trace {m n : ℕ} (χ : Matrix (Fin m) (Fin m) ℚ)
    (ψ : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.trace ℚ (Matrix (Fin m) (Fin n) ℚ) ((rectMul m n n).flip ψ ∘ₗ rectMul m m n χ) =
      χ.trace * ψ.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Matrix.stdBasis ℚ (Fin m) (Fin n))]
  simp only [Matrix.trace, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single,
    Fintype.sum_prod_type, matrixStdBasis_repr_apply, Matrix.diag, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.mk₂_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul_sum, ite_and, Finset.sum_ite_eq,
    ite_mul]

/-- `(ℚ × ℚ, θ(a, b) = a + b)`: the functions on two points `x, y`. -/
abbrev twoPointClosed : ClosedStringAlgebra.{0} ℚ where
  carrier := ℚ × ℚ
  form := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
    have h1 := hI _ (I.mul_mem_left (1, 0) hx)
    have h2 := hI _ (I.mul_mem_left (0, 1) hx)
    simp at h1 h2
    exact Prod.ext h1 h2⟩

/-- The spaces of bundles over two points with ranks `d a = (r_x, r_y)`:
`O_ab = Hom(ℚ^{r_x b}, ℚ^{r_x a}) × Hom(ℚ^{r_y b}, ℚ^{r_y a})`. -/
abbrev bundleO {B₀ : Type} (d : B₀ → ℕ × ℕ) (a b : B₀) : Type :=
  Matrix (Fin (d a).1) (Fin (d b).1) ℚ × Matrix (Fin (d a).2) (Fin (d b).2) ℚ

/-- The pointwise matrix product of bundles over two points. -/
abbrev bundleMul {B₀ : Type} (d : B₀ → ℕ × ℕ) (a b c : B₀) :
    bundleO d a b →ₗ[ℚ] bundleO d b c →ₗ[ℚ] bundleO d a c :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.1, x.2 * y.2))
    (fun _ _ _ => Prod.ext (Matrix.add_mul _ _ _) (Matrix.add_mul _ _ _))
    (fun _ _ _ => Prod.ext (Matrix.smul_mul _ _ _) (Matrix.smul_mul _ _ _))
    (fun _ _ _ => Prod.ext (Matrix.mul_add _ _ _) (Matrix.mul_add _ _ _))
    (fun _ _ _ => Prod.ext (Matrix.mul_smul _ _ _) (Matrix.mul_smul _ _ _))

/-- The trace `θ_a(ψ) = Tr ψ_x + Tr ψ_y` of bundles over two points. -/
abbrev bundleTrace {B₀ : Type} (d : B₀ → ℕ × ℕ) (a : B₀) : bundleO d a a →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin (d a).1) ℚ ℚ ∘ₗ LinearMap.fst ℚ _ _ +
    Matrix.traceLinearMap (Fin (d a).2) ℚ ℚ ∘ₗ LinearMap.snd ℚ _ _

/-- The trace pairing of bundles separates the left factor. -/
theorem bundle_eq_zero_left {B₀ : Type} (d : B₀ → ℕ × ℕ) (a b : B₀) (x : bundleO d a b)
    (hx : ∀ y, bundleTrace d a (bundleMul d a b a x y) = 0) : x = 0 :=
  Prod.ext (rectMul_trace_eq_zero_left x.1 fun y => by simpa using hx (y, 0))
    (rectMul_trace_eq_zero_left x.2 fun y => by simpa using hx (0, y))

/-- The trace pairing of bundles separates the right factor. -/
theorem bundle_eq_zero_right {B₀ : Type} (d : B₀ → ℕ × ℕ) (a b : B₀) (y : bundleO d b a)
    (hy : ∀ x, bundleTrace d a (bundleMul d a b a x y) = 0) : y = 0 :=
  Prod.ext (rectMul_trace_eq_zero_right y.1 fun x => by simpa using hy (x, 0))
    (rectMul_trace_eq_zero_right y.2 fun x => by simpa using hy (0, x))

/-- Bundles over two points `x, y` with ranks `d a`, pointwise product, `θ = Tr_x + Tr_y`. -/
abbrev bundleSector {B₀ : Type} (d : B₀ → ℕ × ℕ) : OpenSectorAlgebra.{0} ℚ B₀ where
  O := bundleO d
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul := bundleMul d
  one _ := (1, 1)
  mul_assoc _ _ _ _ _ _ _ := Prod.ext (Matrix.mul_assoc _ _ _) (Matrix.mul_assoc _ _ _)
  one_mul _ _ _ := Prod.ext (Matrix.one_mul _) (Matrix.one_mul _)
  mul_one _ _ _ := Prod.ext (Matrix.mul_one _) (Matrix.mul_one _)
  trace := bundleTrace d
  finite _ := inferInstance
  nondegenerate a := ⟨fun x hx => bundle_eq_zero_left d a a x hx,
    fun y hy => bundle_eq_zero_right d a a y hy⟩

/-- The trace pairings of bundles over two points are perfect and cyclic. -/
theorem bundleSector_hasPerfectPairing {B₀ : Type} (d : B₀ → ℕ × ℕ) :
    (bundleSector d).HasPerfectPairing where
  isPerfPair a b := LinearMap.IsPerfPair.of_injective
    ((injective_iff_map_eq_zero _).2 fun x hx =>
      bundle_eq_zero_left d a b x fun y => LinearMap.congr_fun hx y)
    ((injective_iff_map_eq_zero _).2 fun y hy =>
      bundle_eq_zero_right d a b y fun x => LinearMap.congr_fun hy x)
  symm a b x y := by
    change (x.1 * y.1).trace + (x.2 * y.2).trace = (y.1 * x.1).trace + (y.2 * x.2).trace
    rw [Matrix.trace_mul_comm x.1, Matrix.trace_mul_comm x.2]

/-- `ι_a(φ) = (φ_x · 1, φ_y · 1)`, `ι^a(ψ) = (Tr ψ_x, Tr ψ_y)` on bundles over two points. -/
def bundleTransition {B₀ : Type} (d : B₀ → ℕ × ℕ) :
    OpenClosedTransition twoPointClosed (bundleSector d) where
  closedToOpen a :=
    (Algebra.linearMap ℚ (Matrix (Fin (d a).1) (Fin (d a).1) ℚ) ∘ₗ LinearMap.fst ℚ ℚ ℚ).prod
      (Algebra.linearMap ℚ (Matrix (Fin (d a).2) (Fin (d a).2) ℚ) ∘ₗ LinearMap.snd ℚ ℚ ℚ)
  openToClosed a :=
    (Matrix.traceLinearMap (Fin (d a).1) ℚ ℚ ∘ₗ LinearMap.fst ℚ _ _).prod
      (Matrix.traceLinearMap (Fin (d a).2) ℚ ℚ ∘ₗ LinearMap.snd ℚ _ _)
  map_mul _ φ₁ φ₂ := Prod.ext (by simp) (by simp)
  map_one _ := Prod.ext (by simp) (by simp)
  central _ _ φ ψ := Prod.ext (by simp [Algebra.algebraMap_eq_smul_one])
    (by simp [Algebra.algebraMap_eq_smul_one])
  adjoint _ ψ φ := by
    change (ψ.1.trace * φ.1 + ψ.2.trace * φ.2) =
      (ψ.1 * algebraMap ℚ _ φ.1).trace + (ψ.2 * algebraMap ℚ _ φ.2).trace
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The Cardy condition holds on bundles over two points: `x ↦ χ x ψ` acts blockwise, of trace
`Tr χ_x Tr ψ_x + Tr χ_y Tr ψ_y = θ_b(ι_b(ι^a ψ) χ)`. -/
theorem bundleSector_cardy {B₀ : Type} (d : B₀ → ℕ × ℕ) :
    (bundleSector d).CardyCondition (bundleTransition d) := by
  intro a b ψ χ
  have hf : ((bundleSector d).mul b a a).flip ψ ∘ₗ (bundleSector d).mul b b a χ =
      ((rectMul _ _ _).flip ψ.1 ∘ₗ rectMul _ _ _ χ.1).prodMap
        ((rectMul _ _ _).flip ψ.2 ∘ₗ rectMul _ _ _ χ.2) := rfl
  rw [hf, LinearMap.trace_prodMap', rectMul_cardy_trace, rectMul_cardy_trace]
  change χ.1.trace * ψ.1.trace + χ.2.trace * ψ.2.trace =
    (algebraMap ℚ _ ψ.1.trace * χ.1).trace + (algebraMap ℚ _ ψ.2.trace * χ.2).trace
  simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- Bundles over two points as an open and closed algebra over `ℚ × ℚ`. -/
def bundleAlgebra {B₀ : Type} (d : B₀ → ℕ × ℕ) : OpenClosedAlgebra ℚ twoPointClosed B₀ where
  A := bundleSector d
  perfect := bundleSector_hasPerfectPairing d
  T := bundleTransition d
  cardy := bundleSector_cardy d

/-- The branes `ℚ^r` supported at `x` only: ranks `(r, 0)`. -/
abbrev pointRanks (r : ℕ) : ℕ × ℕ := (r, 0)

/-- The point branes enlarged by the brane `ℚ` at `y` (at `none`, ranks `(0, 1)`). -/
abbrev enlargedRanks : Option ℕ → ℕ × ℕ
  | none => (0, 1)
  | some r => (r, 0)

/-- The inclusion of the point branes into the enlarged branes. -/
def pointInclusion : (bundleAlgebra pointRanks).A.BoundaryCondition ⥤
    (bundleAlgebra enlargedRanks).A.BoundaryCondition where
  obj r := (some r : Option ℕ)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The enlargement of the point branes by the brane `ℚ` at `y`. -/
def pointEnlargement : (bundleAlgebra pointRanks).Enlargement where
  B₀' := Option ℕ
  𝒯' := bundleAlgebra enlargedRanks
  F := pointInclusion
  full := ⟨fun f => ⟨f, rfl⟩⟩
  faithful := ⟨fun h => h⟩
  trace_map _ _ := rfl
  closedToOpen_map _ _ := rfl
  openToClosed_map _ _ := rfl

/-- Non-instance (separating): over `C = (ℚ, id)`, an open and closed algebra on one boundary
condition whose spaces `O` are all zero (such as `zeroSector`, which is additive Karoubian) is not
maximal: the enlargement by the brane `ℚ` (`zeroEnlargement`) has an object `ℚ` that is not
isomorphic to the zero brane.
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
theorem zeroSectorOverK_not_isMaximal
    (𝒯 : OpenClosedAlgebra ℚ
      { carrier := ℚ, form := LinearMap.id,
        isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 hI⟩ } Unit)
    (h0 : ∀ a b : Unit, Subsingleton (𝒯.A.O a b)) : ¬ 𝒯.IsMaximal := by
  intro h
  have := h (zeroEnlargement 𝒯 h0)
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (zeroEnlargement 𝒯 h0).F
    (none : Option Unit)
  let m : Matrix (Fin 1) (Fin 0) ℚ := e.hom
  let n : Matrix (Fin 0) (Fin 1) ℚ := e.inv
  have h1 : m * n = 1 := e.inv_hom_id
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply] at h2

/-- Non-instance: `zeroSector` over `(ℚ, id)` is not maximal, though it is additive Karoubian
(`zeroSector_isAdditiveKaroubian`).
Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
theorem zeroOverRat_not_isMaximal : ¬ zeroOverRat.IsMaximal :=
  zeroSectorOverK_not_isMaximal zeroOverRat fun _ _ => inferInstanceAs (Subsingleton PUnit)

/-- Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
theorem zeroAlgebraOverZero_isMaximal : zeroOverZero.IsMaximal := by
  intro E
  have hone : ∀ b : E.B₀', E.𝒯'.A.one b = 0 := fun b => by
    rw [← E.𝒯'.T.map_one b, show (1 : zeroClosedAlg.carrier) = 0 from Subsingleton.elim _ _,
      map_zero]
  have hz : ∀ (a b : E.B₀') (x : E.𝒯'.A.O a b), x = 0 := fun a b x => by
    rw [← E.𝒯'.A.one_mul a b x, hone, map_zero, LinearMap.zero_apply]
  exact ⟨fun Y => ⟨(), ⟨Iso.mk 0 0 ((hz _ _ _).trans (hz _ _ _).symm)
    ((hz _ _ _).trans (hz _ _ _).symm)⟩⟩⟩

/-- Catalogue: qt-def-maximal-category-of-boundary-conditions. -/
theorem pointBrane_not_isMaximal : ¬ (bundleAlgebra pointRanks).IsMaximal := by
  intro h
  have := h pointEnlargement
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage pointEnlargement.F (none : Option ℕ)
  let m : bundleO enlargedRanks none (some a) := e.hom
  let n : bundleO enlargedRanks (some a) none := e.inv
  have h1 : bundleMul enlargedRanks none (some a) none m n = (1, 1) := e.inv_hom_id
  have h2 := congrFun (congrFun (congrArg Prod.snd h1) 0) 0
  simp at h2

/-- With no boundary conditions `B` is not additive Karoubian (the empty direct sum is missing).
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem emptySector_not_isAdditiveKaroubian : ¬ emptySector.IsAdditiveKaroubian := by
  intro h
  have : emptySector.toCompletion.EssSurj := h
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage emptySector.toCompletion
    ((toKaroubi _).obj { ι := Empty, X := Empty.elim })
  exact a.elim

/-- One boundary condition with `O = ℚ` is not additive Karoubian (no zero object).
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem unitSector_not_isAdditiveKaroubian : ¬ unitSector.IsAdditiveKaroubian := by
  intro h
  have : unitSector.toCompletion.EssSurj := h
  let Z : unitSector.Completion := ⟨(Mat_.embedding _).obj (), 0, by simp⟩
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage unitSector.toCompletion Z
  have hZ : 𝟙 Z = 0 := Karoubi.hom_ext _ _ rfl
  have h0 : unitSector.toCompletion.map (𝟙 a) = unitSector.toCompletion.map 0 := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, ← e.hom_inv_id,
      ← Category.id_comp e.inv, hZ, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := ℚ) (unitSector.toCompletion.map_injective h0)

/-- The zero theory with one boundary condition is additive Karoubian.
Catalogue: qt-con-adjoining-direct-sums-and-split-idempotents-to-the-category. -/
theorem zeroSector_isAdditiveKaroubian : zeroSector.IsAdditiveKaroubian := by
  show zeroSector.toCompletion.EssSurj
  exact ⟨fun Y => ⟨(), ⟨Iso.mk 0 0 (Karoubi.hom_ext _ _ rfl) (Karoubi.hom_ext _ _ rfl)⟩⟩⟩

end MaximalSanity
