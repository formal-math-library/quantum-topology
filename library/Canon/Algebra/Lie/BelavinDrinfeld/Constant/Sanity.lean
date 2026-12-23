/-
Tests for the constant r-matrix of a Belavin–Drinfeld triple.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.Lie.ClassicalRMatrix.Adapted
import Canon.Lemmas.Lie.ClassicalRMatrix.ConstantOperator
import Canon.Lemmas.Lie.Sl3Roots
import Canon.Lemmas.Lie.TrigonometricRMatrix.Extraction
import Canon.Lemmas.Lie.TypeATwoRoots
import Canon.Lemmas.LieSuper.SlTrace.Simple

/-!
# Tests for `Canon.Algebra.Lie.BelavinDrinfeld.Constant`

The example is `sl₃` over the rationals with the trace form and its Cartan subalgebra of diagonal
matrices: the two simple roots have square length `2`, the triple sends `α₀` to `α₁`, the root
vectors are the elementary matrices, adapted through the cyclic permutation of coordinates, the
Cartan part is `Ω₀ / 2 + (h₀ ⊗ h₁ - h₁ ⊗ h₀) / 6`, and the r-matrix has its single wedge term
`E₁₀ ∧ E₁₂`.  That r-matrix solves the classical Yang–Baxter equation and its symmetrisation is the
Casimir tensor; the Cartan parts form affine spaces, a point for this triple and a line for the
empty one.  In `sl₄`, for the triple `α₁ ↦ α₂ ↦ α₃`, some normalised root vectors are not adapted; in `sl₃`,
for a form that is not invariant, halved elementary matrices are normalised and not adapted.
-/

noncomputable section

open LieModule Module TensorProduct

namespace LieAlgebra.BelavinDrinfeld.ConstantSanity

open SpecialLinear Sl3Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of the example. -/
abbrev g₃ : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) := sl (Fin 3) ℚ

/-- The labelled simple roots of the example. -/
abbrev α : basis.base.support → Dual ℚ cartan := simpleRoot basis.base

/-- The elementary matrix at an entry off the diagonal. -/
abbrev E (i j : Fin 3) (hij : i ≠ j) : g₃ := single i j hij (1 : ℚ)

/-! ## The form, the roots and their heights -/

/-- The two labels. -/
def lab : Fin 2 ≃ basis.base.support := basis.baseSupportEquiv

/-- The label of the first simple root. -/
abbrev γ₀ : basis.base.support := lab 0

/-- The label of the second simple root. -/
abbrev γ₁ : basis.base.support := lab 1

/-- The simple roots are the roots of the Chevalley generators. -/
theorem simpleRoot_lab (k : Fin 2) : α (lab k) = basis.baseSupp k := by
  exact basis.coe_baseSupportEquiv_apply k

/-- The simple roots take the values of the Cartan matrix. -/
theorem simpleRoot_values :
    α γ₀ (basis.h' 0) = 2 ∧ α γ₀ (basis.h' 1) = -1 ∧
      α γ₁ (basis.h' 0) = -1 ∧ α γ₁ (basis.h' 1) = 2 := by
  simp only [simpleRoot_lab]
  exact baseSupp_values

/-- The first simple root takes the value `2` at its coroot. -/
theorem simpleRoot_apply_h' :
    simpleRoot basis.base (basis.baseSupportEquiv 0) (basis.h' 0) = 2 :=
  simpleRoot_values.1

/-- A simple root is the root of its label. -/
theorem simpleRoot_eq_coe {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsTriangularizable K H g] (b : (IsKilling.rootSystem H).Base) (γ : b.support) :
    (IsKilling.rootSystem H).root γ.1 = simpleRoot b γ ∧
      ∀ x : H, γ.1.1 x = simpleRoot b γ x :=
  ⟨rfl, fun _ => rfl⟩

/-- The simple roots are independent. -/
theorem simpleRoot_linearIndependent : LinearIndependent ℚ (α) :=
  basis.base.linearIndepOn_root

/-- The products of the simple roots in the trace form are the Cartan matrix of `A₂`. -/
theorem dualForm_simpleRoot (i j : Fin 2) :
    cartan.dualForm traceForm (α (lab i)) (α (lab j)) =
      (basis.A i j : ℚ) := by
  rw [simpleRoot_lab, simpleRoot_lab,
    basis.dualForm_baseSupp_of_lieInvariant lieInvariant_traceForm
      (fun k => by rw [traceForm_f_e]; exact one_ne_zero),
    traceForm_f_e, div_one]

/-- The height of a root is the sum of its values at the two coroots. -/
theorem height_cast (β : cartan.root) :
    (basis.base.height β : ℚ) = β.1 (basis.h' 0) + β.1 (basis.h' 1) := by
  obtain ⟨f, -, -, hf⟩ := basis.base.exists_root_eq_sum_int β
  rw [RootPairing.Base.height_eq_sum hf, Int.cast_sum]
  have e : ∀ j ∈ basis.base.support,
      (IsKilling.rootSystem cartan).root j (basis.h' 0) +
        (IsKilling.rootSystem cartan).root j (basis.h' 1) = 1 := by
    intro j hj
    obtain ⟨k, hk⟩ := lab.surjective ⟨j, hj⟩
    obtain rfl : (lab k : cartan.root) = j := congrArg Subtype.val hk
    have h := baseSupp_values
    change α (lab k) (basis.h' 0) +
      α (lab k) (basis.h' 1) = 1
    rw [simpleRoot_lab]
    match k with
    | 0 => rw [h.1, h.2.1]; norm_num
    | 1 => rw [h.2.2.1, h.2.2.2]; norm_num
  change _ = (IsKilling.rootSystem cartan).root β (basis.h' 0) +
    (IsKilling.rootSystem cartan).root β (basis.h' 1)
  rw [hf, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ← smul_add, e j hj, zsmul_one]

/-- A root is fixed by its values at the coroots. -/
theorem root_ext {β δ : cartan.root} (h0 : β.1 (basis.h' 0) = δ.1 (basis.h' 0))
    (h1 : β.1 (basis.h' 1) = δ.1 (basis.h' 1)) : β = δ := by
  have : (β.1 : Dual ℚ cartan) = δ.1 := dual_ext h0 h1
  exact Subtype.ext (Weight.ext fun x => LinearMap.congr_fun this x)

/-- The sum of the simple roots as a root. -/
theorem exists_root_sum : ∃ δ : cartan.root,
    (IsKilling.rootSystem cartan).root δ = α γ₀ + α γ₁ := by
  have hval := simpleRoot_values
  let φ := α γ₀ + α γ₁
  have hmem : E 0 2 (by decide) ∈ rootSpace cartan φ :=
    single_mem_rootSpace _ _ _ φ fun k => by
      fin_cases k <;> simp [φ, hval, h'_apply] <;> norm_num
  have hne : genWeightSpace g₃ (φ : cartan → ℚ) ≠ ⊥ := fun e => by
    have h0 : E 0 2 (by decide) ∈ (⊥ : LieSubmodule ℚ cartan g₃) := e.le hmem
    have h := congrArg (fun z : g₃ => z.1 0 2) ((LieSubmodule.mem_bot _).1 h0)
    simp [val_single] at h
  let w : Weight ℚ cartan g₃ := ⟨φ, hne⟩
  have hw : w.IsNonZero := fun e => by
    have h := congrFun e (basis.h' 0)
    simp [w, φ, hval] at h
    norm_num at h
  exact ⟨⟨w, by simpa using hw⟩, rfl⟩

/-! ## The Casimir tensor of the Cartan subalgebra -/

/-- Contracting the tensor by the linear form `B (·, z)` returns `z`. -/
theorem cartanCasimir_contract (z : cartan) :
    TensorProduct.lid ℚ cartan (((traceForm.flip (z : sl (Fin 3) ℚ)).comp
      (cartan.incl : cartan →ₗ[ℚ] sl (Fin 3) ℚ)).rTensor cartan
      (cartanCasimir traceForm cartan)) = z :=
  casimirTensor_restrict_contract z

/-- The explicit tensor `(2 h₀⊗h₀ + h₀⊗h₁ + h₁⊗h₀ + 2 h₁⊗h₁) / 3`. -/
def omega₀ : cartan ⊗[ℚ] cartan :=
  (3⁻¹ : ℚ) • ((2 : ℚ) • (basis.h' 0 ⊗ₜ[ℚ] basis.h' 0) + basis.h' 0 ⊗ₜ[ℚ] basis.h' 1 +
    basis.h' 1 ⊗ₜ[ℚ] basis.h' 0 + (2 : ℚ) • (basis.h' 1 ⊗ₜ[ℚ] basis.h' 1))

/-- The value of the Casimir tensor of the Cartan subalgebra. -/
theorem cartanCasimir_value : cartanCasimir traceForm cartan = omega₀ :=
  casimirTensor_restrict_traceForm

open Classical in
/-- For an invariant form on a Lie algebra with a Cartan subalgebra the tensor is the component in
`H ⊗ H` of the Casimir tensor: the rest lies in the products of opposite root spaces. -/
theorem cartanCasimir_component {K g : Type} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g} {c : K}
    (b : (IsKilling.rootSystem H).Base) (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) {e : Dual K H → g}
    (he : IsNormalisedRootVectors B H e) :
    casimirTensor B =
      TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) (cartanCasimir B H) +
        ∑ β : H.root, if b.IsPos β then
          e ((IsKilling.rootSystem H).root β) ⊗ₜ[K] e (-(IsKilling.rootSystem H).root β) +
            e (-(IsKilling.rootSystem H).root β) ⊗ₜ[K] e ((IsKilling.rootSystem H).root β)
          else 0 :=
  casimirTensor_eq_rootVectors b hc hB he

/-- The zero form gives the zero tensor. -/
theorem cartanCasimir_zero : cartanCasimir (0 : LinearMap.BilinForm ℚ g₃) cartan = 0 := by
  unfold cartanCasimir casimirTensor
  refine dif_neg fun h => basis.h'_ne_zero 0 (h.1 (LinearMap.ext fun x => ?_))
  rfl

/-! ## Triples -/

/-- The triple without labels. -/
def emptyTriple : BelavinDrinfeldTriple (cartan.dualForm traceForm) (α) where
  source := ∅
  target := ∅
  map := Equiv.refl _
  form_map γ := absurd γ.2 (Finset.notMem_empty _)
  nilpotent γ := absurd γ.2 (Finset.notMem_empty _)

/-- The two labels differ. -/
theorem label_ne : γ₁ ≠ γ₀ := fun h => zero_ne_one (lab.injective h).symm

/-- The triple sending one label to another of the same length. -/
def singleTriple {V ι : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    {φ : ι → V} (a b : ι) (hne : b ≠ a) (h : B (φ b) (φ b) = B (φ a) (φ a)) :
    BelavinDrinfeldTriple B φ where
  source := {a}
  target := {b}
  map :=
    { toFun := fun _ => ⟨b, Finset.mem_singleton_self _⟩
      invFun := fun _ => ⟨a, Finset.mem_singleton_self _⟩
      left_inv := fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm }
  form_map := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := Finset.mem_singleton.1 hx
    obtain rfl := Finset.mem_singleton.1 hy
    exact h
  nilpotent γ := ⟨0, fun _ => γ, rfl, fun j => j.elim0, by simpa using hne⟩

/-- The triple `α₀ ↦ α₁`. -/
def triple : BelavinDrinfeldTriple (cartan.dualForm traceForm) (α) :=
  singleTriple γ₀ γ₁ label_ne (((dualForm_simpleRoot 1 1).trans (by norm_num [basis])).trans
    (dualForm_simpleRoot 0 0).symm)

/-- The extension of a triple with one label. -/
theorem singleTriple_maps_iff {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    {B : LinearMap.BilinForm ℚ V} {φ : ι → V} (a b : ι) (hne : b ≠ a)
    (h : B (φ b) (φ b) = B (φ a) (φ a)) (x y : V) :
    (singleTriple a b hne h).Maps x y ↔ ∃ c : ℤ, x = c • φ a ∧ y = c • φ b := by
  have hu : (Finset.univ : Finset (singleTriple a b hne h).source) =
      {⟨a, Finset.mem_singleton_self _⟩} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun z _ => Subtype.ext (Finset.mem_singleton.1 z.2)⟩
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c ⟨a, Finset.mem_singleton_self _⟩,
      by rw [hu, Finset.sum_singleton], by rw [hu, Finset.sum_singleton]; rfl⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨fun _ => c, by rw [hu, Finset.sum_singleton], by rw [hu, Finset.sum_singleton]; rfl⟩

/-- The extension of the triple is `c α₀ ↦ c α₁`. -/
theorem triple_maps_iff (x y : Dual ℚ cartan) :
    triple.Maps x y ↔ ∃ c : ℤ, x = c • α γ₀ ∧ y = c • α γ₁ :=
  singleTriple_maps_iff γ₀ γ₁ _ _ x y

/-- On the roots the triple is `±α₀ ↦ ±α₁`. -/
theorem triple_maps_root {β : cartan.root} {β' : Dual ℚ cartan}
    (h : triple.Maps ((IsKilling.rootSystem cartan).root β) β') :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (IsKilling.rootSystem cartan).root β = c • α γ₀ ∧
      β' = c • α γ₁ := by
  obtain ⟨c, h1, h2⟩ := (triple_maps_iff _ _).1 h
  refine ⟨c, ?_, h1, h2⟩
  have e0 : β.1 (basis.h' 0) = (c : ℚ) * 2 := by
    simpa [simpleRoot_values] using LinearMap.congr_fun h1 (basis.h' 0)
  have e1 : β.1 (basis.h' 1) = -(c : ℚ) := by
    simpa [simpleRoot_values] using LinearMap.congr_fun h1 (basis.h' 1)
  have hc : (c : ℚ) = 1 ∨ (c : ℚ) = -1 := by
    rcases root_values β with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      first | (left; linarith) | (right; linarith)
  exact_mod_cast hc

/-! ## Root vectors -/

/-- The elementary matrix of each root. -/
def rootVector (φ : Dual ℚ cartan) : g₃ :=
  let p := (φ (basis.h' 0), φ (basis.h' 1))
  if p = (2, -1) then E 0 1 (by decide) else if p = (-2, 1) then E 1 0 (by decide)
  else if p = (-1, 2) then E 1 2 (by decide) else if p = (1, -2) then E 2 1 (by decide)
  else if p = (1, 1) then E 0 2 (by decide) else if p = (-1, -1) then E 2 0 (by decide) else 0

/-- The vectors of the roots `±α₀`, `±α₁`, `±(α₀ + α₁)`. -/
theorem rootVector_values :
    rootVector (α γ₀) = E 0 1 (by decide) ∧ rootVector (-α γ₀) = E 1 0 (by decide) ∧
      rootVector (α γ₁) = E 1 2 (by decide) ∧ rootVector (-α γ₁) = E 2 1 (by decide) ∧
      rootVector (α γ₀ + α γ₁) = E 0 2 (by decide) ∧
      rootVector (-(α γ₀ + α γ₁)) = E 2 0 (by decide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rootVector, simpleRoot_values]

/-- The diagonal coordinates of the coroots, as integers. -/
def coord (k : Fin 2) (i : Fin 3) : ℤ :=
  if i = k.castSucc then 1 else if i = k.succ then -1 else 0

/-- The diagonal of a coroot. -/
theorem h'_diag (k : Fin 2) (i : Fin 3) : (basis.h' k : g₃).1 i i = (coord k i : ℚ) := by
  rw [h'_apply, if_pos rfl, coord]
  split_ifs <;> norm_num

/-- An elementary matrix is a root vector for the differences of coordinates. -/
theorem single_mem (i j : Fin 3) (hij : i ≠ j) {φ : Dual ℚ cartan} (n : Fin 2 → ℤ)
    (hn : ∀ k, φ (basis.h' k) = (n k : ℚ)) (hk : ∀ k, n k = coord k i - coord k j) :
    E i j hij ∈ rootSpace cartan φ :=
  single_mem_rootSpace i j hij φ fun k => by
    rw [h'_diag, h'_diag, hn k, hk k, Int.cast_sub]

/-- The elementary matrices are normalised root vectors. -/
theorem rootVector_normalised : IsNormalisedRootVectors traceForm cartan rootVector := by
  intro β
  change rootVector (β.1 : Dual ℚ cartan) ∈ rootSpace cartan (β.1 : Dual ℚ cartan) ∧
    traceForm (rootVector (β.1 : Dual ℚ cartan)) (rootVector (-(β.1 : Dual ℚ cartan))) = 1
  have key : ∀ (i j : Fin 3) (hij : i ≠ j) (n : Fin 2 → ℤ),
      β.1 (basis.h' 0) = (n 0 : ℚ) ∧ β.1 (basis.h' 1) = (n 1 : ℚ) →
      (∀ k, n k = coord k i - coord k j) →
      rootVector (β.1 : Dual ℚ cartan) = E i j hij →
      rootVector (-(β.1 : Dual ℚ cartan)) = E j i hij.symm →
      rootVector (β.1 : Dual ℚ cartan) ∈ rootSpace cartan (β.1 : Dual ℚ cartan) ∧
        traceForm (rootVector (β.1 : Dual ℚ cartan)) (rootVector (-(β.1 : Dual ℚ cartan))) = 1 := by
    intro i j hij n hn hk e1 e2
    rw [e1, e2]
    exact ⟨single_mem i j hij n (fun k => by match k with | 0 => exact hn.1 | 1 => exact hn.2) hk,
      by simp [traceForm_apply, val_single]⟩
  rcases root_values β with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h
  · refine key 0 1 (by decide) ![2, -1] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]
  · refine key 1 2 (by decide) ![-1, 2] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]
  · refine key 0 2 (by decide) ![1, 1] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]
  · refine key 1 0 (by decide) ![-2, 1] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]
  · refine key 2 1 (by decide) ![1, -2] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]
  · refine key 2 0 (by decide) ![-1, -1] (by simp [h]) (by decide) ?_ ?_ <;>
      norm_num [rootVector, h]

/-- Normalised root vectors exist. -/
theorem exists_normalised :
    ∃ e : Dual ℚ cartan → sl (Fin 3) ℚ, IsNormalisedRootVectors traceForm cartan e :=
  ⟨rootVector, rootVector_normalised⟩

/-- Twice the elementary matrices are not normalised. -/
theorem two_rootVector_not_normalised :
    ¬IsNormalisedRootVectors traceForm cartan fun φ => (2 : ℚ) • rootVector φ := by
  intro h
  have h1 : traceForm ((2 : ℚ) • rootVector (α γ₀)) ((2 : ℚ) • rootVector (-α γ₀)) = 1 :=
    (h (γ₀).1).2
  simp only [rootVector_values, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  norm_num [traceForm_apply, val_single, Matrix.trace, Matrix.mul_apply] at h1

/-- The transposed elementary matrices lie in the wrong root spaces. -/
theorem neg_rootVector_not_normalised :
    ¬IsNormalisedRootVectors traceForm cartan fun φ => rootVector (-φ) := by
  intro h
  have h1 : rootVector (-α γ₀) ∈ rootSpace cartan (α γ₀) := (h (γ₀).1).1
  rw [rootVector_values.2.1] at h1
  have h2 := apply_eq_of_mem_rootSpace h1 (i := 1) (j := 0) (by simp [val_single]) 0
  norm_num [simpleRoot_values, h'_apply] at h2

/-! ## Subalgebras of sets of simple roots -/

/-- The empty set generates the zero subalgebra. -/
theorem rootSubalgebra_empty : rootSubalgebra (α) ∅ = ⊥ := by
  simp [rootSubalgebra, LieSubalgebra.span_empty]

/-- A root space is the line of an elementary matrix. -/
theorem eq_smul_of_mem_rootSpace {φ : Dual ℚ cartan} {z : g₃} (hz : z ∈ rootSpace cartan φ)
    {i j : Fin 3} (hij : i ≠ j) (n : Fin 2 → ℤ) (hn : ∀ k, φ (basis.h' k) = (n k : ℚ))
    (hne : ∀ a b : Fin 3, (a, b) ≠ (i, j) → ∃ k : Fin 2, n k ≠ coord k a - coord k b) :
    z = z.1 i j • E i j hij := by
  apply Subtype.ext
  ext a b
  rw [SetLike.val_smul, val_single, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, mul_zero]
    by_contra hz0
    obtain ⟨k, hk⟩ := hne a b fun e => h ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩
    have := apply_eq_of_mem_rootSpace hz hz0 k
    rw [hn k, h'_diag, h'_diag] at this
    exact hk (by exact_mod_cast this)

/-- The two root spaces of a simple root are the lines of its two generators. -/
theorem mem_rootSpace_iff (k : Fin 2) (z : g₃) :
    (z ∈ rootSpace cartan (α (lab k)) ↔ ∃ c : ℚ, z = c • basis.e k) ∧
      (z ∈ rootSpace cartan ⇑(-α (lab k)) ↔ ∃ c : ℚ, z = c • basis.f k) := by
  have hp : ∀ l, α (lab k) (basis.h' l) = (basis.A k l : ℚ) := fun l => by
    rw [simpleRoot_lab, basis.baseSupp_apply_h']
  have hm : ∀ l, (-α (lab k)) (basis.h' l) = ((-(basis.A k l) : ℤ) : ℚ) :=
    fun l => by rw [LinearMap.neg_apply, hp, Int.cast_neg]
  let A₂ : Fin 2 → Fin 2 → ℤ := fun a b => if a = b then 2 else -1
  have eA : ∀ a b, basis.A a b = A₂ a b := fun a b => by fin_cases a <;> fin_cases b <;> rfl
  have hA : ∀ k l : Fin 2, basis.A k l = coord l k.castSucc - coord l k.succ := by
    simp only [eA, A₂]; decide
  have h₁ : ∀ k : Fin 2, ∀ a b : Fin 3, (a, b) ≠ (k.castSucc, k.succ) →
      ∃ l, basis.A k l ≠ coord l a - coord l b := by
    simp only [eA, A₂]; decide
  have h₂ : ∀ k : Fin 2, ∀ a b : Fin 3, (a, b) ≠ (k.succ, k.castSucc) →
      ∃ l, -basis.A k l ≠ coord l a - coord l b := by
    simp only [eA, A₂]; decide
  constructor <;> constructor
  · intro hz
    exact ⟨_, eq_smul_of_mem_rootSpace hz (i := k.castSucc) (j := k.succ)
      (Fin.castSucc_lt_succ.ne) _ hp (h₁ k)⟩
  · rintro ⟨c, rfl⟩
    exact SMulMemClass.smul_mem c
      (single_mem k.castSucc k.succ (Fin.castSucc_lt_succ.ne) _ hp (hA k))
  · intro hz
    exact ⟨_, eq_smul_of_mem_rootSpace hz (i := k.succ) (j := k.castSucc)
      (Fin.castSucc_lt_succ.ne') _ hm (h₂ k)⟩
  · rintro ⟨c, rfl⟩
    exact SMulMemClass.smul_mem c
      (single_mem k.succ k.castSucc (Fin.castSucc_lt_succ.ne') _ hm fun l => by
        rw [hA k l, neg_sub])

/-- The subalgebra of one simple root is generated by its two elementary matrices. -/
theorem rootSubalgebra_singleton (k : Fin 2) :
    rootSubalgebra (α) {lab k} =
      LieSubalgebra.lieSpan ℚ g₃ {basis.e k, basis.f k} := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_) (LieSubalgebra.lieSpan_le.2 ?_)
  · intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨γ, hγ, hz⟩ := hz
    rw [Finset.mem_singleton.1 hγ] at hz
    rcases hz with hz | hz
    · obtain ⟨c, rfl⟩ := (mem_rootSpace_iff k z).1.1 hz
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl rfl))
    · obtain ⟨c, rfl⟩ := (mem_rootSpace_iff k z).2.1 hz
      exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inr rfl))
  · intro z hz
    refine LieSubalgebra.subset_lieSpan ?_
    simp only [Set.mem_iUnion]
    refine ⟨lab k, Finset.mem_singleton_self _, ?_⟩
    rcases hz with rfl | rfl
    · exact Or.inl ((mem_rootSpace_iff k _).1.2 ⟨1, (one_smul _ _).symm⟩)
    · exact Or.inr ((mem_rootSpace_iff k _).2.2 ⟨1, (one_smul _ _).symm⟩)

/-- The subalgebra of `α₀` holds `E₀₁`, `E₁₀` and `h₀`, but not `E₁₂`. -/
theorem rootSubalgebra_mem :
    E 0 1 (by decide) ∈ rootSubalgebra (α) {γ₀} ∧ E 1 0 (by decide) ∈ rootSubalgebra (α) {γ₀} ∧
      (basis.h' 0 : g₃) ∈ rootSubalgebra (α) {γ₀} ∧
      E 1 2 (by decide) ∉ rootSubalgebra (α) {γ₀} := by
  rw [rootSubalgebra_singleton]
  have he : basis.e 0 ∈ LieSubalgebra.lieSpan ℚ g₃ {basis.e 0, basis.f 0} :=
    LieSubalgebra.subset_lieSpan (Or.inl rfl)
  have hf : basis.f 0 ∈ LieSubalgebra.lieSpan ℚ g₃ {basis.e 0, basis.f 0} :=
    LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hh : basis.h 0 ∈ LieSubalgebra.lieSpan ℚ g₃ {basis.e 0, basis.f 0} := by
    rw [← (basis.sl2 0).lie_e_f]
    exact LieSubalgebra.lie_mem _ he hf
  refine ⟨he, hf, hh, fun h => ?_⟩
  let S : LieSubalgebra ℚ g₃ :=
    { carrier := {x | ∀ a b : Fin 3, (a = 2 ∨ b = 2) → x.1 a b = 0}
      add_mem' := fun {x y} hx hy a b h => by
        change x.1 a b + y.1 a b = 0
        rw [hx a b h, hy a b h, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c x hx a b h => by
        change c • x.1 a b = 0
        rw [hx a b h, smul_zero]
      lie_mem' := fun {x y} hx hy a b h => by
        change (x.1 * y.1 - y.1 * x.1) a b = 0
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
        rcases h with rfl | rfl <;>
          simp [hx _ _ (Or.inl rfl), hy _ _ (Or.inl rfl), hx _ _ (Or.inr rfl),
            hy _ _ (Or.inr rfl)] }
  have hS : LieSubalgebra.lieSpan ℚ g₃ {basis.e 0, basis.f 0} ≤ S :=
    LieSubalgebra.lieSpan_le.2 fun x hx a b hab => by
      rcases hx with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
        simp_all [basis, Sl3Chevalley.e, Sl3Chevalley.f, val_single, Fin.ext_iff]
  have := hS h 1 2 (Or.inr rfl)
  simp [val_single] at this

/-- The subalgebra of a simple root holds the lowering generator. -/
theorem f_mem_rootSubalgebra :
    basis.f 0 ∈ rootSubalgebra (simpleRoot basis.base) {basis.baseSupportEquiv 0} :=
  rootSubalgebra_mem.2.1

/-! ## Adapted root vectors -/

/-- The cyclic permutation of the coordinates as an automorphism of `sl₃`. -/
def cyc : g₃ ≃ₗ⁅ℚ⁆ g₃ where
  toFun x := ⟨x.1.submatrix (· - 1) (· - 1), by
    change Matrix.trace (x.1.submatrix (· - 1) (· - 1)) = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.submatrix_apply] at h ⊢
    rw [show (0 : Fin 3) - 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
      show (2 : Fin 3) - 1 = 1 from rfl]
    linarith⟩
  invFun x := ⟨x.1.submatrix (· + 1) (· + 1), by
    change Matrix.trace (x.1.submatrix (· + 1) (· + 1)) = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.submatrix_apply] at h ⊢
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    linarith⟩
  left_inv x := Subtype.ext <| by ext a b; simp
  right_inv x := Subtype.ext <| by ext a b; simp
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' {x y} := Subtype.ext <| by
    change (x.1 * y.1 - y.1 * x.1).submatrix (Equiv.subRight (1 : Fin 3)) (Equiv.subRight 1) =
      x.1.submatrix (Equiv.subRight (1 : Fin 3)) (Equiv.subRight 1) *
          y.1.submatrix (Equiv.subRight (1 : Fin 3)) (Equiv.subRight 1) -
        y.1.submatrix (Equiv.subRight (1 : Fin 3)) (Equiv.subRight 1) *
          x.1.submatrix (Equiv.subRight (1 : Fin 3)) (Equiv.subRight 1)
    rw [Matrix.submatrix_sub, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl

/-- The entries of the permuted matrix. -/
theorem cyc_apply (x : g₃) (a b : Fin 3) : (cyc x).1 a b = x.1 (a - 1) (b - 1) := rfl

/-- The automorphism carries the generators of `α₀` to those of `α₁`. -/
theorem cyc_values : cyc (basis.e 0) = basis.e 1 ∧ cyc (basis.f 0) = basis.f 1 := by
  constructor <;> refine Subtype.ext ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    rfl

/-- An automorphism of the whole algebra that carries one subalgebra to the other and the vectors
along the triple makes normalised vectors adapted. -/
theorem isAdapted_of_aut {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsTriangularizable K H g] {B : LinearMap.BilinForm K g} {b : (IsKilling.rootSystem H).Base}
    {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)} {e : Dual K H → g}
    (he : IsNormalisedRootVectors B H e) (φ : g ≃ₗ⁅K⁆ g)
    (hmap : (rootSubalgebra (simpleRoot b) T.source).map φ.toLieHom =
      rootSubalgebra (simpleRoot b) T.target)
    (hval : ∀ (β : H.root) (β' : Dual K H), T.Maps ((IsKilling.rootSystem H).root β) β' →
      e ((IsKilling.rootSystem H).root β) ∈ rootSubalgebra (simpleRoot b) T.source ∧
        φ (e ((IsKilling.rootSystem H).root β)) = e β') : IsAdapted b T e :=
  ⟨he, LieEquiv.ofSubalgebras _ _ φ hmap, fun β β' h => ⟨(hval β β' h).1, (hval β β' h).2⟩⟩

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The elementary matrices are adapted to the triple. -/
theorem rootVector_adapted : IsAdapted basis.base triple rootVector := by
  refine isAdapted_of_aut rootVector_normalised cyc ?_ fun β β' h => ?_
  · change (rootSubalgebra (α) {γ₀}).map _ = rootSubalgebra (α) {γ₁}
    rewrite [rootSubalgebra_singleton, rootSubalgebra_singleton, LieSubalgebra.map_lieSpan,
      Set.image_pair]
    exact congrArg₂ (fun a b => LieSubalgebra.lieSpan ℚ g₃ {a, b}) cyc_values.1 cyc_values.2
  · obtain ⟨c, hc, h1, h2⟩ := triple_maps_root h
    rewrite [h1, h2]
    rcases hc with hc | hc <;> rewrite [hc]
    · rewrite [one_smul, one_smul, rootVector_values.1, rootVector_values.2.2.1]
      exact ⟨rootSubalgebra_mem.1, cyc_values.1⟩
    · rewrite [neg_smul, one_smul, neg_smul, one_smul, rootVector_values.2.1,
        rootVector_values.2.2.2.1]
      exact ⟨rootSubalgebra_mem.2.1, cyc_values.2⟩

/-- Adapted vectors are normalised. -/
theorem two_rootVector_not_adapted :
    ¬IsAdapted basis.base triple fun φ => (2 : ℚ) • rootVector φ :=
  fun h => two_rootVector_not_normalised h.1

/-- Zero vectors are adapted to no triple. -/
theorem zero_not_adapted :
    ∀ T : BelavinDrinfeldTriple (cartan.dualForm traceForm) (simpleRoot basis.base),
      ¬IsAdapted basis.base T fun _ => 0 := fun T h => by
  have h1 := (h.1 (γ₀).1).2
  rw [map_zero] at h1
  exact zero_ne_one h1

/-- Adapted vectors have the same structure constants on the span and on its image. -/
theorem isAdapted_lie {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsTriangularizable K H g] {B : LinearMap.BilinForm K g} {b : (IsKilling.rootSystem H).Base}
    {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)}
    {e : Dual K H → g} (he : IsAdapted b T e) {β₁ β₂ β₃ : H.root}
    {δ₁ δ₂ δ₃ : Dual K H} (h₁ : T.Maps ((IsKilling.rootSystem H).root β₁) δ₁)
    (h₂ : T.Maps ((IsKilling.rootSystem H).root β₂) δ₂)
    (h₃ : T.Maps ((IsKilling.rootSystem H).root β₃) δ₃) (c : K)
    (h : ⁅e ((IsKilling.rootSystem H).root β₁), e ((IsKilling.rootSystem H).root β₂)⁆ =
      c • e ((IsKilling.rootSystem H).root β₃)) :
    ⁅e δ₁, e δ₂⁆ = c • e δ₃ := by
  obtain ⟨-, θ, hθ⟩ := he
  obtain ⟨m₁, r₁⟩ := hθ _ _ h₁
  obtain ⟨m₂, r₂⟩ := hθ _ _ h₂
  obtain ⟨m₃, r₃⟩ := hθ _ _ h₃
  have e' : ⁅(⟨_, m₁⟩ : rootSubalgebra (simpleRoot b) T.source),
      (⟨_, m₂⟩ : rootSubalgebra (simpleRoot b) T.source)⁆ =
      c • (⟨_, m₃⟩ : rootSubalgebra (simpleRoot b) T.source) := Subtype.ext h
  have := congrArg Subtype.val (congrArg θ e')
  rw [LieEquiv.map_lie, LieSubalgebra.coe_bracket, map_smul] at this
  rw [← r₁, ← r₂, ← r₃]
  exact this

/-- Adapted vectors have the same values of double brackets on the span and on its image. -/
theorem isAdapted_lie_lie {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
    [IsTriangularizable K H g] {B : LinearMap.BilinForm K g} {b : (IsKilling.rootSystem H).Base}
    {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)}
    {e : Dual K H → g} (he : IsAdapted b T e) {β₁ β₂ β₃ β₄ : H.root}
    {δ₁ δ₂ δ₃ δ₄ : Dual K H} (h₁ : T.Maps ((IsKilling.rootSystem H).root β₁) δ₁)
    (h₂ : T.Maps ((IsKilling.rootSystem H).root β₂) δ₂)
    (h₃ : T.Maps ((IsKilling.rootSystem H).root β₃) δ₃)
    (h₄ : T.Maps ((IsKilling.rootSystem H).root β₄) δ₄) (c : K)
    (h : ⁅⁅e ((IsKilling.rootSystem H).root β₁), e ((IsKilling.rootSystem H).root β₂)⁆,
      e ((IsKilling.rootSystem H).root β₃)⁆ = c • e ((IsKilling.rootSystem H).root β₄)) :
    ⁅⁅e δ₁, e δ₂⁆, e δ₃⁆ = c • e δ₄ := by
  obtain ⟨-, θ, hθ⟩ := he
  obtain ⟨m₁, r₁⟩ := hθ _ _ h₁
  obtain ⟨m₂, r₂⟩ := hθ _ _ h₂
  obtain ⟨m₃, r₃⟩ := hθ _ _ h₃
  obtain ⟨m₄, r₄⟩ := hθ _ _ h₄
  have e' : ⁅⁅(⟨_, m₁⟩ : rootSubalgebra (simpleRoot b) T.source),
      (⟨_, m₂⟩ : rootSubalgebra (simpleRoot b) T.source)⁆,
      (⟨_, m₃⟩ : rootSubalgebra (simpleRoot b) T.source)⁆ =
      c • (⟨_, m₄⟩ : rootSubalgebra (simpleRoot b) T.source) := Subtype.ext h
  have := congrArg Subtype.val (congrArg θ e')
  rw [LieEquiv.map_lie, LieEquiv.map_lie, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket,
    map_smul] at this
  rw [← r₁, ← r₂, ← r₃, ← r₄]
  exact this

/-! ## A normalised pair of vectors that brackets differently -/

/-- The product of the two entries at the places of `±α₁`, in both orders. -/
def extraPairing : LinearMap.BilinForm ℚ g₃ :=
  let ent (i j : Fin 3) := Matrix.entryLinearMap ℚ ℚ i j ∘ₗ g₃.incl.toLinearMap
  (LinearMap.mul ℚ ℚ).compl₁₂ (ent 1 2) (ent 2 1) + (LinearMap.mul ℚ ℚ).compl₁₂ (ent 2 1) (ent 1 2)

/-- A symmetric form that agrees with the trace form on the Cartan subalgebra and pairs `E₁₂`
with `E₂₁` to `4`. -/
def unevenForm : LinearMap.BilinForm ℚ g₃ := Sl3Chevalley.traceForm + (3 : ℚ) • extraPairing

/-- The values of the uneven form. -/
theorem unevenForm_apply (x y : g₃) : unevenForm x y =
    Matrix.trace (x.1 * y.1) + 3 * (x.1 1 2 * y.1 2 1 + x.1 2 1 * y.1 1 2) := by
  simp [unevenForm, extraPairing, traceForm_apply, mul_add]

/-- The two forms agree on the forms of the Cartan subalgebra. -/
theorem dualForm_unevenForm :
    cartan.dualForm unevenForm = cartan.dualForm Sl3Chevalley.traceForm := by
  have h : unevenForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] g₃) (cartan.incl : cartan →ₗ[ℚ] g₃) =
      Sl3Chevalley.traceForm.compl₁₂ (cartan.incl : cartan →ₗ[ℚ] g₃) (cartan.incl : cartan →ₗ[ℚ] g₃) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change unevenForm x.1 y.1 = Sl3Chevalley.traceForm x.1 y.1
    rw [unevenForm_apply, traceForm_apply]
    rw [apply_eq_zero_of_mem_cartan x.2 1 2 (by decide),
      apply_eq_zero_of_mem_cartan x.2 2 1 (by decide)]
    ring
  unfold LieSubalgebra.dualForm
  rw [h]

/-- The triple `α₀ ↦ α₁` for the uneven form. -/
def unevenTriple : BelavinDrinfeldTriple (cartan.dualForm unevenForm) (α) :=
  singleTriple γ₀ γ₁ label_ne (by
    rw [dualForm_unevenForm]
    exact ((dualForm_simpleRoot 1 1).trans (by norm_num [basis])).trans
      (dualForm_simpleRoot 0 0).symm)

/-- Elementary matrices, halved at the places of `±α₁`. -/
def halfVector (φ : Dual ℚ cartan) : g₃ :=
  if (φ (basis.h' 0) = -1 ∧ φ (basis.h' 1) = 2) ∨ (φ (basis.h' 0) = 1 ∧ φ (basis.h' 1) = -2)
  then (2⁻¹ : ℚ) • rootVector φ else rootVector φ

/-- The values of the halved matrices at `±α₀` and `±α₁`. -/
theorem halfVector_values :
    halfVector (α γ₀) = E 0 1 (by decide) ∧ halfVector (-α γ₀) = E 1 0 (by decide) ∧
      halfVector (α γ₁) = (2⁻¹ : ℚ) • E 1 2 (by decide) ∧
      halfVector (-α γ₁) = (2⁻¹ : ℚ) • E 2 1 (by decide) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [halfVector, simpleRoot_values, rootVector_values]

/-- Non-example. The halved matrices are normalised for the uneven form and are not adapted: no
isomorphism sends `E₀₁`, `E₁₀` to `E₁₂ / 2`, `E₂₁ / 2`, as `[[E₀₁, E₁₀], E₀₁] = 2 E₀₁`. -/
theorem halfVector_not_adapted :
    IsNormalisedRootVectors unevenForm cartan halfVector ∧
      ¬IsAdapted basis.base unevenTriple halfVector := by
  refine ⟨fun β => ?_, fun h => ?_⟩
  · obtain ⟨hm, -⟩ := rootVector_normalised β
    set φ := (IsKilling.rootSystem cartan).root β
    have hφ : ∀ k, φ (basis.h' k) = β.1 (basis.h' k) := fun _ => rfl
    refine ⟨?_, ?_⟩
    · simp only [halfVector]
      split_ifs
      · exact Submodule.smul_mem _ _ hm
      · exact hm
    · rcases root_values β with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        norm_num [halfVector, rootVector, hφ, h, unevenForm_apply, val_single, Matrix.trace,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
          show ¬((0 : Fin 3) = 2) by decide, show ¬((2 : Fin 3) = 1) by decide,
          show ¬((1 : Fin 3) = 2) by decide]
  · let p : cartan.root := (γ₀).1
    let n : cartan.root := (IsKilling.rootSystem cartan).reflectionPerm (γ₀).1 (γ₀).1
    have hp : (IsKilling.rootSystem cartan).root p = α γ₀ := rfl
    have hn : (IsKilling.rootSystem cartan).root n = -α γ₀ := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]; rfl
    have mp : unevenTriple.Maps ((IsKilling.rootSystem cartan).root p) (α γ₁) :=
      (singleTriple_maps_iff γ₀ γ₁ _ _ _ _).2 ⟨1, by rw [hp, one_smul], (one_smul _ _).symm⟩
    have mn : unevenTriple.Maps ((IsKilling.rootSystem cartan).root n) (-α γ₁) :=
      (singleTriple_maps_iff γ₀ γ₁ _ _ _ _).2
        ⟨-1, by rw [hn, neg_smul, one_smul], by rw [neg_smul, one_smul]⟩
    have h2 := isAdapted_lie_lie h mp mn mp mp 2 (by
      rw [hp, hn, halfVector_values.1, halfVector_values.2.1]
      refine Subtype.ext ?_
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three,
          val_single] <;> norm_num)
    rw [halfVector_values.2.2.1, halfVector_values.2.2.2] at h2
    have := congrArg (fun x : g₃ => x.1 1 2) h2
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three,
      val_single] at this
    norm_num at this

/-! ## Cartan parts -/

/-- The antisymmetric tensor `h₀ ⊗ h₁ - h₁ ⊗ h₀`. -/
def skew₀ : cartan ⊗[ℚ] cartan :=
  basis.h' 0 ⊗ₜ[ℚ] basis.h' 1 - basis.h' 1 ⊗ₜ[ℚ] basis.h' 0

/-- A condition on the labels of a triple with one label is one condition. -/
theorem singleTriple_forall {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    {B : LinearMap.BilinForm ℚ V} {φ : ι → V} (a b : ι) (hne : b ≠ a)
    (h : B (φ b) (φ b) = B (φ a) (φ a)) (P : ι → ι → Prop) :
    (∀ γ : (singleTriple a b hne h).source, P γ ((singleTriple a b hne h).map γ)) ↔ P a b := by
  refine ⟨fun H => H ⟨a, Finset.mem_singleton_self _⟩, fun H γ => ?_⟩
  obtain ⟨x, hx⟩ := γ
  obtain rfl := Finset.mem_singleton.1 hx
  exact H

/-- The condition on a Cartan part, for the triple, is one equation. -/
theorem compatible_iff (r₀ : cartan ⊗[ℚ] cartan) :
    IsCompatibleCartanPart triple r₀ ↔
      r₀ + TensorProduct.comm ℚ cartan cartan r₀ = omega₀ ∧
        TensorProduct.lid ℚ cartan ((α γ₁).rTensor cartan r₀) +
          TensorProduct.rid ℚ cartan ((α γ₀).lTensor cartan r₀) = 0 :=
  (and_congr (by rw [cartanCasimir_value])
    (singleTriple_forall γ₀ γ₁ _ _ fun i j => TensorProduct.lid ℚ cartan
      ((α j).rTensor cartan r₀) + TensorProduct.rid ℚ cartan ((α i).lTensor cartan r₀) = 0))

/-- The symmetrisation of `Ω₀ / 2 + a (h₀ ⊗ h₁ - h₁ ⊗ h₀)`. -/
theorem symm_value (a : ℚ) :
    ((2⁻¹ : ℚ) • omega₀ + a • skew₀) +
      TensorProduct.comm ℚ cartan cartan ((2⁻¹ : ℚ) • omega₀ + a • skew₀) = omega₀ := by
  simp only [omega₀, skew₀, map_add, map_sub, map_smul, TensorProduct.comm_tmul]
  module

/-- The contraction of `Ω₀ / 2 + a (h₀ ⊗ h₁ - h₁ ⊗ h₀)`. -/
theorem contract_value (a : ℚ) :
    TensorProduct.lid ℚ cartan ((α γ₁).rTensor cartan ((2⁻¹ : ℚ) • omega₀ + a • skew₀)) +
      TensorProduct.rid ℚ cartan ((α γ₀).lTensor cartan ((2⁻¹ : ℚ) • omega₀ + a • skew₀)) =
    (2⁻¹ - 3 * a : ℚ) • (basis.h' 0 + basis.h' 1) := by
  simp only [omega₀, skew₀, map_add, map_sub, map_smul, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, simpleRoot_values]
  module

/-- Exactly `a = 1/6` makes `Ω₀ / 2 + a (h₀ ⊗ h₁ - h₁ ⊗ h₀)` compatible. -/
theorem compatible_value (a : ℚ) :
    IsCompatibleCartanPart triple ((2⁻¹ : ℚ) • omega₀ + a • skew₀) ↔ a = 6⁻¹ := by
  rewrite [compatible_iff, contract_value]
  refine ⟨fun h => ?_, fun h => ⟨symm_value a, by rw [h]; norm_num⟩⟩
  rcases smul_eq_zero.1 h.2 with h0 | h0
  · linarith
  · have := congrArg (fun x : cartan => (x : g₃).1 0 0) h0
    norm_num [h'_apply, Fin.ext_iff] at this

/-- A condition on the labels of a triple without labels holds. -/
theorem forall_of_source_empty {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    {B : LinearMap.BilinForm ℚ V} {φ : ι → V} (T : BelavinDrinfeldTriple B φ) (h : T.source = ∅)
    (P : T.source → Prop) (γ : T.source) : P γ :=
  absurd (h ▸ γ.2 : (γ : ι) ∈ (∅ : Finset ι)) (Finset.notMem_empty _)

/-- A triple with one target label has it as its only value. -/
theorem label_of_target {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {φ : ι → V} (T : BelavinDrinfeldTriple B φ) {b : ι}
    (ht : T.target = {b}) (γ : T.source) : (T.map γ : ι) = b :=
  Finset.mem_singleton.1 (ht ▸ (T.map γ).2)

/-- The equations of a compatible Cartan part, paired with a linear form `φ`. -/
theorem pairing_of_compatible {K g ι : Type*} [Field K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [CharZero K] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
    {β : ι → Dual K H} {T : BelavinDrinfeldTriple (H.dualForm B) β} {r₀ : H ⊗[K] H}
    (h : IsCompatibleCartanPart T r₀) (γ : T.source) (φ : Dual K H) :
    TensorProduct.lid K K (TensorProduct.map (β (T.map γ)) φ r₀) +
          TensorProduct.lid K K (TensorProduct.map φ (β γ) r₀) = 0 ∧
      2 * TensorProduct.lid K K (TensorProduct.map φ φ r₀) =
        TensorProduct.lid K K (TensorProduct.map φ φ (cartanCasimir B H)) := by
  have e : ∀ (ψ : Dual K H) (t : H ⊗[K] H),
      φ (TensorProduct.rid K H (ψ.lTensor H t)) =
          TensorProduct.lid K K (TensorProduct.map φ ψ t) ∧
        φ (TensorProduct.lid K H (ψ.rTensor H t)) =
          TensorProduct.lid K K (TensorProduct.map ψ φ t) ∧
        TensorProduct.lid K K (TensorProduct.map φ φ (TensorProduct.comm K H H t)) =
          TensorProduct.lid K K (TensorProduct.map φ φ t) := by
    intro ψ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  constructor
  · have h2 := congrArg φ (h.2 γ)
    rwa [map_add, map_zero, (e _ _).2.1, (e _ _).1] at h2
  · rw [← h.1, map_add, map_add, (e φ _).2.2, two_mul]

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The orientation of the condition: for a triple that sends `α₀` to `α₁`, a compatible Cartan
part takes the value `-1` on `(α₁, α₀)`, not on `(α₀, α₁)`. -/
theorem orientation_of_compatible :
    ∀ (T : BelavinDrinfeldTriple (cartan.dualForm traceForm) (simpleRoot basis.base))
      (r₀ : cartan ⊗[ℚ] cartan), T.source = {basis.baseSupportEquiv 0} →
      T.target = {basis.baseSupportEquiv 1} → IsCompatibleCartanPart T r₀ →
      TensorProduct.lid ℚ ℚ
        (TensorProduct.map (basis.baseSupp 1) (basis.baseSupp 0) r₀) = -1 := by
  intro T r₀ hs ht h
  have hm : basis.baseSupportEquiv 0 ∈ T.source := by
    rewrite [hs]
    exact Finset.mem_singleton_self _
  have hγ : (T.map ⟨_, hm⟩ : basis.base.support) = basis.baseSupportEquiv 1 :=
    label_of_target T ht ⟨_, hm⟩
  obtain ⟨h2, h1⟩ := pairing_of_compatible h ⟨_, hm⟩ (basis.baseSupp 0)
  have e : ∀ k, simpleRoot basis.base (basis.baseSupportEquiv k) = basis.baseSupp k :=
    fun k => basis.coe_baseSupportEquiv_apply k
  rw [hγ, e, e] at h2
  rw [cartanCasimir_value, omega₀] at h1
  simp only [map_add, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul,
    baseSupp_values] at h1
  linarith

/-- For the empty triple only the symmetrisation matters. -/
theorem compatible_empty (r₀ : cartan ⊗[ℚ] cartan) :
    IsCompatibleCartanPart emptyTriple r₀ ↔
      r₀ + TensorProduct.comm ℚ cartan cartan r₀ = omega₀ :=
  ⟨fun h => h.1.trans cartanCasimir_value, fun h => ⟨h.trans cartanCasimir_value.symm,
    forall_of_source_empty emptyTriple rfl fun γ => TensorProduct.lid ℚ cartan
      ((α (emptyTriple.map γ)).rTensor cartan r₀) +
      TensorProduct.rid ℚ cartan ((α γ).lTensor cartan r₀) = 0⟩⟩

/-! ## The r-matrix -/

/-- The standard part. -/
def standardPart : g₃ ⊗[ℚ] g₃ :=
  E 1 0 (by decide) ⊗ₜ[ℚ] E 0 1 (by decide) + E 2 1 (by decide) ⊗ₜ[ℚ] E 1 2 (by decide) +
    E 2 0 (by decide) ⊗ₜ[ℚ] E 0 2 (by decide)

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
open Classical in
/-- The sum over the positive roots runs over three roots. -/
theorem sum_isPos :
    (∑ β : cartan.root, if basis.base.IsPos β then
      rootVector (-(IsKilling.rootSystem cartan).root β) ⊗ₜ[ℚ]
        rootVector ((IsKilling.rootSystem cartan).root β) else 0) = standardPart := by
  obtain ⟨δ, hδ⟩ := exists_root_sum
  have hv := simpleRoot_values
  have hδ0 : δ.1 (basis.h' 0) = 1 := by
    have := LinearMap.congr_fun hδ (basis.h' 0)
    norm_num [hv] at this
    exact this
  have hδ1 : δ.1 (basis.h' 1) = 1 := by
    have := LinearMap.congr_fun hδ (basis.h' 1)
    norm_num [hv] at this
    exact this
  have hc := fun γ x => (simpleRoot_eq_coe basis.base γ).2 x
  have h00 : (γ₀).1.1 (basis.h' 0) = (2 : ℚ) := (hc _ _).trans hv.1
  have h01 : (γ₀).1.1 (basis.h' 1) = (-1 : ℚ) := (hc _ _).trans hv.2.1
  have h10 : (γ₁).1.1 (basis.h' 0) = (-1 : ℚ) := (hc _ _).trans hv.2.2.1
  have h11 : (γ₁).1.1 (basis.h' 1) = (2 : ℚ) := (hc _ _).trans hv.2.2.2
  have hset : Finset.univ.filter (fun β : cartan.root => basis.base.IsPos β) =
      {(γ₀).1, (γ₁).1, δ} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, RootPairing.Base.isPos_iff]
    rw [← Int.cast_pos (R := ℚ), height_cast]
    constructor
    · intro h
      rcases root_values β with e | e | e | e | e | e <;> simp only [Prod.mk.injEq] at e
      · exact Or.inl (root_ext (e.1.trans h00.symm) (e.2.trans h01.symm))
      · exact Or.inr (Or.inl (root_ext (e.1.trans h10.symm) (e.2.trans h11.symm)))
      · exact Or.inr (Or.inr (root_ext (e.1.trans hδ0.symm) (e.2.trans hδ1.symm)))
      all_goals (rw [e.1, e.2] at h; norm_num at h)
    · rintro (rfl | rfl | rfl)
      · rw [h00, h01]; norm_num
      · rw [h10, h11]; norm_num
      · rw [hδ0, hδ1]; norm_num
  have ne01 : (γ₀).1 ≠ (γ₁).1 := fun e => by rw [e, h10] at h00; norm_num at h00
  have ne0δ : (γ₀).1 ≠ δ := fun e => by rw [e, hδ0] at h00; norm_num at h00
  have ne1δ : (γ₁).1 ≠ δ := fun e => by rw [e, hδ0] at h10; norm_num at h10
  rw [← Finset.sum_filter, hset, Finset.sum_insert (by simp [ne01, ne0δ]),
    Finset.sum_insert (by simp [ne1δ]), Finset.sum_singleton, hδ]
  rewrite [(simpleRoot_eq_coe basis.base γ₀).1, (simpleRoot_eq_coe basis.base γ₁).1]
  simp only [rootVector_values, standardPart, add_assoc]

/-- The iterates of a triple with one label, the two labelled vectors being independent over the
integers: the first iterate is the extension, and no nonzero vector has a second. -/
theorem singleTriple_mapsPow {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    {B : LinearMap.BilinForm ℚ V} {φ : ι → V} (a b : ι) (hne : b ≠ a)
    (h : B (φ b) (φ b) = B (φ a) (φ a))
    (hli : ∀ c d : ℤ, c • φ b = d • φ a → c = 0) {k : ℕ} {x y : V} (hk : 1 ≤ k) (hx : x ≠ 0)
    (hm : (singleTriple a b hne h).MapsPow k x y) :
    k = 1 ∧ (singleTriple a b hne h).Maps x y := by
  have zero : ∀ n x, (singleTriple a b hne h).MapsPow n x 0 → x = 0 := by
    intro n
    induction n with
    | zero => exact fun x hx => hx
    | succ n ih =>
      rintro x ⟨z, hz, hz'⟩
      obtain ⟨c, rfl, h2⟩ := (singleTriple_maps_iff a b hne h _ _).1 hz'
      have hc : c = 0 := hli c 0 (by rw [zero_smul, ← h2])
      subst hc
      rw [zero_smul] at hz
      exact ih x hz
  match k, hk, hm with
  | 1, _, ⟨z, (hz : x = z), hz'⟩ => exact ⟨rfl, hz ▸ hz'⟩
  | n + 2, _, ⟨z, ⟨w, hw, hwz⟩, hz'⟩ =>
    exfalso
    obtain ⟨c, rfl, rfl⟩ := (singleTriple_maps_iff a b hne h _ _).1 hwz
    obtain ⟨d, hd, -⟩ := (singleTriple_maps_iff a b hne h _ _).1 hz'
    obtain rfl := hli c d hd
    rw [zero_smul] at hw
    exact hx (zero n x hw)

/-- The only iterate of a positive root is `α₀ ↦ α₁`. -/
theorem triple_mapsPow_set :
    {p : cartan.root × ℕ × Dual ℚ cartan | basis.base.IsPos p.1 ∧ 1 ≤ p.2.1 ∧
      triple.MapsPow p.2.1 ((IsKilling.rootSystem cartan).root p.1) p.2.2} =
      {((γ₀).1, 1, α γ₁)} := by
  have hli : ∀ c d : ℤ, c • α γ₁ = d • α γ₀ → c = 0 := by
    intro c d e
    have e0 := LinearMap.congr_fun e (basis.h' 0)
    have e1 := LinearMap.congr_fun e (basis.h' 1)
    simp [simpleRoot_values] at e0 e1
    have : (c : ℚ) = 0 := by linarith
    exact_mod_cast this
  have hv := simpleRoot_values
  ext ⟨β, k, β'⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hpos, hk, hm⟩ => ?_, ?_⟩
  · obtain ⟨hk1, hm1⟩ := singleTriple_mapsPow γ₀ γ₁ _ _ hli hk
      ((IsKilling.rootSystem cartan).ne_zero β) hm
    obtain ⟨c, hc, h1, h2⟩ := triple_maps_root hm1
    have hh : (0 : ℚ) < basis.base.height β := by exact_mod_cast hpos
    have hβ : ∀ x, β.1 x = (c • α γ₀) x := fun x => LinearMap.congr_fun h1 x
    rw [height_cast, hβ, hβ] at hh
    rcases hc with rfl | rfl
    · rw [one_smul] at h2
      refine ⟨root_ext ?_ ?_, hk1, h2⟩ <;>
        rw [hβ, one_smul, (simpleRoot_eq_coe basis.base γ₀).2]
    · norm_num [hv] at hh
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨RootPairing.Base.isPos_of_mem_support (γ₀).2, le_rfl, _, rfl, (triple_maps_iff _ _).2
      ⟨1, by rw [one_smul, (simpleRoot_eq_coe basis.base γ₀).1], (one_smul _ _).symm⟩⟩

/-- The r-matrix of the triple. -/
theorem constantRMatrix_value (r₀ : cartan ⊗[ℚ] cartan) :
    constantRMatrix basis.base triple rootVector r₀ =
      TensorProduct.map (cartan.incl : cartan →ₗ[ℚ] g₃) (cartan.incl : cartan →ₗ[ℚ] g₃) r₀ +
        standardPart + (E 1 0 (by decide) ⊗ₜ[ℚ] E 1 2 (by decide) -
          E 1 2 (by decide) ⊗ₜ[ℚ] E 1 0 (by decide)) := by
  unfold constantRMatrix
  rewrite [sum_isPos, triple_mapsPow_set, finsum_mem_singleton]
  dsimp only
  rewrite [(simpleRoot_eq_coe basis.base γ₀).1]
  simp only [rootVector_values]

open Classical in
/-- Over every split semisimple Lie algebra, a triple without labels gives the standard r-matrix. -/
theorem constantRMatrix_of_source_empty {K g : Type} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
    (b : (IsKilling.rootSystem H).Base)
    (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (hT : T.source = ∅)
    (e : Dual K H → g) (r₀ : H ⊗[K] H) :
    constantRMatrix b T e r₀ =
      TensorProduct.map (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) r₀ +
        ∑ β : H.root, (if b.IsPos β then
          e (-(IsKilling.rootSystem H).root β) ⊗ₜ[K] e ((IsKilling.rootSystem H).root β) else 0) := by
  have zero : ∀ n x y, T.MapsPow (n + 1) x y → x = 0 := by
    intro n
    induction n with
    | zero =>
      rintro x y ⟨z, (hz : x = z), c, h1, -⟩
      rw [hz, h1]
      exact Finset.sum_eq_zero fun γ _ =>
        absurd (hT ▸ γ.2 : (γ : b.support) ∈ (∅ : Finset b.support)) (Finset.notMem_empty _)
    | succ n ih =>
      rintro x y ⟨z, hz, -⟩
      exact ih x z hz
  have hs : {p : H.root × ℕ × Dual K H | b.IsPos p.1 ∧ 1 ≤ p.2.1 ∧
      T.MapsPow p.2.1 ((IsKilling.rootSystem H).root p.1) p.2.2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro ⟨β, k, y⟩ ⟨-, hk, hm⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by change 1 ≤ k at hk; omega⟩
    exact (IsKilling.rootSystem H).ne_zero β (zero n _ _ hm)
  unfold constantRMatrix
  rw [hs, finsum_mem_empty, add_zero]

/-- The r-matrix of the empty triple is the standard one. -/
theorem constantRMatrix_empty (r₀ : cartan ⊗[ℚ] cartan) :
    constantRMatrix basis.base emptyTriple rootVector r₀ =
      TensorProduct.map (cartan.incl : cartan →ₗ[ℚ] g₃) (cartan.incl : cartan →ₗ[ℚ] g₃) r₀ +
        standardPart := by
  rw [constantRMatrix_of_source_empty basis.base emptyTriple rfl, sum_isPos]

/-- The symmetric part of the r-matrix depends only on the Cartan part and the root vectors, not
on the triple. -/
theorem constantRMatrix_add_comm {K g : Type} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
    (b : (IsKilling.rootSystem H).Base)
    (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (hT : T.source = ∅)
    (T' : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (e : Dual K H → g)
    (r₀ : H ⊗[K] H) :
    constantRMatrix b T' e r₀ + TensorProduct.comm K g g (constantRMatrix b T' e r₀) =
      constantRMatrix b T e r₀ + TensorProduct.comm K g g (constantRMatrix b T e r₀) := by
  rw [constantRMatrix_of_source_empty b T hT]
  unfold constantRMatrix
  set S := {p : H.root × ℕ × Dual K H |
    b.IsPos p.1 ∧ 1 ≤ p.2.1 ∧ T'.MapsPow p.2.1 ((IsKilling.rootSystem H).root p.1) p.2.2}
  have hw : TensorProduct.comm K g g (∑ᶠ p ∈ S,
      (e (-(IsKilling.rootSystem H).root p.1) ⊗ₜ[K] e p.2.2 -
        e p.2.2 ⊗ₜ[K] e (-(IsKilling.rootSystem H).root p.1))) = -∑ᶠ p ∈ S,
      (e (-(IsKilling.rootSystem H).root p.1) ⊗ₜ[K] e p.2.2 -
        e p.2.2 ⊗ₜ[K] e (-(IsKilling.rootSystem H).root p.1)) := by
    change (TensorProduct.comm K g g).toAddEquiv _ = _
    rw [AddEquiv.map_finsum, ← finsum_neg_distrib]
    refine finsum_congr fun p => ?_
    rw [AddEquiv.map_finsum, ← finsum_neg_distrib]
    refine finsum_congr fun _ => ?_
    simp only [LinearEquiv.coe_toAddEquiv, map_sub, neg_sub]
    rfl
  rw [map_add _ _ (∑ᶠ p ∈ S, _), hw]
  abel

section Iterates

variable {K g : Type} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {B : LinearMap.BilinForm K g} {b : (IsKilling.rootSystem H).Base}
  {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)}

/-- The iterates of the extension compose. -/
theorem mapsPow_add_iff {k l : ℕ} {x z : Dual K H} :
    T.MapsPow (k + l) x z ↔ ∃ y, T.MapsPow k x y ∧ T.MapsPow l y z := by
  induction l generalizing z with
  | zero => exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, h, hy⟩ => (show y = z from hy) ▸ h⟩
  | succ l ih =>
    constructor
    · rintro ⟨w, hw, hz⟩
      obtain ⟨y, hy, hw⟩ := ih.1 hw
      exact ⟨y, hy, w, hw, hz⟩
    · rintro ⟨y, hy, w, hw, hz⟩
      exact ⟨w, ih.2 ⟨y, hy, hw⟩, hz⟩

/-- Nothing but zero returns to itself. -/
theorem eq_zero_of_mapsPow_self {k : ℕ} (hk : 1 ≤ k) {x : Dual K H} (h : T.MapsPow k x x) :
    x = 0 := by
  obtain ⟨N, hN⟩ := T.exists_mapsPow_bound
  have key : ∀ n : ℕ, T.MapsPow (k * n) x x := fun n => by
    induction n with
    | zero => exact rfl
    | succ n ih => exact mapsPow_add_iff.2 ⟨x, ih, h⟩
  exact hN _ x x (key N) (Nat.le_mul_of_pos_left N hk)

/-- Different iterates of a nonzero form differ. -/
theorem eq_of_mapsPow {k l : ℕ} {x y : Dual K H} (hx : x ≠ 0) (h : T.MapsPow k x y)
    (h' : T.MapsPow l x y) : k = l := by
  wlog hkl : k ≤ l generalizing k l
  · exact (this h' h (le_of_not_ge hkl)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  obtain ⟨z, hz, hzy⟩ := mapsPow_add_iff.1 h'
  obtain rfl := BelavinDrinfeldTriple.mapsPow_right_unique h hz
  by_contra hm
  obtain rfl := eq_zero_of_mapsPow_self (Nat.one_le_iff_ne_zero.2 fun h0 => hm (by simp [h0])) hzy
  exact hx (BelavinDrinfeldTriple.eq_zero_of_mapsPow_zero h)

/-- The coordinates of an iterate of a positive root are natural numbers. -/
theorem exists_nat_repr_of_mapsPow {β : H.root} (hβ : b.IsPos β) {k : ℕ} {δ : Dual K H}
    (h : T.MapsPow k ((IsKilling.rootSystem H).root β) δ) (γ : b.support) :
    ∃ n : ℕ, b.toWeightBasis.repr δ γ = n := by
  induction k generalizing δ γ with
  | zero => exact (show _ = δ from h) ▸ BelavinDrinfeldTriple.exists_nat_repr hβ γ
  | succ k ih =>
    obtain ⟨z, hz, hzδ⟩ := h
    obtain ⟨c, -, -, hc, hd, -, htgt⟩ := T.maps_repr hzδ
    by_cases hγ : γ ∈ T.target
    · obtain ⟨γ', hγ'⟩ := T.map.surjective ⟨γ, hγ⟩
      obtain rfl : (T.map γ' : b.support) = γ := congrArg Subtype.val hγ'
      rw [hd γ', ← hc γ']
      exact ih hz γ'
    · exact ⟨0, by rw [htgt γ hγ, Nat.cast_zero]⟩

/-- An iterate of a positive root is not minus a positive root. -/
theorem neg_root_ne_of_mapsPow {β : H.root} (hβ : b.IsPos β) {k : ℕ} {δ : Dual K H}
    (h : T.MapsPow k ((IsKilling.rootSystem H).root β) δ) {ε : H.root} (hε : b.IsPos ε) :
    -(IsKilling.rootSystem H).root ε ≠ δ := by
  rintro rfl
  refine (IsKilling.rootSystem H).ne_zero ε (b.toWeightBasis.ext_elem fun γ => ?_)
  obtain ⟨m, hm⟩ := exists_nat_repr_of_mapsPow hβ h γ
  obtain ⟨n, hn⟩ := BelavinDrinfeldTriple.exists_nat_repr hε γ
  rw [map_neg, Finsupp.neg_apply, hn] at hm
  have h0 : ((m + n : ℕ) : K) = 0 := by rw [Nat.cast_add, ← hm, neg_add_cancel]
  rw [map_zero, Finsupp.zero_apply, hn, (Nat.add_eq_zero_iff.1 (Nat.cast_eq_zero.1 h0)).2,
    Nat.cast_zero]

open Classical in
/-- **Every iterate of every positive root enters.**  For a positive root `β` and `k ≥ 1` for which
`δ = T^k β` is defined, root vectors `x` at `-β`, `y` at `δ` and zero elsewhere, and no Cartan part,
the r-matrix is `x ⊗ y - y ⊗ x`. -/
theorem constantRMatrix_of_mapsPow {β : H.root} (hβ : b.IsPos β) {k : ℕ} (hk : 1 ≤ k)
    {δ : Dual K H} (h : T.MapsPow k ((IsKilling.rootSystem H).root β) δ) {x y : g}
    {e : Dual K H → g} (hx : e (-(IsKilling.rootSystem H).root β) = x) (hy : e δ = y)
    (he : ∀ φ, φ ≠ -(IsKilling.rootSystem H).root β → φ ≠ δ → e φ = 0) :
    constantRMatrix b T e 0 = x ⊗ₜ[K] y - y ⊗ₜ[K] x := by
  have hβ0 := (IsKilling.rootSystem H).ne_zero β
  have hroot : ∀ ε : H.root, b.IsPos ε → e (-(IsKilling.rootSystem H).root ε) ≠ 0 → ε = β :=
    fun ε hε hne => by_contra fun hεβ => hne (he _
      (fun h => hεβ ((IsKilling.rootSystem H).root.injective (neg_injective h)))
      (neg_root_ne_of_mapsPow hβ h hε))
  have hval : ∀ (l : ℕ) (φ : Dual K H), T.MapsPow l ((IsKilling.rootSystem H).root β) φ →
      l ≠ k → e φ = 0 := fun l φ hφ hl =>
    he φ (neg_root_ne_of_mapsPow hβ hφ hβ).symm fun h' => hl (eq_of_mapsPow hβ0 hφ (h' ▸ h))
  have hstd : ∀ ε : H.root, (if b.IsPos ε then e (-(IsKilling.rootSystem H).root ε) ⊗ₜ[K]
      e ((IsKilling.rootSystem H).root ε) else 0) = 0 := fun ε => by
    split_ifs with hε
    · by_cases h0 : e (-(IsKilling.rootSystem H).root ε) = 0
      · rw [h0, TensorProduct.zero_tmul]
      · obtain rfl := hroot ε hε h0
        rw [hval 0 _ rfl (Nat.ne_of_lt hk), TensorProduct.tmul_zero]
    · rfl
  unfold constantRMatrix
  rw [map_zero, zero_add, Finset.sum_eq_zero (fun ε _ => hstd ε), zero_add,
    finsum_eq_single _ (β, k, δ) ?_, finsum_eq_if, if_pos ⟨hβ, hk, h⟩, hx, hy]
  rintro ⟨ε, l, φ⟩ hp
  rw [finsum_eq_if]
  split_ifs with h'
  · obtain ⟨hε, hl, hφ⟩ := h'
    by_cases h0 : e (-(IsKilling.rootSystem H).root ε) = 0
    · rw [h0, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
    · obtain rfl := hroot ε hε h0
      rw [hval l φ hφ fun hlk => hp ?_, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
      subst hlk
      rw [BelavinDrinfeldTriple.mapsPow_right_unique h hφ]
  · rfl

end Iterates

open Classical in
/-- The iterates of the triple enter: for a triple `a ↦ m ↦ c` of three simple roots, root vectors
`x` at `-a`, `y` at `c` and zero elsewhere, and no Cartan part, the r-matrix is
`x ⊗ y - y ⊗ x`, the term of the pair `(a, T² a)`. -/
theorem constantRMatrix_two_step {K g : Type} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
    (b : (IsKilling.rootSystem H).Base)
    (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (a m c : b.support)
    (_ : a ≠ m) (_ : a ≠ c) (_ : m ≠ c) (hs : T.source = {a, m})
    (ha : ∀ γ : T.source, γ.1 = a → (T.map γ : b.support) = m)
    (hm : ∀ γ : T.source, γ.1 = m → (T.map γ : b.support) = c)
    (x y : g) (e : Dual K H → g) (hx : e (-simpleRoot b a) = x) (hy : e (simpleRoot b c) = y)
    (he : ∀ φ, φ ≠ -simpleRoot b a → φ ≠ simpleRoot b c → e φ = 0) :
    constantRMatrix b T e 0 = x ⊗ₜ[K] y - y ⊗ₜ[K] x := by
  have h1 := T.maps_simple ⟨a, by simp [hs]⟩
  have h2 := T.maps_simple ⟨m, by simp [hs]⟩
  rw [ha _ rfl] at h1
  rw [hm _ rfl] at h2
  exact constantRMatrix_of_mapsPow (RootPairing.Base.isPos_of_mem_support a.2) one_le_two
    ⟨_, ⟨_, rfl, h1⟩, h2⟩ hx hy he

/-! ## The properties of the r-matrix -/

/-- For a form proportional to the Killing form, adapted root vectors and a compatible Cartan part,
the r-matrix solves the classical Yang–Baxter equation and its symmetrisation is the Casimir
tensor. -/
theorem constantRMatrix_solution {K g : Type} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g} {c : K}
    (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    {b : (IsKilling.rootSystem H).Base}
    {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)} {e : Dual K H → g}
    {r₀ : H ⊗[K] H} (he : IsAdapted b T e) (hr₀ : IsCompatibleCartanPart T r₀) :
    IsClassicalYangBaxter K (constantRMatrix b T e r₀) ∧
      constantRMatrix b T e r₀ + TensorProduct.comm K g g (constantRMatrix b T e r₀) =
        casimirTensor B := by
  obtain ⟨hnd, hsymm, hinv⟩ := nondegenerate_of_eq_mul hc hB
  obtain ⟨hn, θ, hadapt⟩ := he
  have hiso : T.IsIsometric := fun i j => by
    have h := T.form_map i j
    rw [dualForm_eq_mul hc hB, dualForm_eq_mul hc hB] at h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  have hθ := isTransport_of_adapted hiso hc hB hn hadapt
  have hsum := LieAlgebra.BelavinDrinfeld.constantRMatrix_add_comm (T := T) hc hB hn hr₀.1
  have hbij : Function.Bijective B := (B.toDual hnd).bijective
  have hform := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hsymm _).1 hsum
  have hf := (isTripleOperator_constantRMatrix hc hB hn hθ hr₀).isCayley hθ hn.mem_and_ne_zero
    hadapt fun x y => by
      refine mul_left_cancel₀ hc ?_
      rw [mul_add, ← hB, ← hB, ← hB, hform]
  exact (isClassicalYangBaxter_and_iff hnd hsymm hinv _).2
    ⟨hf.lie_map, fun x y => by simp only [hB, ← mul_add, hf.form_map]⟩

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The r-matrix of the example solves the classical Yang–Baxter equation and its symmetrisation
is the Casimir tensor of the trace form; this fixes its signs against those of the condition on
the Cartan part. -/
theorem constantRMatrix_solution_sl3 :
    IsClassicalYangBaxter ℚ (constantRMatrix basis.base triple rootVector
        ((2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀)) ∧
      constantRMatrix basis.base triple rootVector ((2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀) +
        TensorProduct.comm ℚ g₃ g₃ (constantRMatrix basis.base triple rootVector
          ((2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀)) = casimirTensor traceForm :=
  constantRMatrix_solution (c := (6⁻¹ : ℚ)) (by norm_num)
    (fun x y => by
      rw [SlTrace.killingForm_sl, traceForm_apply]
      push_cast
      ring)
    rootVector_adapted ((compatible_value _).2 rfl)

/-! ## The space of compatible Cartan parts -/

/-- The compatible Cartan parts form an affine space over the antisymmetric tensors that satisfy
the linear condition. -/
theorem compatible_iff_sub {K g ι : Type*} [Field K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] [CharZero K] [IsKilling K g] {H : LieSubalgebra K g}
    [H.IsCartanSubalgebra] [IsTriangularizable K H g] {B : LinearMap.BilinForm K g}
    {β : ι → Dual K H} {T : BelavinDrinfeldTriple (H.dualForm B) β} {r r' : H ⊗[K] H}
    (h : IsCompatibleCartanPart T r) :
    IsCompatibleCartanPart T r' ↔
      (r' - r) + TensorProduct.comm K H H (r' - r) = 0 ∧ ∀ γ : T.source,
        TensorProduct.lid K H ((β (T.map γ)).rTensor H (r' - r)) +
          TensorProduct.rid K H ((β γ).lTensor H (r' - r)) = 0 := by
  unfold IsCompatibleCartanPart
  refine and_congr ?_ (forall_congr' fun γ => ?_)
  · rw [← sub_eq_zero (b := cartanCasimir B H), ← h.1, map_sub]
    constructor <;> intro h' <;> rw [← h'] <;> abel
  · simp only [map_sub]
    rw [sub_add_sub_comm, h.2 γ, sub_zero]

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- An antisymmetric tensor of the two dimensional Cartan subalgebra is a multiple of
`h₀ ⊗ h₁ - h₁ ⊗ h₀`. -/
theorem exists_smul_skew₀ {t : cartan ⊗[ℚ] cartan}
    (h : t + TensorProduct.comm ℚ cartan cartan t = 0) : ∃ a : ℚ, t = a • skew₀ := by
  let bT := basis.corootBasis.tensorProduct basis.corootBasis
  have hb : ∀ i j, bT (i, j) = basis.h' i ⊗ₜ[ℚ] basis.h' j := fun i j => by
    simp only [bT, Module.Basis.tensorProduct_apply, basis.corootBasis_apply]
  have hcomm : ∀ (x : cartan ⊗[ℚ] cartan) (i j : Fin 2),
      bT.repr (TensorProduct.comm ℚ cartan cartan x) (i, j) = bT.repr x (j, i) := by
    intro x i j
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [bT, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
    | add a b ha hb => simp [ha, hb]
  have hc : ∀ i j : Fin 2, bT.repr t (i, j) + bT.repr t (j, i) = 0 := fun i j => by
    have := congrArg (fun x => bT.repr x (i, j)) h
    simpa [hcomm] using this
  refine ⟨bT.repr t (0, 1), ?_⟩
  conv_lhs => rw [← bT.sum_repr t]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hb, skew₀, smul_sub]
  rw [show bT.repr t (0, 0) = 0 by linarith [hc 0 0],
    show bT.repr t (1, 1) = 0 by linarith [hc 1 1],
    show bT.repr t (1, 0) = -bT.repr t (0, 1) by linarith [hc 0 1]]
  module

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- For the triple the only compatible Cartan part is `Ω₀ / 2 + (h₀ ⊗ h₁ - h₁ ⊗ h₀) / 6`, and
without labels they are the line `Ω₀ / 2 + a (h₀ ⊗ h₁ - h₁ ⊗ h₀)`. -/
theorem compatible_spaces (r₀ : cartan ⊗[ℚ] cartan) :
    (IsCompatibleCartanPart triple r₀ ↔ r₀ = (2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀) ∧
      (IsCompatibleCartanPart emptyTriple r₀ ↔
        ∃ a : ℚ, r₀ = (2⁻¹ : ℚ) • omega₀ + a • skew₀) := by
  have key : r₀ + TensorProduct.comm ℚ cartan cartan r₀ = omega₀ →
      ∃ a : ℚ, r₀ = (2⁻¹ : ℚ) • omega₀ + a • skew₀ := by
    intro h
    obtain ⟨a, ha⟩ := exists_smul_skew₀ (t := r₀ - ((2⁻¹ : ℚ) • omega₀ + (0 : ℚ) • skew₀)) (by
      rw [map_sub, sub_add_sub_comm, h, symm_value, sub_self])
    exact ⟨a, by rw [← ha]; module⟩
  constructor
  · refine ⟨fun h => ?_, fun h => h ▸ (compatible_value _).2 rfl⟩
    obtain ⟨a, rfl⟩ := key ((compatible_iff _).1 h).1
    rw [(compatible_value a).1 h]
  · rw [compatible_empty]
    exact ⟨key, fun ⟨a, h⟩ => h ▸ symm_value a⟩


/-! ## A normalised choice of root vectors that is not adapted -/

section NotAdapted

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  {H : LieSubalgebra K g} [H.IsCartanSubalgebra]

omit [CharZero K] [FiniteDimensional K g] in
/-- A generator lies in the root space of its simple root. -/
theorem e_mem_rootSpace' (bas : LieAlgebra.Basis (Fin 3) H) (i : Fin 3) :
    bas.e i ∈ rootSpace H (bas.baseSupp i) :=
  weightSpace_le_genWeightSpace g _
    ((mem_weightSpace _ _).2 fun x => (bas.baseSupp_apply_smul_e i x).symm)

omit [CharZero K] [FiniteDimensional K g] in
/-- The bracket of two generators lies in the root space of the sum of their roots. -/
theorem lie_e_e_mem (bas : LieAlgebra.Basis (Fin 3) H) (i j : Fin 3) :
    ⁅bas.e i, bas.e j⁆ ∈ rootSpace H ⇑(bas.baseSupp i + bas.baseSupp j) :=
  lie_mem_genWeightSpace_of_mem_genWeightSpace (e_mem_rootSpace' bas i) (e_mem_rootSpace' bas j)

omit [CharZero K] [FiniteDimensional K g] [H.IsCartanSubalgebra] in
/-- Adjacent generators do not commute. -/
theorem lie_e_e_ne_zero (bas : LieAlgebra.Basis (Fin 3) H) {i j : Fin 3}
    (hij : i ≠ j) (h : (bas.A j i : K) ≠ 0) : ⁅bas.e i, bas.e j⁆ ≠ 0 := by
  intro h0
  have h1 : ⁅bas.f i, ⁅bas.e i, bas.e j⁆⁆ = 0 := by rw [h0, lie_zero]
  rw [leibniz_lie, ← lie_skew (bas.f i) (bas.e i), (bas.sl2 i).lie_e_f,
    ← lie_skew (bas.f i) (bas.e j), bas.lie_e_f_ne j i hij.symm, neg_zero, lie_zero, add_zero,
    neg_lie, bas.lie_h_e, neg_eq_zero, ← Int.cast_smul_eq_zsmul K] at h1
  exact (smul_ne_zero h (bas.sl2 j).e_ne_zero) h1

variable [IsKilling K g] [IsTriangularizable K H g]

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The sum of two adjacent simple roots is a root. -/
theorem exists_root_add_adjacent (bas : LieAlgebra.Basis (Fin 3) H) {i j : Fin 3}
    (hij : i ≠ j) (h : (bas.A j i : K) ≠ 0) :
    ∃ δ : H.root, (IsKilling.rootSystem H).root δ = bas.baseSupp i + bas.baseSupp j := by
  let w : Weight K H g := ⟨⇑(bas.baseSupp i + bas.baseSupp j), fun hb =>
    lie_e_e_ne_zero bas hij h ((LieSubmodule.mem_bot _).1 (hb.le (lie_e_e_mem bas i j)))⟩
  have hw : w.IsNonZero := by
    intro hz
    have h0 : bas.baseSupp i + bas.baseSupp j = 0 := LinearMap.ext fun x => congrFun hz x
    have h1 := Fintype.linearIndependent_iff.1 bas.linearIndependent_baseSupp
      (Pi.single i (1 : K) + Pi.single j 1) (by
        simpa [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul] using h0) i
    simp [hij] at h1
  exact ⟨⟨w, by simpa [LieSubalgebra.root] using hw⟩, LinearMap.ext fun _ => rfl⟩

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 1600000 in
/-- In type `A₃`, for the triple `α₁ ↦ α₂ ↦ α₃`: some normalised root vectors are not adapted.
If a choice is adapted, changing the sign of the vectors of `±(α₂ + α₃)` keeps the normalisation
and loses the adaptation. -/
theorem exists_normalised_not_adapted (bas : LieAlgebra.Basis (Fin 3) H)
    (hA : bas.A = CartanMatrix.A 3) {B : LinearMap.BilinForm K g}
    (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot bas.base)) (γ₀ γ₁ : T.source)
    (h₀ : simpleRoot bas.base γ₀ = bas.baseSupp 0) (h₁ : simpleRoot bas.base γ₁ = bas.baseSupp 1)
    (hm₀ : simpleRoot bas.base (T.map γ₀) = bas.baseSupp 1)
    (hm₁ : simpleRoot bas.base (T.map γ₁) = bas.baseSupp 2) {e : Dual K H → g}
    (he : IsNormalisedRootVectors B H e) :
    ∃ e' : Dual K H → g, IsNormalisedRootVectors B H e' ∧ ¬IsAdapted bas.base T e' := by
  classical
  have hA' : ∀ i j : Fin 3, i.val + 1 = j.val ∨ j.val + 1 = i.val → (bas.A j i : K) ≠ 0 := by
    intro i j h
    rw [hA]
    fin_cases i <;> fin_cases j <;> simp_all [CartanMatrix.A]
  obtain ⟨δ, hδ⟩ := exists_root_add_adjacent bas (i := 0) (j := 1) (by decide)
    (hA' 0 1 (Or.inl rfl))
  obtain ⟨δ', hδ'⟩ := exists_root_add_adjacent bas (i := 1) (j := 2) (by decide)
    (hA' 1 2 (Or.inl rfl))
  let flip : Dual K H → g := fun φ =>
    if φ = bas.baseSupp 1 + bas.baseSupp 2 ∨ φ = -(bas.baseSupp 1 + bas.baseSupp 2) then -e φ
    else e φ
  have hflip : IsNormalisedRootVectors B H flip := by
    intro β
    have hiff : ∀ φ : Dual K H, (-φ = bas.baseSupp 1 + bas.baseSupp 2 ∨
        -φ = -(bas.baseSupp 1 + bas.baseSupp 2)) ↔ (φ = bas.baseSupp 1 + bas.baseSupp 2 ∨
        φ = -(bas.baseSupp 1 + bas.baseSupp 2)) := fun φ => by
      rw [neg_eq_iff_eq_neg, neg_inj, or_comm]
    simp only [flip, hiff]
    split_ifs
    · exact ⟨neg_mem (he β).1, by
        rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]; exact (he β).2⟩
    · exact he β
  by_contra hall
  have hall : ∀ e', IsNormalisedRootVectors B H e' → IsAdapted bas.base T e' :=
    fun e' h => by_contra fun h' => hall ⟨e', h, h'⟩
  have hlab : ∀ i, (IsKilling.rootSystem H).root (bas.baseSupportEquiv i).1 = bas.baseSupp i :=
    fun i => bas.coe_baseSupportEquiv_apply i
  -- the bracket at the source is a nonzero multiple of the vector of the sum
  have hvec : ∀ i, ∃ a : K, a ≠ 0 ∧ e (bas.baseSupp i) = a • bas.e i := fun i => by
    have hm := (he (bas.baseSupportEquiv i).1).1
    have hB := (he (bas.baseSupportEquiv i).1).2
    rw [hlab] at hm hB
    obtain ⟨a, ha⟩ := IsKilling.exists_smul_eq_of_mem_rootSpace
      (α := (bas.baseSupportEquiv i).1.1) (H.isNonZero_coe_root _)
      (x := bas.e i) (e_mem_rootSpace' bas i) (bas.sl2 i).e_ne_zero hm
    refine ⟨a, fun h => ?_, ha.symm⟩
    rw [← ha, h, zero_smul, map_zero, LinearMap.zero_apply] at hB
    exact zero_ne_one hB
  have hne : ∀ β : H.root, e ((IsKilling.rootSystem H).root β) ≠ 0 := fun β h => by
    have := (he β).2
    rw [h, map_zero, LinearMap.zero_apply] at this
    exact zero_ne_one this
  obtain ⟨a, ha, hea⟩ := hvec 0
  obtain ⟨a', ha', hea'⟩ := hvec 1
  have hbr : ⁅e (bas.baseSupp 0), e (bas.baseSupp 1)⁆ ≠ 0 := by
    rw [hea, hea', smul_lie, lie_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero ha ha') (lie_e_e_ne_zero bas (by decide) (hA' 0 1 (Or.inl rfl)))
  have hbm : ⁅e (bas.baseSupp 0), e (bas.baseSupp 1)⁆ ∈
      rootSpace H ⇑((IsKilling.rootSystem H).root δ) := by
    rw [hδ, hea, hea', smul_lie, lie_smul, smul_smul]
    exact Submodule.smul_mem _ _ (lie_e_e_mem bas 0 1)
  obtain ⟨c, hc⟩ := IsKilling.exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root δ) (he δ).1 (hne δ) hbm
  have hc0 : c ≠ 0 := fun h => hbr (by rw [← hc, h, zero_smul])
  -- the triple on the three roots
  have hli := bas.linearIndependent_baseSupp
  have hco : ∀ v w : Fin 3 → K,
      ∑ k, v k • bas.baseSupp k = ∑ k, w k • bas.baseSupp k → v = w :=
    fun v w h => funext (Fintype.linearIndependent_iffₛ.1 hli v w h)
  have m₀ : T.Maps ((IsKilling.rootSystem H).root (bas.baseSupportEquiv 0).1)
      (bas.baseSupp 1) := by
    rw [hlab, ← h₀, ← hm₀]; exact T.maps_simple γ₀
  have m₁ : T.Maps ((IsKilling.rootSystem H).root (bas.baseSupportEquiv 1).1)
      (bas.baseSupp 2) := by
    rw [hlab, ← h₁, ← hm₁]; exact T.maps_simple γ₁
  have m₂ : T.Maps ((IsKilling.rootSystem H).root δ) (bas.baseSupp 1 + bas.baseSupp 2) := by
    rw [hδ]
    refine T.maps_add ?_ ?_
    · rw [← hlab 0]; exact m₀
    · rw [← hlab 1]; exact m₁
  -- the vectors that do not change
  have hfix : ∀ v : Fin 3 → K, v ≠ ![0, 1, 1] → v ≠ ![0, -1, -1] →
      flip (∑ k, v k • bas.baseSupp k) = e (∑ k, v k • bas.baseSupp k) := by
    intro v hv hv'
    refine if_neg (not_or.2 ⟨fun h => hv (hco v _ ?_), fun h => hv' (hco v _ ?_)⟩) <;>
      rw [h] <;> simp [Fin.sum_univ_three]
    module
  have f0 : flip (bas.baseSupp 0) = e (bas.baseSupp 0) := by
    have := hfix ![1, 0, 0] (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ])
    simpa [Fin.sum_univ_three] using this
  have f1 : flip (bas.baseSupp 1) = e (bas.baseSupp 1) := by
    have := hfix ![0, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ])
    simpa [Fin.sum_univ_three] using this
  have f2 : flip (bas.baseSupp 2) = e (bas.baseSupp 2) := by
    have := hfix ![0, 0, 1] (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ])
    simpa [Fin.sum_univ_three] using this
  have fd : flip (bas.baseSupp 0 + bas.baseSupp 1) = e (bas.baseSupp 0 + bas.baseSupp 1) := by
    have := hfix ![1, 1, 0] (by simp [funext_iff, Fin.forall_fin_succ])
      (by simp [funext_iff, Fin.forall_fin_succ])
    simpa [Fin.sum_univ_three] using this
  have hf : flip (bas.baseSupp 1 + bas.baseSupp 2) = -e (bas.baseSupp 1 + bas.baseSupp 2) :=
    if_pos (Or.inl rfl)
  -- the two sets of structure constants
  have k1 := isAdapted_lie (hall e he) m₀ m₁ m₂ c (by rw [hlab, hlab]; exact hc.symm)
  have k2 := isAdapted_lie (hall flip hflip) m₀ m₁ m₂ c (by
    rw [hlab, hlab, hδ, f0, f1, fd, ← hδ]; exact hc.symm)
  rw [f1, f2, hf, k1, smul_neg] at k2
  have h2 : (2 * c) • e (bas.baseSupp 1 + bas.baseSupp 2) = 0 := by
    linear_combination (norm := module) k2
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hc0 ((mul_eq_zero.1 h3).resolve_left two_ne_zero)
  · exact hne δ' (by rw [hδ']; exact h3)

end NotAdapted

/-- The labels and values of the triple `a ↦ c ↦ d`. -/
theorem ofChain_labels {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    {B : LinearMap.BilinForm K V} {φ : ι → V} (a c d : ι) (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) {haa : B (φ c) (φ c) = B (φ a) (φ a)} {hcc : B (φ d) (φ d) = B (φ c) (φ c)}
    {hxy : B (φ c) (φ d) = B (φ a) (φ c)} {hyx : B (φ d) (φ c) = B (φ c) (φ a)}
    (T : BelavinDrinfeldTriple B φ)
    (hT : T = BelavinDrinfeldTriple.ofChain a c d hac had hcd haa hcc hxy hyx) :
    ∃ γ₀ γ₁ : T.source, γ₀.1 = a ∧ γ₁.1 = c ∧ (T.map γ₀ : ι) = c ∧ (T.map γ₁ : ι) = d := by
  subst hT
  refine ⟨⟨a, Finset.mem_insert_self _ _⟩,
    ⟨c, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, rfl, rfl, ?_, ?_⟩
  · change (Equiv.swap c d).trans (Equiv.swap a c) a = c
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · change (Equiv.swap c d).trans (Equiv.swap a c) c = d
    rw [Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]

/-- The Lie algebra `sl₄` over the complex numbers. -/
abbrev g₄ : LieSubalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) := sl (Fin 4) ℂ

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 1600000 in
/-- For `sl₄` with its Killing form and a triple `α₁ ↦ α₂ ↦ α₃` some normalised root vectors are
not adapted. -/
theorem exists_normalised_not_adapted_sl4 :
    ∃ (_ : IsKilling ℂ g₄) (H : LieSubalgebra ℂ g₄) (_ : H.IsCartanSubalgebra)
      (b : (IsKilling.rootSystem H).Base)
      (T : BelavinDrinfeldTriple (H.dualForm (killingForm ℂ g₄)) (simpleRoot b))
      (e : Dual ℂ H → g₄),
      IsNormalisedRootVectors (killingForm ℂ g₄) H e ∧ ¬IsAdapted b T e := by
  have : LieAlgebra.IsSimple ℂ g₄ := SlTrace.isSimple_sl 2
  have hK : IsKilling ℂ g₄ := inferInstance
  obtain ⟨H, bas, hA, hval⟩ := SpecialLinear.exists_basis_cartanMatrix_A_coe ℂ 3
  have : H.IsCartanSubalgebra := bas.isCartanSubalgebra
  have hfe : ∀ i, killingForm ℂ g₄ (bas.f i) (bas.e i) = 8 := fun i => by
    rw [SlTrace.killingForm_sl, (hval i).2.1, (hval i).2.2, Matrix.single_mul_single_same,
      Matrix.trace_single_eq_same]
    norm_num
  have hd : ∀ i j, H.dualForm (killingForm ℂ g₄) (simpleRoot bas.base (bas.baseSupportEquiv i))
      (simpleRoot bas.base (bas.baseSupportEquiv j)) = (CartanMatrix.A 3 i j : ℂ) / 8 := fun i j => by
    rw [show simpleRoot bas.base (bas.baseSupportEquiv i) = bas.baseSupp i from
      bas.coe_baseSupportEquiv_apply i, show simpleRoot bas.base (bas.baseSupportEquiv j) =
      bas.baseSupp j from bas.coe_baseSupportEquiv_apply j,
      bas.dualForm_baseSupp_of_lieInvariant (LieModule.traceForm_lieInvariant ℂ g₄ g₄)
        (fun k => by rw [hfe]; norm_num), hfe, hA]
  classical
  have hne : ∀ i j : Fin 3, i ≠ j → bas.baseSupportEquiv i ≠ bas.baseSupportEquiv j :=
    fun i j h h' => h (bas.baseSupportEquiv.injective h')
  let T : BelavinDrinfeldTriple (H.dualForm (killingForm ℂ g₄)) (simpleRoot bas.base) :=
    BelavinDrinfeldTriple.ofChain (bas.baseSupportEquiv 0) (bas.baseSupportEquiv 1)
      (bas.baseSupportEquiv 2) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
      (by rw [hd, hd]; simp [CartanMatrix.A]) (by rw [hd, hd]; simp [CartanMatrix.A])
      (by rw [hd, hd]; simp [CartanMatrix.A]) (by rw [hd, hd]; simp [CartanMatrix.A])
  obtain ⟨e, he⟩ := exists_isNormalisedRootVectors (B := killingForm ℂ g₄) (H := H)
    (IsKilling.killingForm_nondegenerate ℂ g₄) (LieModule.traceForm_lieInvariant ℂ g₄ g₄) bas.base
  obtain ⟨γ₀, γ₁, e₀, e₁, f₀, f₁⟩ := ofChain_labels (bas.baseSupportEquiv 0)
    (bas.baseSupportEquiv 1) (bas.baseSupportEquiv 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide)) T rfl
  obtain ⟨e', he', hne'⟩ := exists_normalised_not_adapted bas hA T γ₀ γ₁
    ((congrArg (simpleRoot bas.base) e₀).trans (bas.coe_baseSupportEquiv_apply 0))
    ((congrArg (simpleRoot bas.base) e₁).trans (bas.coe_baseSupportEquiv_apply 1))
    ((congrArg (simpleRoot bas.base) f₀).trans (bas.coe_baseSupportEquiv_apply 1))
    ((congrArg (simpleRoot bas.base) f₁).trans (bas.coe_baseSupportEquiv_apply 2)) he
  exact ⟨hK, H, inferInstance, bas.base, T, e', he', hne'⟩


end LieAlgebra.BelavinDrinfeld.ConstantSanity

end
