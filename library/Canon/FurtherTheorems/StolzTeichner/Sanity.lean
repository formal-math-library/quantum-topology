/-
Tests for sums and tensor products of field theories of dimension 0|1.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.ComponentProduct
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Homogeneous
import Canon.Lemmas.FurtherTheorems.StolzTeichner.TorusArea
import Canon.Lemmas.Supergeometry.ExampleTheories
import Canon.FurtherTheorems.StolzTeichner

/-!
# Tests for `FurtherTheorems.StolzTeichner.sum` and `FurtherTheorems.StolzTeichner.tensorProduct`

On connected families the values are added and multiplied, the forms of theories are added and
wedged.  Sums make the theories of one degree a commutative group with the theory that vanishes on
non-empty families as zero; on two components the sum is not the sum of the values.  Tensor products
distribute over sums, are graded commutative and have the constant theory `1` as unit; on two
components theories of odd degree have a sign.  On the flat torus the theories of `dx` and `dy` have
the product of `dx ∧ dy`.
-/

noncomputable section

open CategoryTheory Supermanifold Supermanifold.EuclideanFieldTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

namespace FurtherTheorems.StolzTeichner.Sanity

open Supermanifold.TheorySanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T : Supermanifold.{u}} {l m n : ℤ} {k : ℕ}

/-! ### Sums -/

/-- **On a connected family the values are added.** -/
theorem sum_onPath (Φ Ψ : EuclideanFieldTheory n I X) (P : OddPath I X S) :
    (sum Φ Ψ).onPath P = Φ.onPath P + Ψ.onPath P :=
  (Φ.exists_onPath_eq_add Ψ).choose_spec P

/-- **The sum does not depend on a choice**: a theory whose values on connected families are the
sums of the values is isomorphic to it, in exactly one way. -/
theorem existsUnique_sum {Φ Ψ Θ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P + Ψ.onPath P) :
    ∃! f : sum Φ Ψ ⟶ Θ, IsIso f :=
  ⟨(isoOfOnPath fun P => (sum_onPath Φ Ψ P).trans (h P).symm).hom, inferInstance,
    fun _ _ => Subsingleton.elim _ _⟩

/-- In a frame with two members the value of a sum is the product of two sums. -/
theorem sum_two (Φ Ψ : EuclideanFieldTheory n I X) {B : EuclideanBordism I X S}
    (φ : B.Frame T 2) : ((sum Φ Ψ).valueSection B).coeff φ =
      (Φ.onPath (B.path φ 0) + Ψ.onPath (B.path φ 0)) *
        (Φ.onPath (B.path φ 1) + Ψ.onPath (B.path φ 1)) := by
  rw [(sum Φ Ψ).coeff_eq_prod (P := B.path φ) φ fun _ => rfl]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact congrArg₂ (· * ·) (sum_onPath Φ Ψ _) (sum_onPath Φ Ψ _)

/-- Sums of theories are commutative and associative. -/
theorem sum_comm_assoc (Φ Ψ Θ : EuclideanFieldTheory n I X) :
    Nonempty (sum Φ Ψ ≅ sum Ψ Φ) ∧ Nonempty (sum (sum Φ Ψ) Θ ≅ sum Φ (sum Ψ Θ)) :=
  ⟨⟨isoOfOnPath fun P => by simp only [sum_onPath, add_comm]⟩,
    ⟨isoOfOnPath fun P => by simp only [sum_onPath, add_assoc]⟩⟩

/-- The theory that vanishes on non-empty families is zero. -/
theorem sum_zeroTheory (Φ : EuclideanFieldTheory n I X) : Nonempty (sum Φ (zeroTheory n) ≅ Φ) :=
  ⟨isoOfOnPath fun P => by rw [sum_onPath, zeroTheory_onPath, add_zero]⟩

/-- Every theory has an inverse for the sum. -/
theorem exists_sum_iso_zeroTheory (Φ : EuclideanFieldTheory n I X) :
    ∃ Ψ : EuclideanFieldTheory n I X, Nonempty (sum Φ Ψ ≅ zeroTheory n) := by
  refine ⟨.ofConnected n (fun P => -Φ.onPath P)
    (fun P f => (congrArg _ (Φ.onPath_comp P f)).trans (map_neg f.onGlobal.toAlgHom _).symm)
    fun P g => by rw [Φ.onPath_reparam, mul_neg], ⟨isoOfOnPath fun P => ?_⟩⟩
  rw [sum_onPath, ofConnected_onPath, add_neg_cancel, zeroTheory_onPath]

/-- Constant theories are added by adding the constants. -/
theorem sum_constTheory (hn : Even n) (c d : ℝ) :
    Nonempty (sum (constTheory hn c) (constTheory hn d) ≅
      (constTheory hn (c + d) : EuclideanFieldTheory n I X)) :=
  ⟨isoOfOnPath fun P => by simp only [sum_onPath, constTheory_onPath, map_add]⟩

/-- The sum is not taken family by family: on two points the constant theories `1` and `1` have the
sum `4`, and not `2`. -/
theorem sum_constTheory_two {B : EuclideanBordism I X S} (φ : B.Frame T 2) :
    (valueSection (sum (constTheory (n := 0) (by decide) 1) (constTheory (by decide) 1)) B).coeff
      φ = algebraMap ℝ _ 4 := by
  rw [sum_two]
  simp only [constTheory_onPath, ← map_add, ← map_mul]
  norm_num

/-- Pull-backs respect sums. -/
theorem pullback_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace G Y] [IsManifold J ∞ Y] (g : C^∞⟮J, Y; I, X⟯) (Φ Ψ : EuclideanFieldTheory n I X) :
    Nonempty ((sum Φ Ψ).pullback g ≅ sum (Φ.pullback g) (Ψ.pullback g)) :=
  ⟨isoOfOnPath fun P => (sum_onPath Φ Ψ (P.push g)).trans
    (sum_onPath (Φ.pullback g) (Ψ.pullback g) P).symm⟩

/-! ### Tensor products -/

/-- **On a connected family the values are multiplied.** -/
theorem tensorProduct_onPath (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X)
    (P : OddPath I X S) : (tensorProduct Φ Ψ).onPath P = Φ.onPath P * Ψ.onPath P :=
  (Φ.exists_onPath_eq_mul Ψ).choose_spec P

/-- **The tensor product does not depend on a choice**: a theory whose values on connected families
are the products of the values is isomorphic to it, in exactly one way. -/
theorem existsUnique_tensorProduct {Φ : EuclideanFieldTheory m I X} {Ψ : EuclideanFieldTheory n I X}
    {Θ : EuclideanFieldTheory (m + n) I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P * Ψ.onPath P) :
    ∃! f : tensorProduct Φ Ψ ⟶ Θ, IsIso f :=
  ⟨(isoOfOnPath fun P => (tensorProduct_onPath Φ Ψ P).trans (h P).symm).hom, inferInstance,
    fun _ _ => Subsingleton.elim _ _⟩

/-- On two components theories of odd degree have a sign: the value of the tensor product is minus
the product of the values. -/
theorem tensorProduct_two_odd (hm : Odd m) (hn : Odd n) (Φ : EuclideanFieldTheory m I X)
    (Ψ : EuclideanFieldTheory n I X) {B : EuclideanBordism I X S} (φ : B.Frame T 2) :
    ((tensorProduct Φ Ψ).valueSection B).coeff φ =
      -((Φ.valueSection B).coeff φ * (Ψ.valueSection B).coeff φ) := by
  rw [coeff_tensorProduct, Nat.choose_self, Nat.cast_one, mul_one, (hm.mul hn).neg_one_zpow,
    neg_one_smul]

/-- Tensor products distribute over sums. -/
theorem tensorProduct_sum (Φ Φ' : EuclideanFieldTheory m I X) (Ψ Ψ' : EuclideanFieldTheory n I X) :
    Nonempty (tensorProduct (sum Φ Φ') Ψ ≅ sum (tensorProduct Φ Ψ) (tensorProduct Φ' Ψ)) ∧
      Nonempty (tensorProduct Φ (sum Ψ Ψ') ≅ sum (tensorProduct Φ Ψ) (tensorProduct Φ Ψ')) :=
  ⟨⟨isoOfOnPath fun P => by simp only [sum_onPath, tensorProduct_onPath, add_mul]⟩,
    ⟨isoOfOnPath fun P => by simp only [sum_onPath, tensorProduct_onPath, mul_add]⟩⟩

/-- The constant theory `1` is a unit, up to writing the degree `0 + n` as `n`. -/
theorem constTheory_tensorProduct (Φ : EuclideanFieldTheory n I X) {B : EuclideanBordism I X S}
    (φ : B.Frame T k) :
    ((tensorProduct (constTheory (n := 0) (by decide) 1) Φ).valueSection B).coeff φ =
      (Φ.valueSection B).coeff φ := by
  have h : ∀ i, (constTheory (n := 0) (by decide) 1).onPath (B.path φ i) = 1 := fun i =>
    (constTheory_onPath (by decide) 1 _).trans (map_one _)
  rw [coeff_tensorProduct, zero_mul, zero_mul, zpow_zero, one_smul,
    coeff_eq_prod (P := B.path φ) (constTheory _ 1) φ fun _ => rfl]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  exact List.prod_eq_one fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h i

/-- **Tensor products are graded commutative** on connected families. -/
theorem tensorProduct_comm (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X)
    (P : OddPath I X S) : (tensorProduct Φ Ψ).onPath P =
      (-1 : ℝ) ^ (m * n) • (tensorProduct Ψ Φ).onPath P := by
  rw [tensorProduct_onPath, tensorProduct_onPath]
  exact SuperCommAlgebra.mul_comm_of_parity_zpow (Φ.parity_onPath P) (Ψ.parity_onPath P)

/-- Tensor products are associative, up to writing the degree in two ways. -/
theorem tensorProduct_assoc (Φ : EuclideanFieldTheory l I X) (Ψ : EuclideanFieldTheory m I X)
    (Θ : EuclideanFieldTheory n I X) {B : EuclideanBordism I X S} (φ : B.Frame T k) :
    ((tensorProduct (tensorProduct Φ Ψ) Θ).valueSection B).coeff φ =
      ((tensorProduct Φ (tensorProduct Ψ Θ)).valueSection B).coeff φ := by
  rw [coeff_eq_prod (P := B.path φ) _ φ fun _ => rfl,
    coeff_eq_prod (P := B.path φ) _ φ fun _ => rfl]
  simp only [tensorProduct_onPath, mul_assoc]

/-- The tensor product of the theories of `df` and `dg` is that of `df ∧ dg`: on a connected family
the product of the two coefficients of `θ`, in this order. -/
theorem tensorProduct_differentialTheory (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (P : OddPath I X S) :
    (tensorProduct (differentialTheory f) (differentialTheory g)).onPath P =
      (P.onGlobal f).coeff * (P.onGlobal g).coeff := by
  rw [tensorProduct_onPath, differentialTheory_onPath, differentialTheory_onPath]

/-! ### Forms -/

section Forms

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]

/-- **The form of a sum is the sum of the forms.** -/
theorem closedForm_sum (Φ Ψ : EuclideanFieldTheory n I X) :
    (sum Φ Ψ).closedForm = Φ.closedForm + Ψ.closedForm :=
  closedForm_eq_add fun P => sum_onPath Φ Ψ P

/-- **The form of a tensor product is the wedge product of the forms.** -/
theorem closedForm_tensorProduct (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X)
    (r : ℕ) (x : X) (v : Fin r → TangentSpace I x) :
    (tensorProduct Φ Ψ).closedForm.1 r x v = ∑ k : Finset.HasAntidiagonal.antidiagonal r,
      Manifold.wedgeForms (Φ.closedForm.1 k.1.1) (Ψ.closedForm.1 k.1.2) x
        (v ∘ Fin.cast (Finset.HasAntidiagonal.mem_antidiagonal.1 k.2)) :=
  closedForm_eq_wedge (fun P => tensorProduct_onPath Φ Ψ P) r x v

end Forms

open Manifold in
/-- **On the flat torus** the tensor product of the theories of `dx` and `dy` has the value `1` on
the standard frame, and in the other order `-1`. -/
theorem exists_tensorProduct_flatTorus : ∃ Φ Ψ : EuclideanFieldTheory 1 (𝓡 2) (FlatTorus 2),
    Φ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single 0 (1 : ℝ))) ∧
      Ψ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single 1 (1 : ℝ))) ∧
      (tensorProduct Φ Ψ).closedForm.1 2 0 (fun k => EuclideanSpace.single k (1 : ℝ)) = 1 ∧
      (tensorProduct Ψ Φ).closedForm.1 2 0 (fun k => EuclideanSpace.single k (1 : ℝ)) = -1 := by
  have hform (i : Fin 2) : ∃ Φ : EuclideanFieldTheory 1 (𝓡 2) (FlatTorus 2),
      Φ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single i (1 : ℝ))) :=
    exists_closedForm_eq_single (k := 1) (by simp) ⟨⟨_, FlatTorus.isSmoothForm_constForm _⟩,
      LinearMap.mem_ker.2 (FlatTorus.extDeriv_constForm _)⟩
  have hval {i j : Fin 2} {Φ Ψ : EuclideanFieldTheory 1 (𝓡 2) (FlatTorus 2)}
      (hΦ : Φ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single i (1 : ℝ))))
      (hΨ : Ψ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single j (1 : ℝ)))) :
      (tensorProduct Φ Ψ).closedForm.1 (1 + 1) =
        wedgeForms (FlatTorus.constForm (Pi.single i (1 : ℝ)))
          (FlatTorus.constForm (Pi.single j (1 : ℝ))) := by
    rw [closedForm_eq_wedgeForms (fun P => tensorProduct_onPath Φ Ψ P)
      (fun q hq => by rw [hΦ, Pi.single_eq_of_ne hq]) fun q hq => by rw [hΨ, Pi.single_eq_of_ne hq],
      hΦ, hΨ, Pi.single_eq_same, Pi.single_eq_same]
  obtain ⟨Φ, hΦ⟩ := hform 0
  obtain ⟨Ψ, hΨ⟩ := hform 1
  have hframe {i j : Fin 2} {Φ Ψ : EuclideanFieldTheory 1 (𝓡 2) (FlatTorus 2)}
      (hΦ : Φ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single i (1 : ℝ))))
      (hΨ : Ψ.closedForm.1 = Pi.single 1 (FlatTorus.constForm (Pi.single j (1 : ℝ)))) :=
    (congrArg (fun ξ : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin (1 + 1)]→L[ℝ] ℝ =>
      ξ 0 fun k => EuclideanSpace.single k (1 : ℝ)) (hval hΦ hΨ)).trans
        (wedgeForms_constForm_frame i j)
  exact ⟨Φ, Ψ, hΦ, hΨ, (hframe hΦ hΨ).trans (by norm_num), (hframe hΨ hΦ).trans (by norm_num)⟩

end FurtherTheorems.StolzTeichner.Sanity

end
