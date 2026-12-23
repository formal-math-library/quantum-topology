/-
Tests for cohomological field theories with flat unit.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.AlgebraicGeometry.Moduli.SemisimpleTheory
import Canon.Lemmas.ConfigurationSpace.CircleClass
import Canon.Lemmas.FurtherTheory.CohFT.HomogeneousUnit
import Canon.Lemmas.FurtherTheory.DeligneMumford.UnitalCohFT
import Canon.Lemmas.FurtherTheory.UnitalCohFT.ConstantMaps
import Canon.Lemmas.FurtherTheory.UnitalCohFT.DegreeZero
import Canon.Lemmas.FurtherTheory.UnitalCohFT.EulerRecursion
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FourPointOrder
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FrobeniusAlgebra
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HodgeExample
import Canon.Lemmas.FurtherTheory.UnitalCohFT.ProjectiveSpaceRing
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.SingularCohomology.SphereTorus
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Canon.Lemmas.Supplements.UnitalCohFT.ConstantMaps
import Canon.Lemmas.Supplements.UnitalCohFT.EulerConverse
import Canon.Lemmas.Supplements.UnitalCohFT.Family
import Canon.Lemmas.Supplements.UnitalCohFT.ProjectorWeight

/-!
# Tests for cohomological field theories with flat unit

* The notion: `curveClass_relabel`, `curveClass_glueSep`, `curveClass_glueNonsep`,
  `curveClass_forget`, `exists_equiv_flatCohFT`, `exists_homeomorph_moduli`.
* Its laws: `omega_three_comp`, `glueNonsep_omega_one_one`, `omega_one_one_ne_zero`,
  `exists_omega_ne`.
* The product: `omega_three_eq_mul`, `mul_frobenius`; semisimplicity: `isSemisimple_iff_eulerClass`,
  `isSemisimple_idempotents`.
* The topological theory of a Frobenius algebra: `tqft`, `isSemisimple_tqft_iff`,
  `exists_isSemisimple_projectiveSpace`, `degreeZero_omega_eq`.
* Even theories and the Hodge class: `isEven_iff_isEvenClass`, `exists_isEven_integral_one_one`,
  `exists_degreeZero_ne`.
* The push-forward in homogeneity: `forgetPush_eq_iff`, `forgetPush_psiClass`; the family over `V`:
  `isHomogeneous_iff_family`.
* Homogeneity: `isHomogeneous_iff`, `exists_isHomogeneous_projectiveLine`,
  `exists_isHomogeneous_threeSpace`, `isHomogeneous_unit`, `isHomogeneous_pairing`,
  `isHomogeneous_product`, `isHomogeneous_projector`, `isHomogeneous_integral`,
  `isHomogeneous_recursion_zero`, `isHomogeneous_iff_recursion`, `isHomogeneous_tqft_iff`,
  `isHomogeneous_iff_grading`.
* Gradings: `existsUnique_isGradingOperator`, `isGradingOperator_eigenspace`.
-/

noncomputable section

universe u

namespace UnitalCohFT.Sanity

open ModuliIntersectionData DirectSum AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-! ### Degrees of classes -/

/-- Half the degree multiplies `H^k` by `k/2`. -/
theorem halfDegree_of (k : ℕ) (a : singularCohomologyB ℂ Y ℂ k) :
    ComplexCohomology.halfDegree Y (ComplexCohomology.of k a) =
      ((k : ℂ) / 2) • ComplexCohomology.of k a :=
  DirectSum.toModule_lof ℂ k a

/-- Half the degree kills `1`. -/
theorem halfDegree_one : ComplexCohomology.halfDegree Y (1 : ComplexCohomology Y) = 0 := by
  refine (halfDegree_of 0 _).trans ?_
  simp

/-- A class of degree one is multiplied by `1/2`. -/
theorem exists_halfDegree_one : ∃ (X : Type) (_ : TopologicalSpace X)
    (a : singularCohomologyB ℂ X ℂ 1), ComplexCohomology.of 1 a ≠ 0 ∧
      ComplexCohomology.halfDegree X (ComplexCohomology.of 1 a) =
        (1 / 2 : ℂ) • ComplexCohomology.of 1 a := by
  refine ⟨Circle, inferInstance, circleGenerator ℂ, fun h => ?_,
    (halfDegree_of 1 _).trans (by norm_num)⟩
  have h1 := congrArg (DirectSum.component ℂ ℕ (singularCohomologyB ℂ Circle ℂ) 1) h
  erw [DirectSum.component.lof_self, map_zero] at h1
  have h4 := singularCohomologyOneCircle_circleGenerator ℂ
  rw [h1, map_zero] at h4
  exact zero_ne_one h4

/-- A multiple of `1` has no component of positive degree. -/
theorem component_smul_one (c : ℂ) {k : ℕ} (hk : k ≠ 0) :
    DirectSum.component ℂ ℕ (singularCohomologyB ℂ Y ℂ) k (c • (1 : ComplexCohomology Y)) = 0 := by
  refine (LinearMap.map_smul _ c _).trans ?_
  refine (congrArg (c • ·) ?_).trans (smul_zero c)
  show DirectSum.component ℂ ℕ (singularCohomologyB ℂ Y ℂ) k (ComplexCohomology.of 0 _) = 0
  exact (DirectSum.component.of ℂ _ _ _).trans (dif_neg (Ne.symm hk))

/-! ### The value of a class at a point -/

/-- The value of `1` at a point is `1`. -/
theorem valueAt_one (x : Y) : ComplexCohomology.valueAt x (1 : ComplexCohomology Y) = 1 :=
  StableMappingClass.Moduli.valueAt_unit x

/-- The value of a class is the same at points joined by a path. -/
theorem valueAt_eq_of_joined {x y : Y} (h : Joined x y) :
    ComplexCohomology.valueAt (X := Y) x = ComplexCohomology.valueAt y :=
  LinearMap.ext (StableMappingClass.Moduli.valueAt_congr h)

/-! ### The spaces and the laws -/

/-- **A theory lives on the Deligne–Mumford spaces**: its spaces are those of stable curves, so
there are none of the unstable types, and forgetting a point of a curve is stabilisation. -/
theorem exists_homeomorph_moduli : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V], UnitalCohFT M V →
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      (∀ g n, 2 * g + n ≤ 2 → IsEmpty (M.space g n)) ∧
      ∀ (g n : ℕ) (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n),
        C'.IsStabilisation C → e g n (M.forget h ((e g (n + 1)).symm (.mk C'))) = .mk C := by
  intro M V _ _ _ F
  obtain ⟨e, -, -, -, -, hf, -⟩ := F.isDeligneMumford
  exact ⟨e, fun g n h => ⟨fun x => (StableMappingClass.Moduli.isEmpty_moduli_of_le_two h).false
    (e g n x)⟩, hf⟩

/-- **The classes are symmetric**: a permutation of the vectors does not change `Ω_{0,3}`. -/
theorem omega_three_comp : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (v : Fin 3 → V)
    (σ : Equiv.Perm (Fin 3)), F.omega 0 3 (v ∘ σ) = F.omega 0 3 v :=
  fun _ _ _ _ _ F v σ => FurtherTheory.CohFT.omega_three_perm F.isDeligneMumford F v σ

/-- **The torus counts the dimension**: on the curves of genus one with a node, the class
`Ω_{1,1}(1)` is `dim V`. -/
theorem glueNonsep_omega_one_one : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
    ComplexCohomology.pullback (M.glueNonsep (g := 1) (g' := 0) (n := 1) rfl).hom
      (F.omega 1 1 ![F.unit]) = (Module.finrank ℂ V : ℂ) • 1 := by
  intro M V _ _ _ F
  rw [F.omega_glueNonsep rfl (by norm_num) (Module.finBasis ℂ V)]
  have key : ∀ i, F.omega 0 3 (Fin.snoc (Fin.snoc ![F.unit] (Module.finBasis ℂ V i))
      (F.pairing.dualBasis F.pairing_nondegenerate (Module.finBasis ℂ V) i)) = 1 := fun i => by
    let b := Module.finBasis ℂ V
    let d := F.pairing.dualBasis F.pairing_nondegenerate b
    have e : (Fin.snoc (Fin.snoc ![F.unit] (b i)) (d i) : Fin 3 → V) =
        ![d i, b i, F.unit] ∘ Equiv.swap (0 : Fin 3) 2 := by
      funext j; fin_cases j <;> rfl
    show F.omega 0 3 (Fin.snoc (Fin.snoc ![F.unit] (b i)) (d i)) = 1
    rw [e, omega_three_comp M V F, F.omega_three, LinearMap.BilinForm.apply_dualBasis_left,
      if_pos rfl, one_smul]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

/-- **Non-example**: classes that vanish on the curves of genus one form no theory. -/
theorem omega_one_one_ne_zero : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (F : UnitalCohFT M V),
    F.omega 1 1 ≠ 0 := by
  intro M V _ _ _ _ F h
  have h1 := glueNonsep_omega_one_one M V F
  have : Nonempty (M.space 0 3) :=
    StableMappingClass.Recon.nonempty_space_zero_three F.isDeligneMumford
  rw [h, _root_.zero_apply, map_zero, eq_comm, ← zero_smul ℂ (1 : ComplexCohomology (M.space 0 3))]
    at h1
  exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 (FurtherTheory.CohFT.smul_one_injective h1))

section Curves

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V)

/-- The spaces of the theory are the moduli spaces of stable curves. -/
def curves (g n : ℕ) : C(M.space g n, StableNodalCurve.Moduli g n) :=
  ⟨F.isDeligneMumford.choose g n, (F.isDeligneMumford.choose g n).continuous⟩

/-- The point of the theory's space that a stable curve gives. -/
def ofCurves (g n : ℕ) : C(StableNodalCurve.Moduli g n, M.space g n) :=
  ⟨(F.isDeligneMumford.choose g n).symm, (F.isDeligneMumford.choose g n).symm.continuous⟩

/-- The class `Ω_{g,n}(v)` on the moduli space of stable curves. -/
def curveClass (g n : ℕ) (v : Fin n → V) : ComplexCohomology (StableNodalCurve.Moduli g n) :=
  ComplexCohomology.pullback (ofCurves F g n) (F.omega g n v)

/-- Pulling a class on a moduli space of curves back. -/
theorem pullback_curves_comp {X : Type 1} [TopologicalSpace X] {g n : ℕ} (f : C(X, M.space g n))
    (v : Fin n → V) : ComplexCohomology.pullback ((curves F g n).comp f) (curveClass F g n v) =
      ComplexCohomology.pullback f (F.omega g n v) := by
  refine (singularCohomologyRingMap_map ℂ _ _ _).trans ?_
  refine congrArg (fun k => singularCohomologyRingMap ℂ k (F.omega g n v)) ?_
  exact ContinuousMap.ext fun x => (F.isDeligneMumford.choose g n).symm_apply_apply _

/-- **The classes are equivariant** under renumbering the marked points of stable curves. -/
theorem curveClass_relabel {g n : ℕ} (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ∃ R : C(StableNodalCurve.Moduli g n, StableNodalCurve.Moduli g n),
      (∀ C D : StableNodalCurve g n,
        D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) → R (.mk C) = .mk D) ∧
      ∀ v, ComplexCohomology.pullback R (curveClass F g n v) = curveClass F g n (v ∘ σ) := by
  refine ⟨(curves F g n).comp ((M.relabel σ).hom.comp (ofCurves F g n)), fun C D hD =>
    F.isDeligneMumford.choose_spec.1 g n σ C D hD, fun v => (pullback_curves_comp F _ v).trans ?_⟩
  exact (singularCohomologyRingMap_map ℂ _ _ _).symm.trans (congrArg _ (F.omega_relabel h σ v))

/-- **The classes factorise where two marked points of a stable curve are glued.** -/
theorem curveClass_glueNonsep {g n : ℕ} (h : 2 < 2 * g + (n + 2)) :
    ∃ R : C(StableNodalCurve.Moduli g (n + 2), StableNodalCurve.Moduli (g + 1) n),
      (∀ (C₀ : StableNodalCurve g (n + 2)) (C : StableNodalCurve (g + 1) n),
        C.IsGluing (ι := Unit) (fun _ => C₀)
          {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
          (fun j => ⟨(), j.castSucc.castSucc⟩) → R (.mk C₀) = .mk C) ∧
      ∀ (v : Fin n → V) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
        ComplexCohomology.pullback R (curveClass F (g + 1) n v) = ∑ i, curveClass F g (n + 2)
          (Fin.snoc (Fin.snoc v (b i)) (F.pairing.dualBasis F.pairing_nondegenerate b i)) := by
  refine ⟨(curves F _ n).comp ((M.glueNonsep rfl).hom.comp (ofCurves F g (n + 2))), fun C₀ C hC =>
    F.isDeligneMumford.choose_spec.2.2.1 _ g n rfl C₀ C hC,
    fun v b => (pullback_curves_comp F _ v).trans ?_⟩
  refine (singularCohomologyRingMap_map ℂ _ _ _).symm.trans
    ((congrArg _ (F.omega_glueNonsep rfl h b v)).trans ?_)
  exact map_sum _ _ _

/-- **The classes factorise where two stable curves are glued at a marked point of each.** -/
theorem curveClass_glueSep (gs ns : Bool → ℕ) (h : ∀ b, 2 < 2 * gs b + (ns b + 1)) :
    ∃ R : C(StableNodalCurve.Moduli (gs false) (ns false + 1) ×
        StableNodalCurve.Moduli (gs true) (ns true + 1),
        StableNodalCurve.Moduli (gs false + gs true) (ns false + ns true)),
      (∀ (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) C,
        C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
          (fun j => Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
            (finSumFinEquiv.symm j)) → R (.mk (Cs false), .mk (Cs true)) = .mk C) ∧
      ∀ v (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
        ComplexCohomology.pullback R (curveClass F _ _ v) = ∑ i,
          ComplexCohomology.pullback (ContinuousMap.fst :
            C(StableNodalCurve.Moduli _ _ × StableNodalCurve.Moduli _ _, _)) (curveClass F
              (gs false) (ns false + 1) (Fin.snoc (fun a => v (Fin.castAdd _ a)) (b i))) *
          ComplexCohomology.pullback (ContinuousMap.snd :
            C(StableNodalCurve.Moduli _ _ × StableNodalCurve.Moduli _ _, _)) (curveClass F
              (gs true) (ns true + 1) (Fin.snoc (fun a => v (Fin.natAdd _ a))
                (F.pairing.dualBasis F.pairing_nondegenerate b i))) := by
  refine ⟨(curves F _ _).comp ((M.glueSep rfl rfl).hom.comp
    ((ofCurves F _ _).prodMap (ofCurves F _ _))), fun Cs C hC =>
    F.isDeligneMumford.choose_spec.2.1 gs ns _ _ rfl rfl Cs C (by simpa using hC),
    fun v b => (pullback_curves_comp F _ v).trans ?_⟩
  refine (singularCohomologyRingMap_map ℂ _ _ _).symm.trans
    ((congrArg _ (F.omega_glueSep rfl rfl (h false) (h true) b v)).trans ?_)
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans ?_)
  exact congrArg₂ (· * ·)
    ((singularCohomologyRingMap_map ℂ _ _ _).trans
      (singularCohomologyRingMap_map ℂ (ofCurves F _ _) ContinuousMap.fst _).symm)
    ((singularCohomologyRingMap_map ℂ _ _ _).trans
      (singularCohomologyRingMap_map ℂ (ofCurves F _ _) ContinuousMap.snd _).symm)

/-- **A marked point that carries the unit may be forgotten**, and the curve stabilised. -/
theorem curveClass_forget {g n : ℕ} (h : 2 < 2 * g + n) :
    ∃ R : C(StableNodalCurve.Moduli g (n + 1), StableNodalCurve.Moduli g n),
      (∀ (C' : StableNodalCurve g (n + 1)) (C : StableNodalCurve g n),
        C'.IsStabilisation C → R (.mk C') = .mk C) ∧
      ∀ v, curveClass F g (n + 1) (Fin.snoc v F.unit) =
        ComplexCohomology.pullback R (curveClass F g n v) := by
  refine ⟨(curves F g n).comp ((M.forget h).comp (ofCurves F g (n + 1))), fun C' C hC =>
    F.isDeligneMumford.choose_spec.2.2.2.2.1 g n h C' C hC,
    fun v => ((pullback_curves_comp F _ v).trans ?_).symm⟩
  exact (singularCohomologyRingMap_map ℂ _ _ _).symm.trans (congrArg _ (F.omega_forget h v).symm)

end Curves

/-- **Over the moduli spaces of stable curves nothing is added to the source's notion**: the
theories are those on the spaces `M̄_{g,n}` themselves, with the same pairing, unit, classes,
product, semisimplicity, degree-zero part and homogeneity. -/
theorem exists_equiv_flatCohFT : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V],
    ∃ e : (Σ p : LinearMap.BilinForm ℂ V × V, FurtherTheory.FlatCohFT p.1 p.2) ≃
        UnitalCohFT FurtherTheory.DeligneMumford.data V,
      ∀ F, (e F).pairing = F.1.1 ∧ (e F).unit = F.1.2 ∧
        (∀ g n v, (e F).omega g n v = F.2.omega g n v) ∧ (∀ u w, (e F).mul u w = F.2.mul u w) ∧
          ((e F).IsSemisimple ↔ F.2.IsSemisimple) ∧ (e F).degreeZero = e ⟨F.1, F.2.degreeZero⟩ ∧
            ∀ μ δ r, (e F).IsHomogeneous μ δ r ↔ F.2.IsHomogeneous μ δ r :=
  UnitalCohFT.exists_equiv_flatCohFT

/-! ### The quantum product -/

/-- **The product carries all of `Ω_{0,3}`**: the space `M̄_{0,3}` is a point, so no point is chosen
and there is no higher class. -/
theorem omega_three_eq_mul : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (u w x : V),
    F.omega 0 3 ![u, w, x] = F.pairing (F.mul u w) x • 1 :=
  fun _ _ _ _ _ F => FurtherTheory.CohFT.omega_three_eq F.isDeligneMumford F

/-- **The Frobenius algebra of a theory**: the product is commutative and associative, with the flat
unit as unit, and the pairing is invariant. -/
theorem mul_frobenius : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
    (∀ u w, F.mul u w = F.mul w u) ∧ (∀ u w x, F.mul (F.mul u w) x = F.mul u (F.mul w x)) ∧
      (∀ u, F.mul u F.unit = u) ∧ ∀ u w x, F.pairing (F.mul u w) x = F.pairing u (F.mul w x) :=
  fun _ _ _ _ _ F => ⟨FurtherTheory.CohFT.mul_comm' F.isDeligneMumford F,
    FurtherTheory.CohFT.mul_assoc F.isDeligneMumford F,
    FurtherTheory.CohFT.mul_unit F.isDeligneMumford F,
    FurtherTheory.CohFT.pairing_mul_left F.isDeligneMumford F⟩

/-- **A theory is semisimple exactly if its Euler class is invertible.** -/
theorem isSemisimple_iff_eulerClass : ∀ (M : ModuliIntersectionData.{1}) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (r : ℕ)
    (b : Module.Basis (Fin r) ℂ V), F.IsSemisimple ↔
      ∃ w, F.mul (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) w = F.unit :=
  fun _ _ _ _ _ F _ b => FurtherTheory.CohFT.isSemisimple_iff_eulerClass F.isDeligneMumford F b

/-- A semisimple theory has a basis of idempotents, orthogonal for the pairing, with squares
`θ i ≠ 0` and with invertible Euler class `∑ θ i⁻¹ • P i`. -/
theorem isSemisimple_idempotents : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V), F.IsSemisimple →
    ∃ P : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      (∀ i j, F.mul (P i) (P j) = if i = j then P i else 0) ∧
      (∀ i j, i ≠ j → F.pairing (P i) (P j) = 0) ∧ (∀ i, F.pairing (P i) (P i) ≠ 0) ∧
      ∃ w, F.mul (∑ i, F.mul (P i) ((F.pairing (P i) (P i))⁻¹ • P i)) w = ∑ i, P i := by
  intro M V _ _ _ F h
  have := (StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford
    F.isDeligneMumford).pathConnectedSpace_zero_three
  exact F.exists_idempotents_of_isSemisimple h

/-- A theory of rank one is semisimple. -/
theorem isSemisimple_of_rank_one : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V), Module.finrank ℂ V = 1 →
    F.IsSemisimple := by
  intro M V _ _ _ F hV
  have := (StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford
    F.isDeligneMumford).pathConnectedSpace_zero_three
  exact F.isSemisimple_of_finrank_eq_one hV

/-! ### The topological field theory of a Frobenius algebra -/

section Frobenius

variable {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- The pairing `(a, b) ↦ ε(ab)` of an algebra with a functional. -/
def traceForm (ε : A →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ A :=
  (LinearMap.mul ℂ A).compr₂ ε

omit [FiniteDimensional ℂ A] in
/-- The formula for the pairing. -/
theorem traceForm_apply (ε : A →ₗ[ℂ] ℂ) (a b : A) : traceForm ε a b = ε (a * b) := rfl

/-- The handle element. -/
def handle (ε : A →ₗ[ℂ] ℂ) (hε : (traceForm ε).Nondegenerate) : A :=
  ∑ i, Module.finBasis ℂ A i * (traceForm ε).dualBasis hε (Module.finBasis ℂ A) i

/-- The handle element in any basis. -/
theorem handle_eq_sum {r : ℕ} (ε : A →ₗ[ℂ] ℂ) (hε : (traceForm ε).Nondegenerate)
    (b : Module.Basis (Fin r) ℂ A) :
    handle ε hε = ∑ i, b i * (traceForm ε).dualBasis hε b i := by
  have key : ∀ {m : ℕ} (c : Module.Basis (Fin m) ℂ A) (x : A),
      ε ((∑ i, c i * (traceForm ε).dualBasis hε c i) * x) =
        LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x) := fun {m} c x => by
    rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    have hd : ∀ y, c.repr y i = traceForm ε ((traceForm ε).dualBasis hε c i) y := fun y => by
      conv_rhs => rw [← c.sum_repr y]
      simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hd, traceForm_apply]
    congr 1
    ring
  refine sub_eq_zero.1 (hε.1 _ fun x => ?_)
  rw [traceForm_apply, sub_mul, map_sub, handle, key, key, sub_self]

/-- **The topological field theory of a Frobenius algebra**, `Ω_{g,n}(v) = ε(H^g v₁ ⋯ v_n)` with the
handle element `H`. -/
def tqft {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) (ε : A →ₗ[ℂ] ℂ)
    (hε : (traceForm ε).Nondegenerate) : UnitalCohFT M A where
  isDeligneMumford := hM
  pairing := traceForm ε
  pairing_isSymm := ⟨fun a b => by rw [traceForm_apply, traceForm_apply, mul_comm]⟩
  pairing_nondegenerate := hε
  unit := 1
  omega g n := if 2 < 2 * g + n then ((ε.comp (LinearMap.mulLeft ℂ (handle ε hε ^ g))).smulRight
    (1 : ComplexCohomology (M.space g n))).compMultilinearMap
      (MultilinearMap.mkPiAlgebra ℂ (Fin n) A) else 0
  omega_relabel {g n} hs σ v := by
    rw [if_pos hs]
    simp [Equiv.prod_comp σ v]
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' h₁ h₂ {r} b v := by
    rw [if_pos (show 2 < 2 * g + n by omega), if_pos h₁, if_pos h₂]
    subst h h'
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul, map_one,
      smul_mul_smul_comm, mul_one, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.cast_eq_self, ← Finset.sum_smul]
    congr 1
    rw [Fin.prod_univ_add, pow_add, mul_mul_mul_comm,
      ← FurtherTheory.CohFT.sum_trace_mul_trace (traceForm_apply ε) hε b]
    simp only [mul_assoc]
  omega_glueNonsep {g g' n} h h₁ {r} b v := by
    rw [if_pos (show 2 < 2 * g + n by omega), if_pos h₁]
    subst h
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul, map_one,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_smul, ← map_sum]
    congr 2
    rw [pow_succ, handle_eq_sum ε hε b, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  omega_forget {g n} h v := by
    rw [if_pos (show 2 < 2 * g + (n + 1) by omega), if_pos h]
    simp [Fin.prod_univ_castSucc]
  omega_three u w := by
    simp [Fin.prod_univ_three, traceForm_apply]
  omega_unstable h := if_neg (by omega)

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) (ε : A →ₗ[ℂ] ℂ)
  (hε : (traceForm ε).Nondegenerate)

/-- The classes of the topological theory. -/
theorem omega_tqft {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → A) :
    (tqft hM ε hε).omega g n v =
      ε (handle ε hε ^ g * ∏ i, v i) • (1 : ComplexCohomology (M.space g n)) := by
  simp only [tqft, if_pos h]
  rfl

/-- The product of the topological theory is that of the algebra. -/
theorem mul_tqft (u w : A) : (tqft hM ε hε).mul u w = u * w := by
  have := StableMappingClass.Recon.nonempty_space_zero_three hM
  refine ((traceForm ε).toDual hε).injective (LinearMap.ext fun x => ?_)
  refine FurtherTheory.CohFT.smul_one_injective (X := M.space 0 3) ?_
  refine (FurtherTheory.CohFT.omega_three_eq hM (tqft hM ε hε) u w x).symm.trans ?_
  rw [omega_tqft hM ε hε (by norm_num), pow_zero, one_mul, Fin.prod_univ_three]
  rfl

/-- The topological theory is its own degree-zero part. -/
theorem degreeZero_tqft (g n : ℕ) (v : Fin n → A) :
    (tqft hM ε hε).degreeZero.omega g n v = (tqft hM ε hε).omega g n v := by
  show ComplexCohomology.degreeZero _ ((tqft hM ε hε).omega g n v) = _
  by_cases h : 2 < 2 * g + n
  · rw [omega_tqft hM ε hε h, map_smul, ComplexCohomology.degreeZero_one]
  · rw [(tqft hM ε hε).omega_unstable (not_lt.1 h), _root_.zero_apply, map_zero]

/-- The topological theory is even. -/
theorem isEven_tqft : (tqft hM ε hε).IsEven := fun g n h v k hk => by
  rw [omega_tqft hM ε hε h]
  exact component_smul_one _ fun h0 => by simp [h0] at hk

/-- **The topological theory of a Frobenius algebra is semisimple exactly if the algebra has no
nilpotent elements.** -/
theorem isSemisimple_tqft_iff : (tqft hM ε hε).IsSemisimple ↔ IsReduced A := by
  simp only [IsSemisimple, mul_tqft hM]
  refine ⟨fun ⟨e, he⟩ => (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => ?_, fun h => ?_⟩
  · have h0 := he a a
    rw [← sq, ha, map_zero] at h0
    exact e.map_eq_zero_iff.1 (funext fun i => mul_self_eq_zero.1 (congrFun h0.symm i))
  · exact FurtherTheory.CohFT.exists_linearEquiv_pi (· * ·) 1 mul_comm mul_assoc mul_one add_mul
      smul_mul_assoc fun a ha => h.eq_zero a ⟨2, (sq a).trans ha⟩

end Frobenius

/-- **The theories of rank one**: for `θ ≠ 0` the numbers `θ^{1-g} v₁ ⋯ v_n` are a theory with unit
`1`, whose product does not depend on `θ`. -/
theorem exists_rank_one : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford → ∀ θ : ℂ, θ ≠ 0 →
    ∃ F : UnitalCohFT M ℂ, F.unit = 1 ∧ (∀ u w, F.pairing u w = θ * (u * w)) ∧
      (∀ u w, F.mul u w = u * w) ∧ ∀ g n, 2 < 2 * g + n → ∀ v,
        F.omega g n v = (θ ^ (1 - (g : ℤ)) * ∏ i, v i) • 1 := by
  intro M hM θ hθ
  have h : (traceForm (θ • LinearMap.id : ℂ →ₗ[ℂ] ℂ)).Nondegenerate :=
    ⟨fun a ha => by simpa [traceForm_apply, hθ] using ha 1,
      fun a ha => by simpa [traceForm_apply, hθ] using ha 1⟩
  have hH : handle _ h = θ⁻¹ := by
    have h1 := FurtherTheory.CohFT.sum_trace_mul_trace (traceForm_apply _) h
      (Module.finBasis ℂ ℂ) 1 1
    simp only [one_mul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
      mul_mul_mul_comm θ, ← Finset.mul_sum] at h1
    exact eq_inv_of_mul_eq_one_right (mul_left_cancel₀ hθ (by rw [← mul_assoc, mul_one]; exact h1))
  refine ⟨tqft hM _ h, rfl, fun u w => rfl, mul_tqft hM _ h, fun g n hs v => ?_⟩
  rw [omega_tqft hM _ h hs, hH, zpow_sub₀ hθ, zpow_one, zpow_natCast]
  simp [div_eq_mul_inv, mul_assoc]

/-- The trace of `ℂ × ℂ` with the weights `2` and `3`. -/
def scaledTrace : ℂ × ℂ →ₗ[ℂ] ℂ :=
  (2 : ℂ) • LinearMap.fst ℂ ℂ ℂ + (3 : ℂ) • LinearMap.snd ℂ ℂ ℂ

/-- The weighted trace of `ℂ × ℂ` is nondegenerate. -/
theorem scaledTrace_nondegenerate : (traceForm scaledTrace).Nondegenerate := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 := ha (1, 0); have h2 := ha (0, 1)
    simp [traceForm_apply, scaledTrace] at h1 h2
    exact Prod.ext h1 h2
  · have h1 := ha (1, 0); have h2 := ha (0, 1)
    simp [traceForm_apply, scaledTrace] at h1 h2
    exact Prod.ext h1 h2

/-- A semisimple theory need not have idempotents of square one: for the weighted trace the squares
of the two idempotents are `2` and `3`. -/
theorem exists_isSemisimple_pair : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∃ F : UnitalCohFT M (ℂ × ℂ), F.IsSemisimple ∧ (∀ u w, F.mul u w = u * w) ∧
      F.pairing (1, 0) (1, 0) = 2 ∧ F.pairing (0, 1) (0, 1) = 3 := by
  intro M hM
  refine ⟨tqft hM scaledTrace scaledTrace_nondegenerate,
    (isSemisimple_tqft_iff hM _ _).2 inferInstance, mul_tqft hM _ _, ?_, ?_⟩ <;>
  simp [tqft, traceForm_apply, scaledTrace]

/-- The trace of the dual numbers. -/
def dualTrace : DualNumber ℂ →ₗ[ℂ] ℂ where
  toFun a := TrivSqZeroExt.snd a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ (DualNumber ℂ) :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ × ℂ))

/-- The trace of a dual number is its coefficient of `ε`. -/
theorem dualTrace_apply (a : DualNumber ℂ) : dualTrace a = TrivSqZeroExt.snd a := rfl

/-- The trace of the dual numbers is nondegenerate. -/
theorem dualTrace_nondegenerate : (traceForm dualTrace).Nondegenerate := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 := ha 1; have h2 := ha DualNumber.eps
    simp [traceForm_apply, dualTrace_apply, TrivSqZeroExt.snd_mul] at h1 h2
    exact TrivSqZeroExt.ext h2 h1
  · have h1 := ha 1; have h2 := ha DualNumber.eps
    simp [traceForm_apply, dualTrace_apply, TrivSqZeroExt.snd_mul] at h1 h2
    exact TrivSqZeroExt.ext h2 h1

/-- **The theory of the cohomology ring of the projective line is not semisimple.** -/
theorem exists_not_isSemisimple : ∃ (M : ModuliIntersectionData.{1}) (V : Type)
    (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (F : UnitalCohFT M V),
    ¬ F.IsSemisimple := by
  refine ⟨_, DualNumber ℂ, inferInstance, inferInstance, inferInstance,
    tqft FurtherTheory.DeligneMumford.isDeligneMumford_data dualTrace dualTrace_nondegenerate,
    fun h => ?_⟩
  have h0 := ((isSemisimple_tqft_iff _ _ _).1 h).eq_zero (DualNumber.eps : DualNumber ℂ)
    ⟨2, by rw [sq, DualNumber.eps_mul_eps]⟩
  simpa using congrArg TrivSqZeroExt.snd h0

/-- The trace form of the quantum cohomology ring of projective space is nondegenerate. -/
theorem traceForm_integral_nondegenerate (n : ℕ) (q : ℂ) :
    (traceForm (FurtherTheory.ProjectiveSpaceRing.integral n q)).Nondegenerate :=
  ⟨fun _ ha => FurtherTheory.ProjectiveSpaceRing.eq_zero_of_integral_mul ha,
    fun _ ha => FurtherTheory.ProjectiveSpaceRing.eq_zero_of_integral_mul fun b => by
      rw [mul_comm]; exact ha b⟩

/-- **The quantum cohomology ring of projective space.**  There is a theory on `ℂ[ω]/(ω^{n+1} - q)`
with this product, in which `ω^i` and `ω^j` pair to `1` for `i + j = n` and else to `0`; for `n ≠ 0`
it is semisimple exactly for `q ≠ 0`. -/
theorem exists_isSemisimple_projectiveSpace : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∀ (n : ℕ) (q : ℂ),
      ∃ F : UnitalCohFT M (AdjoinRoot (Polynomial.X ^ (n + 1) - Polynomial.C q)),
        (∀ u w, F.mul u w = u * w) ∧ (∀ i ≤ n, ∀ j ≤ n,
          F.pairing (AdjoinRoot.root _ ^ i) (AdjoinRoot.root _ ^ j) = if i + j = n then 1 else 0) ∧
        (n ≠ 0 → (F.IsSemisimple ↔ q ≠ 0)) := by
  intro M hM n q
  have hε := traceForm_integral_nondegenerate n q
  refine ⟨tqft hM _ hε, mul_tqft hM _ hε, fun i hi j hj => ?_, fun hn => ?_⟩
  · exact (congrArg _ (pow_add _ i j).symm).trans
      (FurtherTheory.ProjectiveSpaceRing.integral_root_pow (by omega))
  · rw [isSemisimple_tqft_iff hM, FurtherTheory.ProjectiveSpaceRing.isReduced_iff hn]

/-- **The marked points are told apart**: there is a theory in which a unit at the last of five
points gives another class than a unit at the first. -/
theorem exists_omega_ne : ∃ (M : ModuliIntersectionData.{1}) (V : Type) (_ : AddCommGroup V)
    (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (F : UnitalCohFT M V) (x : V),
    F.omega 0 5 ![x, x, x, x, F.unit] ≠ F.omega 0 5 ![F.unit, x, x, x, x] := by
  have hM := FurtherTheory.DeligneMumford.isDeligneMumford_data
  have hε := traceForm_integral_nondegenerate 3 0
  exact ⟨_, _, inferInstance, inferInstance, inferInstance,
    FurtherTheory.CohFT.exists_omega_ne hM (F := tqft hM _ hε) (traceForm_apply _) rfl
      (Module.finBasis ℂ _) rfl (omega_tqft hM _ hε)⟩

/-! ### Even theories and the theory of the Hodge class -/

/-- A theory is even exactly if every class of it is, which is a condition on a class of any
space. -/
theorem isEven_iff_isEvenClass : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
    F.IsEven ↔ ∀ g n v, StableMappingClass.Recon.IsEvenClass (F.omega g n v) := by
  intro M V _ _ _ F
  refine ⟨fun h g n v k hk => ?_, fun h g n _ v k hk => DFinsupp.single_eq_zero.1 (h g n v k hk)⟩
  by_cases hs : 2 < 2 * g + n
  · exact (congrArg (ComplexCohomology.of k) (h g n hs v k hk)).trans (map_zero _)
  · rw [F.omega_unstable (not_lt.1 hs), _root_.zero_apply, map_zero]

/-- The generator of the first cohomology of the circle is not even. -/
theorem exists_not_isEvenClass : ∃ (X : Type) (_ : TopologicalSpace X) (a : ComplexCohomology X),
    ¬ StableMappingClass.Recon.IsEvenClass a := by
  refine ⟨Circle, inferInstance, ComplexCohomology.of 1 (circleGenerator ℂ), fun h => ?_⟩
  have h1 : ComplexCohomology.of 1 (DirectSum.component ℂ ℕ (singularCohomologyB ℂ Circle ℂ) 1
      (ComplexCohomology.of 1 (circleGenerator ℂ))) = 0 := h 1 odd_one
  erw [DirectSum.component.lof_self] at h1
  have h4 := singularCohomologyOneCircle_circleGenerator ℂ
  rw [DFinsupp.single_eq_zero.1 h1, map_zero] at h4
  exact zero_ne_one h4

/-- **The classes of an even theory are central.** -/
theorem isEven_commute : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V), F.IsEven →
    ∀ g n v a, Commute (F.omega g n v) a :=
  fun M V _ _ _ F h g n v _ => ((isEven_iff_isEvenClass M V F).1 h g n v).commute _

/-- **A theory with classes of positive degree.**  The exponentials of `t` times the first Chern
class of the Hodge bundle are an even theory, and its class on the elliptic curves has the integral
`t/24`. -/
theorem exists_isEven_integral_one_one : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ t : ℂ, ∃ F : UnitalCohFT M ℂ, F.IsEven ∧ F.pairing F.unit F.unit = 1 ∧
      M.integral 1 1 (F.omega 1 1 fun _ => 1) = t / 24 :=
  fun _ hM t => ⟨_, FurtherTheory.isEven_hodgeTheory hM t, mul_one (1 : ℂ),
    FurtherTheory.integral_hodgeTheory_one_one hM t⟩

/-- **The degree-zero part can differ from the theory.** -/
theorem exists_degreeZero_ne : ∃ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M ℂ),
    F.degreeZero.omega 1 1 ≠ F.omega 1 1 :=
  ⟨_, _, FurtherTheory.degreeZero_hodgeTheory_ne FurtherTheory.DeligneMumford.isDeligneMumford_data
    one_ne_zero⟩

/-- The underlying topological theory has the same product. -/
theorem mul_degreeZero : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (u w : V),
    F.degreeZero.mul u w = F.mul u w :=
  fun _ _ _ _ _ F => FurtherTheory.CohFT.degreeZero_mul F

/-- **The underlying topological theory is that of the Frobenius algebra**: it is the same for two
theories with the same pairing and product. -/
theorem degreeZero_omega_eq : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F F' : UnitalCohFT M V), F'.pairing = F.pairing →
    (∀ u w, F'.mul u w = F.mul u w) →
      ∀ g n v, F'.degreeZero.omega g n v = F.degreeZero.omega g n v :=
  fun _ _ _ _ _ F _ => FurtherTheory.CohFT.degreeZero_omega_eq F.isDeligneMumford

/-! ### Homogeneity -/

/-- **The push-forward along a forgetful map** is the class with the same integrals: every class has
exactly one, so the value `0` that `forgetPush` would take elsewhere is never met. -/
theorem forgetPush_eq_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (α : ComplexCohomology (M.space g (n + 1)))
      (β : ComplexCohomology (M.space g n)), forgetPush h α = β ↔ ∀ γ,
        M.integral g n (β * γ) =
          M.integral g (n + 1) (α * ComplexCohomology.pullback (M.forget h) γ) :=
  fun _ hM _ _ h _ _ => Supplements.forgetPush_eq_iff hM h

/-- **The push-forward integrates over the curves**: `ψ_{n+1}` has the integral `2g - 2 + n` over
each, and a class pulled back from `M̄_{g,n}` the integral `0`. -/
theorem forgetPush_psiClass : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∀ (g n : ℕ) (h : 2 < 2 * g + n),
      forgetPush h (M.psiClass (Fin.last n)) = (2 * (g : ℂ) - 2 + n) • 1 ∧
        ∀ β, forgetPush h (ComplexCohomology.pullback (M.forget h) β) = 0 :=
  fun M hM g n h => ⟨(forgetPush_eq_iff M hM g n h _ _).2
    (StableMappingClass.Recon.isPushforward_forget_psiClass hM
      (StableMappingClass.Recon.psiGluingFacts_of_isDeligneMumford hM)
      (StableMappingClass.Recon.forgetFacts_of_isDeligneMumford hM)
      (StableMappingClass.Recon.gluingBaseChange_of_isDeligneMumford hM) h),
    fun β => (forgetPush_eq_iff M hM g n h _ _).2 fun γ => by
      rw [zero_mul, map_zero, ← map_mul, StableMappingClass.Recon.integral_pullback_forget hM h]⟩

/-- **The push-forward is a linear map**, and homogeneity is the equation for its values. -/
theorem isHomogeneous_iff : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V),
    ∃ P : ∀ g n, 2 < 2 * g + n →
        (ComplexCohomology (M.space g (n + 1)) →ₗ[ℂ] ComplexCohomology (M.space g n)),
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) α β, ModuliIntersectionData.IsPushforward (M.forget h)
        (M.integral g (n + 1)) (M.integral g n) α β ↔ P g n h α = β) ∧
      ∀ (μ : Module.End ℂ V) (δ : ℂ) (r : V), F.IsHomogeneous μ δ r ↔
        ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
          ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) +
              P g n h (F.omega g (n + 1) (Fin.snoc v r)) =
            (((g : ℂ) - 1) * δ) • F.omega g n v +
              ∑ i, F.omega g n (Function.update v i (μ (v i))) := by
  intro M V _ _ _ F
  have H := StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford F.isDeligneMumford
  choose P hP using fun g n h => StableMappingClass.Recon.exists_isForgetMap H
    (StableMappingClass.Recon.strataFacts_of_isDeligneMumford
      F.isDeligneMumford).exists_pushforward (g := g) (n := n) h
  have hP' : ∀ (g n : ℕ) (h : 2 < 2 * g + n) α β, IsPushforward (M.forget h)
      (M.integral g (n + 1)) (M.integral g n) α β ↔ P g n h α = β := fun g n h α β =>
    ⟨fun hβ => H.forget_unique h (hP g n h α) hβ, fun hβ => hβ ▸ hP g n h α⟩
  have e : ∀ g n h α, forgetPush h α = P g n h α := fun g n h α =>
    (forgetPush_eq_iff M F.isDeligneMumford g n h α _).2 (hP g n h α)
  exact ⟨P, hP', fun μ δ r => by simp only [IsHomogeneous, e]⟩

/-- **The law at the base point is the law of the source's family.**  Wherever the family
`_uΩ(v) = ∑_m (-1)^m / m! π_*Ω(v, u, …, u)` converges to a theory `F'`, this is homogeneous for the
same `μ` and `δ` and for the vector `-ξ(u) = r - u + μ u`, where `ξ` is the Euler field. -/
theorem isHomogeneous_iff_family : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r ↔ ∀ (u : V) (F' : UnitalCohFT M V),
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V) (γ : ComplexCohomology (M.space g n)),
        HasSum (fun m : ℕ => (-1) ^ m / m.factorial * M.integral g (n + m)
          (F.omega g (n + m) (Fin.append v fun _ => u) *
            ComplexCohomology.pullback (M.forgetMany h m) γ))
          (M.integral g n (F'.omega g n v * γ))) →
      F'.IsHomogeneous μ δ (r - u + μ u) := by
  intro M V _ _ _ F μ δ r
  exact F.isHomogeneous_iff_family μ δ r

/-- On eigenvectors the operator gives the sum of the eigenvalues. -/
theorem isHomogeneous_eigenvector : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ)
    (r : V), F.IsHomogeneous μ δ r → ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V)
      (q : Fin n → ℂ), (∀ i, μ (v i) = q i • v i) → ∀ β,
      ModuliIntersectionData.IsPushforward (M.forget h) (M.integral g (n + 1))
        (M.integral g n) (F.omega g (n + 1) (Fin.snoc v r)) β →
      ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) + β =
        (((g : ℂ) - 1) * δ + ∑ i, q i) • F.omega g n v := by
  intro M V _ _ _ F μ δ r hF g n h v q hv β hβ
  rw [FurtherTheory.CohFT.homogeneity_apply hF h v hβ, add_smul, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hv, MultilinearMap.map_update_smul, Function.update_eq_self]

/-- **The unit has weight zero**: `μ(1) = 0`, that is `(μ - δ/2)(1) = -(δ/2)1` for the skew
operator `μ - δ/2`. -/
theorem isHomogeneous_unit : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r → μ F.unit = 0 ∧ (μ - (δ / 2) • 1) F.unit = -(δ / 2) • F.unit := by
  intro M V _ _ _ F μ δ r hF
  have h := FurtherTheory.CohFT.operator_unit_eq_zero F.isDeligneMumford hF
  exact ⟨h, by simp [h]⟩

/-- **The pairing and the trace have weight `-δ`**, so `μ - δ/2` is skew. -/
theorem isHomogeneous_pairing : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r → ∀ u w, F.pairing (μ u) w + F.pairing u (μ w) = δ * F.pairing u w ∧
      F.pairing F.unit (μ w) = δ * F.pairing F.unit w := by
  intro M V _ _ _ F μ δ r hF u w
  refine ⟨FurtherTheory.CohFT.pairing_operator_add F.isDeligneMumford hF u w, ?_⟩
  have h := FurtherTheory.CohFT.pairing_operator_add F.isDeligneMumford hF F.unit w
  rwa [FurtherTheory.CohFT.operator_unit_eq_zero F.isDeligneMumford hF, map_zero,
    LinearMap.zero_apply, zero_add] at h

/-- **The product has weight zero**, less its derivative along the Euler field, which is the
push-forward of the four-point class with `r` inserted and so vanishes for `r = 0`. -/
theorem isHomogeneous_product : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r → ∀ u w,
      (∀ x β, ModuliIntersectionData.IsPushforward (M.forget (by norm_num : 2 < 2 * 0 + 3))
          (M.integral 0 4) (M.integral 0 3) (F.omega 0 4 ![u, w, x, r]) β →
        β = F.pairing (F.mul (μ u) w + F.mul u (μ w) - μ (F.mul u w)) x • 1) ∧
      (r = 0 → μ (F.mul u w) = F.mul (μ u) w + F.mul u (μ w)) := by
  intro M V _ _ _ F μ δ r hF u w
  refine ⟨fun x β hβ =>
    FurtherTheory.CohFT.pairing_mul_defect F.isDeligneMumford hF u w x hβ, ?_⟩
  rintro rfl
  exact FurtherTheory.CohFT.apply_mul F.isDeligneMumford (c := 0) (by rwa [zero_smul]) u w

/-- **The projectors have weight zero**, less their derivative along the Euler field.  If `D` is the
derivative of the product `P · P`, that of a projector `P` is `(1 - 2P) · D`. -/
theorem isHomogeneous_projector : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r → ∀ P, F.mul P P = P → (r = 0 → μ P = 0) ∧
      ∃ D, (∀ x β, ModuliIntersectionData.IsPushforward (M.forget (by norm_num : 2 < 2 * 0 + 3))
          (M.integral 0 4) (M.integral 0 3) (F.omega 0 4 ![P, P, x, r]) β →
        β = F.pairing D x • 1) ∧ μ P = -F.mul (F.unit - (2 : ℂ) • P) D := by
  intro M V _ _ _ F μ δ r hF P hP
  have hM := F.isDeligneMumford
  let T := FurtherTheory.CohFT.mulRight F P
  have hc : ∀ u, F.mul P u = T u := fun u => FurtherTheory.CohFT.mul_comm' hM F P u
  have hT : ∀ u, T (T u) = T u := fun u => by
    rw [← hc, ← hc, ← FurtherTheory.CohFT.mul_assoc hM, hP]
  refine ⟨fun hr => ?_, T (μ P) + T (μ P) - μ P, fun x β hβ => ?_, ?_⟩
  · have h1 := (isHomogeneous_product M V F μ δ r hF P P).2 hr
    rw [hP, hc, show F.mul (μ P) P = T (μ P) from rfl] at h1
    have h2 := congrArg T h1
    rw [map_add, hT] at h2
    rw [h1, left_eq_add.1 h2, add_zero]
  · rw [(isHomogeneous_product M V F μ δ r hF P P).1 x β hβ, hP, hc]
    rfl
  · generalize hD : T (μ P) + T (μ P) - μ P = D
    have h1 : T D = T (μ P) := by rw [← hD, map_sub, map_add, hT, add_sub_cancel_right]
    rw [← FurtherTheory.CohFT.mulRight_apply, map_sub, map_smul,
      FurtherTheory.CohFT.mulRight_apply, FurtherTheory.CohFT.mulRight_apply, hc, h1,
      FurtherTheory.CohFT.mul_comm' hM F F.unit, FurtherTheory.CohFT.mul_unit hM, two_smul, ← hD]
    abel

/-- **The dimension formula**: on vectors of weights `q_i` the numbers `∫ Ω_{g,n}(v)` of a theory
are zero unless `q_1 + … + q_n = (1 - g)δ + 3g - 3 + n`, where the Euler field's value is zero, and
in general the difference of both sides is their derivative along the Euler field. -/
theorem isHomogeneous_integral : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
    F.IsHomogeneous μ δ r → ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (v : Fin n → V) (q : Fin n → ℂ),
      (∀ i, μ (v i) = q i • v i) → M.integral g (n + 1) (F.omega g (n + 1) (Fin.snoc v r)) =
        (∑ i, q i - ((1 - g) * δ + 3 * g - 3 + n)) * M.integral g n (F.omega g n v) := by
  intro M V _ _ _ F μ δ r hF g n h v q hv
  have h0 := (forgetPush_eq_iff M F.isDeligneMumford g n h (F.omega g (n + 1) (Fin.snoc v r)) _).1
    rfl 1
  have h1 := congrArg (M.integral g n) (hF g n h v)
  have h2 : ∑ i, F.omega g n (Function.update v i (μ (v i))) = (∑ i, q i) • F.omega g n v := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hv, MultilinearMap.map_update_smul, Function.update_eq_self]
  rw [map_one, mul_one, mul_one] at h0
  rw [map_add, map_add, integral_halfDegree F.isDeligneMumford h, h0, h2, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at h1
  linear_combination h1

/-- **The Euler class has weight `δ`** where the Euler field's value is zero. -/
theorem isHomogeneous_eulerClass : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ),
    F.IsHomogeneous μ δ 0 → ∀ (m : ℕ) (b : Module.Basis (Fin m) ℂ V),
      μ (∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i)) =
        δ • ∑ i, F.mul (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i) := by
  intro M V _ _ _ F μ δ hF m b
  exact FurtherTheory.CohFT.apply_eulerClass F.isDeligneMumford (c := 0) (by rwa [zero_smul]) b

/-- **The first step of the recursion of the Euler field**: where a semisimple homogeneous theory
is `R(Tω)`, one has `μ(1) = 0` and `μ - δ/2 = [R₁, (r·)]`. -/
theorem isHomogeneous_recursion_zero : ∀ (M : ModuliIntersectionData.{1}) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
    (μ : Module.End ℂ V) (δ : ℂ) (r : V), F.IsSemisimple → F.IsHomogeneous μ δ r →
    ∀ (R : RMatrix F.pairing) (Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)),
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ →
      M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) →
      μ F.unit = 0 ∧ ∀ x : V, μ x - (δ / 2) • x =
        PowerSeries.coeff 1 R.series (F.mul r x) -
          F.mul r (PowerSeries.coeff 1 R.series x) := by
  intro M V _ _ _ F μ δ r hs hF R Θ hΘ hΩ
  have hM := F.isDeligneMumford
  have hp := (StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford
    hM).pathConnectedSpace_zero_three
  obtain ⟨f⟩ := StableMappingClass.Moduli.exists_frame hp hs
  exact ⟨FurtherTheory.CohFT.operator_unit_eq_zero hM hF,
    FurtherTheory.CohFT.mu_eq_commutator hΘ hΩ hM f hF⟩

/-- **The recursion at a multiple of the unit**: a semisimple theory is then homogeneous exactly
when it is topological with `μ = 0` and `δ = 0`. -/
theorem isHomogeneous_smul_unit : ∀ (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (F : UnitalCohFT M V)
    (μ : Module.End ℂ V) (δ c : ℂ), F.IsSemisimple →
    (F.IsHomogeneous μ δ (c • F.unit) ↔
      μ = 0 ∧ δ = 0 ∧ ∀ g n, 2 < 2 * g + n → F.omega g n = F.degreeZero.omega g n) := by
  intro M V _ _ _ _ F μ δ c hs
  exact FurtherTheory.CohFT.isHomogeneous_smul_unit_iff F.isDeligneMumford hs c

/-- **The theory of the Hodge class is homogeneous for no operator, no weight and no vector.** -/
theorem exists_forall_not_isHomogeneous : ∀ (M : ModuliIntersectionData.{1}),
    M.IsDeligneMumford → ∃ F : UnitalCohFT M ℂ, ∀ μ δ r, ¬ F.IsHomogeneous μ δ r := by
  intro M hM
  let F := FurtherTheory.hodgeTheory hM 1
  refine ⟨F, fun μ δ r hF => ?_⟩
  have hr : r = r • F.unit := (mul_one r).symm
  rw [hr, isHomogeneous_smul_unit M ℂ F μ δ r (isSemisimple_of_rank_one M ℂ F (by simp))] at hF
  exact FurtherTheory.degreeZero_hodgeTheory_ne hM one_ne_zero (hF.2.2 1 1 (by norm_num)).symm

section

variable {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- The handle element has the weight of the pairing. -/
theorem operator_handle (ε : A →ₗ[ℂ] ℂ) (hε : (traceForm ε).Nondegenerate) {μ : Module.End ℂ A}
    {δ : ℂ} (hl : ∀ x y, μ (x * y) = μ x * y + x * μ y) (hε' : ∀ x, ε (μ x) = δ * ε x) :
    μ (handle ε hε) = δ • handle ε hε := by
  let b := Module.finBasis ℂ A
  let d := (traceForm ε).dualBasis hε b
  have hd : ∀ x i, b.repr x i = traceForm ε (d i) x := fun x i => by
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, d, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : ∀ x, x = ∑ j, traceForm ε (d j) x • b j := fun x => by
    conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun j _ => by rw [hd]
  have e2 : ∀ x, x = ∑ j, traceForm ε x (b j) • d j := fun x => by
    conv_lhs => rw [← d.sum_repr x]
    exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.BilinForm.dualBasis_repr_apply]
  calc μ (handle ε hε) = ∑ i, (μ (b i) * d i + b i * μ (d i)) := by
        rw [handle_eq_sum ε hε b, map_sum]; exact Finset.sum_congr rfl fun i _ => hl _ _
    _ = ∑ i, ∑ j, traceForm ε (d j) (μ (b i)) • (b j * d i) +
          ∑ i, ∑ j, traceForm ε (μ (d j)) (b i) • (b j * d i) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [e1 (μ (b i)), Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [e2 (μ (d i)), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
    _ = ∑ i, ∑ j, (if i = j then δ else 0) • (b j * d i) := by
        simp only [← Finset.sum_add_distrib, ← add_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
        rw [traceForm_apply, traceForm_apply, ← map_add,
          show d j * μ (b i) + μ (d j) * b i = μ (d j * b i) by rw [hl, add_comm], hε',
          ← traceForm_apply ε (d j) (b i), LinearMap.BilinForm.apply_dualBasis_left]
        split_ifs <;> simp
    _ = δ • handle ε hε := by
        simp [ite_smul, handle_eq_sum ε hε b, Finset.smul_sum, d]

/-- **Homogeneity with trivial `R`-matrix.**  The topological theory of a Frobenius algebra is
homogeneous exactly for the derivations of the product under which the trace has weight `δ` in this
sign, and then for every vector: a constant class pushes forward to zero. -/
theorem isHomogeneous_tqft_iff {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (ε : A →ₗ[ℂ] ℂ) (hε : (traceForm ε).Nondegenerate) (μ : Module.End ℂ A) (δ : ℂ) (r : A) :
    (tqft hM ε hε).IsHomogeneous μ δ r ↔
      (∀ x y, μ (x * y) = μ x * y + x * μ y) ∧ ∀ x, ε (μ x) = δ * ε x := by
  have hβ : ∀ g n (h : 2 < 2 * g + n) (v : Fin n → A), IsPushforward (M.forget h)
      (M.integral g (n + 1)) (M.integral g n) ((tqft hM ε hε).omega g (n + 1) (Fin.snoc v r))
      0 := fun g n h v γ => by
    rw [omega_tqft hM ε hε (by omega), smul_mul_assoc, one_mul, map_smul,
      StableMappingClass.Recon.integral_pullback_forget hM h, smul_zero, zero_mul, map_zero]
  constructor
  · intro hF
    have hp : ∀ x y, ε (μ x * y) + ε (x * μ y) = δ * ε (x * y) :=
      fun x y => FurtherTheory.CohFT.pairing_operator_add hM hF x y
    have hu : μ 1 = 0 := FurtherTheory.CohFT.operator_unit_eq_zero hM hF
    refine ⟨fun x y => ?_, fun x => by simpa [hu] using hp x 1⟩
    refine sub_eq_zero.1 (hε.1 _ fun z => ?_)
    obtain ⟨pt⟩ := StableMappingClass.Recon.nonempty_space_zero_three hM
    have he := FurtherTheory.CohFT.homogeneity_apply hF (g := 0) (by norm_num) ![x, y, z]
      (hβ _ _ _ _)
    have h1 := congrArg (ComplexCohomology.valueAt pt) he
    rw [omega_tqft hM ε hε (by norm_num), FurtherTheory.CohFT.halfDegree_smul_one,
      Fin.sum_univ_three] at h1
    simp [omega_tqft hM ε hε (show 2 < 2 * 0 + 3 by norm_num), valueAt_one,
      Fin.prod_univ_three] at h1
    have h2 := hp (x * y) z
    rw [traceForm_apply, sub_mul, add_mul, map_sub, map_add]
    linear_combination h2 + h1
  · rintro ⟨hl, hε'⟩
    intro g n h v
    rw [(forgetPush_eq_iff M hM g n h _ _).2 (hβ g n h v)]
    simp only [omega_tqft hM ε hε h, FurtherTheory.CohFT.halfDegree_smul_one, smul_smul,
      ← Finset.sum_smul, ← add_smul, zero_add]
    refine (smul_eq_zero.2 (Or.inl ?_)).symm
    rw [← map_sum, ← Finset.mul_sum, ← FurtherTheory.CohFT.leibniz_prod hl]
    have h3 := hε' (handle ε hε ^ g * ∏ i, v i)
    rw [hl, FurtherTheory.CohFT.leibniz_pow hl (operator_handle ε hε hl hε'), smul_mul_assoc,
      map_add, map_smul, smul_eq_mul] at h3
    linear_combination h3

end

/-- Half the degree on the cohomology of the projective line: `0` on `1` and `1` on `ε`. -/
def degreeOperator : Module.End ℂ (DualNumber ℂ) := dualTrace.smulRight DualNumber.eps

/-- The operator of the dual numbers obeys the rule of Leibniz. -/
theorem degreeOperator_mul (x y : DualNumber ℂ) :
    degreeOperator (x * y) = degreeOperator x * y + x * degreeOperator y := by
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [degreeOperator, LinearMap.smulRight_apply, dualTrace_apply, TrivSqZeroExt.snd_mul]
  ring

/-- The theory of the cohomology of the projective line has weight `1 = dim ℙ¹` for half the degree,
whatever the vector; it has no other weight, and not weight `1` for the negative of half the
degree. -/
theorem exists_weight_one : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∃ (F : UnitalCohFT M (DualNumber ℂ)) (μ : Module.End ℂ (DualNumber ℂ)),
      ∀ (r : DualNumber ℂ), (∀ δ, F.IsHomogeneous μ δ r ↔ δ = 1) ∧
        ¬ F.IsHomogeneous (-μ) 1 r := by
  intro M hM
  refine ⟨tqft hM dualTrace dualTrace_nondegenerate, degreeOperator, fun r => ⟨fun δ => ?_, ?_⟩⟩
  · rw [isHomogeneous_tqft_iff hM]
    refine ⟨fun h => ?_, fun h => ⟨degreeOperator_mul, fun x => ?_⟩⟩
    · simpa [degreeOperator, dualTrace_apply, eq_comm] using h.2 DualNumber.eps
    · subst h; simp [degreeOperator, dualTrace_apply]
  · rw [isHomogeneous_tqft_iff hM]
    intro h
    have := h.2 DualNumber.eps
    simp [degreeOperator, dualTrace_apply] at this
    norm_num at this

/-- **The constant maps to the projective line** give a homogeneous theory with a class of positive
degree.  The unit has weight `0` and the point `1`; three marked points on a sphere count one map,
and the maps from elliptic curves to a given point have the virtual number `-1/24`. -/
theorem exists_isHomogeneous_projectiveLine : ∃ (M : ModuliIntersectionData.{1}) (V : Type)
    (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (F : UnitalCohFT M V)
    (μ : Module.End ℂ V) (x : V), F.IsHomogeneous μ 1 0 ∧ μ F.unit = 0 ∧ μ x = x ∧
      M.integral 0 3 (F.omega 0 3 ![F.unit, F.unit, x]) = 1 ∧
      M.integral 1 1 (F.omega 1 1 ![x]) = -1 / 24 := by
  have hM := FurtherTheory.DeligneMumford.isDeligneMumford_data
  let F := FurtherTheory.CohFT.constantMapTheory hM GromovWitten.isHodgeFamily_hodgeClass
    (traceForm_apply dualTrace) dualTrace_nondegenerate (handle_eq_sum _ _) (-1)
  have ht : ∀ x, dualTrace (degreeOperator x) = dualTrace x := fun x => by
    simp [degreeOperator, dualTrace_apply]
  have hχ := (operator_handle dualTrace dualTrace_nondegenerate (δ := 1) degreeOperator_mul
    fun x => by rw [ht, one_mul]).trans (one_smul ℂ _)
  have hF : ∀ {g n : ℕ} (_ : 2 < 2 * g + n) (v : Fin n → DualNumber ℂ), _ :=
    FurtherTheory.CohFT.omega_constantMapTheory hM GromovWitten.isHodgeFamily_hodgeClass
      (traceForm_apply dualTrace) dualTrace_nondegenerate (handle_eq_sum _ _) (-1)
  refine ⟨_, DualNumber ℂ, inferInstance, inferInstance, inferInstance, F, degreeOperator,
    DualNumber.eps, FurtherTheory.CohFT.isHomogeneous_constantMapTheory _ _ _ _ _ _
      degreeOperator_mul ht hχ 0, ?_, ?_, ?_, ?_⟩
  · simp [F, FurtherTheory.CohFT.constantMapTheory, degreeOperator, dualTrace_apply]
  · simp [degreeOperator, dualTrace_apply]
  · have h1 := (StableMappingClass.Moduli.integralFacts_of_isDeligneMumford hM).integral_one
    rw [hF (by norm_num)]
    simp [Fin.prod_univ_three, F, FurtherTheory.CohFT.constantMapTheory, dualTrace_apply,
      GromovWitten.isHodgeFamily_hodgeClass.zero 0 3 (by norm_num), h1]
  · have h1 := GromovWitten.integral_lambda_one_one hM GromovWitten.isHodgeFamily_hodgeClass
      GromovWitten.satisfiesElsv_hodgeClass
    have h0 : TrivSqZeroExt.fst (handle dualTrace dualTrace_nondegenerate) = 0 := by
      rw [← hχ]
      simp [degreeOperator]
    rw [hF (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, dualTrace_apply]
    norm_num

/-- **An Euler field whose value matters.**  On the cohomology of projective three-space there is a
theory of weight `-1` for the hyperplane class `x` as value and an operator with `μ x = 0`, so that
`Ω_{0,3}(x, x, x)` is the push-forward of `Ω_{0,4}(x, x, x, x)`; both have the integral `1`. -/
theorem exists_isHomogeneous_threeSpace : ∃ (M : ModuliIntersectionData.{1}) (V : Type)
    (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (F : UnitalCohFT M V)
    (μ : Module.End ℂ V) (x : V), F.IsHomogeneous μ (-1) x ∧ μ x = 0 ∧
      M.integral 0 3 (F.omega 0 3 fun _ => x) = 1 ∧
      M.integral 0 4 (F.omega 0 4 fun _ => x) = 1 := by
  have hM := FurtherTheory.DeligneMumford.isDeligneMumford_data
  have hε := traceForm_integral_nondegenerate 3 0
  obtain ⟨F, μ, h⟩ := FurtherTheory.CohFT.exists_isHomogeneous_root hM (F := tqft hM _ hε)
    (traceForm_apply _) rfl (omega_tqft hM _ hε) (Module.finBasis ℂ _) rfl
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, F, μ, _, h⟩

/-- **The theory of `ℂ × ℂ`** is homogeneous only for the zero operator and the weight `0`. -/
theorem exists_isHomogeneous_pair_iff : ∀ (M : ModuliIntersectionData.{1}), M.IsDeligneMumford →
    ∃ F : UnitalCohFT M (ℂ × ℂ), ∀ (μ : Module.End ℂ (ℂ × ℂ)) (δ : ℂ) (r : ℂ × ℂ),
      F.IsHomogeneous μ δ r ↔ μ = 0 ∧ δ = 0 := by
  intro M hM
  refine ⟨tqft hM scaledTrace scaledTrace_nondegenerate, fun μ δ r => ?_⟩
  rw [isHomogeneous_tqft_iff hM]
  refine ⟨fun ⟨hl, hε⟩ => ?_, fun ⟨h1, h2⟩ => by simp [h1, h2]⟩
  have key : ∀ p : ℂ × ℂ, p * p = p → μ p = 0 := fun p hp => by
    have h := hl p p
    rw [hp, mul_comm (μ p) p] at h
    have h2 : p * μ p = 0 := by
      have h' := congrArg (p * ·) h
      simp only [mul_add, ← mul_assoc, hp] at h'
      exact left_eq_add.1 h'
    rw [h2, add_zero] at h
    exact h
  have h1 := key (1, 0) (by simp)
  have h2 := key (0, 1) (by simp)
  have hμ : μ = 0 := LinearMap.ext fun x => by
    rw [show x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) by simp [Prod.smul_mk],
      map_add, map_smul, map_smul, h1, h2]
    simp
  refine ⟨hμ, ?_⟩
  simpa [hμ, scaledTrace, eq_comm] using hε (1, 0)

/-! ### Gradings -/

/-- A grading has at most one operator. -/
theorem isGradingOperator_unique : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (grading : ℂ → Submodule ℂ V) (μ μ' : Module.End ℂ V),
    IsGradingOperator grading μ → IsGradingOperator grading μ' → μ = μ' := by
  intro V _ _ grading μ μ' hμ hμ'
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ q, grading q := hμ.1.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem q x hx => rw [hμ.2 q x hx, hμ'.2 q x hx]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- **A grading has exactly one operator.** -/
theorem existsUnique_isGradingOperator : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (grading : ℂ → Submodule ℂ V), DirectSum.IsInternal grading →
    ∃! μ : Module.End ℂ V, IsGradingOperator grading μ := by
  intro V _ _ grading h
  classical
  let μ : Module.End ℂ V := (DirectSum.toModule ℂ ℂ V fun q => q • (grading q).subtype).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap grading) h).symm.toLinearMap
  have hμ : IsGradingOperator grading μ := ⟨h, fun q v hv => by
    have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap grading) h).symm v =
        DirectSum.lof ℂ ℂ (fun q => grading q) q ⟨v, hv⟩ :=
      (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of grading q ⟨v, hv⟩).symm
    simp [μ, e]⟩
  exact ⟨μ, hμ, fun μ' h' => isGradingOperator_unique V grading μ' μ h' hμ⟩

/-- **The parts of a grading are the eigenspaces of its operator.** -/
theorem isGradingOperator_eigenspace : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (grading : ℂ → Submodule ℂ V) (μ : Module.End ℂ V),
    IsGradingOperator grading μ → ∀ q v, v ∈ grading q ↔ μ v = q • v := by
  intro V _ _ grading μ hμ q v
  refine ⟨hμ.2 q v, fun hv => ?_⟩
  classical
  obtain ⟨x, rfl⟩ := hμ.1.2 v
  have hD : ∀ y : DirectSum ℂ fun q => grading q, μ (DirectSum.coeLinearMap grading y) =
      DirectSum.coeLinearMap grading (DirectSum.toModule ℂ ℂ _ (fun p =>
        p • DirectSum.lof ℂ ℂ (fun q => grading q) p) y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of p a =>
      rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, LinearMap.smul_apply, map_smul,
        DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      exact hμ.2 p a a.2
  change μ (DirectSum.coeLinearMap grading x) = q • DirectSum.coeLinearMap grading x at hv
  rw [hD, ← map_smul] at hv
  have hx := hμ.1.1 hv
  have hp : ∀ p, p • x p = q • x p := fun p => by
    have hDp : ∀ y : DirectSum ℂ fun q => grading q, (DirectSum.toModule ℂ ℂ _ (fun p =>
        p • DirectSum.lof ℂ ℂ (fun q => grading q) p) y) p = p • y p := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb, smul_add]
      | of p' a =>
        rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, LinearMap.smul_apply,
          DirectSum.smul_apply]
        by_cases hpp : p' = p
        · subst hpp; rfl
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpp)]
          simp
    rw [← hDp, hx, DirectSum.smul_apply]
  have hz : ∀ p, p ≠ q → x p = 0 := fun p hpq => by
    refine (smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hpq)
    rw [sub_smul, hp, sub_self]
  suffices e : x = DirectSum.lof ℂ ℂ (fun q => grading q) q (x q) by
    show DirectSum.coeLinearMap grading x ∈ grading q
    rw [e, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    exact (x q).2
  refine DFinsupp.ext fun p => ?_
  rw [DirectSum.lof_eq_of]
  by_cases hpq : p = q
  · subst hpq
    rw [DirectSum.of_eq_same]
  · rw [hz p hpq, DirectSum.of_eq_of_ne _ _ _ hpq]

/-- **Example**: the degrees `0` and `1` of the projective line grade its cohomology. -/
theorem exists_isGradingOperator : ∃ (grading : ℂ → Submodule ℂ (DualNumber ℂ))
    (μ : Module.End ℂ (DualNumber ℂ)) (v : DualNumber ℂ),
    IsGradingOperator grading μ ∧ v ∈ grading 1 ∧ μ v = v ∧ v ≠ 0 := by
  have h2 : ∀ x : DualNumber ℂ, degreeOperator (degreeOperator x) = degreeOperator x := fun x => by
    simp [degreeOperator, dualTrace_apply]
  refine ⟨fun q => Module.End.eigenspace degreeOperator q, degreeOperator, DualNumber.eps,
    ⟨?_, fun q v hv => Module.End.mem_eigenspace_iff.1 hv⟩, ?_, ?_, ?_⟩
  · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨degreeOperator.eigenspaces_iSupIndep, eq_top_iff.2 fun x _ => ?_⟩
    rw [show x = (x - degreeOperator x) + degreeOperator x from (sub_add_cancel _ _).symm]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)
    · rw [Module.End.mem_eigenspace_iff, map_sub, h2, sub_self, zero_smul]
    · rw [Module.End.mem_eigenspace_iff, h2, one_smul]
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    simp [degreeOperator, dualTrace_apply]
  · simp [degreeOperator, dualTrace_apply]
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h

/-- **Non-example**: multiplication by `ε` on the dual numbers is the operator of no grading. -/
theorem not_isGradingOperator_nilpotent : ∀ grading : ℂ → Submodule ℂ (DualNumber ℂ),
    ¬ IsGradingOperator grading (LinearMap.mulLeft ℂ DualNumber.eps) := by
  intro grading h
  have hz : ∀ v, LinearMap.mulLeft ℂ (DualNumber.eps : DualNumber ℂ) v = 0 := fun v => by
    have hv : v ∈ ⨆ q, grading q := h.1.submodule_iSup_eq_top ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem q x hx =>
      have e := h.2 q x hx
      rw [e]
      rw [LinearMap.mulLeft_apply] at e
      have e2 : q • q • x = 0 := by
        rw [← e, ← mul_smul_comm, ← e, ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
      rcases smul_eq_zero.1 e2 with hq | hq
      · rw [hq, zero_smul]
      · exact hq
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  simpa using congrArg TrivSqZeroExt.snd (hz 1)

/-- **Homogeneity for a grading is the equation on vectors of the parts**: it suffices to ask that
`Deg Ω(v) + π_*Ω(v, r) = ((g - 1)δ + q_1 + … + q_n) Ω(v)` for `v_i` in the parts of indices
`q_i`. -/
theorem isHomogeneous_iff_grading : ∀ (M : ModuliIntersectionData.{1}) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : UnitalCohFT M V)
      (grading : ℂ → Submodule ℂ V) (μ : Module.End ℂ V) (δ : ℂ) (r : V),
      IsGradingOperator grading μ →
      (F.IsHomogeneous μ δ r ↔ ∀ (g n : ℕ) (h : 2 < 2 * g + n) (q : Fin n → ℂ) (v : Fin n → V),
        (∀ i, v i ∈ grading (q i)) → ∃ β,
          ModuliIntersectionData.IsPushforward (M.forget h) (M.integral g (n + 1))
            (M.integral g n) (F.omega g (n + 1) (Fin.snoc v r)) β ∧
          ComplexCohomology.halfDegree (M.space g n) (F.omega g n v) + β =
            (((g : ℂ) - 1) * δ + ∑ i, q i) • F.omega g n v) := by
  intro M V _ _ _ F grading μ δ r hg
  have hM := F.isDeligneMumford
  have hsum : ∀ (g n : ℕ) (q : Fin n → ℂ) (v : Fin n → V), (∀ i, v i ∈ grading (q i)) →
      ∑ i, F.omega g n (Function.update v i (μ (v i))) = (∑ i, q i) • F.omega g n v := by
    intro g n q v hv
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg.2 _ _ (hv i), MultilinearMap.map_update_smul, Function.update_eq_self]
  refine ⟨fun hF g n h q v hv => ⟨_, (forgetPush_eq_iff M hM g n h _ _).1 rfl, ?_⟩,
    fun hF g n h v => ?_⟩
  · rw [hF g n h v, hsum g n q v hv, add_smul]
  classical
  have H := StableMappingClass.Recon.intersectionFacts_of_isDeligneMumford hM
  obtain ⟨P, hP⟩ := StableMappingClass.Recon.exists_isForgetMap H
    (StableMappingClass.Recon.strataFacts_of_isDeligneMumford hM).exists_pushforward h
  let b := hg.1.collectedBasis fun q => Module.finBasis ℂ (grading q)
  let L : MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
    (ComplexCohomology.halfDegree (M.space g n)).compMultilinearMap (F.omega g n) +
      P.compMultilinearMap ((LinearMap.applyₗ r).compMultilinearMap (F.omega g (n + 1)).curryRight)
  let Rs : MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
    (((g : ℂ) - 1) * δ) • F.omega g n + ∑ i, (F.omega g n).compLinearMap
      (Function.update (fun _ => LinearMap.id) i μ)
  have hR : ∀ w, Rs w = (((g : ℂ) - 1) * δ) • F.omega g n w +
      ∑ i, F.omega g n (Function.update w i (μ (w i))) := fun w => by
    simp only [Rs, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      MultilinearMap.compLinearMap_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hL : ∀ w, L w = ComplexCohomology.halfDegree (M.space g n) (F.omega g n w) +
      P (F.omega g (n + 1) (Fin.snoc w r)) := fun w => rfl
  have heq : L = Rs := by
    refine Module.Basis.ext_multilinear (fun _ => b) fun c => ?_
    have hv : ∀ i, b (c i) ∈ grading (c i).1 := fun i => hg.1.collectedBasis_mem _ _
    obtain ⟨β, hβ, he⟩ := hF g n h (fun i => (c i).1) (fun i => b (c i)) hv
    rw [hL, hR, H.forget_unique h (hP _) hβ, he, hsum g n (fun i => (c i).1) _ hv, add_smul]
  rw [← hR, ← heq, hL, (forgetPush_eq_iff M hM g n h _ _).2 (hP _)]

end UnitalCohFT.Sanity

namespace Supplements.UnitalCohFT

/-- **The degree enters homogeneity.**  The constant maps to the projective line form a theory of
weight `1 = dim ℙ¹` and of no other weight.  On the curves of genus one the class of the point `x`,
of weight `1`, is `-λ_1`: half its degree makes up for the weight. -/
theorem exists_isHomogeneous_integral_one_one :
    ∃ (M : ModuliIntersectionData.{1}) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : FiniteDimensional ℂ V) (F : UnitalCohFT M V) (μ : Module.End ℂ V) (x : V),
      (∀ μ' δ r, F.IsHomogeneous μ' δ r ↔ μ' = μ ∧ δ = 1) ∧ μ x = x ∧
        M.integral 1 1 (F.omega 1 1 ![x]) = -(1 / 24) := by
  obtain ⟨M, F, μ, x, h⟩ := Supplements.exists_isHomogeneous_integral_one_one
  exact ⟨M, DualNumber ℂ, _, _, _, F, μ, x, h⟩

variable (M : ModuliIntersectionData.{1}) {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (μ : Module.End ℂ V) (δ : ℂ) (r : V)

/-- **Homogeneity is the recursion of the Euler field**: where the classes `κ` and `ψ` are free on
smooth curves of large genus, a semisimple theory `R(Tω)` is homogeneous exactly when `μ(1) = 0` and
`[(r·), R_{k+1}] + (μ - δ/2 + k) R_k = 0` for every `k`. -/
theorem isHomogeneous_iff_recursion (hfree : StableMappingClass.Recon.HasFreeClasses M)
    (hs : F.IsSemisimple) {R : RMatrix F.pairing}
    {Θ : ∀ g n, (Fin n → V) → ComplexCohomology (M.space g n)}
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n))) :
    F.IsHomogeneous μ δ r ↔ μ F.unit = 0 ∧ ∀ (k : ℕ) (x : V),
      F.mul r (PowerSeries.coeff (k + 1) R.series x) -
          PowerSeries.coeff (k + 1) R.series (F.mul r x) +
        (μ (PowerSeries.coeff k R.series x) +
          ((k : ℂ) - δ / 2) • PowerSeries.coeff k R.series x) = 0 :=
  CohFT.isHomogeneous_iff_recursion hΘ hΩ hfree hs

/-- **Projectors have weight zero**: along the Euler field, whose value at the origin is `r`, the
projector `e` has the derivative `-μ(e)`.  This is the solution `x` of `x = 2 e x + C(e, e)`, the
derivative of `e · e = e`, where `C` is the derivative of the product. -/
theorem eq_neg_apply_of_idempotent (hF : F.IsHomogeneous μ δ r) {e : V} (he : F.mul e e = e)
    (x : V) : (∀ y, F.pairing x y = 2 * F.pairing (F.mul e x) y +
      M.integral 0 4 (F.omega 0 4 ![e, e, y, r])) ↔ x = -μ e :=
  CohFT.eq_neg_apply_of_idempotent hF he x

end Supplements.UnitalCohFT

end
