import Canon.DefectTQFT.TrivialRT.PointedData.Sanity
import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.TuraevViro.FMatrix
import Canon.Lemmas.FurtherTheory.DefectTQFT.DatumStates
import Canon.Lemmas.FurtherTheory.DefectTQFT.TYThreeWeights
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.SphericalPoints
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Existence
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.SquareRoots
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical

/-!
# Tests of the orbifold datum of a spherical fusion category

* For all Euler weights of a spherical fusion category there is one and only one datum.  Over an
  algebraically closed field such weights exist if and only if the dimension of the category is not
  zero.
* The vectors of the line label are sums of morphisms `S a ⊗ S c ⟶ S b`.  On pairs of them the two
  points are the maps `α` and `ᾱ`, with the weights of the ball: they bracket a tree anew and divide
  by the dimension of its new inner edge.  Functions on the surfaces act through the sheets.
* The data for all choices of the square roots have the same maps `α` and `ᾱ`.
* In a Tambara–Yamagami category a vector is multiplied by `exp(2πi/3) / (12 √3)` and by
  `exp(-2πi/3) / (12 √3)`, and with the unit object alone the states pair covectors with vectors.
* Rational vector spaces have the datum with all weights one.
* A category of dimension zero has no datum, and neither has a family of simple objects that leaves
  one out or repeats one.  An object that is not simple has no weight.
-/

noncomputable section

namespace DefectTQFT.OrbifoldDatumSanity

open CategoryTheory MonoidalCategory Ribbonisation
open FurtherTheory PointWeights StateValues
open scoped TensorProduct

universe u v₁ u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)}

section Weights

theorem isNonDegenerate [IsAlgClosed k] {ψ : Fin N → kˣ} {φ : kˣ} (h : HasEulerWeights S ψ φ) :
    IsNonDegenerate C :=
  h.isNonDegenerate

/-- The objects of a family with Euler weights are simple, and every simple object is isomorphic to
one and only one of them. -/
theorem isSimpleObject {ψ : Fin N → kˣ} {φ : kˣ} (h : HasEulerWeights S ψ φ) :
    (∀ i, IsSimpleObject k (S i)) ∧ ∀ X : C, IsSimpleObject k X → ∃! i, Nonempty (X ≅ S i) :=
  ⟨fun i => (h.2.2.1 _).2 ⟨i, ⟨Iso.refl _⟩⟩, fun X hX => by
    obtain ⟨i, ⟨e⟩⟩ := (h.2.2.1 X).1 hX
    exact ⟨i, ⟨e⟩, fun j ⟨e'⟩ => h.2.1 _ _ ⟨e'.symm ≪≫ e⟩⟩⟩

/-- Euler weights are square roots of the dimensions of the simple objects and of the inverse of the
dimension of the category. -/
theorem sq_eq {ψ : Fin N → kˣ} {φ : kˣ} (h : HasEulerWeights S ψ φ) :
    (∀ i, (ψ i : k) ^ 2 = PivotalCategoryB.scalarDim k (S i)) ∧
      (φ : k) ^ 2 = (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  obtain ⟨-, -, -, hψ, hφ⟩ := h
  refine ⟨fun i => ?_, eq_inv_of_mul_eq_one_left hφ⟩
  rw [PivotalCategoryB.scalarDim, hψ,
    TensorCat.endScalar_smul_id k (StateSum.isSimpleObject_unit k (C := C)).id_ne_zero]

/-- **The weights exist** if and only if the dimension of the category is not zero. -/
theorem exists_hasEulerWeights_iff [IsAlgClosed k] (hC : TensorCat.IsSphericalFusion k C)
    (hS : ∀ i, IsSimpleObject k (S i)) (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) :
    (∃ (ψ : Fin N → kˣ) (φ : kˣ), HasEulerWeights S ψ φ) ↔
      IsAdditiveSpherical.categoryDim k C ≠ 0 := by
  have hroot (z : k) (hz : z ≠ 0) : ∃ w : kˣ, (w : k) ^ 2 = z := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    exact ⟨Units.mk0 w fun e => hz (by rw [← hw, e, zero_pow two_ne_zero]), hw⟩
  refine ⟨fun ⟨ψ, φ, h⟩ e => zero_ne_one (α := k) ?_, fun h => ?_⟩
  · rw [← h.2.2.2.2, e, mul_zero]
  let _ := PivotalCategoryB.rigidCategory C
  choose ψ hψ using fun i => hroot _ (StateSum.scalarDim_ne_zero_of_isSimpleObject k
    hC.toIsFusion.unit_end (TensorCat.isNonDegenerate_of_isFusion k hC.toIsFusion) (hS i))
  obtain ⟨φ, hφ⟩ := hroot _ (inv_ne_zero h)
  exact ⟨ψ, φ, hC, hne, fun X => ⟨hall X, fun ⟨i, ⟨e⟩⟩ => (hS i).of_iso e.symm⟩, fun i => by
    rw [hψ]
    exact (TensorCat.endScalar_smul_id_eq hC.toIsFusion.unit_end _).symm, by
    rw [hφ, inv_mul_cancel₀ h]⟩

/-- **The weights determine the datum**, since a point defect is determined by its state on one
sphere. -/
theorem eq_of_label_eq {A A' : OrbifoldLabels (trivialRTData k)}
    (h : IsSphericalOrbifoldDatum S hS A) (h' : IsSphericalOrbifoldDatum S hS A')
    (hA : A.label 1 = A'.label 1) : A = A' := by
  obtain ⟨ψ, φ, p, -, rfl, hp⟩ := h
  obtain ⟨ψ', φ', p', -, rfl, hp'⟩ := h'
  obtain ⟨rfl, rfl⟩ := sphericalSurface_inj hA
  obtain rfl : p = p' := funext fun ε => signedPointDefect_eq (hp ε) (hp' ε)
  rfl

/-- **Existence.**  There is one and only one datum for all Euler weights of a spherical fusion
category. -/
theorem existsUnique_datum {ψ : Fin N → kˣ} {φ : kˣ} (h : HasEulerWeights S ψ φ) :
    ∃! A, IsSphericalOrbifoldDatum S hS A ∧
      (A.label 1 : SurfaceLabel k) = sphericalSurface ψ φ := by
  choose x hx using FurtherNotions.OrbifoldDatum.exists_isSphericalPointDefect S hS ψ φ
  have hA : IsSphericalOrbifoldDatum S hS _ := ⟨ψ, φ, fun ε => PointedDataSanity.pointOf ε (x ε), h,
    rfl, fun ε => ⟨(congrArg (IsSphericalPointDefect S hS ψ φ ε)
      (PointedDataSanity.pointOf_same ε (x ε))).mpr (hx ε),
        PointedDataSanity.state_pointOf_neg ε (x ε)⟩⟩
  exact ⟨_, ⟨hA, rfl⟩, fun A h => eq_of_label_eq h.1 hA h.2⟩

/-- **The data exist** if and only if the dimension of the category is not zero. -/
theorem exists_datum_iff [IsAlgClosed k] (hC : TensorCat.IsSphericalFusion k C)
    (hne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) :
    (∃ A, IsSphericalOrbifoldDatum S hS A) ↔ IsAdditiveSpherical.categoryDim k C ≠ 0 :=
  Iff.trans ⟨fun ⟨_, ψ, φ, _, h, _⟩ => ⟨ψ, φ, h⟩, fun ⟨_, _, h⟩ =>
    (existsUnique_datum h).exists.imp fun _ h => h.1⟩ (exists_hasEulerWeights_iff hC hS hne hall)

end Weights

section Maps

variable (k S) in
/-- Pairs of vectors of the line label. -/
abbrev Pairs : Type u :=
  (TriangleColour k S → k) ⊗[k] (TriangleColour k S → k)

variable {A : OrbifoldLabels (trivialRTData k)} (h : IsSphericalOrbifoldDatum S hS A)

include h

/-- **The labels `φ` and `A`.**  Regions carry `φ`, and surfaces the functions on the simple objects
with the insertion `ψ` and the counit that adds the values. -/
theorem exists_surface_eq : ∃ ψ φ, HasEulerWeights S ψ φ ∧
    (A.label 2 : trivialRTLabels k (SignedPointDefect k) 3) = ULift.up φ ∧
    (A.label 1 : SurfaceLabel k) = sphericalSurface ψ φ ∧
    (((((sphericalSurface ψ φ).euler : Subalgebra.center k (sphericalSurface ψ φ).carrier) :
      (sphericalSurface ψ φ).carrier) : Fin N → k) = fun i => (ψ i : k)) ∧
    ∀ f : Fin N → k, (sphericalSurface ψ φ).frobenius.counit f = ∑ i, f i := by
  obtain ⟨ψ, φ, p, hw, rfl, -⟩ := h
  refine ⟨ψ, φ, hw, rfl, rfl, rfl, fun f => ?_⟩
  change (∑ i : Fin N, (LinearMap.proj i : (Fin N → k) →ₗ[k] k)) f = _
  simp [LinearMap.sum_apply]

/-- **The labels `A₀⁺` and `A₀⁻`** are linear maps. -/
theorem existsUnique_isPointMap :
    ∃ ψ φ, HasEulerWeights S ψ φ ∧ ∀ ε, ∃! F, IsPointMap S A ψ φ ε F := by
  obtain ⟨ψ, φ, p, hw, rfl, hp⟩ := id h
  refine ⟨ψ, φ, hw, fun ε => ?_⟩
  obtain ⟨⟨T, hT, hc, hs⟩, -⟩ := hp ε
  obtain ⟨F, hF⟩ := exists_stateValue_eq S hS ψ φ ε
  refine ⟨F, ⟨rfl, (p ε).1 ε, T, hT, ?_, hc, fun μ g v v' w w' => ?_⟩, fun F' hF' => ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or ε <;> rfl
  · obtain ⟨K, hK⟩ := T
    obtain rfl : K = signedSphere S ψ φ ε := hc
    rw [funext (hs μ)]
    exact (stateValue_act rfl μ g v v' w w').trans (hF μ _ _ _ _)
  · obtain ⟨-, μ, hs⟩ := hF'.eq_stateValue h
    exact TensorProduct.ext' fun v v' => eq_of_dualDistrib fun w w' =>
      (hs v v' w w').trans (hF μ v v' w w')

omit h

variable (S hS) in
/-- **Other square roots.**  The data for all choices of the square roots have the same maps `α` and
`ᾱ`: their points differ in the weights of the ball alone, `φ` for each of the four regions and `ψ`
for each of the six surfaces. -/
theorem exists_forall_isPointMap_eq : ∃ α : ℤˣ → Module.End k (Pairs k S),
    ∀ A, IsSphericalOrbifoldDatum S hS A → ∀ (ψ : Fin N → kˣ) (φ : kˣ) F F',
      IsPointMap S A ψ φ 1 F → IsPointMap S A ψ φ (-1) F' →
      let w : Fin N → k := fun i => ψ i
      let U := TensorProduct.map (sheetAct S ψ φ ![w, 1, w]) LinearMap.id
      let V := TensorProduct.map (sheetAct S ψ φ ![w, 1, 1]) (sheetAct S ψ φ ![w, w, w])
      F = (φ : k) ^ 4 • U ∘ₗ α 1 ∘ₗ V ∧ F' = (φ : k) ^ 4 • V ∘ₗ α (-1) ∘ₗ U := by
  obtain ⟨α, hα⟩ := FurtherNotions.OrbifoldDatum.exists_forall_stateValue_eq S hS
  refine ⟨α, fun A h ψ φ F F' hF hF' => ?_⟩
  obtain ⟨-, μ, hs⟩ := hF.eq_stateValue h
  obtain ⟨-, μ', hs'⟩ := hF'.eq_stateValue h
  exact ⟨TensorProduct.ext' fun v v' => eq_of_dualDistrib fun w w' =>
      (hs v v' w w').trans ((hα ψ φ).1 μ v v' w w'),
    TensorProduct.ext' fun v v' => eq_of_dualDistrib fun w w' =>
      (hs' v v' w w').trans ((hα ψ φ).2 μ' v v' w w')⟩

include h

variable [IsAlgClosed k]

/-- **The label `T`.**  Its vectors are the sums of morphisms `S a ⊗ S c ⟶ S b` in one and only one
way, and the functions on the simple objects act through their values at `b`, at `c` and at `a`. -/
theorem exists_line_eq : ∃ ψ φ, (A.label 0 : LineMultimodule k) = sphericalLine S ψ φ ∧
    (∀ v : (sphericalLine S ψ φ).carrier, ∃! u : ∀ a b c : Fin N, S a ⊗ S c ⟶ S b,
      v = ∑ a, ∑ b, ∑ c, homVec (u a b c)) ∧
    ∀ (f : Fin N → k) {a b c : Fin N} (u : S a ⊗ S c ⟶ S b),
      (sphericalLine S ψ φ).act (0 : Fin 3) f (homVec u) = f b • homVec (k := k) u ∧
      (sphericalLine S ψ φ).act (1 : Fin 3) f (homVec u) = f c • homVec (k := k) u ∧
      (sphericalLine S ψ φ).act (2 : Fin 3) f (homVec u) = f a • homVec (k := k) u := by
  obtain ⟨ψ, φ, p, hw, rfl, -⟩ := h
  exact ⟨ψ, φ, rfl, existsUnique_homVec (isNonDegenerate hw), fun f a b c u =>
    ⟨mul_homVec (fun x => f x.2.1) u, mul_homVec (fun x => f x.2.2) u,
      mul_homVec (fun x => f x.1) u⟩⟩

variable {ψ : Fin N → kˣ} {φ : kˣ} {F : Module.End k (Pairs k S)}

/-- **The map `α`.**  If the tree of `l` and `m` is the sum of the trees of `m' i` and `l' i` with
the inner edges `e i`, the positive point makes of `l` and `m` the sum of the tensors of `m' i` and
`l' i`, divided by the dimensions of the edges `e i`, and all this times the weights of the four
regions and of the six surfaces. -/
theorem pos_apply (hF : IsPointMap S A ψ φ 1 F) {a b c d f : Fin N} (l : S d ⊗ S b ⟶ S f)
    (m : S c ⊗ S a ⟶ S b) {ι : Type*} [Fintype ι] (e : ι → Fin N)
    (m' : ∀ i, S d ⊗ S c ⟶ S (e i)) (l' : ∀ i, S (e i) ⊗ S a ⟶ S f)
    (hl : (α_ (S d) (S c) (S a)).hom ≫ S d ◁ m ≫ l = ∑ i, m' i ▷ S a ≫ l' i) :
    F (homVec l ⊗ₜ homVec m) = ∑ i, (φ ^ 4 * (ψ a * ψ b * ψ c * ψ d * ψ f * ψ (e i)) *
      (PivotalCategoryB.scalarDim k (S (e i)))⁻¹ : k) • homVec (m' i) ⊗ₜ homVec (l' i) := by
  obtain ⟨hw, μ, hs⟩ := hF.eq_stateValue h
  refine eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans
    ((stateValue_one_homVec (isNonDegenerate hw) rfl μ l w w' hw.2.1 m e m' l' hl).trans ?_)
  simp only [Finset.mul_sum, map_sum, map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The map `ᾱ`.**  The negative point brackets the trees back. -/
theorem neg_apply (hF : IsPointMap S A ψ φ (-1) F) {a c d e f : Fin N} (l : S e ⊗ S a ⟶ S f)
    (m : S d ⊗ S c ⟶ S e) {ι : Type*} [Fintype ι] (b : ι → Fin N)
    (m' : ∀ i, S c ⊗ S a ⟶ S (b i)) (l' : ∀ i, S d ⊗ S (b i) ⟶ S f)
    (hl : (α_ (S d) (S c) (S a)).inv ≫ m ▷ S a ≫ l = ∑ i, S d ◁ m' i ≫ l' i) :
    F (homVec m ⊗ₜ homVec l) = ∑ i, (φ ^ 4 * (ψ a * ψ c * ψ d * ψ e * ψ f * ψ (b i)) *
      (PivotalCategoryB.scalarDim k (S (b i)))⁻¹ : k) • homVec (l' i) ⊗ₜ homVec (m' i) := by
  obtain ⟨hw, μ, hs⟩ := hF.eq_stateValue h
  refine eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans
    ((stateValue_neg_one_homVec (isNonDegenerate hw) rfl μ l w w' hw.2.1 m b m' l' hl).trans ?_)
  simp only [Finset.mul_sum, map_sum, map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The map `α`** is zero on morphisms without a common edge. -/
theorem pos_apply_eq_zero (hF : IsPointMap S A ψ φ 1 F) {a b b' c d f : Fin N} (hb : b ≠ b')
    (l : S d ⊗ S b ⟶ S f) (m : S c ⊗ S a ⟶ S b') : F (homVec l ⊗ₜ homVec m) = 0 := by
  obtain ⟨hw, μ, hs⟩ := hF.eq_stateValue h
  exact eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans
    ((stateValue_one_eq_zero (isNonDegenerate hw) rfl μ l m w w' hb).trans (map_zero _).symm)

/-- **The map `ᾱ`** is zero on morphisms without a common edge. -/
theorem neg_apply_eq_zero (hF : IsPointMap S A ψ φ (-1) F) {a c d e e' f : Fin N} (he : e ≠ e')
    (l : S e ⊗ S a ⟶ S f) (m : S d ⊗ S c ⟶ S e') : F (homVec m ⊗ₜ homVec l) = 0 := by
  obtain ⟨hw, μ, hs⟩ := hF.eq_stateValue h
  exact eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans
    ((stateValue_neg_one_eq_zero (isNonDegenerate hw) rfl μ l m w w' he).trans (map_zero _).symm)

end Maps

section TambaraYamagami

open TYThree

/-- **Example.**  The Tambara–Yamagami category of the group with three elements has simple objects
of dimensions `1`, `1`, `1` and `√3` and so dimension `6`. -/
theorem hasEulerWeights_tambaraYamagami (ψ : Fin 4 → ℂˣ) (φ : ℂˣ) : HasEulerWeights simple ψ φ ↔
    (∀ i, (ψ i : ℂ) ^ 2 = ![1, 1, 1, ((√3 : ℝ) : ℂ)] i) ∧ (φ : ℂ) ^ 2 = 1 / 6 := by
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun ⟨h, h'⟩ => ⟨inferInstance, fun _ _ => eq_of_iso,
    fun X => ⟨exists_iso_simple X, fun ⟨i, ⟨e⟩⟩ => (isSimpleObject_simple i).of_iso e.symm⟩,
    fun i => by rw [h, dim_simple], by rw [h', categoryDim]; norm_num⟩⟩
  · rw [(sq_eq h).1, scalarDim_simple]
  · rw [(sq_eq h).2, categoryDim, one_div]

/-- **A value.**  On morphisms `l : g ⊗ m ⟶ m` and `m : m ⊗ g ⟶ m` of this category the associator
is `exp(2πi/3)`, and the dimension of the inner edge `m` is `√3`.  The weights of the regions make
`1 / 36` and those of the surfaces `3`.  Functions `g i` on the surfaces that are the sheets `i`
multiply this by their values at the colours of the edges `02`, `01` and `12` of the faces. -/
theorem state_tambaraYamagami {ψ : Fin 4 → ℂˣ} {φ : ℂˣ} (h : HasEulerWeights simple ψ φ)
    (μ : EndFraming (signedSphere simple ψ φ 1)) (l : simple 1 ⊗ simple 3 ⟶ simple 3)
    (m : simple 3 ⊗ simple 1 ⟶ simple 3) (g : Fin 3 → Fin 4 → ℂ)
    (w w' : Module.Dual ℂ (TriangleColour ℂ simple → ℂ)) :
    stateValue simple ψ φ μ (sphericalPointState simple isSimpleObject_simple ψ φ 1 μ) g
      (homVec l) (homVec m) w w' = Complex.exp (2 * Real.pi * Complex.I / 3) / (12 * (√3 : ℝ)) *
        ((g 0 3 * g 1 3 * g 2 1) * (g 0 3 * g 1 1 * g 2 3)) ^ 2 *
          (w (homVec l) * w' (homVec m)) := by
  have ha {a b c : Fin 4} (u : simple a ⊗ simple c ⟶ simple b) :
      sheetAct simple ψ φ g (homVec u) = (g 0 b * g 1 c * g 2 a) • homVec (k := ℂ) u :=
    (funext fun t => ((mul_assoc _ _ _).trans (mul_assoc _ _ _)).symm).trans
      (mul_homVec (fun x => g 0 x.2.1 * g 1 x.2.2 * g 2 x.1) u)
  refine (stateValue_act rfl μ g _ _ w w').trans ?_
  rw [ha, ha, ← homVec_smul, ← homVec_smul]
  refine (stateValue_one_homVec TYThree.isNonDegenerate rfl μ _ _ _ h.2.1 _ (ι := Unit)
    (fun _ => 3) (fun _ => Complex.exp (2 * Real.pi * Complex.I / 3) • (g 0 3 * g 1 3 * g 2 1) • l)
    (fun _ => (g 0 3 * g 1 1 * g 2 3) • m) ?_).trans ?_
  · rw [hom_tree_eq_exp]
    simpa using smul_comm _ _ _
  · simp only [Finset.univ_unique, Finset.sum_singleton, homVec_smul, map_smul, smul_eq_mul,
      LinearMap.comp_apply, ha]
    rw [scalarDim_simple]
    change _ * (_ * ((√3 : ℝ) : ℂ)⁻¹ * _) = _
    linear_combination Complex.exp (2 * Real.pi * Complex.I / 3) * ((√3 : ℝ) : ℂ)⁻¹ *
      ((g 0 3 * g 1 3 * g 2 1) * (g 0 3 * g 1 1 * g 2 3)) ^ 2 * (w (homVec l) * w' (homVec m)) *
        pow_four_mul ((hasEulerWeights_tambaraYamagami ψ φ).1 h).1
          ((hasEulerWeights_tambaraYamagami ψ φ).1 h).2

/-- **A value.**  The state of the negative point has the inverse associator. -/
theorem state_neg_tambaraYamagami {ψ : Fin 4 → ℂˣ} {φ : ℂˣ} (h : HasEulerWeights simple ψ φ)
    (μ : EndFraming (signedSphere simple ψ φ (-1))) (l : simple 1 ⊗ simple 3 ⟶ simple 3)
    (m : simple 3 ⊗ simple 1 ⟶ simple 3) (w w' : Module.Dual ℂ (TriangleColour ℂ simple → ℂ)) :
    stateValue simple ψ φ μ (sphericalPointState simple isSimpleObject_simple ψ φ (-1) μ) 1
      (homVec l) (homVec m) w w' = Complex.exp (-(2 * Real.pi * Complex.I / 3)) /
        (12 * (√3 : ℝ)) * (w (homVec l) * w' (homVec m)) := by
  refine (stateValue_neg_one_homVec TYThree.isNonDegenerate rfl μ m w w' h.2.1 l (ι := Unit)
    (fun _ => 3) (fun _ => m) (fun _ => Complex.exp (-(2 * Real.pi * Complex.I / 3)) • l)
      ?_).trans ?_
  · rw [inv_tree_eq_exp]
    simp
  · simp only [Finset.univ_unique, Finset.sum_singleton, homVec_smul, map_smul, smul_eq_mul]
    rw [scalarDim_simple]
    change _ * (_ * ((√3 : ℝ) : ℂ)⁻¹ * _) = _
    linear_combination Complex.exp (-(2 * Real.pi * Complex.I / 3)) * ((√3 : ℝ) : ℂ)⁻¹ *
      (w (homVec l) * w' (homVec m)) * pow_four_mul
        ((hasEulerWeights_tambaraYamagami ψ φ).1 h).1 ((hasEulerWeights_tambaraYamagami ψ φ).1 h).2

/-- **The maps `α` and `ᾱ`** of the datum of this category. -/
theorem apply_tambaraYamagami {A : OrbifoldLabels (trivialRTData ℂ)}
    (h : IsSphericalOrbifoldDatum simple isSimpleObject_simple A) {ψ : Fin 4 → ℂˣ} {φ : ℂˣ}
    {F F' : Module.End ℂ (Pairs ℂ simple)} (hF : IsPointMap simple A ψ φ 1 F)
    (hF' : IsPointMap simple A ψ φ (-1) F') (l : simple 1 ⊗ simple 3 ⟶ simple 3)
    (m : simple 3 ⊗ simple 1 ⟶ simple 3) :
    F (homVec l ⊗ₜ homVec m) =
      (Complex.exp (2 * Real.pi * Complex.I / 3) / (12 * (√3 : ℝ))) • homVec l ⊗ₜ homVec m ∧
    F' (homVec l ⊗ₜ homVec m) =
      (Complex.exp (-(2 * Real.pi * Complex.I / 3)) / (12 * (√3 : ℝ))) • homVec l ⊗ₜ homVec m := by
  obtain ⟨hw, μ, hs⟩ := hF.eq_stateValue h
  obtain ⟨-, μ', hs'⟩ := hF'.eq_stateValue h
  constructor <;> refine eq_of_dualDistrib fun w w' => ?_
  · rw [hs, state_tambaraYamagami hw]
    simp
  · rw [hs', state_neg_tambaraYamagami hw]
    simp

/-- **A datum.**  This category has a datum with such maps. -/
theorem exists_datum_tambaraYamagami :
    ∃ A, IsSphericalOrbifoldDatum simple isSimpleObject_simple A ∧
      ∃ ψ φ F F', IsPointMap simple A ψ φ 1 F ∧ IsPointMap simple A ψ φ (-1) F' ∧
        ∀ (l : simple 1 ⊗ simple 3 ⟶ simple 3) (m : simple 3 ⊗ simple 1 ⟶ simple 3),
          F (homVec l ⊗ₜ homVec m) = (Complex.exp (2 * Real.pi * Complex.I / 3) /
            (12 * (√3 : ℝ))) • homVec l ⊗ₜ homVec m ∧
          F' (homVec l ⊗ₜ homVec m) = (Complex.exp (-(2 * Real.pi * Complex.I / 3)) /
            (12 * (√3 : ℝ))) • homVec l ⊗ₜ homVec m := by
  obtain ⟨A, h⟩ := (exists_datum_iff (hS := isSimpleObject_simple) inferInstance
    (fun _ _ => eq_of_iso) exists_iso_simple).2 (by rw [categoryDim]; norm_num)
  obtain ⟨ψ, φ, -, hF⟩ := existsUnique_isPointMap h
  choose F hF using fun ε => (hF ε).exists
  exact ⟨A, h, ψ, φ, F 1, F (-1), hF 1, hF (-1), apply_tambaraYamagami h (hF 1) (hF (-1))⟩

end TambaraYamagami

section Degrees

/-- The simple objects of vector spaces graded by `ZMod n`, one for each degree. -/
abbrev degreeS (F : Type) [Field F] {n : ℕ} [NeZero n] (e : Fin n ≃ ZMod n) :
    Fin n → TensorCat.VecG F (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod n)) Fˣ) :=
  fun i => TensorCat.VecG.single F _ (Multiplicative.ofAdd (e i))

theorem degreeS_ne (F : Type) [Field F] {n : ℕ} [NeZero n] (e : Fin n ≃ ZMod n) (i j : Fin n)
    (h : Nonempty (degreeS F e i ≅ degreeS F e j)) : i = j :=
  e.injective (Multiplicative.ofAdd.injective (TensorCat.VecG.single_iso_iff.1 h))

/-- **Example.**  Rational vector spaces graded by the group of four elements: four simple objects
of dimension one, and the weight `1/2` of regions. -/
theorem hasEulerWeights_four : HasEulerWeights (degreeS ℚ (Equiv.refl (ZMod 4))) 1
    (Units.mk0 (1 / 2 : ℚ) (by norm_num)) := by
  refine ⟨⟨⟩, degreeS_ne ℚ _, fun X => ⟨fun hX => ?_, fun ⟨i, ⟨e⟩⟩ =>
    (TensorCat.VecG.isSimpleObject_single _).of_iso e.symm⟩, fun i => ?_, ?_⟩
  · obtain ⟨g, h, -⟩ := TensorCat.VecG.existsUnique_iso_single hX
    exact ⟨Multiplicative.toAdd g, h⟩
  · rw [Pi.one_apply, Units.val_one, one_pow, one_smul, TensorCat.VecG.dim_eq]
    simp
  · rw [TensorCat.VecG.additiveCategoryDim_eq_card]
    norm_num [Nat.card_eq_fintype_card]

/-- **A non-example.**  Over the field with two elements vector spaces graded by the group of two
elements have dimension zero and so no weights. -/
theorem not_hasEulerWeights_two (ψ : Fin 2 → (ZMod 2)ˣ) (φ : (ZMod 2)ˣ) :
    ¬ HasEulerWeights (degreeS (ZMod 2) (Equiv.refl (ZMod 2))) ψ φ := by
  rintro ⟨-, -, -, -, h⟩
  rw [TensorCat.VecG.additiveCategoryDim_eq_card] at h
  simp at h
  exact absurd h.2 (by decide)

/-- **A non-example.**  The unit alone does not represent the simple objects of vector spaces
graded by four elements, though `1/4` is a square. -/
theorem not_hasEulerWeights_missing (ψ : Fin 1 → ℚˣ) (φ : ℚˣ) :
    ¬ HasEulerWeights (fun _ : Fin 1 => 𝟙_ (TensorCat.VecG ℚ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 4)) ℚˣ))) ψ φ := by
  rintro ⟨-, -, hall, -⟩
  obtain ⟨_, ⟨e₀⟩⟩ := (hall (degreeS ℚ (Equiv.refl (ZMod 4)) 0)).1
    (TensorCat.VecG.isSimpleObject_single _)
  obtain ⟨_, ⟨e₁⟩⟩ := (hall (degreeS ℚ (Equiv.refl (ZMod 4)) 1)).1
    (TensorCat.VecG.isSimpleObject_single _)
  exact absurd (degreeS_ne ℚ _ 0 1 ⟨e₀ ≪≫ e₁.symm⟩) (by decide)

end Degrees

section Unit

/-- Rational vector spaces, as those graded by the trivial group. -/
abbrev Vec : Type 1 :=
  TensorCat.VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 1)) ℚˣ)

/-- **Example.**  Rational vector spaces with the root `-1` of one for each weight. -/
theorem hasEulerWeights_vec : HasEulerWeights (fun _ : Fin 1 => 𝟙_ Vec) (-1) (-1 : ℚˣ) := by
  refine ⟨⟨⟩, fun i j _ => Subsingleton.elim i j, fun X => ⟨fun hX => ⟨0, ?_⟩, fun ⟨_, ⟨e⟩⟩ =>
    (StateSum.isSimpleObject_unit ℚ).of_iso e.symm⟩, fun i => ?_, ?_⟩
  · obtain ⟨g, ⟨e⟩, -⟩ := TensorCat.VecG.existsUnique_iso_single hX
    obtain ⟨h, ⟨e'⟩, -⟩ := TensorCat.VecG.existsUnique_iso_single
      (StateSum.isSimpleObject_unit ℚ (C := Vec))
    obtain rfl := Subsingleton.elim g h
    exact ⟨e ≪≫ e'.symm⟩
  · rw [Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one, neg_sq, one_pow, one_smul]
    exact PivotalCategoryB.dim_unit
  · rw [TensorCat.VecG.additiveCategoryDim_eq_card]
    simp

/-- **A value.**  With these weights the four regions and six surfaces make `1`, and the states pair
covectors with vectors. -/
theorem state_vec (ε : ℤˣ)
    (μ : EndFraming (signedSphere (fun _ : Fin 1 => 𝟙_ Vec) (-1) (-1 : ℚˣ) ε))
    (v v' : (TriangleColour ℚ fun _ : Fin 1 => 𝟙_ Vec) → ℚ)
    (w w' : Module.Dual ℚ ((TriangleColour ℚ fun _ : Fin 1 => 𝟙_ Vec) → ℚ)) :
    stateValue (fun _ : Fin 1 => 𝟙_ Vec) (-1) (-1) μ (sphericalPointState (fun _ : Fin 1 => 𝟙_ Vec)
      (fun _ => StateSum.isSimpleObject_unit ℚ) (-1) (-1) ε μ) 1 v v' w w' = w v * w' v' :=
  (stateValue_unit rfl μ v v' w w').trans (by simp; ring)

/-- **A datum.**  Rational vector spaces have the datum with all weights one. -/
theorem exists_datum_vec : ∃ A : OrbifoldLabels (trivialRTData ℚ),
    IsSphericalOrbifoldDatum (fun _ : Fin 1 => 𝟙_ Vec) (fun _ => StateSum.isSimpleObject_unit ℚ) A ∧
      (A.label 1 : SurfaceLabel ℚ) = sphericalSurface (1 : Fin 1 → ℚˣ) 1 ∧
      (∀ T hT μ, ((A.pos : SignedPointDefect ℚ).1 (-1)).state T hT μ = 0) ∧
      ∀ T hT μ, ((A.neg : SignedPointDefect ℚ).1 1).state T hT μ = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hasEulerWeights_vec
  obtain ⟨_, ⟨⟨ψ, φ, p, h, rfl, hp⟩, hA⟩, -⟩ := existsUnique_datum (ψ := 1) (φ := 1)
    (hS := fun _ : Fin 1 => StateSum.isSimpleObject_unit ℚ (C := Vec))
    ⟨h₁, h₂, h₃, fun i => (h₄ i).trans (by simp), by simpa using h₅⟩
  exact ⟨_, ⟨ψ, φ, p, h, rfl, hp⟩, hA, (hp 1).2, (hp (-1)).2⟩

/-- **A non-example.**  The unit taken twice has no weights. -/
theorem not_hasEulerWeights_repeated (ψ : Fin 2 → ℚˣ) (φ : ℚˣ) :
    ¬ HasEulerWeights (fun _ : Fin 2 => 𝟙_ Vec) ψ φ :=
  fun ⟨_, hne, _⟩ => absurd (hne 0 1 ⟨Iso.refl _⟩) (by decide)

/-- A rational vector space of dimension four. -/
abbrev four : Vec :=
  TensorCat.VecG.Obj.of ℚ _ (Fin 4) fun _ => 1

/-- **A non-example.**  A space of dimension four is not simple, so beside the unit it has no weight,
though `4` is a square. -/
theorem not_hasEulerWeights_sum (ψ : Fin 2 → ℚˣ) (φ : ℚˣ) :
    ¬ HasEulerWeights ![𝟙_ Vec, four] ψ φ := by
  rintro ⟨-, -, hall, -⟩
  obtain ⟨g, ⟨e⟩, -⟩ := TensorCat.VecG.existsUnique_iso_single ((hall four).2 ⟨1, ⟨Iso.refl _⟩⟩)
  exact absurd (((TensorCat.VecG.scalarDim_eq four).symm.trans
    (PivotalCategoryB.scalarDim_eq_of_iso ℚ e)).trans (TensorCat.VecG.scalarDim_eq _))
      (show ((Fintype.card (Fin 4) : ℕ) : ℚ) ≠ (Fintype.card PUnit : ℕ) by norm_num)

/-- **Non-examples.**  A category of dimension zero has no datum, and neither has a family of simple
objects that leaves one out or repeats one. -/
theorem not_exists_datum :
    (¬ ∃ A, IsSphericalOrbifoldDatum (degreeS (ZMod 2) (Equiv.refl (ZMod 2)))
      (fun _ => TensorCat.VecG.isSimpleObject_single _) A) ∧
    (¬ ∃ A, IsSphericalOrbifoldDatum (fun _ : Fin 1 => 𝟙_ (TensorCat.VecG ℚ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 4)) ℚˣ)))
        (fun _ => StateSum.isSimpleObject_unit ℚ) A) ∧
    ¬ ∃ A, IsSphericalOrbifoldDatum (fun _ : Fin 2 => 𝟙_ Vec)
      (fun _ => StateSum.isSimpleObject_unit ℚ) A :=
  ⟨fun ⟨_, _, _, _, h, _⟩ => not_hasEulerWeights_two _ _ h,
    fun ⟨_, _, _, _, h, _⟩ => not_hasEulerWeights_missing _ _ h,
    fun ⟨_, _, _, _, h, _⟩ => not_hasEulerWeights_repeated _ _ h⟩

end Unit

end DefectTQFT.OrbifoldDatumSanity

end
