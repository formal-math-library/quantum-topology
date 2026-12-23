/-
Tests for the action of the exterior current algebra of sl₂ on sutured annular Khovanov homology.
-/
import Canon.Khovanov.AnnularAction
import Canon.Khovanov.CurrentAlgebraAction.Sanity
import Canon.Lemmas.FurtherTheory.AnnularCurrent.AddCircle
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Cobordism

/-!
# Tests for the action of `sl₂(∧)` on homology

The action is a representation of `sl₂(∧)`, the one that `Φ` induces, and `h` has the annular
degrees as weights.  One circle around the puncture carries the defining representation, and on a
diagram without crossings the odd part vanishes.  On the closures of `σ₁` and `σ₁⁻¹` it takes a
highest weight vector for `sl₂` to another one.  The maps of births, deaths and saddles commute with
the action.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

namespace AnnularActionSanity

open KhovanovB KhovanovB.CurrentAlgebraActionSanity KhovanovB.AnnularComplexSanity
  KhovanovB.AnnularHomologySanity Diagram Diagram.Example

/-- Property. The class of a cycle goes to the class of its image. -/
theorem annularAction_class (A : AnnularPD) (x : Sl × Sl)
    (z : LinearMap.ker (annularDifferential ℂ A)) :
    annularAction A x (SKh.class ℂ A z) =
      SKh.class ℂ A ⟨currentOperator A x z.1, currentOperator_mem_ker A x z.2⟩ :=
  rfl

/-- Property. `Φ` induces the action: a cycle `u` of `[d, -]` in `sl₂(∧)_dg`, whatever its
coefficients at `d` and `x`, sends the class of a cycle `z` to the class of the cycle `Φ(u) z`. -/
theorem annularAction_chainAction (A : AnnularPD) (u : Dg)
    (hu : slTwoWedgeDg.bracket (dgBasis 6) u = 0) (z : LinearMap.ker (annularDifferential ℂ A)) :
    ∃ h : chainAction A u z.1 ∈ LinearMap.ker (annularDifferential ℂ A),
      annularAction A u.1 (SKh.class ℂ A z) = SKh.class ℂ A ⟨chainAction A u z.1, h⟩ := by
  have hd := currentOperator_homotopic A u hu z.1 z.2
  have hk : LinearMap.range (annularDifferential ℂ A) ≤ LinearMap.ker (annularDifferential ℂ A) :=
    LinearMap.range_le_ker_iff.2 (annularDifferential_comp_self A ℂ)
  refine ⟨by simpa using add_mem (hk hd) (currentOperator_mem_ker A u.1 z.2), ?_⟩
  rw [annularAction_class, eq_comm, class_eq_iff]
  exact hd

/-- Property. A linear map meets the conditions of `IsAnnularAction` exactly if it is the action. -/
theorem isAnnularAction_iff (A : AnnularPD) (o : A.toPD.Orientation)
    (ρ : (Sl × Sl) →ₗ[ℂ] Module.End ℂ (SKh ℂ A)) :
    IsAnnularAction A o ρ ↔ ρ = annularAction A := by
  have h : ∀ ρ, IsAnnularAction A o ρ → ρ = annularAction A := fun ρ hρ => by
    refine LinearMap.ext fun x => LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := class_surjective ℂ A v
    obtain ⟨_, e⟩ := hρ.2 x z
    exact e
  refine ⟨h ρ, ?_⟩
  rintro rfl
  obtain ⟨ρ, hρ⟩ := (annularAction_properties A o).2.2
  exact h ρ hρ ▸ hρ

/-- Property. On every diagram the action is a representation of `sl₂(∧)` on the homology, graded
by the parity of the homological degree. -/
theorem annularAction_isModuleRepresentation (A : AnnularPD) (o : A.toPD.Orientation) :
    slTwoWedge.IsModuleRepresentation (skhParity A o) (annularAction A) :=
  ((isAnnularAction_iff A o _).2 rfl).1

/-- Property. The weight spaces of `h` are the summands of one annular degree. -/
theorem eigenspace_annularAction (A : AnnularPD) (o : A.toPD.Orientation) (k : ℤ) :
    Module.End.eigenspace (annularAction A (slH, 0)) (k : ℂ) = skhWeightPiece ℂ A k :=
  ((annularWeight_properties A o).2.2 _ ((isAnnularAction_iff A o _).2 rfl) slH rfl).1 k

/-! ### Values -/

/-- The element `x` takes the class of the cycle `f` to the class of the cycle `g`. -/
def Takes (A : AnnularPD) (x : Sl × Sl) (f g : EnhancedState A.toPD → ℂ) : Prop :=
  ∃ (hf : f ∈ LinearMap.ker (annularDifferential ℂ A))
    (hg : g ∈ LinearMap.ker (annularDifferential ℂ A)),
    annularAction A x (SKh.class ℂ A ⟨f, hf⟩) = SKh.class ℂ A ⟨g, hg⟩

/-- The chain of the generator over the constant smoothing `a` all of whose circles have the label
`b`, which is `false` for `v₊` and `true` for `v₋`. -/
def gen (A : AnnularPD) (a b : Bool) : EnhancedState A.toPD → ℂ :=
  Pi.single ⟨fun _ => a, fun _ => b⟩ 1

/-- An element takes the class of a cycle to that of its image on the chains. -/
theorem takes_of_eq {A : AnnularPD} {x : Sl × Sl} {f g : EnhancedState A.toPD → ℂ}
    (hf : annularDifferential ℂ A f = 0) (h : currentOperator A x f = g) : Takes A x f g :=
  ⟨hf, h ▸ currentOperator_mem_ker A x hf, (annularAction_class A x ⟨f, hf⟩).trans
    (congrArg _ (Subtype.ext h))⟩

/-- A component of a map of the cube sends the generator `x` to `c y` if its integral matrix
does. -/
theorem kComponent_single_eq {A : AnnularPD} {m Δ : Bool → Bool → Bool → ℤ} {r : ℤ}
    {x : EnhancedState A.toPD} (y : EnhancedState A.toPD) (c : ℤ)
    (h : ∀ z, (if kDegree A z = kDegree A x + r then cubeIncidence m Δ A.toPD x z else 0) =
      if z = y then c else 0) :
    kComponent ℂ m Δ A r (Pi.single x 1) = (c : ℂ) • Pi.single y 1 := by
  funext z
  have hz := congrArg (Int.cast (R := ℂ)) (h z)
  rw [kComponent_single, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, smul_eq_mul, mul_one]
  simpa only [apply_ite (Int.cast (R := ℂ)), Int.cast_zero] using hz

/-- The operator of a matrix with integral entries sends the generator `x` to `c y` if its
integral matrix does. -/
theorem evenOperator_single_eq {A : AnnularPD} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : ∀ p q, M p q = (N p q : ℂ)) {x : EnhancedState A.toPD}
    (y : EnhancedState A.toPD) (c : ℤ) (h : ∀ z, evenMatrix ℤ A N x z = if z = y then c else 0) :
    evenOperator ℂ A M (Pi.single x 1) = (c : ℂ) • Pi.single y 1 := by
  funext z
  rw [evenOperator_single, evenMatrix_cast A M N hN, h z, Pi.smul_apply, Pi.single_apply,
    smul_ite, smul_zero, smul_eq_mul, mul_one, apply_ite (Int.cast (R := ℂ)), Int.cast_zero]

/-- The values of `e` and `f` on classes of generators, read off from integral matrices. -/
theorem takes_even {A : AnnularPD} {x : EnhancedState A.toPD}
    (hx : annularDifferential ℂ A (Pi.single x 1) = 0) (y : EnhancedState A.toPD) (c : ℤ) :
    ((∀ z, evenMatrix ℤ A !![0, 1; 0, 0] x z = if z = y then c else 0) →
        Takes A (slE, 0) (Pi.single x 1) ((c : ℂ) • Pi.single y 1)) ∧
      ((∀ z, evenMatrix ℤ A !![0, 0; 1, 0] x z = if z = y then c else 0) →
        Takes A (slF, 0) (Pi.single x 1) ((c : ℂ) • Pi.single y 1)) := by
  refine ⟨fun h => takes_of_eq hx ?_, fun h => takes_of_eq hx ?_⟩ <;>
    rw [currentOperator_even] <;>
    exact evenOperator_single_eq _
      (fun p q => by fin_cases p <;> fin_cases q <;> simp [slE, slF]) y c h

/-- The values of `v₂` and `v₋₂` on classes of generators, read off from integral matrices. -/
theorem takes_odd {A : AnnularPD} {x : EnhancedState A.toPD}
    (hx : annularDifferential ℂ A (Pi.single x 1) = 0) (y : EnhancedState A.toPD) (c : ℤ) :
    ((∀ z, (if kDegree A z = kDegree A x + 2 then
            cubeIncidence phiMulCoeff phiComulCoeff A.toPD x z else 0) = if z = y then c else 0) →
        Takes A (0, slE) (Pi.single x 1) ((c : ℂ) • Pi.single y 1)) ∧
      ((∀ z, (if kDegree A z = kDegree A x + -2 then
            cubeIncidence mulCoeff comulCoeff A.toPD x z else 0) = if z = y then c else 0) →
        Takes A (0, slF) (Pi.single x 1) ((c : ℂ) • Pi.single y 1)) := by
  refine ⟨fun h => takes_of_eq hx ?_, fun h => takes_of_eq hx ?_⟩
  · rw [(currentOperator_odd A).1]
    exact kComponent_single_eq y c h
  · rw [(currentOperator_odd A).2.1]
    exact kComponent_single_eq y c h

/-- A generator is a cycle if its row in the integral matrix of the differential is zero. -/
theorem annularDifferential_single_eq_zero {A : AnnularPD} {x : EnhancedState A.toPD}
    (h : ∀ z, (if kDegree A z = kDegree A x + 0 then
      cubeIncidence mulCoeff comulCoeff A.toPD x z else 0) = 0) :
    annularDifferential ℂ A (Pi.single x 1) = 0 :=
  (kComponent_single_eq x 0 (by simpa using h)).trans (by simp)

/-- The class of a generator is not zero if its column in the integral matrix of the differential
is zero. -/
theorem class_single_ne_zero {A : AnnularPD} {y : EnhancedState A.toPD}
    (h : ∀ x, (if kDegree A y = kDegree A x + 0 then
      cubeIncidence mulCoeff comulCoeff A.toPD x y else 0) = 0) (hy) :
    SKh.class ℂ A ⟨Pi.single y 1, hy⟩ ≠ 0 := by
  intro h0
  rw [← (SKh.class ℂ A).map_zero, class_eq_iff] at h0
  obtain ⟨v, hv⟩ := h0
  have hv' := congrFun hv y
  rw [pi_eq_sum_univ' v, map_sum, Finset.sum_apply, Finset.sum_eq_zero] at hv'
  · simp at hv'
  · intro x _
    rw [map_smul, Pi.smul_apply, annularDifferential, kComponent_single]
    have hx := h x
    split_ifs at hx ⊢ with hk
    · rw [hx, Int.cast_zero, smul_zero]
    · rw [smul_zero]

/-- Example. On one circle around the puncture the even part acts by the defining representation:
`e v₋ = v₊`, `e v₊ = 0`, `f v₊ = v₋` and `f v₋ = 0`, where `v₊` and `v₋` are not zero. -/
theorem annularAction_core :
    Takes core (slE, 0) (gen core true true) (gen core true false) ∧
      Takes core (slE, 0) (gen core true false) 0 ∧
      Takes core (slF, 0) (gen core true false) (gen core true true) ∧
      Takes core (slF, 0) (gen core true true) 0 ∧
      ∀ b h, SKh.class ℂ core ⟨gen core true b, h⟩ ≠ 0 := by
  have hd : ∀ f, annularDifferential ℂ core f = 0 := by simp [annularDifferential_core]
  refine ⟨?_, ?_, ?_, ?_, fun b => class_single_ne_zero ?_⟩
  · simpa [gen] using (takes_even (hd _) _ 1).1 (by decide +kernel)
  · simpa [gen] using (takes_even (hd _) (coreGen true false) 0).1 (by decide +kernel)
  · simpa [gen] using (takes_even (hd _) _ 1).2 (by decide +kernel)
  · simpa [gen] using (takes_even (hd _) (coreGen true true) 0).2 (by decide +kernel)
  · revert b
    decide +kernel

/-- Property. On a diagram without crossings, such as that of the closure of a trivial braid, the
odd part acts by zero. -/
theorem annularAction_crossingless (A : AnnularPD) (hA : A.toPD.numCrossings = 0) (b : Sl) :
    annularAction A (0, b) = 0 := by
  have h0 : ∀ m Δ r, kComponent ℂ m Δ A r = 0 := fun m Δ r => by
    have : IsEmpty A.toPD.Crossing := by
      rw [PD.Crossing, hA]
      infer_instance
    refine LinearMap.ext fun v => funext fun y => ?_
    simp [kComponent, Matrix.vecMul, dotProduct, cubeIncidence]
  refine LinearMap.ext fun v => ?_
  obtain ⟨z, rfl⟩ := class_surjective ℂ A v
  rw [annularAction_class, LinearMap.zero_apply, ← (SKh.class ℂ A).map_zero]
  refine congrArg _ (Subtype.ext ?_)
  simp [currentOperator, raiseOperator, lowerOperator, middleOperator, h0]

/-- Example. On the closure of `σ₁` the generator `v₋₂` takes one highest weight vector, the class
of `v₊ ⊗ v̄₊`, to another, that of the trivial circle labelled `v₊`; and `v₂` takes the class of
`v₋ ⊗ v̄₋` to the latter. -/
theorem annularAction_positiveBraid :
    Takes annularBraid (0, slF) (gen _ false false) (gen _ true false) ∧
      Takes annularBraid (0, slE) (gen _ false true) (gen _ true false) ∧
      Takes annularBraid (slE, 0) (gen _ false false) 0 ∧
      Takes annularBraid (slE, 0) (gen _ true false) 0 ∧
      ∀ h, SKh.class ℂ annularBraid ⟨gen _ true false, h⟩ ≠ 0 := by
  have hd : ∀ a b : Bool, (!(a && b)) → annularDifferential ℂ annularBraid (gen _ a b) = 0 :=
    fun a b hab => annularDifferential_single_eq_zero (by revert a b; decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, class_single_ne_zero (by decide +kernel)⟩
  · simpa [gen] using (takes_odd (hd false false rfl) _ 1).2 (by decide +kernel)
  · simpa [gen] using (takes_odd (hd false true rfl) _ 1).1 (by decide +kernel)
  · simpa [gen] using (takes_even (hd false false rfl) (braidGen true []) 0).1 (by decide +kernel)
  · simpa [gen] using (takes_even (hd true false rfl) (braidGen true []) 0).1 (by decide +kernel)

/-- Example. On the closure of `σ₁⁻¹` the generator `v₂` takes one highest weight vector, the class
of the trivial circle labelled `v₋`, to another, that of `v₊ ⊗ v̄₊`; and `v₋₂` takes it to the class
of `v₋ ⊗ v̄₋`. -/
theorem annularAction_negativeBraid :
    Takes annularBraidNegative (0, slE) (gen _ false true) (gen _ true false) ∧
      Takes annularBraidNegative (0, slF) (gen _ false true) (gen _ true true) ∧
      Takes annularBraidNegative (slE, 0) (gen _ false true) 0 ∧
      Takes annularBraidNegative (slE, 0) (gen _ true false) 0 ∧
      ∀ b h, SKh.class ℂ annularBraidNegative ⟨gen _ true b, h⟩ ≠ 0 := by
  have hd : ∀ a b : Bool, a || b → annularDifferential ℂ annularBraidNegative (gen _ a b) = 0 :=
    fun a b hab => annularDifferential_single_eq_zero (by revert a b; decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, fun b => class_single_ne_zero ?_⟩
  · simpa [gen] using (takes_odd (hd false true rfl) _ 1).1 (by decide +kernel)
  · simpa [gen] using (takes_odd (hd false true rfl) _ 1).2 (by decide +kernel)
  · simpa [gen] using (takes_even (hd false true rfl) ⟨fun _ => true, fun _ => true⟩ 0).1
      (by decide +kernel)
  · simpa [gen] using (takes_even (hd true false rfl) ⟨fun _ => true, fun _ => true⟩ 0).1
      (by decide +kernel)
  · revert b
    decide +kernel

/-- Example. On the closure of `σ₁` the element `h ⊗ ω`, which acts by the commutator of `e` and
`∂₋`, takes the class of the invariant vector `v₊ ⊗ v̄₋ - v₋ ⊗ v̄₊` to twice that of the trivial
circle labelled `v₊`, which is not zero. -/
theorem annularAction_middle :
    Takes annularBraid (0, slH)
        (Pi.single (braidGen false [2]) 1 - Pi.single (braidGen false [1]) 1)
        ((2 : ℂ) • gen _ true false) ∧
      ∀ h, SKh.class ℂ annularBraid ⟨gen _ true false, h⟩ ≠ 0 := by
  refine ⟨takes_of_eq braid_cycles.2.2 ?_, class_single_ne_zero (by decide +kernel)⟩
  obtain ⟨l2, l1, h2, h1⟩ := lowerOperator_raising_braid
  have hl : lowerOperator annularBraid (Pi.single (braidGen false []) 1) = gen _ true false :=
    (kComponent_single_eq ⟨fun _ => true, fun _ => false⟩ 1 (by decide +kernel)).trans
      (by simp [gen])
  rw [(currentOperator_odd _).2.2]
  simp only [middleOperator, LinearMap.sub_apply, Module.End.mul_apply, map_sub, l1, l2, h1, h2,
    map_zero, map_neg, hl]
  module

/-- Property. The action is natural. If `m₀` and `m'` are the parts of annular degree `0` and `-2`
of a chain map of the Khovanov complexes, as an annular cobordism gives one, then the map that `m₀`
induces on the homology commutes with `f ⊗ ω`. -/
theorem annularAction_natural {A B : AnnularPD}
    (m₀ m' : (EnhancedState A.toPD → ℂ) →ₗ[ℂ] EnhancedState B.toPD → ℂ)
    (h₀ : annularDifferential ℂ B ∘ₗ m₀ = m₀ ∘ₗ annularDifferential ℂ A)
    (h' : annularDifferential ℂ B ∘ₗ m' + lowerOperator B ∘ₗ m₀ =
      m' ∘ₗ annularDifferential ℂ A + m₀ ∘ₗ lowerOperator A)
    (z : LinearMap.ker (annularDifferential ℂ A)) :
    Takes B (0, slF) (m₀ z.1) (m₀ (currentOperator A (0, slF) z.1)) := by
  have hm : ∀ w ∈ LinearMap.ker (annularDifferential ℂ A),
      m₀ w ∈ LinearMap.ker (annularDifferential ℂ B) := fun w hw => by
    have := LinearMap.congr_fun h₀ w
    simpa [LinearMap.mem_ker.1 hw] using this
  refine ⟨hm _ z.2, hm _ (currentOperator_mem_ker A _ z.2), ?_⟩
  rw [annularAction_class, class_eq_iff]
  have := LinearMap.congr_fun h' z.1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 z.2, map_zero,
    zero_add] at this
  refine ⟨-m' z.1, ?_⟩
  simp only [(currentOperator_odd _).2.1, map_neg, ← this]
  abel

/-- A map of the chains which respects the operators up to boundaries commutes with the action. -/
theorem takes_of_isCurrentMap {A B : AnnularPD}
    {φ : (EnhancedState A.toPD → ℂ) →ₗ[ℂ] EnhancedState B.toPD → ℂ} (hφ : IsCurrentMap A B φ)
    {x : Sl × Sl} {f g : EnhancedState A.toPD → ℂ} : Takes A x f g → Takes B x (φ f) (φ g) := by
  rintro ⟨hf, hg, h⟩
  refine ⟨hφ.mem_ker hf, hφ.mem_ker hg, ?_⟩
  have := hφ.skhMap_annularAction x (SKh.class ℂ A ⟨f, hf⟩)
  rw [h, hφ.skhMap_class, hφ.skhMap_class] at this
  exact this.symm

/-- Property. The birth of a trivial circle gives a map that commutes with the whole action. -/
theorem annularAction_birth (A : AnnularPD) (x : Sl × Sl) {f g : EnhancedState A.toPD → ℂ}
    (h : Takes A x f g) : Takes (addCircle A) x (birthMap ℂ A.toPD f) (birthMap ℂ A.toPD g) :=
  takes_of_isCurrentMap (isCurrentMap_birthMap A) h

/-- Property. The death of a trivial circle gives a map that commutes with the whole action. -/
theorem annularAction_death (A : AnnularPD) (x : Sl × Sl)
    {f g : EnhancedState (addCircle A).toPD → ℂ} (h : Takes (addCircle A) x f g) :
    Takes A x (deathMap ℂ A.toPD f) (deathMap ℂ A.toPD g) :=
  takes_of_isCurrentMap (isCurrentMap_deathMap A) h

/-- Example. Both smoothings of the closure of `σ₁` are annular diagrams, two circles around the
puncture and one trivial circle, so there is a saddle between them. -/
theorem exists_saddle_braid : Nonempty (Smoothing annularBraid (0 : Fin 1) false) ∧
    Nonempty (Smoothing annularBraid (0 : Fin 1) true) :=
  ⟨⟨⟨[Sum.inr ((0 : Fin 2), true), Sum.inr ((1 : Fin 2), true)], by decide +kernel, rfl,
    by decide +kernel⟩⟩, ⟨⟨[Sum.inr ((0 : Fin 1), true), Sum.inr ((0 : Fin 1), false)],
    by decide +kernel, rfl, by decide +kernel⟩⟩⟩

/-- Property. A saddle between the two smoothings of a crossing gives a map that commutes with the
whole action: the part of Khovanov's map which keeps the annular degree. -/
theorem annularAction_saddle {A : AnnularPD} {c : A.toPD.Crossing} (P : Smoothing A c false)
    (Q : Smoothing A c true) (x : Sl × Sl) {f g : EnhancedState P.diagram.toPD → ℂ}
    (h : Takes P.diagram x f g) : Takes Q.diagram x (saddlePart mulCoeff comulCoeff P Q 0 f)
      (saddlePart mulCoeff comulCoeff P Q 0 g) :=
  takes_of_isCurrentMap (isCurrentMap_saddlePart P Q) h

/-- Nonexample. The action is one on the sutured homology alone.  On the closure of `σ₁` the element
`e` takes the class of a chain that is also a cycle of the whole Khovanov differential to the class
of one that is not. -/
theorem annularAction_not_khovanov :
    ∃ z w : EnhancedState annularBraid.toPD → ℂ, Takes annularBraid (slE, 0) z w ∧
      differential ℂ annularBraid.toPD z = 0 ∧ differential ℂ annularBraid.toPD w ≠ 0 := by
  obtain ⟨-, -, h2, h1⟩ := lowerOperator_raising_braid
  have hc : ∀ y, incidence annularBraid.toPD (braidGen false [2]) y =
      incidence annularBraid.toPD (braidGen false [1]) y := by decide +kernel
  have hn : incidence annularBraid.toPD (braidGen false []) (braidGen true []) = 1 := by
    decide +kernel
  refine ⟨_, _, takes_of_eq braid_cycles.2.2 rfl, funext fun y => ?_, fun h => ?_⟩
  · rw [map_sub, Pi.sub_apply, differential_single, differential_single, hc, sub_self,
      Pi.zero_apply]
  · have h' := congrFun h (braidGen true [])
    rw [currentOperator_even, map_sub, show slE.1 = !![0, 1; 0, 0] from rfl, h2, h1, map_sub,
      map_neg, Pi.sub_apply, Pi.neg_apply, differential_single, hn] at h'
    norm_num at h'

/-- Nonexample. The action with its odd part negated is a representation of `sl₂(∧)` as well, and on
the closure of `σ₁` it is another map. -/
theorem annularAction_ne_neg :
    slTwoWedge.IsModuleRepresentation (skhParity annularBraid kinkOrientation)
        ((annularAction annularBraid).comp (LinearMap.id.prodMap (-LinearMap.id))) ∧
      (annularAction annularBraid).comp (LinearMap.id.prodMap (-LinearMap.id)) ≠
        annularAction annularBraid := by
  obtain ⟨h, h'⟩ := not_isAnnularAction_braid_neg _ ((isAnnularAction_iff _ _ _).2 rfl)
  exact ⟨h, fun e => h' ((isAnnularAction_iff _ _ _).2 e)⟩

end AnnularActionSanity

end FurtherTheory.AnnularCurrent

end
