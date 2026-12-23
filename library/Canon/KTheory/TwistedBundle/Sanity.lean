import Canon.KTheory.CliffordTwisting.Sanity
import Canon.KTheory.TwistedBundle
import Canon.KTheory.TwistedBundle.Witnesses.Modules
import Canon.KTheory.TwistedBundle.Witnesses.MoebiusModule
import Canon.KTheory.TwistedBundle.Witnesses.Momenta
import Canon.KTheory.TwistedBundle.Witnesses.Point
import Canon.Lemmas.BandInsulator.PlaneValues
import Canon.Lemmas.FreeFermion.Table
import Canon.Lemmas.KTheory.AlgebraTwist
import Canon.Lemmas.KTheory.ChernLine
import Canon.Lemmas.KTheory.ChiralChain
import Canon.Lemmas.KTheory.DifferenceClass
import Canon.Lemmas.KTheory.GradedKaroubi
import Canon.Lemmas.KTheory.GradedPoint
import Canon.Lemmas.KTheory.KaroubiInverse
import Canon.Lemmas.KTheory.OddAutomorphism
import Canon.Lemmas.KTheory.TwistContinuity
import Canon.Lemmas.KTheory.TwistedGroupAlgebra
import Canon.Lemmas.FurtherNotions.FredholmK.Isomorphism
import Canon.Lemmas.Superalgebra.GradedEnd
import Canon.Lemmas.Superalgebra.GradedSimpleDichotomy
import Canon.Lemmas.Superalgebra.OddCentral
import Canon.Lemmas.Superalgebra.SimpleEnd
import Canon.Topology.VectorBundle.TwistedVectorBundle
import Canon.AltlandZirnbauer.Crystalline
import Canon.KTheory.RealK
import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.KTheory.GradedPointValues
import Canon.Lemmas.Topology.TrivializationOfSections
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Canon.Lemmas.KTheory.AlgebraClasses
import Canon.KTheory.TwistedBundle.Witnesses.MoebiusClass
import Canon.KTheory.TwistedBundle.Witnesses.OddSquare
import Canon.Lemmas.BandInsulator.FreedMooreRestriction

/-!
# Tests for twisted bundles and their K-groups

Real bundles as twisted bundles and back, twisted bundles over a point, and the trace invariant of
the K-group, Whitney sums, a kernel acting by phases, a homotopy that is not constant, and the
K-group of the point with the trivial group, which is `ℤ`, the group of triples over the
momenta of a plane, traces of gradations, quaternionic and projective bundles, Clifford modules,
bundles twisted by algebras, among them twisted group algebras, bundles with an action of the
extended group on the total space, and graded modules over bundles of algebras; pairs of gradations
with one class, the comparison with families of Fredholm operators, and translations of a line.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.TwistedSanity

/-! ### Laws of a twisting -/

section Laws

variable (τ : EquivariantTwist)

theorem lift_section (n : τ.kernel) : τ.extension.ext.rightHom (τ.lift n) = n := τ.rightHom_lift n

theorem kernel_fixes (n : τ.kernel) (x : τ.space) : τ.act n x = x := τ.act_kernel n n.2 x

theorem act_inverse (g : τ.sym) (x : τ.space) : τ.act g⁻¹ (τ.act g x) = x := inv_act_act g x

theorem scalar_one (x : τ.space) : τ.scalar 1 x = 1 := by
  have h := τ.scalar_mul 1 1 x
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem kernel_normal : τ.kernel.Normal := τ.normal

theorem kernel_signs (n : τ.kernel) : τ.antilinearSign n = 1 ∧ τ.paritySign n = 1 :=
  ⟨τ.antilinearSign_kernel n n.2, τ.paritySign_kernel n n.2⟩

theorem lift_conjugate (e : τ.extension.carrier) (n : τ.kernel) :
    ∃ m : τ.kernel, e * τ.lift n * e⁻¹ = τ.lift m ∧
      (m : τ.sym) = τ.extension.ext.rightHom e * n * (τ.extension.ext.rightHom e)⁻¹ :=
  ⟨_, τ.conj_lift e n, rfl⟩

theorem scalar_conjugate (g : τ.sym) (n m : τ.kernel) (hm : (m : τ.sym) = g * n * g⁻¹)
    (x : τ.space) : τ.scalar m (τ.act g x) = signAct (τ.antilinearSign g) (τ.scalar n x) := by
  rw [show m = ⟨g * n * g⁻¹, τ.normal.conj_mem n n.2 g⟩ from Subtype.ext hm]
  exact τ.scalar_conj g n x

end Laws

/-- If the distinguished subgroup has finite index, a finite group acts on the space: the orbits are
finite. -/
theorem finite_orbit : ∀ (τ : EquivariantTwist) [τ.kernel.FiniteIndex] (x : τ.space),
    (Set.range fun g => τ.act g x).Finite := by
  intro τ _ x
  refine (Set.finite_range fun q : τ.sym ⧸ τ.kernel => τ.act q.out x).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul τ.kernel g
  exact ⟨g, by simp only [hn, τ.act_mul, τ.act_kernel n n.2]⟩

/-- Then the circle has no action on the space but the trivial one. -/
theorem circle_fixes : ∀ (τ : EquivariantTwist) [τ.kernel.FiniteIndex] (f : Circle →* τ.sym)
    (z : Circle) (x : τ.space), τ.act (f z) x = x :=
  fun τ _ f z x => τ.act_circle f z x

/-- **The action is continuous in both variables**, for every group topology in which the
distinguished subgroup is closed, if that has finite index. -/
theorem continuous_act : ∀ (τ : EquivariantTwist) [τ.kernel.FiniteIndex] [TopologicalSpace τ.sym]
    [IsTopologicalGroup τ.sym], IsClosed (τ.kernel : Set τ.sym) →
      Continuous fun p : τ.sym × τ.space => τ.act p.1 p.2 :=
  fun τ _ _ _ h => τ.continuous_act_prod h

/-! ### Real bundles -/

theorem toReal_ofReal {X : RealSpace} (ξ : RealBundle X) {x y : X.carrier} (h : y = X.conj x)
    (v : ξ.bundle.E x) : (toReal (ofReal ξ)).conjMap h v = ξ.conjMap h v := by
  exact realExtOp_inr ξ _ v

/-! ### The trace invariant -/

variable {τ : EquivariantTwist}

theorem KaroubiK.traceAt_mk (x : τ.space) (P : GradationTriple τ) :
    KaroubiK.traceAt x (KaroubiK.mk P) =
      LinearMap.trace ℂ _ (P.first.toFun x) - LinearMap.trace ℂ _ (P.second.toFun x) :=
  KaroubiK.liftHom_mk _ _ _ P

theorem KaroubiK.mk_equal (P : GradationTriple τ) (h : P.first = P.second) :
    KaroubiK.mk P = 0 :=
  KaroubiK.mk_of_eq h

theorem KaroubiK.mk_homotopic {P : GradationTriple τ} (h : P.Homotopic) : KaroubiK.mk P = 0 :=
  KaroubiK.mk_eq_zero h

theorem KaroubiK.mk_sum {P Q R : GradationTriple τ} (h : P.IsDirectSum Q R) :
    KaroubiK.mk P = KaroubiK.mk Q + KaroubiK.mk R :=
  KaroubiK.mk_of_isDirectSum h

/-- An element over `g` with `φ g = -1` takes `I` to `-I`, one with `φ g = 1` commutes with it. -/
theorem op_I_smul (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    (τ.antilinearSign (τ.extension.ext.rightHom e) = 1 →
      E.op e h (Complex.I • v) = Complex.I • E.op e h v) ∧
    (τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
      E.op e h (Complex.I • v) = -(Complex.I • E.op e h v)) := by
  constructor <;> intro hφ <;> rw [LinearMap.map_smulₛₗ] <;> simp [hφ, signConj]

/-- An element acts invertibly, the inverse being the action of the inverse element. -/
theorem op_inverse (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (h' : x = τ.act (τ.extension.ext.rightHom e⁻¹) y) (v : E.bundle.E x) :
    E.op e⁻¹ h' (E.op e h v) = v :=
  op_inv_op E e h h' v

theorem gradation_involutive {E : TwistedBundle τ} (η : E.Gradation) (x : τ.space)
    (v : E.bundle.E x) : η.toFun x (η.toFun x v) = v :=
  η.toFun_toFun x v

/-- A gradation commutes with an even element and anticommutes with an odd one. -/
theorem gradation_parity {E : TwistedBundle τ} (η : E.Gradation) (e : τ.extension.carrier)
    {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    (τ.paritySign (τ.extension.ext.rightHom e) = 1 →
      E.op e h (η.toFun x v) = η.toFun y (E.op e h v)) ∧
    (τ.paritySign (τ.extension.ext.rightHom e) = -1 →
      E.op e h (η.toFun x v) = -η.toFun y (E.op e h v)) := by
  constructor <;> intro hc <;> rw [η.op_toFun e h v, hc] <;> simp

/-- A triple with equal gradations is zero in Karoubi's group. -/
theorem karoubi_equal_eq_zero :
    ∀ {τ : EquivariantTwist} (P : GradationTriple τ), P.first = P.second → KaroubiK.mk P = 0 :=
  fun P h => KaroubiK.mk_equal P h

/-- Homotopic gradations have the same trace over each point. -/
theorem homotopic_trace : ∀ {τ : EquivariantTwist} (P : GradationTriple τ), P.Homotopic → ∀ x,
    LinearMap.trace ℂ (P.toTwistedBundle.bundle.E x) (P.first.toFun x) =
      LinearMap.trace ℂ (P.toTwistedBundle.bundle.E x) (P.second.toFun x) := by
  rintro τ P ⟨a, ha, h₀, h₁⟩ x
  rw [← h₀, ← h₁, trace_path_constant _ x a ha]

/-- A quarter turn of the circle acts as `I`. -/
theorem op_inl_quarter : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ) (z : Circle),
    (z : ℂ) = Complex.I → ∀ {x : τ.space}
      (h : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x) (v : E.bundle.E x),
      E.op (τ.extension.ext.inl z) h v = Complex.I • v :=
  fun {τ} E z hz {x} h v => by rw [E.op_inl, hz]

/-- A distinguished lift of phase `-1` negates vectors. -/
theorem kernel_phase_neg : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ) (n : τ.kernel)
    {x : τ.space}, (τ.scalar n x : ℂ) = -1 →
      ∀ (h : x = τ.act (τ.extension.ext.rightHom (τ.lift n)) x) (v : E.bundle.E x),
        E.op (τ.lift n) h v = -v :=
  fun {τ} E n {x} hn h v => by rw [E.op_lift, hn, neg_one_smul]

/-- A sum of triples with equal gradations has equal gradations. -/
theorem sum_equal : ∀ {τ : EquivariantTwist} {P Q R : GradationTriple τ},
    P.IsDirectSum Q R → Q.first = Q.second → R.first = R.second → P.first = P.second := by
  rintro τ ⟨E, a, b⟩ Q R ⟨f, -, h₁, h₂⟩ hQ hR
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := a
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := b
  obtain rfl : a = b := funext fun x => LinearMap.ext fun v =>
    (f x).injective ((h₁ x v).trans ((h₂ x v).trans (by rw [hQ, hR])).symm)
  rfl

/-- A sum of even bundles is even. -/
theorem sum_even : ∀ {τ : EquivariantTwist} {P Q R : GradedTwistedBundle τ (.trivial τ)},
    P.IsDirectSum Q R → (∀ x v, Q.grading.toFun x v = v) → (∀ x v, R.grading.toFun x v = v) →
      ∀ x v, P.grading.toFun x v = v :=
  fun ⟨f, _, h, _⟩ hQ hR x v => (f x).injective (by rw [h, hQ, hR])

/-! ### A point -/

theorem lineTriple_trace :
    KaroubiK.traceAt (τ := pointTwist) PUnit.unit (KaroubiK.mk lineTriple) = 2 := by
  rw [KaroubiK.traceAt_mk]
  change LinearMap.trace ℂ (Fin 1 → ℂ) LinearMap.id -
    LinearMap.trace ℂ (Fin 1 → ℂ) (-LinearMap.id) = 2
  rw [map_neg, LinearMap.trace_id]
  norm_num

theorem lineTriple_ne_zero : KaroubiK.mk lineTriple ≠ 0 := fun h => by
  have h₁ := lineTriple_trace
  rw [h, map_zero] at h₁
  norm_num at h₁

theorem lineTriple_not_homotopic : ¬ lineTriple.Homotopic :=
  fun h => lineTriple_ne_zero (KaroubiK.mk_homotopic h)

theorem not_isDirectSum_self : ¬ lineTriple.IsDirectSum lineTriple lineTriple := fun h => by
  have h₁ := congrArg (KaroubiK.traceAt (τ := pointTwist) PUnit.unit) (KaroubiK.mk_sum h)
  rw [map_add, lineTriple_trace] at h₁
  norm_num at h₁

theorem karoubi_mk_nonzero :
    ∃ (τ : EquivariantTwist) (P : GradationTriple τ), KaroubiK.mk P ≠ 0 :=
  ⟨_, lineTriple, lineTriple_ne_zero⟩

theorem sumTriple_isDirectSum : sumTriple.IsDirectSum lineTriple lineTriple := by
  refine ⟨fun _ => splitPair, ⟨?_, ?_, fun e {x y} h v => ?_⟩, fun x v => ?_, fun x v => ?_⟩
  · refine (RealBundle.sum_isInducing _ _).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (trivial_isInducing 1).continuous_iff.2
        ((continuous_fst.comp (trivial_isInducing 2).continuous).prodMk
          ((LinearMap.continuous_of_finiteDimensional
            ((LinearMap.fst ℂ _ _).comp splitPair.toLinearMap)).comp
            (continuous_snd.comp (trivial_isInducing 2).continuous)))
    · exact (trivial_isInducing 1).continuous_iff.2
        ((continuous_fst.comp (trivial_isInducing 2).continuous).prodMk
          ((LinearMap.continuous_of_finiteDimensional
            ((LinearMap.snd ℂ _ _).comp splitPair.toLinearMap)).comp
            (continuous_snd.comp (trivial_isInducing 2).continuous)))
  · refine (trivial_isInducing 2).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact continuous_fst.comp ((trivial_isInducing 1).continuous.comp
        (continuous_fst.comp (RealBundle.sum_isInducing
          (ComplexVectorBundle.trivial 1) (ComplexVectorBundle.trivial 1)).continuous))
    · have h₁ := (trivial_isInducing 1).continuous
      have hs := (RealBundle.sum_isInducing (ComplexVectorBundle.trivial 1 : ComplexVectorBundle
        PUnit.{1}) (ComplexVectorBundle.trivial 1)).continuous
      have ha := (continuous_snd.comp h₁).comp (continuous_fst.comp hs)
      have hb := (continuous_snd.comp h₁).comp (continuous_snd.comp hs)
      exact (LinearMap.continuous_of_finiteDimensional splitPair.symm.toLinearMap).comp
        (ha.prodMk hb)
  · exact pointOp_sum e v
  · rfl
  · rfl

theorem sumTriple_trace :
    KaroubiK.traceAt (τ := pointTwist) PUnit.unit (KaroubiK.mk sumTriple) = 4 := by
  rw [KaroubiK.mk_sum sumTriple_isDirectSum, map_add, lineTriple_trace]
  norm_num

/-! ### An odd symmetry and two gradations that do not commute -/

/-- Elements of odd parity may carry even vectors to odd ones. -/
theorem exists_odd_symmetry :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ)) (e : τ.extension.carrier)
      (x y : τ.space) (h : y = τ.act (τ.extension.ext.rightHom e) x)
      (v : P.toTwistedBundle.bundle.E x), v ≠ 0 ∧ P.grading.toFun x v = v ∧
        P.grading.toFun y (P.toTwistedBundle.op e h v) = -P.toTwistedBundle.op e h v := by
  refine ⟨_, exchanged, SemidirectProduct.inr (-1 : ℤˣ), PUnit.unit, PUnit.unit, rfl,
    (![1, 0] : Fin 2 → ℂ), fun h => ?_, ?_, ?_⟩
  · simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0
  · show diagSign ![1, 0] = ![1, 0]
    ext i; fin_cases i <;> simp [diagSign_apply]
  · show diagSign (pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) ![1, 0]) =
      -pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) ![1, 0]
    ext i; fin_cases i <;> simp [pointOp, swap_apply, diagSign_apply]

/-- The two gradations of a triple need not commute. -/
theorem exists_noncommuting_gradations :
    ∃ (τ : EquivariantTwist) (P : GradationTriple τ) (x : τ.space)
      (v : P.toTwistedBundle.bundle.E x),
        P.first.toFun x (P.second.toFun x v) ≠ P.second.toFun x (P.first.toFun x v) := by
  refine ⟨_, ⟨pointBundle 2 LinearMap.id fun _ => rfl,
    pointGradation 2 LinearMap.id (fun _ => rfl) diagSign diagSign_sq fun _ => rfl,
    pointGradation 2 LinearMap.id (fun _ => rfl) swap.toLinearMap swap_swap fun _ => rfl⟩,
    PUnit.unit, (![1, 0] : Fin 2 → ℂ), fun h => ?_⟩
  have h' := congrFun
    (show diagSign (swap ![1, 0]) = swap (diagSign ![1, 0]) from h) 1
  simp [swap_apply, diagSign_apply] at h'
  norm_num at h'

/-! ### Whitney sums -/

section Sums

variable {τ : EquivariantTwist}

/-- **Direct sums of graded bundles exist**, componentwise. -/
theorem exists_graded_isDirectSum (Q R : GradedTwistedBundle τ (.trivial τ)) :
    ∃ P : GradedTwistedBundle τ (.trivial τ), P.IsDirectSum Q R :=
  ⟨.ofGradation (Q.grading.sum R.grading), Supplements.isDirectSum_iff.2
    ⟨fun _ => LinearEquiv.refl ℂ _, ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩,
      fun _ _ => rfl⟩⟩

/-- **Direct sums of triples exist**, componentwise. -/
theorem exists_triple_isDirectSum (Q R : GradationTriple τ) :
    ∃ P : GradationTriple τ, P.IsDirectSum Q R :=
  ⟨Q.sum R, GradationTriple.isDirectSum_iff_iso.2 (.refl _)⟩

end Sums

/-! ### A normal subgroup acting by phases -/

/-- **A twisting whose kernel acts by a phase other than `1`**: the non-trivial element has phase
`-1`, it negates every vector of every twisted bundle, and there is a non-zero one. -/
theorem phaseTwist_generator :
    ((phaseTwist.scalar ⟨-1, Subgroup.mem_top _⟩ PUnit.unit : Circle) : ℂ) = -1 ∧
      (∀ (E : TwistedBundle phaseTwist) (v : E.bundle.E PUnit.unit),
        E.op (phaseTwist.lift ⟨-1, Subgroup.mem_top _⟩) (y := PUnit.unit) rfl v = -v) ∧
      ∃ (E : TwistedBundle phaseTwist) (v : E.bundle.E PUnit.unit), v ≠ 0 ∧
        E.op (phaseTwist.lift ⟨-1, Subgroup.mem_top _⟩) (y := PUnit.unit) rfl v ≠ v := by
  have h : ((phaseTwist.scalar ⟨-1, Subgroup.mem_top _⟩ PUnit.unit : Circle) : ℂ) = -1 := by
    simp [signCircle]
  refine ⟨h, fun E v => kernel_phase_neg E _ h rfl v,
    phaseLine, (fun _ => 1 : Fin 1 → ℂ), fun h0 => one_ne_zero (congrFun h0 0), fun h1 => ?_⟩
  have h2 := (kernel_phase_neg phaseLine _ h rfl (fun _ => 1 : Fin 1 → ℂ)).symm.trans h1
  have h3 : (-1 : ℂ) = 1 := congrFun h2 0
  norm_num at h3

/-! ### The point with the trivial group: the K-group is `ℤ` -/

/-- **A homotopy that is not constant**: a rotation joins the gradations `diag (1, -1)` and
`diag (-1, 1)` of two lines, which are different; their triple is therefore zero. -/
theorem rotation_homotopic :
    (signTriple ![1, -1] ![-1, 1]).Homotopic ∧
      (signTriple ![1, -1] ![-1, 1]).first ≠ (signTriple ![1, -1] ![-1, 1]).second ∧
      KaroubiK.mk (signTriple ![1, -1] ![-1, 1]) = 0 := by
  have h0 : rotation (Real.pi * ((0 : unitInterval) : ℝ)) = signDiag ![1, -1] := by
    simp [rotation]
  have h1 : rotation (Real.pi * ((1 : unitInterval) : ℝ)) = signDiag ![-1, 1] := by
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [rotation, signDiag_apply]
  have hc : Continuous fun p : unitInterval × (Fin 2 → ℂ) =>
      rotation (Real.pi * (p.1 : ℝ)) p.2 := by
    simp only [rotation, LinearMap.add_apply, LinearMap.smul_apply]
    have := LinearMap.continuous_of_finiteDimensional (signDiag (![1, -1] : Fin 2 → ℤˣ))
    have := LinearMap.continuous_of_finiteDimensional swap.toLinearMap
    fun_prop
  have hh := homotopic_of_path (fun t => rotation (Real.pi * (t : ℝ))) (fun t => rotation_sq _) hc
  have hhom : (signTriple ![1, -1] ![-1, 1]).Homotopic := by
    rw [scalarGradation_congr _ (signDiag_sq _) h0, scalarGradation_congr _ (signDiag_sq _) h1]
      at hh
    exact hh
  refine ⟨hhom, fun h => ?_, KaroubiK.mk_homotopic hhom⟩
  have h' : signDiag ![1, -1] ![1, 0] = signDiag ![-1, 1] ![1, 0] :=
    congrArg (fun η : (scalarBundle 2).Gradation => η.toFun PUnit.unit ![1, 0]) h
  have h'' := congrFun h' 0
  norm_num [signDiag_apply] at h''

/-- **Homotopy is an equivalence relation** on the gradations of a bundle. -/
theorem homotopic_equivalence : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ),
    Equivalence fun a b : E.Gradation => GradationTriple.Homotopic ⟨E, a, b⟩ :=
  fun E => ⟨GradationTriple.homotopic_self E, fun h => h.reverse, fun h k => h.trans k⟩

/-- The class of a triple does not change while both gradations move. -/
theorem mk_of_paths : ∀ {τ : EquivariantTwist} {E : TwistedBundle τ} {a a' b b' : E.Gradation},
    GradationTriple.Homotopic ⟨E, a, a'⟩ → GradationTriple.Homotopic ⟨E, b, b'⟩ →
      KaroubiK.mk ⟨E, a, b⟩ = KaroubiK.mk ⟨E, a', b'⟩ := by
  intro τ E a a' b b' h k
  have hk : KaroubiK.mk ⟨E, b', b⟩ = 0 := KaroubiK.mk_homotopic k.reverse
  rw [← KaroubiK.mk_add_mk E a a' b, ← KaroubiK.mk_add_mk E a' b' b, KaroubiK.mk_homotopic h, hk,
    zero_add, add_zero]

/-- **Two matrices are homotopic if and only if they have the same number of negative eigenvalues**:
over the point the trace tells gradations of one space apart. -/
theorem homotopic_iff_trace (P : GradationTriple trivialTwist) : P.Homotopic ↔
    LinearMap.trace ℂ (P.toTwistedBundle.bundle.E PUnit.unit) (P.first.toFun PUnit.unit) =
      LinearMap.trace ℂ (P.toTwistedBundle.bundle.E PUnit.unit) (P.second.toFun PUnit.unit) := by
  refine ⟨fun h => homotopic_trace P h _, fun h => ?_⟩
  have := fibre_finite P.toTwistedBundle PUnit.unit
  obtain ⟨k, l, f, hf⟩ := exists_standard _ (P.first.toFun_toFun PUnit.unit)
  obtain ⟨k', l', g, hg⟩ := exists_standard _ (P.second.toFun_toFun PUnit.unit)
  have ht : ∀ {k l : ℕ} {η : P.toTwistedBundle.bundle.E PUnit.unit →ₗ[ℂ]
      P.toTwistedBundle.bundle.E PUnit.unit} (f : P.toTwistedBundle.bundle.E PUnit.unit ≃ₗ[ℂ]
      (Fin (k + l) → ℂ)), (∀ v, f (η v) = signDiag (Fin.append (fun _ => 1) fun _ => -1) (f v)) →
      LinearMap.trace ℂ _ η = (k : ℂ) - l := fun {k l η} f hf => by
    have e : f.conj η = signDiag (Fin.append (fun _ => 1) fun _ => -1) := LinearMap.ext fun w => by
      rw [LinearEquiv.conj_apply_apply, hf, f.apply_symm_apply]
    rw [← LinearMap.trace_conj' η f, e, trace_signDiag, Fin.sum_univ_add]
    simp [sub_eq_add_neg]
  have h₁ : k + l = k' + l' := by simpa using f.finrank_eq.symm.trans g.finrank_eq
  have h₂ : (k : ℤ) - l = k' - l' := by
    rw [ht f hf, ht g hg] at h
    exact_mod_cast h
  obtain rfl : k = k' := by omega
  obtain rfl : l = l' := by omega
  obtain ⟨b, hb, hbf, hi⟩ := exists_iso_point P f (signDiag_sq _) hf
  refine (homotopic_of_conj hb (signDiag_sq _) (f.symm.trans g) fun v => ?_).reverse.of_iso hi.symm
  obtain ⟨w, rfl⟩ := f.surjective v
  simp [hbf, hg]

/-- Every triple over the point has the class of lines with signs. -/
theorem exists_triple_signs (P : GradationTriple trivialTwist) :
    ∃ (n : ℕ) (s t : Fin n → ℤˣ), KaroubiK.mk P = KaroubiK.mk (signTriple s t) := by
  have := fibre_finite P.toTwistedBundle PUnit.unit
  obtain ⟨n, s, f, hf⟩ := exists_diagonal _ (P.first.toFun_toFun PUnit.unit)
  obtain ⟨b, hb, -, hi⟩ := exists_iso_point P f (signDiag_sq s) hf
  obtain ⟨m, t, g, hg⟩ := exists_diagonal b hb
  obtain rfl : n = m := by simpa using g.finrank_eq
  exact ⟨n, s, t, (KaroubiK.mk_iso hi).trans (mk_of_paths (GradationTriple.homotopic_self _ _)
    (homotopic_of_conj hb (signDiag_sq t) g hg))⟩

/-- **Value: Karoubi's `K` of a point is `ℤ`**, by half the difference of the traces of the two
gradations. -/
theorem karoubiK_point :
    ∃ e : KaroubiK trivialTwist ≃+ ℤ, ∀ P : GradationTriple trivialTwist,
      LinearMap.trace ℂ (P.toTwistedBundle.bundle.E PUnit.unit) (P.first.toFun PUnit.unit) -
        LinearMap.trace ℂ (P.toTwistedBundle.bundle.E PUnit.unit) (P.second.toFun PUnit.unit) =
        2 * (e (KaroubiK.mk P) : ℂ) := by
  let L := KaroubiK.mk (signTriple (fun _ : Fin 1 => (1 : ℤˣ)) fun _ => -1)
  let L' := KaroubiK.mk (signTriple (fun _ : Fin 1 => (-1 : ℤˣ)) fun _ => 1)
  have hline : ∀ a b : ℤˣ, ∃ m : ℤ,
      KaroubiK.mk (signTriple (fun _ : Fin 1 => a) fun _ => b) = m • L := by
    intro a b
    have hL : L + L' = 0 := by
      have h := KaroubiK.mk_sum (signTriple_isDirectSum ![1, -1] ![-1, 1])
      rw [rotation_homotopic.2.2] at h
      simpa [L, L', Fin.tail_def] using h.symm
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨0, by rw [KaroubiK.mk_equal _ rfl, zero_smul]⟩
    · exact ⟨1, (one_smul ℤ L).symm⟩
    · exact ⟨-1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right hL⟩
    · exact ⟨0, by rw [KaroubiK.mk_equal _ rfl, zero_smul]⟩
  have hsigns : ∀ {n : ℕ} (s t : Fin n → ℤˣ),
      ∃ m : ℤ, KaroubiK.mk (signTriple s t) = m • L := by
    intro n
    induction n with
    | zero =>
      intro s t
      exact ⟨0, by rw [KaroubiK.mk_equal (signTriple s t) (scalarGradation_congr _ _
        (LinearMap.ext fun v => Subsingleton.elim (α := Fin 0 → ℂ) _ _)), zero_smul]⟩
    | succ n ih =>
      intro s t
      obtain ⟨m, hm⟩ := hline (s 0) (t 0)
      obtain ⟨k, hk⟩ := ih (Fin.tail s) (Fin.tail t)
      exact ⟨m + k, by rw [KaroubiK.mk_sum (signTriple_isDirectSum s t), hm, hk, add_smul]⟩
  have hmem : ∀ c : KaroubiK trivialTwist, ∃ m : ℤ, c = m • L := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H a =>
      induction a using FreeAbelianGroup.induction_on with
      | zero => exact ⟨0, (zero_smul ℤ L).symm⟩
      | of P =>
        obtain ⟨n, s, t, h⟩ := exists_triple_signs P
        obtain ⟨m, hm⟩ := hsigns s t
        exact ⟨m, h.trans hm⟩
      | neg P ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨-m, by rw [QuotientAddGroup.mk_neg, neg_smul, ← hm]; rfl⟩
      | add a b iha ihb =>
        obtain ⟨m, hm⟩ := iha
        obtain ⟨k, hk⟩ := ihb
        exact ⟨m + k, by rw [QuotientAddGroup.mk_add, add_smul, ← hm, ← hk]; rfl⟩
  have hL : KaroubiK.traceAt (τ := trivialTwist) PUnit.unit L = 2 := by
    rw [KaroubiK.traceAt_mk]
    show LinearMap.trace ℂ (Fin 1 → ℂ) (signDiag fun _ => 1) -
      LinearMap.trace ℂ (Fin 1 → ℂ) (signDiag fun _ => -1) = 2
    rw [trace_signDiag, trace_signDiag]
    norm_num
  choose m hm using hmem
  have hinj : Function.Injective fun k : ℤ => k • L := fun a b hab => by
    have := congrArg (KaroubiK.traceAt (τ := trivialTwist) PUnit.unit) hab
    simpa [map_zsmul, hL] using this
  let e := AddEquiv.ofBijective (zmultiplesHom (KaroubiK trivialTwist) L)
    ⟨hinj, fun c => ⟨m c, (hm c).symm⟩⟩
  refine ⟨e.symm, fun P => ?_⟩
  rw [← KaroubiK.traceAt_mk]
  conv_lhs => rw [← e.apply_symm_apply (KaroubiK.mk P)]
  show KaroubiK.traceAt (τ := trivialTwist) PUnit.unit ((e.symm (KaroubiK.mk P) : ℤ) • L) = _
  rw [map_zsmul, hL, zsmul_eq_mul, mul_comm]

/-- A sum of graded bundles adds the ranks: the line is not the sum of two copies of itself. -/
theorem evenLine_not_isDirectSum_self : ¬ evenLine.IsDirectSum evenLine evenLine := fun ⟨f, _⟩ => by
  have h : Module.finrank ℂ (Fin 1 → ℂ) = Module.finrank ℂ ((Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
    (f PUnit.unit).finrank_eq
  simp at h

/-- Some twisting has a bundle with a non-zero vector over a phase other than `1`. -/
theorem exists_nontrivial_phase :
    ∃ (τ : EquivariantTwist) (n : τ.kernel) (x : τ.space) (E : TwistedBundle τ)
      (v : E.bundle.E x), v ≠ 0 ∧ τ.scalar n x ≠ 1 :=
  ⟨phaseTwist, ⟨-1, Subgroup.mem_top _⟩, PUnit.unit, phaseLine, (fun _ => 1 : Fin 1 → ℂ),
    fun h => one_ne_zero (congrFun h 0), fun h => by
      have h1 := phaseTwist_generator.1
      rw [h, Circle.coe_one] at h1
      norm_num at h1⟩

/-- Some homotopic gradations are different. -/
theorem exists_homotopic_ne :
    ∃ (τ : EquivariantTwist) (P : GradationTriple τ), P.Homotopic ∧ P.first ≠ P.second :=
  ⟨_, _, rotation_homotopic.1, rotation_homotopic.2.1⟩

/-- Under an odd element the identity is no gradation. -/
theorem identity_not_gradation :
    ∃ (τ : EquivariantTwist) (E : TwistedBundle τ),
      ¬ ∃ η : E.Gradation, ∀ x v, η.toFun x v = v := by
  refine ⟨oddPointTwist, pointBundle 2 swap.toLinearMap swap_swap, fun ⟨η, hη⟩ => ?_⟩
  have h := η.op_toFun (SemidirectProduct.inr (-1 : ℤˣ)) (x := PUnit.unit) (y := PUnit.unit) rfl
    (![1, 0] : Fin 2 → ℂ)
  erw [hη, hη] at h
  have h' := congrFun (show pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) ![1, 0] =
    (((-1 : ℤˣ) : ℤ) : ℂ) • pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) ![1, 0]
    from h) 1
  simp [pointOp, swap_apply] at h'
  norm_num at h'

/-! ### Gradations and traces -/

section Traces

variable {τ : EquivariantTwist}

/-- **The trace of a gradation** is the rank less twice the rank of the odd part: an integer with
the parity of the rank. -/
theorem gradation_trace_parity : ∀ {τ : EquivariantTwist} {E : TwistedBundle τ} (η : E.Gradation)
    (x : τ.space), ∃ k : ℕ, LinearMap.trace ℂ _ (η.toFun x) =
      (Module.finrank ℂ (E.bundle.E x) : ℂ) - 2 * (k : ℂ) := by
  intro τ E η x
  have := fibre_finite E x
  let p : E.bundle.E x →ₗ[ℂ] E.bundle.E x := (2⁻¹ : ℂ) • (LinearMap.id - η.toFun x)
  have hp : IsIdempotentElem p := LinearMap.ext fun v => by
    simp only [p, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, η.toFun_toFun]
    module
  refine ⟨Module.finrank ℂ (LinearMap.range p), ?_⟩
  have h₁ := ((LinearMap.isProj_range_iff_isIdempotentElem p).2 hp).trace
  have h₂ : η.toFun x = LinearMap.id - (2 : ℂ) • p := by simp [p, smul_smul]
  rw [h₂, map_sub, map_smul, h₁, LinearMap.trace_id]
  simp

/-- **The trace of a gradation is constant over a connected space**, because the gradation is
continuous. -/
theorem gradation_trace_constant : ∀ {τ : EquivariantTwist} {E : TwistedBundle τ}
    (η : E.Gradation), PreconnectedSpace τ.space → ∀ x y : τ.space,
      LinearMap.trace ℂ _ (η.toFun x) = LinearMap.trace ℂ _ (η.toFun y) := by
  intro τ E η hτ x y
  choose n hn using fun x =>
    have := fibre_finite E x
    trace_involution_integer _ (η.toFun_toFun x)
  have hc : Continuous fun x => (n x : ℂ) := by
    refine (continuous_iff_continuousAt.2 fun x => ?_ : Continuous fun x =>
      LinearMap.trace ℂ _ (η.toFun x)).congr hn
    obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := E.bundle.locallyTrivial x
    let b := Module.finBasis ℂ F
    have key : ∀ y ∈ U, LinearMap.trace ℂ _ (η.toFun y) =
        ∑ i, b.coord i (φ y (η.toFun y (ψ y (b i)))) := fun y hy => by
      let e : E.bundle.E y ≃ₗ[ℂ] F :=
        { φ y with invFun := ψ y, left_inv := h₁ y hy, right_inv := h₂ y hy }
      rw [← LinearMap.trace_conj' (η.toFun y) e, LinearMap.trace_eq_matrix_trace ℂ b,
        Matrix.trace]
      simp [LinearMap.toMatrix_apply, e, LinearEquiv.conj_apply_apply]
    refine (ContinuousOn.congr ?_ key).continuousAt (hU.mem_nhds hx)
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp_continuousOn
      (f := fun y => φ y (η.toFun y (ψ y (b i)))) ?_
    have h₃ : ContinuousOn (fun y => (⟨y, ψ y (b i)⟩ : TotalSpace ℂ E.bundle.E)) U :=
      c'.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, trivial⟩
    exact continuous_snd.comp_continuousOn
      (c.comp (η.continuous_toFun.comp_continuousOn h₃) fun y hy => hy)
  have hn' : Continuous n :=
    Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
      ((Complex.continuous_re.comp hc).congr fun t => by simp)
  rw [hn, hn, PreconnectedSpace.constant hτ hn' (x := x) (y := y)]

/-- **An odd linear symmetry that fixes a point makes even and odd parts equal there.** -/
theorem odd_symmetry_trace : ∀ {τ : EquivariantTwist} {E : TwistedBundle τ} (η : E.Gradation)
    (e : τ.extension.carrier) {x : τ.space}, x = τ.act (τ.extension.ext.rightHom e) x →
      τ.antilinearSign (τ.extension.ext.rightHom e) = 1 →
      τ.paritySign (τ.extension.ext.rightHom e) = -1 →
        LinearMap.trace ℂ _ (η.toFun x) = 0 := by
  intro τ E η e x h hφ hc
  have := fibre_finite E x
  obtain ⟨f, hf⟩ := exists_opEquiv E e h hφ
  have h₁ : f.conj (η.toFun x) = -η.toFun x := LinearMap.ext fun v => by
    rw [LinearEquiv.conj_apply_apply, hf, η.op_toFun e h, hc, ← hf, f.apply_symm_apply]
    simp
  have h₂ := LinearMap.trace_conj' (η.toFun x) f
  rw [h₁, map_neg] at h₂
  exact CharZero.neg_eq_self_iff.1 h₂

/-- So such a point carries a fibre of even rank. -/
theorem odd_symmetry_rank_even (P : GradedTwistedBundle τ (.trivial τ)) (e : τ.extension.carrier)
    {x : τ.space}
    (h : x = τ.act (τ.extension.ext.rightHom e) x)
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom e) = 1)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1) :
    Even (Module.finrank ℂ (P.toTwistedBundle.bundle.E x)) := by
  obtain ⟨k, hk⟩ := gradation_trace_parity P.grading x
  rw [odd_symmetry_trace P.grading e h hφ hc, eq_comm, sub_eq_zero] at hk
  exact ⟨k, by have : Module.finrank ℂ (P.toTwistedBundle.bundle.E x) = 2 * k := mod_cast hk
               omega⟩

/-- **Characters add under direct sum**: so does the trace of an element that fixes a point and
acts linearly. -/
theorem triple_sum_character : ∀ {τ : EquivariantTwist} {P Q R : GradationTriple τ},
    P.IsDirectSum Q R → ∀ (e : τ.extension.carrier) {x : τ.space}
      (h : x = τ.act (τ.extension.ext.rightHom e) x) (a : FibreEnd P.toTwistedBundle x)
      (b : FibreEnd Q.toTwistedBundle x) (c : FibreEnd R.toTwistedBundle x),
      IsActionOf P.toTwistedBundle h a → IsActionOf Q.toTwistedBundle h b →
      IsActionOf R.toTwistedBundle h c →
        LinearMap.trace ℂ _ a = LinearMap.trace ℂ _ b + LinearMap.trace ℂ _ c := by
  rintro τ P Q R ⟨f, ⟨-, -, hf⟩, -, -⟩ e x h a b c ha hb hc
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  exact trace_sum (f x) a b c fun v => by rw [ha, hb, hc, hf e h v]

/-- **The traces of both gradations add** under direct sum. -/
theorem triple_sum_trace : ∀ {τ : EquivariantTwist} {P Q R : GradationTriple τ},
    P.IsDirectSum Q R → ∀ x,
      LinearMap.trace ℂ _ (P.first.toFun x) =
        LinearMap.trace ℂ _ (Q.first.toFun x) + LinearMap.trace ℂ _ (R.first.toFun x) ∧
      LinearMap.trace ℂ _ (P.second.toFun x) =
        LinearMap.trace ℂ _ (Q.second.toFun x) + LinearMap.trace ℂ _ (R.second.toFun x) := by
  rintro τ P Q R ⟨f, -, h₁, h₂⟩ x
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  exact ⟨trace_sum (f x) _ _ _ (h₁ x), trace_sum (f x) _ _ _ (h₂ x)⟩

/-- Characters add under direct sums of graded bundles, too. -/
theorem graded_sum_character : ∀ {τ : EquivariantTwist}
    {P Q R : GradedTwistedBundle τ (.trivial τ)},
    P.IsDirectSum Q R → ∀ (e : τ.extension.carrier) {x : τ.space}
      (h : x = τ.act (τ.extension.ext.rightHom e) x) (a : FibreEnd P.toTwistedBundle x)
      (b : FibreEnd Q.toTwistedBundle x) (c : FibreEnd R.toTwistedBundle x),
      IsActionOf P.toTwistedBundle h a → IsActionOf Q.toTwistedBundle h b →
      IsActionOf R.toTwistedBundle h c →
        LinearMap.trace ℂ _ a = LinearMap.trace ℂ _ b + LinearMap.trace ℂ _ c := by
  rintro τ P Q R ⟨f, ⟨-, -, hf⟩, -⟩ e x h a b c ha hb hc
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  exact trace_sum (f x) a b c fun v => by rw [ha, hb, hc, hf e h v]

/-- **A summand carries the continuous invariant sections**: if the second summand has rank zero
and the sum has a nowhere zero continuous section invariant under `e`, so has the first. -/
theorem triple_sum_section : ∀ {τ : EquivariantTwist} {P Q R : GradationTriple τ},
    P.IsDirectSum Q R → (∀ x (v : R.toTwistedBundle.bundle.E x), v = 0) →
    ∀ (e : τ.extension.carrier) (s : ∀ x, P.toTwistedBundle.bundle.E x),
      Continuous (fun x => (⟨x, s x⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) →
      (∀ x, s x ≠ 0) →
      (∀ x, P.toTwistedBundle.op e rfl (s x) = s (τ.act (τ.extension.ext.rightHom e) x)) →
        ∃ t : ∀ x, Q.toTwistedBundle.bundle.E x,
          Continuous (fun x => (⟨x, t x⟩ : TotalSpace ℂ Q.toTwistedBundle.bundle.E)) ∧
          (∀ x, t x ≠ 0) ∧
          ∀ x, Q.toTwistedBundle.op e rfl (t x) = t (τ.act (τ.extension.ext.rightHom e) x) := by
  rintro τ P Q R ⟨f, ⟨hc, -, hf⟩, -, -⟩ hR e s hs hs₀ hse
  refine ⟨fun x => (f x (s x)).1, continuous_fst.comp
    ((RealBundle.sum_isInducing Q.toTwistedBundle.bundle R.toTwistedBundle.bundle).continuous.comp
      (hc.comp hs)), fun x h0 => hs₀ x ((f x).map_eq_zero_iff.1 (Prod.ext h0 (hR x _))),
    fun x => ?_⟩
  show _ = (f _ (s _)).1
  rw [← hse x, hf e rfl (s x)]

end Traces

section Reversed

variable {τ : EquivariantTwist}

/-- **`Y ⊕ (-Y)` is trivial**: the triple with its gradations interchanged is the inverse. -/
theorem karoubi_reversed (P : GradationTriple τ) :
    KaroubiK.mk P + KaroubiK.mk (⟨P.toTwistedBundle, P.second, P.first⟩ : GradationTriple τ) =
      0 := by
  rw [KaroubiK.mk_swap, add_neg_cancel]

end Reversed

/-! ### Difference classes -/

section Difference

variable {τ : EquivariantTwist}

/-- Every element of the K-group is the class of a triple. -/
theorem exists_triple (k : KaroubiK τ) : ∃ P, KaroubiK.mk P = k :=
  KaroubiK.exists_mk_eq k

/-- **The K-group is the monoid of triples modulo those with homotopic gradations**: two triples
have one class if and only if such triples can be added to them with isomorphic sums. -/
theorem mk_eq_iff_quotient (P Q : GradationTriple τ) : KaroubiK.mk P = KaroubiK.mk Q ↔
    ∃ R S T : GradationTriple τ,
      S.Homotopic ∧ T.Homotopic ∧ R.IsDirectSum P S ∧ R.IsDirectSum Q T := by
  refine ⟨fun h => ?_, fun ⟨R, S, T, hS, hT, h, h'⟩ => ?_⟩
  · obtain ⟨S, T, hS, hT, h⟩ := KaroubiK.mk_eq_mk_iff.1 h
    exact ⟨P.sum S, S, T, hS, hT, GradationTriple.isDirectSum_iff_iso.2 (.refl _),
      GradationTriple.isDirectSum_iff_iso.2 h⟩
  · rw [← add_zero (KaroubiK.mk P), ← KaroubiK.mk_homotopic hS, ← KaroubiK.mk_sum h,
      KaroubiK.mk_sum h', KaroubiK.mk_homotopic hT, add_zero]

/-- **The difference class of a pair**: `(a, b)` and `(a', b')` have one class if and only if
`a ⊕ b' ⊕ y` and `b ⊕ a' ⊕ y` are homotopic for some gradation `y` of some bundle. -/
theorem mk_eq_iff_difference (P Q : GradationTriple τ) : KaroubiK.mk P = KaroubiK.mk Q ↔
    ∃ R S Y : GradationTriple τ, S.IsDirectSum P ⟨Q.toTwistedBundle, Q.second, Q.first⟩ ∧
      Y.first = Y.second ∧ R.IsDirectSum S Y ∧ R.Homotopic := by
  refine ⟨fun h => ?_, fun ⟨R, S, Y, hS, hY, hR, h⟩ => ?_⟩
  · obtain ⟨F, y, h⟩ := KaroubiK.mk_eq_mk_iff_homotopic.1 h
    exact ⟨_, _, ⟨F, y, y⟩, GradationTriple.isDirectSum_iff_iso.2 (.refl _), rfl,
      GradationTriple.isDirectSum_iff_iso.2 (.refl _), h⟩
  · have h' := KaroubiK.mk_homotopic h
    rw [KaroubiK.mk_sum hR, KaroubiK.mk_equal Y hY, add_zero, KaroubiK.mk_sum hS,
      KaroubiK.mk_swap] at h'
    exact add_neg_eq_zero.1 h'

/-- **Agreement with the Fredholm model**, for every twisting over a compact Hausdorff space with a
distinguished subgroup of finite index: the K-group is that of the equivariant families of odd
Fredholm operators, and a triple has the class of each family whose gradations differ by it. -/
theorem existsUnique_fredholmK : ∀ (τ : EquivariantTwist) [τ.kernel.FiniteIndex]
    [CompactSpace τ.space] [T2Space τ.space],
    ∃! Ψ : KaroubiK τ ≃+ FurtherNotions.FredholmK τ,
      ∀ (F : FurtherNotions.TwistedFredholm τ) (T : GradationTriple τ),
        F.HasDifference T → Ψ (KaroubiK.mk T) = FurtherNotions.FredholmK.mk F :=
  fun τ => FurtherNotions.FredholmK.existsUnique_addEquiv τ

end Difference

/-! ### The integers acting on the line -/

/-- **An infinite group may act with infinite orbits.** -/
theorem exists_infinite_orbit :
    ∃ (τ : EquivariantTwist) (x : τ.space), (Set.range fun g => τ.act g x).Infinite :=
  ⟨shiftTwist, (0 : ℝ), Set.infinite_range_of_injective fun (m n : Multiplicative ℤ) h => by
    have h' : (0 : ℝ) + (m.toAdd : ℝ) = 0 + (n.toAdd : ℝ) := h
    simpa using h'⟩

/-- **Every invertible matrix is the monodromy** of a twisted bundle over the line. -/
theorem exists_monodromy {n : ℕ} (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ (E : TwistedBundle shiftTwist) (f : ∀ x, E.bundle.E x ≃ₗ[ℂ] (Fin n → ℂ)),
      Topology.IsInducing (fun p : TotalSpace ℂ E.bundle.E => (p.proj, f p.proj p.snd)) ∧
        ∀ {x y : ℝ} (h : y = x + ((1 : ℤ) : ℝ)) (v : E.bundle.E x),
          f y (E.op (SemidirectProduct.inr (Multiplicative.ofAdd 1)) h v) = u (f x v) :=
  ⟨shiftBundle u, fun _ => LinearEquiv.refl ℂ _, product_isInducing ℝ n,
    fun {x y} _ (v : Fin n → ℂ) => by
      show ((1 : Circle) : ℂ) • (u ^ (1 : ℤ)) v = u v
      simp⟩

/-- The K-group of the line with its translations contains the integers. -/
theorem exists_shift_infinite_order :
    ∃ k : KaroubiK shiftTwist, ∀ m : ℤ, m • k = 0 → m = 0 := by
  let E := shiftBundle (LinearEquiv.refl ℂ (Fin 1 → ℂ))
  refine ⟨KaroubiK.mk ⟨E, E.constGradation rfl 1, E.constGradation rfl (-1)⟩, fun m h => ?_⟩
  have h' := congrArg (KaroubiK.traceAt (τ := shiftTwist) (0 : ℝ)) h
  have ht : ∀ s : ℤˣ, LinearMap.trace ℂ (Fin 1 → ℂ) ((E.constGradation rfl s).toFun (0 : ℝ)) =
      ((s : ℤ) : ℂ) := fun s => by
    show LinearMap.trace ℂ (Fin 1 → ℂ)
      (((s : ℤ) : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ))) = _
    rw [map_smul, LinearMap.trace_id]
    simp
  rw [map_zsmul, map_zero, KaroubiK.traceAt_mk] at h'
  change m • (LinearMap.trace ℂ (Fin 1 → ℂ) ((E.constGradation rfl 1).toFun (0 : ℝ)) -
    LinearMap.trace ℂ (Fin 1 → ℂ) ((E.constGradation rfl (-1)).toFun (0 : ℝ))) = 0 at h'
  rw [ht, ht] at h'
  simpa using h'

/-! ### Twistings that do not split, and Kramers degeneracy -/

/-- **Kramers degeneracy**: where an antilinear element squares to `-1`, no fibre is a line. -/
theorem kramers : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ) (e : τ.extension.carrier)
    {x : τ.space}, x = τ.act (τ.extension.ext.rightHom e) x →
      τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
      e * e = τ.extension.ext.inl (signCircle (-1)) →
        Module.finrank ℂ (E.bundle.E x) ≠ 1 := by
  intro τ E e x h hφ he hrank
  have hee : x = τ.act (τ.extension.ext.rightHom (e * e)) x := by
    rw [map_mul, τ.act_mul, ← h, ← h]
  have key : ∀ (g : τ.extension.carrier), g = τ.extension.ext.inl (signCircle (-1)) →
      ∀ (hg : x = τ.act (τ.extension.ext.rightHom g) x) v, E.op g hg v = -v := by
    rintro _ rfl hg v
    rw [E.op_inl]
    simp [signCircle]
  exact no_line_of_square_neg (fun a v => by rw [LinearMap.map_smulₛₗ]; simp [signConj, hφ])
    (fun v => (E.op_mul e e h h hee v).symm.trans (key _ he hee v)) hrank

/-- **The same degeneracy forced by a phase**: an antilinear element whose square is the lift of an
element of phase `-1`, as for time reversal combined with half a translation. -/
theorem kernel_kramers : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ)
    (e : τ.extension.carrier) (n : τ.kernel) {x : τ.space},
      x = τ.act (τ.extension.ext.rightHom e) x →
      τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
      e * e = τ.lift n → (τ.scalar n x : ℂ) = -1 →
        Module.finrank ℂ (E.bundle.E x) ≠ 1 := by
  intro τ E e n x h hφ he hn hrank
  have hee : x = τ.act (τ.extension.ext.rightHom (e * e)) x := by
    rw [map_mul, τ.act_mul, ← h, ← h]
  have key : ∀ (g : τ.extension.carrier), g = τ.lift n →
      ∀ (hg : x = τ.act (τ.extension.ext.rightHom g) x) v, E.op g hg v = -v := by
    rintro _ rfl hg v
    rw [E.op_lift, hn]
    simp
  exact no_line_of_square_neg (fun a v => by rw [LinearMap.map_smulₛₗ]; simp [signConj, hφ])
    (fun v => (E.op_mul e e h h hee v).symm.trans (key _ he hee v)) hrank

/-- **Lifts commute up to the scalar by which they fail to commute in the extension.** -/
theorem projective_commutation : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ)
    (u v : τ.extension.carrier) (z : Circle) {x : τ.space}
    (hu : x = τ.act (τ.extension.ext.rightHom u) x)
    (hv : x = τ.act (τ.extension.ext.rightHom v) x),
      u * v = τ.extension.ext.inl z * (v * u) →
        ∀ w, E.op u hu (E.op v hv w) = (z : ℂ) • E.op v hv (E.op u hu w) := by
  intro τ E u v z x hu hv huv w
  have hvu : x = τ.act (τ.extension.ext.rightHom (v * u)) x := by
    rw [map_mul, τ.act_mul, ← hu, ← hv]
  have hz : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z)) x := by
    rw [τ.extension.ext.rightHom_inl, τ.act_one]
  have hzvu : x = τ.act (τ.extension.ext.rightHom (τ.extension.ext.inl z * (v * u))) x := by
    rw [map_mul, τ.act_mul, ← hvu, ← hz]
  have key : ∀ (g : τ.extension.carrier), g = τ.extension.ext.inl z * (v * u) →
      ∀ (hg : x = τ.act (τ.extension.ext.rightHom g) x) w,
        E.op g hg w = (z : ℂ) • E.op v hv (E.op u hu w) := by
    rintro _ rfl hg w
    rw [E.op_mul _ (v * u) hvu hz hg w, E.op_inl, E.op_mul v u hu hv hvu w]
  have huv' : x = τ.act (τ.extension.ext.rightHom (u * v)) x := by
    rw [map_mul, τ.act_mul, ← hv, ← hu]
  exact (E.op_mul u v hv hu huv' w).symm.trans (key _ huv huv' w)

/-- The twisting does not split: every lift of time reversal squares to `-1`. -/
theorem kramersTwist_square :
    kramersTwist.extension.HasLiftSquare (-1 : ℤˣ) (-1) := by
  rintro ⟨z, g⟩ (rfl : g = -1)
  show Pairing.Carrier.mk _ _ = Pairing.Carrier.mk _ _
  congr 1
  simp [kramersPairing, signAct]

/-- **Quaternionic bundles**: time reversal squares to `-1` on every fibre, no fibre is a line, and
there is a plane. -/
theorem kramersTwist_bundles :
    (∀ E : TwistedBundle kramersTwist, Module.finrank ℂ (E.bundle.E PUnit.unit) ≠ 1) ∧
      ∃ E : TwistedBundle kramersTwist, Module.finrank ℂ (E.bundle.E PUnit.unit) = 2 :=
  ⟨fun E => kramers E (⟨1, -1⟩ : kramersPairing.Carrier) rfl rfl
      (kramersTwist_square _ rfl), kramersPlane, by
    show Module.finrank ℂ (Fin 2 → ℂ) = 2
    simp⟩

/-- **Clock and shift**: on every bundle of this twisting they commute up to the primitive cube
root of unity, so no fibre is a line, and `ℂ³` is one. -/
theorem heisenberg_bundles :
    (∀ (E : TwistedBundle (heisenbergPairing.twist 1)) (w : E.bundle.E PUnit.unit),
      E.op (⟨1, .ofAdd (0, 1)⟩ : heisenbergPairing.Carrier) (y := PUnit.unit) rfl
          (E.op (⟨1, .ofAdd (1, 0)⟩ : heisenbergPairing.Carrier) (y := PUnit.unit) rfl w) =
        (ZMod.toCircle (1 : ZMod 3) : ℂ) •
          E.op (⟨1, .ofAdd (1, 0)⟩ : heisenbergPairing.Carrier) (y := PUnit.unit) rfl
            (E.op (⟨1, .ofAdd (0, 1)⟩ : heisenbergPairing.Carrier) (y := PUnit.unit) rfl w)) ∧
      ∃ E : TwistedBundle (heisenbergPairing.twist 1),
        Module.finrank ℂ (E.bundle.E PUnit.unit) = 3 := by
  refine ⟨fun E w => projective_commutation E _ _ (ZMod.toCircle (1 : ZMod 3)) rfl rfl ?_ w,
    heisenbergSpace, by show Module.finrank ℂ (Fin 3 → ℂ) = 3; simp⟩
  show Pairing.Carrier.mk
      ((1 : Circle) * signAct 1 1 * ZMod.toCircle ((1 : ZMod 3) * 1)) _ =
    Pairing.Carrier.mk
      (ZMod.toCircle (1 : ZMod 3) * signAct 1 ((1 : Circle) * signAct 1 1 *
        ZMod.toCircle ((0 : ZMod 3) * 0)) * ZMod.toCircle ((0 : ZMod 3) * (1 + 0))) _
  congr 1
  simp [signAct]

/-! ### Phases at fixed momenta -/

/-- **At a momentum fixed by an antiunitary element the phase of a translation commuting with it
is a sign.** -/
theorem phase_real_at_fixed_momentum : ∀ (τ : EquivariantTwist) (g : τ.sym) (n : τ.kernel)
    (x : τ.space), τ.antilinearSign g = -1 → g * n = n * g → τ.act g x = x →
      τ.scalar n x * τ.scalar n x = 1 := by
  intro τ g n x hφ hc hx
  have h := τ.scalar_conj g n x
  rw [hx, hφ] at h
  have hn : (⟨g * n * g⁻¹, τ.normal.conj_mem n n.2 g⟩ : τ.kernel) = n :=
    Subtype.ext (by show g * (n : τ.sym) * g⁻¹ = n; rw [hc, mul_inv_cancel_right])
  rw [hn] at h
  nth_rw 1 [h]
  simp [signAct]

/-! ### Phases that depend on the momentum -/

/-- Translations may act by a phase that depends on the momentum. -/
theorem exists_momentum_phase :
    ∃ (τ : EquivariantTwist) (n : τ.kernel) (E : TwistedBundle τ) (x y : τ.space)
      (v : E.bundle.E x) (w : E.bundle.E y), v ≠ 0 ∧ w ≠ 0 ∧ τ.scalar n x ≠ τ.scalar n y := by
  refine ⟨chainTwist, ⟨(.ofAdd 1, 1), rfl⟩, chainLine, 1, -1, (fun _ => 1 : Fin 1 → ℂ),
    (fun _ => 1 : Fin 1 → ℂ), fun h => one_ne_zero (congrFun h 0),
    fun h => one_ne_zero (congrFun h 0), fun h => ?_⟩
  have h₁ : (1 : Circle) ^ (1 : ℤ) = (-1) ^ (1 : ℤ) := h
  have h₂ := congrArg (fun z : Circle => (z : ℂ)) h₁
  norm_num at h₂

/-- **A chain with time reversal**: over the momentum `z` the unit translation multiplies by `z`,
and time reversal carries the line over `z` to the one over the conjugate momentum. -/
theorem chainLine_translation (z : Circle) (v : Fin 1 → ℂ) :
    chainLine.op (SemidirectProduct.inr (.ofAdd 1, 1) : ChainExt) (x := z) (y := z)
        (zpow_one z).symm v = (z : ℂ) • v ∧
      chainLine.op (SemidirectProduct.inr (1, -1) : ChainExt) (x := z) (y := z⁻¹)
        (zpow_neg_one z).symm v = fun i => starRingEnd ℂ (v i) := by
  constructor
  · show chainOp (SemidirectProduct.inr (.ofAdd 1, 1)) (reverseMomentum 1 z) v = (z : ℂ) • v
    ext i
    simp [chainOp, signConj, reverseMomentum]
  · show chainOp (SemidirectProduct.inr (1, -1)) (reverseMomentum (-1) z) v = _
    ext i
    simp [chainOp, signConj]

/-! ### Clifford modules and difference objects -/

/-- **With one odd linear involution a graded bundle is a bundle of graded modules over the complex
Clifford algebra on one generator.** -/
theorem oddPointTwist_clifford (P : GradedTwistedBundle oddPointTwist (.trivial _)) :
    ∃ γ : P.toTwistedBundle.bundle.E PUnit.unit →ₗ[ℂ] P.toTwistedBundle.bundle.E PUnit.unit,
      (∀ v, γ (γ v) = v) ∧
        ∀ v, γ (P.grading.toFun _ v) = -P.grading.toFun _ (γ v) := by
  let e : oddPointTwist.extension.carrier := SemidirectProduct.inr (-1 : ℤˣ)
  obtain ⟨f, hf⟩ := exists_opEquiv P.toTwistedBundle e (x := PUnit.unit) rfl rfl
  refine ⟨f.toLinearMap, fun v => ?_, fun v => ?_⟩
  · show f (f v) = v
    rw [hf, hf]
    refine (P.toTwistedBundle.op_mul e e (z := PUnit.unit) rfl rfl rfl v).symm.trans ?_
    have key : ∀ (g : oddPointTwist.extension.carrier), g = oddPointTwist.extension.ext.inl 1 →
        ∀ (h : PUnit.unit = oddPointTwist.act (oddPointTwist.extension.ext.rightHom g) PUnit.unit)
          v, P.toTwistedBundle.op g h v = v := by
      rintro _ rfl h v
      rw [P.toTwistedBundle.op_inl]
      exact one_smul ℂ v
    refine key _ (SemidirectProduct.ext ?_ ?_) _ v
    · show (1 : Circle) * signAut (1 : ℤˣ →* ℤˣ) (-1) 1 = 1
      simp
    · show (-1 : ℤˣ) * -1 = 1
      decide
  · show f _ = _
    rw [hf, P.grading.op_toFun e rfl v]
    show ((((-1 : ℤˣ)) : ℤ) : ℂ) • _ = _
    simp [hf]

/-- **A difference object of degree one gives a triple**: two Clifford actions on `ℂⁿ` that share
the first generator are the two gradations of a twisted bundle on which that generator is the odd
symmetry. -/
theorem triple_of_clifford (n : ℕ) (u η θ : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ v, u (u v) = v) (hη : ∀ v, η (η v) = v) (hθ : ∀ v, θ (θ v) = v)
    (huη : ∀ v, u (η v) = -η (u v)) (huθ : ∀ v, u (θ v) = -θ (u v)) :
    ∃ (E : TwistedBundle oddPointTwist)
      (f : (Fin n → ℂ) ≃ₗ[ℂ] E.bundle.E PUnit.unit) (P Q : E.Gradation),
      (∀ v, P.toFun _ (f v) = f (η v)) ∧ (∀ v, Q.toFun _ (f v) = f (θ v)) ∧
        ∀ v, E.op (SemidirectProduct.inr (-1 : ℤˣ)) (x := PUnit.unit) (y := PUnit.unit) rfl (f v) =
          f (u v) := by
  refine ⟨pointBundle n u hu, LinearEquiv.refl ℂ (Fin n → ℂ), oddPointGradation n u hu η hη huη,
    oddPointGradation n u hu θ hθ huθ, fun _ => rfl, fun _ => rfl, fun v => ?_⟩
  show pointOp u (SemidirectProduct.inr (-1 : ℤˣ)) v = u v
  simp [pointOp]

/-- **Over every space, graded twisted bundles for an odd trivial symmetry of order two are the
bundles of graded modules over the Clifford algebra on one generator**: a vector bundle with two
continuous anticommuting involutions, the grading and the action of the generator, which determines
the whole action. -/
theorem oddSpaceTwist_clifford : ∀ (X : Type) [TopologicalSpace X],
    (∀ P : OddGraded X, ∃ γ : ∀ x, FibreEnd P.toTwistedBundle x,
      IsCliffordModule P.toTwistedBundle.bundle P.grading.toFun γ ∧
      ∀ (e : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (x : X) (v : P.toTwistedBundle.bundle.E x),
        P.toTwistedBundle.op e (x := x) (y := x) rfl v =
          ((e.left : Circle) : ℂ) • (if e.right = 1 then v else γ x v)) ∧
    ∀ (ξ : ComplexVectorBundle X) (η γ : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x), IsCliffordModule ξ η γ →
      ∃ (P : OddGraded X) (f : FibreIso ξ.E P.toTwistedBundle),
        IsTotalIso ℂ P.toTwistedBundle f ∧ (∀ x v, P.grading.toFun x (f x v) = f x (η x v)) ∧
        ∀ x v, P.toTwistedBundle.op (SemidirectProduct.inr (-1 : ℤˣ) :
            Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (x := x) (y := x) rfl (f x v) = f x (γ x v) := by
  intro X _
  refine ⟨fun P => ?_, fun ξ η γ h => ?_⟩
  · let u : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ := SemidirectProduct.inr (-1 : ℤˣ)
    let γ : ∀ x : X, P.toTwistedBundle.bundle.E x →ₗ[ℂ] P.toTwistedBundle.bundle.E x := fun x =>
      { toFun := P.toTwistedBundle.op u (x := x) (y := x) rfl
        map_add' := map_add _
        map_smul' := fun a v => by
          refine ((P.toTwistedBundle.op u (x := x) (y := x) rfl).map_smulₛₗ a v).trans ?_
          show signConj 1 a • _ = _
          simp [signConj] }
    have key : ∀ (g : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (z : Circle),
        g = (oddSpaceTwist X).extension.ext.inl z → ∀ (x : X) v,
          P.toTwistedBundle.op g (x := x) (y := x) rfl v = (z : ℂ) • v := by
      rintro _ z rfl x v
      exact P.toTwistedBundle.op_inl z (x := x) rfl v
    have hodd : ∀ (g : Circle ⋊[signAut (1 : ℤˣ →* ℤˣ)] ℤˣ) (z : Circle),
        g = SemidirectProduct.inl z * u → ∀ (x : X) v,
          P.toTwistedBundle.op g (x := x) (y := x) rfl v = (z : ℂ) • γ x v := by
      rintro _ z rfl x v
      exact (P.toTwistedBundle.op_mul _ u (x := x) (y := x) (z := x) rfl rfl rfl v).trans
        (key _ z rfl x _)
    refine ⟨γ, ⟨P.grading.continuous_toFun, P.toTwistedBundle.continuous_op u,
      P.grading.toFun_toFun, fun x v => ?_, fun x v => ?_⟩, fun e x v => ?_⟩
    · refine (P.toTwistedBundle.op_mul u u (x := x) (y := x) (z := x) rfl rfl rfl v).symm.trans ?_
      refine (key _ 1 (SemidirectProduct.ext ?_ ?_) x v).trans (one_smul ℂ v)
      · show (1 : Circle) * signAut (1 : ℤˣ →* ℤˣ) (-1) 1 = 1
        simp
      · show (-1 : ℤˣ) * -1 = 1
        decide
    · refine (P.grading.op_toFun u (x := x) (y := x) rfl v).trans ?_
      show (((-1 : ℤˣ) : ℤ) : ℂ) • _ = _
      simp [γ]
    · rcases Int.units_eq_one_or e.right with hg | hg
      · rw [if_pos hg]
        exact key e e.left (SemidirectProduct.ext rfl hg) x v
      · rw [if_neg (by rw [hg]; decide)]
        refine hodd e e.left (SemidirectProduct.ext ?_ ?_) x v
        · show e.left = e.left * signAut (1 : ℤˣ →* ℤˣ) 1 1
          simp
        · show e.right = 1 * -1
          rw [hg, one_mul]
  · refine ⟨cliffordGraded h, fun x => LinearEquiv.refl ℂ (ξ.E x), (Homeomorph.refl _).isHomeomorph,
      fun x v => rfl, fun x v => ?_⟩
    show cliffordOp γ (SemidirectProduct.inr (-1 : ℤˣ)) (x := x) (y := x) rfl v = γ x v
    rw [cliffordOp_self]
    simp

/-! ### Bundles twisted by algebras -/

section

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℂ F E]

/-- **Bundles twisted by algebras**: over every space the bundles twisted, in the sense of Donovan
and Karoubi, by the trivial bundle of Clifford algebras on one generator are the graded twisted
bundles for an odd symmetry of order two that acts trivially, the generator acting as this
symmetry. -/
theorem twistedVectorBundle_clifford [FiniteDimensional ℂ F] :
    (∀ T : TwistedVectorBundle (Fin 2 → ℂ) (Trivial X (Fin 2 → ℂ)) (cliffordLine X) F E,
      ∃ (P : OddGraded X) (f : FibreIso E P.toTwistedBundle),
        IsTotalIso F P.toTwistedBundle f ∧ IsTwistedForm (fun _ _ => rfl) cliffordUnit T P f) ∧
    ∀ (P : OddGraded X) (f : FibreIso E P.toTwistedBundle), IsTotalIso F P.toTwistedBundle f →
      ∃ T : TwistedVectorBundle (Fin 2 → ℂ) (Trivial X (Fin 2 → ℂ)) (cliffordLine X) F E,
        IsTwistedForm (fun _ _ => rfl) cliffordUnit T P f := by
  have hu : ∀ z : Circle, cliffordUnit (SemidirectProduct.inl z) =
      algebraMap ℂ (Fin 2 → ℂ) (z : ℂ) := fun z => by
    show (z : ℂ) • (if (1 : ℤˣ) = 1 then (1 : Fin 2 → ℂ) else _) = _
    rw [if_pos rfl, Algebra.algebraMap_eq_smul_one]
  obtain ⟨b, hb⟩ := exists_cliffordBasis
  exact ⟨GroupAlgebra.exists_graded_of_algebra (τ := oddSpaceTwist X) (fun _ => rfl)
      (fun _ _ => rfl) rfl cliffordUnit hu exchange exchange.left_inv exchange_cliffordUnit,
    GroupAlgebra.exists_algebra_of_graded (τ := oddSpaceTwist X) (fun _ => rfl) (fun _ _ => rfl)
      cliffordUnit hu b (fun g => ⟨SemidirectProduct.inr g, rfl, hb g⟩) exchange exchange.left_inv
      exchange_cliffordUnit⟩

end

/-! ### Values over a point with a class -/

attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

open FreeFermion in
/-- For the group of a real class acting on a point the group of triples is `π₀ (R_s)`: `ℤ` for
`s = 0, 4`, `ℤ/2` for `s = 1, 2` and zero otherwise. -/
theorem karoubiK_point_real : ∀ {σ : LatticeSymmetry 0} {L : CartanLabel} {s : ZMod 8},
    σ.IsProductWithClass L → L.degree = Sum.inl s →
    ((s = 0 ∨ s = 4) → Nonempty (KaroubiK σ.twist ≃+ ℤ)) ∧
    ((s = 1 ∨ s = 2) → Nonempty (KaroubiK σ.twist ≃+ ZMod 2)) ∧
    ((s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7) → Subsingleton (KaroubiK σ.twist)) := by
  intro σ L s h hs
  obtain ⟨-, ⟨b⟩, -⟩ := LatticeSymmetry.karoubiK_classGroups_real h hs
  let G := fun j : Fin 1 =>
    higherKR (s - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _)
  let ev : ((j : Fin 1) → Fin (Nat.choose 0 j) → G j) ≃+ G 0 :=
    { toFun := fun f => f 0 ⟨0, Nat.one_pos⟩
      invFun := fun g j _ => Fin.fin_one_eq_zero j ▸ g
      left_inv := fun f => funext fun j => funext fun k => by
        obtain rfl := Fin.fin_one_eq_zero j
        obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨e⟩ := nonempty_higherKR_point (s - (((0 : Fin 1) : ℕ) : ZMod 8)).val
  have hq : (((s - (((0 : Fin 1) : ℕ) : ZMod 8)).val : ℕ) : ZMod 8) = s := by
    rw [ZMod.natCast_zmod_val]; simp
  rw [hq] at e
  have g := (b.trans ev).trans e
  refine ⟨fun hk => ((pointPhases_realClass s).1 hk).map g.trans,
    fun hk => ((pointPhases_realClass s).2.1 hk).map g.trans, fun hk => ?_⟩
  have := (pointPhases_realClass s).2.2 hk
  exact g.toEquiv.subsingleton

open FreeFermion in
/-- For the group of a complex class acting on a point the group of triples is `π₀ (C_s)`: `ℤ` for
`s = 0` and zero for `s = 1`. -/
theorem karoubiK_point_complex : ∀ {σ : LatticeSymmetry 0} {L : CartanLabel} {s : ZMod 2},
    σ.IsProductWithClass L → L.degree = Sum.inr s →
    (s = 0 → Nonempty (KaroubiK σ.twist ≃+ ℤ)) ∧ (s = 1 → Subsingleton (KaroubiK σ.twist)) := by
  intro σ L s h hs
  obtain ⟨-, ⟨b⟩, -⟩ := LatticeSymmetry.karoubiK_classGroups_complex h hs
  let G := fun j : Fin 1 => higherK (s - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅
  let ev : ((j : Fin 1) → Fin (Nat.choose 0 j) → G j) ≃+ G 0 :=
    { toFun := fun f => f 0 ⟨0, Nat.one_pos⟩
      invFun := fun g j _ => Fin.fin_one_eq_zero j ▸ g
      left_inv := fun f => funext fun j => funext fun k => by
        obtain rfl := Fin.fin_one_eq_zero j
        obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨e⟩ := nonempty_higherK_point (s - (((0 : Fin 1) : ℕ) : ZMod 2)).val
  have hq : (((s - (((0 : Fin 1) : ℕ) : ZMod 2)).val : ℕ) : ZMod 2) = s := by
    rw [ZMod.natCast_zmod_val]; simp
  rw [hq] at e
  have g := (b.trans ev).trans e
  refine ⟨fun hk => ((pointPhases_complexClass s).1 hk).map g.trans, fun hk => ?_⟩
  have := (pointPhases_complexClass s).2 hk
  exact g.toEquiv.subsingleton

/-- **Over the momenta of a plane the group of triples is not that of a point**: it is `ℤ × ℤ` for
class A, by the rank and the Chern number, and `ℤ × ℤ/2` for class AII, where the second invariant
is that of quantum spin Hall insulators. -/
theorem karoubiK_plane : ∀ {σ : LatticeSymmetry 2},
    (σ.IsProductWithClass .A → Nonempty (KaroubiK σ.twist ≃+ ℤ × ℤ)) ∧
    (σ.IsProductWithClass (.real .AII) → Nonempty (KaroubiK σ.twist ≃+ ℤ × ZMod 2)) :=
  ⟨LatticeSymmetry.karoubiK_plane_A, LatticeSymmetry.karoubiK_plane_AII⟩

/-- **If no element is odd, every class is that of a graded bundle**, over a compact Hausdorff
space. -/
theorem exists_ofGraded_eq : ∀ {τ : EquivariantTwist} [CompactSpace τ.space] [T2Space τ.space]
    [τ.kernel.FiniteIndex], τ.paritySign = 1 → ∀ a : KaroubiK τ, ∃ P, KaroubiK.ofGraded P = a := by
  intro τ _ _ _ hc a
  have := Fintype.ofFinite (τ.sym ⧸ τ.kernel)
  obtain ⟨κ, hκ, -⟩ := FreedMooreK.existsUnique_karoubiK_addEquiv hc
  obtain ⟨P, hP⟩ := Supplements.exists_mk_eq (κ.symm a)
  exact ⟨P, by rw [← hκ, hP, κ.apply_symm_apply]⟩

/-- **The winding number**: for a chain of class AIII, whose chiral symmetry is odd, the group of
triples is `ℤ`. -/
theorem karoubiK_chiral_chain : ∀ {σ : LatticeSymmetry 1}, σ.IsProductWithClass .AIII →
    Nonempty (KaroubiK σ.twist ≃+ ℤ) :=
  LatticeSymmetry.karoubiK_line_AIII

section Classes

variable {τ : EquivariantTwist}

/-- The class of a graded bundle in twisted K-theory is additive. -/
theorem ofGraded_add {P Q R : GradedTwistedBundle τ (.trivial τ)} (h : P.IsDirectSum Q R) :
    KaroubiK.ofGraded P = .ofGraded Q + .ofGraded R :=
  let ⟨f, hf, hg, _⟩ := h
  KaroubiK.mk_sum ⟨f, hf, hg, fun x v => by
    simp only [TwistedBundle.Gradation.neg_toFun, map_neg, hg]; rfl⟩

/-- The opposite gradation has the negative class. -/
theorem ofGraded_neg {E : TwistedBundle τ} (γ : E.Gradation) :
    KaroubiK.ofGraded (.ofGradation (-γ)) = -KaroubiK.ofGraded (.ofGradation γ) := by
  refine Eq.trans ?_ (KaroubiK.mk_swap ⟨E, γ, -γ⟩)
  exact congrArg (fun η => KaroubiK.mk ⟨E, -γ, η⟩)
    (TwistedBundle.Gradation.ext_toFun fun x v => neg_neg _)

/-- **Differences of classes**: if all vectors of `E` and `F` are even for `γ` and `η`, then `E` is
the even part of the graded bundle `P`, `F` the odd part, and the class of `P` is the difference. -/
theorem ofGraded_eq_sub {P : GradedTwistedBundle τ (.trivial τ)} {E F : TwistedBundle τ}
    {γ : E.Gradation} {η : F.Gradation}
    (h : P.IsDirectSum (.ofGradation γ) (.ofGradation (-η))) :
    KaroubiK.ofGraded P = .ofGraded (.ofGradation γ) - .ofGraded (.ofGradation η) := by
  rw [ofGraded_add h, ofGraded_neg, sub_eq_add_neg]

/-- The class vanishes if another gradation anticommutes with the first. -/
theorem ofGraded_eq_zero {E : TwistedBundle τ} {γ η : E.Gradation}
    (h : ∀ x v, γ.toFun x (η.toFun x v) = -η.toFun x (γ.toFun x v)) :
    KaroubiK.ofGraded (.ofGradation γ) = 0 :=
  KaroubiK.mk_neg_eq_zero h

/-- At a point the class has twice the trace of the gradation. -/
theorem traceAt_ofGraded (P : GradedTwistedBundle τ (.trivial τ)) (x : τ.space) :
    KaroubiK.traceAt x (.ofGraded P) = 2 * LinearMap.trace ℂ _ (P.grading.toFun x) := by
  refine (KaroubiK.traceAt_mk x _).trans ?_
  rw [show (-P.grading).toFun x = -P.grading.toFun x from rfl, map_neg, sub_neg_eq_add, two_mul]

end Classes

/-! ### Odd automorphisms -/

/-- An odd element that fixes a point makes the rank there even. -/
theorem two_dvd_finrank {τ : EquivariantTwist} {E : TwistedBundle τ} (η : E.Gradation)
    (e : τ.extension.carrier) {x : τ.space} (h : x = τ.act (τ.extension.ext.rightHom e) x)
    (hc : τ.paritySign (τ.extension.ext.rightHom e) = -1) :
    2 ∣ Module.finrank ℂ (E.bundle.E x) := by
  obtain ⟨k, hk⟩ := gradation_trace_parity η x
  have h₁ := op_trace E e h (η.toFun x) (-η.toFun x) fun v => by
    rw [LinearMap.neg_apply, (gradation_parity η e h v).2 hc]
  rw [map_neg, hk] at h₁
  have h₂ : signConj (τ.antilinearSign (τ.extension.ext.rightHom e))
      ((Module.finrank ℂ (E.bundle.E x) : ℂ) - 2 * (k : ℂ)) =
        (Module.finrank ℂ (E.bundle.E x) : ℂ) - 2 * (k : ℂ) := by
    rcases Int.units_eq_one_or (τ.antilinearSign (τ.extension.ext.rightHom e)) with hs | hs <;>
      simp [hs, signConj, show starRingEnd ℂ 2 = 2 from map_ofNat _ 2]
  rw [h₂] at h₁
  have h₃ := sub_eq_zero.1 (CharZero.neg_eq_self_iff.1 h₁)
  exact ⟨k, mod_cast h₃⟩

/-- **Bands come in fours**: where an odd antilinear element of square `1` fixes a point, two
anticommuting gradations need a rank divisible by four. -/
theorem four_dvd_finrank_of_anticommute : ∀ {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)) (q : P.toTwistedBundle.Gradation),
    (∀ x v, q.toFun x (P.grading.toFun x v) = -P.grading.toFun x (q.toFun x v)) →
      ∀ (e : τ.extension.carrier) (x : τ.space), e * e = 1 →
        τ.antilinearSign (τ.extension.ext.rightHom e) = -1 →
        τ.paritySign (τ.extension.ext.rightHom e) = -1 →
        x = τ.act (τ.extension.ext.rightHom e) x →
          4 ∣ Module.finrank ℂ (P.toTwistedBundle.bundle.E x) := by
  intro τ P q hq e x he hφ hc hx
  have := fibre_finite P.toTwistedBundle x
  let V := P.toTwistedBundle.bundle.E x
  let η : V →ₗ[ℂ] V := P.grading.toFun x
  let s : V →ₗ[ℂ] V := q.toFun x
  let C : V →ₛₗ[starRingEnd ℂ] V := antilinearOp P.toTwistedBundle e hφ hx
  have hss : ∀ v, s (s v) = v := q.toFun_toFun x
  have hsη : ∀ v, s (η v) = -η (s v) := hq x
  have hCη : ∀ v, C (η v) = -η (C v) := antilinearOp_gradation P.grading hφ hc hx
  let p := LinearMap.ker (η - LinearMap.id)
  let n := LinearMap.ker (η + LinearMap.id)
  have hp : ∀ {v}, v ∈ p ↔ η v = v := fun {v} => LinearMap.mem_ker.trans sub_eq_zero
  have hn : ∀ {v}, v ∈ n ↔ η v = -v := fun {v} => LinearMap.mem_ker.trans add_eq_zero_iff_eq_neg
  have hpn : ∀ v ∈ p, s v ∈ n := fun v hv => hn.2 (by
    have h := hsη v
    rw [hp.1 hv] at h
    exact neg_eq_iff_eq_neg.1 h.symm)
  have hnp : ∀ v ∈ n, s v ∈ p := fun v hv => hp.2 (by
    have h := hsη v
    rw [hn.1 hv, map_neg, neg_inj] at h
    exact h.symm)
  have hCp : ∀ v ∈ n, C v ∈ p := fun v hv => hp.2 (by
    have h := hCη v
    rw [hn.1 hv, map_neg, neg_inj] at h
    exact h.symm)
  have hpc : IsCompl p n := by
    refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    · have h : (2 : ℂ) • v = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.2 ((hp.1 h1).symm.trans (hn.1 h2))
      exact (smul_eq_zero.1 h).resolve_left two_ne_zero
    · intro v _
      have hv : (2⁻¹ : ℂ) • (v + η v) + (2⁻¹ : ℂ) • (v - η v) = v := by module
      have hηη : η (η v) = v := P.grading.toFun_toFun x v
      rw [← hv]
      refine Submodule.add_mem_sup (hp.2 ?_) (hn.2 ?_)
      · rw [map_smul, map_add, hηη, add_comm]
      · rw [map_smul, map_sub, hηη, ← smul_neg, neg_sub]
  let E : p ≃ₗ[ℂ] n :=
    .ofLinearMap (s.restrict hpn) (s.restrict hnp) (LinearMap.ext fun v => Subtype.ext (hss v))
      (LinearMap.ext fun v => Subtype.ext (hss v))
  let J : p →ₛₗ[starRingEnd ℂ] p :=
    { toFun := fun v => ⟨C (s v), hCp _ (hpn v v.2)⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun a v => Subtype.ext (by simp [LinearMap.map_smulₛₗ]) }
  have hJ : ∀ v, J (J v) = -v := fun v => Subtype.ext (by
    show C (s (C (s v))) = -(v : V)
    rw [show C (s (C (s v))) = -s (C (C (s v))) from antilinearOp_gradation q hφ hc hx _,
      show C (C (s v)) = s v from antilinearOp_sq _ he hφ hx _, hss])
  obtain ⟨k, hk⟩ := even_finrank_of_sq_neg J hJ
  have h := Submodule.finrank_add_eq_of_isCompl hpc
  rw [← E.finrank_eq, hk] at h
  exact ⟨k, h.symm.trans (by ring)⟩

/-- The particle-hole plane has an odd automorphism of square `-1`, a quarter turn. -/
theorem particleHole_hasOdd :
    ∃ q : ∀ x, particleHole.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
        particleHole.toTwistedBundle.bundle.E x,
      IsContinuous particleHole.toTwistedBundle (fun x => q x) ∧
      IsContinuous particleHole.toTwistedBundle (fun x => (q x).symm) ∧
      (∀ x v, q x (q x v) = -v) ∧ IsOddMap particleHole (fun x => q x) ∧
      MeetsAction particleHole.toTwistedBundle particleHoleTwist.paritySign fun x => q x := by
  have hi := trivial_isInducing 2
  have hc (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : Continuous fun p : TotalSpace ℂ
      (ComplexVectorBundle.trivial 2 : ComplexVectorBundle PUnit.{1}).E =>
      (⟨p.proj, f (p.snd : Fin 2 → ℂ)⟩ :
        TotalSpace ℂ (ComplexVectorBundle.trivial 2 : ComplexVectorBundle PUnit.{1}).E) :=
    hi.continuous_iff.2 ((continuous_fst.comp hi.continuous).prodMk
      ((LinearMap.continuous_of_finiteDimensional f).comp (continuous_snd.comp hi.continuous)))
  refine ⟨fun _ => quarterTurn, hc quarterTurn.toLinearMap, hc quarterTurn.symm.toLinearMap,
    fun x (v : Fin 2 → ℂ) => ?_, fun x (v : Fin 2 → ℂ) => ?_, fun e {x y} h (v : Fin 2 → ℂ) => ?_⟩
  · show quarterTurn (quarterTurn v) = -v
    ext i; fin_cases i <;> simp [quarterTurn]
  · show quarterTurn (diagSign v) = -diagSign (quarterTurn v)
    ext i; fin_cases i <;> simp [quarterTurn, diagSign_apply]
  · show particleHoleOp e (quarterTurn v) =
      ((((e : RealExt).right : ℤˣ) : ℤ) : ℂ) • quarterTurn (particleHoleOp e v)
    rcases Int.units_eq_one_or (e : RealExt).right with hg | hg <;>
      ext i <;> fin_cases i <;> simp [particleHoleOp, hg, quarterTurn]

/-- **An odd automorphism of square `-1` does not give an odd gradation**, even if it meets the
elements of the group with their sign: the quarter turn of the particle-hole plane, whose rank is
not divisible by four. -/
theorem exists_sq_neg_not_exists_gradation : ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ))
      (q : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x),
      Continuous (fun p : TotalSpace ℂ P.toTwistedBundle.bundle.E =>
        (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, q x (q x v) = -v) ∧
      (∀ x v, q x (P.grading.toFun x v) = -P.grading.toFun x (q x v)) ∧
      (∀ (e : τ.extension.carrier) {x y : τ.space}
        (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.toTwistedBundle.bundle.E x),
        P.toTwistedBundle.op e h (q x v) =
          ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
            q y (P.toTwistedBundle.op e h v)) ∧
      ¬ ∃ r : P.toTwistedBundle.Gradation,
        ∀ x v, r.toFun x (P.grading.toFun x v) = -P.grading.toFun x (r.toFun x v) := by
  obtain ⟨q, hc, -, hs, hg, ho⟩ := particleHole_hasOdd
  refine ⟨particleHoleTwist, particleHole, q, hc, hs, hg, ho, fun ⟨r, hr⟩ => ?_⟩
  let e : particleHoleTwist.extension.carrier := (SemidirectProduct.inr (-1 : ℤˣ) : RealExt)
  obtain ⟨k, hk⟩ := four_dvd_finrank_of_anticommute particleHole r hr e PUnit.unit
    ((map_mul _ _ _).symm.trans (map_one _)) rfl rfl rfl
  have h₂ : Module.finrank ℂ (particleHole.bundle.E PUnit.unit) = 2 :=
    Module.finrank_fin_fun ℂ
  have h₄ : 4 * k = 2 := hk.symm.trans h₂
  omega

/-- **If no element is odd, any odd automorphism will do**: it gives one of square one. -/
theorem hasOddAutomorphism_of_odd : ∀ {τ : EquivariantTwist}
    (P : GradedTwistedBundle τ (.trivial τ)), τ.paritySign = 1 →
    ∀ q : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x,
      IsContinuous P.toTwistedBundle (fun x => q x) →
      IsContinuous P.toTwistedBundle (fun x => (q x).symm) → IsOddMap P (fun x => q x) →
      MeetsAction P.toTwistedBundle 1 (fun x => q x) →
      ∃ r : P.toTwistedBundle.Gradation,
        ∀ x v, r.toFun x (P.grading.toFun x v) = -P.grading.toFun x (r.toFun x v) :=
  fun _ hτ q hc hc' hg ho =>
    have ⟨r, hr⟩ := AdditionalLemmas.exists_gradation_of_odd hτ q hc hc' hg fun e _ _ h v =>
      (ho e h v).trans (by simp)
    ⟨r, hr⟩

/-- **The action of the group is not that of an algebra**: some graded twisted bundle has an element
that acts on a fibre as no element of any complex algebra does. -/
theorem exists_not_algebra_action :
    ∃ (τ : EquivariantTwist) (P : GradedTwistedBundle τ (.trivial τ)) (e : τ.extension.carrier)
      (x : τ.space)
      (h : x = τ.act (τ.extension.ext.rightHom e) x),
      ∀ (A : Type) [Ring A] [Algebra ℂ A]
        (ρ : A →ₐ[ℂ] Module.End ℂ (P.toTwistedBundle.bundle.E x)) (a : A),
        ∃ w, ρ a w ≠ P.toTwistedBundle.op e h w :=
  ⟨_, particleHole, (SemidirectProduct.inr (-1 : ℤˣ) : RealExt), PUnit.unit, rfl, fun _ _ _ ρ a =>
    exists_op_ne particleHole.toTwistedBundle (SemidirectProduct.inr (-1 : ℤˣ) : RealExt) rfl rfl
      (v := (fun _ => 1 : Fin 2 → ℂ)) (fun h => one_ne_zero (congrFun h 0)) ρ a⟩

/-! ### Actions of the extended group on the total space -/

/-- **Twisted bundles as actions**: where no element is odd and no phase is prescribed, the graded
twisted bundles without odd vectors are the vector bundles with an action of the extended group on
the total space that covers the action on the space, is scalar on the circle, and is linear or
conjugate-linear on the fibres by `φ`. -/
theorem exists_even_iff_action {τ : EquivariantTwist} (hc : ∀ g, τ.paritySign g = 1)
    (hN : τ.kernel = ⊥) (ξ : ComplexVectorBundle τ.space)
    (a : τ.extension.carrier → TotalSpace ℂ ξ.E → TotalSpace ℂ ξ.E) :
    (∃ (P : GradedTwistedBundle τ (.trivial τ)) (f : FibreIso ξ.E P.toTwistedBundle),
      IsTotalIso ℂ P.toTwistedBundle f ∧ (∀ x v, P.grading.toFun x v = v) ∧
      ∀ e {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x) v,
        a e ⟨x, v⟩ = ⟨y, (f y).symm (P.toTwistedBundle.op e h (f x v))⟩) ↔ IsTotalAction ξ a := by
  refine (exists_congr fun P => exists_congr fun f => and_congr_right fun _ => and_congr_left'
    ⟨fun h x v => h x _, fun h x v => ?_⟩).trans
    ((GroupAlgebra.exists_iff_action ξ (fun _ => LinearMap.id) a).trans
      ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ => ⟨h₁, h₂, fun e x => (h₃ e x).imp fun _ hL v => (hL v).1, h₄⟩,
        fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun e x => (h₃ e x).imp fun L hL v => ⟨hL v, ?_⟩, h₄,
          fun n x v => ?_, continuous_id, fun _ _ => rfl⟩⟩)
  · exact (congrArg _ ((f x).apply_symm_apply v).symm).trans
      ((h x ((f x).symm v)).trans ((f x).apply_symm_apply v))
  · rw [hc]
    exact (hL v).trans (congrArg (TotalSpace.mk _) (by simp : L v = (((1 : ℤˣ) : ℤ) : ℂ) • L v))
  · rw [(GroupAlgebra.lift_eq_one hN n x).1, (GroupAlgebra.lift_eq_one hN n x).2,
      ← map_one τ.extension.ext.inl]
    exact h₄ 1 x v

/-- **Moore and Segal's twisted equivariant bundles**: where no element is antilinear, each element
acts by linear maps between the fibres. -/
theorem action_linear {τ : EquivariantTwist} (hφ : ∀ g, τ.antilinearSign g = 1)
    {ξ : ComplexVectorBundle τ.space}
    {a : τ.extension.carrier → TotalSpace ℂ ξ.E → TotalSpace ℂ ξ.E} (h : IsTotalAction ξ a)
    (e : τ.extension.carrier) (x : τ.space) :
    ∃ L : ξ.E x →ₗ[ℂ] ξ.E (τ.act (τ.extension.ext.rightHom e) x), ∀ v, a e ⟨x, v⟩ = ⟨_, L v⟩ := by
  obtain ⟨L, hL⟩ := h.semilinear e x
  have hs : signConj (τ.antilinearSign (τ.extension.ext.rightHom e)) = .id ℂ := by rw [hφ]; rfl
  exact ⟨⟨⟨L, map_add L⟩, fun c v => (L.map_smulₛₗ c v).trans
    (congrArg (fun σ : ℂ →+* ℂ => σ c • L v) hs)⟩, hL⟩

/-! ### Twisted group algebras -/

/-- **Bundles twisted by algebras, for every finite group**: where the group acts trivially on the
space and no element is antilinear, the graded twisted bundles are the vector bundles twisted, in
the sense of Donovan and Karoubi, by one bundle of graded algebras. Its fibre is the twisted group
algebra: the images of the extended group span it, and its dimension is the order of the group. -/
theorem twistedVectorBundle_groupAlgebra {τ : EquivariantTwist} [Finite τ.sym]
    (hφ : τ.antilinearSign = 1) (hact : ∀ g x, τ.act g x = x) (hN : τ.kernel = ⊥) :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A)
      (G : Bundle.GradedAlgebraBundle A (Trivial τ.space A)) (u : τ.extension.carrier →* A),
      Module.finrank ℂ A = Nat.card τ.sym ∧ Submodule.span ℂ (Set.range u) = ⊤ ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
        (E : τ.space → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
        [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
        [VectorBundle ℂ F E],
        (∀ T : TwistedVectorBundle A (Trivial τ.space A) G F E,
          ∃ (P : GradedTwistedBundle τ (.trivial τ)) (f : FibreIso E P.toTwistedBundle),
            IsTotalIso F P.toTwistedBundle f ∧ IsTwistedForm hact u T P f) ∧
        ∀ (P : GradedTwistedBundle τ (.trivial τ)) (f : FibreIso E P.toTwistedBundle),
          IsTotalIso F P.toTwistedBundle f →
          ∃ T : TwistedVectorBundle A (Trivial τ.space A) G F E, IsTwistedForm hact u T P f := by
  have hφ g : τ.antilinearSign g = 1 := by rw [hφ]; rfl
  obtain ⟨A, _, _, u, b, α, hu, hb, hα, hαu⟩ := GroupAlgebra.exists_groupAlgebra hφ
  have : FiniteDimensional ℂ A := Module.Finite.of_basis b
  refine ⟨A, _, _, GroupAlgebra.trivialAlgebra τ.space α hα, u,
    (Module.finrank_eq_nat_card_basis b), top_le_iff.1 ?_, fun F _ _ _ E _ _ _ _ _ _ =>
    ⟨GroupAlgebra.exists_graded_of_algebra hφ hact hN u hu α hα hαu,
      GroupAlgebra.exists_algebra_of_graded hφ hact u hu b hb α hα hαu⟩⟩
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨e, -, he⟩ := hb g
  exact ⟨e, he.symm⟩

/-! ### Bundles of graded algebras -/

section Algebras

variable {τ : EquivariantTwist}

/-- An element of the group carries a scalar of one algebra to the same scalar of the other, or to
its conjugate if the element is antilinear. -/
theorem algebra_scalar : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (g : τ.sym) {x y : τ.space}
    (h : y = τ.act g x) (z : ℂ),
    A.act g h (algebraMap ℂ _ z) = algebraMap ℂ _ (signConj (τ.antilinearSign g) z) := by
  intro τ A g x y h z
  rw [Algebra.algebraMap_eq_smul_one, A.act_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The inverse of an element acts by the inverse isomorphisms. -/
theorem algebra_inverse : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (g : τ.sym) {x y : τ.space}
    (h : y = τ.act g x) (h' : x = τ.act g⁻¹ y) (a : (A.fiber x).carrier),
    A.act g⁻¹ h' (A.act g h a) = a := by
  intro τ A g x y h h' a
  have h'' : x = τ.act (g⁻¹ * g) x := by rw [inv_mul_cancel, τ.act_one]
  rw [← A.act_mul g⁻¹ g h h' h'']
  exact A.act_kernel _ (by rw [inv_mul_cancel]; exact τ.kernel.one_mem) h'' a

/-- The action on the algebras factors through the quotient by the distinguished subgroup. -/
theorem algebra_quotient : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (g : τ.sym) (n : τ.kernel)
    {x y : τ.space} (h : y = τ.act g x) (h' : y = τ.act (g * n) x) (a : (A.fiber x).carrier),
    A.act (g * n) h' a = A.act g h a := by
  intro τ A g n x y h h' a
  rw [A.act_mul g n (τ.act_kernel n n.2 x).symm h h', A.act_kernel n n.2]

/-- An element of one algebra has the degree of its image. -/
theorem algebra_degree : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (g : τ.sym) {x y : τ.space}
    (h : y = τ.act g x) (i : ZMod 2) (a : (A.fiber x).carrier),
    A.act g h a ∈ (A.fiber y).grading i ↔ a ∈ (A.fiber x).grading i := by
  intro τ A g x y h i a
  refine ⟨fun ha => ?_, A.act_mem g h i a⟩
  have h' : x = τ.act g⁻¹ y := by rw [h, act_inverse]
  rw [← algebra_inverse A g h h' a]
  exact A.act_mem g⁻¹ h' i _ ha

/-- **The algebras are matrix algebras or these over a Clifford algebra on one generator**: their
dimension is a square or twice a square. -/
theorem algebra_finrank : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (x : τ.space),
    ∃ n : ℕ, n ≠ 0 ∧ (Module.finrank ℂ (A.fiber x).carrier = n ^ 2 ∨
      Module.finrank ℂ (A.fiber x).carrier = 2 * n ^ 2) := by
  intro τ A x
  have hs := A.isCentralSimple x
  let C : BrauerWall.CentralSimpleSuperalgebra ℂ := ⟨(A.fiber x).carrier, (A.fiber x).grading, hs⟩
  have := hs.nontrivial
  rcases Algebra.isSimpleRing_or_exists_odd_central (A.fiber x).grading two_ne_zero hs.simple with
    h | ⟨u, hu, huu, hc⟩
  · obtain ⟨n, hn, 𝒱, _, e, -⟩ :=
      BrauerWall.exists_isomorphic_endGrading_of_isSimpleRing two_ne_zero C h
    refine ⟨n, hn.out, Or.inl (e.toLinearEquiv.finrank_eq.trans ?_)⟩
    rw [Module.finrank_linearMap, Module.finrank_fin_fun, sq]
  · obtain ⟨n, hn, e, -⟩ := BrauerWall.exists_isomorphic_cliffordGrading_tensor C hu huu hc
    refine ⟨n, hn.out, Or.inr (e.toLinearEquiv.finrank_eq.symm.trans ?_)⟩
    rw [← (GradedTensorProduct.of ℂ _ _).finrank_eq, Module.finrank_tensorProduct,
      Module.finrank_linearMap, Module.finrank_fin_fun, sq]
    exact congrArg (· * (n * n)) (QuadraticAlgebra.finrank_eq_two (1 : ℂ) 0)

/-- The trivial bundle of algebras has fibres of dimension one without odd elements. -/
theorem trivial_fiber : ∀ (τ : EquivariantTwist) (x : τ.space),
    Module.finrank ℂ ((AlgebraTwist.trivial τ).fiber x).carrier = 1 ∧
      ((AlgebraTwist.trivial τ).fiber x).grading 1 = ⊥ :=
  fun _ _ => ⟨Module.finrank_self ℂ,
    (if_neg (by decide) : TenfoldWay.pureEvenGrading ℂ ℂ (1 : ZMod 2) = ⊥)⟩

/-- On the trivial bundle of algebras an antilinear element fixes no scalars but the real ones. -/
theorem trivial_act_eq_iff : ∀ (τ : EquivariantTwist) (g : τ.sym), τ.antilinearSign g = -1 →
    ∀ {x : τ.space} (h : x = τ.act g x) (z : ℂ),
      (AlgebraTwist.trivial τ).act g h (algebraMap ℂ _ z) = algebraMap ℂ _ z ↔ z.im = 0 := by
  intro τ g hg x h z
  refine Iff.trans (Iff.of_eq ?_) Complex.conj_eq_iff_im
  change (signConj (τ.antilinearSign g) z = z) = _
  rw [hg]
  rfl

/-- Over the trivial bundle of algebras there is exactly one module structure. -/
theorem module_unique {E : TwistedBundle τ} (γ : E.Gradation)
    (M M' : (AlgebraTwist.trivial τ).ModuleStructure γ) : M = M' := by
  have h : M.smul = M'.smul := funext fun x => AlgHom.ext fun (z : ℂ) =>
    ((M.smul x).commutes z).trans ((M'.smul x).commutes z).symm
  cases M
  cases M'
  congr

/-- **Freed and Moore's bundles**: over the trivial bundle of algebras a graded twisted bundle is a
twisted bundle with a gradation. -/
theorem graded_existsUnique (E : TwistedBundle τ) (γ : E.Gradation) :
    ∃! P : GradedTwistedBundle τ (.trivial τ), P.toTwistedBundle = E ∧ HEq P.grading γ := by
  refine ⟨.ofGradation γ, ⟨rfl, HEq.rfl⟩, ?_⟩
  rintro ⟨E', γ', M, hM⟩ ⟨rfl, h⟩
  obtain rfl := eq_of_heq h
  obtain rfl := module_unique γ' M (.scalars γ')
  rfl

/-- An invertible odd element of the algebra over a point makes the even and the odd part of the
fibre equal in dimension. -/
theorem odd_unit_trace : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ} (P : GradedTwistedBundle τ A)
    {x : τ.space} {a b : (A.fiber x).carrier}, a ∈ (A.fiber x).grading 1 → a * b = 1 → b * a = 1 →
      LinearMap.trace ℂ _ (P.grading.toFun x) = 0 := by
  intro τ A P x a b ha hab hba
  have := fibre_finite P.toTwistedBundle x
  let ρ := P.moduleStructure.smul x
  have h₁ : P.grading.toFun x * ρ a = -(ρ a * P.grading.toFun x) := LinearMap.ext fun v =>
    (P.moduleStructure.toFun_smul x 1 a ha v).trans (by simp [ρ, ZMod.val_one])
  have h₂ : P.grading.toFun x = P.grading.toFun x * ρ a * ρ b := by
    rw [mul_assoc, ← map_mul, hab, map_one, mul_one]
  have h₃ : LinearMap.trace ℂ _ (P.grading.toFun x) = -LinearMap.trace ℂ _ (P.grading.toFun x) := by
    conv_lhs => rw [h₂, h₁, neg_mul, map_neg, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, hba,
      map_one, one_mul]
  exact self_eq_neg.1 h₃

/-- **The character** of the module over the point `g x` is that over `x`, up to conjugation for an
antilinear `g`. -/
theorem module_character : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (P : GradedTwistedBundle τ A) (g : τ.sym) {x y : τ.space} (h : y = τ.act g x)
    (a : (A.fiber x).carrier),
    LinearMap.trace ℂ _ (P.moduleStructure.smul y (A.act g h a)) =
      signConj (τ.antilinearSign g) (LinearMap.trace ℂ _ (P.moduleStructure.smul x a)) := by
  intro τ A P g x y h a
  obtain ⟨e, rfl⟩ := τ.extension.ext.rightHom_surjective g
  exact op_trace P.toTwistedBundle e h _ _ fun v => (P.op_smul e h a v).symm

/-- **The supercharacter**, the trace of the action after the gradation, changes in addition by the
parity of `g`. -/
theorem module_supercharacter : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (P : GradedTwistedBundle τ A) (g : τ.sym) {x y : τ.space} (h : y = τ.act g x)
    (a : (A.fiber x).carrier),
    LinearMap.trace ℂ _ (P.moduleStructure.smul y (A.act g h a) * P.grading.toFun y) =
      ((τ.paritySign g : ℤ) : ℂ) * signConj (τ.antilinearSign g)
        (LinearMap.trace ℂ _ (P.moduleStructure.smul x a * P.grading.toFun x)) := by
  intro τ A P g x y h a
  obtain ⟨e, rfl⟩ := τ.extension.ext.rightHom_surjective g
  have key := op_trace P.toTwistedBundle e h (P.moduleStructure.smul x a * P.grading.toFun x)
    (((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      (P.moduleStructure.smul y (A.act _ h a) * P.grading.toFun y)) fun v => by
    refine Eq.trans ?_ (P.op_smul e h a (P.grading.toFun x v)).symm
    rw [P.grading.op_toFun, map_smul]
    rfl
  rw [← key, map_smul, smul_eq_mul, ← mul_assoc]
  rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hg | hg <;> simp [hg]

/-- **The character of a module over a bundle of algebras is continuous**: along a constant section
of a trivialised bundle of algebras. -/
theorem continuous_character : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (P : GradedTwistedBundle τ A) (c : A.Chart) (a : (A.model c).carrier),
    Continuous fun x : A.dom c =>
      LinearMap.trace ℂ _ (P.moduleStructure.smul x ((A.triv c x x.2).symm a)) :=
  fun P c a => continuous_trace P.toTwistedBundle.bundle _ _ (P.moduleStructure.continuous_smul c a)

/-- So is the supercharacter. -/
theorem continuous_supercharacter : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (P : GradedTwistedBundle τ A) (c : A.Chart) (a : (A.model c).carrier),
    Continuous fun x : A.dom c => LinearMap.trace ℂ _
      (P.moduleStructure.smul x ((A.triv c x x.2).symm a) * P.grading.toFun x) :=
  fun P c a => continuous_trace P.toTwistedBundle.bundle _ _
    ((P.moduleStructure.continuous_smul c a).comp
      ((P.grading.continuous_toFun.comp continuous_subtype_val).subtype_mk fun p => p.2))

/-- The points where an element of the group acts, in given charts, on a given element of the
algebra with a given result, form a closed set. -/
theorem isClosed_act_eq : ∀ {τ : EquivariantTwist} (A : AlgebraTwist τ) (g : τ.sym) (c c' : A.Chart)
    (a : (A.model c).carrier) (b : (A.model c').carrier),
    IsClosed {s : {s : τ.space // s ∈ A.dom c ∧ τ.act g s ∈ A.dom c'} |
      A.triv c' _ s.2.2 (A.act g rfl ((A.triv c _ s.2.1).symm a)) = b} := by
  intro τ A g c c' a b
  have h : ∀ b' : (A.model c').carrier, b' = b ↔ ∀ f : Module.Dual ℂ (A.model c').carrier,
      f b' = f b := fun b' => by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    simp [sub_eq_zero]
  simp only [h, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_eq (A.continuous_act g c c' a f) continuous_const

/-- **A group acting on matrices**: the plane is a module over its endomorphisms, and the element of
order two, which exchanges the coordinates, conjugates them by the exchange. -/
theorem exchangeModule_act (a : Module.End ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) :
    exchangeModule.moduleStructure.smul PUnit.unit a v = a v ∧
      exchangeAlgebra.act (-1 : ℤˣ) (x := PUnit.unit) (y := PUnit.unit) rfl a =
        (swap.toLinearMap ∘ₗ a ∘ₗ swap.toLinearMap : Module.End ℂ (Fin 2 → ℂ)) := by
  refine ⟨rfl, ?_⟩
  show exchangeSign (-1) a = _
  exact LinearMap.ext fun v => by simp [exchangeSign, LinearEquiv.conjAlgEquiv_apply, swap_symm]

/-- **A Clifford algebra with an antilinear element**, which keeps its generator: that exchanges the
even and the odd line of the particle-hole plane. -/
theorem particleHoleClifford_act (v : Fin 2 → ℂ) :
    particleHoleClifford.moduleStructure.smul PUnit.unit (![1, -1] : Fin 2 → ℂ) v = ![v 1, v 0] ∧
      particleHoleClifford.grading.toFun PUnit.unit v = ![v 0, -v 1] ∧
      realClifford.act (-1 : ℤˣ) (x := PUnit.unit) (y := PUnit.unit) rfl (![1, -1] : Fin 2 → ℂ) =
        (![1, -1] : Fin 2 → ℂ) := by
  refine ⟨(cliffordAct_generator _ swap_swap v).trans (swap_apply v), diagSign_apply v, ?_⟩
  show star (![1, -1] : Fin 2 → ℂ) = ![1, -1]
  ext i; fin_cases i <;> simp

end Algebras

/-! ### The sign rule for odd elements -/

section Koszul

variable {τ : EquivariantTwist} (A : AlgebraTwist τ)

/-- The sign rule for odd elements of the group and odd elements of the algebras is a choice of the
action on the algebras: the graded bundles over `koszul A` are those with a structure of
`A`-module that meets the group with this sign. -/
theorem exists_graded_koszul {E : TwistedBundle τ} {γ : E.Gradation} (M : A.ModuleStructure γ) :
    (∃ P : GradedTwistedBundle τ (koszul A), P.toTwistedBundle = E ∧ HEq P.grading γ ∧
      HEq P.moduleStructure.smul M.smul) ↔
      ∀ (e : τ.extension.carrier) {x y : τ.space}
        (h : y = τ.act (τ.extension.ext.rightHom e) x) (i : ZMod 2),
        ∀ a ∈ (A.fiber x).grading i, ∀ v, E.op e h (M.smul x a v) =
          ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) ^ i.val •
            M.smul y (A.act _ h a) (E.op e h v) := by
  constructor
  · rintro ⟨⟨E', γ', M', hM⟩, rfl, hγ, hs⟩ e x y h i a ha v
    obtain rfl := eq_of_heq hγ
    rw [show M.smul = M'.smul from (eq_of_heq hs).symm]
    exact (hM e h a v).trans (congrArg (fun f : Module.End ℂ (E'.bundle.E y) => f (E'.op e h v))
      ((congrArg (M'.smul y) (koszulAct_apply A _ h ha)).trans (map_smul (M'.smul y) _ _)))
  · intro h₂
    refine ⟨⟨E, γ, ⟨M.smul, M.toFun_smul, M.continuous_smul⟩, fun e x y h a v => ?_⟩, rfl,
      HEq.rfl, HEq.rfl⟩
    refine eq_of_homogeneous (f := .mk' (fun a => E.op e h (M.smul x a v)) fun a b => by simp)
      (g := .mk' (fun a => M.smul y (koszulAct A _ h a) (E.op e h v)) fun a b => by simp)
      (fun i a ha => (h₂ e h i a ha v).trans ?_) a
    exact (congrArg (fun f : Module.End ℂ (E.bundle.E y) => f (E.op e h v))
      ((congrArg (M.smul y) (koszulAct_apply A _ h ha)).trans (map_smul (M.smul y) _ _))).symm

end Koszul

/-! ### The group with one element -/

section OneElement

variable {τ : EquivariantTwist} [Subsingleton τ.sym]

/-- Over the group with one element a bundle of central simple graded algebras on the groupoid is
one on the space. -/
theorem existsUnique_algebraTwist (B : GradedAlgebraBundle τ.space)
    (hB : ∀ x, BrauerWall.IsCentralSimple (B.fiber x).grading) :
    ∃! A : AlgebraTwist τ, A.toGradedAlgebraBundle = B := by
  refine ⟨.ofBundle B hB, rfl, ?_⟩
  rintro ⟨B', h₀, act, h₁, h₂, h₃, h₄, h₅⟩ rfl
  have h : @act = @(AlgebraTwist.ofBundle B' h₀).act := by
    funext g x y h
    obtain rfl := h.trans (AlgebraTwist.act_eq_self g x)
    exact RingHom.ext fun a => h₄ g (by rw [Subsingleton.elim g 1]; exact τ.kernel.one_mem) h a
  subst h
  rfl

/-- **The source has no group**: for the group with one element the condition on the group holds by
itself, so that a continuous action of the algebras that respects the degrees makes a bundle with a
gradation a graded twisted bundle. -/
theorem exists_module_iff {A : AlgebraTwist τ} {E : TwistedBundle τ} {γ : E.Gradation}
    (ρ : ∀ x, (A.fiber x).carrier →ₐ[ℂ] Module.End ℂ (E.bundle.E x)) :
    (∃ P : GradedTwistedBundle τ A, P.toTwistedBundle = E ∧ HEq P.grading γ ∧
      HEq P.moduleStructure.smul ρ) ↔
      (∀ x (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i, ∀ v,
        γ.toFun x (ρ x a v) = (-1 : ℂ) ^ i.val • ρ x a (γ.toFun x v)) ∧
      ∀ (c : A.Chart) (a : (A.model c).carrier),
        Continuous fun p : {p : TotalSpace ℂ E.bundle.E // p.proj ∈ A.dom c} =>
          (⟨p.1.proj, ρ _ ((A.triv c _ p.2).symm a) p.1.snd⟩ : TotalSpace ℂ E.bundle.E) := by
  constructor
  · rintro ⟨P, rfl, hγ, hs⟩
    obtain rfl := eq_of_heq hγ
    obtain rfl := eq_of_heq hs
    exact ⟨P.moduleStructure.toFun_smul, P.moduleStructure.continuous_smul⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨E, γ, ⟨ρ, h₁, h₂⟩, fun e x y h a v => ?_⟩, rfl, HEq.rfl, HEq.rfl⟩
    obtain ⟨z, rfl⟩ : e ∈ τ.extension.ext.inl.range := by
      rw [τ.extension.ext.range_inl_eq_ker_rightHom]
      exact Subsingleton.elim _ _
    obtain rfl : y = x := h.trans (AlgebraTwist.act_eq_self _ x)
    have hk : τ.extension.ext.rightHom (τ.extension.ext.inl z) ∈ τ.kernel := by
      rw [τ.extension.ext.rightHom_inl]
      exact τ.kernel.one_mem
    rw [A.act_kernel _ hk h a, E.op_inl, E.op_inl]
    exact ((ρ y a).map_smul _ _).symm

/-- **Donovan and Karoubi's twisted bundles**: over the group with one element, the graded twisted
bundles for a bundle of graded algebras are the vector bundles with a structure of graded module
over it, in the sense of `Bundle.TwistedVectorBundle`. -/
theorem twistedVectorBundle_iff_graded {FA FE : Type} [NormedAddCommGroup FA]
    [NormedSpace ℂ FA] [FiniteDimensional ℂ FA] {A : τ.space → Type} [∀ x, Ring (A x)]
    [∀ x, Algebra ℂ (A x)] [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)]
    [FiberBundle FA A] [VectorBundle ℂ FA A] (G : Bundle.GradedAlgebraBundle FA A)
    (hG : ∀ x, BrauerWall.IsCentralSimple ((GradedAlgebraBundle.ofBundle G).fiber x).grading)
    [NormedAddCommGroup FE] [NormedSpace ℂ FE] [FiniteDimensional ℂ FE] {E : τ.space → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace FE E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle FE E] [VectorBundle ℂ FE E]
    (ε : ∀ x, E x →ₗ[ℂ] E x) (ρ : ∀ x, A x →ₐ[ℂ] Module.End ℂ (E x)) :
    (∃ T : TwistedVectorBundle FA A G FE E, T.gradeInvolution = ε ∧ T.act = ρ) ↔
      ∃ (P : GradedTwistedBundle τ (.ofBundle (.ofBundle G) hG)) (f : _), IsModuleMap P FE ε ρ f :=
  AlgebraTwist.exists_twistedVectorBundle_iff_exists_graded G hG ε ρ

end OneElement

/-! ### Graded Clifford modules -/

section CliffordModules

open TensorProduct

variable {τ : EquivariantTwist} {P N : τ.space → Type}
  [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]

/-- **Bundles of graded Clifford modules**: over the group with one element, the graded twisted
bundles for the Clifford algebras of a virtual bundle `P - N` are the graded vector bundles on which
its vectors act by odd operators that square to its form. -/
theorem graded_iff_clifford [Subsingleton τ.sym] {A : LinearAtlas P} {B : LinearAtlas N}
    (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) {ξ : ComplexVectorBundle τ.space}
    (ε : ∀ s, ξ.E s →ₗ[ℂ] ξ.E s) (c : ∀ s, P s × N s →ₗ[ℝ] Module.End ℂ (ξ.E s)) :
    (∃ (T : GradedTwistedBundle τ (.clifford hA hB)) (f : _), IsCliffordMap T ε c f) ↔
      IsCliffordAction A B ε c :=
  AlgebraTwist.exists_iff_clifford_action hA hB ξ ε c

/-- **The Möbius line**: over the circle, the trivial bundle with fibre `ℂ^{1|1}` is a bundle of
graded modules over the Clifford algebras of the lines of the Möbius bundle, `line z` being the line
of the square roots of `z`. A root `w` acts by `Re w` times `!![0, I; I, 0]` plus `Im w` times
`!![0, 1; -1, 0]`. -/
theorem exists_moebius_module :
    ∃ (T : GradedTwistedBundle (.ofSpace Circle)
        (.clifford (isOrthogonal_constAtlas Circle 0) MoebiusBundle.isOrthogonal_unitAtlas))
      (f : ∀ z : Circle, (Fin 2 → ℂ) ≃ₗ[ℂ] T.toTwistedBundle.bundle.E z),
      IsHomeomorph (fun p : Circle × (Fin 2 → ℂ) =>
        (⟨p.1, f p.1 p.2⟩ : TotalSpace ℂ T.toTwistedBundle.bundle.E)) ∧
      (∀ (z : Circle) u, T.grading.toFun z (f z u) = f z ![u 0, -u 1]) ∧
      ∀ (z : Circle) (w : MoebiusBundle.line z) u, T.moduleStructure.smul z
        (CliffordAlgebra.ι _ (1 ⊗ₜ (0, w))) (f z u) = f z (MoebiusBundle.planeAct w u) :=
  MoebiusBundle.exists_module

/-- **The module over the Möbius line has a class of its own**: it has an odd automorphism that meets
the vectors with the sign `-1` and has the square `-z` over `z`, but none of square one, and its
class is not zero. -/
theorem exists_moebius_odd_ne_zero :
    ∃ (T : GradedTwistedBundle (.ofSpace Circle)
        (.clifford (isOrthogonal_constAtlas Circle 0) MoebiusBundle.isOrthogonal_unitAtlas))
      (q : ∀ z, T.bundle.E z ≃ₗ[ℂ] T.bundle.E z),
      Continuous (fun p : TotalSpace ℂ T.bundle.E =>
        (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ T.bundle.E)) ∧
      (∀ (z : Circle) v, q z (q z v) = -(z : ℂ) • v) ∧
      (∀ z v, q z (T.grading.toFun z v) = -T.grading.toFun z (q z v)) ∧
      (∀ (z : Circle) (w : MoebiusBundle.line z) v, q z (T.moduleStructure.smul z
        (CliffordAlgebra.ι _ (1 ⊗ₜ (0, w))) v) =
          -T.moduleStructure.smul z (CliffordAlgebra.ι _ (1 ⊗ₜ (0, w))) (q z v)) ∧
      ModuleClasses.mk T ≠ 0 :=
  AdditionalLemmas.MoebiusClass.exists_odd_ne_zero

end CliffordModules

end KTheory.TwistedSanity

/-! ### Classes of bundles of modules -/

namespace Supplements.TwistedSanity

open KTheory KTheory.TwistedSanity

/-- **The supercharacter of a direct sum** of bundles of modules is the sum of the
supercharacters. -/
theorem supercharacter_sum : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    {P Q R : GradedTwistedBundle τ A}, P.IsDirectSum Q R →
    ∀ {x : τ.space} (a : (A.fiber x).carrier),
      LinearMap.trace ℂ _ (P.moduleStructure.smul x a * P.grading.toFun x) =
        LinearMap.trace ℂ _ (Q.moduleStructure.smul x a * Q.grading.toFun x) +
          LinearMap.trace ℂ _ (R.moduleStructure.smul x a * R.grading.toFun x) := by
  rintro τ A P Q R ⟨f, -, hg, hs⟩ x a
  have := fibre_finite P.toTwistedBundle x
  have := fibre_finite Q.toTwistedBundle x
  have := fibre_finite R.toTwistedBundle x
  have h : (f x).conj (P.moduleStructure.smul x a * P.grading.toFun x) =
      (Q.moduleStructure.smul x a * Q.grading.toFun x).prodMap
        (R.moduleStructure.smul x a * R.grading.toFun x) := LinearMap.ext fun v => by
    simp [LinearEquiv.conj_apply_apply, hs, hg]
  rw [← LinearMap.trace_conj' _ (f x), h, LinearMap.trace_prodMap']

/-- An endomorphism that some automorphism carries to its negative has trace zero. -/
theorem trace_eq_zero_of_anticommute {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)
    (q : V ≃ₗ[ℂ] V) (h : ∀ v, q (T v) = -T (q v)) : LinearMap.trace ℂ V T = 0 := by
  have h' : q.conj T = -T := LinearMap.ext fun v => by
    simp [LinearEquiv.conj_apply_apply, h]
  have := LinearMap.trace_conj' T q
  rw [h', map_neg] at this
  exact neg_eq_self.1 this

/-- **The supercharacter of a bundle of modules with an odd involution** is zero. -/
theorem supercharacter_odd : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (P : GradedTwistedBundle τ A), P.HasOddInvolution → ∀ {x : τ.space} (i : ZMod 2),
      ∀ a ∈ (A.fiber x).grading i,
        LinearMap.trace ℂ _ (P.moduleStructure.smul x a * P.grading.toFun x) = 0 := by
  rintro τ A P ⟨q, -, -, -, hg, -, hs⟩ x i a ha
  obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
  · exact trace_eq_zero_of_anticommute _ (q x) fun v => by simp [hs x 0 a ha, hg]
  · exact trace_eq_zero_of_anticommute _
      (.ofInvolutive (P.grading.toFun x) (P.grading.toFun_toFun x)) fun v =>
        (P.moduleStructure.toFun_smul x 1 a ha _).trans (by simp [ZMod.val_one]; rfl)

/-- **The class of a bundle of modules determines its supercharacter.** -/
theorem supercharacter_eq_of_mk_eq : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    {P Q : GradedTwistedBundle τ A}, ModuleClasses.mk P = ModuleClasses.mk Q →
      ∀ {x : τ.space} (i : ZMod 2), ∀ a ∈ (A.fiber x).grading i,
        LinearMap.trace ℂ _ (P.moduleStructure.smul x a * P.grading.toFun x) =
          LinearMap.trace ℂ _ (Q.moduleStructure.smul x a * Q.grading.toFun x) := by
  intro τ A P Q h x i a ha
  let χ : FreeAbelianGroup (GradedTwistedBundle τ A) →+ ℂ := FreeAbelianGroup.lift fun P =>
    LinearMap.trace ℂ _ (P.moduleStructure.smul x a * P.grading.toFun x)
  have hχ : moduleRelations τ A ≤ χ.ker := by
    rw [moduleRelations, AddSubgroup.closure_le]
    rintro _ (⟨P, Q, R, h, rfl⟩ | ⟨P, h, rfl⟩)
    · simp [χ, AddMonoidHom.mem_ker, supercharacter_sum h]
    · simp [χ, AddMonoidHom.mem_ker, supercharacter_odd P h i a ha]
  have h₁ := congrArg (QuotientAddGroup.lift _ χ hχ) h
  simpa [ModuleClasses.mk, χ] using h₁

/-- **The basic example**: over a point, the module `ℂ^{1|1}` of rank two over the graded matrices
of size two generates the group of classes, which is infinite cyclic. -/
theorem exists_matrix_module_generator : ∀ (τ : EquivariantTwist) [Subsingleton τ.sym]
    [Nonempty τ.space] [Subsingleton τ.space], ∃ (A : AlgebraTwist τ) (W : GradedTwistedBundle τ A),
      (∀ x, ∃ (ρ : (A.fiber x).carrier ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
        (f : W.bundle.E x ≃ₗ[ℂ] (Fin 2 → ℂ)),
        (∀ a v, f (W.moduleStructure.smul x a v) = (ρ a).mulVec (f v)) ∧
        ∀ v, f (W.grading.toFun x v) = ![f v 0, -f v 1]) ∧
      ∃ e : ModuleClasses τ A ≃+ ℤ, e (.mk W) = 1 :=
  fun τ _ _ _ => AlgebraClasses.exists_matrices τ

/-- **Trivial bundles of algebras**: if the algebras consist of all endomorphisms of a graded vector
bundle `W`, their group of classes is that of graded vector bundles.  A trivial even line bundle
goes to `W`, and a bundle `F` to the tensor product of `W` and `F`. -/
theorem exists_classes_equiv : ∀ {τ : EquivariantTwist} [Subsingleton τ.sym] {A : AlgebraTwist τ}
    (W : GradedTwistedBundle τ A), (∀ x, Function.Bijective (W.moduleStructure.smul x)) →
    ∃ e : ModuleClasses τ ≃+ ModuleClasses τ A,
      (∀ (F : GradedTwistedBundle τ (.trivial τ)) (P : GradedTwistedBundle τ A)
        (m : ∀ x, TensorProduct ℂ (W.bundle.E x) (F.bundle.E x) ≃ₗ[ℂ] P.bundle.E x),
        Continuous (fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
          (⟨p.proj, m p.proj (TensorProduct.tmul ℂ p.snd.1 p.snd.2)⟩ : TotalSpace ℂ P.bundle.E)) →
        (∀ x w v, P.grading.toFun x (m x (TensorProduct.tmul ℂ w v)) =
          m x (TensorProduct.tmul ℂ (W.grading.toFun x w) (F.grading.toFun x v))) →
        (∀ x a w v, P.moduleStructure.smul x a (m x (TensorProduct.tmul ℂ w v)) =
          m x (TensorProduct.tmul ℂ (W.moduleStructure.smul x a w) v)) → e (.mk F) = .mk P) ∧
      ∀ (L : GradedTwistedBundle τ (.trivial τ)) (f : ∀ x, L.bundle.E x ≃ₗ[ℂ] ℂ),
        Continuous (fun p : TotalSpace ℂ L.bundle.E => f p.proj p.snd) →
        (∀ x v, L.grading.toFun x v = v) → e (.mk L) = .mk W :=
  fun W hW => AlgebraClasses.exists_classes_equiv W hW

/-- **Algebras with an odd central element**: if `e x` is a continuous and invariant family of odd
central elements of square `-1`, every bundle of modules has an odd involution, whatever the signs
of the group are. -/
theorem hasOdd_of_central : ∀ {τ : EquivariantTwist} {A : AlgebraTwist τ}
    (e : ∀ x, (A.fiber x).carrier), (∀ x, e x ∈ (A.fiber x).grading 1) →
    (∀ x a, e x * a = a * e x) → (∀ x, e x * e x = -1) →
    (∀ g x, A.act g rfl (e x) = e (τ.act g x)) →
    (∀ (c : A.Chart) (f : (A.model c).carrier →ₗ[ℂ] ℂ),
      Continuous fun s : A.dom c => f (A.triv c s s.2 (e s))) →
    ∀ P : GradedTwistedBundle τ A, P.HasOddInvolution := by
  intro τ A e h₁ h₂ h₃ h₄ h₅ P
  exact AlgebraClasses.hasOddInvolution_of_central h₁ h₂ h₃ h₄ h₅ P

/-- **The Clifford algebra on one generator**: for the Clifford algebras of a line bundle with a
section `v` of length one, bundles of modules have no classes but zero. -/
theorem subsingleton_clifford_line : ∀ {τ : EquivariantTwist} [Subsingleton τ.sym]
    {P N : τ.space → Type} [∀ s, AddCommGroup (P s)] [∀ s, Module ℝ (P s)]
    [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)] {A : LinearAtlas P} {B : LinearAtlas N}
    (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) [∀ s, Subsingleton (N s)] (v : ∀ s, P s),
    (∀ s, A.fiberForm s (v s) = 1) → (∀ s w, ∃ t : ℝ, w = t • v s) →
    (∀ c, Continuous fun s : A.dom c => (A.frame c s s.2).symm (v s)) →
    Subsingleton (ModuleClasses τ (.clifford hA hB)) :=
  fun hA hB _ _ h₁ h₂ h₃ => AlgebraClasses.subsingleton_clifford hA hB h₁ h₂ h₃

/-! ### The action depends continuously on the point -/

/-- **The characters of the group are continuous**: if an element acts linearly on a twisted bundle
and fixes every point, its trace on the fibre depends continuously on the point. -/
theorem continuous_op_character : ∀ {τ : EquivariantTwist} (E : TwistedBundle τ)
    (e : τ.extension.carrier) (h : ∀ x, x = τ.act (τ.extension.ext.rightHom e) x)
    (T : ∀ x, E.bundle.E x →ₗ[ℂ] E.bundle.E x), (∀ x v, T x v = E.op e (h x) v) →
      Continuous fun x => LinearMap.trace ℂ _ (T x) := by
  intro τ E e h T hT
  have hc : Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, T p.proj p.snd⟩ : TotalSpace ℂ E.bundle.E) :=
    (E.continuous_op e).congr fun p => by rw [hT, op_total E e rfl (h p.proj)]
  exact (continuous_trace E.bundle Set.univ (fun x => T x) (hc.comp continuous_subtype_val)).comp
    (continuous_id.subtype_mk fun _ => trivial)

/-! ### Modules and the group -/

/-- The endomorphisms of `ℂ²` over a point, each of them fixed by the group of order two. -/
def fixedAlgebra : AlgebraTwist pointTwist :=
  constAlgebra pointTwist ⟨Module.End ℂ (Fin 2 → ℂ), BrauerWall.endGrading
      (TenfoldWay.pureEvenGrading ℂ (Fin 2 → ℂ))⟩
    (BrauerWall.isCentralSimple_endGrading _) 1 (fun _ _ _ => rfl) (fun _ _ _ h => h) fun _ _ => rfl

/-- **A structure of module does not see the group**: the endomorphisms of the plane act on it, and
the element of order two, which fixes every endomorphism, exchanges the coordinates.  No graded
twisted bundle has this structure, as the exchange does not commute with every endomorphism. -/
theorem exists_module_not_graded :
    ∃ M : fixedAlgebra.ModuleStructure exchangeModule.grading,
      ∀ P : GradedTwistedBundle pointTwist fixedAlgebra,
        P.toTwistedBundle = exchangeModule.toTwistedBundle →
          ¬ HEq P.moduleStructure.smul M.smul := by
  refine ⟨⟨fun _ => AlgHom.id ℂ (Module.End ℂ (Fin 2 → ℂ)), fun _ _ _ ha => end_smul ha,
    fun _ a => (continuous_pointMap a).comp continuous_subtype_val⟩, ?_⟩
  rintro ⟨E, γ, M, hM⟩ rfl hs
  let p : Module.End ℂ (Fin 2 → ℂ) := LinearMap.single ℂ (fun _ => ℂ) 0 ∘ₗ LinearMap.proj 0
  have h := hM (SemidirectProduct.inr (-1 : ℤˣ)) (x := PUnit.unit) (y := PUnit.unit) rfl p
    (![1, 0] : Fin 2 → ℂ)
  rw [show M.smul = _ from eq_of_heq hs] at h
  have h₁ : pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) (p ![1, 0]) =
    p (pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) ![1, 0]) := h
  have h₂ : pointOp swap.toLinearMap (SemidirectProduct.inr (-1 : ℤˣ)) = swap.toLinearMap := by
    simp [pointOp]
  rw [h₂] at h₁
  exact one_ne_zero (α := ℂ) (by simpa [p, swap_apply] using congrFun h₁ 1)

end Supplements.TwistedSanity

end
