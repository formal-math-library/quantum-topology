import Canon.AlgebraicTopology.TQFT.Segal.Axioms
import Canon.AlgebraicTopology.TQFT.Segal.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.HilbertUnit
import Canon.Models.TangentOrientationDichotomy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Tests for the restriction of extra structures and for Segal's axioms

Orientations and scalar fields restrict to the parts of a manifold; base points do not, as the empty
part has none.

The map `x ↦ x / √(1 + x²)` squeezes the line into the interval from `-1` to `1`. Whatever the rule
by which orientations restrict, an orientation of the line restricts along this map to itself and to
no other orientation.

The theory with all state spaces `ℂ` and all amplitudes `1` satisfies all axioms. Where disjoint
unions go to tensor products, the state space of the empty manifold is at most a line.
-/

namespace ComplementaryLemmas.RestrictionSanity

open Set Manifold
open scoped Manifold ContDiff

section Examples

universe u uE uH

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- A smooth real function on the manifold, as extra structure. -/
def scalarField : ExtraStructure.{u} I where
  Str M _ _ _ := ULift.{uE} C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  Preserves s s' φ := ∀ x, s'.down (φ x) = s.down x
  preserves_refl _ _ := rfl
  preserves_trans h h' x := (h' _).trans (h x)
  exists_preserves s φ := ⟨⟨s.down.comp ⟨φ.symm, φ.symm.contMDiff⟩⟩, fun x =>
    congrArg s.down (φ.symm_apply_apply x)⟩
  eq_of_preserves_refl h := ULift.ext _ _ (ContMDiffMap.ext fun x => (h x).symm)

/-- Functions restrict to the parts of a manifold by composition with the inclusion. -/
def scalarFieldRestriction : (scalarField.{u} I).Restriction where
  Restricts s s' f := ∀ x, s'.down (f x) = s.down x
  existsUnique_restricts s' f hf _ := ⟨⟨s'.down.comp ⟨f, hf⟩⟩, fun _ => rfl, fun _ h =>
    ULift.ext _ _ (ContMDiffMap.ext fun x => (h x).symm)⟩
  restricts_comp _ _ _ _ h h' x := (h' _).trans (h x)
  restricts_diffeomorph_iff _ _ _ := Iff.rfl

/-- Base points do not restrict: the empty part of the line has none. -/
theorem isEmpty_restriction_pointed :
    IsEmpty (StarManifoldSanity.pointed.{0} 𝓘(ℝ, ℝ)).Restriction := by
  refine ⟨fun R => ?_⟩
  let := ChartedSpace.empty ℝ Empty
  have : IsManifold 𝓘(ℝ, ℝ) ∞ Empty := IsManifold.empty _
  obtain ⟨s, -, -⟩ := R.existsUnique_restricts (M := Empty) (N := ℝ) ⟨0⟩ (f := Empty.elim)
    (fun x => x.elim) fun x => x.elim
  exact s.down.elim

end Examples

section Line

/-- The orientation of the line in which `1` is positive. -/
noncomputable def line : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1 where
  toFun _ := (Module.Basis.singleton (Fin 1) ℝ).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun _ x => ⟨x, (1 : ℝ)⟩, fun _ =>
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn, true, fun _ _ =>
      ⟨(Module.Basis.singleton (Fin 1) ℝ : Module.Basis (Fin 1) ℝ ℝ),
        fun _ => ⟨rfl, Module.Basis.singleton_apply (Fin 1) ℝ _⟩, iff_of_true rfl rfl⟩⟩

/-- Every orientation of the line is constant. -/
theorem exists_forall_eq (o : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1) :
    ∃ r : Orientation ℝ ℝ (Fin 1), ∀ x, o.toFun x = r := by
  rcases line.eq_or_eq_neg o with rfl | rfl
  exacts [⟨(Module.Basis.singleton (Fin 1) ℝ).orientation, fun _ => rfl⟩,
    ⟨-(Module.Basis.singleton (Fin 1) ℝ).orientation, fun _ => rfl⟩]

theorem det_fderiv (f : ℝ → ℝ) (x : ℝ) :
    LinearMap.det (fderiv ℝ f x : ℝ →ₗ[ℝ] ℝ) = deriv f x := by
  rw [← LinearMap.det_toMatrix (Module.Basis.singleton (Fin 1) ℝ), Matrix.det_unique]
  simp [LinearMap.toMatrix_apply]

/-- A map of the line with nonnegative derivative keeps every orientation. -/
theorem isPreservedBy_of_nonneg (o : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ deriv f x) : o.IsPreservedBy o f := by
  obtain ⟨r, hr⟩ := exists_forall_eq o
  refine (TangentOrientation.isPreservedBy_iff_det_nonneg o o r hr hr f).2 fun x => ?_
  rw [det_fderiv]
  exact hf x

/-- A map of the line with nonpositive derivative exchanges the orientations. -/
theorem isPreservedBy_of_nonpos (o : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1) {f : ℝ → ℝ}
    (hf : ∀ x, deriv f x ≤ 0) : o.IsPreservedBy o.neg f := by
  obtain ⟨r, hr⟩ := exists_forall_eq o
  refine (TangentOrientation.isPreservedBy_iff_det_nonpos o o.neg r hr (fun x => ?_) f).2
    fun x => ?_
  · exact congrArg Neg.neg (hr x)
  rw [det_fderiv]
  exact hf x

/-- The map `x ↦ x / √(1 + x²)` of the line onto the interval from `-1` to `1` is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun x : ℝ => x / √(1 + x ^ 2) :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)
    fun x => by positivity

/-- Its derivative is positive. -/
theorem deriv_squeeze_pos (x : ℝ) : 0 < deriv (fun x : ℝ => x / √(1 + x ^ 2)) x := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
    have h2 := ((hasDerivAt_pow 2 x).const_add 1).sqrt h0.ne'
    convert h2 using 1
    field_simp
    simp [mul_comm]
  have h3 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt h0.le
  have h4 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 h0
  have h5 : HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2)) _ x :=
    HasDerivAt.div (hasDerivAt_id' x) h1 h4.ne'
  rw [h5.deriv]
  refine div_pos ?_ (by positivity)
  change 0 < 1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))
  rw [one_mul, sub_pos, mul_div_assoc', div_lt_iff₀ h4, h3]
  nlinarith

/-- Squeezing twice is squeezing once, up to a change of scale. -/
theorem squeeze_squeeze (x : ℝ) : x / √(1 + x ^ 2) / √(1 + (x / √(1 + x ^ 2)) ^ 2) =
    (√2)⁻¹ * (√2 * x / √(1 + (√2 * x) ^ 2)) := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [div_pow, Real.sq_sqrt h0.le, mul_pow, Real.sq_sqrt zero_le_two, div_div,
    ← Real.sqrt_mul h0.le, mul_div_assoc, inv_mul_cancel_left₀ h2.ne']
  congr 2
  field_simp
  ring

theorem fderiv_apply_eq_mul (f : ℝ → ℝ) (x t : ℝ) : fderiv ℝ f x t = t * deriv f x := by
  rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem bijective_fderiv {f : ℝ → ℝ} {x : ℝ} (hf : deriv f x ≠ 0) :
    Function.Bijective (fderiv ℝ f x) :=
  ⟨fun s t h => mul_right_cancel₀ hf (by rwa [fderiv_apply_eq_mul, fderiv_apply_eq_mul] at h),
    fun t => ⟨t / deriv f x, (fderiv_apply_eq_mul f x _).trans (div_mul_cancel₀ t hf)⟩⟩

/-- Where the derivative of a map of the line is not zero, its differential is bijective. -/
theorem bijective_mfderiv {f : ℝ → ℝ} {x : ℝ} (hf : deriv f x ≠ 0) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x) := by
  rw [mfderiv_eq_fderiv]
  exact bijective_fderiv hf

/-- A change of scale of the line. -/
noncomputable def scale (c : ℝˣ) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ c).toDiffeomorph

theorem scale_apply (c : ℝˣ) (x : ℝ) : scale c x = x * c :=
  rfl

theorem deriv_scale (c : ℝˣ) (x : ℝ) : deriv (scale c) x = c :=
  (hasDerivAt_mul_const (c : ℝ)).deriv

theorem bijective_mfderiv_scale (c : ℝˣ) (x : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (scale c) x) :=
  bijective_mfderiv (by rw [deriv_scale]; exact c.ne_zero)

variable (R : (ExtraStructure.orientation.{0} 𝓘(ℝ, ℝ) 1 (Module.finrank_self ℝ)).Restriction)
  (o s : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1)

theorem restricts_scale {c : ℝˣ} (hc : 0 < (c : ℝ)) : R.Restricts o o (scale c) :=
  (R.restricts_diffeomorph_iff o o (scale c)).2
    (isPreservedBy_of_nonneg o fun x => (deriv_scale c x).symm ▸ hc.le)

theorem neg_neg_orientation : o.neg.neg = o :=
  TangentOrientation.ext_toFun fun x => neg_neg (o.toFun x)

theorem restricts_reflection : R.Restricts o.neg o (scale (-1)) := by
  refine (R.restricts_diffeomorph_iff o.neg o (scale (-1))).2 ?_
  have h := isPreservedBy_of_nonpos o.neg (f := scale (-1)) fun x => by rw [deriv_scale]; simp
  rwa [neg_neg_orientation] at h

theorem bijective_mfderiv_comp {f g : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hfb : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x))
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g)
    (hgb : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x)) (x : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ f) x) := by
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (hgb (f x)).comp (hfb x)

/-- Every rule by which the orientations of the line restrict to its parts gives the interval from
`-1` to `1` the orientation that it has as a part of the line, and no other. -/
theorem restricts_squeeze_iff : R.Restricts s o (fun x : ℝ => x / √(1 + x ^ 2)) ↔ s = o := by
  set a : ℝ → ℝ := fun x => x / √(1 + x ^ 2) with ha
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a := contDiff_squeeze.contMDiff
  have hb (x : ℝ) : Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a x) :=
    bijective_mfderiv (deriv_squeeze_pos x).ne'
  have hsc (c : ℝˣ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (scale c) := (scale c).contMDiff
  have hbc := bijective_mfderiv_scale
  -- the rule commutes with the reflection of the line
  have key {s o : TangentOrientation 𝓘(ℝ, ℝ) ℝ 1} (h : R.Restricts s o a) :
      R.Restricts s.neg o.neg a := by
    obtain ⟨t, ht, -⟩ := R.existsUnique_restricts o.neg hs hb
    have h1 : R.Restricts s.neg o (a ∘ scale (-1)) :=
      R.restricts_comp (hsc _) (hbc _) hs hb (restricts_reflection R s) h
    have h2 : R.Restricts t o (scale (-1) ∘ a) :=
      R.restricts_comp hs hb (hsc _) (hbc _) ht (restricts_reflection R o)
    have h3 : scale (-1) ∘ a = a ∘ scale (-1) := funext fun x => by
      simp only [Function.comp_apply, scale_apply, ha, Units.val_neg, Units.val_one, mul_neg,
        mul_one, neg_sq, neg_div]
    rw [h3] at h2
    exact (R.existsUnique_restricts o (hs.comp (hsc _))
      (bijective_mfderiv_comp (hsc _) (hbc _) hs hb)).unique h1 h2 ▸ ht
  suffices h : R.Restricts o o a from
    ⟨fun h' => (R.existsUnique_restricts o hs hb).unique h' h, fun h' => h' ▸ h⟩
  obtain ⟨s, h, -⟩ := R.existsUnique_restricts o hs hb
  rcases o.eq_or_eq_neg s with rfl | rfl
  · exact h
  -- otherwise squeezing twice would both keep and exchange the orientations
  have h0 : R.Restricts o o.neg a := by
    have h' := key h
    rwa [neg_neg_orientation] at h'
  have h1 : R.Restricts o o (a ∘ a) := R.restricts_comp hs hb hs hb h0 h
  let c : ℝˣ := Units.mk0 √2 (by positivity)
  have hc : 0 < (c : ℝ) := Real.sqrt_pos.2 zero_lt_two
  have hc' : 0 < ((c⁻¹ : ℝˣ) : ℝ) := by rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 hc
  have h2 : R.Restricts o.neg o (scale c⁻¹ ∘ a ∘ scale c) :=
    R.restricts_comp (hs.comp (hsc c)) (bijective_mfderiv_comp (hsc c) (hbc c) hs hb) (hsc _)
      (hbc _) (R.restricts_comp (hsc c) (hbc c) hs hb (restricts_scale R o.neg hc) h)
      (restricts_scale R o hc')
  have h3 : scale c⁻¹ ∘ a ∘ scale c = a ∘ a := funext fun x => by
    have h4 := squeeze_squeeze x
    rw [mul_comm √2 x, mul_comm (√2)⁻¹] at h4
    exact h4.symm
  rw [h3] at h2
  exact absurd (congrArg (fun o' => o'.toFun 0) ((R.existsUnique_restricts o (hs.comp hs)
    (bijective_mfderiv_comp hs hb hs hb)).unique h2 h1)) (o.neg_toFun_ne 0)

end Line

section Unit

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

variable {d : ℕ} (B : BordismStructure.{u} d) (Rb : B.bulk.Restriction) (Rs : B.slice.Restriction)

/-- The theory in which every state space is `ℂ` and every bordism acts by the identity. -/
noncomputable def unitTheory : SegalFieldTheory.{u, 0} B Rb where
  hilbertSpace _ := 𝟙_ Hil.{0}
  transport _ := LinearIsometryEquiv.refl ℂ _
  transport_refl _ := rfl
  transport_trans _ _ := rfl
  amplitude _ := ContinuousLinearMap.id ℂ _
  amplitude_natural _ _ _ _ _ _ _ _ _ := rfl
  amplitude_cylinder _ _ := rfl
  amplitude_gluing _ _ _ _ := rfl

/-- It takes disjoint unions to tensor products. -/
noncomputable def unitTensor : (unitTheory B Rb).toSegalAmplitudes.TensorStructure Rb Rs where
  tensorEquiv _ := (Hil.leftUnitorEquiv (𝟙_ Hil.{0})).symm

theorem finrank_unit : Module.finrank ℂ (𝟙_ Hil.{0} : Hil.{0}) = 1 := by
  change Module.finrank ℂ (ULift.{0} ℂ) = 1
  simp

theorem tensorHomL_id (X Y : Hil.{u}) :
    Hil.tensorHomL (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) =
      ContinuousLinearMap.id ℂ (Hil.tensorObj X Y) :=
  id_tensorHom_id X Y

/-- The sum over a basis of a line. -/
theorem hasSum_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : Module.finrank ℂ E = 1) {ι : Type*} (v : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (v i) (v i)) 1 := by
  have := Module.finite_of_finrank_eq_succ h
  have := v.orthonormal.linearIndependent.finite
  have := Fintype.ofFinite ι
  have hc := (Module.finrank_eq_card_basis v.toOrthonormalBasis.toBasis).symm.trans h
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hc
  convert hasSum_single i fun j hj => (hj (hi j)).elim
  rw [inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]
  simp

/-- Every closed manifold has the partition function `1`. -/
theorem partitionFunction_unitTheory {Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier)
    (M : StarCobordism B Y Y) : (unitTheory B Rb).partitionFunction hY M = 1 :=
  have := Module.finite_of_finrank_eq_succ finrank_unit
  (LinearMap.trace_id ℂ (𝟙_ Hil.{0} : Hil.{0})).trans (by rw [finrank_unit, Nat.cast_one])

/-- All axioms hold for it. -/
noncomputable def unitSystem : SegalAxiomSystem.{u, 0} B Rb Rs where
  toSegalFieldTheory := unitTheory B Rb
  unitAxiom _ _ := finrank_unit
  tensor := unitTensor B Rb Rs
  amplitudeLaw _ _ _ _ _ _ x :=
    (congrArg (fun f : (𝟙_ Hil.{0} ⊗ 𝟙_ Hil.{0} : Hil.{0}) →L[ℂ] _ =>
      f ((Hil.leftUnitorEquiv (𝟙_ Hil.{0})).symm x)) (tensorHomL_id _ _)).symm
  traceAxiom hY _ M' _ _ v := by
    rw [partitionFunction_unitTheory B Rb hY M']
    exact hasSum_inner_self finrank_unit v
  permutationAxiom _ _ _ _ _ _ x :=
    (HilbertUnit.braidingEquiv_unit x).symm.trans (congrArg (fun f : (𝟙_ Hil.{0} ⊗ 𝟙_ Hil.{0} :
      Hil.{0}) →L[ℂ] _ => Hil.braidingEquiv _ _ (f ((Hil.leftUnitorEquiv (𝟙_ Hil.{0})).symm x)))
        (tensorHomL_id _ _)).symm

/-- For even state spaces the sign rule gives the usual exchange of factors. -/
theorem koszulSwap_id (X Y : Hil.{u}) :
    SegalAmplitudes.koszulSwap (ContinuousLinearMap.id ℂ X) (ContinuousLinearMap.id ℂ Y) =
      ((Hil.braidingEquiv X Y).toContinuousLinearEquiv : _ →L[ℂ] _) := by
  rw [SegalAmplitudes.koszulSwap, tensorHomL_id]
  have h : (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (Hil.tensorObj X Y) +
      ContinuousLinearMap.id ℂ (Hil.tensorObj X Y) + ContinuousLinearMap.id ℂ (Hil.tensorObj X Y) -
      ContinuousLinearMap.id ℂ (Hil.tensorObj X Y)) = ContinuousLinearMap.id ℂ _ := by
    rw [add_sub_cancel_right, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  rw [h, ContinuousLinearMap.comp_id]

/-- Two empty manifolds are disjoint, and their union is empty. So where disjoint unions go to tensor
products, the state space of the empty manifold is a line or zero. -/
theorem finrank_le_one {B : BordismStructure.{u} d} {Rb : B.bulk.Restriction}
    {Rs : B.slice.Restriction} {A : SegalAmplitudes.{u, u} B} (T : A.TensorStructure Rb Rs)
    {Y : ClosedStarManifold B.slice} (hY : IsEmpty Y.carrier) :
    Module.finrank ℂ (A.hilbertSpace Y) ≤ 1 := by
  have hr : Rs.Restricts Y.str Y.str id :=
    (Rs.restricts_diffeomorph_iff _ _ (Diffeomorph.refl _ _ _)).2 (B.slice.preserves_refl _)
  have h : Y.IsDisjointUnion Rs Y Y id id :=
    ⟨.id, .id, hr, hr, disjoint_iff.2 (Subsingleton.elim _ _),
      codisjoint_iff.2 (Subsingleton.elim _ _)⟩
  by_contra hd
  have : Module.Finite ℂ (A.hilbertSpace Y) := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace (A.hilbertSpace Y ⊗[ℂ] A.hilbertSpace Y) := FiniteDimensional.complete ℂ _
  have h2 := ((T.tensorEquiv h).trans Hil.Aux.completionEquivSelf).toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct] at h2
  nlinarith

/-- For state spaces without odd part the rule with signs is the rule without signs. -/
theorem gradedPermutationAxiom_trivial_iff {B : BordismStructure.{u} d} {Rb : B.bulk.Restriction}
    {Rs : B.slice.Restriction} {A : SegalAmplitudes.{u, u} B} (T : A.TensorStructure Rb Rs) :
    T.GradedPermutationAxiom (.trivial T) ↔ T.PermutationAxiom := by
  refine forall₃_congr fun _ X₁ X₂ => forall₄_congr fun _ _ _ f => forall₄_congr fun g _ _ _ =>
    forall_congr' fun x => ?_
  have h := koszulSwap_id (A.hilbertSpace X₂) (A.hilbertSpace X₁)
  exact iff_of_eq (congrArg (_ = ·) (congrArg (fun F : _ →L[ℂ] _ => F (Hil.tensorHomL _ _ _)) h))

end Unit

end ComplementaryLemmas.RestrictionSanity
