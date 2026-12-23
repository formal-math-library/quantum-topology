/-
Finitely many forms and points make the linearised equation of a holomorphic map exact.
-/
import Canon.Lemmas.BareCurves.Linear.FormRange
import Canon.Lemmas.BareCurves.Linear.Realisation
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# Exact linearised equations

The linearised equation of a holomorphic map has finitely many independent solutions, and its range
has finite codimension.  With finitely many more forms, and for fields that vanish at finitely many
points, it has exactly one solution.

## Main results

* `BareCurves.IsTangentSummand.exists_potential`: the linearised equation on functions.
* `BareCurves.IsTangentSummand.exists_forms`: the forms and the points.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Finitely many points are enough to separate the elements of a finite dimensional space of
functions. -/
theorem exists_finite_forall_eq_zero {S E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Submodule ℝ (S → E)) [FiniteDimensional ℝ K] {A : Set S}
    (h : ∀ w ∈ K, (∀ p ∈ A, w p = 0) → w = 0) :
    ∃ Q : Set S, Q.Finite ∧ Q ⊆ A ∧ ∀ w ∈ K, (∀ p ∈ Q, w p = 0) → w = 0 := by
  let N (Q : Set S) : Submodule ℝ K :=
    { carrier := {w | ∀ p ∈ Q, w.1 p = 0}
      add_mem' := fun hw hw' p hp => by
        change _ + _ = (0 : E)
        rw [hw p hp, hw' p hp, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c w hw p hp => by
        change c • _ = (0 : E)
        rw [hw p hp, smul_zero] }
  obtain ⟨_, ⟨Q, ⟨hQ, hQA⟩, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (N '' {Q | Q.Finite ∧ Q ⊆ A}) ⟨_, mem_image_of_mem N ⟨finite_empty, empty_subset A⟩⟩
  refine ⟨Q, hQ, hQA, fun w hw hwQ => h w hw fun p hp => by_contra fun h0 => ?_⟩
  refine hmin _ (mem_image_of_mem N ⟨hQ.insert p, insert_subset hp hQA⟩)
    (SetLike.lt_iff_le_and_exists.2 ⟨fun v hv q hq => hv q (mem_insert_of_mem p hq),
      (⟨w, hw⟩ : K), show (⟨w, hw⟩ : K) ∈ N Q from hwQ, fun h => h0 (h p (mem_insert p Q))⟩)

section Quotients

variable {V W F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup F] [Module ℝ F]

/-- A subspace that contains the kernel of a map to a finite dimensional space has finite
codimension. -/
private theorem finiteDimensional_quotient_of_ker_le [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W)
    {N : Submodule ℝ V} (h : LinearMap.ker f ≤ N) : FiniteDimensional ℝ (V ⧸ N) :=
  have : FiniteDimensional ℝ (V ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
  Module.Finite.of_surjective _ (Submodule.factor_surjective h)

/-- The image of a subspace of finite codimension has finite codimension if the whole range has. -/
private theorem finiteDimensional_quotient_map (D : V →ₗ[ℝ] F) [FiniteDimensional ℝ (F ⧸ D.range)]
    (N : Submodule ℝ V) [FiniteDimensional ℝ (V ⧸ N)] : FiniteDimensional ℝ (F ⧸ N.map D) := by
  have h1 : N.map D ≤ D.range := LinearMap.map_le_range
  have h2 : FiniteDimensional ℝ (D.range.map (N.map D).mkQ) := by
    have h3 : FiniteDimensional ℝ (V ⧸ LinearMap.ker ((N.map D).mkQ.comp D)) :=
      finiteDimensional_quotient_of_ker_le N.mkQ (by
        rw [Submodule.ker_mkQ]
        exact fun w hw => (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hw, rfl⟩)
    have h4 := ((N.map D).mkQ.comp D).quotKerEquivRange.finiteDimensional
    rwa [LinearMap.range_comp] at h4
  have h5 := (Submodule.quotientQuotientEquivQuotient (N.map D) D.range h1).symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (D.range.map (N.map D).mkQ)

/-- Finitely many elements of `P` complement the image of the subspace `N`. -/
private theorem exists_complement (D : V →ₗ[ℝ] F) (N : Submodule ℝ V)
    [FiniteDimensional ℝ (F ⧸ N.map D)] {P : Set F} (hP : ∀ f, ∃ f' ∈ P, f - f' ∈ N.map D)
    (hN : ∀ w ∈ N, D w = 0 → w = 0) : ∃ (k : ℕ) (f : Fin k → F), (∀ l, f l ∈ P) ∧
      ∀ g, ∃! x : (Fin k → ℝ) × V, x.2 ∈ N ∧ D x.2 + ∑ l, x.1 l • f l = g := by
  set e := Module.finBasis ℝ (F ⧸ N.map D)
  choose r hr using (N.map D).mkQ_surjective
  choose f hfP hf using fun l => hP (r (e l))
  have hf' (l) : (N.map D).mkQ (f l) = e l :=
    (((Submodule.Quotient.eq (N.map D)).2 (hf l)).symm).trans (hr _)
  have hsum (c : Fin _ → ℝ) : (N.map D).mkQ (∑ l, c l • f l) = ∑ l, c l • e l := by
    simp only [map_sum, map_smul, hf']
  have hD {w : V} (hw : w ∈ N) : (N.map D).mkQ (D w) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hw, rfl⟩
  refine ⟨_, f, hfP, fun g => ?_⟩
  set c := e.equivFun ((N.map D).mkQ g)
  obtain ⟨w, hw, hwg⟩ : g - ∑ l, c l • f l ∈ N.map D :=
    (Submodule.Quotient.eq (N.map D)).1 ((e.sum_equivFun _).symm.trans (hsum c).symm)
  have hwc : D w + ∑ l, c l • f l = g := by rw [hwg, sub_add_cancel]
  refine ⟨(c, w), ⟨hw, hwc⟩, ?_⟩
  rintro ⟨c', w'⟩ ⟨hw' : w' ∈ N, h1 : D w' + ∑ l, c' l • f l = g⟩
  have h2 : c' = c := by
    have h3 := congrArg (N.map D).mkQ (h1.trans hwc.symm)
    rw [map_add, map_add, hD hw', hD hw, hsum, hsum, zero_add, zero_add] at h3
    have h4 := congrArg e.equivFun h3
    rwa [← e.equivFun_symm_apply, ← e.equivFun_symm_apply, e.equivFun.apply_symm_apply,
      e.equivFun.apply_symm_apply] at h4
  subst h2
  have h3 := hN (w' - w) (sub_mem hw' hw) (by
    rw [map_sub, sub_eq_zero]
    exact add_right_cancel (h1.trans hwc.symm))
  rw [sub_eq_zero.1 h3]

end Quotients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {n : ℕ} {J : EndoField E X}
  {u : S → X} {R : S → Set E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

namespace IsTangentSummand

variable (h : IsTangentSummand u (fun p => structureAt J (u p)) R a b)
  (hJ : IsAlmostComplexStructure J) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
  (hh : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
include h hJ hu hh

/-- The linearised equation is a Cauchy-Riemann equation for functions. -/
theorem exists_potential : ∃ B : potentials S n,
    (∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → ∀ p v,
      b p (dbar z p v + B.1 p (z p) v) = linearisedEquation J u (fun q => b q (z q)) p v) ∧
    ∀ w, IsSmoothAlong u w → ∀ p v,
      dbar (fun q => a q (w q)) p v + B.1 p (a p (w p)) v = a p (linearisedEquation J u w p v) := by
  have hD (c : Fin n → ℂ) : IsSmoothAlong u fun p => b p c := h.isSmoothAlong _ contMDiff_const
  have hP (c : Fin n → ℂ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (b p c) :=
    h.contMDiff _ (hD c)
  have hab := h.apply_apply
  have hbI := h.map_smul
  have haI := h.map_structure
  let L (p : S) := (isLinearMap_linearisedEquation (J := J) hD p).mk'
  let K (p : S) := (isLinearMap_dbar (A := fun p => (a p).comp (b p)) hP p).mk'
  let B (p : S) : (Fin n → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    { toFun z := (a p).comp (L p z) - (K p z - ((a p).comp (b p)).comp (K p z))
      map_add' z z' := by
        simp only [map_add, ContinuousLinearMap.comp_add]
        abel
      map_smul' c z := by
        simp only [_root_.map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply, smul_sub] }
  have hd (z : S → Fin n → ℂ) (p v) : dbar z p v =
      mvfderiv (𝓡∂ 2) z p v + Complex.I • mvfderiv (𝓡∂ 2) z p (turn v) := rfl
  have hB (p v c) : B p c v = a p (L p c v) - (K p c v - a p (b p (K p c v))) := rfl
  have hL (p v c) : L p c v = linearisedEquation J u (fun q => b q c) p v := rfl
  have key (z : S → Fin n → ℂ) (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (p v) :
      b p (dbar z p v + B p (z p) v) = linearisedEquation J u (fun q => b q (z q)) p v := by
    rw [hd, hB, linearisedEquation_clm_apply hD (hz.mdifferentiable (by simp) p)]
    simp only [map_add, map_sub, hab, hbI, sub_self, sub_zero, hL]
  refine ⟨⟨fun p => LinearMap.toContinuousLinearMap (B p), fun z => ?_⟩, key, fun w hw p v => ?_⟩
  · have h1 := dbar_mem_antilinearForms (hP z)
    have h2 {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : ContMDiff (𝓡∂ 2).tangent
        𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
          (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
        (hf' : ∀ p v, f p (turn v) = -structureAt J (u p) (f p v)) :
        (fun p => (a p).comp (f p)) ∈ antilinearForms S n :=
      ⟨contMDiff_apply_field hu h.contMDiff (Bundle.contMDiff_proj _) hf, fun p v => by
        rw [ContinuousLinearMap.comp_apply, hf', map_neg, haI, neg_smul]
        rfl⟩
    refine sub_mem (h2 (contMDiff_linearisedEquation hJ (hD z) hh)
      fun p v => linearisedEquation_turn hJ (hh p) v) (sub_mem h1 (h2
        (f := fun p => (b p).comp (dbar (fun q => a q (b q z)) p)) (contMDiff_field_of_apply hD
          (Bundle.contMDiff_proj _) h1.1) fun p v => ?_))
    rw [ContinuousLinearMap.comp_apply, h1.2 p v, neg_smul, map_neg, hbI]
    rfl
  · have hz := h.contMDiff w hw
    have h1 := dbar_clm_apply (A := fun p => (a p).comp (b p)) hP
      (hz.mdifferentiable (by simp) p) v
    simp only [ContinuousLinearMap.comp_apply, hab] at h1
    have h2 := key _ hz p v
    simp only [hab] at h2
    change _ + B p (a p (w p)) v = _
    rw [← h2, h1, hB]
    have h3 (c) : K p c v = dbar (fun q => a q (b q c)) p v := rfl
    simp only [map_add, map_sub, hab, hbI, haI, ← h3]
    abel

/-- **Finitely many forms and points** make the linearised equation exact. -/
theorem exists_forms [CompactSpace S] {U O : Set S} (hU : Dense U) (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ (Q : Set S) (k : ℕ) (f : Fin k → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      Q.Finite ∧ Q ⊆ (𝓡∂ 2).interior S ∧ Q ⊆ U ∧
      (∀ l, (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
          (⟨u v.1, f l v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
        (∀ p v, f l p (turn v) = -structureAt J (u p) (f l p v)) ∧ tsupport (f l) ⊆ O) ∧
      ∀ g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E, (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
          fun v : TangentBundle (𝓡∂ 2) S => (⟨u v.1, g v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
        (∀ p v, g p (turn v) = -structureAt J (u p) (g p v)) →
          ∃! x : (Fin k → ℝ) × (S → E), (IsSmoothAlong u x.2 ∧
            ∀ p ∈ (𝓡∂ 2).boundary S, x.2 p ∈ R p) ∧ (∀ p ∈ Q, x.2 p = 0) ∧
              ∀ p v, linearisedEquation J u x.2 p v + ∑ l, x.1 l • f l p v = g p v := by
  obtain ⟨B, hB, hB'⟩ := h.exists_potential hJ hu hh
  have hab := h.apply_apply
  -- the fields, the forms and the linearised equation
  let V : Submodule ℝ (S → E) :=
    { carrier := {w | IsSmoothAlong u w ∧ ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (a p (w p) k).im = 0}
      add_mem' := fun hw hw' => ⟨contMDiff_field_add hw.1 hw'.1, fun p hp k => by
        rw [Pi.add_apply, map_add, Pi.add_apply, Complex.add_im, hw.2 p hp, hw'.2 p hp, add_zero]⟩
      zero_mem' := ⟨contMDiff_field_zero hu, fun p _ k => by simp⟩
      smul_mem' := fun c w hw => ⟨contMDiff_field_smul c hw.1, fun p hp k => by
        rw [Pi.smul_apply, _root_.map_smul, Pi.smul_apply, Complex.smul_im, hw.2 p hp, smul_zero]⟩ }
  let F : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
    { carrier := {f | (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
          fun v : TangentBundle (𝓡∂ 2) S => (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
        ∀ p v, f p (turn v) = -structureAt J (u p) (f p v)}
      add_mem' := fun hf hf' => ⟨contMDiff_field_add hf.1 hf'.1, fun p v => by
        simp [hf.2 p v, hf'.2 p v, add_comm]⟩
      zero_mem' := ⟨contMDiff_field_zero (hu.comp (Bundle.contMDiff_proj _)), fun p v => by simp⟩
      smul_mem' := fun c f hf => ⟨contMDiff_field_smul c hf.1, fun p v => by simp [hf.2 p v]⟩ }
  let D : V →ₗ[ℝ] F :=
    { toFun := fun w => ⟨fun p => linearisedEquation J u w.1 p,
        contMDiff_linearisedEquation hJ w.2.1 hh, fun p v => linearisedEquation_turn hJ (hh p) v⟩
      map_add' := fun w w' => Subtype.ext (funext fun p => linearisedEquation_add w.2.1 w'.2.1 p)
      map_smul' := fun c w => Subtype.ext (funext fun p => linearisedEquation_smul w.2.1 c p) }
  -- the same as functions and forms with values in `ℂ ^ n`
  let A : V →ₗ[ℝ] realFunctions S n :=
    { toFun := fun w => ⟨fun p => a p (w.1 p), h.contMDiff _ w.2.1, w.2.2⟩
      map_add' := fun w w' => Subtype.ext (funext fun p => map_add (a p) _ _)
      map_smul' := fun c w => Subtype.ext (funext fun p => (a p).map_smul c _) }
  let G : F →ₗ[ℝ] antilinearForms S n :=
    { toFun := fun f => ⟨fun p => (a p).comp (f.1 p), contMDiff_apply_field hu h.contMDiff
        (Bundle.contMDiff_proj _) f.2.1, fun p v => by
          rw [ContinuousLinearMap.comp_apply, f.2.2, map_neg, h.map_structure, neg_smul]
          rfl⟩
      map_add' := fun f f' => Subtype.ext (funext fun p => ContinuousLinearMap.comp_add _ _ _)
      map_smul' := fun c f => Subtype.ext (funext fun p => ContinuousLinearMap.comp_smul _ _ _) }
  have hA : Function.Injective A := fun w w' hw => Subtype.ext (funext fun p => by
    rw [← hab p (w.1 p), ← hab p (w'.1 p)]
    exact congrArg (b p) (congrFun (congrArg Subtype.val hw) p))
  have hVb (z : realFunctions S n) : (fun p => b p (z.1 p)) ∈ V :=
    ⟨h.isSmoothAlong _ z.2.1, fun p hp => h.im_eq_zero p hp _ (h.mem p hp _ (z.2.2 p hp))⟩
  have hFb (f : antilinearForms S n) : (fun p => (b p).comp (f.1 p)) ∈ F :=
    ⟨contMDiff_field_of_apply (fun c => h.isSmoothAlong _ contMDiff_const)
      (Bundle.contMDiff_proj _) f.2.1, fun p v => by
        rw [ContinuousLinearMap.comp_apply, f.2.2 p v, neg_smul, map_neg, h.map_smul]
        rfl⟩
  have hGD (w : V) : dbarForm (A w) + termForm B (A w) = G (D w) :=
    Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => hB' w.1 w.2.1 p v)
  have hfred := isFredholm_operator B
  -- the solutions of the homogeneous equation
  have hker : FiniteDimensional ℝ (LinearMap.ker D) := by
    have := hfred.finite_ker
    refine FiniteDimensional.of_injective (LinearMap.codRestrict (operator B).ker
      ((ofMap S n).comp (A.comp (LinearMap.ker D).subtype)) fun w => ?_) fun w w' hw => ?_
    · refine (operator_ofMap B (A w.1)).trans ?_
      rw [hGD, show D w.1 = 0 from w.2, map_zero, map_zero]
    · exact Subtype.ext (hA ((realisation S n).emb_injective (congrArg Subtype.val hw)))
  -- finitely many points
  obtain ⟨Q, hQ, hQA, hQker⟩ := exists_finite_forall_eq_zero ((LinearMap.ker D).map V.subtype)
    (A := (𝓡∂ 2).interior S ∩ U) (by
      rintro _ ⟨w, -, rfl⟩ hw
      have h1 : (A w).1 = fun _ => 0 := Continuous.ext_on
        ((𝓡∂ 2).dense_interior.inter_of_isOpen_left hU ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)))
        (A w).2.1.continuous continuous_const fun p hp => by
          change a p (w.1 p) = 0
          rw [show w.1 p = 0 from hw p hp, map_zero]
      refine funext fun p => (hab p (w.1 p)).symm.trans ?_
      rw [show a p (w.1 p) = 0 from congrFun h1 p, map_zero]
      rfl)
  -- the fields that vanish there
  let N : Submodule ℝ V :=
    { carrier := {w | ∀ p ∈ Q, w.1 p = 0}
      add_mem' := fun hw hw' p hp => by
        change _ + _ = (0 : E)
        rw [hw p hp, hw' p hp, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c w hw p hp => by
        change c • _ = (0 : E)
        rw [hw p hp, smul_zero] }
  have hcoker : FiniteDimensional ℝ (F ⧸ N.map D) := by
    have := hfred.finite_coker
    have h1 : FiniteDimensional ℝ (F ⧸ D.range) := finiteDimensional_quotient_of_ker_le
      ((operator B).range.mkQ.comp ((ofForm S n).comp G)) fun f hf => by
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero (operator B).range).1 hf
        obtain ⟨z, rfl⟩ := mem_range_ofMap hx
        have h2 := ofForm_injective ((operator_ofMap B z).symm.trans hx)
        refine ⟨⟨_, hVb z⟩, Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)⟩
        refine (hB z.1 z.2.1 p v).symm.trans (Eq.trans (congrArg (b p) ?_) (hab p (f.1 p v)))
        exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L v)
          (congrFun (congrArg Subtype.val h2) p)
    have := hQ.fintype
    let ev : V →ₗ[ℝ] Q → E :=
      { toFun := fun w q => w.1 q
        map_add' := fun w w' => rfl
        map_smul' := fun c w => rfl }
    have h2 : FiniteDimensional ℝ (V ⧸ N) := finiteDimensional_quotient_of_ker_le ev
      fun w hw p hp => congrFun (LinearMap.mem_ker.1 hw) ⟨p, hp⟩
    exact finiteDimensional_quotient_map D N
  have hrange (f : F) : ∃ f' ∈ {f : F | tsupport f.1 ⊆ O}, f - f' ∈ N.map D := by
    obtain ⟨W, W', _, _, _, _, _, _, R, L, hL, hc, hd⟩ := exists_dbarRealisation S n
    obtain ⟨z, hz, hzQ, g, hg, hgO, hzg⟩ := exists_dbar_add_eq_of_finite R hL hc (fun f ε hε =>
      let ⟨_, g, _, hg⟩ := hd f ε hε
      ⟨g, hg⟩) B hO hne hQ (G f).2
    refine ⟨⟨_, hFb ⟨g, hg⟩⟩, (closure_mono (Function.support_subset_iff'.2 fun p hp => ?_)).trans
      hgO, ⟨_, hVb ⟨z, hz⟩⟩, fun p hp => ?_, ?_⟩
    · change (b p).comp (g p) = 0
      rw [Function.notMem_support.1 hp, ContinuousLinearMap.comp_zero]
    · change b p (z p) = 0
      rw [hzQ p hp, map_zero]
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)
    change linearisedEquation J u (fun p => b p (z p)) p v = f.1 p v - b p (g p v)
    have h1 : dbar z p v + B.1 p (z p) v + g p v = a p (f.1 p v) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L v) (hzg p)
    rw [← hB z hz.1, eq_sub_iff_add_eq, ← map_add, h1, hab]
  obtain ⟨k, f, hfO, hf⟩ := exists_complement D N hrange fun w hw hw0 =>
    Subtype.ext (hQker w.1 ⟨w, hw0, rfl⟩ hw)
  refine ⟨Q, k, fun l => (f l).1, hQ, fun p hp => (hQA hp).1, fun p hp => (hQA hp).2,
    fun l => ⟨(f l).2.1, (f l).2.2, hfO l⟩, fun g hg hg' => ?_⟩
  have hreal (w : S → E) : (IsSmoothAlong u w ∧ ∀ p ∈ (𝓡∂ 2).boundary S, w p ∈ R p) ↔ w ∈ V :=
    and_congr_right fun _ => forall₂_congr fun p hp => ⟨h.im_eq_zero p hp (w p), fun h' => by
      rw [← hab p (w p)]
      exact h.mem p hp _ h'⟩
  have heq (c : Fin k → ℝ) (w : V) : D w + ∑ l, c l • f l = ⟨g, hg, hg'⟩ ↔
      ∀ p v, linearisedEquation J u w.1 p v + ∑ l, c l • (f l).1 p v = g p v := by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun p => ?_
    rw [ContinuousLinearMap.ext_iff]
    refine forall_congr' fun v => ?_
    have h1 : (∑ l, c l • f l).1 p v = ∑ l, c l • (f l).1 p v := by
      rw [Submodule.coe_sum, Finset.sum_apply, sum_apply]
      rfl
    rw [← h1]
    rfl
  obtain ⟨x, ⟨hx, hxg⟩, hx'⟩ := hf ⟨g, hg, hg'⟩
  refine ⟨(x.1, x.2.1), ⟨(hreal _).2 x.2.2, hx, (heq _ _).1 hxg⟩, ?_⟩
  rintro ⟨c, w⟩ ⟨h1, h2, h3⟩
  exact congrArg (fun x : (Fin k → ℝ) × V => (x.1, x.2.1))
    (hx' (c, ⟨w, (hreal w).1 h1⟩) ⟨h2, (heq _ _).2 h3⟩)

end IsTangentSummand

end BareCurves
