/-
The Hodge structure of a complex abelian variety and its tangent space.
-/
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Homology
import Canon.Lemmas.ComplementaryLemmas.TangentModule

/-!
# The part `V^{-1,0}` of `H₁` is the tangent space

For the Hodge structure `V` of `H₁(A, ℚ)` the map `H₁(A, ℚ) ⊗ ℂ → Lie(A)` identifies `V^{-1,0}` with
`Lie(A)`, and takes `H₁(f)` to the differential of `f`. For the complex conjugate Hodge structure
this fails.

* `ComplementaryLemmas.Homology.componentEquiv`: `V^{-1,0} ≅ Lie(A)`.
* `ComplementaryLemmas.Homology.componentEquiv_endAction`: `H₁(f)` and the differential of `f`.
* `ComplementaryLemmas.Homology.eq_trace_component`: so they have the same trace.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct MonObj

namespace ComplementaryLemmas.Homology

/-- The map `V^{-1,0} → Lie` of a complex torus, `V^{-1,0} ⊆ H₁ ⊗ ℂ`, is an isomorphism. -/
theorem bijective_component_toLie (X : ComplexTorus.{0}) : Function.Bijective
    ((X.L.subtype.liftBaseChange ℂ).domRestrict (X.hodgeStructureH1.component (-1, 0))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
  · replace hx : X.L.subtype.liftBaseChange ℂ x.1 = 0 := hx
    exact Subtype.ext (Submodule.disjoint_def.1
      (X.hodgeStructureH1.isInternal.submodule_iSupIndep.pairwiseDisjoint
        (show ((-1, 0) : ℤ × ℤ) ≠ (0, -1) by decide)) _ x.2
          (by simpa [ComplexTorus.hodgeStructureH1] using hx))
  obtain ⟨u, rfl⟩ : ∃ u, X.L.subtype.liftBaseChange ℂ u = w := by
    have hw : w ∈ Submodule.span ℝ (X.L : Set X.V) := X.isFull.2 ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => exact ⟨1 ⊗ₜ ⟨w, hw⟩, by rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩
    | zero => exact ⟨0, map_zero _⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨⟨u, hu⟩, v, hv⟩ := And.intro hw hw'
      exact ⟨u + v, by rw [map_add, hu, hv]⟩
    | smul t w _ hw =>
      obtain ⟨u, hu⟩ := hw
      exact ⟨(t : ℂ) • u, by rw [map_smul, hu, Complex.coe_smul]⟩
  have hu : u ∈ X.hodgeStructureH1.component (-1, 0) ⊔ X.hodgeStructureH1.component (0, -1) := by
    have h : ⨆ pq, X.hodgeStructureH1.component pq = ⊤ :=
      X.hodgeStructureH1.isInternal.submodule_iSup_eq_top
    refine (iSup_le fun pq => ?_ : ⨆ pq, X.hodgeStructureH1.component pq ≤ _)
      (h.symm ▸ Submodule.mem_top)
    by_cases h1 : pq = (-1, 0)
    · exact h1 ▸ le_sup_left
    by_cases h2 : pq = (0, -1)
    · exact h2 ▸ le_sup_right
    simp [ComplexTorus.hodgeStructureH1, h1, h2]
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
  refine ⟨⟨x, hx⟩, ?_⟩
  have hy' : X.L.subtype.liftBaseChange ℂ y = 0 := by
    simpa [ComplexTorus.hodgeStructureH1] using hy
  rw [map_add, hy', add_zero]
  rfl

variable {A : IsogenyCategory ℂ ℚ} (H : A.HodgeStructureH1)

/-- `V^{-1,0} ≅ Lie(A)` for the Hodge structure of `H₁(A, ℚ)`. -/
def componentEquiv : H.hodge.component (-1, 0) ≃ₗ[ℂ] Additive (tangentSpace A.toOver) :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ
      H.uniformization.torus.L).ofSubmodule' _).trans
    ((LinearEquiv.ofBijective _ (bijective_component_toLie H.uniformization.torus)).trans
      { H.uniformization.tangent with
        map_smul' := fun c v => Additive.toMul.injective (H.uniformization.tangent_smul c v) })

/-- The map `H₁(A, ℚ) ⊗ ℂ → Lie(A)`. -/
def toLie : ℂ ⊗[ℚ] H.H1 →ₗ[ℂ] H.uniformization.torus.V :=
  H.uniformization.torus.L.subtype.liftBaseChange ℂ ∘ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ
      H.uniformization.torus.L).toLinearMap

/-- The map `H₁(A, ℚ) ⊗ ℂ → Lie(A)` takes `H₁(f)` to the derivative of `f`. -/
theorem toLie_endAction (f : HomGroup A.toOver A.toOver) (x : ℂ ⊗[ℚ] H.H1) :
    toLie H ((H.endAction ((1 : ℚ) ⊗ₜ[ℤ] f : End A)).baseChange ℂ x) =
      derivative H.uniformization H.uniformization f.hom (toLie H x) := by
  let α : H.uniformization.torus.V →ₗ[ℂ] H.uniformization.torus.V :=
    derivative H.uniformization H.uniformization f.hom
  change _ = α (toLie H x)
  rw [endAction_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s v =>
      change ((1 * s) • z) • α v.1 = α ((s • z) • v.1)
      rw [_root_.one_mul, map_smul]

/-- The isomorphism `V^{-1,0} ≅ Lie(A)` takes `H₁(f)` to the differential of `f`. -/
theorem componentEquiv_endAction (f : HomGroup A.toOver A.toOver)
    (x y : H.hodge.component (-1, 0))
    (hy : (H.endAction ((1 : ℚ) ⊗ₜ[ℤ] f : End A)).baseChange ℂ x.1 = y.1) :
    componentEquiv H y = .ofMul (tangentMap f.hom (componentEquiv H x).toMul) := by
  change H.uniformization.tangent (toLie H y.1) = _
  rw [← hy, toLie_endAction]
  exact H.uniformization.tangent.apply_symm_apply _

/-- The trace on an invariant subspace of a multiple of an endomorphism. -/
theorem trace_restrict_smul {M : Type*} [AddCommGroup M] [Module ℂ M] {W : Submodule ℂ M}
    {f g : Module.End ℂ M} {r : ℂ} (h : f = r • g) (hf : ∀ x ∈ W, f x ∈ W)
    (hg : ∀ x ∈ W, g x ∈ W) :
    LinearMap.trace ℂ W (f.restrict hf) = r * LinearMap.trace ℂ W (g.restrict hg) := by
  subst h
  exact map_smul (LinearMap.trace ℂ W) r (g.restrict hg)

/-- The trace on an invariant subspace of a sum of endomorphisms. -/
theorem trace_restrict_add {M : Type*} [AddCommGroup M] [Module ℂ M] {W : Submodule ℂ M}
    {e f g : Module.End ℂ M} (h : e = f + g) (he : ∀ x ∈ W, e x ∈ W) (hf : ∀ x ∈ W, f x ∈ W)
    (hg : ∀ x ∈ W, g x ∈ W) :
    LinearMap.trace ℂ W (e.restrict he) =
      LinearMap.trace ℂ W (f.restrict hf) + LinearMap.trace ℂ W (g.restrict hg) := by
  subst h
  exact map_add (LinearMap.trace ℂ W) (f.restrict hf) (g.restrict hg)

/-- The trace of `H₁(u)` on `V^{-1,0}`: the `ℚ`-linear function of `u ∈ End⁰(A)` that is the trace
of the differential on `Lie(A)` for the endomorphisms of `A`. -/
theorem eq_trace_component (t : End A →ₗ[ℚ] ℂ)
    (ht : ∀ (f : HomGroup A.toOver A.toOver) (d : Module.End ℂ (Additive (tangentSpace A.toOver))),
      (∀ v, d v = .ofMul (tangentMap f.hom v.toMul)) →
        t ((1 : ℚ) ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) = LinearMap.trace ℂ _ d)
    (u : End A) (hu : ∀ x ∈ H.hodge.component (-1, 0),
      (H.endAction u).baseChange ℂ x ∈ H.hodge.component (-1, 0)) :
    t u = LinearMap.trace ℂ _ (((H.endAction u).baseChange ℂ).restrict hu) := by
  have hm := fun w : End A => H.map_component_endAction w (-1, 0)
  induction u using TensorProduct.induction_on with
  | zero =>
    refine (map_zero _).trans (Eq.trans ?_ (trace_restrict_smul (r := 0) (f := _) (g := 0) ?_ hu
      fun _ _ => zero_mem _).symm)
    · rw [zero_mul]
    · rw [map_zero, LinearMap.baseChange_zero, smul_zero]
  | add u v hu' hv' =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (hu' (hm u)) (hv' (hm v))).trans
      (trace_restrict_add (by rw [map_add, LinearMap.baseChange_add]) hu (hm u) (hm v)).symm)
  | tmul r f =>
    have h1 : (r ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) =
        r • ((1 : ℚ) ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    have h2 : H.endAction (r ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) =
        r • H.endAction ((1 : ℚ) ⊗ₜ[ℤ] f : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) :=
      (congrArg H.endAction h1).trans (map_smul H.endAction r _)
    refine (congrArg t h1).trans ((map_smul t r _).trans ((Rat.smul_def r _).trans
      (Eq.trans ?_ (trace_restrict_smul (r := r) (f := _) ?_ hu (hm ((1 : ℚ) ⊗ₜ[ℤ] f))).symm)))
    · refine congrArg ((r : ℂ) * ·) (Eq.trans ?_ (LinearMap.trace_conj' _ (componentEquiv H)))
      refine ht f _ fun v => ?_
      obtain ⟨x, rfl⟩ := (componentEquiv H).surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact componentEquiv_endAction H f x _ rfl
    · rw [h2]
      exact (LinearMap.baseChange_smul r _).trans (Rat.cast_smul_eq_qsmul ℂ r _).symm

end ComplementaryLemmas.Homology
