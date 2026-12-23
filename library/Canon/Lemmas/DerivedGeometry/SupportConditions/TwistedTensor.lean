import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedKoszulDual
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Graded modules pulled to the arrows of a groupoid

Let `C → C₁` be one of the two maps of the arrows of a groupoid, `σ : C →+* C₁` the other and
`g` the matrix changing coordinates of a bundle along the arrows. For a graded module `N` over
`C[x₁, …, xₙ]` and a module `T` over `C₁`, the tensor product `T ⊗ N` is again a graded module
over `C[x₁, …, xₙ]`, with scalars through `σ` and `xᵢ` acting as `∑ gᵢⱼ ⊗ xⱼ`, functorial and
exact in `T`. For `T` the arrows it is the pull-back of the push-forward of `N`; for `T` the
identities it is `N`.

## Main definitions and results

* `DerivedGeometry.SupportConditions.TwistedTensor`: the module.
* `DerivedGeometry.SupportConditions.TwistedTensor.grading`: its grading.
* `DerivedGeometry.SupportConditions.TwistedTensor.map`: functoriality in `T`.
-/

universe u

open CategoryTheory TensorProduct MvPolynomial

namespace DerivedGeometry.SupportConditions

variable {C C₁ : Type u} [CommRing C] [CommRing C₁] [Algebra C C₁] {n : ℕ}
  (σ : C →+* C₁) (g : Fin n → Fin n → C₁)
  (T : Type u) [AddCommGroup T] [Module C₁ T] [Module C T] [IsScalarTower C C₁ T]
  (N : Type u) [AddCommGroup N] [Module C N] [Module (MvPolynomial (Fin n) C) N]
  [IsScalarTower C (MvPolynomial (Fin n) C) N]

/-- The tensor product of a module over the arrows with a graded module, with scalars and
coordinates moved along the arrows. -/
@[nolint unusedArguments]
def TwistedTensor (_σ : C →+* C₁) (_g : Fin n → Fin n → C₁) (T : Type u) [AddCommGroup T]
    [Module C T] (N : Type u) [AddCommGroup N] [Module C N] : Type u :=
  T ⊗[C] N

namespace TwistedTensor

instance : AddCommGroup (TwistedTensor σ g T N) :=
  inferInstanceAs (AddCommGroup (T ⊗[C] N))

/-- The identification with the tensor product. -/
def toTensor : TwistedTensor σ g T N ≃+ T ⊗[C] N :=
  AddEquiv.refl _

variable (C C₁ n) in
/-- The actions of the arrows and of the polynomials on the tensor product. -/
noncomputable def action : C₁ ⊗[C] MvPolynomial (Fin n) C →ₐ[C] Module.End C (T ⊗[C] N) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom C T N).comp (Algebra.lsmul C C T))
    ((Module.End.lTensorAlgHom C N T).comp (Algebra.lsmul C C N))
    fun _ _ => TensorProduct.ext' fun _ _ => rfl

variable {T N} in
theorem action_tmul (a : C₁) (p : MvPolynomial (Fin n) C) (t : T) (v : N) :
    action C C₁ n T N (a ⊗ₜ p) (t ⊗ₜ v) = (a • t) ⊗ₜ (p • v) :=
  rfl

/-- The polynomials in the coordinates at one end of the arrows, in those at the other. -/
noncomputable def twistHom : MvPolynomial (Fin n) C →+* C₁ ⊗[C] MvPolynomial (Fin n) C :=
  eval₂Hom (Algebra.TensorProduct.includeLeftRingHom.comp σ) fun i => ∑ j, g i j ⊗ₜ X j

noncomputable instance : Module (MvPolynomial (Fin n) C) (TwistedTensor σ g T N) :=
  Module.compHom (T ⊗[C] N) (((action C C₁ n T N).toRingHom).comp (twistHom σ g))

noncomputable instance : Module C (TwistedTensor σ g T N) :=
  Module.compHom (TwistedTensor σ g T N) (MvPolynomial.C (R := C) (σ := Fin n))

instance : IsScalarTower C (MvPolynomial (Fin n) C) (TwistedTensor σ g T N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {σ g T N}

theorem toTensor_smul (p : MvPolynomial (Fin n) C) (z : TwistedTensor σ g T N) :
    toTensor σ g T N (p • z) = action C C₁ n T N (twistHom σ g p) (toTensor σ g T N z) :=
  rfl

theorem toTensor_smul_base (c : C) (z : TwistedTensor σ g T N) :
    toTensor σ g T N (c • z) = action C C₁ n T N (σ c ⊗ₜ 1) (toTensor σ g T N z) := by
  change action C C₁ n T N (twistHom σ g (MvPolynomial.C c)) _ = _
  rw [twistHom, eval₂Hom_C]
  rfl

variable (σ g) in
/-- The part in one degree. -/
noncomputable def piece (G : PolyGrading C n N) (m : ℤ) :
    Submodule C (TwistedTensor σ g T N) where
  carrier := {z | toTensor σ g T N z ∈ LinearMap.range ((G.piece m).subtype.lTensor T)}
  add_mem' {a b} ha hb := by
    change toTensor σ g T N (a + b) ∈ LinearMap.range _
    rw [map_add]
    exact add_mem ha hb
  zero_mem' := by
    change toTensor σ g T N 0 ∈ LinearMap.range _
    rw [map_zero]
    exact zero_mem _
  smul_mem' c z hz := by
    obtain ⟨w, hw⟩ := hz
    refine ⟨TensorProduct.map (Algebra.lsmul C C T (σ c)) LinearMap.id w, ?_⟩
    rw [toTensor_smul_base, ← hw]
    clear hw
    induction w with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t v => simp [action_tmul]

theorem mem_piece (G : PolyGrading C n N) {m : ℤ} {z : TwistedTensor σ g T N} :
    z ∈ piece σ g G m ↔ toTensor σ g T N z ∈ LinearMap.range ((G.piece m).subtype.lTensor T) :=
  Iff.rfl

variable (σ g T) in
/-- The grading of the twisted tensor product. -/
noncomputable def grading (G : PolyGrading C n N) :
    PolyGrading C n (TwistedTensor σ g T N) where
  piece := piece σ g G
  isInternal := by
    classical
    let _ := G.isInternal.chooseDecomposition
    let π : ℤ → N →ₗ[C] N := fun m => (G.piece m).subtype ∘ₗ
      DirectSum.component C ℤ (fun i => G.piece i) m ∘ₗ
        (DirectSum.decomposeLinearEquiv G.piece).toLinearMap
    have hπ : ∀ (e m : ℤ) (v : G.piece e), π m v = if e = m then (v : N) else 0 := fun e m v => by
      change (DirectSum.decompose G.piece (v : N) m : N) = _
      rw [DirectSum.decompose_coe]
      split_ifs with h
      · subst h
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
        rfl
    have hp : ∀ (e m : ℤ) (z : TwistedTensor σ g T N), z ∈ piece σ g G e →
        (π m).lTensor T (toTensor σ g T N z) = if e = m then toTensor σ g T N z else 0 := by
      rintro e m z ⟨w, hw⟩
      rw [← hw]
      clear hw
      induction w with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
      | tmul t v =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, hπ]
        split_ifs <;> simp
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun m => Submodule.disjoint_def.2 fun z hm hne => ?_) ?_
    · apply (toTensor σ g T N).injective
      rw [map_zero]
      have h₁ := hp m m z hm
      rw [if_pos rfl] at h₁
      rw [← h₁]
      refine Submodule.iSup_induction _ (motive := fun z =>
        (π m).lTensor T (toTensor σ g T N z) = 0) hne (fun e y he => ?_) (by simp)
        fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero]
      rcases eq_or_ne e m with rfl | hem
      · simp only [ne_eq, not_true_eq_false, iSup_false] at he
        simp [(Submodule.mem_bot C).1 he]
      · rw [iSup_pos hem] at he
        rw [hp e m y he, if_neg hem]
    · refine eq_top_iff.2 fun z _ => ?_
      suffices h : ∀ w, (toTensor σ g T N).symm w ∈ ⨆ m, piece σ g G m by
        simpa using h (toTensor σ g T N z)
      intro w
      induction w with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul t v =>
        refine Submodule.iSup_induction _ (motive := fun v =>
          (toTensor σ g T N).symm (t ⊗ₜ v) ∈ ⨆ m, piece σ g G m)
          (G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top (x := v))
          (fun m v hv => Submodule.mem_iSup_of_mem m ⟨t ⊗ₜ ⟨v, hv⟩, rfl⟩)
          (by simp) fun a b ha hb => by rw [TensorProduct.tmul_add, map_add]; exact add_mem ha hb
  X_smul_mem i m z hz := by
    obtain ⟨w, hw⟩ := hz
    rw [mem_piece, toTensor_smul, ← hw, twistHom, eval₂Hom_X', map_sum, LinearMap.sum_apply]
    refine sum_mem fun j _ => ?_
    clear hw
    induction w with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | tmul t v =>
      exact ⟨(g i j • t) ⊗ₜ ⟨(X j : MvPolynomial (Fin n) C) • (v : N),
        G.X_smul_mem j v.2⟩, rfl⟩

variable {T' : Type u} [AddCommGroup T'] [Module C₁ T'] [Module C T'] [IsScalarTower C C₁ T']

/-- A map of modules over the arrows gives a map of graded modules. -/
noncomputable def map (φ : T →ₗ[C₁] T') :
    TwistedTensor σ g T N →ₗ[MvPolynomial (Fin n) C] TwistedTensor σ g T' N where
  toFun z := (toTensor σ g T' N).symm ((φ.restrictScalars C).rTensor N (toTensor σ g T N z))
  map_add' a b := by simp
  map_smul' p z := by
    apply (toTensor σ g T' N).injective
    simp only [toTensor_smul, RingHom.id_apply, AddEquiv.apply_symm_apply]
    generalize twistHom σ g p = q
    induction q with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a r =>
      induction toTensor σ g T N z with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul t v => simp [action_tmul]

theorem toTensor_map (φ : T →ₗ[C₁] T') (z : TwistedTensor σ g T N) :
    toTensor σ g T' N (map φ z) = (φ.restrictScalars C).rTensor N (toTensor σ g T N z) :=
  rfl

/-- The maps keep the degrees. -/
theorem map_mem (G : PolyGrading C n N) (φ : T →ₗ[C₁] T') (m : ℤ)
    (z : TwistedTensor σ g T N) (hz : z ∈ piece σ g G m) : map φ z ∈ piece σ g G m := by
  obtain ⟨w, hw⟩ := hz
  refine ⟨(φ.restrictScalars C).rTensor (G.piece m) w, ?_⟩
  rw [toTensor_map, ← hw, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- A short exact sequence with flat cokernel stays short exact. -/
theorem map_shortExact {T'' : Type u} [AddCommGroup T''] [Module C₁ T''] [Module C T'']
    [IsScalarTower C C₁ T''] [Module.Flat C T''] (φ : T →ₗ[C₁] T') (ψ : T' →ₗ[C₁] T'')
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    Function.Injective (map (σ := σ) (g := g) (N := N) φ) ∧
      Function.Exact (map (σ := σ) (g := g) (N := N) φ) (map (σ := σ) (g := g) (N := N) ψ) ∧
        Function.Surjective (map (σ := σ) (g := g) (N := N) ψ) := by
  have h' : Function.Exact (φ.restrictScalars C) (ψ.restrictScalars C) := h
  refine ⟨?_, rTensor_exact N h' hψ, LinearMap.rTensor_surjective N hψ⟩
  exact (LinearMap.lTensor_inj_iff_rTensor_inj _ _).1
    (LinearMap.lTensor_injective_of_exact_of_flat (ψ.restrictScalars C) hψ
      (φ.restrictScalars C) hφ h' N)

end TwistedTensor

end DerivedGeometry.SupportConditions
