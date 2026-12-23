import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order

/-!
# Maps of lines on a curve with given values

## Main result

* `ClassicalLanglands.CurveBridge.exists_hom_app_eq`: a map of lines is given by its value at a
  rational section, and the value may be any rational section with no smaller orders.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Module AlgebraicSet

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {L L' : X.Modules}

omit [IsLocallyNoetherian X] in
/-- The multiples of a frame in the stalk at a point. -/
theorem smul_toFibre_mem_stalkSubgroup_iff {V : X.Opens} [Nonempty V] {t : Γ(L, V)}
    (ht : IsFrame L fun _ : Fin 1 ↦ t) {x : X} (hx : x ∈ V) (a : X.functionField) :
    a • toFibre L V t ∈ stalkSubgroup L x ↔
      a ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have h (i) : ht.fibreBasis.repr (a • toFibre L V t) i = a := by
    rw [map_smul, ← ht.fibreBasis_apply i, Basis.repr_self, Finsupp.smul_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [ht.mem_stalkSubgroup_iff hx]
  exact ⟨fun h' ↦ h 0 ▸ h' 0, fun h' i ↦ (h i).symm ▸ h'⟩

include f in
/-- **Maps of lines on a curve**: a rational section `s` goes to every rational section `s'` whose
orders are not smaller. -/
theorem exists_hom_app_eq (hL : HasLineFrames L) (hL' : HasLineFrames L') {U : X.Opens}
    [Nonempty U] {s : Γ(L, U)} (hs : s ≠ 0) {s' : Γ(L', U)}
    (h : s' ≠ 0 → ∀ x : X, IsClosed {x} → L.orderAt s x ≤ L'.orderAt s' x) :
    ∃ φ : L ⟶ L', φ.app U s = s' := by
  by_cases hs' : s' = 0
  · exact ⟨0, hs'.symm⟩
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hs0 : toFibre L U s ≠ 0 :=
    fun h0 ↦ hs (toFibre_injective hL.hasFrames U (h0.trans (map_zero _).symm))
  have hv' : toFibre L' U s' ≠ 0 :=
    fun h0 ↦ hs' (toFibre_injective hL'.hasFrames U (h0.trans (map_zero _).symm))
  let b := FiniteDimensional.basisSingleton (Fin 1) hL.finrank_eq_one _ hs0
  let ψ : GenericFibre L →ₗ[X.functionField] GenericFibre L' :=
    b.constr X.functionField fun _ ↦ toFibre L' U s'
  have hψ : ψ (toFibre L U s) = toFibre L' U s' := by
    have h1 := b.constr_basis X.functionField (fun _ ↦ toFibre L' U s') 0
    rwa [FiniteDimensional.basisSingleton_apply] at h1
  obtain ⟨φ, hφ⟩ := exists_hom_of_stalks hL'.hasFrames ψ fun x v hv ↦ by
    obtain ⟨V, hx, t, ht⟩ := hL x
    obtain ⟨V', hx', t', ht'⟩ := hL' x
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    have : Nonempty V' := ⟨⟨x, hx'⟩⟩
    obtain ⟨a, ha, hsa⟩ := exists_eq_smul_toFibre ht hs0
    obtain ⟨a', ha', hsa'⟩ := exists_eq_smul_toFibre ht' hv'
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
      exact zero_mem _
    obtain ⟨c, -, rfl⟩ := exists_eq_smul_toFibre ht hv0
    have hc := (smul_toFibre_mem_stalkSubgroup_iff ht hx c).1 hv
    have ht0 : toFibre L V t = a⁻¹ • toFibre L U s := by rw [hsa, inv_smul_smul₀ ha]
    rw [ht0, map_smul, map_smul, hψ, hsa', smul_smul, smul_smul, mul_assoc,
      smul_toFibre_mem_stalkSubgroup_iff ht' hx']
    refine mul_mem hc ?_
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ⟨a⁻¹ * a', congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) (a⁻¹ * a'))
        (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩
    have h1 := h hs' x hcl
    rw [orderAt_eq_ord hL.hasFrames ht.isTrivializingSection_single hx ha hsa,
      orderAt_eq_ord hL'.hasFrames ht'.isTrivializingSection_single hx' ha' hsa',
      ord_toPlace f ⟨x, hcl⟩, ord_toPlace f ⟨x, hcl⟩] at h1
    rwa [← mem_toPlace_ring_iff f ⟨x, hcl⟩,
      CurveField.mem_ring_iff _ (mul_ne_zero (inv_ne_zero ha) ha'),
      CurveField.ord_mul _ (inv_ne_zero ha) ha', CurveField.ord_inv, neg_add_eq_sub, sub_nonneg]
  refine ⟨φ, toFibre_injective hL'.hasFrames U ?_⟩
  rw [← fibreMap_toFibre, hφ, hψ]

end ClassicalLanglands.CurveBridge
