/-
Subspaces of representations stable under a closed subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Hopf.SmoothReduced

/-!
# Subspaces stable under a closed subgroup

Let `J` cut out a connected closed subgroup `B` of `G = Spec H` over an algebraically closed field
of characteristic zero. For a subspace of a representation of `G` it is the same to be stable
under `B` as a group scheme, under its points, and under the point derivations that kill `J`,
which are its Lie algebra.

## Main results

* `FDComod.act_mem_of_forall_lieAction_of_ideal`: from the Lie algebra to the group scheme.
* `FDComod.act_mem_of_forall_point_of_ideal`: from the points to the group scheme.
* `FDComod.coact_mem_range_mkQ_iff`: the group scheme through the coaction.
-/

noncomputable section

open scoped TensorProduct

open HopfAlgebra

universe u v

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {M : FDComod k H}
  {J : Ideal H} {W : Submodule k M}

/-- A subspace is stable under the forms that kill `J` when its coefficients lie in `J`. -/
theorem forall_act_mem_iff_coeffMap_mem {v : M} :
    (∀ φ : H →ₗ[k] k, (∀ a ∈ J, φ a = 0) → act φ M v ∈ W) ↔
      ∀ η : M →ₗ[k] k, (∀ w ∈ W, η w = 0) → coeffMap M η v ∈ J := by
  simp only [act_mem_iff_forall_apply]
  refine ⟨fun h η hη => ?_, fun h φ hφ η hη => hφ _ (h η hη)⟩
  by_contra hc
  obtain ⟨φ, hφc, hφJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := J.restrictScalars k) hc inferInstance
  refine hφc (h φ (fun a ha => ?_) η hη)
  have := Submodule.mem_map_of_mem (f := φ) (show a ∈ J.restrictScalars k from ha)
  rwa [hφJ, Submodule.mem_bot] at this

/-- The coefficients of `v` modulo `W` lie in `J` when the coaction at `v`, read on `H ⧸ J`, lies
in `W ⊗ H ⧸ J`. -/
theorem coact_mem_range_mkQ_iff {v : M} :
    (J.restrictScalars k).mkQ.lTensor M (M.coact v) ∈ LinearMap.range (W.subtype.rTensor _) ↔
      ∀ φ : H →ₗ[k] k, (∀ a ∈ J, φ a = 0) → act φ M v ∈ W := by
  constructor
  · rintro ⟨y, hy⟩ φ hφ
    let φ' : (H ⧸ J.restrictScalars k) →ₗ[k] k := (J.restrictScalars k).liftQ φ hφ
    have h : act φ M v = TensorProduct.rid k M
        (φ'.lTensor M ((J.restrictScalars k).mkQ.lTensor M (M.coact v))) := by
      rw [act_apply, ← LinearMap.lTensor_comp_apply,
        show φ' ∘ₗ (J.restrictScalars k).mkQ = φ from Submodule.liftQ_mkQ _ _ _]
    rw [h, ← hy]
    clear hy h
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w a => simpa using W.smul_mem (φ' a) w.2
    | add x y hx hy => simp only [map_add]; exact W.add_mem hx hy
  · intro h
    rw [← LinearMap.exact_iff.1 (rTensor_exact _ (LinearMap.exact_subtype_mkQ W)
      W.mkQ_surjective), LinearMap.mem_ker]
    classical
    let b := Module.Basis.ofVectorSpace k (M ⧸ W)
    refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    have hη : ∀ w ∈ W, (b.coord i ∘ₗ W.mkQ) w = 0 := fun w hw => by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hw,
        map_zero]
    have hc := (forall_act_mem_iff_coeffMap_mem.1 h) _ hη
    have key : ∀ t : M ⊗[k] H, TensorProduct.equivFinsuppOfBasisLeft b
        (W.mkQ.rTensor _ ((J.restrictScalars k).mkQ.lTensor M t)) i =
        (J.restrictScalars k).mkQ
          (TensorProduct.lid k H ((b.coord i ∘ₗ W.mkQ).rTensor H t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m a =>
        simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    rw [key, ← coeffMap_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 hc

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [J.IsHopfIdeal k]

/-- A subspace stable under the Lie algebra of a connected closed subgroup is stable under the
subgroup. -/
theorem act_mem_of_forall_lieAction_of_ideal [ConnectedSpace (PrimeSpectrum (H ⧸ J))]
    (hW : ∀ ξ, (∀ a ∈ J, PointDerivation.toForm k H ξ a = 0) →
      ∀ v ∈ W, M.lieAction ξ v ∈ W)
    {φ : H →ₗ[k] k} (hφ : ∀ a ∈ J, φ a = 0) {v : M} (hv : v ∈ W) : act φ M v ∈ W := by
  let q : H →ₐc[k] H ⧸ J := Bialgebra.Quotient.mkBialgHom J
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  let N : FDComod k (H ⧸ J) := corestrictObj q.toCoalgHom M
  have hN : ∀ η, ∀ w ∈ (W : Submodule k N), N.lieAction η w ∈ (W : Submodule k N) := by
    intro η w hw
    let ξ : PointDerivation k H := PointDerivation.mk
      (PointDerivation.toForm k (H ⧸ J) η ∘ₗ q.toCoalgHom.toLinearMap) fun a b => by
        simp only [LinearMap.comp_apply]
        show PointDerivation.toForm k (H ⧸ J) η (Ideal.Quotient.mk J (a * b)) = _
        rw [map_mul, PointDerivation.toForm_mul]
        rfl
    have hξ : ∀ a ∈ J, PointDerivation.toForm k H ξ a = 0 := fun a ha => by
      show PointDerivation.toForm k (H ⧸ J) η (Ideal.Quotient.mk J a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    have := hW ξ hξ w hw
    rw [lieAction_apply] at this ⊢
    rwa [act_corestrictObj]
  let φ' : (H ⧸ J) →ₗ[k] k := (J.restrictScalars k).liftQ φ hφ
  have h := act_mem_of_forall_lieAction (M := N) (W := W) hN φ' hv
  have hc : φ' ∘ₗ q.toCoalgHom.toLinearMap = φ := Submodule.liftQ_mkQ _ _ _
  rwa [act_corestrictObj, hc] at h

/-- A subspace stable under the points of a closed subgroup is stable under the subgroup. -/
theorem act_mem_of_forall_point_of_ideal
    (hW : ∀ g : H →ₐ[k] k, (∀ a ∈ J, g a = 0) → ∀ v ∈ W, act g.toLinearMap M v ∈ W)
    {φ : H →ₗ[k] k} (hφ : ∀ a ∈ J, φ a = 0) {v : M} (hv : v ∈ W) : act φ M v ∈ W := by
  have : Algebra.FiniteType k (H ⧸ J) :=
    .of_surjective (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ_surjective k J)
  have : Algebra.Smooth k (H ⧸ J) := smooth_of_charZero
  refine forall_act_mem_iff_coeffMap_mem.2 (fun η hη => ?_) φ hφ
  refine Ideal.Quotient.eq_zero_iff_mem.1
    (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun g => ?_)
  let g' : H →ₐ[k] k := g.comp (Ideal.Quotient.mkₐ k J)
  have hg : ∀ a ∈ J, g' a = 0 := fun a ha => by
    show g (Ideal.Quotient.mk J a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  exact (act_mem_iff_forall_apply g'.toLinearMap).1 (hW g' hg v hv) η hη

/-- For a connected closed subgroup, stability under the Lie algebra and under the points
agree. -/
theorem forall_lieAction_mem_iff_forall_point_of_ideal [ConnectedSpace (PrimeSpectrum (H ⧸ J))] :
    (∀ ξ, (∀ a ∈ J, PointDerivation.toForm k H ξ a = 0) → ∀ v ∈ W, M.lieAction ξ v ∈ W) ↔
      ∀ g : H →ₐ[k] k, (∀ a ∈ J, g a = 0) → ∀ v ∈ W, act g.toLinearMap M v ∈ W :=
  ⟨fun h _ hg _ hv => act_mem_of_forall_lieAction_of_ideal h hg hv,
    fun h _ hξ _ hv => act_mem_of_forall_point_of_ideal h hξ hv⟩

end FDComod
