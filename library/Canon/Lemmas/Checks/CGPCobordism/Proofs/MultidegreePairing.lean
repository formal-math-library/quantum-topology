/-
The multidegrees of pairs of decorated spheres and the pairing of the multidegrees.
-/
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.DegreeShiftSlide
import Canon.Lemmas.CGP.MappingCylinderOperator
import Canon.Lemmas.CGP.SumCylinder
import Canon.Lemmas.Checks.CGPCobordism.Proofs.MultidegreeSurface

/-!
# The multidegrees and the pairing

Consequences of the decomposition of the vector spaces `V(S)` of Blanchet, Costantino, Geer and
Patureau-Mirand into their multidegrees.  On a decorated sphere `Ŝ_l` beside a surface every vector
has the coordinate `l`, Proposition 4.28 (3), so two spheres `Ŝ_k` and `Ŝ_l` have no vector but zero
unless `k + l = 0`; in the graded space `𝕍(Ŝ_k)` only the degree `k` is left.  The pairing of `V(S)`
with its dual space is nondegenerate on opposite multidegrees, Proposition 4.28 (5).

## Main results

* `Checks.MultidegreeSurface.exists_eq_sphereMultidegree`: the coordinate of a sphere.
* `Checks.MultidegreeSurface.subsingleton_stateSpace_spheres`: two spheres.
* `Checks.MultidegreeSurface.exists_statePairing_ne_zero`,
  `Checks.MultidegreeSurface.exists_mem_multidegreePart_ne_zero`: the pairing of the multidegrees.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Checks.CGPCobordism

noncomputable section

namespace Checks.MultidegreeSurface

variable {r : ℕ} [NeZero r]

section Exchange

omit [NeZero r] in
/-- The exchange of the two summands carries the Lagrangian subspaces. -/
theorem map_lagrangian_sumComm (S T : DecoratedSurface r) :
    (T.sum S).lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumComm S.surface T.surface,
          (ClosedOrientedManifold.sumComm S.surface T.surface).continuous⟩) =
      (S.sum T).lagrangian := by
  let f := ClosedOrientedManifold.sumComm S.surface T.surface
  have hi : (⟨f.symm, f.symm.continuous⟩ : C(_, _)).comp ⟨f, f.continuous⟩ = ContinuousMap.id _ :=
    ContinuousMap.ext f.symm_apply_apply
  refine (congrArg (Submodule.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩))
    (sumLagrangian_comap_sumComm S.lagrangian T.lagrangian).symm).trans
      (Submodule.map_comap_eq_of_surjective (fun a =>
        ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ a, ?_⟩) _)
  refine (LinearMap.congr_fun (singularCohomologyB.map_comp ..) a).symm.trans ?_
  rw [hi, singularCohomologyB.map_id]
  rfl

/-- **The exchange of two summands**, as an injective map from `V(S ⊔ T)` to `V(T ⊔ S)` that
exchanges the values of the classes. -/
theorem exists_injective_exchange (S T : DecoratedSurface r) :
    ∃ L : StateSpace r (S.sum T) →ₗ[ℂ] StateSpace r (T.sum S), Function.Injective L ∧
      ∀ (α : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (β : Fin T.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (x),
        StateSpace.degreeMap (T.sum S) (Fin.append β α) (L x) =
          L (StateSpace.degreeMap (S.sum T) (Fin.append α β) x) := by
  let f : (S.sum T).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (T.sum S).surface.carrier :=
    ClosedOrientedManifold.sumComm S.surface T.surface
  have hf : (S.sum T).surface.orientation.Preserves (T.sum S).surface.orientation f :=
    ClosedOrientedManifold.preserves_sumComm S.surface T.surface
  have hb := DecoratedSurface.sumComm_base_mem_range S T
  have hm := DecoratedSurface.map_sumComm_image_marks S T
  have hc := DecoratedSurface.isPullbackOn_sumComm S T
  have hL := map_lagrangian_sumComm S T
  obtain ⟨L, hLW⟩ := exists_stateSpace_relabelOut (S := S.sum T) (T := T.sum S) f hf hm hb hc hL
  obtain ⟨L', hLW'⟩ := exists_stateSpace_relabelOut (S := T.sum S) (T := S.sum T) f.symm
    (preserves_symm f hf) (MarkedPoint.map_symm_image f hm)
    (DecoratedSurface.symm_base_mem_range hb) (DecoratedSurface.isPullbackOn_symm hb hm hc)
    (DecoratedSurface.map_symm_lagrangian f hL)
  obtain ⟨C, hC, hglue⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder
    (S' := S.sum T) (T := T.sum S) f hf hm hb hc
  have hid : L' ∘ₗ L = LinearMap.id := StateSpace.linearMap_ext fun W => by
    have := W.1.2
    rw [LinearMap.comp_apply, hLW, hLW', LinearMap.id_apply]
    exact congrArg StateSpace.of (W.2.relabelOut_symm_relabelOut hf hm hb hc)
  refine ⟨L, Function.LeftInverse.injective (g := L') (LinearMap.congr_fun hid), fun α β => ?_⟩
  refine LinearMap.congr_fun (f := StateSpace.degreeMap (T.sum S) (Fin.append β α) ∘ₗ L)
    (g := L ∘ₗ StateSpace.degreeMap (S.sum T) (Fin.append α β))
    (StateSpace.linearMap_ext fun W => ?_)
  have := W.1.2
  refine (congrArg (StateSpace.degreeMap (T.sum S) (Fin.append β α)) (hLW _ W.2)).trans
    ((StateSpace.degreeMap_of _ _).trans (Eq.trans ?_ ((congrArg L
      (StateSpace.degreeMap_of _ _)).trans (hLW _ _)).symm))
  obtain ⟨g, hg, hin, hout⟩ := hC.exists_joinedConstant (Fin.append α β)
  refine (((hglue _ (W.2.degreeShift (Fin.append α β))).2 hL).isDiffeomorphic
    (((hglue _ W.2).2 hL).degreeShift_slide _ _ hg hin fun i => (hout i).trans ?_)).mk_eq_mk.symm
  have key : ∀ j, f.symm ((T.sum S).base i) = (S.sum T).base j →
      Fin.append α β ((S.sum T).componentIndex (f.symm ((T.sum S).base i))) = Fin.append α β j :=
    fun j h => congrArg _ ((congrArg _ h).trans (DecoratedSurface.componentIndex_base _ j))
  revert key
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro key
  · refine (key (Fin.natAdd _ i) ?_).trans ((Fin.append_right α β i).trans
      (Fin.append_left β α i).symm)
    exact (congrArg f.symm (DecoratedSurface.sumBase_castAdd T S i)).trans
      (DecoratedSurface.sumBase_natAdd S T i).symm
  · refine (key (Fin.castAdd _ i) ?_).trans ((Fin.append_left α β i).trans
      (Fin.append_right β α i).symm)
    exact (congrArg f.symm (DecoratedSurface.sumBase_natAdd T S i)).trans
      (DecoratedSurface.sumBase_castAdd S T i).symm

/-- The exchange of two summands exchanges the multidegrees. -/
theorem exists_injective_exchange_part (S T : DecoratedSurface r) :
    ∃ L : StateSpace r (S.sum T) →ₗ[ℂ] StateSpace r (T.sum S), Function.Injective L ∧
      ∀ (k : Fin S.numComponentsB → ℤ) (l : Fin T.numComponentsB → ℤ),
        ∀ x ∈ multidegreePart (S.sum T) (Fin.append k l),
          L x ∈ multidegreePart (T.sum S) (Fin.append l k) := by
  obtain ⟨L, hL, h⟩ := exists_injective_exchange S T
  refine ⟨L, hL, fun k l x hx => mem_multidegreePart.2 fun φ => ?_⟩
  let β : Fin T.numComponentsB → ℂ := fun i => φ (Fin.castAdd _ i)
  let α : Fin S.numComponentsB → ℂ := fun i => φ (Fin.natAdd _ i)
  have e1 : ∀ {n m : ℕ} (β : Fin n → ℂ) (α : Fin m → ℂ),
      (fun i => ((Fin.append β α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        Fin.append (fun i => (β i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
          fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun β α => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have e2 : φ = Fin.append β α := Fin.append_castAdd_natAdd.symm
  have e3 : multidegreeScalar r (Fin.append l k) (Fin.append β α) =
      multidegreeScalar r (Fin.append k l) (Fin.append α β) := by
    simp only [multidegreeScalar, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [add_comm]
  rw [e2]
  refine (congrArg (fun ψ => StateSpace.degreeMap (T.sum S) ψ (L x)) (e1 β α)).trans
    ((h _ _ x).trans ?_)
  refine (congrArg L ((congrArg (fun ψ => StateSpace.degreeMap (S.sum T) ψ x) (e1 α β)).symm.trans
    (mem_multidegreePart.1 hx (Fin.append α β)))).trans ((map_smul L _ x).trans ?_)
  exact congrArg (· • L x) e3.symm

end Exchange

section Spheres

/-- A vector which is not zero has at most one multidegree. -/
theorem eq_of_mem_multidegreePart {S : DecoratedSurface r} {k l : Fin S.numComponentsB → ℤ}
    {x : StateSpace r S} (hk : x ∈ multidegreePart S k) (hl : x ∈ multidegreePart S l)
    (h0 : x ≠ 0) : k = l :=
  injective_multidegreeScalar (r := r) _ (funext fun φ => smul_left_injective ℂ h0
    ((mem_multidegreePart.1 hk φ).symm.trans (mem_multidegreePart.1 hl φ)))

/-- **Proposition 4.28 (3).**  The multidegrees of a surface beside the sphere `Ŝ_{-m}` are those of
the graded spaces: the coordinate of the sphere is `-m`, and the other ones add up to `m`. -/
theorem exists_eq_sphereMultidegree (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) {S : DecoratedSurface r} {m : ℤ}
    {l : Fin (S.numComponentsB + 1) → ℤ}
    (hl : multidegreePart (S.sum (sphere r (-m))) l ≠ ⊥) :
    ∃ k : Fin S.numComponentsB → ℤ, ∑ i, k i = m ∧ l = sphereMultidegree k m := by
  by_contra! h
  refine hl (disjoint_self.1 (((isInternal_multidegreePart h2 h4
    (S.sum (sphere r (-m)))).submodule_iSupIndep l).mono_right (le_top.trans ?_)))
  rw [← (MultidegreeSum.isInternal_gradedMultidegreePart h2 h4 S m).submodule_iSup_eq_top]
  exact iSup_le fun k => le_iSup₂_of_le (f := fun j (_ : j ≠ l) =>
    multidegreePart (S.sum (sphere r (-m))) j) (sphereMultidegree k.1 m)
      (fun h' => h k.1 k.2 h'.symm) le_rfl

/-- **Two decorated spheres.**  The vector space `V(Ŝ_k ⊔ Ŝ_l)` is zero unless `k + l = 0`. -/
theorem subsingleton_stateSpace_spheres (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) {k l : ℤ} (h : k + l ≠ 0) :
    Subsingleton (StateSpace r ((sphere r k).sum (sphere r l))) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = -m := ⟨-l, (neg_neg l).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = -n := ⟨-k, (neg_neg k).symm⟩
  refine (Submodule.subsingleton_iff ℂ).1 (subsingleton_iff_bot_eq_top.1 ?_)
  rw [eq_comm, ← (isInternal_multidegreePart h2 h4
      ((sphere r (-n)).sum (sphere r (-m)))).submodule_iSup_eq_top, iSup_eq_bot]
  intro a
  by_contra ha
  obtain ⟨k, hk, rfl⟩ := exists_eq_sphereMultidegree h2 h4 ha
  obtain ⟨L, hL, hpart⟩ := exists_injective_exchange_part (sphere r (-n)) (sphere r (-m))
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 ha
  obtain ⟨k', -, hk'⟩ := exists_eq_sphereMultidegree h2 h4
    ((Submodule.ne_bot_iff _).2 ⟨L x, hpart k _ x hx, (map_ne_zero_iff L hL).2 hx0⟩)
  let a : Fin 1 → ℤ := k
  have h1 : a 0 = -n := (Fin.append_right (fun _ : Fin 1 => -m) a 0).symm.trans
    ((congrFun hk' (Fin.natAdd 1 (0 : Fin 1))).trans
      (Fin.append_right k' (fun _ : Fin 1 => -n) (0 : Fin 1)))
  have h3 : a 0 = m := (Fin.sum_univ_one a).symm.trans hk
  omega

end Spheres

section Pairing

variable {S : DecoratedSurface r}

/-- The vector spaces of decorated surfaces are finite dimensional. -/
theorem finiteDimensional (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r) :
    FiniteDimensional ℂ (StateSpace r S) := by
  obtain ⟨u, hu, -⟩ := exists_injective_unitBall h2 h4 S
  have := finiteDimensional_stateSpace h2 h4 S 0
  exact FiniteDimensional.of_injective u hu

/-- Every linear form on `V(S)` is the pairing with a vector of the dual space. -/
theorem surjective_statePairing (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r) :
    Function.Surjective (statePairing S) := by
  have := finiteDimensional h2 h4 S
  have h : (LinearMap.range (statePairing S)).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    by_contra h0
    obtain ⟨F, hF, N, hN⟩ := exists_valueForm_ne_zero h2 h4 h0
    exact hN ((Submodule.mem_dualCoannihilator _).1 hx _ ⟨_, rfl⟩)
  refine LinearMap.range_eq_top.1 ?_
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (statePairing S)), h,
    Submodule.dualAnnihilator_bot]

/-- A linear form that follows the degree cylinders as the vectors of the multidegree `k` do
vanishes on the other multidegrees. -/
theorem apply_eq_zero {k l : Fin S.numComponentsB → ℤ} (hkl : l ≠ k) {f : StateSpace r S →ₗ[ℂ] ℂ}
    (hf : ∀ (φ : Fin S.numComponentsB → ℂ) (x : StateSpace r S),
      f (StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x) =
        multidegreeScalar r k φ * f x) {x : StateSpace r S} (hx : x ∈ multidegreePart S l) :
    f x = 0 := by
  by_contra h0
  refine hkl (injective_multidegreeScalar (r := r) _ (funext fun φ => mul_right_cancel₀ h0 ?_))
  rw [← hf, mem_multidegreePart.1 hx, map_smul, smul_eq_mul]

/-- **Proposition 4.28 (5)**, from the side of `V(S)`: a vector of the multidegree `k` which is not
zero is seen by a vector of the dual space of the multidegree `-k`. -/
theorem exists_statePairing_ne_zero (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r) {k : Fin S.numComponentsB → ℤ}
    {v : StateSpace r S} (hv : v ∈ multidegreePart S k) (h0 : v ≠ 0) :
    ∃ N, (∀ (φ : Fin S.numComponentsB → ℂ) (x : StateSpace r S), statePairing S N
        (StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x) =
          multidegreeScalar r k φ * statePairing S N x) ∧ statePairing S N v ≠ 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (multidegreePart S))
    (isInternal_multidegreePart h2 h4 S)
  have he : ∀ l (x : multidegreePart S l), e.symm x = DirectSum.lof ℂ _ _ l x := fun l x =>
    e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof _ _ _).symm
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ (StateSpace r S), g v ≠ 0 := by
    by_contra! h
    exact h0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨N, hN⟩ := surjective_statePairing h2 h4 S
    (g ∘ₗ (multidegreePart S k).subtype ∘ₗ DirectSum.component ℂ _ _ k ∘ₗ e.symm.toLinearMap)
  have hk : ∀ x ∈ multidegreePart S k, statePairing S N x = g x := fun x hx => by
    rw [hN]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he k ⟨x, hx⟩, DirectSum.component.lof_self]
    rfl
  have hl : ∀ l ≠ k, ∀ x ∈ multidegreePart S l, statePairing S N x = 0 := fun l h x hx => by
    rw [hN]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he l ⟨x, hx⟩, DirectSum.component.of, dif_neg h, map_zero, map_zero]
  refine ⟨N, fun φ x => ?_, by rwa [hk v hv]⟩
  have hx : x ∈ ⨆ l, multidegreePart S l :=
    (isInternal_multidegreePart h2 h4 S).submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction (multidegreePart S) (motive := fun x => statePairing S N
    (StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x) =
      multidegreeScalar r k φ * statePairing S N x) hx (fun l x hx => ?_) (by simp)
      fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy, mul_add]
  rw [mem_multidegreePart.1 hx, map_smul, smul_eq_mul]
  rcases eq_or_ne l k with rfl | h
  · rfl
  · rw [hl l h x hx, mul_zero, mul_zero]

/-- **Proposition 4.28 (5)**, from the side of the dual space: a vector of the dual space of the
multidegree `-k` which is not zero sees a vector of the multidegree `k`. -/
theorem exists_mem_multidegreePart_ne_zero (h2 : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {k : Fin S.numComponentsB → ℤ} {N : UniversalConstruction.coSpace (pairingNumber (S := S))}
    (hN : ∀ (φ : Fin S.numComponentsB → ℂ) (x : StateSpace r S), statePairing S N
        (StateSpace.degreeMap S (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x) =
          multidegreeScalar r k φ * statePairing S N x) (h0 : N ≠ 0) :
    ∃ v ∈ multidegreePart S k, statePairing S N v ≠ 0 := by
  by_contra! h
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ N
  suffices hw : ∀ w : StateSpace r S, statePairing S (Submodule.Quotient.mk y) w = 0 from
    h0 ((Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun w =>
      hw (Submodule.Quotient.mk w))))
  intro w
  have hw : w ∈ ⨆ l, multidegreePart S l :=
    (isInternal_multidegreePart h2 h4 S).submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction (multidegreePart S) (motive := fun x => statePairing S
    (Submodule.Quotient.mk y) x = 0) hw (fun l x hx => ?_) (map_zero _)
      fun x y hx hy => by rw [map_add, hx, hy, add_zero]
  rcases eq_or_ne l k with rfl | hl
  · exact h x hx
  · exact apply_eq_zero hl hN hx

end Pairing

end Checks.MultidegreeSurface
