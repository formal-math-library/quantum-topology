/-
The functor from `Rep_q^fd(G)` to integral representations is monoidal.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor

/-!
# The functor to integral representations is monoidal

Both parts of the library use the coproduct `E ↦ E ⊗ K + 1 ⊗ E`, `F ↦ F ⊗ 1 + K⁻¹ ⊗ F`, so the equivalence
of the twisted tensor product with the tensor product of the twisted modules is an isomorphism
of representations.

## Main definition

* `QuantumGroup.FreeLusztigRep.toRepQFd.monoidal`
-/

open CategoryTheory MonoidalCategory
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace QuantumGroup

namespace FreeLusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} [RingHomInvPair σ σ] {d : ℕ}
  (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d)
  {J X : Type} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)
  (V W : FreeLusztigRep G ℤ[T;T⁻¹] q)

namespace toRepQFd

/-- The twisted tensor product is the tensor product of the weight representations. -/
def tensorIso : V.toWeightRepresentation hq eI eX ⊗ W.toWeightRepresentation hq eI eX ≅
    (V ⊗ W).toWeightRepresentation hq eI eX :=
  Canon.WeightRepresentation.isoOfLinearEquiv
    (V := V.toWeightRepresentation hq eI eX ⊗ W.toWeightRepresentation hq eI eX)
    (W := (V ⊗ W).toWeightRepresentation hq eI eX)
    (twistedTensorEquiv σ V.obj.V W.obj.V)
    (fun l => (V.toWeightRepresentation hq eI eX).tensorWeightSpace_le
      (W.toWeightRepresentation hq eI eX)
      (N := (((V ⊗ W).toWeightRepresentation hq eI eX).weightSpace l).comap
        (twistedTensorEquiv σ V.obj.V W.obj.V).toLinearMap)
      fun a b h v hv w hw => by
        obtain ⟨v, hv, rfl⟩ := hv
        obtain ⟨w, hw, rfl⟩ := hw
        refine ⟨v ⊗ₜ w, ?_, (twistedTensorEquiv_tmul σ _ _ v w).symm⟩
        rw [← h, map_add]
        exact Submodule.tmul_mem_tensorGrading hv hw)
    (fun l => by
      rintro _ ⟨t, ht, rfl⟩
      refine Submodule.tensorGrading_induction
        (p := fun t => (twistedTensorEquiv σ V.obj.V W.obj.V).symm (toTwisted σ _ t) ∈
          (V.toWeightRepresentation hq eI eX).tensorWeightSpace
            (W.toWeightRepresentation hq eI eX) l) ?_ (fun a b h v hv w hw => ?_)
        (fun s t hs ht => ?_) (fun c t ht => ?_) ht
      · simp only [map_zero]
        exact zero_mem _
      · rw [← twistedTensorEquiv_tmul, LinearEquiv.symm_apply_apply]
        have hl : eX.symm a + eX.symm b = l := by rw [← map_add, h, eX.symm_apply_apply]
        exact hl ▸ (V.toWeightRepresentation hq eI eX).tmul_mem_tensorWeightSpace
          (W.toWeightRepresentation hq eI eX)
          ⟨v, by simpa using hv, rfl⟩ ⟨w, by simpa using hw, rfl⟩
      · simp only [map_add]
        exact add_mem hs ht
      · rw [map_smulₛₗ, map_smul]
        exact Submodule.smul_mem _ _ ht)
    (fun i t => LinearMap.congr_fun
      (f := (twistedTensorEquiv σ V.obj.V W.obj.V).toLinearMap ∘ₗ
        (V.toWeightRepresentation hq eI eX).tensorE (W.toWeightRepresentation hq eI eX) i)
      (g := ((V ⊗ W).toWeightRepresentation hq eI eX).E i ∘ₗ
        (twistedTensorEquiv σ V.obj.V W.obj.V).toLinearMap)
      (TensorProduct.ext' fun x y => by
        obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective x
        obtain ⟨w, rfl⟩ := (toTwisted σ W.obj.V).surjective y
        show twistedTensorEquiv σ V.obj.V W.obj.V
            (twistEnd σ (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
                (toTwisted σ V.obj.V v) ⊗ₜ[ℤ[T;T⁻¹]]
                (W.toWeightRepresentation hq eI eX).K i (toTwisted σ W.obj.V w) +
              toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]]
                  twistEnd σ (W.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
                  (toTwisted σ W.obj.V w)) =
          twistEnd σ ((RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ)
            (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
            (twistedTensorEquiv σ V.obj.V W.obj.V
              (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w))
        rw [toWeightRepresentation_K, twistEnd_apply, twistEnd_apply, map_add,
          twistedTensorEquiv_tmul, twistedTensorEquiv_tmul, twistedTensorEquiv_tmul,
          twistEnd_apply, RestrictedUq.tensorRep_E_one, ← map_add]
        rfl) t)
    (fun i t => LinearMap.congr_fun
      (f := (twistedTensorEquiv σ V.obj.V W.obj.V).toLinearMap ∘ₗ
        (V.toWeightRepresentation hq eI eX).tensorF (W.toWeightRepresentation hq eI eX) i)
      (g := ((V ⊗ W).toWeightRepresentation hq eI eX).F i ∘ₗ
        (twistedTensorEquiv σ V.obj.V W.obj.V).toLinearMap)
      (TensorProduct.ext' fun x y => by
        obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective x
        obtain ⟨w, rfl⟩ := (toTwisted σ W.obj.V).surjective y
        show twistedTensorEquiv σ V.obj.V W.obj.V
            (twistEnd σ (V.obj.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
                (toTwisted σ V.obj.V v) ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w +
              (V.toWeightRepresentation hq eI eX).Kinv i (toTwisted σ V.obj.V v) ⊗ₜ[ℤ[T;T⁻¹]]
                twistEnd σ (W.obj.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
                    (toTwisted σ W.obj.V w)) =
          twistEnd σ ((RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ)
            (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
            (twistedTensorEquiv σ V.obj.V W.obj.V
              (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w))
        rw [toWeightRepresentation_Kinv, twistEnd_apply, twistEnd_apply, map_add,
          twistedTensorEquiv_tmul, twistedTensorEquiv_tmul, twistedTensorEquiv_tmul,
          twistEnd_apply, RestrictedUq.tensorRep_F_one, ← map_add]
        rfl) t)

/-- The twist of the trivial module is the unit. -/
def unitIso : 𝟙_ (Canon.WeightRepresentation (G.otherRootDatum eI eX) (Canon.rootVariable ^ d)) ≅
    (𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] q)).toWeightRepresentation hq eI eX :=
  Canon.WeightRepresentation.isoOfLinearEquiv
    (V := 𝟙_ (Canon.WeightRepresentation (G.otherRootDatum eI eX) (Canon.rootVariable ^ d)))
    (W := (𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] q)).toWeightRepresentation hq eI eX)
    { toFun := fun c => toTwisted σ ℤ[T;T⁻¹] (σ c)
      invFun := fun c => σ ((toTwisted σ ℤ[T;T⁻¹]).symm c)
      map_add' := fun a b => by
        show toTwisted σ ℤ[T;T⁻¹] (σ (a + b)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun a b => by
        show toTwisted σ ℤ[T;T⁻¹] (σ (a * b)) = a • toTwisted σ ℤ[T;T⁻¹] (σ b)
        rw [map_mul, ← smul_eq_mul, map_smulₛₗ, RingHomInvPair.comp_apply_eq]
      left_inv := fun a => by simp
      right_inv := fun a => by
        show toTwisted σ ℤ[T;T⁻¹] (σ (σ ((toTwisted σ ℤ[T;T⁻¹]).symm a))) = a
        rw [RingHomInvPair.comp_apply_eq]
        exact LinearEquiv.apply_symm_apply _ a }
    (fun l c hc => by
      by_cases h : l = 0
      · subst h
        exact ⟨σ c, by
          rw [map_zero]
          exact (singleDegree_self ℤ[T;T⁻¹] ℤ[T;T⁻¹] (0 : Λ)).ge Submodule.mem_top, rfl⟩
      · rw [(Submodule.mem_bot _).1 ((Canon.WeightRepresentation.unit_weightSpace_eq_bot
          (G.otherRootDatum eI eX) (Canon.rootVariable ^ d) h).le hc)]
        exact ⟨0, zero_mem _, by simp⟩)
    (fun l => by
      rintro _ ⟨c, hc, rfl⟩
      by_cases h : l = 0
      · subst h
        exact Canon.WeightRepresentation.mem_unit_weightSpace_zero (G.otherRootDatum eI eX)
          (Canon.rootVariable ^ d) (σ ((toTwisted σ ℤ[T;T⁻¹]).symm (toTwisted σ ℤ[T;T⁻¹] c)))
      · have h' : c = 0 := eq_zero_of_mem_singleDegree ℤ[T;T⁻¹] ℤ[T;T⁻¹]
          (fun e => h (eX.injective (e.trans eX.map_zero.symm))) hc
        subst h'
        simp only [map_zero]
        exact zero_mem _)
    (fun i c => by
      show toTwisted σ ℤ[T;T⁻¹] (σ 0) =
        twistEnd σ (RestrictedUq.trivialRep G.latticeDatum ℤ[T;T⁻¹] q _) (toTwisted σ _ (σ c))
      rw [twistEnd_apply, RestrictedUq.trivialRep_E, if_neg one_ne_zero, map_zero]
      rfl)
    (fun i c => by
      show toTwisted σ ℤ[T;T⁻¹] (σ 0) =
        twistEnd σ (RestrictedUq.trivialRep G.latticeDatum ℤ[T;T⁻¹] q _) (toTwisted σ _ (σ c))
      rw [twistEnd_apply, RestrictedUq.trivialRep_F, if_neg one_ne_zero, map_zero]
      rfl)

/-- The monoidal structure of the functor to integral representations. -/
@[instance_reducible]
def monoidal : (toRepQFd (G := G) hq eI eX).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (unitIso hq eI eX)
      μIso := fun V W => ObjectProperty.isoMk _ (tensorIso hq eI eX V W)
      μIso_hom_natural_left := fun {V W} f U => ObjectProperty.hom_ext _ <|
        Canon.WeightRepresentation.hom_ext <| TensorProduct.ext' fun x y => by
          obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective x
          obtain ⟨u, rfl⟩ := (toTwisted σ U.obj.V).surjective y
          show twistedTensorEquiv σ W.obj.V U.obj.V
              (toTwisted σ W.obj.V (f.hom.1 v) ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ U.obj.V u) =
            ((toRepQFd hq eI eX).map (f ▷ U)).hom.toLinearMap
              (twistedTensorEquiv σ V.obj.V U.obj.V
                (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ U.obj.V u))
          rw [twistedTensorEquiv_tmul, twistedTensorEquiv_tmul]
          rfl
      μIso_hom_natural_right := fun {V W} U f => ObjectProperty.hom_ext _ <|
        Canon.WeightRepresentation.hom_ext <| TensorProduct.ext' fun x y => by
          obtain ⟨u, rfl⟩ := (toTwisted σ U.obj.V).surjective x
          obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective y
          show twistedTensorEquiv σ U.obj.V W.obj.V
              (toTwisted σ U.obj.V u ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V (f.hom.1 v)) =
            ((toRepQFd hq eI eX).map (U ◁ f)).hom.toLinearMap
              (twistedTensorEquiv σ U.obj.V V.obj.V
                (toTwisted σ U.obj.V u ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ V.obj.V v))
          rw [twistedTensorEquiv_tmul, twistedTensorEquiv_tmul]
          rfl
      associativity := fun U V W => ObjectProperty.hom_ext _ <|
        Canon.WeightRepresentation.hom_ext <| TensorProduct.ext_threefold fun x y z => by
          obtain ⟨u, rfl⟩ := (toTwisted σ U.obj.V).surjective x
          obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective y
          obtain ⟨w, rfl⟩ := (toTwisted σ W.obj.V).surjective z
          show ((toRepQFd hq eI eX).map (α_ U V W).hom).hom.toLinearMap
              (twistedTensorEquiv σ (U.obj.V ⊗[ℤ[T;T⁻¹]] V.obj.V) W.obj.V
                (twistedTensorEquiv σ U.obj.V V.obj.V
                  (toTwisted σ U.obj.V u ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ V.obj.V v) ⊗ₜ[ℤ[T;T⁻¹]]
                  toTwisted σ W.obj.V w)) =
            twistedTensorEquiv σ U.obj.V (V.obj.V ⊗[ℤ[T;T⁻¹]] W.obj.V)
              (toTwisted σ U.obj.V u ⊗ₜ[ℤ[T;T⁻¹]] twistedTensorEquiv σ V.obj.V W.obj.V
                (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w))
          rw [twistedTensorEquiv_tmul, twistedTensorEquiv_tmul, twistedTensorEquiv_tmul,
            twistedTensorEquiv_tmul]
          rfl
      left_unitality := fun V => ObjectProperty.hom_ext _ <|
        Canon.WeightRepresentation.hom_ext <| TensorProduct.ext' fun c x => by
          obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective x
          show c • toTwisted σ V.obj.V v = ((toRepQFd hq eI eX).map (λ_ V).hom).hom.toLinearMap
            (twistedTensorEquiv σ ℤ[T;T⁻¹] V.obj.V
              (toTwisted σ ℤ[T;T⁻¹] (σ c) ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ V.obj.V v))
          rw [twistedTensorEquiv_tmul]
          show c • toTwisted σ V.obj.V v = toTwisted σ V.obj.V (σ c • v)
          rw [map_smulₛₗ, RingHomInvPair.comp_apply_eq]
      right_unitality := fun V => ObjectProperty.hom_ext _ <|
        Canon.WeightRepresentation.hom_ext <| TensorProduct.ext' fun x c => by
          obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective x
          show c • toTwisted σ V.obj.V v = ((toRepQFd hq eI eX).map (ρ_ V).hom).hom.toLinearMap
            (twistedTensorEquiv σ V.obj.V ℤ[T;T⁻¹]
              (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ ℤ[T;T⁻¹] (σ c)))
          rw [twistedTensorEquiv_tmul]
          show c • toTwisted σ V.obj.V v = toTwisted σ V.obj.V (σ c • v)
          rw [map_smulₛₗ, RingHomInvPair.comp_apply_eq] }

end toRepQFd

end FreeLusztigRep

end QuantumGroup

end
