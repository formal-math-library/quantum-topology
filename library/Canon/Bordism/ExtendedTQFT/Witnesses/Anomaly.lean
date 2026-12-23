/-
A topological quantum field theory on extended bordisms that sees the weight.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.Cylinder

/-!
# The theory that lives on the empty 3-manifold

For a unit `κ` of the complex numbers there is a theory on extended surfaces whose space is the
line `ℂ` for a surface without points and zero for a surface with a point: an extended bordism
without points, of weight `n`, acts on the line by `κ ^ n`, and an extended bordism with a point
is sent to zero.  It is a theory because a gluing has no points exactly when its two pieces have
none, and the weight of a gluing along a surface without points is the sum of the weights.  Its
number of the empty 3-manifold with the weight `n` is `κ ^ n`: the theory sees the weight.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace BordismB.ExtendedTQFTSanity

/-- An extended bordism without points starts at a surface without points. -/
theorem isEmpty_in_of_isEmpty {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (h : IsEmpty W.toBordismB.carrier) : IsEmpty S.surface.carrier :=
  ⟨fun s => h.false (W.toBordismB.inCollar (Manifold.halfLineMk 0, s))⟩

/-- A gluing of two extended bordisms has no points exactly when the two pieces have none. -/
theorem isEmpty_iff_of_isGluing {S S' S'' : ExtendedSurface} {W₁ : ExtendedBordismB S S'}
    {W₂ : ExtendedBordismB S' S''} {X : ExtendedBordismB S S''}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    IsEmpty X.toBordismB.carrier ↔
      IsEmpty W₁.toBordismB.carrier ∧ IsEmpty W₂.toBordismB.carrier := by
  constructor
  · intro hX
    exact ⟨⟨fun w => hX.false (j₁ w)⟩, ⟨fun w => hX.false (j₂ w)⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Set.range j₁ ∪ Set.range j₂ :=
      h.injective_and_range_union.2.2 ▸ Set.mem_univ x
    rcases hx with ⟨w, -⟩ | ⟨w, -⟩
    · exact h₁.false w
    · exact h₂.false w

/-- The cylinder over a surface without points has no points. -/
theorem isEmpty_cylinder_carrier (S : ClosedOrientedManifold 2) (h : IsEmpty S.carrier) :
    IsEmpty (BordismB.cylinder S).carrier :=
  ⟨fun x => h.false (BordismB.cylinderDiffeomorph S x).2⟩

/-- The space of an extended surface in the theory that lives on the empty 3-manifold: the line
`ℂ` if the surface has no points, and the zero space if it has a point.  It is written as the
space of the complex functions on the proofs that the surface has no points. -/
abbrev AnomalySpace (S : ExtendedSurface) : Type :=
  PLift (IsEmpty S.surface.carrier) → ℂ

open Classical in
/-- The map of an extended bordism `W` in the theory that lives on the empty 3-manifold: the
multiplication by `κ ^ n`, for the weight `n` of `W`, if `W` has no points, and zero if it has a
point. -/
def anomalyMap (κ : ℂˣ) {S S' : ExtendedSurface} (W : ExtendedBordismB S S') :
    AnomalySpace S →ₗ[ℂ] AnomalySpace S' where
  toFun f _ :=
    if h : IsEmpty W.toBordismB.carrier then
      ((κ ^ W.weight : ℂˣ) : ℂ) * f ⟨isEmpty_in_of_isEmpty W h⟩
    else 0
  map_add' f g := by
    funext _
    by_cases h : IsEmpty W.toBordismB.carrier
    · simp [dif_pos h, mul_add]
    · simp [dif_neg h]
  map_smul' c f := by
    funext _
    by_cases h : IsEmpty W.toBordismB.carrier
    · simp [dif_pos h, mul_left_comm]
    · simp [dif_neg h]

/-- The map of an extended bordism without points: the multiplication by `κ ^ n`, for the weight
`n`. -/
theorem anomalyMap_apply_of_isEmpty (κ : ℂˣ) {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (h : IsEmpty W.toBordismB.carrier) (f : AnomalySpace S)
    (hS : PLift (IsEmpty S.surface.carrier)) (hS' : PLift (IsEmpty S'.surface.carrier)) :
    anomalyMap κ W f hS' = ((κ ^ W.weight : ℂˣ) : ℂ) * f hS := by
  simp [anomalyMap, dif_pos h]

/-- The map of an extended bordism with a point is zero. -/
theorem anomalyMap_apply_of_not_isEmpty (κ : ℂˣ) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') (h : ¬ IsEmpty W.toBordismB.carrier)
    (f : AnomalySpace S) (hS' : PLift (IsEmpty S'.surface.carrier)) :
    anomalyMap κ W f hS' = 0 := by
  simp [anomalyMap, dif_neg h]

/-- On a bordism of weight zero without points the map is the transport of the value. -/
theorem anomalyMap_apply_of_weight_eq_zero (κ : ℂˣ) {S S' : ExtendedSurface}
    (W : ExtendedBordismB S S') (h : IsEmpty W.toBordismB.carrier) (hw : W.weight = 0)
    (f : AnomalySpace S) (hS : PLift (IsEmpty S.surface.carrier))
    (hS' : PLift (IsEmpty S'.surface.carrier)) : anomalyMap κ W f hS' = f hS := by
  rw [anomalyMap_apply_of_isEmpty κ W h f hS hS', hw]
  simp

open Classical in
/-- The isomorphism of a disjoint union in the theory that lives on the empty 3-manifold: the
product of the two values. -/
def anomalyTensor (S S' : ExtendedSurface) :
    AnomalySpace S ⊗[ℂ] AnomalySpace S' ≃ₗ[ℂ] AnomalySpace (S.sum S') :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun (f : AnomalySpace S) (g : AnomalySpace S')
          (h : PLift (IsEmpty (S.sum S').surface.carrier)) =>
        f ⟨⟨fun s => h.down.false (Sum.inl s)⟩⟩ * g ⟨⟨fun s => h.down.false (Sum.inr s)⟩⟩)
      (fun f f' g => by funext h; simp [add_mul])
      (fun c f g => by funext h; simp [mul_assoc])
      (fun f g g' => by funext h; simp [mul_add])
      (fun c f g => by funext h; simp [mul_left_comm])))
    { toFun := fun φ =>
        if h : IsEmpty (S.sum S').surface.carrier then
          φ ⟨h⟩ • ((fun _ => 1) ⊗ₜ[ℂ] (fun _ => 1))
        else 0
      map_add' := fun φ ψ => by
        by_cases h : IsEmpty (S.sum S').surface.carrier
        · simp [dif_pos h, add_smul]
        · simp [dif_neg h]
      map_smul' := fun c φ => by
        by_cases h : IsEmpty (S.sum S').surface.carrier
        · simp [dif_pos h, mul_smul]
        · simp [dif_neg h] }
    (by
      refine LinearMap.ext fun φ => ?_
      funext ⟨h⟩
      simp [dif_pos h])
    (by
      refine TensorProduct.ext' fun f g => ?_
      by_cases h : IsEmpty (S.sum S').surface.carrier
      · have h₁ : IsEmpty S.surface.carrier := ⟨fun s => h.false (Sum.inl s)⟩
        have h₂ : IsEmpty S'.surface.carrier := ⟨fun s => h.false (Sum.inr s)⟩
        have hf : f = f ⟨h₁⟩ • fun _ => (1 : ℂ) := by funext _; simp
        have hg : g = g ⟨h₂⟩ • fun _ => (1 : ℂ) := by funext _; simp
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, dif_pos h, LinearMap.id_coe, id_eq]
        conv_rhs => rw [hf, hg]
        rw [TensorProduct.smul_tmul_smul]
      · have h0 : f ⊗ₜ[ℂ] g = 0 := by
          by_cases h₁ : IsEmpty S.surface.carrier
          · have hg : g = 0 := by
              funext ⟨h₂⟩
              exact absurd (⟨fun x => x.elim h₁.false h₂.false⟩ :
                IsEmpty (S.sum S').surface.carrier) h
            rw [hg, TensorProduct.tmul_zero]
          · have hf : f = 0 := by
              funext ⟨h₁'⟩
              exact absurd h₁' h₁
            rw [hf, TensorProduct.zero_tmul]
        simp [dif_neg h, h0])

/-- The isomorphism of a disjoint union sends a pure tensor to the product of the two values. -/
theorem anomalyTensor_tmul (S S' : ExtendedSurface) (f : AnomalySpace S)
    (g : AnomalySpace S') (h : PLift (IsEmpty (S.sum S').surface.carrier))
    (h₁ : PLift (IsEmpty S.surface.carrier)) (h₂ : PLift (IsEmpty S'.surface.carrier)) :
    anomalyTensor S S' (f ⊗ₜ[ℂ] g) h = f h₁ * g h₂ := by
  simp [anomalyTensor]

/-- The isomorphism of the empty surface in the theory that lives on the empty 3-manifold: the
value of a function. -/
def anomalyUnit : AnomalySpace ExtendedSurface.empty ≃ₗ[ℂ] ℂ where
  toFun f := f ⟨inferInstance⟩
  invFun z _ := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extended bordisms with equal weights whose manifolds are in bijection have the same map. -/
theorem anomalyMap_congr (κ : ℂˣ) {S S' : ExtendedSurface} (W W' : ExtendedBordismB S S')
    (ψ : W.toBordismB.carrier ≃ W'.toBordismB.carrier) (hw : W.weight = W'.weight) :
    anomalyMap κ W = anomalyMap κ W' := by
  refine LinearMap.ext fun f => ?_
  funext h'
  by_cases hW : IsEmpty W.toBordismB.carrier
  · have hW' : IsEmpty W'.toBordismB.carrier := ⟨fun x => hW.false (ψ.symm x)⟩
    rw [anomalyMap_apply_of_isEmpty κ W hW f ⟨isEmpty_in_of_isEmpty W hW⟩,
      anomalyMap_apply_of_isEmpty κ W' hW' f ⟨isEmpty_in_of_isEmpty W hW⟩, hw]
  · have hW' : ¬ IsEmpty W'.toBordismB.carrier := fun h => hW ⟨fun x => h.false (ψ x)⟩
    rw [anomalyMap_apply_of_not_isEmpty κ W hW, anomalyMap_apply_of_not_isEmpty κ W' hW']

/-- A gluing has the composite of the maps: it has no points exactly when the two pieces have
none, and then its weight is the sum of the two weights. -/
theorem anomalyMap_gluing (κ : ℂˣ) {S S' S'' : ExtendedSurface} (W₁ : ExtendedBordismB S S')
    (W₂ : ExtendedBordismB S' S'') (X : ExtendedBordismB S S'')
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier) (hX : W₁.IsGluing W₂ X j₁ j₂) :
    anomalyMap κ X = anomalyMap κ W₂ ∘ₗ anomalyMap κ W₁ := by
  refine LinearMap.ext fun f => ?_
  funext h''
  rw [LinearMap.comp_apply]
  by_cases h₁ : IsEmpty W₁.toBordismB.carrier
  · by_cases h₂ : IsEmpty W₂.toBordismB.carrier
    · have hXe : IsEmpty X.toBordismB.carrier := (isEmpty_iff_of_isGluing hX).2 ⟨h₁, h₂⟩
      have hmid : IsEmpty S'.surface.carrier := isEmpty_in_of_isEmpty W₂ h₂
      rw [anomalyMap_apply_of_isEmpty κ X hXe f ⟨isEmpty_in_of_isEmpty W₁ h₁⟩,
        anomalyMap_apply_of_isEmpty κ W₂ h₂ _ ⟨hmid⟩,
        anomalyMap_apply_of_isEmpty κ W₁ h₁ f ⟨isEmpty_in_of_isEmpty W₁ h₁⟩,
        hX.weight_eq_add_of_isEmpty, zpow_add, Units.val_mul]
      ring
    · have hXe : ¬ IsEmpty X.toBordismB.carrier := fun h =>
        h₂ ((isEmpty_iff_of_isGluing hX).1 h).2
      rw [anomalyMap_apply_of_not_isEmpty κ X hXe, anomalyMap_apply_of_not_isEmpty κ W₂ h₂]
  · have hXe : ¬ IsEmpty X.toBordismB.carrier := fun h =>
      h₁ ((isEmpty_iff_of_isGluing hX).1 h).1
    have h0 : anomalyMap κ W₁ f = 0 := by
      funext h'
      exact anomalyMap_apply_of_not_isEmpty κ W₁ h₁ f h'
    rw [anomalyMap_apply_of_not_isEmpty κ X hXe, h0, map_zero]
    rfl

/-- The cylinder over an extended surface has the identity. -/
theorem anomalyMap_cylinder (κ : ℂˣ) (S : ExtendedSurface) :
    anomalyMap κ (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) =
      LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  funext ⟨h⟩
  exact anomalyMap_apply_of_weight_eq_zero κ _ (isEmpty_cylinder_carrier S.surface h) rfl f
    ⟨h⟩ ⟨h⟩

/-- The isomorphisms of disjoint unions are natural: a disjoint union has no points exactly when
the two summands have none, and its weight is the sum of the two weights. -/
theorem anomalyMap_sum (κ : ℂˣ) {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') (x : AnomalySpace S) (y : AnomalySpace S') :
    anomalyMap κ (W.sum W') (anomalyTensor S S' (x ⊗ₜ[ℂ] y)) =
      anomalyTensor T T' (anomalyMap κ W x ⊗ₜ[ℂ] anomalyMap κ W' y) := by
  funext ⟨h⟩
  have h₁ : IsEmpty T.surface.carrier := ⟨fun s => h.false (Sum.inl s)⟩
  have h₂ : IsEmpty T'.surface.carrier := ⟨fun s => h.false (Sum.inr s)⟩
  rw [anomalyTensor_tmul _ _ _ _ ⟨h⟩ ⟨h₁⟩ ⟨h₂⟩]
  by_cases hW : IsEmpty W.toBordismB.carrier
  · by_cases hW' : IsEmpty W'.toBordismB.carrier
    · have hs : IsEmpty (W.sum W').toBordismB.carrier :=
        ⟨fun x => x.elim hW.false hW'.false⟩
      have hi : IsEmpty S.surface.carrier := isEmpty_in_of_isEmpty W hW
      have hi' : IsEmpty S'.surface.carrier := isEmpty_in_of_isEmpty W' hW'
      rw [anomalyMap_apply_of_isEmpty κ _ hs _ ⟨isEmpty_in_of_isEmpty _ hs⟩,
        anomalyTensor_tmul _ _ _ _ _ ⟨hi⟩ ⟨hi'⟩,
        anomalyMap_apply_of_isEmpty κ W hW x ⟨hi⟩,
        anomalyMap_apply_of_isEmpty κ W' hW' y ⟨hi'⟩]
      change ((κ ^ (W.weight + W'.weight) : ℂˣ) : ℂ) * _ = _
      rw [zpow_add, Units.val_mul]
      ring
    · have hs : ¬ IsEmpty (W.sum W').toBordismB.carrier := fun h =>
        hW' ⟨fun x => h.false (Sum.inr x)⟩
      rw [anomalyMap_apply_of_not_isEmpty κ _ hs,
        anomalyMap_apply_of_not_isEmpty κ W' hW', mul_zero]
  · have hs : ¬ IsEmpty (W.sum W').toBordismB.carrier := fun h =>
      hW ⟨fun x => h.false (Sum.inl x)⟩
    rw [anomalyMap_apply_of_not_isEmpty κ _ hs,
      anomalyMap_apply_of_not_isEmpty κ W hW, zero_mul]

/-- The map of the mapping cylinder of a diffeomorphism of surfaces: the transport of the
value. -/
theorem anomalyMap_mappingCylinder (κ : ℂˣ) {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) (x : AnomalySpace S)
    (hS : PLift (IsEmpty S.surface.carrier)) (hS' : PLift (IsEmpty S'.surface.carrier)) :
    anomalyMap κ (ExtendedBordismB.mappingCylinder f hf) x hS' = x hS :=
  anomalyMap_apply_of_weight_eq_zero κ _ (isEmpty_cylinder_carrier S'.surface hS'.down) rfl x
    hS hS'

/-- The theory that lives on the empty 3-manifold, for a unit `κ` of the complex numbers: the
line `ℂ` for a surface without points and the zero space for a surface with a point; an extended
bordism without points, of weight `n`, acts on the line by `κ ^ n`, and an extended bordism with
a point is sent to zero. -/
def anomaly (κ : ℂˣ) : ExtendedTQFTB AnomalySpace where
  map W := anomalyMap κ W
  tensor := anomalyTensor
  unit := anomalyUnit
  map_congr W W' ψ _ _ _ hw := anomalyMap_congr κ W W' ψ.toEquiv hw
  map_gluing W₁ W₂ X j₁ j₂ hX := anomalyMap_gluing κ W₁ W₂ X j₁ j₂ hX
  map_cylinder S := anomalyMap_cylinder κ S
  map_sum W W' x y := anomalyMap_sum κ W W' x y
  map_associator S S' S'' x y z := by
    funext ⟨h⟩
    have h₁ : IsEmpty S.surface.carrier := ⟨fun s => h.false (Sum.inl s)⟩
    have h₂ : IsEmpty S'.surface.carrier := ⟨fun s => h.false (Sum.inr (Sum.inl s))⟩
    have h₃ : IsEmpty S''.surface.carrier := ⟨fun s => h.false (Sum.inr (Sum.inr s))⟩
    have h₁₂ : IsEmpty (S.sum S').surface.carrier := ⟨fun x => x.elim h₁.false h₂.false⟩
    have h₂₃ : IsEmpty (S'.sum S'').surface.carrier := ⟨fun x => x.elim h₂.false h₃.false⟩
    have hin : IsEmpty ((S.sum S').sum S'').surface.carrier :=
      ⟨fun x => x.elim h₁₂.false h₃.false⟩
    refine (anomalyMap_mappingCylinder κ (S := (S.sum S').sum S'') (S' := S.sum (S'.sum S''))
      _ _ _ ⟨hin⟩ ⟨h⟩).trans ?_
    rw [anomalyTensor_tmul _ _ _ _ ⟨hin⟩ ⟨h₁₂⟩ ⟨h₃⟩, anomalyTensor_tmul _ _ _ _ ⟨h₁₂⟩ ⟨h₁⟩ ⟨h₂⟩,
      anomalyTensor_tmul _ _ _ _ ⟨h⟩ ⟨h₁⟩ ⟨h₂₃⟩, anomalyTensor_tmul _ _ _ _ ⟨h₂₃⟩ ⟨h₂⟩ ⟨h₃⟩,
      mul_assoc]
  map_leftUnitor S v x := by
    funext ⟨h⟩
    have he : IsEmpty ExtendedSurface.empty.surface.carrier := inferInstance
    have hin : IsEmpty (ExtendedSurface.empty.sum S).surface.carrier :=
      ⟨fun x => x.elim he.false h.false⟩
    refine (anomalyMap_mappingCylinder κ (S := ExtendedSurface.empty.sum S) (S' := S) _ _ _
      ⟨hin⟩ ⟨h⟩).trans ?_
    rw [anomalyTensor_tmul _ _ _ _ ⟨hin⟩ ⟨he⟩ ⟨h⟩]
    rfl
  map_rightUnitor S x v := by
    funext ⟨h⟩
    have he : IsEmpty ExtendedSurface.empty.surface.carrier := inferInstance
    have hin : IsEmpty (S.sum ExtendedSurface.empty).surface.carrier :=
      ⟨fun x => x.elim h.false he.false⟩
    refine (anomalyMap_mappingCylinder κ (S := S.sum ExtendedSurface.empty) (S' := S) _ _ _
      ⟨hin⟩ ⟨h⟩).trans ?_
    rw [anomalyTensor_tmul _ _ _ _ ⟨hin⟩ ⟨h⟩ ⟨he⟩, mul_comm]
    rfl
  map_braiding S S' x y := by
    funext ⟨h⟩
    have h₁ : IsEmpty S'.surface.carrier := ⟨fun s => h.false (Sum.inl s)⟩
    have h₂ : IsEmpty S.surface.carrier := ⟨fun s => h.false (Sum.inr s)⟩
    have hin : IsEmpty (S.sum S').surface.carrier := ⟨fun x => x.elim h₂.false h₁.false⟩
    refine (anomalyMap_mappingCylinder κ (S := S.sum S') (S' := S'.sum S) _ _ _ ⟨hin⟩
      ⟨h⟩).trans ?_
    rw [anomalyTensor_tmul _ _ _ _ ⟨hin⟩ ⟨h₂⟩ ⟨h₁⟩, anomalyTensor_tmul _ _ _ _ ⟨h⟩ ⟨h₁⟩ ⟨h₂⟩,
      mul_comm]

end BordismB.ExtendedTQFTSanity
