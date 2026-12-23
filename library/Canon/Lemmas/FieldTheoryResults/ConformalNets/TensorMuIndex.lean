/-
The μ-index of a tensor product of nets.
-/
import Canon.Lemmas.ConformalNet.MuIndexStandardForm
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorIndex
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectTensor

/-!
# The μ-index of a tensor product

On the tensor product of two vacuum sectors a tensor product of nets acts on two intervals and
their mirror images by the spatial tensor product of what the factors act by. So the tensor
product of two nets of finite μ-index has finite μ-index.

## Main results

* `ConformalNet.Net.TensorProduct.muIndex_ne_top`: it has finite μ-index.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open FieldTheoryResults.ConformalNets

section Operators

variable {M : VonNeumannAlgCat.{0}} (S : StandardForm M.alg)

/-- All operators on the space of a standard form. -/
abbrev operators : VonNeumannAlgCat.{0} := { space := S.space, alg := allOperators S.space }

/-- The left action of a standard form, as a map into all operators. -/
def leftOperators : M.Elements →ₗ[ℂ] (operators S).Elements :=
  toAllOperators S.rep.toAlgHom.toLinearMap

/-- The right action of a standard form, as a map into all operators. -/
def rightOperators : M.Elements →ₗ[ℂ] (operators S).Elements :=
  toAllOperators ((MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ S.right.toAlgHom.toLinearMap)

/-- The left action preserves the order of products. -/
theorem isOrientedHom_leftOperators : IsOrientedHom True (leftOperators S) :=
  ⟨Subtype.ext (_root_.map_one S.rep), fun x => Subtype.ext (StarHomClass.map_star S.rep x),
    fun _ x y => Subtype.ext (_root_.map_mul S.rep x y), fun h => absurd True.intro h,
    S.rep_normal⟩

/-- The right action reverses the order of products. -/
theorem isOrientedHom_rightOperators : IsOrientedHom False (rightOperators S) :=
  ⟨Subtype.ext (congrArg MulOpposite.unop (_root_.map_one S.right)),
    fun x => Subtype.ext ((congrArg MulOpposite.unop (StarHomClass.map_star S.right x)).trans
      (MulOpposite.unop_star _)),
    False.elim,
    fun _ x y => Subtype.ext ((congrArg MulOpposite.unop (_root_.map_mul S.right x y)).trans
      (MulOpposite.unop_mul _ _)),
    S.right_normal⟩

end Operators

/-- An operator that a unitary intertwines with another one is carried to it. -/
theorem conj_eq_of_apply {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : H ≃ₗᵢ[ℂ] K} {t : H →L[ℂ] H} {t' : K →L[ℂ] K} (h : ∀ v, U (t v) = t' (U v)) :
    U.conjStarAlgEquiv t = t' :=
  ContinuousLinearMap.ext fun v => (h (U.symm v)).trans (by rw [U.apply_symm_apply])

namespace Net

variable {A B T : Net}

/-- The mirrored actions of an interval are closed under adjoints. -/
theorem star_mem_mirroredActions (A : Net) (S : StandardForm (A.alg upperHalf).alg) {J : Interval}
    (j : Interval.Emb J upperHalf) :
    ∀ t ∈ A.mirroredActions S j, star t ∈ A.mirroredActions S j := by
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · refine Or.inl ⟨star x, ?_⟩
    show S.rep (A.map j (star x)) = star (S.rep (A.map j x))
    rw [A.map_star, StarHomClass.map_star]
  · refine Or.inr ⟨star x, ?_⟩
    show (S.right (A.map j (star x))).unop = star (S.right (A.map j x)).unop
    rw [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]

namespace TensorProduct

variable (τ : TensorProduct A B T)

include τ

variable (S : StandardForm (A.alg upperHalf).alg) (S' : StandardForm (B.alg upperHalf).alg)
  {P : StandardForm (spatialTensor (A.alg upperHalf).alg (B.alg upperHalf).alg)}
  {U : P.space ≃ₗᵢ[ℂ] HilbertTensor S.space S'.space}
  (hl : ∀ x v, U (P.rep (leftFactor _ x) v) = leftAmp (S.rep x) (U v))
  (hr : ∀ y v, U (P.rep (rightFactor _ y) v) = rightAmp (S'.rep y) (U v))
  (hl' : ∀ x v, U ((P.right (leftFactor _ x)).unop v) = leftAmp (S.right x).unop (U v))
  (hr' : ∀ y v, U ((P.right (rightFactor _ y)).unop v) = rightAmp (S'.right y).unop (U v))

include hl hr hl' hr'

/-- The unitary carries the actions of the factors into the tensor product of their algebras. -/
theorem conj_mem_of_mirroredActions {J : Interval} (j : Interval.Emb J upperHalf)
    (G : VonNeumannAlgebra S.space) (G' : VonNeumannAlgebra S'.space)
    (hG : A.mirroredActions S j ⊆ G) (hG' : B.mirroredActions S' j ⊆ G') :
    ∀ t ∈ T.mirroredActions (P.pullback (τ.iso upperHalf) (τ.bijective upperHalf)) j,
      U.conjStarAlgEquiv t ∈ spatialTensor G G' := by
  obtain ⟨R, hR⟩ := exists_map_conj U.symm (spatialTensor G G')
  have hR' : ∀ t, U.conjStarAlgEquiv t ∈ spatialTensor G G' ↔ t ∈ R := fun t => by
    rw [← conj_mem_iff_of_coe_eq hR, ← U.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
  have hmem : ∀ {t t'}, t' ∈ spatialTensor G G' → (∀ v, U (t v) = t' (U v)) → t ∈ R :=
    fun {t t'} h' h => (hR' t).1 (conj_eq_of_apply h ▸ h')
  set ST := P.pullback (τ.iso upperHalf) (τ.bijective upperHalf)
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · refine (hR' _).2 (τ.apply_mem ((isOrientedHom_leftOperators ST).comp (T.isOrientedHom j)
      (true_iff _).symm.to_iff) R (fun z x hz => ?_) (fun z y hz => ?_) z)
    · exact hmem (leftAmp_mem_spatialTensor (hG (Or.inl ⟨x, rfl⟩)))
        (show ∀ v, U (P.rep (τ.iso upperHalf (T.map j z)) v) = _ from
          (τ.map_left j z x hz).symm ▸ hl _)
    · exact hmem (rightAmp_mem_spatialTensor (hG' (Or.inl ⟨y, rfl⟩)))
        (show ∀ v, U (P.rep (τ.iso upperHalf (T.map j z)) v) = _ from
          (τ.map_right j z y hz).symm ▸ hr _)
  · refine (hR' _).2 (τ.apply_mem ((isOrientedHom_rightOperators ST).comp (T.isOrientedHom j)
      Iff.rfl) R (fun z x hz => ?_) (fun z y hz => ?_) z)
    · exact hmem (leftAmp_mem_spatialTensor (hG (Or.inr ⟨x, rfl⟩)))
        (show ∀ v, U ((P.right (τ.iso upperHalf (T.map j z))).unop v) = _ from
          (τ.map_left j z x hz).symm ▸ hl' _)
    · exact hmem (rightAmp_mem_spatialTensor (hG' (Or.inr ⟨y, rfl⟩)))
        (show ∀ v, U ((P.right (τ.iso upperHalf (T.map j z))).unop v) = _ from
          (τ.map_right j z y hz).symm ▸ hr' _)

/-- The actions of the two factors are among those of the tensor product. -/
theorem amp_mem_of_mirroredActions {J : Interval} (j : Interval.Emb J upperHalf) :
    (∀ s ∈ A.mirroredActions S j, leftAmp s ∈ U.conjStarAlgEquiv ''
        T.mirroredActions (P.pullback (τ.iso upperHalf) (τ.bijective upperHalf)) j) ∧
      ∀ s ∈ B.mirroredActions S' j, rightAmp s ∈ U.conjStarAlgEquiv ''
        T.mirroredActions (P.pullback (τ.iso upperHalf) (τ.bijective upperHalf)) j := by
  constructor
  · intro s hs
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := hs <;> obtain ⟨z, hz⟩ := (τ.bijective J).2 (leftFactor _ x) <;>
      subst hx
    · exact ⟨_, Or.inl ⟨z, rfl⟩, conj_eq_of_apply
        (show ∀ v, U (P.rep (τ.iso upperHalf (T.map j z)) v) = _ from
          (τ.map_left j z x hz).symm ▸ hl _)⟩
    · exact ⟨_, Or.inr ⟨z, rfl⟩, conj_eq_of_apply
        (show ∀ v, U ((P.right (τ.iso upperHalf (T.map j z))).unop v) = _ from
          (τ.map_left j z x hz).symm ▸ hl' _)⟩
  · intro s hs
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ := hs <;> obtain ⟨z, hz⟩ := (τ.bijective J).2 (rightFactor _ y) <;>
      subst hy
    · exact ⟨_, Or.inl ⟨z, rfl⟩, conj_eq_of_apply
        (show ∀ v, U (P.rep (τ.iso upperHalf (T.map j z)) v) = _ from
          (τ.map_right j z y hz).symm ▸ hr _)⟩
    · exact ⟨_, Or.inr ⟨z, rfl⟩, conj_eq_of_apply
        (show ∀ v, U ((P.right (τ.iso upperHalf (T.map j z))).unop v) = _ from
          (τ.map_right j z y hz).symm ▸ hr' _)⟩

omit τ hl hr hl' hr' in
/-- Sets of operators of `S` and `S'`, closed under adjoints, whose amplifications lie in a set
that lies in the tensor product of the generated algebras: the latter is generated by it. -/
theorem generated_eq_spatialTensor {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X : Set (HilbertTensor H K →L[ℂ] HilbertTensor H K)} {s : Set (H →L[ℂ] H)}
    {s' : Set (K →L[ℂ] K)} (hs : ∀ a ∈ s, star a ∈ s) (hs' : ∀ a ∈ s', star a ∈ s')
    (hX : X ⊆ spatialTensor (generated s) (generated s')) (hl₀ : ∀ a ∈ s, leftAmp a ∈ X)
    (hr₀ : ∀ a ∈ s', rightAmp a ∈ X) :
    generated X = spatialTensor (generated s) (generated s') := by
  refine le_antisymm (generated_le hX) (spatialTensor_le fun x hx y hy => ?_)
  rw [HilbertTensor.map_eq_mul]
  refine mul_mem ?_ ?_ <;> rw [← commutant_commutant (generated X), mem_commutant_iff] <;>
    intro g hg
  · exact (commute_leftAmp_of_generated hs
      (fun a ha => (mem_commutant_generated_iff.1 hg _ (hl₀ a ha)).1) hx).symm
  · exact (commute_rightAmp_of_generated hs'
      (fun a ha => (mem_commutant_generated_iff.1 hg _ (hr₀ a ha)).1) hy).symm

omit hl hr hl' hr' in
/-- **The tensor product of two nets of finite μ-index has finite μ-index.** -/
theorem muIndex_ne_top (hA : A.IsConformal) (hB : B.IsConformal) (hμA : A.muIndex ≠ ⊤)
    (hμB : B.muIndex ≠ ⊤) : T.muIndex ≠ ⊤ := by
  obtain ⟨S⟩ : Nonempty (StandardForm (A.alg upperHalf).alg) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hμA (iInf_of_empty _)
  obtain ⟨S'⟩ : Nonempty (StandardForm (B.alg upperHalf).alg) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hμB (iInf_of_empty _)
  have := hA.separable upperHalf
  have := hB.separable upperHalf
  obtain ⟨P, U, hl, hr, hl', hr', -⟩ := S.exists_tensor S'
  rw [A.muIndex_eq S] at hμA
  rw [B.muIndex_eq S'] at hμB
  let ST := P.pullback (τ.iso upperHalf) (τ.bijective upperHalf)
  let V : ST.space ≃ₗᵢ[ℂ] HilbertTensor S.space S'.space := U
  rw [T.muIndex_eq ST]
  refine ne_of_eq_of_ne (minimalIndex_eq_of_unitary V.symm ?_ ?_)
    (minimalIndex_spatialTensor_ne_top hμA hμB)
  · intro z
    obtain ⟨t, rfl⟩ := EquivLike.surjective V.conjStarAlgEquiv z
    rw [← V.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply, ← commutant_spatialTensor]
    refine (mem_commutant_conjStarAlgEquiv V (fun x => ?_) t).symm
    rw [← generated_eq_spatialTensor (X := V.conjStarAlgEquiv '' (T.mirroredActions ST _ ∪
      T.mirroredActions ST _)), mem_generated_image_conjStarAlgEquiv]
    · rintro a (ha | ha)
      exacts [Or.inl (star_mem_mirroredActions A S _ a ha),
        Or.inr (star_mem_mirroredActions A S _ a ha)]
    · rintro a (ha | ha)
      exacts [Or.inl (star_mem_mirroredActions B S' _ a ha),
        Or.inr (star_mem_mirroredActions B S' _ a ha)]
    · rintro _ ⟨a, ha | ha, rfl⟩
      · exact τ.conj_mem_of_mirroredActions S S' hl hr hl' hr' _ _ _
          (subset_union_left.trans (subset_generated _))
          (subset_union_left.trans (subset_generated _)) a ha
      · exact τ.conj_mem_of_mirroredActions S S' hl hr hl' hr' _ _ _
          (subset_union_right.trans (subset_generated _))
          (subset_union_right.trans (subset_generated _)) a ha
    · rintro a (ha | ha)
      · exact image_mono subset_union_left
          ((τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).1 a ha)
      · exact image_mono subset_union_right
          ((τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).1 a ha)
    · rintro a (ha | ha)
      · exact image_mono subset_union_left
          ((τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).2 a ha)
      · exact image_mono subset_union_right
          ((τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).2 a ha)
  · intro z
    obtain ⟨t, rfl⟩ := EquivLike.surjective V.conjStarAlgEquiv z
    rw [← V.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply]
    rw [← generated_eq_spatialTensor (X := V.conjStarAlgEquiv '' T.mirroredActions ST _),
      mem_generated_image_conjStarAlgEquiv]
    · exact star_mem_mirroredActions A S _
    · exact star_mem_mirroredActions B S' _
    · rintro _ ⟨a, ha, rfl⟩
      exact τ.conj_mem_of_mirroredActions S S' hl hr hl' hr' _ _ _
        (subset_generated _) (subset_generated _) a ha
    · exact (τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).1
    · exact (τ.amp_mem_of_mirroredActions S S' hl hr hl' hr' _).2

end TensorProduct

end Net

end ConformalNet
