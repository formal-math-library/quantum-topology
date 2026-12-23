/-
A torsor algebra with a point inside the functions of the trivial torsor.
-/
import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.TorsorOrder
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.OrderProperties

/-!
# Torsor algebras with a point are torsor orders

A point `x : A → K` of a torsor algebra `A` over `S` gives an equivariant embedding
`a ↦ (x ⊗ 1) ρ(a)` of `A` into the functions `K ⊗ H` of the trivial torsor, whose image is a
torsor order.

## Main definitions

* `RightComodule.IsAlgebraCoaction.pointEmbedding`: the embedding.
* `RightComodule.IsAlgebraCoaction.pointOrder`: its image.
* `HopfAlgebra.IsTorsorOrder.point`: the point of a torsor order.

## Main results

* `RightComodule.IsAlgebraCoaction.IsTorsor.isTorsorOrder_pointOrder`: the image is a torsor order.
* `HopfAlgebra.IsTorsorOrder.isTorsor_action`: a torsor order is a torsor algebra.
* `HopfAlgebra.IsTorsorOrder.pointOrder_point`: it is the image of itself.
* `HopfAlgebra.IsTorsorOrder.adjoin_map_eq`: change of the pair `S → K`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra

namespace RightComodule.IsAlgebraCoaction

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A} (hP : P.IsAlgebraCoaction) {K : Type*} [CommRing K] [Algebra k K]
  (x : A →ₐ[k] K)

/-- The map `a ↦ (x ⊗ 1) ρ(a)` of a point `x`. -/
def pointEmbedding : A →ₐ[k] K ⊗[k] H :=
  hP.act ((Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] H).comp x)
    (toConv Algebra.TensorProduct.includeRight)

/-- The embedding evaluates the first leg of the coaction at the point. -/
theorem pointEmbedding_apply (a : A) :
    hP.pointEmbedding x a = Algebra.TensorProduct.map x (AlgHom.id k H) (P.coact a) := by
  rw [pointEmbedding, act_apply]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Translation of a function on the group is the product of the two tautological points. -/
theorem cofree_comp_includeRight :
    toConv ((isAlgebraCoaction_cofree k H K).algHom.comp
        (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H)) =
      toConv ((Algebra.TensorProduct.includeLeft : K ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H).comp
          Algebra.TensorProduct.includeRight) *
        toConv Algebra.TensorProduct.includeRight := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [AlgHom.convMul_apply, ofConv_toConv, AlgHom.comp_apply, algHom_apply]
  refine (cofree_coact_one_tmul h).trans ?_
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Translation fixes the functions on the base, as maps of algebras. -/
theorem cofree_comp_includeLeft :
    (isAlgebraCoaction_cofree k H K).algHom.comp
        (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] H) =
      (Algebra.TensorProduct.includeLeft : K ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H).comp
        Algebra.TensorProduct.includeLeft :=
  AlgHom.ext fun c ↦ cofree_coact_tmul_one c

/-- The embedding commutes with translation, as maps of algebras. -/
theorem cofree_comp_pointEmbedding :
    (isAlgebraCoaction_cofree k H K).algHom.comp (hP.pointEmbedding x) =
      (Algebra.TensorProduct.map (hP.pointEmbedding x) (AlgHom.id k H)).comp hP.algHom := by
  rw [algHom_eq_act hP, hP.comp_act, pointEmbedding, hP.comp_act, ← AlgHom.comp_assoc,
    ofConv_toConv, cofree_comp_includeLeft, cofree_comp_includeRight, ← hP.act_act]
  congr 1
  · rw [AlgHom.comp_assoc, show toConv
      ((Algebra.TensorProduct.includeLeft : K ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H).comp
        Algebra.TensorProduct.includeRight) = toConv ((Algebra.TensorProduct.includeLeft :
          K ⊗[k] H →ₐ[k] (K ⊗[k] H) ⊗[k] H).comp
            (toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H)).ofConv) from rfl,
      ← hP.comp_act]
    exact AlgHom.ext fun a ↦ by simp
  · exact congrArg toConv (AlgHom.ext fun h ↦ by simp)

/-- The coaction carried to the trivial torsor. -/
theorem cofree_coact_pointEmbedding (a : A) : (cofree k H K).coact (hP.pointEmbedding x a) =
    Algebra.TensorProduct.map (hP.pointEmbedding x) (AlgHom.id k H) (P.coact a) :=
  DFunLike.congr_fun (hP.cofree_comp_pointEmbedding x) a

/-- The point is the embedding followed by evaluation at the unit. -/
theorem rid_map_counit_pointEmbedding (a : A) :
    (Algebra.TensorProduct.rid k k K)
        (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.counitAlgHom k H)
          (hP.pointEmbedding x a)) = x a := by
  rw [pointEmbedding_apply]
  conv_rhs => rw [← P.rid_lTensor_counit_coact a]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add u v hu hv => simp only [map_add, hu, hv]

variable {S : Type*} [CommRing S] [Algebra k S] [Algebra S A] [IsScalarTower k S A]
  [Algebra S K] [IsScalarTower k S K] (hx : ∀ s, x (algebraMap S A s) = algebraMap S K s)
  (hinv : P.IsInvariantOver S)

/-- The embedding as a map over the base. -/
def pointEmbeddingOver : A →ₐ[S] K ⊗[k] H :=
  { (hP.pointEmbedding x).toRingHom with
    commutes' := fun s ↦ by
      show hP.pointEmbedding x (algebraMap S A s) = algebraMap S (K ⊗[k] H) s
      rw [pointEmbedding, hP.act_algebraMap hinv, Algebra.TensorProduct.algebraMap_apply]
      simp [hx] }

/-- The image of the embedding. -/
def pointOrder : Subalgebra S (K ⊗[k] H) :=
  (hP.pointEmbeddingOver x hx hinv).range

omit [IsScalarTower k S A] in
/-- Membership in the image. -/
theorem mem_pointOrder {z : K ⊗[k] H} :
    z ∈ hP.pointOrder x hx hinv ↔ ∃ a, hP.pointEmbedding x a = z :=
  Iff.rfl

namespace IsTorsor

variable {hP} (h : hP.IsTorsor S)
include h hx

/-- The embedding is injective when `S → K` is. -/
theorem injective_pointEmbedding [FaithfulSMul S K] :
    Function.Injective (hP.pointEmbedding x) := by
  have := h.faithfullyFlat
  let x' : A →ₐ[k] K ⊗[S] A :=
    ((Algebra.TensorProduct.includeLeft : K →ₐ[S] K ⊗[S] A).restrictScalars k).comp x
  let y : A →ₐ[k] K ⊗[S] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[S] K ⊗[S] A).restrictScalars k
  have hxy : ∀ s : S, x' (algebraMap S A s) = y (algebraMap S A s) := fun s ↦ by
    simp [x', y, hx, Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨g, hg, -⟩ := h.existsUnique_act_eq x' y hxy
  let κ : K ⊗[k] H →ₐ[k] K ⊗[S] A := Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : K →ₐ[S] K ⊗[S] A).restrictScalars k) g.ofConv
    fun _ _ ↦ Commute.all _ _
  have hκ : κ.comp (hP.pointEmbedding x) = y := by
    rw [pointEmbedding, hP.comp_act, ← AlgHom.comp_assoc,
      show κ.comp Algebra.TensorProduct.includeLeft =
        (Algebra.TensorProduct.includeLeft : K →ₐ[S] K ⊗[S] A).restrictScalars k from
        AlgHom.ext fun c ↦ by simp [κ],
      show toConv (κ.comp (toConv (Algebra.TensorProduct.includeRight :
        H →ₐ[k] K ⊗[k] H)).ofConv) = g from
        congrArg toConv (AlgHom.ext fun c ↦ by simp [κ])]
    exact hg
  refine fun a b hab ↦ ?_
  have h1 : (1 : K) ⊗ₜ[S] a = 1 ⊗ₜ b := by
    rw [show (1 : K) ⊗ₜ[S] a = κ (hP.pointEmbedding x a) from (DFunLike.congr_fun hκ a).symm, hab]
    exact DFunLike.congr_fun hκ b
  have hinj : Function.Injective fun c : A ↦ (1 : K) ⊗ₜ[S] c := by
    have e : (fun c : A ↦ (1 : K) ⊗ₜ[S] c) =
        (Algebra.linearMap S K).rTensor A ∘ (TensorProduct.lid S A).symm :=
      funext fun c ↦ by simp
    rw [e]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (FaithfulSMul.algebraMap_injective S K)).comp (TensorProduct.lid S A).symm.injective
  exact hinj h1

omit hx in
/-- The embedding tensored with the group is injective. -/
theorem injective_map_pointEmbedding (hx : ∀ s, x (algebraMap S A s) = algebraMap S K s)
    [FaithfulSMul S K] :
    Function.Injective (Algebra.TensorProduct.map (hP.pointEmbedding x) (AlgHom.id k H)) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (h.injective_pointEmbedding x hx)

/-- **The image of a torsor algebra with a point is a torsor order.** -/
theorem isTorsorOrder_pointOrder [FaithfulSMul S K] :
    IsTorsorOrder (hP.pointOrder x hx h.isInvariantOver) := by
  set T := hP.pointOrder x hx h.isInvariantOver
  let ι : A →ₐ[k] T.restrictScalars k :=
    (hP.pointEmbedding x).codRestrict _ fun a ↦ ⟨a, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨ι.toLinearMap.rTensor H (P.coact a), ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    exact (hP.cofree_coact_pointEmbedding x a).symm
  · rintro c ⟨a, ha⟩
    have hfix : P.coact a = a ⊗ₜ 1 := by
      refine h.injective_map_pointEmbedding x hx ?_
      rw [← hP.cofree_coact_pointEmbedding, show hP.pointEmbedding x a = c ⊗ₜ[k] (1 : H) from ha,
        cofree_coact_tmul_one]
      simp [show hP.pointEmbedding x a = c ⊗ₜ[k] (1 : H) from ha]
    obtain ⟨s, hs⟩ := h.mem_range_algebraMap (mem_invariants.mpr hfix)
    refine ⟨s, ?_⟩
    have hxa := hP.rid_map_counit_pointEmbedding x a
    rw [show hP.pointEmbedding x a = c ⊗ₜ[k] (1 : H) from ha] at hxa
    rw [← hx, hs, ← hxa]
    simp
  · intro c
    let w : A ⊗[S] A := h.shearInv (1 ⊗ₜ c)
    have hw := h.relShear_shearInv ((1 : A) ⊗ₜ c)
    have key : ∀ w : A ⊗[S] A, Algebra.TensorProduct.map (hP.pointEmbedding x) (AlgHom.id k H)
        (hP.relShear h.isInvariantOver w) ∈ (orderShear T).range := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
      | tmul a b =>
        refine ⟨ι a ⊗ₜ ι b, ?_⟩
        rw [relShear_tmul, map_mul, ← hP.cofree_coact_pointEmbedding]
        refine (orderShear_tmul T (ι a) (ι b)).trans ?_
        simp [ι]
        rfl
    have := key (h.shearInv (1 ⊗ₜ c))
    rwa [hw, Algebra.TensorProduct.map_tmul, map_one] at this

omit hx in
/-- Equivariant isomorphisms that respect the points have the same image. -/
theorem pointOrder_eq_of_equiv {A' : Type*} [CommRing A'] [Algebra k A'] [Algebra S A']
    [IsScalarTower k S A'] {P' : RightComodule k H A'} {hP' : P'.IsAlgebraCoaction}
    (h' : hP'.IsTorsor S) {x' : A' →ₐ[k] K} (hx : ∀ s, x (algebraMap S A s) = algebraMap S K s)
    (hx' : ∀ s, x' (algebraMap S A' s) = algebraMap S K s) (f : A' ≃ₐ[k] A)
    (hf : P'.IsEquivariant P f.toAlgHom.toLinearMap) (hfx : x.comp f.toAlgHom = x') :
    hP'.pointOrder x' hx' h'.isInvariantOver = hP.pointOrder x hx h.isInvariantOver := by
  have e : (hP.pointEmbedding x).comp f.toAlgHom = hP'.pointEmbedding x' := by
    rw [pointEmbedding, pointEmbedding, hP'.act_comp_of_isEquivariant hP hf, AlgHom.comp_assoc,
      hfx]
  ext z
  rw [mem_pointOrder, mem_pointOrder, ← e]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨f a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨f.symm a, by simpa using ha⟩⟩

/-- The same image means equivariantly isomorphic, compatibly with the points. -/
theorem exists_equiv_of_pointOrder_eq [FaithfulSMul S K] {A' : Type*} [CommRing A'] [Algebra k A']
    [Algebra S A'] [IsScalarTower k S A'] {P' : RightComodule k H A'} {hP' : P'.IsAlgebraCoaction}
    (h' : hP'.IsTorsor S) {x' : A' →ₐ[k] K} (hx' : ∀ s, x' (algebraMap S A' s) = algebraMap S K s)
    (hT : hP'.pointOrder x' hx' h'.isInvariantOver = hP.pointOrder x hx h.isInvariantOver) :
    ∃ f : A' ≃ₐ[k] A, (∀ s, f (algebraMap S A' s) = algebraMap S A s) ∧
      P'.IsEquivariant P f.toAlgHom.toLinearMap ∧ x.comp f.toAlgHom = x' := by
  have hι : Function.Injective (hP.pointEmbeddingOver x hx h.isInvariantOver) :=
    h.injective_pointEmbedding x hx
  have hι' : Function.Injective (hP'.pointEmbeddingOver x' hx' h'.isInvariantOver) :=
    h'.injective_pointEmbedding x' hx'
  let f : A' ≃ₐ[S] A := (AlgEquiv.ofInjective _ hι').trans
    ((Subalgebra.equivOfEq _ _ hT).trans (AlgEquiv.ofInjective _ hι).symm)
  have hfe : ∀ a, hP.pointEmbedding x (f a) = hP'.pointEmbedding x' a := fun a ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective _ hι).apply_symm_apply
      (Subalgebra.equivOfEq _ _ hT (AlgEquiv.ofInjective _ hι' a)))
  refine ⟨f.restrictScalars k, f.commutes, LinearMap.ext fun a ↦
    h.injective_map_pointEmbedding x hx ?_, AlgHom.ext fun a ↦ ?_⟩
  · change Algebra.TensorProduct.map (hP.pointEmbedding x) (AlgHom.id k H)
        ((f.restrictScalars k).toAlgHom.toLinearMap.rTensor H (P'.coact a)) =
      Algebra.TensorProduct.map _ _ (P.coact (f a))
    rw [← hP.cofree_coact_pointEmbedding, hfe, hP'.cofree_coact_pointEmbedding]
    induction P'.coact a using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [hfe]
    | add u v hu hv => simp only [map_add, hu, hv]
  · refine (hP.rid_map_counit_pointEmbedding x (f a)).symm.trans (Eq.trans ?_
      (hP'.rid_map_counit_pointEmbedding x' a))
    rw [hfe]

end IsTorsor

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra.IsTorsorOrder

open RightComodule

variable {k H K S : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K]
  [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K] {T : Subalgebra S (K ⊗[k] H)}
  (hT : IsTorsorOrder T)

/-- The point of an order: evaluation at the unit. -/
def point (T : Subalgebra S (K ⊗[k] H)) : T →ₐ[k] K :=
  ((Algebra.TensorProduct.rid k k K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.counitAlgHom k H))).comp
      (T.val.restrictScalars k)

omit hT in
/-- The point lies over `S → K`. -/
theorem point_algebraMap (T : Subalgebra S (K ⊗[k] H)) (s : S) :
    point T (algebraMap S T s) = algebraMap S K s := by
  simp [point, Algebra.TensorProduct.algebraMap_apply]

include hT in
/-- The point carries an order back to itself. -/
theorem pointEmbedding_point (t : T) :
    hT.isAlgebraCoaction_action.pointEmbedding (point T) t = (t : K ⊗[k] H) := by
  let E : K ⊗[k] H →ₐ[k] K := (Algebra.TensorProduct.rid k k K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.counitAlgHom k H))
  have hΦ : ∀ y, Algebra.TensorProduct.map E (AlgHom.id k H) ((cofree k H K).coact y) = y :=
    fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c h =>
      rw [← mul_one c, ← one_mul h, ← Algebra.TensorProduct.tmul_mul_tmul,
        (isAlgebraCoaction_cofree k H K).coact_mul, map_mul, cofree_coact_tmul_one,
        cofree_coact_one_tmul]
      have key : ∀ z : H ⊗[k] H, Algebra.TensorProduct.map E (AlgHom.id k H)
          (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H) (AlgHom.id k H) z) =
          1 ⊗ₜ TensorProduct.lid k H ((counit (R := k) (A := H)).rTensor H z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [E, TensorProduct.smul_tmul']
        | add a b ha hb => simp only [map_add, ha, hb, tmul_add]
      rw [key, Coalgebra.rTensor_counit_comul]
      simp [E]
  rw [IsAlgebraCoaction.pointEmbedding_apply]
  refine Eq.trans ?_ (hΦ (t : K ⊗[k] H))
  rw [← hT.map_action_coact, ← AlgHom.comp_apply (Algebra.TensorProduct.map E (AlgHom.id k H)),
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  rfl

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) [FaithfulSMul S K]

include hμ in
/-- A torsor order is a torsor algebra. -/
theorem isTorsor_action : hT.isAlgebraCoaction_action.IsTorsor S := by
  have hinv : hT.action.IsInvariantOver S := fun s ↦ (hT.mem_invariants_iff hμ _).mpr ⟨s, rfl⟩
  refine ⟨hinv, hT.faithfullyFlat hμ, ?_⟩
  have e : ∀ z, hT.isAlgebraCoaction_action.relShear hinv z =
      hT.isAlgebraCoaction_action.shearOver (hT.mem_invariants_iff hμ) z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [IsAlgebraCoaction.relShear_tmul, IsAlgebraCoaction.shearOver_tmul]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [show ⇑(hT.isAlgebraCoaction_action.relShear hinv) = _ from funext e]
  exact hT.bijective_shearOver hμ

include hμ in
/-- A torsor order is the image of itself. -/
theorem pointOrder_point : hT.isAlgebraCoaction_action.pointOrder (point T) (point_algebraMap T)
    (hT.isTorsor_action hμ).isInvariantOver = T := by
  ext z
  rw [IsAlgebraCoaction.mem_pointOrder]
  exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, hT.pointEmbedding_point]; exact t.2,
    fun hz ↦ ⟨⟨z, hz⟩, hT.pointEmbedding_point _⟩⟩

variable {K' : Type*} [CommRing K'] [Algebra k K'] (ψ : K →ₐ[k] K')

omit hT [FaithfulSMul S K] in
/-- Translation commutes with a change of the base. -/
theorem cofree_coact_map (a : K ⊗[k] H) :
    (cofree k H K').coact (Algebra.TensorProduct.map ψ (AlgHom.id k H) a) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map ψ (AlgHom.id k H)) (AlgHom.id k H)
        ((cofree k H K).coact a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul c h =>
    rw [← mul_one c, ← one_mul h, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
      (isAlgebraCoaction_cofree k H K).coact_mul, (isAlgebraCoaction_cofree k H K').coact_mul,
      map_mul, cofree_coact_tmul_one, cofree_coact_one_tmul]
    simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, cofree_coact_tmul_one,
      cofree_coact_one_tmul]
    congr 1
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp
    | add u v hu hv => simp only [map_add, hu, hv]

variable {S' : Type*} [CommRing S'] [Algebra k S'] [Algebra S' K'] [IsScalarTower k S' K']

omit [FaithfulSMul S K] in
include hT in
/-- The algebra generated by the image of an order is stable. -/
theorem isStable_adjoin_map : (cofree k H K').IsStable (Subalgebra.toSubmodule
    ((Algebra.adjoin S' (Algebra.TensorProduct.map ψ (AlgHom.id k H) ''
      (T : Set (K ⊗[k] H)))).restrictScalars k)) := by
  set U := Algebra.adjoin S' (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H)))
  let ι : T.restrictScalars k →ₐ[k] U.restrictScalars k :=
    ((Algebra.TensorProduct.map ψ (AlgHom.id k H)).comp (T.restrictScalars k).val).codRestrict _
      fun t ↦ (Subalgebra.mem_restrictScalars k).2
        (Algebra.subset_adjoin ⟨(t : K ⊗[k] H), t.2, rfl⟩)
  let W := (Algebra.TensorProduct.map (U.restrictScalars k).val (AlgHom.id k H)).range
  have hgen : ∀ a ∈ U, (isAlgebraCoaction_cofree k H K').algHom a ∈ W := fun a ha ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨w, hw⟩ := hT.isStable t ht
      refine ⟨ι.toLinearMap.rTensor H w, ?_⟩
      refine Eq.trans ?_ (cofree_coact_map ψ t).symm
      rw [← hw]
      clear hw
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [ι]
      | add u v hu hv =>
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) hu hv
    | algebraMap s =>
      refine ⟨(⟨algebraMap S' _ s, U.algebraMap_mem s⟩ : U.restrictScalars k) ⊗ₜ 1, ?_⟩
      refine (Algebra.TensorProduct.map_tmul ..).trans ?_
      refine Eq.trans ?_ (congrArg (cofree k H K').coact
        (Algebra.TensorProduct.algebraMap_apply s)).symm
      refine Eq.trans ?_ (cofree_coact_tmul_one _).symm
      simp [Algebra.TensorProduct.algebraMap_apply]
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  intro a ha
  exact hgen a ha

omit [FaithfulSMul S K] in
include hT in
/-- Translation is free on the algebra generated by the image of an order. -/
theorem free_adjoin_map (h : H) : (1 : K' ⊗[k] H) ⊗ₜ h ∈ (orderShear (Algebra.adjoin S'
    (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H))))).range := by
  set Ψ := Algebra.TensorProduct.map ψ (AlgHom.id k H) with hΨ
  set U := Algebra.adjoin S' (Ψ '' (T : Set (K ⊗[k] H)))
  let ι : T.restrictScalars k →ₐ[k] U.restrictScalars k :=
    (Ψ.comp (T.restrictScalars k).val).codRestrict _
      fun t ↦ (Subalgebra.mem_restrictScalars k).2
        (Algebra.subset_adjoin ⟨(t : K ⊗[k] H), t.2, rfl⟩)
  obtain ⟨z, hz⟩ := hT.free h
  refine ⟨Algebra.TensorProduct.map ι ι z, ?_⟩
  have key : ∀ z, orderShear U (Algebra.TensorProduct.map ι ι z) =
      Algebra.TensorProduct.map Ψ (AlgHom.id k H) (orderShear T z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, orderShear_tmul, orderShear_tmul, map_mul, hΨ,
        ← cofree_coact_map]
      simp [ι, hΨ]
    | add u v hu hv => simp only [map_add, hu, hv]
  refine (key z).trans ?_
  rw [show orderShear T z = _ from hz]
  simp

omit [FaithfulSMul S K] in
include hT in
/-- **The order generated by the image under a map of pairs** is an order when it lies in one,
and is then equal to it. -/
theorem adjoin_map_eq {T' : Subalgebra S' (K' ⊗[k] H)} (hT' : IsTorsorOrder T')
    (hμ : IsNormalizedIntegral μ)
    (hle : ∀ t ∈ T, Algebra.TensorProduct.map ψ (AlgHom.id k H) t ∈ T') :
    Algebra.adjoin S' (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H))) =
      T' := by
  have hU : Algebra.adjoin S'
      (Algebra.TensorProduct.map ψ (AlgHom.id k H) '' (T : Set (K ⊗[k] H))) ≤ T' :=
    Algebra.adjoin_le (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht)
  exact IsTorsorOrder.eq_of_le hμ hT' ⟨hT.isStable_adjoin_map ψ,
    fun c hc ↦ hT'.mem_range c (hU hc), hT.free_adjoin_map ψ⟩ hU

end HopfAlgebra.IsTorsorOrder

end
