import Canon.AlgebraicGeometry.DModule.TwistedFlag


noncomputable section

open scoped TensorProduct

namespace LieAlgebra

section Character

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

namespace ActionEnveloping

theorem ofSection_smul (a : A) (s : A ⊗[k] L) :
    ofSection α (a • s) = ofFun α a * ofSection α s := by
  induction s using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul b x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    simp only [ofSection, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

def twistIdeal (σ : actionIsotropy α →ₗ[A] A) : TwoSidedIdeal (ActionEnveloping α) :=
  TwoSidedIdeal.span (Set.range fun s : actionIsotropy α => ofSection α s - ofFun α (σ s))

theorem sub_mem_twistIdeal (σ : actionIsotropy α →ₗ[A] A) (s : actionIsotropy α) :
    ofSection α s - ofFun α (σ s) ∈ twistIdeal α σ :=
  TwoSidedIdeal.subset_span ⟨s, rfl⟩

theorem derivedIsotropyIdeal_le_twistIdeal (σ : actionIsotropy α →ₗ[A] A)
    (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0) :
    derivedIsotropyIdeal α ≤ twistIdeal α σ := by
  refine TwoSidedIdeal.span_le.mpr ?_
  rintro _ ⟨s, hs, rfl⟩
  have hmem := sub_mem_twistIdeal α σ ⟨s, hn hs⟩
  rw [hσn s hs, map_zero, sub_zero] at hmem
  exact hmem

end ActionEnveloping

theorem mkAlgHom_eq_zero_of_mem {R : Type*} [Ring R] [Algebra k R] {I : TwoSidedIdeal R} {z : R}
    (hz : z ∈ I) : RingQuot.mkAlgHom k (fun x y : R => x - y ∈ I) z = 0 := by
  have h := RingQuot.mkAlgHom_rel k (s := fun x y : R => x - y ∈ I) (x := z) (y := 0)
    (by rwa [sub_zero])
  rwa [map_zero] at h

abbrev TwistedDiffOpOfCharacter (σ : actionIsotropy α →ₗ[A] A) : Type _ :=
  RingQuot fun x y : ActionEnveloping α => x - y ∈ ActionEnveloping.twistIdeal α σ

def TwistedDiffOpOfCharacter.mk (σ : actionIsotropy α →ₗ[A] A) :
    ActionEnveloping α →ₐ[k] TwistedDiffOpOfCharacter α σ :=
  RingQuot.mkAlgHom k _

theorem TwistedDiffOpOfCharacter.mk_ofSection (σ : actionIsotropy α →ₗ[A] A)
    (s : actionIsotropy α) :
    mk α σ (ActionEnveloping.ofSection α s) = mk α σ (ActionEnveloping.ofFun α (σ s)) :=
  RingQuot.mkAlgHom_rel k (ActionEnveloping.sub_mem_twistIdeal α σ s)

def cartanToTwistedDiffOpOfCharacter (σ : actionIsotropy α →ₗ[A] A)
    (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0) :
    CartanDiffOp α →ₐ[k] TwistedDiffOpOfCharacter α σ :=
  RingQuot.liftAlgHom k ⟨TwistedDiffOpOfCharacter.mk α σ, fun _ _ hxy =>
    RingQuot.mkAlgHom_rel k (ActionEnveloping.derivedIsotropyIdeal_le_twistIdeal α σ hn hσn hxy)⟩

theorem cartanToTwistedDiffOpOfCharacter_mk (σ : actionIsotropy α →ₗ[A] A)
    (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0) (u : ActionEnveloping α) :
    cartanToTwistedDiffOpOfCharacter α σ hn hσn (RingQuot.mkAlgHom k _ u) =
      TwistedDiffOpOfCharacter.mk α σ u :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

end Character

section Identification

variable {k A L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L) (l : Module.Dual k (abstractCartan k L))

def TwistedDiffOpAt.mk : ActionEnveloping α →ₐ[k] TwistedDiffOpAt α η l :=
  (RingQuot.mkAlgHom k _).comp (RingQuot.mkAlgHom k _)

theorem TwistedDiffOpAt.mk_ofSection_eta (h : abstractCartan k L) :
    TwistedDiffOpAt.mk α η l (ActionEnveloping.ofSection α (η h)) =
      algebraMap k _ ((l + abstractRho k L) h) := by
  rw [TwistedDiffOpAt.mk, AlgHom.comp_apply, RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩,
    AlgHom.commutes]

theorem TwistedDiffOpAt.mk_ofSection_of_mem (s : A ⊗[k] L) (hs : s ∈ actionIsotropyDerived α) :
    TwistedDiffOpAt.mk α η l (ActionEnveloping.ofSection α s) = 0 := by
  have hmem : ActionEnveloping.ofSection α s ∈ ActionEnveloping.derivedIsotropyIdeal α :=
    TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩
  rw [TwistedDiffOpAt.mk, AlgHom.comp_apply, mkAlgHom_eq_zero_of_mem hmem, map_zero]

variable {α η l}

def twistedDiffOpAtToCharacter (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h)) :
    TwistedDiffOpAt α η l →ₐ[k] TwistedDiffOpOfCharacter α σ :=
  RingQuot.liftAlgHom k ⟨cartanToTwistedDiffOpOfCharacter α σ hn hσn, fun x y hxy => by
    obtain ⟨h, rfl, rfl⟩ := hxy
    rw [AlgHom.commutes, cartanToTwistedDiffOpOfCharacter_mk,
      TwistedDiffOpOfCharacter.mk_ofSection α σ ⟨η h, hη h⟩, hση, AlgHom.commutes,
      AlgHom.commutes]⟩

theorem twistedDiffOpAtToCharacter_mk (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h))
    (u : ActionEnveloping α) :
    twistedDiffOpAtToCharacter σ hη hn hσn hση (TwistedDiffOpAt.mk α η l u) =
      TwistedDiffOpOfCharacter.mk α σ u := by
  rw [TwistedDiffOpAt.mk, AlgHom.comp_apply, twistedDiffOpAtToCharacter,
    RingQuot.liftAlgHom_mkAlgHom_apply, cartanToTwistedDiffOpOfCharacter_mk]

theorem twistIdeal_le_ker (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h)) :
    ActionEnveloping.twistIdeal α σ ≤ TwoSidedIdeal.ker (TwistedDiffOpAt.mk α η l) := by
  let π := TwistedDiffOpAt.mk α η l
  let Q : Submodule A (A ⊗[k] L) :=
    { carrier := {s | s ∈ actionIsotropy α ∧ ∀ hs : s ∈ actionIsotropy α,
        π (ActionEnveloping.ofSection α s) = π (ActionEnveloping.ofFun α (σ ⟨s, hs⟩))}
      zero_mem' := ⟨zero_mem _, fun hs => by
        rw [show (⟨0, hs⟩ : actionIsotropy α) = 0 from rfl]
        simp only [map_zero]⟩
      add_mem' := by
        rintro s t ⟨hs, es⟩ ⟨ht, et⟩
        refine ⟨add_mem hs ht, fun hst => ?_⟩
        have hσ : σ ⟨s + t, hst⟩ = σ ⟨s, hs⟩ + σ ⟨t, ht⟩ := σ.map_add ⟨s, hs⟩ ⟨t, ht⟩
        rw [hσ]
        simp only [map_add, es hs, et ht]
      smul_mem' := by
        rintro a s ⟨hs, es⟩
        refine ⟨Submodule.smul_mem _ a hs, fun has => ?_⟩
        have hσ : σ ⟨a • s, has⟩ = a * σ ⟨s, hs⟩ := σ.map_smul a ⟨s, hs⟩
        rw [hσ, ActionEnveloping.ofSection_smul]
        simp only [map_mul, es hs] }
  have hQ : actionIsotropy α ≤ Q := by
    refine hspan.trans (sup_le ?_ ?_)
    · intro s hs
      refine ⟨hn hs, fun _ => ?_⟩
      rw [TwistedDiffOpAt.mk_ofSection_of_mem α η l s hs, hσn s hs, map_zero, map_zero]
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, rfl⟩
      refine ⟨hη h, fun _ => ?_⟩
      rw [TwistedDiffOpAt.mk_ofSection_eta α η l h, hση, AlgHom.commutes, AlgHom.commutes]
  refine TwoSidedIdeal.span_le.mpr ?_
  rintro _ ⟨⟨s, hs⟩, rfl⟩
  exact (TwoSidedIdeal.rel_iff _ _ _).mp ((TwoSidedIdeal.ker_ringCon π).mpr ((hQ hs).2 hs))

def characterToTwistedDiffOpAt (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h)) :
    TwistedDiffOpOfCharacter α σ →ₐ[k] TwistedDiffOpAt α η l :=
  RingQuot.liftAlgHom k ⟨TwistedDiffOpAt.mk α η l, fun _ _ hxy =>
    (TwoSidedIdeal.ker_ringCon _).mp
      ((TwoSidedIdeal.rel_iff _ _ _).mpr (twistIdeal_le_ker σ hη hn hspan hσn hση hxy))⟩

theorem characterToTwistedDiffOpAt_mk (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h))
    (u : ActionEnveloping α) :
    characterToTwistedDiffOpAt σ hη hn hspan hσn hση (TwistedDiffOpOfCharacter.mk α σ u) =
      TwistedDiffOpAt.mk α η l u :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ u

def twistedDiffOpAtEquiv (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h)) :
    TwistedDiffOpAt α η l ≃ₐ[k] TwistedDiffOpOfCharacter α σ :=
  AlgEquiv.ofAlgHom (twistedDiffOpAtToCharacter σ hη hn hσn hση)
    (characterToTwistedDiffOpAt σ hη hn hspan hσn hση)
    (RingQuot.ringQuot_ext' k _ _ (AlgHom.ext fun u =>
      (congrArg _ (characterToTwistedDiffOpAt_mk σ hη hn hspan hσn hση u)).trans
        (twistedDiffOpAtToCharacter_mk σ hη hn hσn hση u)))
    (RingQuot.ringQuot_ext' k _ _ (RingQuot.ringQuot_ext' k _ _ (AlgHom.ext fun u =>
      (congrArg _ (twistedDiffOpAtToCharacter_mk σ hη hn hσn hση u)).trans
        (characterToTwistedDiffOpAt_mk σ hη hn hspan hσn hση u))))

theorem twistedDiffOpAtEquiv_mk (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h))
    (u : ActionEnveloping α) :
    twistedDiffOpAtEquiv σ hη hn hspan hσn hση (TwistedDiffOpAt.mk α η l u) =
      TwistedDiffOpOfCharacter.mk α σ u :=
  twistedDiffOpAtToCharacter_mk σ hη hn hσn hση u

end Identification

end LieAlgebra
