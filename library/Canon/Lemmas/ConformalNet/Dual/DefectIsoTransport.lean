/-
Fusions and sectors carried along isomorphisms of defects.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.VonNeumann.ConnesFusion.MiddleTransport
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm

/-!
# Transport along isomorphisms of defects

Fusions of defects, their horizontal fusions of sectors, vacuum and identity sectors and the
second triangle identity are carried along isomorphisms of the defects.

## Main definitions

* `ConformalNet.BicolouredNet.Fusion.congr`: a fusion of isomorphic defects.

## Main results

* `ConformalNet.Sector.IsVacuum.congr`, `ConformalNet.Sector.IsHorizontalFusion.congr`.
* `ConformalNet.Sector.IsLeftIdentity.congr`, `ConformalNet.Sector.IsRightIdentity.congr`.
* `ConformalNet.BicolouredNet.satisfiesTriangle'_congr`: the triangle identity.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net}

namespace Sector

/-- A vacuum sector, carried along an isomorphism, is one. -/
theorem IsVacuum.congr {D E : BicolouredNet A B} (α : DefectIso D E) {H : Sector E E}
    (h : H.IsVacuum) : ((H.congrUpper α).congrLower α).IsVacuum := by
  obtain ⟨S, U, hl, hr⟩ := h
  refine ⟨S.pullback (α.hom _) (α.bijective _), U, fun x v => hl (α.hom _ x) v, fun y v => ?_⟩
  refine (hr (α.hom _ y) v).trans (congrArg (fun a : H.space →L[ℂ] H.space => a (U v)) ?_)
  show H.lower _ _ (E.map _ (α.hom _ y)) = H.lower _ _ (α.hom _ (D.map _ y))
  rw [α.natural]

/-- A vertical fusion, with the lower defect replaced by an isomorphic one. -/
theorem IsVerticalFusion.congrLower {D E F F' : BicolouredNet A B} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (h : IsVerticalFusion H K L) (α : DefectIso F' F) :
    IsVerticalFusion H (K.congrLower α) (L.congrLower α) := by
  obtain ⟨S, R, U, hl, hr⟩ := h
  obtain ⟨R'⟩ := S.nonempty_relativeTensorProduct H.toBimodule (K.congrLower α).toBimodule
  obtain ⟨e, he⟩ := R.exists_unitary_of_middle R' (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  have hlow : ∀ {M : Sector D F} (y : (F'.alg BiInterval.standard).Elements),
      ((M.congrLower α).toBimodule.right y).unop = (M.toBimodule.right (α.hom _ y)).unop :=
    fun {M} y => by
      show M.lower _ _ (α.hom _ (F'.map _ y)) = M.lower _ _ (F.map _ (α.hom _ y))
      rw [α.natural]
  have hK : ∀ y : (F'.alg BiInterval.standard).Elements,
      ((K.congrLower α).toBimodule.right y).unop = (K.toBimodule.right (α.hom _ y)).unop :=
    fun y => by
      show K.lower _ _ (α.hom _ (F'.map _ y)) = K.lower _ _ (F.map _ (α.hom _ y))
      rw [α.natural]
  refine ⟨S, R', e.trans U, fun x v => ?_, fun y v => ?_⟩
  · refine Eq.trans (congrArg U ?_) (hl x (e v))
    exact DFunLike.congr_fun (R'.ext_tmul
      (A := (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space) ∘L R'.toBimodule.left x)
      (B := R.toBimodule.left x ∘L (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space))
      fun η η' => by
        show e (R'.toBimodule.left x (R'.tmul η η')) = R.toBimodule.left x (e (R'.tmul η η'))
        rw [R'.left_tmul_comp, he _ (S.boundedVectorsComp (H.toBimodule.left x)
            (ConnesFusion.left_comp_right _ x) η) _ (fun _ => rfl),
          he η η _ (fun _ => rfl), R.left_tmul_comp]) v
  · refine Eq.trans (congrArg U ?_) ((hr (α.hom _ y) (e v)).trans
      (congrArg (fun a : L.space →L[ℂ] L.space => a (U (e v))) (hlow y).symm))
    exact DFunLike.congr_fun (R'.ext_tmul
      (A := (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space) ∘L (R'.toBimodule.right y).unop)
      (B := (R.toBimodule.right (α.hom _ y)).unop ∘L
        (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space))
      fun η η' => by
        show e ((R'.toBimodule.right y).unop (R'.tmul η η')) =
          (R.toBimodule.right (α.hom _ y)).unop (e (R'.tmul η η'))
        rw [R'.tmul_right, he η η _ (fun _ => rfl), he η η _ (fun _ => rfl), R.tmul_right, hK]
        rfl) v

/-- A sector, carried along the identity of its upper defect. -/
theorem congrUpper_refl {D E : BicolouredNet A B} (H : Sector D E) :
    H.congrUpper (DefectIso.refl D) = H :=
  rfl

/-- A sector, carried along the identity of its lower defect. -/
theorem congrLower_refl {D E : BicolouredNet A B} (H : Sector D E) :
    H.congrLower (DefectIso.refl E) = H :=
  rfl

variable {D₁ E₁ D₁' E₁' : BicolouredNet A B} {D₂ E₂ D₂' E₂' : BicolouredNet B C}

/-- A gluing gives one of the sectors carried along isomorphisms, on a unitarily equivalent
space. -/
theorem Gluing.exists_congr {H : Sector D₁ E₁} {K : Sector D₂ E₂} (G : Gluing H K)
    (δ₁ : DefectIso D₁' D₁) (ε₁ : DefectIso E₁' E₁) (δ₂ : DefectIso D₂' D₂)
    (ε₂ : DefectIso E₂' E₂) :
    ∃ (G' : Gluing ((H.congrUpper δ₁).congrLower ε₁) ((K.congrUpper δ₂).congrLower ε₂))
      (e : G'.space ≃ₗᵢ[ℂ] G.space),
      (∀ a T, G.ActsOnFirst a T → G'.ActsOnFirst a
        ((e.symm.toContinuousLinearEquiv : G.space →L[ℂ] G'.space) ∘L T ∘L
          (e.toContinuousLinearEquiv : G'.space →L[ℂ] G.space))) ∧
      ∀ b T, G.ActsOnSecond b T → G'.ActsOnSecond b
        ((e.symm.toContinuousLinearEquiv : G.space →L[ℂ] G'.space) ∘L T ∘L
          (e.toContinuousLinearEquiv : G'.space →L[ℂ] G.space)) := by
  obtain ⟨R⟩ := G.std.nonempty_relativeTensorProduct
    ((H.congrUpper δ₁).congrLower ε₁).firstBimodule
    ((K.congrUpper δ₂).congrLower ε₂).secondBimodule
  obtain ⟨e, he⟩ := G.product.exists_unitary_of_middle R (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
  refine ⟨⟨G.std, R⟩, e, fun a T h ξ ξ' η hξ => e.injective ?_, fun b T h ξ η => e.injective ?_⟩
  · show e (e.symm (T (e (R.tmul ξ η)))) = e (R.tmul ξ' η)
    rw [e.apply_symm_apply, he ξ ⟨ξ.1, ξ.2⟩ η fun _ => rfl, he ξ' ⟨ξ'.1, ξ'.2⟩ η fun _ => rfl]
    exact h _ _ _ hξ
  · show e (e.symm (T (e (R.tmul ξ η)))) = e (R.tmul ξ (b η))
    rw [e.apply_symm_apply, he ξ ⟨ξ.1, ξ.2⟩ η fun _ => rfl]
    exact (h _ _).trans (he ξ ⟨ξ.1, ξ.2⟩ (b η) fun _ => rfl).symm

end Sector

namespace BicolouredNet.Fusion

variable {D D' : BicolouredNet A B} {E E' : BicolouredNet B C} {F F' : BicolouredNet A C}

/-- A fusion of isomorphic defects, with an isomorphic result. -/
def congr (φ : Fusion D E F) (δ : DefectIso D' D) (ε : DefectIso E' E) (κ : DefectIso F F') :
    Fusion D' E' F' where
  left I := (κ.hom I).comp ((φ.left I).comp (δ.hom I.leftPart))
  right I := (κ.hom I).comp ((φ.right I).comp (ε.hom I.rightPart))
  left_natural {I J} f f' hf x := by
    show κ.hom J (φ.left J (δ.hom _ (D'.map f' x))) = _
    rw [δ.natural, φ.left_natural f f' hf]
    exact κ.natural f _
  right_natural {I J} f f' hf x := by
    show κ.hom J (φ.right J (ε.hom _ (E'.map f' x))) = _
    rw [ε.natural, φ.right_natural f f' hf]
    exact κ.natural f _
  left_white {J I} g g' hg x := by
    show κ.hom I (φ.left I (δ.hom _ (D'.white g' x))) = _
    rw [δ.natural_white, φ.left_white g g' hg]
    exact κ.natural_white g x
  right_black {J I} g g' hg x := by
    show κ.hom I (φ.right I (ε.hom _ (E'.black g' x))) = _
    rw [ε.natural_black, φ.right_black g g' hg]
    exact κ.natural_black g x
  generate I := by
    obtain ⟨hsub, hmin⟩ := φ.generate I
    refine ⟨?_, fun R hR y hy => ?_⟩
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact Subtype.prop _
    · obtain ⟨x, hx⟩ := (κ.bijective I).2 ⟨y, hy⟩
      rw [show y = ((κ.hom I x : (F'.alg I).Elements) :
        (F'.alg I).space →L[ℂ] (F'.alg I).space) from (congrArg Subtype.val hx).symm]
      refine IsNormalMap.apply_mem_of_generators (hmin (subset_generated _))
        (κ.hom I).rep (κ.hom I).isNormalMap_rep R ?_ x
      rintro s (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · obtain ⟨z, rfl⟩ := (δ.bijective _).2 z
        exact ⟨φ.left I (δ.hom _ z), rfl, hR (Or.inl ⟨z, rfl⟩)⟩
      · obtain ⟨z, rfl⟩ := (ε.bijective _).2 z
        exact ⟨φ.right I (ε.hom _ z), rfl, hR (Or.inr ⟨z, rfl⟩)⟩
  realised := by
    obtain ⟨H, K, hH, hK, G, π, hinj, hn, h₁, h₂⟩ := φ.realised
    obtain ⟨G', e, e₁, e₂⟩ := G.exists_congr δ δ ε ε
    let σ : NormalStarAlgHom (F'.alg BiInterval.standard).alg (F.alg BiInterval.standard).alg :=
      κ.symm.hom _
    refine ⟨_, _, hH.congr δ, hK.congr ε, G',
      (e.symm.conjStarAlgEquiv.toStarAlgHom).comp (π.comp σ.toStarAlgHom),
      fun x y h => (κ.symm.bijective _).1 (hinj (e.symm.conjStarAlgEquiv.injective h)), ?_,
      fun x => ?_, fun y => ?_⟩
    · have h := (hn.comp σ).compress (e.toContinuousLinearEquiv : G'.space →L[ℂ] G.space)
        e.toLinearIsometry.norm_toContinuousLinearMap_le
      rwa [e.adjoint_eq_symm] at h
    · have h := e₁ _ _ (h₁ (δ.hom _ x))
      rwa [← κ.symm_hom_apply BiInterval.standard (φ.left BiInterval.standard (δ.hom _ x))] at h
    · have h := e₂ _ _ (h₂ (ε.hom _ y))
      rwa [← κ.symm_hom_apply BiInterval.standard (φ.right BiInterval.standard (ε.hom _ y))] at h

/-- A fusion, carried along identities. -/
theorem congr_refl (φ : Fusion D E F) :
    φ.congr (DefectIso.refl D) (DefectIso.refl E) (DefectIso.refl F) = φ :=
  rfl

end BicolouredNet.Fusion

namespace Sector

variable {D₁ E₁ D₁' E₁' : BicolouredNet A B} {D₂ E₂ D₂' E₂' : BicolouredNet B C}
    {F₁ F₂ F₁' F₂' : BicolouredNet A C}

/-- Horizontal fusion is carried along isomorphisms of all six defects. -/
theorem IsHorizontalFusion.congr {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
    {H : Sector D₁ E₁} {K : Sector D₂ E₂} {L : Sector F₁ F₂}
    (h : IsHorizontalFusion φ ψ H K L) (δ₁ : DefectIso D₁' D₁)
        (ε₁ : DefectIso E₁' E₁)
    (δ₂ : DefectIso D₂' D₂) (ε₂ : DefectIso E₂' E₂) {κ₁ : DefectIso F₁ F₁'}
    {κ₂ : DefectIso F₂ F₂'} {κ₁' : DefectIso F₁' F₁}
        {κ₂' : DefectIso F₂' F₂}
    (h₁ : ∀ I x, κ₁'.hom I (κ₁.hom I x) = x) (h₂ : ∀ I x, κ₂'.hom I (κ₂.hom I x) = x) :
    IsHorizontalFusion (φ.congr δ₁ δ₂ κ₁) (ψ.congr ε₁ ε₂ κ₂)
      ((H.congrUpper δ₁).congrLower ε₁) ((K.congrUpper δ₂).congrLower ε₂)
      ((L.congrUpper κ₁').congrLower κ₂') := by
  obtain ⟨G, U, hw, hb, hu₁, hu₂, hl₁, hl₂⟩ := h
  obtain ⟨G', e, e₁, e₂⟩ := G.exists_congr δ₁ ε₁ δ₂ ε₂
  refine ⟨G', e.trans U, fun J hJ x => e₁ _ _ (hw J hJ x),
    fun J hJ y => e₂ _ _ (hb J hJ y), fun I hI x => ?_, fun I hI y => ?_, fun I hI x => ?_,
    fun I hI y => ?_⟩
  · have h := e₁ _ _ (hu₁ I hI (δ₁.hom _ x))
    rwa [← h₁ I (φ.left I (δ₁.hom _ x))] at h
  · have h := e₂ _ _ (hu₂ I hI (δ₂.hom _ y))
    rwa [← h₁ I (φ.right I (δ₂.hom _ y))] at h
  · have h := e₁ _ _ (hl₁ I hI (ε₁.hom _ x))
    rwa [← h₂ I (ψ.left I (ε₁.hom _ x))] at h
  · have h := e₂ _ _ (hl₂ I hI (ε₂.hom _ y))
    rwa [← h₂ I (ψ.right I (ε₂.hom _ y))] at h

variable {D D' F : BicolouredNet A B}

/-- A left identity sector, carried along an isomorphism of the defect. -/
theorem IsLeftIdentity.congr {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {L : Sector F D}
    (h : L.IsLeftIdentity φ) (β : DefectIso D' D) :
    (L.congrLower β).IsLeftIdentity (φ.congr (.refl _) β
        (.refl _)) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  refine ⟨Φ, hΦ, (H.congrUpper β).congrLower β, U, l, r, hH.congr β, hl, hr, fun x v => ?_,
    fun y v => ?_, fun x v => h₃ (β.hom _ x) v⟩
  · refine Eq.trans (congrArg (fun z => U (H.upper _ BiInterval.isUpper_standard z v)) ?_) (h₁ x v)
    exact β.natural_white l x
  · refine Eq.trans (congrArg (fun z => U (H.upper _ BiInterval.isUpper_standard z v)) ?_)
      (h₂ (β.hom _ y) v)
    exact β.natural r y

/-- A right identity sector, carried along an isomorphism of the defect. -/
theorem IsRightIdentity.congr {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {L : Sector F D}
    (h : L.IsRightIdentity φ) (β : DefectIso D' D) :
    (L.congrLower β).IsRightIdentity (φ.congr β (.refl _)
        (.refl _)) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  refine ⟨Φ, hΦ, (H.congrUpper β).congrLower β, U, l, r, hH.congr β, hl, hr, fun x v => ?_,
    fun y v => ?_, fun x v => h₃ (β.hom _ x) v⟩
  · refine Eq.trans (congrArg (fun z => U (H.upper _ BiInterval.isUpper_standard z v)) ?_)
      (h₁ (β.hom _ x) v)
    exact β.natural l x
  · refine Eq.trans (congrArg (fun z => U (H.upper _ BiInterval.isUpper_standard z v)) ?_) (h₂ y v)
    exact β.natural_black r y

end Sector

namespace BicolouredNet

/-- **The second triangle identity is carried along isomorphisms of the defects.** -/
theorem satisfiesTriangle'_congr {F F' : BicolouredNet A B} {G G' : BicolouredNet B A}
    {FG FG' : BicolouredNet A A} {GF GF' : BicolouredNet B B} {φ : Fusion F G FG}
    {ψ : Fusion G F GF} {η : Sector (identity B) GF} {ε : Sector FG (identity A)}
    (h : SatisfiesTriangle' φ ψ η ε) (β : DefectIso F' F) (γ : DefectIso G' G)
    (κ₁ : DefectIso FG FG') (κ₂ : DefectIso GF GF') {κ₁' : DefectIso FG' FG}
    {κ₂' : DefectIso GF' GF}
    (h₁ : ∀ I x, κ₁'.hom I (κ₁.hom I x) = x) (h₂ : ∀ I x, κ₂'.hom I (κ₂.hom I x) = x) :
    SatisfiesTriangle' (φ.congr β γ κ₁) (ψ.congr γ β κ₂) (η.congrLower κ₂')
      (ε.congrUpper κ₁') := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr, hVrl⟩ := h
  refine ⟨X, P, Q, Y, a.congr (.refl _) γ (.refl _), b.congr κ₂' γ (.refl _),
    c.congr γ κ₁' (.refl _), d.congr γ (.refl _) (.refl _), α,
    (H.congrUpper γ).congrLower γ, U₁, U₂, V, l.congrLower γ, r.congrLower γ, fun I => ?_,
    hH.congr γ, ?_, ?_, hV, hl.congr γ, hr.congr γ, hVrl.congrLower γ⟩
  · obtain ⟨ha, hb, hc⟩ := hass I
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · show α.hom I (b.left I (κ₂'.hom _ (κ₂.hom _ (ψ.left _ (γ.hom _ x))))) = _
      rw [h₂]
      exact ha _
    · show α.hom I (b.left I (κ₂'.hom _ (κ₂.hom _ (ψ.right _ (β.hom _ x))))) =
        c.right I (κ₁'.hom _ (κ₁.hom _ (φ.left _ (β.hom _ x))))
      rw [h₂, h₁]
      exact hb _
    · show α.hom I (b.right I (γ.hom _ x)) =
        c.right I (κ₁'.hom _ (κ₁.hom _ (φ.right _ (γ.hom _ x))))
      rw [h₁]
      exact hc _
  · have h := hU₁.congr (.refl _) κ₂' γ γ (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
    rwa [Sector.congrUpper_refl, Sector.congrUpper_refl, Sector.congrLower_refl] at h
  · have h := hU₂.congr γ γ κ₁' (.refl _) (κ₁ := .refl _) (κ₁' := .refl _) (κ₂ := .refl _)
      (κ₂' := .refl _) (fun _ _ => rfl) fun _ _ => rfl
    rwa [Sector.congrLower_refl, Sector.congrUpper_refl, Sector.congrLower_refl] at h

end BicolouredNet

end ConformalNet
