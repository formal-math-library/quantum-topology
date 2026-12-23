/-
The four vacuum circles of a zigzag glued to one.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.ConformalNet.Dual.FoldForms
import Canon.Lemmas.ConformalNet.Dual.SectorTensorFusion
import Canon.Lemmas.ConformalNet.Dual.StretchedInvertible
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.VonNeumann.ConnesFusion.SecondFactorRep
import Canon.Lemmas.VonNeumann.ConnesFusion.StandardFactor

/-!
# A zigzag on one circle

The first space of a zigzag is a vacuum circle beside one of the coevaluation, the second one of
the evaluation beside a vacuum circle, and they are glued along three arcs in a chain. The first
and the last circle are standard modules of their arcs, and so are absorbed: what remains is the
circle of the coevaluation, and on it the four pieces of a zigzag act as one arc, read along the
fold coordinates.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.exists_zigzagRep`: the zigzag represented on the gluing.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

open BiInterval

variable {A T T' P : Net}

variable {τ : TensorProduct A A.reverse T} {τ' : TensorProduct A.reverse A T'}
  {π : TensorProduct T A P} {π' : TensorProduct A T' P} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T'} {X : BicolouredNet A P} {Y : BicolouredNet P A}
  {φX : BicolouredNet.TensorProduct (TensorUnit.unitRight A) π' (BicolouredNet.identity A) s X}
  {φY : BicolouredNet.TensorProduct π (TensorUnit.unitLeft A) r (BicolouredNet.identity A) Y}
  {C : CircleRep A} {Hs : Sector s s} {Hr : Sector r r} {H : Sector X X} {K : Sector Y Y}
  {UH : H.space ≃ₗᵢ[ℂ] HilbertTensor C.identitySector.space Hs.space}
  {UK : K.space ≃ₗᵢ[ℂ] HilbertTensor Hr.space C.identitySector.space}

/-- An element of the threefold product on the first factor. -/
theorem TensorProduct.IsAssociated.exists_leftFactor (hτ : τ.IsAssociated τ' π π') {I : Interval}
    {z : (P.alg I).Elements} {x : (A.alg I).Elements} (hz : π'.iso I z = leftFactor _ x) :
    ∃ a, π.iso I z = leftFactor _ a ∧ τ.iso I a = leftFactor _ x := by
  obtain ⟨a, ha⟩ := (τ.bijective I).2 (leftFactor _ x)
  obtain ⟨p, hp⟩ := (π.bijective I).2 (leftFactor _ a)
  have h := (π'.bijective I).1 (((hτ I).1 x a p ha hp).trans hz.symm)
  exact ⟨a, h ▸ hp, ha⟩

/-- An element of the threefold product on the middle factor. -/
theorem TensorProduct.IsAssociated.exists_middleFactor (hτ : τ.IsAssociated τ' π π')
    {I : Interval} {z : (P.alg I).Elements} {b : (T'.alg I).Elements}
    {y : (A.reverse.alg I).Elements} (hz : π'.iso I z = rightFactor _ b)
    (hb : τ'.iso I b = leftFactor _ y) :
    ∃ a, π.iso I z = leftFactor _ a ∧ τ.iso I a = rightFactor _ y := by
  obtain ⟨a, ha⟩ := (τ.bijective I).2 (rightFactor _ y)
  obtain ⟨p, hp⟩ := (π.bijective I).2 (leftFactor _ a)
  have h := (π'.bijective I).1 (((hτ I).2.1 y a p b ha hp hb).trans hz.symm)
  exact ⟨a, h ▸ hp, ha⟩

/-- An element of the threefold product on the last factor. -/
theorem TensorProduct.IsAssociated.rightFactor_eq (hτ : τ.IsAssociated τ' π π')
    {I : Interval} {z : (P.alg I).Elements} {b : (T'.alg I).Elements} {y : (A.alg I).Elements}
    (hz : π'.iso I z = rightFactor _ b) (hb : τ'.iso I b = rightFactor _ y) :
    π.iso I z = rightFactor _ y := by
  obtain ⟨p, hp⟩ := (π.bijective I).2 (rightFactor _ y)
  have h := (π'.bijective I).1 (((hτ I).2.2 y p b hp hb).trans hz.symm)
  exact h ▸ hp

/-- **The second module is standard on the last two factors of the middle algebra.** -/
theorem exists_secondModule (hτ : τ.IsAssociated τ' π π') (Ur : Hr.space ≃ₗᵢ[ℂ] C.space)
    (hW : gluingWhite.hi - gluingWhite.lo < 4)
    (hW' : gluingWhite.reverse.hi - gluingWhite.reverse.lo < 4)
    (hrl : ∀ J (h : J.IsWhite) (hJ : J.hi - J.lo < 4) z y,
      τ.iso J z = leftFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J hJ y (Ur v))
    (hrr : ∀ J (h : J.IsWhite) (hJ : J.reverse.hi - J.reverse.lo < 4) z y,
      τ.iso J z = rightFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J.reverse hJ y (Ur v))
    (hK : Sector.IsTensor φY φY Hr C.identitySector K UK)
    {S₃ : StandardForm (A.reverse.alg gluingInterval).alg} (U₃ : S₃.space ≃ₗᵢ[ℂ] C.space)
    {S₄ : StandardForm (A.alg gluingInterval).alg} (U₄ : S₄.space ≃ₗᵢ[ℂ] C.space)
    (hU₃ : ∀ y v, U₃ (S₃.rep y v) =
      C.act gluingWhite.reverse hW' (A.reverse.map toGluingWhite y) (U₃ v))
    (hU₄ : ∀ y v, U₄ (S₄.rep y v) = C.act gluingWhite hW (A.map toGluingWhite y) (U₄ v))
    {S' : StandardForm (spatialTensor (A.reverse.alg gluingInterval).alg
      (A.alg gluingInterval).alg)}
    (u' : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₃.space S₄.space)
    (hu'l : ∀ x v, u' (S'.rep (leftFactor _ x) v) = leftAmp (S₃.rep x) (u' v))
    (hu'r : ∀ y v, u' (S'.rep (rightFactor _ y) v) = rightAmp (S₄.rep y) (u' v))
    (hu'l' : ∀ x v, u' ((S'.right (leftFactor _ x)).unop v) = leftAmp (S₃.right x).unop (u' v))
    (hu'r' : ∀ y v, u' ((S'.right (rightFactor _ y)).unop v) = rightAmp (S₄.right y).unop (u' v))
    (σ' : NormalStarAlgHom
      (spatialTensor (A.reverse.alg gluingInterval).alg (A.alg gluingInterval).alg)
      (T'.alg gluingInterval).alg) (hτσ : ∀ b, τ'.iso gluingInterval (σ' b) = b)
    (ι : NormalStarAlgHom (spatialTensor (A.alg gluingInterval).alg
      (spatialTensor (A.reverse.alg gluingInterval).alg (A.alg gluingInterval).alg))
      (P.alg gluingInterval).alg)
    (hιl : ∀ x, π'.iso gluingInterval (ι (leftFactor _ x)) = leftFactor _ x)
    (hιr : ∀ y, π'.iso gluingInterval (ι (rightFactor _ y)) = rightFactor _ (σ' y)) :
    ∃ W : S'.space ≃ₗᵢ[ℂ] K.space,
      (∀ y v, W (S'.rep y v) = K.secondBimodule.left (ι (rightFactor _ y)) (W v)) ∧
      (∀ n m, (∀ v, U₃ ((S₃.right m).unop v) =
          C.act gluingWhite hW (A.map toGluingWhite n) (U₃ v)) →
        ∀ v, W ((S'.right (leftFactor _ m)).unop v) =
          K.secondBimodule.left (ι (leftFactor _ n)) (W v)) ∧
      (∀ z u m, φY.iso _ z = leftFactor _ u →
        (∀ v, U₃ ((S₃.right m).unop v) =
          Ur (Hr.upper _ BiInterval.isUpper_rightPart u (Ur.symm (U₃ v)))) →
          ∀ v, W ((S'.right (leftFactor _ m)).unop v) =
            K.upper _ BiInterval.isUpper_rightPart z (W v)) ∧
      ∀ z y m, φY.iso _ z = rightFactor _ y →
        (∀ v, U₄ ((S₄.right m).unop v) =
          C.identitySector.upper _ BiInterval.isUpper_rightPart y (U₄ v)) →
          ∀ v, W ((S'.right (rightFactor _ m)).unop v) =
            K.upper _ BiInterval.isUpper_rightPart z (W v) := by
  refine (exists_tensorCongr (U₃.trans Ur.symm) (U₄ : _ ≃ₗᵢ[ℂ] C.identitySector.space)).elim
    fun m₀ hm₀ => ?_
  have hml := hm₀.1
  have hmr := hm₀.2
  let W : S'.space ≃ₗᵢ[ℂ] K.space := (u'.trans m₀).trans UK.symm
  have hUK : ∀ v, UK (W v) = m₀ (u' v) := fun v => UK.apply_symm_apply _
  have hW₃ : ∀ y v, W (S'.rep (leftFactor _ y) v) =
      K.secondBimodule.left (ι (rightFactor _ (leftFactor _ y))) (W v) := fun y v =>
    UK.injective <| by
      refine (hτ.exists_middleFactor (hιr (leftFactor _ y)) (hτσ _)).elim fun a ha => ?_
      refine Eq.trans ?_ ((hK.1 _ _ _ (W v)).1 _ (π.map_left toGluingWhite _ a ha.1)).symm
      rw [hUK, hu'l]
      refine (hml (S₃.rep y) _ (fun w => ?_) _).trans (congrArg _ (hUK v).symm)
      refine Ur.injective ((Ur.apply_symm_apply _).trans (Eq.trans ?_ (hrr gluingWhite
        isWhite_gluingWhite hW' _ _ (τ.map_right toGluingWhite _ y ha.2) _).symm))
      exact (hU₃ y w).trans (congrArg _ (Ur.apply_symm_apply _).symm)
  have hW₄ : ∀ y v, W (S'.rep (rightFactor _ y) v) =
      K.secondBimodule.left (ι (rightFactor _ (rightFactor _ y))) (W v) := fun y v =>
    UK.injective <| by
      refine Eq.trans ?_ ((hK.1 _ _ _ (W v)).2 _ (π.map_right toGluingWhite _ y
        (hτ.rightFactor_eq (hιr _) (hτσ _)))).symm
      rw [hUK, hu'r]
      refine (hmr (S₄.rep y) _ (fun w => ?_) _).trans (congrArg _ (hUK v).symm)
      exact (hU₄ y w).trans (congrArg (fun T : C.space →L[ℂ] C.space => T (U₄ w))
        (C.identitySector_white gluingWhite isWhite_gluingWhite hW _).symm)
  refine ⟨W, fun y => DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators
    (Q := spatialTensor (A.reverse.alg gluingInterval).alg (A.alg gluingInterval).alg) le_rfl
    S'.rep (K.secondBimodule.left.comp (ι.comp (rightFactorHom _ _)).toStarAlgHom) S'.rep_normal
    (K.secondBimodule.left_normal.comp (ι.comp (rightFactorHom _ _)))
    W.toLinearIsometry.toContinuousLinearMap (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl, ContinuousLinearMap.ext (hW₃ ⟨x, hx⟩), ?_⟩
        rw [star_leftFactor]
        exact ContinuousLinearMap.ext (hW₃ (star ⟨x, hx⟩))
      · refine ⟨rightFactor _ ⟨x, hx⟩, rfl, ContinuousLinearMap.ext (hW₄ ⟨x, hx⟩), ?_⟩
        rw [star_rightFactor]
        exact ContinuousLinearMap.ext (hW₄ (star ⟨x, hx⟩))) y),
    fun n m hm v => UK.injective ?_, fun z u m hz hm v => UK.injective ?_,
    fun z y m hz hm v => UK.injective ?_⟩
  · refine (hτ.exists_leftFactor (hιl n)).elim fun a ha => ?_
    refine Eq.trans ?_ ((hK.1 _ _ _ (W v)).1 _ (π.map_left toGluingWhite _ a ha.1)).symm
    rw [hUK, hu'l']
    refine (hml _ _ (fun w => ?_) _).trans (congrArg _ (hUK v).symm)
    refine Ur.injective ((Ur.apply_symm_apply _).trans (Eq.trans ?_ (hrl gluingWhite
      isWhite_gluingWhite hW _ _ (τ.map_left toGluingWhite _ _ ha.2) _).symm))
    exact (hm w).trans (congrArg _ (Ur.apply_symm_apply _).symm)
  · refine Eq.trans ?_ ((hK.2.2.1 _ _ z (W v)).1 u hz).symm
    rw [hUK, hu'l']
    refine (hml _ _ (fun w => ?_) _).trans (congrArg _ (hUK v).symm)
    exact Ur.injective ((Ur.apply_symm_apply _).trans (hm w))
  · refine Eq.trans ?_ ((hK.2.2.1 _ _ z (W v)).2 y hz).symm
    rw [hUK, hu'r']
    exact (hmr _ _ (fun w => hm w) _).trans (congrArg _ (hUK v).symm)

/-- **The gluing is the circle of the coevaluation.** Over standard forms of the gluing arcs in
which the vacuum circles and the one of the evaluation act by their arcs, the operators that come
from the first and the last circle and from that of the evaluation arrive on the circle of the
coevaluation as right actions of the middle algebra. -/
theorem exists_gluingCircle (hτ : τ.IsAssociated τ' π π')
    (hA : A.IsConformal) (Us : Hs.space ≃ₗᵢ[ℂ] C.space) (Ur : Hr.space ≃ₗᵢ[ℂ] C.space)
    (hB : gluingBlack.hi - gluingBlack.lo < 4)
    (hB' : gluingBlack.reverse.hi - gluingBlack.reverse.lo < 4)
    (hW : gluingWhite.hi - gluingWhite.lo < 4)
    (hW' : gluingWhite.reverse.hi - gluingWhite.reverse.lo < 4)
    (hsl : ∀ J (h : J.IsBlack) (hJ : J.reverse.hi - J.reverse.lo < 4) z y,
      τ'.iso J z = leftFactor _ y → ∀ v, Us (Hs.black J h z v) = C.act J.reverse hJ y (Us v))
    (hsr : ∀ J (h : J.IsBlack) (hJ : J.hi - J.lo < 4) z y,
      τ'.iso J z = rightFactor _ y → ∀ v, Us (Hs.black J h z v) = C.act J hJ y (Us v))
    (hrl : ∀ J (h : J.IsWhite) (hJ : J.hi - J.lo < 4) z y,
      τ.iso J z = leftFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J hJ y (Ur v))
    (hrr : ∀ J (h : J.IsWhite) (hJ : J.reverse.hi - J.reverse.lo < 4) z y,
      τ.iso J z = rightFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J.reverse hJ y (Ur v))
    (hH : Sector.IsTensor φX φX C.identitySector Hs H UH)
    (hK : Sector.IsTensor φY φY Hr C.identitySector K UK)
    {S₁ : StandardForm (A.alg gluingInterval).alg} (U₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
    {S₃ : StandardForm (A.reverse.alg gluingInterval).alg} (U₃ : S₃.space ≃ₗᵢ[ℂ] C.space)
    {S₄ : StandardForm (A.alg gluingInterval).alg} (U₄ : S₄.space ≃ₗᵢ[ℂ] C.space)
    (hU₁ : ∀ x v, U₁ ((S₁.right x).unop v) = C.act gluingBlack hB (A.map toGluingBlack x) (U₁ v))
    (hU₃ : ∀ y v, U₃ (S₃.rep y v) =
      C.act gluingWhite.reverse hW' (A.reverse.map toGluingWhite y) (U₃ v))
    (hU₄ : ∀ y v, U₄ (S₄.rep y v) = C.act gluingWhite hW (A.map toGluingWhite y) (U₄ v)) :
    ∃ (G : Sector.Gluing H K) (e : G.space ≃ₗᵢ[ℂ] C.space)
      (Ψ : (Y.alg BiInterval.standard.rightPart).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      IsNormalMap (fun y => Ψ y) ∧
      (∀ y, G.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y) (Ψ y)) ∧
      (∀ z x n m, φX.iso _ z = leftFactor _ x →
        (∀ v, U₁ (S₁.rep n v) =
          C.identitySector.upper _ BiInterval.isUpper_leftPart x (U₁ v)) →
        (∀ v, U₃ ((S₃.right m).unop v) = C.act gluingWhite hW (A.map toGluingWhite n) (U₃ v)) →
          ∀ w, e (G.product.toBimodule.left z w) =
            C.act gluingBlack.reverse hB' (A.reverse.map toGluingBlack m) (e w)) ∧
      (∀ z y, φX.iso _ z = rightFactor _ y → ∀ w, e (G.product.toBimodule.left z w) =
        Us (Hs.upper _ BiInterval.isUpper_leftPart y (Us.symm (e w)))) ∧
      (∀ z u m, φY.iso _ z = leftFactor _ u →
        (∀ v, U₃ ((S₃.right m).unop v) =
          Ur (Hr.upper _ BiInterval.isUpper_rightPart u (Ur.symm (U₃ v)))) →
          ∀ w, e (Ψ z w) = C.act gluingBlack.reverse hB' (A.reverse.map toGluingBlack m) (e w)) ∧
      ∀ z y m, φY.iso _ z = rightFactor _ y →
        (∀ v, U₄ ((S₄.right m).unop v) =
          C.identitySector.upper _ BiInterval.isUpper_rightPart y (U₄ v)) →
          ∀ w, e (Ψ z w) = C.act gluingBlack hB (A.map toGluingBlack m) (e w) := by
  have := fun I => hA.separable I
  have : TopologicalSpace.SeparableSpace (A.reverse.alg gluingInterval).space := hA.separable _
  have := HilbertTensor.separableSpace (H := (A.reverse.alg gluingInterval).space)
    (K := (A.alg gluingInterval).space)
  refine (S₃.exists_tensor S₄).elim fun S' h' => h'.elim fun u' h₃₄ => ?_
  refine (S₁.exists_tensor S').elim fun S h' => h'.elim fun u h₁ => ?_
  -- the middle algebra read as a threefold product
  refine ((τ'.iso gluingInterval).exists_inverse (τ'.bijective _)).elim fun σ' hσ => ?_
  have hσ₂ := hσ.2
  refine ((NormalStarAlgHom.id (A.alg gluingInterval).alg).exists_bijective_tensor
    Function.bijective_id (τ'.iso gluingInterval) (τ'.bijective _)).elim fun Φ hΦs => ?_
  have hΦ := hΦs.1
  let E := Φ.comp (π'.iso gluingInterval)
  have hE : Function.Bijective E := hΦ.comp (π'.bijective gluingInterval)
  refine (E.exists_inverse hE).elim fun ι hι => ?_
  have hι₂ := hι.2
  have hEι : ∀ z, E (ι z) = z := fun z => congrArg (fun f => f z) hι₂
  have hτσ : ∀ b, τ'.iso gluingInterval (σ' b) = b := fun b => congrArg (fun f => f b) hσ₂
  have hιl : ∀ x, π'.iso gluingInterval (ι (leftFactor _ x)) = leftFactor _ x := fun x =>
    hΦ.1 ((hEι _).trans (hΦs.2.1 x).symm)
  have hιr : ∀ y, π'.iso gluingInterval (ι (rightFactor _ y)) = rightFactor _ (σ' y) := fun y =>
    hΦ.1 ((hEι _).trans ((congrArg _ (hτσ y).symm).trans (hΦs.2.2 _).symm))
  let X' := H.firstBimodule.restrict (.id _) ι
  let Y' := K.secondBimodule.restrict ι (.id _)
  let X₁ := C.identitySector.firstBimodule
  let X₂ := Hs.firstBimodule.restrict (.id _) σ'
  -- the right factors of the first module
  have ha₁ : ∀ x v, UH ((X'.right (leftFactor _ x)).unop v) =
      leftAmp (X₁.right x).unop (UH v) := fun x v =>
    (hH.2.1 _ _ _ v).1 _ (π'.map_left toGluingBlack _ x (hιl x))
  have ha₂ : ∀ y v, UH ((X'.right (rightFactor _ y)).unop v) =
      rightAmp (X₂.right y).unop (UH v) := fun y v =>
    (hH.2.1 _ _ _ v).2 _ (π'.map_right toGluingBlack _ _ (hιr y))
  have hU : ∀ x v, U₁ ((S₁.right x).unop v) = (X₁.right x).unop (U₁ v) := fun x v =>
    (hU₁ x v).trans (congrArg (fun T : C.space →L[ℂ] C.space => T (U₁ v))
      (C.identitySector_black gluingBlack isBlack_gluingBlack hB _).symm)
  refine (exists_secondModule hτ Ur hW hW' hrl hrr hK U₃ U₄ hU₃ hU₄ u' h₃₄.1 h₃₄.2.1 h₃₄.2.2.1
    h₃₄.2.2.2.1 σ' hτσ ι hιl hιr).elim fun W hWs => ?_
  have hWl := hWs.1
  -- the fusion is the circle of the coevaluation
  refine (S.nonempty_relativeTensorProduct X' Y').elim fun R => ?_
  refine (R.exists_standardFactorEquiv (X₁ := X₁) (X₂ := X₂) u h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 UH
    ha₁ ha₂ U₁ hU W hWl).elim fun e he => ?_
  let G : Sector.Gluing H K := ⟨S.pullback E hE, R.pullbackMiddle E hE ι hEι⟩
  let e' : G.space ≃ₗᵢ[ℂ] C.space := e.trans Us
  refine (R.exists_rep_second (K.upper _ BiInterval.isUpper_rightPart)
    (K.upper_normal _ _) fun y n => (K.white_upper_comm isWhite_gluingWhite
      BiInterval.isUpper_rightPart
      (by norm_num [BiInterval.standard, BiInterval.rightPart, gluingWhite]) _ y).symm).elim
    fun Ψ hΨ => ?_
  refine ⟨G, e', Ψ, hΨ.1, fun y ξ η => hΨ.2 y _ η, fun z x n m hz hn hm w => ?_,
    fun z y hz w => ?_, fun z u m hz hm w => ?_, fun z y m hz hm w => ?_⟩
  · refine (congrArg Us (he.1 z (C.identitySector.upper _ BiInterval.isUpper_leftPart x) n
      (leftFactor _ m) (fun w => (hH.2.2.1 _ _ z w).1 x hz) hn (hWs.2.1 n m hm) w)).trans ?_
    exact hsl gluingBlack isBlack_gluingBlack hB' _ _
      (τ'.map_left toGluingBlack _ _ (hτσ _)) _
  · refine (congrArg Us (he.2.1 z (Hs.upper _ BiInterval.isUpper_leftPart y)
      (fun w => (hH.2.2.1 _ _ z w).2 y hz) (fun b => Hs.firstBimodule.left_right_comm y (σ' b))
      w)).trans ?_
    exact congrArg (fun q => Us (Hs.upper _ BiInterval.isUpper_leftPart y q))
      (Us.symm_apply_apply (e w)).symm
  · refine (congrArg Us (he.2.2 (K.upper _ BiInterval.isUpper_rightPart z) (Ψ z)
      (leftFactor _ m) (hWs.2.2.1 z u m hz hm) (fun ξ η => hΨ.2 z ξ η) w)).trans ?_
    exact hsl gluingBlack isBlack_gluingBlack hB' _ _
      (τ'.map_left toGluingBlack _ _ (hτσ _)) _
  · refine (congrArg Us (he.2.2 (K.upper _ BiInterval.isUpper_rightPart z) (Ψ z)
      (rightFactor _ m) (hWs.2.2.2 z y m hz hm) (fun ξ η => hΨ.2 z ξ η) w)).trans ?_
    exact hsr gluingBlack isBlack_gluingBlack hB _ _
      (τ'.map_right toGluingBlack _ _ (hτσ _)) _

/-- **The zigzag represented on the gluing of the four circles.** The sector `Hs` of the
coevaluation and `Hr` of the evaluation sit on the circle by `Us`, `Ur`, their black respectively
white intervals and the parts of their upper halves left over acting in their places. -/
theorem CircleRep.IsVacuum.exists_zigzagRep (hC : C.IsVacuum) (hA : A.IsConformal)
    (hτ : τ.IsAssociated τ' π π') (Us : Hs.space ≃ₗᵢ[ℂ] C.space) (Ur : Hr.space ≃ₗᵢ[ℂ] C.space)
    (hsl : ∀ J (h : J.IsBlack) (hJ : J.reverse.hi - J.reverse.lo < 4) z y,
      τ'.iso J z = leftFactor _ y → ∀ v, Us (Hs.black J h z v) = C.act J.reverse hJ y (Us v))
    (hsr : ∀ J (h : J.IsBlack) (hJ : J.hi - J.lo < 4) z y,
      τ'.iso J z = rightFactor _ y → ∀ v, Us (Hs.black J h z v) = C.act J hJ y (Us v))
    (eS : (s.alg BiInterval.standard.leftPart).Elements →
      (A.alg BiInterval.standard.leftPart.mirrorBlack.oriented).Elements)
    (hsu : ∀ hJ z v, Us (Hs.upper _ BiInterval.isUpper_leftPart z v) =
      C.act BiInterval.standard.leftPart.mirrorBlack.oriented hJ (eS z) (Us v))
    (hrl : ∀ J (h : J.IsWhite) (hJ : J.hi - J.lo < 4) z y,
      τ.iso J z = leftFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J hJ y (Ur v))
    (hrr : ∀ J (h : J.IsWhite) (hJ : J.reverse.hi - J.reverse.lo < 4) z y,
      τ.iso J z = rightFactor _ y → ∀ v, Ur (Hr.white J h z v) = C.act J.reverse hJ y (Ur v))
    (eR : (r.alg BiInterval.standard.rightPart).Elements →
      (A.alg BiInterval.standard.rightPart.mirrorWhite.oriented).Elements)
    (hru : ∀ hJ z v, Ur (Hr.upper _ BiInterval.isUpper_rightPart z v) =
      C.act BiInterval.standard.rightPart.mirrorWhite.oriented hJ (eR z) (Ur v))
    (hH : Sector.IsTensor φX φX C.identitySector Hs H UH)
    (hK : Sector.IsTensor φY φY Hr C.identitySector K UK)
    (lf : NormalStarAlgHom (X.alg BiInterval.standard.leftPart).alg
      (A.alg BiInterval.standard.stretch.oriented).alg)
    (hl₁ : ∀ z x, φX.iso _ z = leftFactor _ x →
      lf z = A.map (readOriented BiInterval.standard.zigzagFirst) x)
    (hl₂ : ∀ z y, φX.iso _ z = rightFactor _ y →
      lf z = A.map (readOriented BiInterval.standard.zigzagThird) (eS y))
    (rf : NormalStarAlgHom (Y.alg BiInterval.standard.rightPart).alg
      (A.alg BiInterval.standard.stretch.oriented).alg)
    (hr₁ : ∀ z x, φY.iso _ z = leftFactor _ x →
      rf z = A.map (readOriented BiInterval.standard.zigzagSecond) (eR x))
    (hr₂ : ∀ z y, φY.iso _ z = rightFactor _ y →
      rf z = A.map (readOriented BiInterval.standard.zigzagFourth) y) :
    ∃ (G : Sector.Gluing H K)
      (ϖ : (A.alg BiInterval.standard.stretch.oriented).Elements →⋆ₐ[ℂ]
        (G.space →L[ℂ] G.space)),
      Function.Injective ϖ ∧ IsNormalMap (fun x => ϖ x) ∧
        (∀ x, G.ActsOnFirst (H.upper _ BiInterval.isUpper_leftPart x) (ϖ (lf x))) ∧
        ∀ y, G.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y) (ϖ (rf y)) := by
  obtain ⟨F⟩ := FoldCoordinate.nonempty
  have hlp : BiInterval.standard.leftPart.oriented.hi -
      BiInterval.standard.leftPart.oriented.lo < 4 := by
    norm_num [BiInterval.standard, BiInterval.leftPart, BiInterval.oriented]
  have hrp : BiInterval.standard.rightPart.oriented.hi -
      BiInterval.standard.rightPart.oriented.lo < 4 := by
    norm_num [BiInterval.standard, BiInterval.rightPart, BiInterval.oriented]
  have hmb : BiInterval.standard.leftPart.mirrorBlack.oriented.hi -
      BiInterval.standard.leftPart.mirrorBlack.oriented.lo < 4 := by
    norm_num [BiInterval.standard, BiInterval.leftPart, BiInterval.mirrorBlack,
      BiInterval.oriented]
  have hmw : BiInterval.standard.rightPart.mirrorWhite.oriented.hi -
      BiInterval.standard.rightPart.mirrorWhite.oriented.lo < 4 := by
    norm_num [BiInterval.standard, BiInterval.rightPart, BiInterval.mirrorWhite,
      BiInterval.oriented]
  have hB : gluingBlack.hi - gluingBlack.lo < 4 := by norm_num [gluingBlack]
  have hB' : gluingBlack.reverse.hi - gluingBlack.reverse.lo < 4 := by
    norm_num [gluingBlack, Interval.reverse]
  have hW : gluingWhite.hi - gluingWhite.lo < 4 := by norm_num [gluingWhite]
  have hW' : gluingWhite.reverse.hi - gluingWhite.reverse.lo < 4 := by
    norm_num [gluingWhite, Interval.reverse]
  obtain ⟨S₁, U₁, S₃, U₃, S₄, U₄, hU₁, hU₃, hU₄, piece₁, piece₂, piece₃, piece₄⟩ :=
    hC.exists_foldForms hA F hlp hrp hmb hmw hB hB' hW hW'
  obtain ⟨G, e, Ψ, hΨn, hΨ, he₁, he₃, he₂, he₄⟩ :=
    exists_gluingCircle hτ hA Us Ur hB hB' hW hW' hsl hsr hrl hrr hH hK U₁ U₃ U₄ hU₁ hU₃ hU₄
  let Z : NormalStarAlgHom (A.alg BiInterval.standard.stretch.oriented).alg
      (C.algebra foldArc foldArc_length) :=
    (IsNormalMap.toRange (C.act foldArc foldArc_length) (C.act_normal _ _)).comp
      (A.normalMapHom F.arc F.isPreserving_arc)
  let ϖ : (A.alg BiInterval.standard.stretch.oriented).Elements →⋆ₐ[ℂ]
      (G.space →L[ℂ] G.space) :=
    (conjRep (C.algebra foldArc foldArc_length) e.symm).comp Z.toStarAlgHom
  have hϖn : IsNormalMap fun x => ϖ x := (isNormalMap_conjRep _ _).comp Z
  have hϖ : ∀ x w, e (ϖ x w) = C.act foldArc foldArc_length (A.map F.arc x) (e w) := fun x w =>
    e.apply_symm_apply _
  have hϖi : Function.Injective ϖ := fun x y h => A.map_injective F.arc <|
    hC.act_injective hA foldArc foldArc_length <| ContinuousLinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := e.surjective v
      rw [← hϖ, ← hϖ, h]
  have hfirst : ∀ x, G.product.toBimodule.left x = ϖ (lf x) := by
    refine DFunLike.congr_fun (hom_ext_of_factors (φX.iso _) (φX.bijective _)
      G.product.toBimodule.left (ϖ.comp lf.toStarAlgHom) G.product.toBimodule.left_normal
      (hϖn.comp lf) (fun z x hz => ?_) fun z y hz => ?_)
    · refine ContinuousLinearMap.ext fun w => e.injective ?_
      obtain ⟨n, m, hn, hm, hact⟩ := piece₁ x
      show e (G.product.toBimodule.left z w) = e (ϖ (lf z) w)
      rw [hϖ, hl₁ z x hz, ← hact]
      exact he₁ z x n m hz (fun v => (hn v).trans (congrArg
        (fun T : C.space →L[ℂ] C.space => T (U₁ v)) (C.identitySector_upper _ _ hlp x).symm)) hm w
    · refine ContinuousLinearMap.ext fun w => e.injective ?_
      show e (G.product.toBimodule.left z w) = e (ϖ (lf z) w)
      rw [hϖ, hl₂ z y hz, ← piece₃, he₃ z y hz]
      exact (hsu hmb y _).trans (congrArg _ (Us.apply_symm_apply _))
  have hsecond : ∀ y, Ψ y = ϖ (rf y) := by
    refine DFunLike.congr_fun (hom_ext_of_factors (φY.iso _) (φY.bijective _)
      Ψ (ϖ.comp rf.toStarAlgHom) hΨn (hϖn.comp rf) (fun z x hz => ?_) fun z y hz => ?_)
    · refine ContinuousLinearMap.ext fun w => e.injective ?_
      obtain ⟨m, hm, hact⟩ := piece₂ (eR x)
      show e (Ψ z w) = e (ϖ (rf z) w)
      rw [hϖ, hr₁ z x hz, ← hact]
      exact he₂ z x m hz (fun v => (hm v).trans ((hru hmw x _).trans
        (congrArg _ (Ur.apply_symm_apply _))).symm) w
    · refine ContinuousLinearMap.ext fun w => e.injective ?_
      obtain ⟨m, hm, hact⟩ := piece₄ y
      show e (Ψ z w) = e (ϖ (rf z) w)
      rw [hϖ, hr₂ z y hz, ← hact]
      exact he₄ z y m hz (fun v => (hm v).trans (congrArg
        (fun T : C.space →L[ℂ] C.space => T (U₄ v)) (C.identitySector_upper _ _ hrp y).symm)) w
  refine ⟨G, ϖ, hϖi, hϖn, fun x ξ ξ' η h => ?_, fun y => ?_⟩
  · rw [← hfirst]
    exact G.product.left_tmul x ξ ξ' η h
  · rw [← hsecond]
    exact hΨ y

end Net

end ConformalNet
