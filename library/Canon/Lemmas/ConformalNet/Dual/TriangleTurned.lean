/-
Triangle identities turned upside down.
-/
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Dual.TwistedCalculus

/-!
# Triangle identities turned upside down

Turning all sectors of the triangle identity on `F` for unit `η` and counit `ε` upside down gives
that of the adjunction in the other order, with the unit `ε` and the counit `η` turned. The two
identity sectors keep their direction: they are twisted standard bimodules with bijective
homomorphisms, which can be cancelled from a fusion.

## Main results

* `VonNeumannAlgebra.Bimodule.IsTwistedStandard.isUnitarilyEquivalent`: twisted standard
  bimodules with the same homomorphisms are equivalent.
* `ConformalNet.BicolouredNet.satisfiesTriangle'_turned`: the triangle identity.
-/

open VonNeumannAlgebra

noncomputable section

/-- Twisted standard bimodules with the same homomorphisms are unitarily equivalent. -/
theorem VonNeumannAlgebra.Bimodule.IsTwistedStandard.isUnitarilyEquivalent {H K L : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {M : VonNeumannAlgebra H} {P : VonNeumannAlgebra L} {N : VonNeumannAlgebra K}
    {X Y : Bimodule M P} {S : StandardForm N} {α : NormalStarAlgHom M N}
    {β : NormalStarAlgHom P N} (hX : X.IsTwistedStandard S α β) (hY : Y.IsTwistedStandard S α β) :
    X.IsUnitarilyEquivalent Y := by
  obtain ⟨U, hl, hr⟩ := hX
  obtain ⟨W, hl', hr'⟩ := hY
  refine ⟨U.symm.trans W, fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨v, rfl⟩ := U.surjective v
    show W (U.symm (X.left x (U v))) = Y.left x (W (U.symm (U v)))
    rw [← hl, U.symm_apply_apply, U.symm_apply_apply, hl']
  · obtain ⟨v, rfl⟩ := U.surjective v
    show W (U.symm ((X.right y).unop (U v))) = (Y.right y).unop (W (U.symm (U v)))
    rw [← hr, U.symm_apply_apply, U.symm_apply_apply, hr']

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B : Net}

namespace Sector

variable {D E F : BicolouredNet A B}

/-- If `V` followed by the identity sector `l` is `r`, then `V` turned followed by `r` is `l`. -/
theorem isVerticalFusion_turned_of_twisted {X Y : BicolouredNet A B} {V : Sector X Y}
    {l : Sector Y F}
    {r : Sector X F} (h : IsVerticalFusion V l r)
    {S : StandardForm (F.alg BiInterval.standard).alg}
    {αl : NormalStarAlgHom (Y.alg BiInterval.standard).alg (F.alg BiInterval.standard).alg}
    {αr : NormalStarAlgHom (X.alg BiInterval.standard).alg (F.alg BiInterval.standard).alg}
    (hαl : Function.Bijective αl.toStarAlgHom) (hαr : Function.Bijective αr.toStarAlgHom)
    (hl : l.toBimodule.IsTwistedStandard S αl (NormalStarAlgHom.id _))
    (hr : r.toBimodule.IsTwistedStandard S αr (NormalStarAlgHom.id _))
    {v : V.space ≃ₗᵢ⋆[ℂ] V.space} (hv : ∀ u, v (v u) = u) :
    IsVerticalFusion (V.turned hv) r l := by
  obtain ⟨T, R, hR⟩ := h
  have hV : V.toBimodule.IsTwistedStandard S αr αl :=
    hl.of_fusion hαl Function.surjective_id hr R hR
  have hV' : (V.turned hv).toBimodule.IsTwistedStandard S αl αr := by
    rw [turned_toBimodule]
    refine hV.conjugate (X' := V.toBimodule.conjugate v hv) v (fun y u => ?_) (fun x u => ?_)
    · refine (V.toBimodule.conjugate_left_apply ..).trans ?_
      exact congrArg v (congrArg _ (hv u))
    · refine (V.toBimodule.conjugate_right_apply ..).trans ?_
      exact congrArg v (congrArg _ (hv u))
  obtain ⟨S', R', hR'⟩ := hV'.exists_fusion hαr hr
  exact ⟨S', R', hR'.isUnitarilyEquivalent hl⟩

end Sector

namespace BicolouredNet

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
    {GF : BicolouredNet B B}
  {φ : Fusion F G FG} {ψ : Fusion G F GF} {η : Sector (identity B) GF}
  {ε : Sector FG (identity A)}

/-- **The triangle identity on `F`, turned upside down**, is the second one of `G ⊣ F`. -/
theorem satisfiesTriangle'_turned {X P Q Y : BicolouredNet A B} {a : Fusion F (identity B) X}
    {b : Fusion FG F P} {c : Fusion F GF Q} {d : Fusion (identity A) F Y} {α : DefectIso P Q}
    {H : Sector F F} {U₁ : Sector X Q} {U₂ : Sector P Y} {V : Sector X Y} {l : Sector Y F}
    {r : Sector X F} (hass : IsAssociator φ b ψ c α) (hH : H.IsVacuum)
    (h₁ : Sector.IsHorizontalFusion a c H η U₁) (h₂ : Sector.IsHorizontalFusion b d ε H U₂)
    (hV : Sector.IsVerticalFusion (U₁.congrLower α) U₂ V)
    (hld : l.IsLeftIdentity d) (hra : r.IsRightIdentity a) (hVlr : Sector.IsVerticalFusion V l r)
    {S : StandardForm (F.alg BiInterval.standard).alg}
    {αl : NormalStarAlgHom (Y.alg BiInterval.standard).alg (F.alg BiInterval.standard).alg}
    {αr : NormalStarAlgHom (X.alg BiInterval.standard).alg (F.alg BiInterval.standard).alg}
    (hαl : Function.Bijective αl.toStarAlgHom) (hαr : Function.Bijective αr.toStarAlgHom)
    (hl : l.toBimodule.IsTwistedStandard S αl (NormalStarAlgHom.id _))
    (hr : r.toBimodule.IsTwistedStandard S αr (NormalStarAlgHom.id _))
    {i : η.space ≃ₗᵢ⋆[ℂ] η.space} (hi : ∀ u, i (i u) = u)
    {j : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hj : ∀ u, j (j u) = u) :
    SatisfiesTriangle' ψ φ (ε.turned hj) (η.turned hi) := by
  obtain ⟨h, hh⟩ := exists_conjugation H.space
  obtain ⟨u₁, hu₁⟩ := exists_conjugation U₁.space
  obtain ⟨u₂, hu₂⟩ := exists_conjugation U₂.space
  obtain ⟨v, hv⟩ := exists_conjugation V.space
  have hV' := Sector.IsVerticalFusion.turned (H := U₁.congrLower α) (j := u₁) hu₁ hV (k := u₂) hu₂
    (l := v) hv
  unfold Sector.IsVerticalFusion at hV'
  rw [Sector.turned_congrLower] at hV'
  exact ⟨Y, P, Q, X, d, b, c, a, α, H.turned hh, U₂.turned hu₂, U₁.turned hu₁, V.turned hv, l, r,
    hass, hH.turned hh, h₂.turned hj hh hu₂, h₁.turned hh hi hu₁, hV', hld, hra,
    Sector.isVerticalFusion_turned_of_twisted hVlr hαl hαr hl hr hv⟩

end BicolouredNet

end ConformalNet
