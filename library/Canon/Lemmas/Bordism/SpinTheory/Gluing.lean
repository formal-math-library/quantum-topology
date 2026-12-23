/-
Classes of spin bordisms and their composition.
-/
import Canon.Lemmas.Bordism.SpinP1.Gluing
import Canon.Lemmas.Supplements.SpinP1.GluingAssoc

/-!
# Classes of spin bordisms

Two spin bordisms between the same spin surfaces represent the same morphism if an orientation
preserving diffeomorphism, equal to the collars near the ends, carries the one spin structure to the
other by an isomorphism that is the identity over the frames of the ends.  Gluing is a composition
of the classes, and it is associative.

## Main definitions

* `BordismB.SpinBordism.IsEquivalent`: to represent the same morphism.
* `BordismB.SpinBordism.Hom`, `BordismB.SpinBordism.Hom.comp`: the classes and their composition.

## Main results

* `BordismB.SpinBordism.IsGluing.mk_comp_mk`: a gluing represents the composite.
* `BordismB.SpinBordism.Hom.comp_assoc`: the composition is associative.
-/

open Set Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinBordism

variable {R S T U : SpinSurface}

/-- Two spin bordisms from `S` to `T` are **equivalent** if an orientation preserving
diffeomorphism, equal to the collars near the ends, carries the one spin structure to the other by
an isomorphism that is the identity over the frames of the ends. -/
def IsEquivalent (W W' : SpinBordism S T) : Prop :=
  ∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier,
    W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p) ∧
    W.spin.IsPullback ψ W'.spin W.toBordismB.endFrames

/-- An isomorphism of spin structures relative to the ends does not change the class. -/
theorem isEquivalent_of_isPullback_id (W : SpinBordism S T)
    {q : RigidSpinStructure W.toBordismB.orientation}
    (h : W.spin.IsPullback id q W.toBordismB.endFrames) (h₀ h₁) :
    W.IsEquivalent ⟨W.toBordismB, q, h₀, h₁⟩ :=
  ⟨Diffeomorph.refl _ _ _, Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, h⟩

/-- A spin bordism is equivalent to itself. -/
theorem IsEquivalent.refl (W : SpinBordism S T) : W.IsEquivalent W :=
  W.isEquivalent_of_isPullback_id (RigidSpinStructure.isPullback_id _ _) W.restricts_in
    W.restricts_out

/-- A spin structure that is isomorphic to that of a spin bordism relative to the ends has the same
restrictions and makes an equivalent spin bordism. -/
theorem exists_isEquivalent_of_isPullback_id (W : SpinBordism S T)
    {q : RigidSpinStructure W.toBordismB.orientation}
    (h : q.IsPullback id W.spin W.toBordismB.endFrames) :
    ∃ h₀ h₁, IsEquivalent ⟨W.toBordismB, q, h₀, h₁⟩ W := by
  have h' : W.spin.IsPullback id q W.toBordismB.endFrames := by
    obtain ⟨k, hk, rfl⟩ := RigidSpinStructure.isPullback_id_iff.1 h
    refine RigidSpinStructure.isPullback_id_iff.2 ⟨k, hk, RigidSpinStructure.transport_injective ?_⟩
    refine Eq.trans ?_ (PathTransport.gauge_gauge _ _ _).symm
    simp only [Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm
  exact ⟨W.restricts_in.of_isPullback (Orientation.Preserves.id _) contMDiff_id
      W.toBordismB.isLocalDiffeomorph_inCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ h'
      fun p _ hp => Or.inl ⟨p, hp⟩,
    W.restricts_out.of_isPullback (Orientation.Preserves.id _) contMDiff_id
      W.toBordismB.isLocalDiffeomorph_outCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ h'
      fun p _ hp => Or.inr ⟨p, hp⟩,
    isEquivalent_of_isPullback_id ⟨W.toBordismB, q, _, _⟩ h W.restricts_in W.restricts_out⟩

/-- **Gluings of equivalent spin bordisms are equivalent.** -/
theorem IsGluing.isEquivalent {W₁ W₁' : SpinBordism S T} {W₂ W₂' : SpinBordism T U}
    {X X' : SpinBordism S U} {j₁ j₂ i₁ i₂} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁'.IsGluing W₂' X' i₁ i₂) (e₁ : W₁.IsEquivalent W₁') (e₂ : W₂.IsEquivalent W₂') :
    X.IsEquivalent X' := by
  obtain ⟨ψ₁, hψ₁, hin₁, hout₁, hs₁⟩ := e₁
  obtain ⟨ψ₂, hψ₂, hin₂, hout₂, hs₂⟩ := e₂
  obtain ⟨ψ, hψ, hin, hout, hc₁, hc₂⟩ :=
    h.1.exists_diffeomorph_of_equiv h'.1 ψ₁ hψ₁ hin₁ hout₁ ψ₂ hψ₂ hin₂ hout₂
  exact ⟨ψ, hψ, hin, hout, h.isPullback_of_isPullback h' hψ₁ hψ₂ hψ
    (ψ₁.contMDiff.of_le (by simp)) (ψ₂.contMDiff.of_le (by simp)) (ψ.contMDiff.of_le (by simp))
    hc₁ hc₂ (fun a ha => push_mem_endFrames hψ₁ _ hin₁ hout₁ ha)
    (fun a ha => push_mem_endFrames hψ₂ _ hin₂ hout₂ ha) hs₁ hs₂⟩

/-- Any two composable spin bordisms have a gluing. -/
theorem exists_isGluing (W₁ : SpinBordism S T) (W₂ : SpinBordism T U) :
    ∃ X j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing W₁.toBordismB W₂.toBordismB
  obtain ⟨q, h₀, h₁, hX⟩ := W₁.exists_isGluing_of W₂ X h
  exact ⟨⟨X, q, h₀, h₁⟩, j₁, j₂, hX⟩

/-- A gluing of two composable spin bordisms. -/
def comp (W₁ : SpinBordism S T) (W₂ : SpinBordism T U) : SpinBordism S U :=
  (exists_isGluing W₁ W₂).choose

/-- The composite is a gluing. -/
theorem exists_isGluing_comp (W₁ : SpinBordism S T) (W₂ : SpinBordism T U) :
    ∃ j₁ j₂, W₁.IsGluing W₂ (W₁.comp W₂) j₁ j₂ :=
  (exists_isGluing W₁ W₂).choose_spec

variable (S T) in
/-- The **classes of spin bordisms** from `S` to `T`, the morphisms of the spin bordism category. -/
def Hom : Type 1 :=
  Quot (IsEquivalent (S := S) (T := T))

namespace Hom

/-- The class of a spin bordism. -/
def mk (W : SpinBordism S T) : Hom S T :=
  Quot.mk _ W

/-- Every class is the class of a spin bordism. -/
theorem exists_rep (f : Hom S T) : ∃ W, mk W = f :=
  Quot.exists_rep f

/-- Equivalent spin bordisms have one class. -/
theorem mk_eq_mk {W W' : SpinBordism S T} (h : W.IsEquivalent W') : mk W = mk W' :=
  Quot.sound h

/-- The composite of two classes, by gluing. -/
def comp (f : Hom S T) (g : Hom T U) : Hom S U :=
  Quot.map₂ SpinBordism.comp
    (fun W V V' h => by
      obtain ⟨_, _, h₁⟩ := exists_isGluing_comp W V
      obtain ⟨_, _, h₂⟩ := exists_isGluing_comp W V'
      exact h₁.isEquivalent h₂ (.refl W) h)
    (fun W W' V h => by
      obtain ⟨_, _, h₁⟩ := exists_isGluing_comp W V
      obtain ⟨_, _, h₂⟩ := exists_isGluing_comp W' V
      exact h₁.isEquivalent h₂ h (.refl V)) f g

/-- The morphism of the bordism category underneath. -/
def toBordism (f : Hom S T) : BordismB.Hom S.surface T.surface :=
  Quot.lift (fun W : SpinBordism S T => BordismB.Hom.mk W.toBordismB)
    (fun _ _ ⟨ψ, hψ, hin, hout, _⟩ => BordismB.Hom.mk_eq_mk ⟨ψ, hψ, hin, hout⟩) f

end Hom

/-- **A gluing represents the composite.** -/
theorem IsGluing.mk_comp_mk {W₁ : SpinBordism S T} {W₂ : SpinBordism T U} {X : SpinBordism S U}
    {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X := by
  obtain ⟨_, _, h'⟩ := exists_isGluing_comp W₁ W₂
  exact Hom.mk_eq_mk (h'.isEquivalent h (.refl W₁) (.refl W₂))

namespace Hom

/-- The composition is that of the bordism category underneath. -/
theorem toBordism_comp (f : Hom S T) (g : Hom T U) :
    (f.comp g).toBordism = f.toBordism.comp g.toBordism := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨_, _, h⟩ := exists_isGluing_comp W₁ W₂
  exact (BordismB.Hom.comp_eq_of_isComp ⟨_, _, _, _, _, rfl, rfl, rfl, h.1⟩).symm

/-- **The composition is associative.** -/
theorem comp_assoc (f : Hom R S) (g : Hom S T) (h : Hom T U) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  obtain ⟨i₁, i₂, h₁₂⟩ := exists_isGluing_comp W₁ W₂
  obtain ⟨l₂, l₃, h₂₃⟩ := exists_isGluing_comp W₂ W₃
  obtain ⟨k₁₂, k₃, h⟩ := exists_isGluing_comp (W₁.comp W₂) W₃
  rw [h₁₂.mk_comp_mk, h₂₃.mk_comp_mk, h.mk_comp_mk]
  have g₁₂ := h₁₂.1
  have g₂₃ := h₂₃.1
  have g := h.1
  have hA := g₁₂.assoc g₂₃ g
  have hd := hA.preserves_right
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 (g₂₃.desc (k₁₂ ∘ i₂) k₃) :=
    hA.contMDiff_right.of_le (by simp)
  have e₂ : g₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₂ = k₁₂ ∘ i₂ := funext (g₁₂.assocMap_left g₂₃ g)
  have e₃ : g₂₃.desc (k₁₂ ∘ i₂) k₃ ∘ l₃ = k₃ := funext (g₁₂.assocMap_right g₂₃ g)
  obtain ⟨q, hq, hl, hr⟩ := Supplements.SpinP1.exists_isPullback_univ_left g
    ⟨_, (W₁.comp W₂).restricts_in⟩ h.2.1 h.2.2
  obtain ⟨n₀, n₁, hZ⟩ := exists_isEquivalent_of_isPullback_id _ hq
  have hs₂ : W₂.spin.IsPullback (k₁₂ ∘ i₂) q W₂.toBordismB.endFrames :=
    h₁₂.2.2.comp g₁₂.preserves_right g.preserves_left (e₂ ▸ hd.comp g₂₃.preserves_left
      (hc.mdifferentiable one_ne_zero) (g₂₃.contMDiff_left.mdifferentiable (by simp)))
      (g₁₂.contMDiff_right.of_le (by simp)) (g.contMDiff_left.of_le (by simp)) hl fun _ _ => trivial
  refine (mk_eq_mk hZ).symm.trans (IsGluing.mk_comp_mk (W₁ := W₁) (W₂ := W₂.comp W₃)
    (X := ⟨((W₁.comp W₂).comp W₃).toBordismB, q, n₀, n₁⟩) ⟨hA, ?_, ?_⟩).symm
  · exact h₁₂.2.1.comp g₁₂.preserves_left g.preserves_left hA.preserves_left
      (g₁₂.contMDiff_left.of_le (by simp)) (g.contMDiff_left.of_le (by simp)) hl fun _ _ => trivial
  · exact (Supplements.SpinP1.isPullback_id_of_pieces two_pos g₂₃ ⟨_, W₂.restricts_in⟩
      ⟨_, W₃.restricts_out⟩ ((RigidSpinStructure.isPullback_comap_iff g₂₃.preserves_left hd
        (g₂₃.contMDiff_left.of_le (by simp)) hc).2 (by rwa [e₂]))
      ((RigidSpinStructure.isPullback_comap_iff g₂₃.preserves_right hd
        (g₂₃.contMDiff_right.of_le (by simp)) hc).2 (by rwa [e₃])) h₂₃.2.1 h₂₃.2.2).comp
      (Orientation.Preserves.id _) hd hd contMDiff_id hc
      (RigidSpinStructure.isPullback_comap hd hc q) fun _ _ => trivial

end Hom

end BordismB.SpinBordism
