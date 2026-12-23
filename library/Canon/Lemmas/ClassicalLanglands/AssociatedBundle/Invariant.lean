import Canon.ClassicalLanglands.AssociatedBundle
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Invariant functions on a torsor come from the base

Let `π : P ⟶ Y` be faithfully flat and locally of finite presentation, with an action of a group
over `Y` that makes `P × G ⟶ P ×_Y P` an isomorphism. A function on the preimage of an open of `Y`
whose pullbacks along the projection and the action agree is the pullback of a unique function
on the open.

* `AlgebraicGeometry.Scheme.exists_appTop_eq_of_effectiveEpi`: descent of global functions.
* `ClassicalLanglands.existsUnique_app_eq_of_projMap_eq_actMap`: invariant functions.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- A global function whose pullbacks along any two maps with the same image in the base agree
descends along an effective epimorphism. -/
theorem exists_appTop_eq_of_effectiveEpi {P Y : Scheme.{u}} (π : P ⟶ Y) [EffectiveEpi π]
    (a : Γ(P, ⊤))
    (h : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ P), g₁ ≫ π = g₂ ≫ π → g₁.appTop a = g₂.appTop a) :
    ∃ r : Γ(Y, ⊤), π.appTop r = a := by
  let R : CommRingCat.{u} := .of (Polynomial (ULift.{u} ℤ))
  let φ : R ⟶ Γ(P, ⊤) := CommRingCat.ofHom
    (Polynomial.eval₂RingHom ((Int.castRingHom Γ(P, ⊤)).comp ULift.ringEquiv.toRingHom) a)
  let q : P ⟶ Spec R := P.toSpecΓ ≫ Spec.map φ
  have hφ : φ Polynomial.X = a := Polynomial.eval₂_X _ _
  have hq : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ P), g₁ ≫ π = g₂ ≫ π → g₁ ≫ q = g₂ ≫ q := by
    intro Z g₁ g₂ hg
    simp only [q, toSpecΓ_naturality_assoc, ← Spec.map_comp]
    congr 2
    ext1
    refine Polynomial.ringHom_ext (fun n => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((φ ≫ g₁.appTop).hom.comp Polynomial.C).comp ULift.ringEquiv.symm.toRingHom)
        (((φ ≫ g₂.appTop).hom.comp Polynomial.C).comp ULift.ringEquiv.symm.toRingHom)) n.down
    · change g₁.appTop (φ Polynomial.X) = g₂.appTop (φ Polynomial.X)
      rw [hφ, h g₁ g₂ hg]
  refine ⟨(EffectiveEpi.desc π q hq).appTop ((Scheme.ΓSpecIso R).inv Polynomial.X), ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, EffectiveEpi.fac π q hq]
  simp [q, hφ]

/-- Pullback of global functions along an effective epimorphism is injective. -/
theorem appTop_injective_of_effectiveEpi {P Y : Scheme.{u}} (π : P ⟶ Y) [EffectiveEpi π] :
    Function.Injective π.appTop := by
  intro r r' hr
  let R : CommRingCat.{u} := .of (Polynomial (ULift.{u} ℤ))
  let φ : Γ(Y, ⊤) → (R ⟶ Γ(Y, ⊤)) := fun x => CommRingCat.ofHom
    (Polynomial.eval₂RingHom ((Int.castRingHom Γ(Y, ⊤)).comp ULift.ringEquiv.toRingHom) x)
  have h : Y.toSpecΓ ≫ Spec.map (φ r) = Y.toSpecΓ ≫ Spec.map (φ r') := by
    rw [← cancel_epi π]
    simp only [toSpecΓ_naturality_assoc, ← Spec.map_comp]
    congr 2
    ext1
    refine Polynomial.ringHom_ext (fun n => ?_) ?_
    · simp [φ]
    · simpa [φ] using hr
  have := congrArg (fun t : Y ⟶ Spec R => t.appTop ((Scheme.ΓSpecIso R).inv Polynomial.X)) h
  simp [φ] at this
  exact (Polynomial.eval₂_X _ _).symm.trans (this.trans (Polynomial.eval₂_X _ _))

end AlgebraicGeometry.Scheme

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- A function on the preimage of an open that has the same pullback along the projection and
along the action comes from a unique function on the open. -/
theorem existsUnique_app_eq_of_projMap_eq_actMap [Flat π] [Surjective π]
    [LocallyOfFinitePresentation π] (hpb : IsPullback α (pullback.fst _ _) π π) {U : Y.Opens}
    {a : totalSections f π U} (ha : projMap (H := H) f π U a = actMap f π α hα U a) :
    ∃! r : Γ(Y, U), (π.app U).hom r = a := by
  have : Flat (π ∣_ U) := MorphismProperty.of_isPullback (isPullback_morphismRestrict π U).flip ‹_›
  have : Surjective (π ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π U).flip ‹_›
  have : LocallyOfFinitePresentation (π ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict π U).flip ‹_›
  have htop : (π ∣_ U).appTop =
      U.topIso.hom ≫ π.app U ≫ (π ⁻¹ᵁ U).topIso.inv := by
    rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_eq_morphismRestrict]
  let a' : Γ((π ⁻¹ᵁ U).toScheme, ⊤) := (π ⁻¹ᵁ U).topIso.inv a
  have h : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (π ⁻¹ᵁ U).toScheme),
      g₁ ≫ π ∣_ U = g₂ ≫ π ∣_ U → g₁.appTop a' = g₂.appTop a' := by
    intro Z g₁ g₂ hg
    have hg' : (g₂ ≫ (π ⁻¹ᵁ U).ι) ≫ π = (g₁ ≫ (π ⁻¹ᵁ U).ι) ≫ π := by
      simpa using (congrArg (· ≫ U.ι) hg).symm
    let m := hpb.lift _ _ hg'
    have hm : (⊤ : Z.Opens) ≤ m ⁻¹ᵁ (pullback.fst (π ≫ f)
        (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⁻¹ᵁ (π ⁻¹ᵁ U)) := by
      rw [← Scheme.Hom.comp_preimage, hpb.lift_snd, Scheme.Hom.comp_preimage,
        Scheme.Opens.ι_preimage_self]
      exact le_rfl
    have key : ∀ (g : Z ⟶ (π ⁻¹ᵁ U).toScheme) (β : pullback (π ≫ f)
        (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
        (e : pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⁻¹ᵁ (π ⁻¹ᵁ U) ≤
          β ⁻¹ᵁ (π ⁻¹ᵁ U)), m ≫ β = g ≫ (π ⁻¹ᵁ U).ι →
        g.appTop a' = (m.appLE _ ⊤ hm) ((β.appLE (π ⁻¹ᵁ U) _ e) a) := by
      intro g β e hβ
      have e' : (π ⁻¹ᵁ U).topIso.inv ≫ g.appTop =
          β.appLE (π ⁻¹ᵁ U) _ e ≫ m.appLE _ ⊤ hm := by
        have hι : (π ⁻¹ᵁ U).topIso.inv = (π ⁻¹ᵁ U).ι.appLE (π ⁻¹ᵁ U) ⊤ (by simp) := by
          simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
          rfl
        rw [Scheme.Hom.appLE_comp_appLE, hι, show g.appTop = g.appLE ⊤ ⊤ le_top by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl]
        exact (Scheme.Hom.appLE_comp_appLE g _ _ _ _ _ _).trans (by simp only [hβ])
      exact congrArg (fun t => t.hom a) e'
    rw [key g₁ (pullback.fst _ _) le_rfl (hpb.lift_snd _ _ hg'),
      key g₂ α (fst_preimage_eq f π α hα U).le (hpb.lift_fst _ _ hg')]
    exact congrArg _ ha
  obtain ⟨r, hr⟩ := Scheme.exists_appTop_eq_of_effectiveEpi (π ∣_ U) a' h
  have hinj : Function.Injective (π.app U).hom := by
    intro s s' hs
    have := Scheme.appTop_injective_of_effectiveEpi (π ∣_ U)
      (a₁ := U.topIso.inv s) (a₂ := U.topIso.inv s') (by
        rw [htop]
        simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, hs])
    exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).1 this
  refine ⟨U.topIso.hom r, ?_, fun s hs => hinj (hs.trans ?_)⟩
  all_goals
    have := congrArg (π ⁻¹ᵁ U).topIso.hom hr
    simp only [htop, a', ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at this
    first
    | exact this.trans (Iso.inv_hom_id_apply _ _)
    | exact (this.trans (Iso.inv_hom_id_apply _ _)).symm

end ClassicalLanglands
