/-
Spin diffeomorphisms as morphisms of the spin bordism category.
-/
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SpinP1.MappingCylinder
import Canon.Lemmas.Bordism.SpinTheory.Gluing

/-!
# Mapping cylinders in the spin bordism category

A diffeomorphism that carries the spin structure of one spin surface exactly to that of another has
a mapping cylinder, the product cylinder with one end read through the diffeomorphism.  Composition
with its class reads an end of a spin bordism through the diffeomorphism.  So the classes of product
cylinders are identities, and mapping cylinders are natural.

## Main definitions

* `BordismB.SpinSurface.Diffeo`: the diffeomorphisms that carry the spin structures.
* `BordismB.SpinBordism.Hom.ofDiffeo`: the class of the mapping cylinder.

## Main results

* `BordismB.SpinBordism.Hom.id_comp`, `BordismB.SpinBordism.Hom.comp_id`: the unit laws.
* `BordismB.SpinBordism.Hom.mk_comp_ofDiffeo_eq`: naturality.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A **diffeomorphism of spin surfaces**: it preserves the orientation and carries the one spin
structure exactly to the other. -/
structure SpinSurface.Diffeo (S T : SpinSurface) where
  /-- The diffeomorphism. -/
  toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier
  preserves : S.surface.orientation.Preserves T.surface.orientation toDiffeomorph
  isPullback : S.spin.IsPullback toDiffeomorph T.spin univ

namespace SpinSurface.Diffeo

variable {R S T : SpinSurface}

/-- Diffeomorphisms of spin surfaces with the same values are equal. -/
theorem ext {f g : S.Diffeo T} (h : ∀ x, f.toDiffeomorph x = g.toDiffeomorph x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

variable (S) in
/-- The identity of a spin surface. -/
def refl : S.Diffeo S :=
  ⟨Diffeomorph.refl _ _ _, Orientation.Preserves.id _, S.spin.isPullback_refl⟩

/-- The composite of two diffeomorphisms of spin surfaces. -/
def trans (f : R.Diffeo S) (g : S.Diffeo T) : R.Diffeo T where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  preserves := f.preserves.diffeomorph_trans g.preserves
  isPullback := RigidSpinStructure.IsPullback.comp_univ (f := f.toDiffeomorph)
    (g := g.toDiffeomorph) f.preserves g.preserves (f.toDiffeomorph.contMDiff.of_le (by simp))
    (g.toDiffeomorph.contMDiff.of_le (by simp)) f.isPullback g.isPullback

/-- The inverse of a diffeomorphism of spin surfaces. -/
def symm (f : S.Diffeo T) : T.Diffeo S where
  toDiffeomorph := f.toDiffeomorph.symm
  preserves := f.preserves.diffeomorph_symm
  isPullback := RigidSpinStructure.IsPullback.of_comp f.preserves.diffeomorph_symm f.preserves
    (f.toDiffeomorph.symm.contMDiff.of_le (by simp)) (f.toDiffeomorph.contMDiff.of_le (by simp))
    (by
      rw [show f.toDiffeomorph ∘ f.toDiffeomorph.symm = id from
        funext f.toDiffeomorph.apply_symm_apply]
      exact T.spin.isPullback_refl) f.isPullback

end SpinSurface.Diffeo

namespace SpinBordism

variable {R S T U : SpinSurface}

/-- The spin bordism `W` with its incoming end read through a diffeomorphism of spin surfaces. -/
def relabelIn (W : SpinBordism S T) (f : R.Diffeo S) : SpinBordism R T where
  toBordismB := W.toBordismB.relabelIn f.toDiffeomorph f.preserves
  spin := W.spin
  restricts_in := W.restricts_in.relabel
    (W.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    ((W.toBordismB.relabelIn f.toDiffeomorph
      f.preserves).isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    f.symm.toDiffeomorph f.symm.preserves f.symm.isPullback fun t x =>
      congrArg (fun y => W.toBordismB.inCollar (t, y)) (f.toDiffeomorph.apply_symm_apply x).symm
  restricts_out := W.restricts_out

/-- The spin bordism `W` with its outgoing end read through a diffeomorphism of spin surfaces. -/
def relabelOut (W : SpinBordism S T) (g : T.Diffeo U) : SpinBordism S U where
  toBordismB := W.toBordismB.relabelOut g.toDiffeomorph g.preserves
  spin := W.spin
  restricts_in := W.restricts_in
  restricts_out := W.restricts_out.relabel
    (W.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
    ((W.toBordismB.relabelOut g.toDiffeomorph
      g.preserves).isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
    g.toDiffeomorph g.preserves g.isPullback fun t x =>
      congrArg (fun y => W.toBordismB.outCollar (t, y)) (g.toDiffeomorph.symm_apply_apply x).symm

variable (S) in
/-- The product cylinder over a spin surface. -/
def cylinder : SpinBordism S S :=
  ⟨BordismB.cylinder S.surface, (exists_isProductSpin S.spin).choose,
    (exists_isProductSpin S.spin).choose_spec.isSpinRestriction_inCollar,
    (exists_isProductSpin S.spin).choose_spec.isSpinRestriction_outCollar⟩

/-- **The left unit law.** -/
theorem exists_isGluing_cylinder_left (W : SpinBordism S T) :
    ∃ X j₁ j₂, (cylinder S).IsGluing W X j₁ j₂ ∧ W.IsEquivalent X := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have hσi : ContDiff ℝ ∞ (Function.invFun σ) := by
    have h := MonotoneInterpolation.contDiffOn_invFun hσ.contDiff hσ.deriv_pos
    rwa [hσ.surjective.range_eq, contDiffOn_univ] at h
  have h := isGluing_cylinder_left W.toBordismB (BordismB.cylinder S.surface)
    (cylinderDiffeomorph S.surface) (cylinderDiffeomorph_inCollar S.surface)
    (cylinderDiffeomorph_outCollar S.surface) hβ
    ⟨⟨σ, Function.invFun σ, hσ.invFun_apply, hσ.apply_invFun⟩, hσ.contDiff.contMDiff,
      hσi.contMDiff⟩ hσ.strictMono hσ.eq_add_one hσ.eq_self
  obtain ⟨q, h₀, h₁, hq⟩ := (cylinder S).exists_isGluing_of W W.toBordismB h
  exact ⟨_, _, _, hq, W.isEquivalent_of_isPullback_id (isPullback_id_of_inCollar W.toBordismB hσ hβ
    h (exists_isProductSpin S.spin).choose_spec hq.2.1 hq.2.2) h₀ h₁⟩

/-- **The right unit law.** -/
theorem exists_isGluing_cylinder_right (W : SpinBordism S T) :
    ∃ X j₁ j₂, W.IsGluing (cylinder T) X j₁ j₂ ∧ W.IsEquivalent X := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have h := isGluing_cylinder_right W.toBordismB (BordismB.cylinder T.surface)
    (cylinderDiffeomorph T.surface) (cylinderDiffeomorph_inCollar T.surface)
    (cylinderDiffeomorph_outCollar T.surface) hσ hβ
  obtain ⟨q, h₀, h₁, hq⟩ := W.exists_isGluing_of (cylinder T) W.toBordismB h
  exact ⟨_, _, _, hq, W.isEquivalent_of_isPullback_id (isPullback_id_of_outCollar W.toBordismB hσ hβ
    h (exists_isProductSpin T.spin).choose_spec hq.2.1 hq.2.2) h₀ h₁⟩

/-- Equivalent spin bordisms stay so when their incoming ends are read through a diffeomorphism. -/
theorem IsEquivalent.relabelIn {W W' : SpinBordism S T} (h : W.IsEquivalent W') (f : R.Diffeo S) :
    (W.relabelIn f).IsEquivalent (W'.relabelIn f) := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, hout, hs⟩ := h
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => hin (p.1, f.toDiffeomorph p.2) hp⟩, hout,
    hs.mono (endFrames_relabelIn_subset f.preserves)⟩

/-- The frames of the ends do not change when the outgoing end is read through a diffeomorphism. -/
theorem endFrames_relabelOut {M N P : ClosedOrientedManifold 2} (W : BordismB M N)
    (g : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g) :
    (W.relabelOut g hg).endFrames = W.endFrames := by
  have key : ∀ {A B : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × A.carrier → W.carrier}
      {d : EuclideanHalfSpace 1 × B.carrier → W.carrier} (i : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.carrier),
      A.orientation.Preserves B.orientation i → ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c →
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ d → (∀ t x, c (t, x) = d (t, i x)) →
      ∀ a, (∃ p, W.IsEndFrame c (-1) p a) → ∃ p, W.IsEndFrame d (-1) p a := by
    rintro A B c d i hi hc hd h a ⟨p, hp⟩
    refine ⟨OrientedFrameBundle.push hi (i.contMDiff.of_le (by simp)) p, ?_⟩
    rw [← OrientedFrameBundle.push_id (Orientation.Preserves.id _) contMDiff_id a]
    exact FurtherTheory.SpinWeight.isEndFrame_push (j := id) (Orientation.Preserves.id _) hi
      contMDiff_id (i.contMDiff.of_le (by simp)) (hc.of_le (by simp)) (hd.of_le (by simp)) h hp
  have h₁ := W.isLocalDiffeomorph_outCollar.contMDiff
  have h₂ := (W.relabelOut g hg).isLocalDiffeomorph_outCollar.contMDiff
  refine Set.ext fun a => or_congr_right
    ⟨key g.symm hg.diffeomorph_symm h₂ h₁ (fun _ _ => rfl) a, key g hg h₁ h₂ (fun t x => ?_) a⟩
  exact congrArg (fun y => W.outCollar (t, y)) (g.symm_apply_apply x).symm

namespace Hom

/-- The class of the **mapping cylinder** of a diffeomorphism of spin surfaces: the product cylinder
with its incoming end read through the diffeomorphism. -/
def ofDiffeo (f : S.Diffeo T) : Hom S T :=
  mk ((cylinder T).relabelIn f)

/-- **A mapping cylinder composed in front** reads the incoming end through the diffeomorphism. -/
theorem ofDiffeo_comp_mk (f : R.Diffeo S) (W : SpinBordism S T) :
    (ofDiffeo f).comp (mk W) = mk (W.relabelIn f) := by
  obtain ⟨X, j₁, j₂, h, e⟩ := W.exists_isGluing_cylinder_left
  have h' : ((cylinder S).relabelIn f).IsGluing W (X.relabelIn f) j₁ j₂ :=
    ⟨h.1.relabelIn f.toDiffeomorph f.preserves,
      h.2.1.mono (endFrames_relabelIn_subset f.preserves), h.2.2⟩
  exact h'.mk_comp_mk.trans (mk_eq_mk (e.relabelIn f)).symm

/-- **A mapping cylinder composed behind** reads the outgoing end through the diffeomorphism. -/
theorem mk_comp_ofDiffeo (W : SpinBordism S T) (g : T.Diffeo U) :
    (mk W).comp (ofDiffeo g) = mk (W.relabelOut g) := by
  obtain ⟨X, j₁, j₂, h, e⟩ := (W.relabelOut g).exists_isGluing_cylinder_right
  have h' : W.IsGluing ((cylinder U).relabelIn g) X j₁ j₂ :=
    ⟨(BordismB.IsGluing.relabelOut_left_iff _ g.preserves).1 h.1, h.2.1.mono
      (endFrames_relabelOut W.toBordismB g.toDiffeomorph g.preserves).ge,
      h.2.2.mono (endFrames_relabelIn_subset g.preserves)⟩
  exact h'.mk_comp_mk.trans (mk_eq_mk e).symm

/-- **Mapping cylinders compose as the diffeomorphisms do.** -/
theorem ofDiffeo_comp_ofDiffeo (f : R.Diffeo S) (g : S.Diffeo T) :
    (ofDiffeo f).comp (ofDiffeo g) = ofDiffeo (f.trans g) :=
  ofDiffeo_comp_mk f ((cylinder T).relabelIn g)

/-- **The left unit law.** -/
theorem id_comp (f : Hom S T) : (ofDiffeo (.refl S)).comp f = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact ofDiffeo_comp_mk (.refl S) W

/-- **The right unit law.** -/
theorem comp_id (f : Hom S T) : f.comp (ofDiffeo (.refl T)) = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact mk_comp_ofDiffeo W (.refl T)

/-- **Naturality of mapping cylinders.**  A diffeomorphism from `W` onto `W'` that carries the spin
structure relative to the ends, and the collars through the diffeomorphisms `f` and `g` of the ends,
gives a commutative square. -/
theorem mk_comp_ofDiffeo_eq {S' T' : SpinSurface} {W : SpinBordism S T} {W' : SpinBordism S' T'}
    (f : S.Diffeo S') (g : T.Diffeo T')
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier)
    (hψ : W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ)
    (hin : ∀ p, ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar (p.1, f.toDiffeomorph p.2))
    (hout : ∀ p, ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar (p.1, g.toDiffeomorph p.2))
    (hs : W.spin.IsPullback ψ W'.spin W.toBordismB.endFrames) :
    (mk W).comp (ofDiffeo g) = (ofDiffeo f).comp (mk W') := by
  rw [mk_comp_ofDiffeo, ofDiffeo_comp_mk]
  refine mk_eq_mk ⟨ψ, hψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => ?_⟩,
    hs.mono (endFrames_relabelOut W.toBordismB g.toDiffeomorph g.preserves).le⟩
  exact (hout (p.1, g.toDiffeomorph.symm p.2)).trans (congrArg
    (fun y => W'.toBordismB.outCollar (p.1, y)) (g.toDiffeomorph.apply_symm_apply p.2))

end Hom

end SpinBordism

end BordismB
