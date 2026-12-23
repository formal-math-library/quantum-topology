import Canon.Lemmas.AlgebraicGeometry.SmoothSections
import Canon.Lemmas.ClassicalLanglands.Torsor.LocallyTrivial
import Canon.Lemmas.MainEquivalence.Isogeny.InducedIntegral
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints

/-!
# Torsors under a smooth group are the étale locally trivial actions

A smooth surjective morphism has a section over an étale covering.  So a torsor under a smooth group
is the trivial one over an étale covering of its base, and the torsors are exactly the schemes with
an action of the group that have this property.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_etale_mapOver`: torsors are étale locally trivial.
* `AlgebraicGeometry.SchemeTorsor.exists_iso_iff_exists_etale`: the characterisation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry

namespace SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Smooth G.hom] {Y P : Over B}

/-- **A torsor under a smooth group is étale locally trivial**: over an étale covering of its base
it is the trivial torsor. -/
theorem exists_etale_mapOver (T : SchemeTorsor G Y) :
    ∃ (Y' : Over B) (q : Y' ⟶ Y), Etale q.left ∧ Surjective q.left ∧
      Nonempty (MapOver q (trivial G Y') T) := by
  have := T.smooth_proj
  have := T.surjective
  obtain ⟨V, q, t, hq, hs, ht⟩ := Smooth.exists_etale_section T.proj.left
  let r : Over.mk (q ≫ Y.hom) ⟶ T.tot := Over.homMk t (by
    rw [← Over.w T.proj, reassoc_of% ht]
    rfl)
  exact ⟨Over.mk (q ≫ Y.hom), Over.homMk q, hq, hs, ⟨T.ofPoint r (Over.OverMorphism.ext ht)⟩⟩

variable {proj : P ⟶ Y} {a : GrpObj.RightAction G P}

/-- **Torsors under a smooth group are the étale locally trivial actions.**  For a smooth group
scheme `G` a scheme `P` over `Y` with an action of `G` along the fibres is a torsor exactly when,
over some étale covering `Y'` of `Y`, it is `Y' × G`. -/
theorem exists_iso_iff_exists_etale (ha : a.act ≫ proj = fst P G ≫ proj) :
    (∃ (T : SchemeTorsor G Y) (e : T.tot ≅ P), e.hom ≫ proj = T.proj ∧
        T.act ≫ e.hom = lift (fst _ _ ≫ e.hom) (snd _ _) ≫ a.act) ↔
      ∃ (Y' : Over B) (q : Y' ⟶ Y) (t : Y' ⊗ G ⟶ P), Etale q.left ∧
        Surjective q.left ∧ IsPullback t (fst Y' G) proj q ∧
          (trivialAction G Y').act ≫ t = lift (fst _ _ ≫ t) (snd _ _) ≫ a.act := by
  constructor
  · rintro ⟨T, e, he, hact⟩
    obtain ⟨Y', q, hq, hs, ⟨m⟩⟩ := T.exists_etale_mapOver
    refine ⟨Y', q, m.hom ≫ e.hom, hq, hs, ?_, ?_⟩
    · have h := m.isPullback.paste_horiz
        (IsPullback.of_horiz_isIso ⟨show e.hom ≫ proj = T.proj ≫ 𝟙 Y by rw [he, Category.comp_id]⟩)
      rwa [Category.comp_id] at h
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) m.act_hom).trans ?_)
      rw [Category.assoc, hact, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
      rfl
  · rintro ⟨Y', q, t, hq, hs, ht, hta⟩
    exact exists_of_locallyTrivial ha t ht hta

end SchemeTorsor

end AlgebraicGeometry
