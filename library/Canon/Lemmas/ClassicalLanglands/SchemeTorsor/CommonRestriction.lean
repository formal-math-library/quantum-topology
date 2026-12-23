import Canon.ClassicalLanglands.TorsorMap

/-!
# Identifications of torsors with a common restriction

Two torsors on one base that restrict to one torsor have isomorphic inverse images.  Isomorphisms
of such torsors commute with these identifications exactly when they have a common restriction.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.MapOver.compare`: the identification.
* `AlgebraicGeometry.SchemeTorsor.MapOver.compare_comm_iff`: when isomorphisms commute with it.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U : Over B} {j : U ⟶ Y}
  {T T' : SchemeTorsor G U} {P P' Q Q' : SchemeTorsor G Y}

/-- The inverse image of an isomorphism of torsors. -/
abbrev pullbackMapIso (j : U ⟶ Y) (p : P ≅ P') : P.pullback j ≅ P'.pullback j :=
  (pullbackFunctor j).mapIso p

namespace MapOver

/-- The source of a map of torsors over a map of bases is the inverse image. -/
abbrev toPullback (s : MapOver j T P) : T ≅ P.pullback j :=
  isoPullback s.hom s.isPullback s.act_hom

/-- The identification of the inverse images of two torsors that restrict to one. -/
abbrev compare (s : MapOver j T P) (t : MapOver j T Q) : P.pullback j ≅ Q.pullback j :=
  s.toPullback.symm ≪≫ t.toPullback

/-- Isomorphisms of torsors commute with those to the inverse images when they commute with the
maps over the map of bases. -/
theorem toPullback_comm_iff (s : MapOver j T P) (s' : MapOver j T' P') (e : T ≅ T')
    (p : P ≅ P') : e ≪≫ s'.toPullback = s.toPullback ≪≫ pullbackMapIso j p ↔
      e.hom.hom ≫ s'.hom = s.hom ≫ p.hom.hom := by
  have hs := isoPullback_hom_fst s.hom s.isPullback s.act_hom
  have hs' := isoPullback_hom_fst s'.hom s'.isPullback s'.act_hom
  have hp : (pullbackMapIso j p).hom.hom ≫ P'.pullbackFst j = P.pullbackFst j ≫ p.hom.hom :=
    pullbackMap_fst p.hom
  have h₁ : (e ≪≫ s'.toPullback).hom.hom ≫ P'.pullbackFst j = e.hom.hom ≫ s'.hom :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs')
  have h₂ : (s.toPullback ≪≫ pullbackMapIso j p).hom.hom ≫ P'.pullbackFst j = s.hom ≫ p.hom.hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hp).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)))
  constructor
  · intro h
    rw [← h₁, h, h₂]
  · intro h
    refine Iso.ext (Hom.ext ((P'.isPullback_pullbackFst j).hom_ext ?_ ?_))
    · rw [h₁, h, h₂]
    · rw [Hom.hom_proj, Hom.hom_proj]

/-- **Isomorphisms of torsors with a common restriction** commute with the identifications of the
inverse images exactly when they have a common restriction. -/
theorem compare_comm_iff (s : MapOver j T P) (t : MapOver j T Q) (s' : MapOver j T' P')
    (t' : MapOver j T' Q') (p : P ≅ P') (q : Q ≅ Q') :
    s.compare t ≪≫ pullbackMapIso j q = pullbackMapIso j p ≪≫ s'.compare t' ↔
      ∃ e : T ≅ T', e.hom.hom ≫ s'.hom = s.hom ≫ p.hom.hom ∧
        e.hom.hom ≫ t'.hom = t.hom ≫ q.hom.hom := by
  constructor
  · intro h
    refine ⟨s.toPullback ≪≫ pullbackMapIso j p ≪≫ s'.toPullback.symm,
      (s.toPullback_comm_iff s' _ p).1 (by simp [Iso.trans_assoc]),
      (t.toPullback_comm_iff t' _ q).1 ?_⟩
    have := congrArg (s.toPullback ≪≫ ·) h
    simp only [compare, Iso.trans_assoc, Iso.self_symm_id_assoc] at this
    simpa only [Iso.trans_assoc] using this.symm
  · rintro ⟨e, hs, ht⟩
    have hs := (s.toPullback_comm_iff s' e p).2 hs
    have ht := (t.toPullback_comm_iff t' e q).2 ht
    rw [compare, compare, Iso.trans_assoc, ← ht, ← Iso.trans_assoc, ← Iso.trans_assoc]
    refine congrArg (· ≪≫ t'.toPullback) ?_
    have := congrArg (fun f => s.toPullback.symm ≪≫ f ≪≫ s'.toPullback.symm) hs
    simpa [Iso.trans_assoc] using this

/-- Every isomorphism of inverse images is the identification of torsors that restrict to one. -/
theorem compare_ofPullback (α : P.pullback j ≅ Q.pullback j) :
    (ofPullback P j).compare ((ofIso α).compOver (ofPullback Q j) (Category.id_comp j)) = α := by
  have h₁ : (ofPullback P j).toPullback = Iso.refl _ :=
    Iso.ext (Hom.ext ((P.isPullback_pullbackFst j).hom_ext
      ((isoPullback_hom_fst _ _ _).trans (Category.id_comp _).symm)
      ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))
  have h₂ : ((ofIso α).compOver (ofPullback Q j) (Category.id_comp j)).toPullback = α :=
    Iso.ext (Hom.ext ((Q.isPullback_pullbackFst j).hom_ext (isoPullback_hom_fst _ _ _)
      ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))
  rw [compare, h₁, h₂]
  exact Iso.refl_trans α

end MapOver

end AlgebraicGeometry.SchemeTorsor
