import Canon.ClassicalLanglands.TorsorMap

/-!
# Tests of operations on maps of torsors over maps of their bases

The source of a map is the inverse image of the target, maps over the identity are isomorphisms
of torsors, and maps of trivial torsors are determined on the unit section.
-/

namespace AlgebraicGeometry.SchemeTorsor.MapOverSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- The source of a map over `f` is the inverse image of its target. -/
theorem source_iso_pullback {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (e : MapOver f Q P) :
    ∃! i : MapOver (𝟙 Y') Q (P.pullback f), i.hom ≫ P.pullbackFst f = e.hom :=
  ⟨(MapOver.ofPullback P f).lift e (𝟙 Y') (Category.id_comp f), MapOver.lift_hom_fst _ _ _ _,
    fun i hi => (MapOver.ofPullback P f).hom_ext_of_comp
      (hi.trans (MapOver.lift_hom_fst _ _ _ _).symm)⟩

/-- Maps over the identity are exactly the isomorphisms of torsors. -/
noncomputable def idEquivIso (P Q : SchemeTorsor G Y) : MapOver (𝟙 Y) P Q ≃ (P ≅ Q) where
  toFun e := e.toIso rfl
  invFun i := MapOver.ofIso i
  left_inv _ := MapOver.ext rfl
  right_inv _ := Iso.ext (hom_ext rfl)

/-- A map of torsors commutes with the action of every point of the group. -/
theorem commutes_with_points {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (e : MapOver f Q P) {T : Over B} (q : T ⟶ Q.tot) (g : T ⟶ G) :
    CartesianMonoidalCategory.lift q g ≫ Q.act ≫ e.hom =
      CartesianMonoidalCategory.lift (q ≫ e.hom) g ≫ P.act := by
  rw [e.act_hom, comp_lift_assoc]
  simp

/-- A map between two trivial torsors is a left translation: it is determined by the image of
the unit section. -/
theorem trivial_determined [Flat G.hom] [LocallyOfFinitePresentation G.hom] {f : Y' ⟶ Y}
    (e e' : MapOver f (trivial G Y') (trivial G Y))
    (h : CartesianMonoidalCategory.lift (𝟙 Y') (toUnit Y' ≫ η[G]) ≫ e.hom =
      CartesianMonoidalCategory.lift (𝟙 Y') (toUnit Y' ≫ η[G]) ≫ e'.hom) : e = e' := by
  have key : CartesianMonoidalCategory.lift
      (fst Y' G ≫ CartesianMonoidalCategory.lift (𝟙 Y') (toUnit Y' ≫ η[G])) (snd Y' G) ≫
        (trivial G Y').act = 𝟙 (Y' ⊗ G) := by
    change CartesianMonoidalCategory.lift _ _ ≫
      CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) = _
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.one_eq_one]
  refine MapOver.ext ?_
  have hk : ∀ d : MapOver f (trivial G Y') (trivial G Y), d.hom =
      CartesianMonoidalCategory.lift (fst Y' G ≫
        CartesianMonoidalCategory.lift (𝟙 Y') (toUnit Y' ≫ η[G]) ≫ d.hom) (snd Y' G) ≫
          (trivial G Y).act := fun d => by
    have := commutes_with_points d
      (fst Y' G ≫ CartesianMonoidalCategory.lift (𝟙 Y') (toUnit Y' ≫ η[G])) (snd Y' G)
    exact ((Category.id_comp d.hom).symm.trans
      ((congrArg (· ≫ d.hom) key.symm).trans (Category.assoc _ _ _))).trans
        (this.trans (congrArg (fun z => CartesianMonoidalCategory.lift z (snd Y' G) ≫
          (trivial G Y).act) (Category.assoc _ _ _)))
  rw [hk e, hk e', h]

end AlgebraicGeometry.SchemeTorsor.MapOverSanity
