import Canon.NumberTheory.ModularForms.ModularCurve.Isogeny

/-!
# Maps to the modular curve of level n

## Main results

* `ComplementaryLemmas.UniversalLevelCurve.hom_ext`: a map to `M_n` is determined by the isomorphism class
  of the elliptic curve with level structure that it classifies.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped Obj

namespace ComplementaryLemmas

variable {n p : ℕ} {S T U : Scheme.{u}}

/-- The base change of a section lies over it. -/
lemma pullbackSection_left_fst (f : T ⟶ S) {E : Over S} (P : 𝟙_ (Over S) ⟶ E) :
    (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map P).left ≫
      pullback.fst E.hom f = f ≫ P.left := by
  have h1 : ((Over.pullback f).map P).left ≫ pullback.fst E.hom f =
      pullback.fst (𝟙_ (Over S)).hom f ≫ P.left := by
    simp only [Over.pullback_map_left]; exact pullback.lift_fst _ _ _
  have h3 : (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
      pullback.snd (𝟙_ (Over S)).hom f = 𝟙 T := Over.w (Functor.LaxMonoidal.ε (Over.pullback f))
  have h4 : pullback.fst (𝟙_ (Over S)).hom f = pullback.snd (𝟙_ (Over S)).hom f ≫ f :=
    (Category.comp_id _).symm.trans pullback.condition
  rw [Over.comp_left, Category.assoc, h1, h4, Category.assoc, reassoc_of% h3]
  exact Category.id_comp _

lemma LevelModuli.map_map (f : T ⟶ S) (g : U ⟶ T) (x : LevelModuli n S) :
    LevelModuli.map g (LevelModuli.map f x) = LevelModuli.map (g ≫ f) x :=
  (ConcreteCategory.congr_hom ((levelModuliFunctor n).map_comp f.op g.op) x).symm

lemma HeckeModuli.sourceProj_map (f : T ⟶ S) (x : HeckeModuli n p S) :
    HeckeModuli.sourceProj (HeckeModuli.map f x) = LevelModuli.map f (HeckeModuli.sourceProj x) :=
  ConcreteCategory.congr_hom ((heckeModuliFunctor.sourceProj n p).naturality f.op) x

lemma HeckeModuli.targetProj_map (f : T ⟶ S) (x : HeckeModuli n p S) :
    HeckeModuli.targetProj (HeckeModuli.map f x) = LevelModuli.map f (HeckeModuli.targetProj x) :=
  ConcreteCategory.congr_hom ((heckeModuliFunctor.targetProj n p).naturality f.op) x

/-- A map to `M_n` is determined by the isomorphism class of the elliptic curve with level structure
that it classifies. -/
theorem UniversalLevelCurve.hom_ext (X : UniversalLevelCurve.{u} n) {f g : S ⟶ X.M}
    (h : LevelModuli.map f (Quot.mk _ ⟨X.E, X.P, X.Q, X.isLevelStructure⟩) =
      LevelModuli.map g (Quot.mk _ ⟨X.E, X.P, X.Q, X.isLevelStructure⟩)) : f = g := by
  let ξ : LevelCurve n X.M := ⟨X.E, X.P, X.Q, X.isLevelStructure⟩
  let c : LevelModuli n S → (S ⟶ X.M) :=
    Quot.lift (fun A ↦ (X.universal S A.E A.P A.Q A.isLevelStructure).choose) (by
      rintro A B ⟨e, hP, hQ⟩
      refine (X.universal S B.E B.P B.Q B.isLevelStructure).choose_spec.2 _ ?_
      obtain ⟨g, hg, h0, hgP, hgQ⟩ :=
        (X.universal S A.E A.P A.Q A.isLevelStructure).choose_spec.1
      let i : A.E.obj.X ≅ B.E.obj.X :=
        (CommGrp.forget _).mapIso ((IsEllipticCurve S).ι.mapIso e)
      have : IsMonHom i.hom := inferInstanceAs (IsMonHom e.hom.hom.hom.hom.hom)
      let j : A.E.obj.X.left ≅ B.E.obj.X.left := (Over.forget S).mapIso i
      have hi {R : 𝟙_ (Over S) ⟶ A.E.obj.X} {R' : 𝟙_ (Over S) ⟶ B.E.obj.X}
          (h : R ≫ i.hom = R') : R'.left ≫ j.inv = R.left := by
        rw [← h, Over.comp_left, Category.assoc]
        exact (congrArg _ j.hom_inv_id).trans (Category.comp_id _)
      refine ⟨j.inv ≫ g, hg.of_iso j (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
      · simp
      · exact (Category.comp_id _).trans (Over.w i.hom).symm
      · simp
      · simp
      · rw [reassoc_of% (hi (IsMonHom.one_hom i.hom)), h0]
      · rw [reassoc_of% (hi hP), hgP]
      · rw [reassoc_of% (hi hQ), hgQ])
  have hc (f : S ⟶ X.M) : c (LevelModuli.map f (Quot.mk _ ξ)) = f :=
    ((X.universal S _ _ _ (ξ.pullback f).isLevelStructure).choose_spec.2 f
      ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _, pullbackSection_left_fst f η[X.E.obj.X],
        pullbackSection_left_fst f X.P, pullbackSection_left_fst f X.Q⟩).symm
  rw [← hc f, h, hc g]

end ComplementaryLemmas
