/-
The bar complex of the diagonal on external products with a K-flat complex.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DiagonalResolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardSupport
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorTotalSections

/-!
# The bar complex of the diagonal on external products with a K-flat complex

If the sections of a complex on every open are K-flat over the functions there, tensoring with it
keeps quasi-isomorphisms.  So on the external product of any complex with it the totalised bar
complex of the diagonal maps quasi-isomorphically to the termwise restriction to the diagonal.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.quasiIso_tensorTotal_map_app`
* `AlgebraicGeometry.GradedRingDiagram.totalisesToQuasiIso_diagonal_of_isKFlat`
-/

open CategoryTheory CategoryTheory.Linear.RightModule ComplexShape HomologicalComplex₂
  MonoidalCategory

noncomputable section

namespace HomologicalComplex₂

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {T : A ⥤ B} [T.Additive]
  {τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0} {C C' : Type*} [Category* C] [Category* C']
  {E : C ⥤ C' ⥤ CochainComplex A ℤ} {F : C ⥤ C' ⥤ CochainComplex B ℤ}

/-- If the totalisation and the termwise functor send a morphism to quasi-isomorphisms, its source
may be replaced by its target. -/
theorem TotalisesToQuasiIso.of_quasiIso
    (e : E ⋙ (Functor.whiskeringRight _ _ _).obj (T.mapHomologicalComplex (up ℤ)) ≅ F)
    {K K' : C} (f : K ⟶ K') {L : C'} (h : TotalisesToQuasiIso τ ((E.obj K).obj L))
    (h₁ : QuasiIso ((totalisation Φ).map ((E.map f).app L))) (h₂ : QuasiIso ((F.map f).app L)) :
    TotalisesToQuasiIso τ ((E.obj K').obj L) := by
  have h₀ : QuasiIso ((totalisationMap τ).app ((E.obj K).obj L)) := h
  have h₃ : QuasiIso ((totalisation (T ⋙ HomologicalComplex.single B (up ℤ) 0)).map
      ((E.map f).app L)) := by
    let t := totalisationSingleIso T
    refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (t.app _ ≪≫ (e.app K).app L)
      (t.app _ ≪≫ (e.app K').app L) ?_)).2 h₂
    have h' : (T.mapHomologicalComplex (up ℤ)).map ((E.map f).app L) ≫ (e.hom.app K').app L =
        (e.hom.app K).app L ≫ (F.map f).app L := NatTrans.congr_app (e.hom.naturality f) L
    simp only [Iso.trans_hom, Iso.app_hom, Arrow.mk_hom, Category.assoc, ← h']
    exact (t.hom.naturality_assoc _ _).symm
  have : QuasiIso ((totalisation Φ).map ((E.map f).app L) ≫ (totalisationMap τ).app _) := by
    rw [(totalisationMap τ).naturality]
    infer_instance
  exact quasiIso_of_comp_left ((totalisation Φ).map ((E.map f).app L)) _

end HomologicalComplex₂

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {K K' : CochainComplex X.Modules ℤ}

/-- The external product of a quasi-isomorphism with a complex is a quasi-isomorphism. -/
theorem quasiIso_externalTotal_map_app {Q : Type} [Preorder Q] {Y : GradedRingDiagram Q}
    (f : K ⟶ K') [QuasiIso f] (L : CochainComplex Y.Modules ℤ) :
    QuasiIso (((externalTotal X Y).map f).app L) :=
  (externalTotal_map_app X Y f L).symm ▸ quasiIso_externalTotal_map f (𝟙 L)

variable {L : CochainComplex X.Modules ℤ}
  (hL : ∀ U, CochainComplex.IsKFlat (((totFunctor U).mapHomologicalComplex (up ℤ)).obj L))

include hL

/-- **The tensor product with a complex that is K-flat on every open keeps quasi-isomorphisms.** -/
theorem quasiIso_tensorTotal_map_app (f : K ⟶ K') [QuasiIso f] :
    QuasiIso (((tensorTotal X).map f).app L) := by
  refine quasiIso_of_totFunctor _ fun U => ?_
  let T := (totFunctor (X := X) U).mapHomologicalComplex (up ℤ)
  let e := tensorTotalSectionsIso X U
  have : QuasiIso (T.map f) := inferInstance
  have e' : Arrow.mk (HomologicalComplex.mapBifunctorMap (T.map f) (𝟙 (T.obj L))
      (curriedTensor (ModuleCat.{0} (X.ring U))) (up ℤ)) ≅
        Arrow.mk (T.map (((tensorTotal X).map f).app L)) :=
    Arrow.isoMk ((e.app K).app L) ((e.app K').app L)
      ((NatTrans.congr_app (e.hom.naturality f) L).symm.trans
        (congrArg (· ≫ (e.hom.app K').app L)
          (congrArg (fun g => HomologicalComplex₂.total.map g (up ℤ))
            ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ (T.obj L))).trans
              (Category.comp_id _)).symm)))
  exact (quasiIso_iff_of_arrow_mk_iso _ _ e').1 ((hL U).quasiIso_tensor (T.map f))

/-- The first complex may be replaced by a quasi-isomorphic one. -/
theorem totalisesToQuasiIso_diagonal_of_quasiIso (f : K ⟶ K') [QuasiIso f]
    (h : TotalisesToQuasiIso (diagonalAug X) (((externalTotal X X).obj K).obj L)) :
    TotalisesToQuasiIso (diagonalAug X) (((externalTotal X X).obj K').obj L) :=
  have := quasiIso_externalTotal_map_app f L
  h.of_quasiIso (externalTotalDiagonalIso X) f
    (quasiIso_totalisation_bar (Map.diagonal X).bimodule (((externalTotal X X).map f).app L))
    (quasiIso_tensorTotal_map_app hL f)

variable (K) in
/-- **On the external product with a complex that is K-flat on every open** the totalised bar
complex of the diagonal maps quasi-isomorphically to the termwise restriction to the diagonal. -/
theorem totalisesToQuasiIso_diagonal_of_isKFlat :
    TotalisesToQuasiIso (diagonalAug X) (((externalTotal X X).obj K).obj L) :=
  have := quasiIso_totalisationCoverAug K
  totalisesToQuasiIso_diagonal_of_quasiIso hL ((totalisationCoverAug ℂ X.Site).app K)
    (totalisesToQuasiIso_diagonal K L)

end AlgebraicGeometry.GradedRingDiagram

end
