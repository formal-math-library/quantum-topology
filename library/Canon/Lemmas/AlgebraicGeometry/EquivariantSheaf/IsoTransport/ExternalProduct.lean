/-
External products commute with isomorphisms of diagrams of graded rings.
-/
import Canon.Lemmas.Algebra.Homology.Map2Square
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Basic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalProductAssoc

/-!
# External products and transport

External products of transported modules and complexes are the transports of the external products
along the product of the isomorphisms.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.externalProductRestrictIso`
* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.nonempty_derivedExternalProduct_transport`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits ComplexShape TensorProduct
  DirectSum HomologicalComplex

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

open External

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'} {φ : Map X' X} (hφ : φ.IsReindexing) {χ : Map Y' Y}
  (hχ : χ.IsReindexing) (M : X.Modules) (N : Y.Modules)

/-- The sections of a restricted module are those of the module. -/
def totRestrict (U : P') : Tot (hφ.restriction.obj M) U ≃ₗ[ℂ] Tot M (φ.base U) :=
  LinearEquiv.refl ℂ (Tot M (φ.base U))

theorem totRestrict_totOf (U : P') (d : ℤ) (x : M.obj.obj (⟨φ.base U, d⟩ : X.Site)) :
    totRestrict hφ M U (totOf (hφ.restriction.obj M) U d x) = totOf M (φ.base U) d x :=
  rfl

theorem totRestrict_smul (U : P') (g : X.ring (φ.base U)) (t : Tot (hφ.restriction.obj M) U) :
    totRestrict hφ M U (φ.app U g • t) = g • totRestrict hφ M U t := by
  induction t using DirectSum.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | of d x =>
    induction g using piece_induction with
    | hadd a b ha hb => simp only [map_add, add_smul, ha, hb]
    | hpiece i a ha =>
      show totRestrict hφ M U (φ.app U a • totOf (hφ.restriction.obj M) U d x) =
        a • totOf M (φ.base U) d x
      rw [smul_totOf rfl (φ.app_mem_piece ha)]
      refine Eq.trans ?_ (smul_totOf (M := M) (U := φ.base U) (d := d) rfl ha x).symm
      refine totOf_map_eq (M := M) (U := φ.base U) rfl x _ _ ?_
      exact (φ.appEquiv hφ.bijective_app U).symm_apply_apply a

theorem totRestrict_totRes {U V : P'} (h : U ≤ V) (t : Tot (hφ.restriction.obj M) U) :
    totRestrict hφ M V (totRes (hφ.restriction.obj M) h t) =
      totRes M (φ.base_monotone h) (totRestrict hφ M U t) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    show totRestrict hφ M V (DirectSum.toModule ℂ ℤ _ _ (totOf (hφ.restriction.obj M) U d x)) =
      DirectSum.toModule ℂ ℤ (Tot M (φ.base V)) _ (totOf M (φ.base U) d x)
    rw [DirectSum.toModule_lof]
    refine Eq.trans ?_ (DirectSum.toModule_lof ℂ
      (M := fun d : ℤ => M.obj.obj (⟨φ.base U, d⟩ : X.Site))
      (φ := fun d => totOf M (φ.base V) d ∘ₗ
        (M.obj.map (homComponent (X := X) (φ.base_monotone h) d d 1)).hom) d x).symm
    refine congrArg (fun a => totOf M (φ.base V) d (M.obj.map a x)) (Subtype.ext ?_)
    show (φ.appEquiv hφ.bijective_app V).symm (homComponent (X := X') h d d 1).1 = _
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), map_one,
      homComponent_coe _ (by rw [sub_self]; exact one_mem_piece _)]

theorem totRestrict_totMapLin {M' : X.Modules} (α : M ⟶ M') (U : P')
    (t : Tot (hφ.restriction.obj M) U) :
    totRestrict hφ M' U (totMapLin U (hφ.restriction.map α) t) =
      totMapLin (φ.base U) α (totRestrict hφ M U t) :=
  rfl

/-- The sections of an external product of restricted modules. -/
def externalSections (U : P' × Q') :
    Tot (obj (hφ.restriction.obj M) (hχ.restriction.obj N)) U ≃ₗ[ℂ]
      Tot (obj M N) ((Map.prodMap φ χ).base U) :=
  totEquivPairTot _ _ U ≪≫ₗ
    TensorProduct.congr (totRestrict hφ M U.1) (totRestrict hχ N U.2) ≪≫ₗ
    (totEquivPairTot M N (φ.base U.1, χ.base U.2)).symm

theorem externalSections_sectionTmul (U : P' × Q') (x : Tot (hφ.restriction.obj M) U.1)
    (y : Tot (hχ.restriction.obj N) U.2) :
    externalSections hφ hχ M N U (sectionTmul _ _ U x y) =
      sectionTmul M N (φ.base U.1, χ.base U.2) (totRestrict hφ M U.1 x)
        (totRestrict hχ N U.2 y) := by
  show (totEquivPairTot M N (φ.base U.1, χ.base U.2)).symm
    (TensorProduct.congr (totRestrict hφ M U.1) (totRestrict hχ N U.2)
      (totEquivPairTot _ _ U (sectionTmul _ _ U x y))) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.congr_tmul]
  rfl

theorem externalSections_totOf_mem (U : P' × Q') (d : ℤ)
    (z : (obj (hφ.restriction.obj M) (hχ.restriction.obj N)).obj.obj
      (⟨U, d⟩ : (X'.prod Y').Site)) :
    externalSections hφ hχ M N U (totOf _ U d z) ∈
      LinearMap.range (totOf (obj M N) ((Map.prodMap φ χ).base U) d) := by
  refine apply_totOf_mem _ _ (externalSections hφ hχ M N U).toLinearMap _
    (fun i j hij x y => ?_) z
  show externalSections hφ hχ M N U _ ∈ _
  rw [externalSections_sectionTmul]
  obtain ⟨v, hv⟩ := exists_sectionTmul_totOf M N (U := (φ.base U.1, χ.base U.2)) hij x y
  exact ⟨v, hv.symm⟩

theorem externalSections_smul (U : P' × Q')
    (g : (X.prod Y).ring ((Map.prodMap φ χ).base U))
    (t : Tot (obj (hφ.restriction.obj M) (hχ.restriction.obj N)) U) :
    externalSections hφ hχ M N U ((Map.prodMap φ χ).app U g • t) =
      g • externalSections hφ hχ M N U t := by
  induction t using sections_induction _ _ with
  | hadd t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | htmul x y =>
    induction g using TensorProduct.induction_on with
    | zero =>
      erw [map_zero, zero_smul]
      exact (map_zero _).trans (zero_smul ((X.prod Y).ring ((Map.prodMap φ χ).base U)) _).symm
    | add g g' hg hg' =>
      erw [map_add, add_smul, add_smul, map_add]
      exact congrArg₂ (· + ·) hg hg'
    | tmul a b =>
      change X.ring (φ.base U.1) at a
      change Y.ring (χ.base U.2) at b
      refine (congrArg (fun r => externalSections hφ hχ M N U (r • sectionTmul _ _ U x y))
        (Map.prodMap_app_tmul φ χ U a b)).trans ?_
      refine (congrArg (externalSections hφ hχ M N U)
        (smul_sectionTmul _ _ (U := U) (φ.app U.1 a) (χ.app U.2 b) x y)).trans ?_
      refine (externalSections_sectionTmul hφ hχ M N U _ _).trans ?_
      rw [totRestrict_smul, totRestrict_smul]
      refine Eq.trans ?_ (congrArg
        (fun s : Tot (obj M N) ((Map.prodMap φ χ).base U) =>
          (show (X.prod Y).ring ((Map.prodMap φ χ).base U) from a ⊗ₜ[ℂ] b) • s)
        (externalSections_sectionTmul hφ hχ M N U x y)).symm
      exact (smul_sectionTmul M N (U := (φ.base U.1, χ.base U.2)) a b _ _).symm

theorem externalSections_totRes {U V : P' × Q'} (h : U ≤ V)
    (t : Tot (obj (hφ.restriction.obj M) (hχ.restriction.obj N)) U) :
    externalSections hφ hχ M N V (totRes _ h t) =
      totRes (obj M N) ((Map.prodMap φ χ).base_monotone h) (externalSections hφ hχ M N U t) := by
  induction t using sections_induction _ _ with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    refine (congrArg (externalSections hφ hχ M N V) (totRes_sectionTmul _ _ h x y)).trans ?_
    refine (externalSections_sectionTmul hφ hχ M N V _ _).trans ?_
    rw [totRestrict_totRes, totRestrict_totRes]
    refine Eq.trans ?_ (congrArg (totRes (obj M N) ((Map.prodMap φ χ).base_monotone h))
      (externalSections_sectionTmul hφ hχ M N U x y)).symm
    exact (totRes_sectionTmul M N (U := (φ.base U.1, χ.base U.2))
      (V := (φ.base V.1, χ.base V.2)) ⟨φ.base_monotone h.1, χ.base_monotone h.2⟩ _ _).symm

variable {M N} in
theorem externalSections_map {M' : X.Modules} {N' : Y.Modules} (α : M ⟶ M') (β : N ⟶ N')
    (U : P' × Q') (t : Tot (obj (hφ.restriction.obj M) (hχ.restriction.obj N)) U) :
    externalSections hφ hχ M' N' U
        (totMapLin U (External.map (hφ.restriction.map α) (hχ.restriction.map β)) t) =
      totMapLin ((Map.prodMap φ χ).base U) (External.map α β)
        (externalSections hφ hχ M N U t) := by
  induction t using sections_induction _ _ with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    refine (congrArg (externalSections hφ hχ M' N' U)
      (totMapLin_map_sectionTmul _ _ U x y)).trans ?_
    refine (externalSections_sectionTmul hφ hχ M' N' U _ _).trans ?_
    refine Eq.trans ?_ (congrArg (totMapLin ((Map.prodMap φ χ).base U) (External.map α β))
      (externalSections_sectionTmul hφ hχ M N U x y)).symm
    exact (totMapLin_map_sectionTmul α β (φ.base U.1, χ.base U.2) _ _).symm

/-- The external product of two restricted modules is the restricted external product. -/
def externalIso :
    obj (hφ.restriction.obj M) (hχ.restriction.obj N) ≅
      (hφ.prodMap hχ).restriction.obj (obj M N) :=
  restrictIsoOfSections (Map.prodMap φ χ) (hφ.prodMap hχ).bijective_app
    (externalSections hφ hχ M N) (externalSections_totOf_mem hφ hχ M N)
    (externalSections_smul hφ hχ M N) (externalSections_totRes hφ hχ M N)

variable {M N} in
theorem externalIso_naturality {M' : X.Modules} {N' : Y.Modules} (α : M ⟶ M') (β : N ⟶ N') :
    External.map (hφ.restriction.map α) (hχ.restriction.map β) ≫ (externalIso hφ hχ M' N').hom =
      (externalIso hφ hχ M N).hom ≫ (hφ.prodMap hχ).restriction.map (External.map α β) :=
  restrictIsoOfSections_naturality _ _ _ _ _ _ _ _ _ _ _ _ (externalSections_map hφ hχ α β)

variable (X' Y') in
/-- The external product of restricted modules, as a bifunctor. -/
abbrev restrictedExternalProduct : X.Modules ⥤ Y.Modules ⥤ (X'.prod Y').Modules :=
  hφ.restriction ⋙ externalProduct X' Y' ⋙
    (Functor.whiskeringLeft _ _ _).obj hχ.restriction

/-- **External products commute with restriction along isomorphisms**, naturally. -/
def externalProductRestrictIso :
    restrictedExternalProduct X' Y' hφ hχ ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (hφ.prodMap hχ).restriction :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N => externalIso hφ hχ M N)
    (fun β => by
      show External.map (𝟙 _) (hχ.restriction.map β) ≫ _ = _
      rw [← CategoryTheory.Functor.map_id hφ.restriction]
      exact externalIso_naturality hφ hχ (𝟙 _) β))
    (fun α => NatTrans.ext <| funext fun N => by
      show External.map (hφ.restriction.map α) (𝟙 _) ≫ _ = _
      rw [← CategoryTheory.Functor.map_id hχ.restriction]
      exact externalIso_naturality hφ hχ α (𝟙 N))

/-- **Derived external products commute with transport.** -/
theorem nonempty_derivedExternalProduct_transport (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) :
    Nonempty (((derivedExternalProduct X' Y').obj (hφ.transport.obj A)).obj (hχ.transport.obj B) ≅
      (hφ.prodMap hχ).transport.obj (((derivedExternalProduct X Y).obj A).obj B)) :=
  Functor.nonempty_map₂_derived_iso_of_square (derivedExternalProduct X Y)
    (derivedExternalProduct X' Y') (externalProductRestrictIso hφ hχ) A B

end AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

end
