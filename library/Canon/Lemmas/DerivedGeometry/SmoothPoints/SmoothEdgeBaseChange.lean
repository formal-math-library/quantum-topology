import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothWeakPushout
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.InfinityCat.CorepresentedFibreProductClasses

/-!
# Smooth maps of affines

A map of affines over animated algebras, that is a left fibration between left fibrations with
strongly initial vertices, is affine with smooth base changes when its map of algebras is smooth:
its base change to an affine is the affine of the cobase change of a cell model of that map.

## Main results

* `DerivedGeometry.isAffineMorphismWith_of_isSmooth`: the theorem.
* `DerivedGeometry.Prestack.IsSmoothPoint.of_isSmooth_edge`: so a point that receives a smooth map
  from a smooth point is smooth.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  CommDGAlgCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

open CellExtension
open Prestack (isSmooth_δ_one)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Every animated algebra is that of a semifree algebra, up to isomorphism of classes. -/
theorem exists_semifree_model (hT : InfinityCat.IsEquivalence (toAnimated k))
    (v : (animatedAlgebras k) _⦋0⦌) :
    ∃ R : (semifreeAlgebras k).Obj,
      Nonempty (SSet.hoObj v ≅ SSet.hoObj ((toAnimated k).app _ (vertexOf R))) := by
  have := hT.2.1
  have := isEquivalence_hoFunctor_map hT
  let P := (hoFunctor.map (toAnimated k)).toFunctor
  obtain ⟨R, hR⟩ := exists_vertexOf_eq (P.objPreimage (SSet.hoObj v)).as.as
  exact ⟨R, ⟨(P.objObjPreimageIso (SSet.hoObj v)).symm ≪≫
    eqToIso (congrArg (fun w => SSet.hoObj ((toAnimated k).app _ w)) hR.symm)⟩⟩

/-- Every class between the animated algebras of semifree algebras is that of a map. -/
theorem exists_map_model (hT : InfinityCat.IsEquivalence (toAnimated k))
    {R S : (semifreeAlgebras k).Obj}
    (c : SSet.hoObj ((toAnimated k).app _ (vertexOf R)) ⟶
      SSet.hoObj ((toAnimated k).app _ (vertexOf S))) :
    ∃ f : R.1 ⟶ S.1, imageClass (toAnimated k) (classOfHom (homOfMap f)) = c := by
  have := isEquivalence_hoFunctor_map hT
  let P := (hoFunctor.map (toAnimated k)).toFunctor
  let c' : P.obj (SSet.hoObj (X := DGAlgebra k) (vertexOf R)) ⟶
      P.obj (SSet.hoObj (X := DGAlgebra k) (vertexOf S)) := c
  obtain ⟨φ, hφ⟩ := exists_classOfHom_eq (P.preimage c')
  obtain ⟨f, rfl⟩ := exists_homOfMap_eq φ
  refine ⟨f, ?_⟩
  rw [hφ]
  exact P.map_preimage c'

/-- A square with two invertible sides, read along them. -/
theorem comp_inv_eq_of_square {D : Type*} [Category D] {a b c d e : D} (ix : a ≅ b)
    {i : a ⟶ c} (ia : c ≅ d) {f : b ⟶ e} {t : e ⟶ d} (ht : IsIso t) {g : b ⟶ d} (h : f ≫ t = g)
    (hg : g = ix.inv ≫ i ≫ ia.hom) : i ≫ (ia ≪≫ (asIso t).symm).hom = ix.hom ≫ f := by
  subst hg
  rw [← cancel_mono t]
  simp [h]

variable {X Y : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k} {g : Y ⟶ X}

/-- **A smooth map of affines is affine with smooth base changes.** -/
theorem isAffineMorphismWith_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hp : leftFibrations p) (hg : leftFibrations g) {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    {y : Y _⦋0⦌} (hy : IsStronglyInitial y) (α : SSet.Edge x (g.app _ y))
    (hα : animatedAlgebras.IsSmooth (p.app _ α.edge)) :
    IsAffineMorphismWith p {e | animatedAlgebras.IsSmooth e} g := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : ∀ U V : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom U V) :=
    fun U V => kanComplex_mapsUnderForms V.1 U.2
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have := hg.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration g
  have hgp : leftFibrations (g ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp g p hg hp
  refine isAffineMorphismWith_of_forall isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
    hp (by assumption) fun c => ?_
  let h := altSlice.forget (SSet.const c : Δ[0] ⟶ X)
  have hh : leftFibrations h := altSlice.leftFibrations_forget _
  have hq := HomInitial.isStronglyInitial_identity c
  obtain ⟨β⟩ := hx.nonempty_edge (h.app _ (sliceIdentity c))
  -- semifree models of the two maps
  obtain ⟨R, ⟨ix⟩⟩ := exists_semifree_model hT (p.app _ x)
  obtain ⟨A, ⟨ia⟩⟩ := exists_semifree_model hT (p.app _ (g.app _ y))
  obtain ⟨C, ⟨ic⟩⟩ := exists_semifree_model hT (p.app _ (h.app _ (sliceIdentity c)))
  obtain ⟨φ, hφ⟩ := exists_map_model hT (ix.inv ≫ imageClass p (edgeClass α) ≫ ia.hom)
  obtain ⟨ψ, hψ⟩ := exists_map_model hT (ix.inv ≫ imageClass p (edgeClass β) ≫ ic.hom)
  obtain ⟨E, qa, hqa, -, hba, -⟩ := exists_semifree_factorization φ
  obtain ⟨F, qb, hqb, -, hbb, -⟩ := exists_semifree_factorization ψ
  let ta := imageClass (toAnimated k)
    (classOfHom (homOfMap (X := semifreeTotal E) (Y := A) qa))
  let tb := imageClass (toAnimated k)
    (classOfHom (homOfMap (X := semifreeTotal F) (Y := C) qb))
  have hta : IsIso ta := by
    exact @isIso_imageClass _ _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1
      (hba.isInvertibleEdge (X := semifreeTotal E) (Y := A)))
  have htb : IsIso tb := by
    exact @isIso_imageClass _ _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1
      (hbb.isInvertibleEdge (X := semifreeTotal F) (Y := C)))
  let εa := morphismEdge (homOfMap (X := R) (Y := semifreeTotal E) E.incl)
  let εb := morphismEdge (homOfMap (X := R) (Y := semifreeTotal F) F.incl)
  let ia' := ia ≪≫ (@asIso _ _ _ _ ta hta).symm
  have hεa : imageClass p (edgeClass α) ≫ ia'.hom =
      ix.hom ≫ edgeClass (εa.map (toAnimated k)) :=
    comp_inv_eq_of_square ix ia hta
      ((imageClass_comp (toAnimated k) _ _).symm.trans (congrArg (imageClass (toAnimated k))
        ((classOfHom_comp _ _).trans
          (congrArg classOfHom ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hqa))))))
      hφ
  let ic' := ic ≪≫ (@asIso _ _ _ _ tb htb).symm
  have hεb : imageClass p (edgeClass β) ≫ ic'.hom =
      ix.hom ≫ edgeClass (εb.map (toAnimated k)) :=
    comp_inv_eq_of_square ix ic htb
      ((imageClass_comp (toAnimated k) _ _).symm.trans (congrArg (imageClass (toAnimated k))
        ((classOfHom_comp _ _).trans
          (congrArg classOfHom ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hqb))))))
      hψ
  -- the model of the smooth map is smooth
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq ix.inv
  obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq ia'.hom
  have hsE : animatedAlgebras.IsSmooth (εa.map (toAnimated k)).edge := by
    have hi' : IsInvertibleEdge i :=
      (isInvertibleEdge_iff_isIso_class i).2 (by rw [hi]; exact Iso.isIso_inv ix)
    have hj' : IsInvertibleEdge j :=
      (isInvertibleEdge_iff_isIso_class j).2 (by rw [hj]; exact Iso.isIso_hom ia')
    have hc : edgeClass (εa.map (toAnimated k)) =
        edgeClass i ≫ edgeClass (α.map p) ≫ edgeClass j :=
      ((ix.inv_hom_id_assoc _).symm.trans (congrArg (ix.inv ≫ ·) hεa.symm)).trans
        (congrArg₂ (fun r s => r ≫ imageClass p (edgeClass α) ≫ s) hi.symm hj.symm)
    exact animatedAlgebras.IsSmooth.of_homMk_eq (e := α.map p) (e' := εa.map (toAnimated k))
      hi' hj' hc hα
  obtain ⟨hflat, hsm⟩ :=
    (isSmooth_toAnimated_morphismEdge_iff (X := R) (Y := semifreeTotal E) E.incl).1 hsE
  have hn := (isSmooth_toAnimated_morphismEdge_iff (X := semifreeTotal F) (Y := semifreePushout F E)
    (E.push F.incl).incl).2
      (E.isFlatMap_and_smooth_push F.incl R.2 (semifreeTotal F).2 hflat hsm)
  -- the fibre product
  obtain ⟨w, hw, hwb, -⟩ := exists_isStronglyInitial_pullback_restrictSlice F E
  obtain ⟨z, f, -, hz, hf, -, hfz, -, hfi, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback_of_classes
    hT hp hx hh hg (leftFibrations_restrictSlice_incl F) (leftFibrations_restrictSlice_incl E)
    hq hy (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _)
    εb εa (restrictSlice_identity _) (restrictSlice_identity _) ix.hom ic'.hom
    ia'.hom (edgeClass β) hεb (edgeClass α) hεa hw
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity (morphismEdge
    (homOfMap (X := semifreeTotal F) (Y := semifreePushout F E) (E.push F.incl).incl))
  let e₁ := (η.map f).ofEq rfl (hfz.trans (congrArg (f.app _) hwb)).symm
  have he₁ : animatedAlgebras.IsSmooth (((e₁.map h).map p).edge) :=
    (congrArg animatedAlgebras.IsSmooth (((congrArg (fun m : CoherentNerve.underSlice (semifreeTotal F) ⟶
      animatedAlgebras k => m.app _ η.edge) (hf.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (restrictSlice_forget _))))).trans
          (congrArg ((toAnimated k).app _) hη)))).mpr hn
  obtain ⟨e⟩ := hq.nonempty_edge ((pullback.fst h g).app _ z)
  obtain ⟨e₀⟩ := hq.nonempty_edge (f.app _ (altSlice.coconeVertexOf
    (p := (SSet.const (vertexOf (semifreeTotal F)) : (Δ[0] : SSet.{u + 1}) ⟶ _))
    (SSet.const _) _ (SSet.comp_const _ _) (SSet.comp_const _ _)))
  obtain ⟨t⟩ := hq.nonempty_compStruct e₀ e₁ e
  have he₀ : animatedAlgebras.IsSmooth (((e₀.map h).map p).edge) :=
    animatedAlgebras.isSmooth_of_isInvertibleEdge _
      (((hq.isInvertibleEdge hfi e₀).map h).map p)
  have he : animatedAlgebras.IsSmooth (((e.map h).map p).edge) :=
    animatedAlgebras.IsSmooth.comp (e₀₁ := (e₀.map h).map p) (e₁₂ := (e₁.map h).map p)
      (e₀₂ := (e.map h).map p) ((t.map h).map p) he₀ he₁
  exact ⟨altSlice (SSet.const c : Δ[0] ⟶ X), h, sliceIdentity c, z, e, hh, hq,
    SSet.yonedaEquiv_const c, hz, he⟩

/-- **A point that receives a smooth map from a smooth point is smooth.** -/
theorem Prestack.IsSmoothPoint.of_isSmooth_edge {Y : Prestack k}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {y y' : Y.points _⦋0⦌}
    (hy : Prestack.IsSmoothPoint Y y) (e : SSet.Edge y y')
    (he : animatedAlgebras.IsSmooth (Y.proj.app _ e.edge)) : Prestack.IsSmoothPoint Y y' := by
  have := animatedAlgebras.quasicategory k
  have hY : leftFibrations Y.proj := Y.property
  have := hY.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hτY : leftFibrations (τ ≫ Y.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hτ hY
  have := hτ.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y.points)) :=
    quasicategory_of_innerFibration τ
  obtain ⟨x, hx, hxe⟩ := exists_slicePointEdge_eq e
  let g := altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const y : Δ[0] ⟶ Y.points))
  have hid := HomInitial.isStronglyInitial_identity y
  have hxid := HomInitial.isStronglyInitial_identity x
  obtain ⟨a⟩ := hid.nonempty_edge x
  have ha : animatedAlgebras.IsSmooth (Y.proj.app _ (τ.app _ a.edge)) :=
    Prestack.isSmooth_of_homMk_eq
      (f := (a.map τ).ofEq (SSet.yonedaEquiv_const y) rfl) (g := slicePointEdge x)
      (DerivedGeometry.homMk_slicePointEdge a _ rfl).symm
      ((congrArg (fun s => animatedAlgebras.IsSmooth (Y.proj.app _ s)) hxe).mpr he)
  have hg := isAffineMorphismWith_of_isSmooth hT hτY (altSlice.leftFibrations_forget _) hid hxid
    (a.ofEq rfl (SSet.yonedaEquiv_const x).symm) ha
  exact IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hY
    (IsAffineMorphismWith.comp isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hY hτY
      (show τ ≫ Y.proj = τ ≫ Y.proj from rfl) hg hy)
    (MorphismProperty.comp_mem leftHornInclusions.rlp g τ (altSlice.leftFibrations_forget _) hτ)
    (altSlice.leftFibrations_forget _) hxid (HomInitial.isStronglyInitial_identity y')
    ((SSet.yonedaEquiv_const y').trans
      (hx.symm.trans (congrArg (τ.app _) (SSet.yonedaEquiv_const x).symm)))

end DerivedGeometry

end
