/-
The extension of data on unions of planes is a left Kan extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Extension
import Canon.Bridge.Proofs.FactorizationHomology.Families.SinglesData
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceColimit

/-!
# The left Kan extension from unions of planes

* `FamPseudo.isUniversal_valueCocone`: at a small surface the value of the extension at the
  one-member family is universal on the unions of planes.
* `FamPseudo.extendsCocone_extension`, `FamPseudo.extendsCocone_taut`: the coherent functors of
  the extension extend the functor on unions of planes and these cocones.
* `FamPseudo.isLeftKanExtendedFromDisk2_extension`: the map of the extension is left Kan extended
  from the unions of planes.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface DiskFunctor DiskFunctor.LinearStructure

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k}

theorem inertHom_surfSingle_eq_id (N : Surface.{w + 1} false) :
    inertHom (surfSingle N) (0 : Fin 1) = 𝟙 (surfSingle N) :=
  hom_ext_slots ((index_inertHom (surfSingle N) 0).trans
    (funext fun i => by obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl))
    fun i j hF hG => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (slot_inertHom (surfSingle N) 0 hF).trans (slot_id hG).symm

theorem mapId_surfaceFunctor_app (V : DiskPseudo.{w} k) (K : DiskSurf.{w})
    (x : (V.value K.1 K.2).carrier) {y : (V.value K.1 K.2).carrier}
    (h : (V.eval K).obj ((V.diag K).obj x) = y) (e) :
    (V.surfaceFunctor.mapId K).hom.app x ≫ eqToHom h = eqToHom e := by
  have h₁ : ∀ {F G : (V.obj (diskSingle K)).total ⥤ (V.obj (diskSingle K)).total} (η : F ≅ G)
      (he : F = G), η = eqToIso he → ∀ p, η.hom.app ((V.diag K).obj x) = eqToHom p := by
    rintro F _ _ rfl rfl p
    rfl
  refine (congrArg (· ≫ _) ((congrArg ((V.eval K).map ·) (h₁ _
    ((congrArg (fun t => PrOp.Fam.Hom.functor ((V.val (diskSingle K) (diskSingle K)).obj ⟨t⟩))
      (singleHom_id K.1)).trans (congrArg PrOp.Fam.Hom.functor (V.val_id (diskSingle K))))
    (eqToIso_trans _ _) (congrArg (fun Φ : (V.obj (diskSingle K)).total ⥤
      (V.obj (diskSingle K)).total => Φ.obj ((V.diag K).obj x))
      ((congrArg (fun t => PrOp.Fam.Hom.functor ((V.val (diskSingle K) (diskSingle K)).obj ⟨t⟩))
        (singleHom_id K.1)).trans
          (congrArg PrOp.Fam.Hom.functor (V.val_id (diskSingle K))))))).trans
    (eqToHom_map _ _))).trans (eqToHom_trans _ _)

theorem isStrictId_surfaceFunctor (V : DiskPseudo.{w} k) : V.surfaceFunctor.IsStrictId := by
  have e : ∀ K : DiskSurf.{w}, (V.surfaceFunctor.map K K).obj ⟨𝟙 K.1⟩ =
      𝟭 (V.surfaceFunctor.obj K) :=
    fun K => congrArg (fun Φ : (V.obj (diskSingle K)).total ⥤ (V.obj (diskSingle K)).total =>
      V.diag K ⋙ Φ ⋙ V.eval K)
      ((congrArg (fun t => PrOp.Fam.Hom.functor ((V.val (diskSingle K) (diskSingle K)).obj ⟨t⟩))
        (singleHom_id K.1)).trans (congrArg PrOp.Fam.Hom.functor (V.val_id (diskSingle K))))
  refine ⟨e, fun K => Iso.ext (NatTrans.ext (funext fun x => ?_))⟩
  exact ((Category.comp_id _).symm.trans (mapId_surfaceFunctor_app V K x rfl
    (congrArg (fun Φ => Φ.obj x) (e K)))).trans (eqToHom_app (e K) x).symm

/-- The coordinate of the cocone of one member is its cocone. -/
def familySingleIso {N : Surface.{w + 1} false} (m : ∀ l, V.Member ((surfSingle N).2 l)) :
    (familyCocone m).postcomp (Pi.eval (fun l => (valueFam m).cat l) (0 : Fin 1)) ≅
      (m (0 : Fin 1)).lift :=
  DiskFunctor.PathCocone.piEval _ _ ≪≫
    eqToIso (congrArg (m (0 : Fin 1)).lift.precomp (inertHom_surfSingle_eq_id N)) ≪≫
      DiskFunctor.PathCocone.precompId _

/-- The values of the data at the one-member family of a union of planes. -/
abbrev tautSingle (K : DiskSurf.{w}) :
    V.toOn.Pick IsLargeSurface.{w + 1, w} (singleFam K.1) fun _ => V.value K.1 K.2 :=
  FamPseudoOn.Pick.taut V.toOn IsLargeSurface.{w + 1, w} (singleDisk K)
    fun _ => not_isLargeSurface_of_isDiskUnion K.2

/-- The triangle at three unions of planes of the functor on them is that of the data. -/
theorem sideTriangle_valueCocone_taut {K K' K'' : DiskSurf.{w}}
    (hG : V.surfaceStructure.IsUniversal (D := asPresentable (V.value K''.1 K''.2))
      (valueCocone (tautSingle K'')))
    {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ K''.1} {h : K.1 ⟶ K''.1}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    sideTriangle (D := K) (D' := K')
        (Pick.ofUniversal (L := V.surfaceStructure) (not_isLargeSurface_of_isDiskUnion K''.2)
          (D := asPresentable (V.value K''.1 K''.2))
          (valueCocone (tautSingle K'')) hG) c =
      sideTriangle (D := K) (D' := K')
        (DiskFunctor.LinearStructure.Pick.taut (L := V.surfaceStructure)
          (Large := IsLargeSurface.{w + 1, w}) K''
          (not_isLargeSurface_of_isDiskUnion K''.2)) c := by
  induction c using Quotient.ind with | _ γ =>
  exact tri_compCell_eq _ _ _ _ _ _ _ _ rfl rfl rfl
    (NatTrans.ext (funext fun x => (taut_cell_app γ x).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
where
  taut_cell_app {K K' K'' : DiskSurf.{w}} {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ K''.1} {h : K.1 ⟶ K''.1}
      (γ : Path h (f ≫ g)) (x : (V.value K.1 K.2).carrier) :
      (((valueCocone (tautSingle K'')).classMove K
            (Path.Homotopic.Quotient.mk γ)) ≪≫
        (valueCocone (tautSingle K'')).cocone.cell f g (f ≫ g) rfl).hom.app x =
      (((V.surfaceFunctor.tautCocone K'').classMove K (Path.Homotopic.Quotient.mk γ)) ≪≫
        (V.surfaceFunctor.tautCocone K'').cocone.cell f g (f ≫ g) rfl).hom.app x :=
    congrArg₂ (· ≫ ·) rfl (congrArg (· ≫ _) (Category.comp_id _))

theorem isUniversal_valueCocone_taut (K : DiskSurf.{w}) :
    V.surfaceStructure.IsUniversal (D := asPresentable (V.value K.1 K.2))
      (valueCocone (tautSingle K)) := by
  let i : valueCocone (tautSingle K) ≅ V.surfaceFunctor.tautCocone K :=
    DiskFunctor.PathCocone.isoMk (fun _ _ => Iso.refl _)
      (fun a f' f w => NatTrans.ext (funext fun x => (Category.id_comp _).trans
        ((Category.comp_id _).trans (congrArg (· ≫ _) (Category.comp_id _))).symm))
      fun D {_ _} γ => NatTrans.ext (funext fun x =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact (isUniversal_tautCocone (L := V.surfaceStructure) K).of_inverse (𝟙 _)
    (inferInstanceAs (𝟭 (V.value K.1 K.2).carrier).IsEquivalence) (𝟙 _)
    ((V.surfaceFunctor.tautCocone K).postcompId ≪≫ i.symm)
    (DiskFunctor.PathCocone.postcompId _ ≪≫ i)

variable (hV : V.HasProjections)

/-- The value of the extension at a one-member family. -/
abbrev singlePick (N : Surface.{w + 1} false) :
    V.toOn.Pick IsLargeSurface.{w + 1, w} (singleFam N) fun _ => extValue V N :=
  extPick hV (singleFam N)

include hV in
/-- At a small surface the value of the extension is universal. -/
theorem isUniversal_valueCocone {N : Surface.{w + 1} false} (hN : Small.{w} N) :
    V.surfaceStructure.IsUniversal (D := asPresentable (extValue V N))
      (valueCocone (singlePick hV N)) := by
  by_cases hd : N.IsDiskUnion false
  · have h := pickIndex_extPick hV (singleDisk ⟨N, hd⟩)
    have key : ∀ i : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w},
        i = FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk ⟨N, hd⟩)
          (fun _ => not_isLargeSurface_of_isDiskUnion hd) →
        ∀ (E : Pr.{w, w, w + 1} k)
          (q : V.toOn.Pick IsLargeSurface.{w + 1, w} (singleFam N) fun _ => E),
          i = ⟨singleFam N, _, q⟩ →
          V.surfaceStructure.IsUniversal (D := asPresentable E) (valueCocone q) := by
      rintro _ rfl E q hq
      obtain ⟨hv, hq'⟩ := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)
      obtain rfl : V.value N hd = E := congrFun hv (0 : Fin 1)
      obtain rfl := eq_of_heq hq'
      exact isUniversal_valueCocone_taut ⟨N, hd⟩
    exact key _ h _ _ rfl
  · let m := fun l => extMember V ((surfSingle N).2 l)
    have hcol : Nonempty (V.famCocone' (singlePick hV N).col ≅ familyCocone m) := by
      have hne : ¬ ∀ i : Fin 1, ((surfSingle N).2 i).IsDiskUnion false := fun h => hd (h 0)
      have e : singlePick hV N = (exists_pick hV m).choose := dif_neg hne
      rw [e]
      exact (exists_pick hV m).choose_spec
    obtain ⟨i⟩ := hcol
    let j : valueCocone (singlePick hV N) ≅ singleRestrict (extMember V N).lift :=
      singleRestrictIso (DiskFunctor.PathCocone.postcompMapIso i _ ≪≫ familySingleIso m)
    exact ((extMember V N).isUniversal).of_inverse (𝟙 _)
      (inferInstanceAs (𝟭 (extValue V N).carrier).IsEquivalence) (𝟙 _)
      (DiskFunctor.PathCocone.postcompId _ ≪≫ j.symm)
      (DiskFunctor.PathCocone.postcompId _ ≪≫ j)

/-- The coherent functors on surfaces of the extension. -/
abbrev extensionSingles : LinearData k (Surface.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) :=
  (extension hV).singlesData

theorem classTri_extension {K K' : DiskSurf.{w}} {N : Surface.{w + 1} false} {f : K.1 ⟶ K'.1}
    {g : K'.1 ⟶ N} {h : K.1 ⟶ N} (c : Path.Homotopic.Quotient h (f ≫ g)) :
    (extensionSingles hV).classTri c =
      FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom)
        (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K)
          fun _ => not_isLargeSurface_of_isDiskUnion K.2)
        (FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K')
          fun _ => not_isLargeSurface_of_isDiskUnion K'.2)
        (FamPseudoOn.pickIndex (extValue V) (extPick hV) (singleFam N)) (singleClass c) := by
  refine ((extension hV).classTri_singlesData c).trans ?_
  refine Eq.trans (b := FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom)
    (FamPseudoOn.pickIndex (extValue V) (extPick hV) (singleFam K.1))
    (FamPseudoOn.pickIndex (extValue V) (extPick hV) (singleFam K'.1))
    (FamPseudoOn.pickIndex (extValue V) (extPick hV) (singleFam N)) (singleClass c)) rfl ?_
  exact congr (pickIndex_extPick hV (singleDisk K)) (pickIndex_extPick hV (singleDisk K'))
    (FamPseudoOn.pickIndex (extValue V) (extPick hV) (singleFam N)) (f := wideSingle f)
    (g := wideSingle g) (h := wideSingle h) (singleClass c) _
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
where
  congr {i i' j j' : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w}} (hi : i = i')
      (hj : j = j') (l : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w}) {f : i.1 ⟶ j.1}
      {g : j.1 ⟶ l.1} {h : i.1 ⟶ l.1} (t : Path.Homotopic.Quotient h (f ≫ g)) {f' : i'.1 ⟶ j'.1}
      {g' : j'.1 ⟶ l.1} {h' : i'.1 ⟶ l.1} (t' : Path.Homotopic.Quotient h' (f' ≫ g'))
      (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (ht : HEq t t') :
      FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom) i j l t =
        FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom) i' j' l t' := by
    subst hi hj
    obtain rfl := eq_of_heq hf
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq ht
    rfl

/-- The coherent functors of the extension extend the cocone of its value at a small surface. -/
theorem extendsCocone_extension {N : Surface.{w + 1} false} (hN : Small.{w} N) :
    (extensionSingles hV).ExtendsCocone (L := V.surfaceStructure)
      (Pick.ofUniversal (L := V.surfaceStructure) (Large := IsLargeSurface.{w + 1, w})
        (not_not.2 hN) (D := asPresentable (extValue V N)) (valueCocone (singlePick hV N))
        (isUniversal_valueCocone hV hN)) :=
  fun {_ _ _ _ _} c => (classTri_extension hV c).trans
    (valuesTri_single (singlePick hV N) (not_not.2 hN) (isUniversal_valueCocone hV hN) c)

/-- The coherent functors of the extension extend the functor on unions of planes. -/
theorem extendsCocone_taut (K'' : DiskSurf.{w}) :
    (extensionSingles hV).ExtendsCocone
      (DiskFunctor.LinearStructure.Pick.taut (L := V.surfaceStructure)
        (Large := IsLargeSurface.{w + 1, w}) K'' (not_isLargeSurface_of_isDiskUnion K''.2)) :=
  by
    intro c
    rename_i K K' f g h
    refine (classTri_extension hV c).trans ?_
    refine Eq.trans ?_ (sideTriangle_valueCocone_taut (isUniversal_valueCocone_taut K'') c)
    refine Eq.trans ?_ (valuesTri_single (tautSingle K'')
      (not_isLargeSurface_of_isDiskUnion K''.2) (isUniversal_valueCocone_taut K'') c)
    exact target (i := FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K)
        fun _ => not_isLargeSurface_of_isDiskUnion K.2)
      (j := FamPseudoOn.tautIndex (V := V.toOn) (D := singleDisk K')
        fun _ => not_isLargeSurface_of_isDiskUnion K'.2)
      (pickIndex_extPick hV (singleDisk K'')) (f := wideSingle f) (g := wideSingle g)
      (h := wideSingle h) (singleClass c) _ HEq.rfl HEq.rfl HEq.rfl
where
  target {i j l l' : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w}} (hl : l = l')
      {f : i.1 ⟶ j.1} {g : j.1 ⟶ l.1} {h : i.1 ⟶ l.1} (t : Path.Homotopic.Quotient h (f ≫ g))
      {g' : j.1 ⟶ l'.1} {h' : i.1 ⟶ l'.1} (t' : Path.Homotopic.Quotient h' (f ≫ g'))
      (hg : HEq g g') (hh : HEq h h') (ht : HEq t t') :
      FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom) i j l t =
        FamPseudoOn.valuesTri (fun {_ _} => isLargeSurface_of_hom) i j l' t' := by
    subst hl
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq ht
    rfl

include hV in
/-- The map of the extension is left Kan extended from the unions of planes. -/
theorem isLeftKanExtendedFromDisk2_extension :
    IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj.{w} k)
      ((extension hV).toMap (𝟙 (Mfld2Op.{w + 1} false).1) (fun _ _ => trivial)
        fun _ => trivial) := by
  intro M hM
  let Λ := extensionSingles hV
  have hι := (extension hV).ι_toMap_eq_singlesData
  refine ⟨subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
      (Mfld2Op.vertex M) ≫ Λ.toUnderlying (Surface.forget.{w + 1} false),
    (Λ.toUnderlying (Surface.forget.{w + 1} false)).app _ (Mfld2Op.vertex M), ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((LinearData.toUnderlying_ι Λ).trans hι.symm))
  · exact (congrArg (fun t => t.app _ (Mfld2Op.vertex M))
      ((LinearData.toUnderlying_ι Λ).trans hι.symm))
  · exact isColimitCocone_toUnderlying_of_extendsCocone
      (fun {_ _} f => Surface.injective_forget_false_map f)
      (fun D => not_isLargeSurface_of_isDiskUnion D.2) Λ (extendsCocone_taut hV)
      (isStrictId_surfaceFunctor V) pt_mem_disks_iff (not_not.2 hM)
      (extendsCocone_extension hV hM) rfl rfl

end FamPseudo

end FactorizationHomology.Bridge

end
