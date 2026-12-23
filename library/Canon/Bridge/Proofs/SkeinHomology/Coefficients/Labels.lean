/-
Cocones on systems of discs labelled by linear presheaves, from their values on representables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LabelChange
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingCocone
import Canon.Bridge.Proofs.SkeinHomology.FreeProducts
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Labels in linear presheaves

Let `A` be a small linear braided category with a balance, and let its category of linear
presheaves carry a monoidal structure, cocontinuous and linear in each variable, for which the
Yoneda functor is braided and commutes with twists.  Values on a system of discs with labels in
`A`, linear in each variable, with operations satisfying the laws, extend to a cocone with labels
in linear presheaves, and compatible isomorphisms extend uniquely to morphisms of cocones.

## Main results

* `FactorizationHomology.Bridge.exists_cocone_leftModule`: the extension.
* `FactorizationHomology.Bridge.existsUnique_hom_leftModule`: the extension of morphisms, to be
  used with `LabelComparison.postcomp` and `LabelComparison.pullback` along maps of systems.
-/

universe w uY

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon DiscConfiguration
open FactorizationHomology.Bridge.DiscSystem

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiscSystem

section Compatibility

universe uZ uA vA uB vB uE vE uF vF

variable {A : Type uA} [Category.{vA} A] [MonoidalCategory A] {B : Type uB} [Category.{vB} B]
  [MonoidalCategory B] {E : Type uE} [Category.{vE} E] {F : A ⥤ B} [F.OplaxMonoidal]
  {T : DiscSystem.{uZ}} {V : Value T A E} {V' : Value T B E} {O : Ops V} {O' : Ops V'}

/-- Comparisons along functors of labels followed by a functor. -/
def LabelComparison.postcomp {E' : Type uF} [Category.{vF} E'] (κ : LabelComparison O O' F)
    (Φ : E ⥤ E') : LabelComparison (O.postcomp Φ) (O'.postcomp Φ) F where
  app r := Functor.isoWhiskerRight (κ.app r) ((Functor.whiskeringRight _ _ _).obj Φ)
  relabel_comm τ e X :=
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (κ.relabel_comm τ e X))).trans (Φ.map_comp _ _)
  fuse_comm e X :=
    ((_ ≫= (Φ.map_comp _ _).symm).trans ((Φ.map_comp _ _).symm.trans
      (congrArg Φ.map (κ.fuse_comm e X)))).trans (Φ.map_comp _ _)
  unit_comm e X :=
    ((_ ≫= (Φ.map_comp _ _).symm).trans ((Φ.map_comp _ _).symm.trans
      (congrArg Φ.map (κ.unit_comm e X)))).trans (Φ.map_comp _ _)

omit [MonoidalCategory A] [MonoidalCategory B] [F.OplaxMonoidal] in
theorem eqToHom_app_app {r : ℕ} {G G' : FundamentalGroupoid (T.Y r) ⥤ (Fin r → A) ⥤ E}
    (η : G ⟶ G') {a b : FundamentalGroupoid (T.Y r)} (h : a = b) (X : Fin r → A) :
    eqToHom (by rw [h]) ≫ (η.app b).app X =
      (η.app a).app X ≫ eqToHom (by rw [h] : (G'.obj a).obj X = (G'.obj b).obj X) := by
  subst h
  simp

/-- Comparisons along functors of labels pulled back along a map of systems. -/
def LabelComparison.pullback {S : DiscSystem.{uY}} (κ : LabelComparison O O' F) (φ : Map S T) :
    LabelComparison (O.pullback φ) (O'.pullback φ) F where
  app r := Functor.isoWhiskerLeft _ (κ.app r)
  relabel_comm {r} τ e X := by
    have h := κ.relabel_comm τ (φ.toMap r e) X
    simp [Ops.relabelAt, Ops.pullback, Map.preIso, eqToHom_map, eqToHom_app] at h ⊢
    refine (Category.assoc _ _ _).trans ((_ ≫= h).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans
      (eqToHom_app_app (κ.app r).hom (Functor.congr_obj (φ.preFunctor_comp _) ⟨e⟩)
        (X ∘ τ) =≫ _)).trans (Category.assoc _ _ _)
  fuse_comm {r} e X := by
    have h := κ.fuse_comm (φ.toMap (r + 1) e) X
    simp [Ops.fuseAt, Ops.pullback, Map.preIso, eqToHom_map, eqToHom_app] at h ⊢
    refine (Category.assoc _ _ _).trans ((_ ≫= h).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans
      (eqToHom_app_app (κ.app (r + 2)).hom (Functor.congr_obj (φ.preFunctor_comp _) ⟨e⟩)
        X =≫ _)).trans (Category.assoc _ _ _)
  unit_comm {r} e X := by
    have h := κ.unit_comm (φ.toMap (r + 1) e) X
    simp [Ops.unitAt, Ops.pullback, Map.preIso, eqToHom_map, eqToHom_app] at h ⊢
    refine (Category.assoc _ _ _).trans ((_ ≫= h).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans
      (eqToHom_app_app (κ.app r).hom (Functor.congr_obj (φ.preFunctor_comp _) ⟨e⟩)
        X =≫ _)).trans (Category.assoc _ _ _)

end Compatibility

end DiscSystem

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

variable (k A) in
/-- The category of linear presheaves, as the labels. -/
abbrev LabelModule : Type (w + 1) := (leftModulePr k A).carrier

variable (k A) in
/-- The representable labels. -/
abbrev labelYoneda : A ⥤ LabelModule k A := Linear.yonedaModule k A

section Tested

variable (k A) in
/-- The functors of `r` labels, cocontinuous and linear in each. -/
def labelFunctors (r : ℕ) (E : Pr.{w, w, w+1} k) :
    ObjectProperty ((Fin r → LabelModule k A) ⥤ E.carrier) :=
  IsTested (freeTests k fun _ : Fin r => A)

variable (k A) in
/-- The values at representable labels. -/
abbrev labelRestrict (r : ℕ) (E : Pr.{w, w, w+1} k) :
    (labelFunctors k A r E).FullSubcategory ⥤ (Fin r → A) ⥤ E.carrier :=
  (labelFunctors k A r E).ι ⋙
    (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r)

variable {r : ℕ} {E : Pr.{w, w, w+1} k}

theorem eq_of_whiskerLeft_eq {G G' : (Fin r → LabelModule k A) ⥤ E.carrier}
    (hG : labelFunctors k A r E G) (hG' : labelFunctors k A r E G') {η η' : G ⟶ G'}
    (h : ∀ X, η.app ((piMap (labelYoneda k A) r).obj X) =
      η'.app ((piMap (labelYoneda k A) r).obj X)) : η = η' :=
  (bijective_whiskerLeft_pi_yonedaModule hG hG').1 (NatTrans.ext (funext h))

instance : (labelRestrict k A r E).Faithful where
  map_injective {G G' _ _} h := ObjectProperty.hom_ext _
    ((bijective_whiskerLeft_pi_yonedaModule G.property G'.property).1 h)

instance : (labelRestrict k A r E).Full where
  map_surjective {G G'} f :=
    let ⟨η, hη⟩ := (bijective_whiskerLeft_pi_yonedaModule G.property G'.property).2 f
    ⟨ObjectProperty.homMk η, hη⟩

/-- Isomorphisms of diagrams of tested functors from those at representable labels. -/
def labelIso {X : Type*} [Category X] {W W' : X ⥤ (Fin r → LabelModule k A) ⥤ E.carrier}
    (hW : ∀ x, labelFunctors k A r E (W.obj x)) (hW' : ∀ x, labelFunctors k A r E (W'.obj x))
    (e : W ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r) ≅
      W' ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r)) : W ≅ W' :=
  Functor.isoWhiskerRight
    (((Functor.FullyFaithful.ofFullyFaithful (labelRestrict k A r E)).whiskeringRight X).preimageIso
      (X := ObjectProperty.lift _ W hW) (Y := ObjectProperty.lift _ W' hW') e)
    (labelFunctors k A r E).ι

theorem labelIso_app {X : Type*} [Category X] {W W' : X ⥤ (Fin r → LabelModule k A) ⥤ E.carrier}
    (hW : ∀ x, labelFunctors k A r E (W.obj x)) (hW' : ∀ x, labelFunctors k A r E (W'.obj x))
    (e : W ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r) ≅
      W' ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r))
    (x : X) (Z : Fin r → A) :
    ((labelIso hW hW' e).hom.app x).app ((piMap (labelYoneda k A) r).obj Z) =
      (e.hom.app x).app Z :=
  congrArg (fun η => (η.app x).app Z)
  (((Functor.FullyFaithful.ofFullyFaithful (labelRestrict k A r E)).whiskeringRight X).map_preimage
      (X := ObjectProperty.lift _ W hW) (Y := ObjectProperty.lift _ W' hW') e.hom)

theorem labelFunctors.isCocontinuousLinear_update {G : (Fin r → LabelModule k A) ⥤ E.carrier}
    (hG : labelFunctors k A r E G) (X : Fin r → LabelModule k A) (i : Fin r) :
    Canon.IsCocontinuousLinear k (DiscTuple.update X i ⋙ G) :=
  let ⟨h₁, h₂, h₃⟩ := (isTested_multi_iff.1 hG) i X
  isCocontinuousLinear_of_iso (Functor.isoWhiskerRight (updateSingleIso X i).symm G) ⟨h₁, h₂, h₃⟩

variable (k A E) in
theorem exists_value {S : DiscSystem.{uY}} (v : DiscSystem.Value S A E.carrier)
    (hv : ∀ r e, ((v r).obj e).IsSlotwiseLinear k) :
    ∃ V : DiscSystem.Value S (LabelModule k A) E.carrier,
      (∀ r e, labelFunctors k A r E ((V r).obj e)) ∧
        Nonempty (∀ r, v r ≅
          V r ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r)) := by
  have h : ∀ r e, (labelRestrict k A r E).essImage ((v r).obj e) := fun r e =>
    let ⟨G, hG, ⟨i⟩⟩ := exists_factor_pi_yonedaModule (hv r e)
    ⟨⟨G, hG⟩, ⟨i⟩⟩
  refine ⟨fun r => Functor.essImage.liftFunctor (v r) (labelRestrict k A r E) (h r) ⋙
    (labelFunctors k A r E).ι, fun r e => ObjectProperty.FullSubcategory.property _,
    ⟨fun r => (Functor.essImage.liftFunctorCompIso (v r) (labelRestrict k A r E) (h r)).symm⟩⟩

end Tested

section Ops

variable [MonoidalCategory A] [MonoidalCategory (LabelModule k A)] [(labelYoneda k A).Monoidal]
  (hleft : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorLeft X))
  (hright : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorRight X))
  {E : Pr.{w, w, w+1} k} {r : ℕ}

omit [MonoidalCategory A] [MonoidalCategory (LabelModule k A)] [(labelYoneda k A).Monoidal] in
theorem labelFunctors.relabel {G : (Fin r → LabelModule k A) ⥤ E.carrier}
    (hG : labelFunctors k A r E G) (τ : Equiv.Perm (Fin r)) :
    labelFunctors k A r E (DiscTuple.relabel (LabelModule k A) τ ⋙ G) := by
  refine isTested_multi_iff.2 (IsCocontinuousMultilinear.comp k τ.symm _ _ (fun i x => ?_)
    (fun i x j h => ?_) (isTested_multi_iff.1 hG))
  · have e : single x i ⋙ DiscTuple.relabel (LabelModule k A) τ ⋙ Pi.eval _ (τ.symm i) =
        single x i ⋙ Pi.eval _ (τ (τ.symm i)) := rfl
    rw [e, Equiv.apply_symm_apply, single_comp_eval_self]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · exact single_comp_eval_of_ne x (fun h' => h (by rw [h']; simp))

omit [MonoidalCategory A] [(labelYoneda k A).Monoidal] in
include hleft hright in
theorem labelFunctors.merge {G : (Fin (r + 1) → LabelModule k A) ⥤ E.carrier}
    (hG : labelFunctors k A (r + 1) E G) :
    labelFunctors k A (r + 2) E (DiscTuple.merge (LabelModule k A) r ⋙ G) := by
  have h0 : ∀ (x : Fin (r + 2) → LabelModule k A) (i : Fin (r + 2)),
      single x i ⋙ DiscTuple.merge (LabelModule k A) r ⋙ Pi.eval _ 0 =
        ((single x i ⋙ Pi.eval _ 0).prod' (single x i ⋙ Pi.eval _ (Fin.succ 0))) ⋙
          MonoidalCategory.tensor (LabelModule k A) := fun _ _ => rfl
  have hs : ∀ (x : Fin (r + 2) → LabelModule k A) (i : Fin (r + 2)) (j : Fin r),
      single x i ⋙ DiscTuple.merge (LabelModule k A) r ⋙ Pi.eval _ j.succ =
        single x i ⋙ Pi.eval _ j.succ.succ := fun _ _ _ => rfl
  refine isTested_multi_iff.2 (IsCocontinuousMultilinear.comp k (Fin.cases 0 id) _ _
    (fun i x => ?_) (fun i x j h => ?_) (isTested_multi_iff.1 hG))
  · induction i using Fin.cases with
    | zero =>
      rw [Fin.cases_zero, h0, single_comp_eval_self,
        single_comp_eval_of_ne x (Fin.succ_ne_zero _).symm]
      obtain ⟨h₁, h₂, h₃⟩ := isCocontinuousLinear_of_iso (k := k)
        (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun f => (Category.comp_id _).trans (Eq.trans (tensorHom_id f _).symm
            (Category.id_comp _).symm)) :
          tensorRight (x (Fin.succ 0)) ≅
            ((𝟭 (LabelModule k A)).prod' ((Functor.const _).obj (x (Fin.succ 0)))) ⋙
              MonoidalCategory.tensor (LabelModule k A)) (hright _)
      exact ⟨h₁, h₂, h₃⟩
    | succ i =>
      rw [Fin.cases_succ]
      induction i using Fin.cases with
      | zero =>
        rw [id, h0, single_comp_eval_self, single_comp_eval_of_ne x (Fin.succ_ne_zero _)]
        obtain ⟨h₁, h₂, h₃⟩ := isCocontinuousLinear_of_iso (k := k)
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun f => (Category.comp_id _).trans (Eq.trans (id_tensorHom _ f).symm
              (Category.id_comp _).symm)) :
            tensorLeft (x 0) ≅
              (((Functor.const _).obj (x 0)).prod' (𝟭 (LabelModule k A))) ⋙
                MonoidalCategory.tensor (LabelModule k A)) (hleft _)
        exact ⟨h₁, h₂, h₃⟩
      | succ i =>
        rw [id, hs, single_comp_eval_self]
        exact ⟨inferInstance, inferInstance, inferInstance⟩
  · induction j using Fin.cases with
    | zero =>
      rw [h0, single_comp_eval_of_ne x (fun h' => h (by subst h'; rfl)),
        single_comp_eval_of_ne x (fun h' => h (by subst h'; rfl))]
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp; rfl
    | succ j =>
      rw [hs, single_comp_eval_of_ne x (fun h' => h (by subst h'; rfl))]
      rfl

omit [MonoidalCategory A] [(labelYoneda k A).Monoidal] in
theorem labelFunctors.addUnit {G : (Fin (r + 1) → LabelModule k A) ⥤ E.carrier}
    (hG : labelFunctors k A (r + 1) E G) :
    labelFunctors k A r E (DiscTuple.addUnit (LabelModule k A) r ⋙ G) := by
  refine isTested_multi_iff.2 (IsCocontinuousMultilinear.comp k Fin.succ _ _
    (fun i x => ?_) (fun i x j h => ?_) (isTested_multi_iff.1 hG))
  · have e : single x i ⋙ DiscTuple.addUnit (LabelModule k A) r ⋙ Pi.eval _ i.succ =
        single x i ⋙ Pi.eval _ i := rfl
    rw [e, single_comp_eval_self]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · induction j using Fin.cases with
    | zero => exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp; rfl
    | succ j => exact single_comp_eval_of_ne x fun h' => h (by rw [h'])

variable (k A r) in
/-- The comparison of the two mergings. -/
def mergeYonedaIso : piMap (labelYoneda k A) (r + 2) ⋙ DiscTuple.merge (LabelModule k A) r ≅
    DiscTuple.merge A r ⋙ piMap (labelYoneda k A) (r + 1) :=
  Iso.symm <| NatIso.ofComponents
    (fun _ => Pi.isoMk <| Fin.cases ((Functor.Monoidal.μIso (labelYoneda k A) _ _).symm)
      fun _ => Iso.refl _)
    fun {_ _} f => funext <| Fin.cases
      (Functor.OplaxMonoidal.δ_natural (labelYoneda k A) (f 0) (f 1)).symm
      fun m => LabelComparison.comp_id_comm ((labelYoneda k A).map (f m.succ.succ))

variable (k A r) in
/-- The comparison of the two ways of adding the unit. -/
def addUnitYonedaIso : piMap (labelYoneda k A) r ⋙ DiscTuple.addUnit (LabelModule k A) r ≅
    DiscTuple.addUnit A r ⋙ piMap (labelYoneda k A) (r + 1) :=
  Iso.symm <| NatIso.ofComponents
    (fun _ => Pi.isoMk <| Fin.cases (Functor.Monoidal.εIso (labelYoneda k A)).symm
      fun _ => Iso.refl _)
    fun {_ _} f => funext <| Fin.cases
      ((congrArg (· ≫ _) ((labelYoneda k A).map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
      fun m => LabelComparison.comp_id_comm ((labelYoneda k A).map (f m))

theorem mergeYonedaIso_inv_app (X : Fin (r + 2) → A) :
    (mergeYonedaIso k A r).inv.app X =
      TupleHom.merge (F := labelYoneda k A) (X := X) (𝟙 ((piMap (labelYoneda k A) _).obj X)) := by
  funext m
  induction m using Fin.cases with
  | zero =>
    change _ = Functor.OplaxMonoidal.δ (labelYoneda k A) _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, Category.comp_id]
    rfl
  | succ m => rfl

theorem addUnitYonedaIso_inv_app (X : Fin r → A) :
    (addUnitYonedaIso k A r).inv.app X =
      TupleHom.addUnit (F := labelYoneda k A) (X := X) (𝟙 ((piMap (labelYoneda k A) _).obj X)) := by
  funext m
  induction m using Fin.cases with
  | zero => rfl
  | succ m => rfl

variable {S : DiscSystem.{uY}} {v : DiscSystem.Value S A E.carrier}
  {V : DiscSystem.Value S (LabelModule k A) E.carrier}
  (hV : ∀ r e, labelFunctors k A r E ((V r).obj e))
  (a : ∀ r, v r ≅ V r ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (piMap (labelYoneda k A) r))
  (O : DiscSystem.Ops v)

/-- The operations on labels in linear presheaves. -/
def labelOps : DiscSystem.Ops V where
  relabel {r} τ := labelIso (fun _ => (hV r _).relabel τ) (hV r) <|
    (Functor.isoWhiskerLeft (S.preFunctor (DiscConfiguration.relabel τ))
        (Functor.isoWhiskerRight (a r).symm
          ((Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel A τ)))) ≪≫
      O.relabel τ ≪≫ a r
  fuse r := labelIso (fun _ => hV (r + 2) _) (fun x => (hV (r + 1) x).merge hleft hright) <|
    Functor.isoWhiskerLeft (S.preFunctor (pair r)) (a (r + 2)).symm ≪≫ O.fuse r ≪≫
      Functor.isoWhiskerRight (a (r + 1)) _ ≪≫
        Functor.isoWhiskerLeft (V (r + 1))
          ((Functor.whiskeringLeft _ _ E.carrier).mapIso (mergeYonedaIso k A r).symm)
  unit r := labelIso (fun _ => hV r _) (fun x => (hV (r + 1) x).addUnit) <|
    Functor.isoWhiskerLeft (S.preFunctor (drop r)) (a r).symm ≪≫ O.unit r ≪≫
      Functor.isoWhiskerRight (a (r + 1)) _ ≪≫
        Functor.isoWhiskerLeft (V (r + 1))
          ((Functor.whiskeringLeft _ _ E.carrier).mapIso (addUnitYonedaIso k A r).symm)

/-- The values on linear presheaves compare with those on `A`. -/
def labelComparison : LabelComparison O (labelOps hleft hright hV a O) (labelYoneda k A) where
  app := a
  relabel_comm {r} τ e X := by
    refine Eq.trans ?_ (congrArg
      (((a r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩).app (X ∘ τ) ≫ ·)
      (labelIso_app (W := S.preFunctor (DiscConfiguration.relabel τ) ⋙ V r ⋙
          (Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.relabel (LabelModule k A) τ))
        (fun x => (hV r _).relabel τ) (hV r) _ ⟨e⟩ X).symm)
    simp [DiscSystem.Ops.relabelAt]
    exact (Iso.hom_inv_id_app_app_assoc (a r) _ _ _).symm
  fuse_comm {r} e X := by
    refine Eq.trans ?_ (congrArg (((a (r + 2)).hom.app ⟨S.pre (pair r) e⟩).app X ≫ ·)
      (labelIso_app (W := S.preFunctor (pair r) ⋙ V (r + 2)) (W' := V (r + 1) ⋙
          (Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.merge (LabelModule k A) r))
        (fun _ => hV (r + 2) _) (fun x => (hV (r + 1) x).merge hleft hright) _ ⟨e⟩ X).symm)
    simp [DiscSystem.Ops.fuseAt, mergeYonedaIso_inv_app]
    exact (Iso.hom_inv_id_app_app_assoc (a (r + 2)) _ _ _).symm
  unit_comm {r} e X := by
    refine Eq.trans ?_ (congrArg (((a r).hom.app ⟨S.pre (drop r) e⟩).app X ≫ ·)
      (labelIso_app (W := S.preFunctor (drop r) ⋙ V r) (W' := V (r + 1) ⋙
          (Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.addUnit (LabelModule k A) r))
        (fun _ => hV r _) (fun x => (hV (r + 1) x).addUnit) _ ⟨e⟩ X).symm)
    simp [DiscSystem.Ops.unitAt, addUnitYonedaIso_inv_app]
    exact (Iso.hom_inv_id_app_app_assoc (a r) _ _ _).symm

end Ops

section Cocone

variable [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
  [BalancedBraided (LabelModule k A)]
  [(labelYoneda k A).Braided]
  (hleft : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorLeft X))
  (hright : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorRight X))
  (htw : ∀ a, (BalancedBraided.twist ((labelYoneda k A).obj a)).hom =
    (labelYoneda k A).map (BalancedBraided.twist a).hom)
  {E : Pr.{w, w, w+1} k} {S : DiscSystem.{uY}}

include hleft hright htw in
/-- **Lawful values on labels in `A` extend to cocones on labels in linear presheaves.** -/
theorem exists_cocone_leftModule {v : DiscSystem.Value S A E.carrier} (O : DiscSystem.Ops v)
    (hO : O.Laws) (hv : ∀ r e, ((v r).obj e).IsSlotwiseLinear k) :
    ∃ σ : DiscSystem.Cocone S (LabelModule k A) E.carrier k,
      (∀ r e, labelFunctors k A r E ((σ.value r).obj e)) ∧
        Nonempty (LabelComparison O σ.ops (labelYoneda k A)) := by
  obtain ⟨V, hV, ⟨a⟩⟩ := exists_value k A E v hv
  let κ := labelComparison hleft hright hV a O
  refine ⟨⟨V, labelOps hleft hright hV a O,
    fun e X i => ((hV _ _).isCocontinuousLinear_update X i).preservesColimits,
    fun e X i => ((hV _ _).isCocontinuousLinear_update X i).additive,
    fun e X i => ((hV _ _).isCocontinuousLinear_update X i).linear,
    κ.laws_of_dense htw (fun x σ φ hφ => eq_of_whiskerLeft_eq ((hV _ _).relabel σ)
      ((hV _ _).relabel σ) hφ) hO⟩, hV, ⟨κ⟩⟩

omit [BalancedBraided A] in
include hleft hright in
/-- **Compatible isomorphisms of values on labels in `A` extend uniquely to morphisms of
cocones.** -/
theorem existsUnique_hom_leftModule {σ σ' : DiscSystem.Cocone S (LabelModule k A) E.carrier k}
    (hσ : ∀ r e, labelFunctors k A r E ((σ.value r).obj e))
    (hσ' : ∀ r e, labelFunctors k A r E ((σ'.value r).obj e))
    {v v' : DiscSystem.Value S A E.carrier} {O : DiscSystem.Ops v} {O' : DiscSystem.Ops v'}
    (κ : LabelComparison O σ.ops (labelYoneda k A))
    (κ' : LabelComparison O' σ'.ops (labelYoneda k A)) (φ : ∀ r, v r ≅ v' r)
    (hrelabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A),
      (O.relabelAt τ e X).hom ≫ ((φ r).hom.app ⟨e⟩).app X =
        ((φ r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩).app (X ∘ τ) ≫
          (O'.relabelAt τ e X).hom)
    (hfuse : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A),
      (O.fuseAt e X).hom ≫ ((φ (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) =
        ((φ (r + 2)).hom.app ⟨S.pre (pair r) e⟩).app X ≫ (O'.fuseAt e X).hom)
    (hunit : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A),
      (O.unitAt e X).hom ≫ ((φ (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
        ((φ r).hom.app ⟨S.pre (drop r) e⟩).app X ≫ (O'.unitAt e X).hom) :
    ∃! f : σ ⟶ σ', ∀ r e X, ((κ.app r).hom.app e).app X ≫
        ((f.iso r).hom.app e).app ((piMap (labelYoneda k A) r).obj X) =
      ((φ r).hom.app e).app X ≫ ((κ'.app r).hom.app e).app X := by
  let f (r : ℕ) : σ.value r ≅ σ'.value r :=
    labelIso (hσ r) (hσ' r) ((κ.app r).symm ≪≫ φ r ≪≫ κ'.app r)
  have hf : ∀ r e X, ((κ.app r).hom.app e).app X ≫
      ((f r).hom.app e).app ((piMap (labelYoneda k A) r).obj X) =
      ((φ r).hom.app e).app X ≫ ((κ'.app r).hom.app e).app X := fun r e X => by
    rw [labelIso_app]
    simp
  have hr : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), (σ.ops.relabel τ).hom ≫ (f r).hom =
      Functor.whiskerLeft (S.preFunctor (DiscConfiguration.relabel τ))
        (Functor.whiskerRight (f r).hom
          ((Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.relabel (LabelModule k A) τ))) ≫
        (σ'.ops.relabel τ).hom := fun {r} τ => by
    ext1
    funext ⟨e⟩
    refine eq_of_whiskerLeft_eq ((hσ r _).relabel τ) (hσ' r _) fun X => ?_
    apply (cancel_epi (((κ.app r).hom.app ⟨S.pre (DiscConfiguration.relabel τ) e⟩).app (X ∘ τ))).1
    let Z := (piMap (labelYoneda k A) r).obj X
    let e' := FundamentalGroupoid.mk (S.pre (DiscConfiguration.relabel τ) e)
    change ((κ.app r).hom.app e').app (X ∘ τ) ≫ (σ.ops.relabelAt τ e Z).hom ≫
        ((f r).hom.app ⟨e⟩).app Z =
      ((κ.app r).hom.app e').app (X ∘ τ) ≫ ((f r).hom.app e').app (Z ∘ τ) ≫
        (σ'.ops.relabelAt τ e Z).hom
    refine ((Category.assoc _ _ _).symm.trans ((reassoc_of% (κ.relabel_comm τ e X)) _).symm).trans
      ?_
    refine (_ ≫= hf r ⟨e⟩ X).trans ?_
    refine ((reassoc_of% (hrelabel τ e X)) _).trans ?_
    refine (_ ≫= κ'.relabel_comm τ e X).trans ?_
    exact ((reassoc_of% (hf r e' (X ∘ τ))) _).symm
  have hp : ∀ r, (σ.ops.fuse r).hom ≫ Functor.whiskerRight (f (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.merge (LabelModule k A) r)) =
      Functor.whiskerLeft (S.preFunctor (pair r)) (f (r + 2)).hom ≫ (σ'.ops.fuse r).hom :=
    fun r => by
    ext1
    funext ⟨e⟩
    refine eq_of_whiskerLeft_eq (hσ (r + 2) _) ((hσ' (r + 1) _).merge hleft hright) fun X => ?_
    let e' := FundamentalGroupoid.mk (S.pre (pair r) e)
    apply (cancel_epi (((κ.app (r + 2)).hom.app e').app X)).1
    let Z := (piMap (labelYoneda k A) (r + 2)).obj X
    change ((κ.app (r + 2)).hom.app e').app X ≫ (σ.ops.fuseAt e Z).hom ≫
        ((f (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge (LabelModule k A) r).obj Z) =
      ((κ.app (r + 2)).hom.app e').app X ≫ ((f (r + 2)).hom.app e').app Z ≫
        (σ'.ops.fuseAt e Z).hom
    refine ((reassoc_of% (κ.fuse_comm e X)) _).symm.trans ?_
    refine (_ ≫= _ ≫= ((f (r + 1)).hom.app ⟨e⟩).naturality _).trans ?_
    refine (_ ≫= (reassoc_of% (hf (r + 1) ⟨e⟩ _)) _).trans ?_
    refine ((reassoc_of% (hfuse e X)) _).trans ?_
    refine (_ ≫= κ'.fuse_comm e X).trans ?_
    exact ((reassoc_of% (hf (r + 2) e' X)) _).symm
  have hu : ∀ r, (σ.ops.unit r).hom ≫ Functor.whiskerRight (f (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E.carrier).obj (DiscTuple.addUnit (LabelModule k A) r)) =
      Functor.whiskerLeft (S.preFunctor (drop r)) (f r).hom ≫ (σ'.ops.unit r).hom :=
    fun r => by
    ext1
    funext ⟨e⟩
    refine eq_of_whiskerLeft_eq (hσ r _) (hσ' (r + 1) _).addUnit fun X => ?_
    let e' := FundamentalGroupoid.mk (S.pre (drop r) e)
    apply (cancel_epi (((κ.app r).hom.app e').app X)).1
    let Z := (piMap (labelYoneda k A) r).obj X
    change ((κ.app r).hom.app e').app X ≫ (σ.ops.unitAt e Z).hom ≫
        ((f (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.addUnit (LabelModule k A) r).obj Z) =
      ((κ.app r).hom.app e').app X ≫ ((f r).hom.app e').app Z ≫ (σ'.ops.unitAt e Z).hom
    refine ((reassoc_of% (κ.unit_comm e X)) _).symm.trans ?_
    refine (_ ≫= _ ≫= ((f (r + 1)).hom.app ⟨e⟩).naturality _).trans ?_
    refine (_ ≫= (reassoc_of% (hf (r + 1) ⟨e⟩ _)) _).trans ?_
    refine ((reassoc_of% (hunit e X)) _).trans ?_
    refine (_ ≫= κ'.unit_comm e X).trans ?_
    exact ((reassoc_of% (hf r e' X)) _).symm
  refine ⟨⟨f, hr, hp, hu⟩, hf, fun g hg => DiscSystem.Cocone.Hom.ext (funext fun r => ?_)⟩
  ext1; ext1
  funext e
  refine eq_of_whiskerLeft_eq (hσ r e) (hσ' r e) fun X => ?_
  exact (cancel_epi (((κ.app r).hom.app e).app X)).1 ((hg r e X).trans (hf r e X).symm)

end Cocone

end FactorizationHomology.Bridge
