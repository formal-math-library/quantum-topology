/-
Split summands of 2-morphisms out of the identity of a unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethArrows
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitTransfer

/-!
# Summand inclusions out of the identity of a unit

In a semisimple bimodule category `M` over vector spaces the simple functors `s` out of vector
spaces have left inverses `p`, and the projection from `s` after `p` to the identity becomes
invertible after `s`, and it splits. Every non-zero functor out of vector spaces has one of them
as a retract. Along a transfer the same holds for the arrows from the identity of a unit of the part
to any 1-morphism from the unit to itself, so on classes the composite the other way is that of a
retract of the identity.

* `HigherFusion.RegularSplitting.isIso_whiskerLeft_ι`: the projection after the simple functor.
* `HigherFusion.IsExactInclusion`: exact inclusions, on classes.
* `HigherFusion.exists_summand_of_transfer`: along a transfer.
* `HigherFusion.FusEmbedding.exists_summand`: **in the part.**
* `HigherFusion.FusEmbedding.exists_retract_full_faithful`: every non-zero arrow has a retract
  with which tensoring is fully faithful.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple TensorCat
open HigherCat HigherCat.NUpleSimplicialSpace FusionFieldTheory.Dualizable
open BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

namespace RegularSplitting

variable {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}

/-- A summand of the identity is all of it after the simple functor of the summand. -/
theorem isIso_whiskerLeft_ι (R : RegularSplitting M) (k : Fin R.n) :
    IsIso (Bicategory.whiskerLeft (R.s k) (R.ι k)) := by
  classical
  have := isEquivalence_evalAt_unit M
  let ev := ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
    (𝟙_ (FinTensorCat.vect ℂ).carrier)
  have := isEquivalence_evalAt_unit (FinBimodCat.regular (FinTensorCat.vect ℂ))
  let ev₀ := ArrowModule.evalAt (FinBimodCat.regular (FinTensorCat.vect ℂ))
    (M := FinBimodCat.regular (FinTensorCat.vect ℂ)) (𝟙_ (FinTensorCat.vect ℂ).carrier)
  let x := (R.s k).toFunctor.obj (𝟙_ (FinTensorCat.vect ℂ).carrier)
  let val : (𝟙 M ⟶ 𝟙 M) →+ ((𝟙 M : M ⟶ M).toFunctor.obj x ⟶ (𝟙 M : M ⟶ M).toFunctor.obj x) :=
    AddMonoidHom.mk' (fun η => η.1.app x) fun _ _ => rfl
  have h₁ : (R.ι k).1.app x ≫ (R.π k).1.app x = 𝟙 _ :=
    congrArg (fun η => η.1.app x) (R.ι_π k)
  have h₂ : (R.π k).1.app x ≫ (R.ι k).1.app x = 𝟙 _ := by
    have h := (map_sum val (fun j => R.π j ≫ R.ι j) Finset.univ).symm.trans
      (congrArg val R.total)
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ k) h)] at h
    · exact h
    · have : (R.s j).toFunctor.Additive := (R.s j).isRightExactLinear.1
      have hz : IsZero ((R.p j ≫ R.s j).toFunctor.obj x) :=
        (R.s j).toFunctor.map_isZero (isZero_obj_of_isEquivalence ev₀ (R.offDiag k j (Ne.symm hj)))
      exact (congrArg (· ≫ (R.ι j).1.app x) (hz.eq_of_tgt ((R.π j).1.app x) 0)).trans zero_comp
  have : IsIso (ev.map (Bicategory.whiskerLeft (R.s k) (R.ι k))) :=
    ⟨(R.π k).1.app x, h₁, h₂⟩
  exact isIso_of_reflects_iso _ ev

end RegularSplitting

universe w v u

/-- Along a transfer from a semisimple bimodule category over vector spaces, every non-zero
1-morphism out of the image of the regular one has a split summand inclusion as a retract. -/
theorem exists_summand_of_transfer {K : Type u} [Bicategory.{w, v} K] {a b : K}
    {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (hM : TensorCat.IsSemisimple M.carrier)
    (Φ : HomTransfer (fun i : Bool => cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ)))
      (fun i : Bool => cond i b a)) (m : a ⟶ b) (hm : ¬ IsZero m) :
    ∃ (s : a ⟶ b) (p : b ⟶ a) (ι : p ≫ s ⟶ 𝟙 b), Nonempty (s ≫ p ≅ 𝟙 a) ∧ IsSplitMono ι ∧
      IsIso (Bicategory.whiskerLeft s ι) ∧ ∃ (i : s ⟶ m) (r : m ⟶ s), i ≫ r = 𝟙 s := by
  obtain ⟨R⟩ := nonempty_regularSplitting M hM
  have := isEquivalence_evalAt_unit M
  let ev := ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
    (𝟙_ (FinTensorCat.vect ℂ).carrier)
  let E := Φ.equiv false true
  let m' := E.inverse.obj m
  obtain ⟨d⟩ := R.decomp (ev.obj m')
  by_cases hn : d.n = 0
  · refine absurd ?_ hm
    have : IsEmpty (Fin d.n) := hn ▸ inferInstance
    have hz : IsZero (ev.obj m') := (IsZero.iff_id_eq_zero _).2 (d.total.symm.trans (by simp))
    exact (isZero_obj_of_isEquivalence E.functor ((isZero_obj_of_isEquivalence ev.inv hz).of_iso
      (ev.asEquivalence.unitIso.app m'))).of_iso (E.counitIso.app m).symm
  let l : Fin d.n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let j := d.idx l
  let s : a ⟶ b := E.functor.obj (R.s j)
  let ι : Φ.obj (i := true) (j := false) (R.p j) ≫ s ⟶ 𝟙 b :=
    (Φ.compIso (i := true) (j := false) (l := true) (R.p j) (R.s j)).hom ≫
      (Φ.equiv true true).functor.map (R.ι j) ≫ (Φ.idIso true).inv
  refine ⟨s, _, ι, ⟨Φ.compIso (i := false) (j := true) (l := false) (R.s j) (R.p j) ≪≫
      (Φ.equiv false false).functor.mapIso (R.diag j).some ≪≫ (Φ.idIso false).symm⟩,
    IsSplitMono.mk' ⟨(Φ.idIso true).hom ≫ (Φ.equiv true true).functor.map (R.π j) ≫
      (Φ.compIso (i := true) (j := false) (l := true) (R.p j) (R.s j)).inv,
      by simp [ι, ← Functor.map_comp_assoc, R.ι_π]⟩, ?_,
    E.functor.map (ev.preimage (d.ι l)) ≫ E.counit.app m,
    E.counitInv.app m ≫ E.functor.map (ev.preimage (d.π l)), ?_⟩
  · have h := Φ.compIso_natural_right (i := false) (j := true) (l := true) (R.s j) (R.ι j)
    have := R.isIso_whiskerLeft_ι j
    have hF : IsIso (Bicategory.whiskerLeft s ((Φ.equiv true true).functor.map (R.ι j))) := by
      have : IsIso ((Φ.equiv false true).functor.map (Bicategory.whiskerLeft (R.s j) (R.ι j))) :=
        inferInstance
      exact IsIso.of_isIso_fac_right h
    simp only [ι, Bicategory.whiskerLeft_comp]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hF inferInstance)
  · have h : ev.preimage (d.ι l) ≫ ev.preimage (d.π l) = 𝟙 (R.s j) :=
      ev.map_injective ((ev.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (ev.map_preimage _)
        (ev.map_preimage _)).trans ((d.ι_π l).trans (ev.map_id _).symm)))
    rw [Category.assoc, ← Category.assoc (E.counit.app m)]
    rw [show E.counit.app m ≫ E.counitInv.app m = 𝟙 _ from E.counitIso.hom_inv_id_app m,
      Category.id_comp, ← Functor.map_comp, h]
    exact E.functor.map_id _

/-- An arrow whose class has a left inverse, the composite the other way being the class of a
retract of the identity. -/
def IsExactInclusion {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)} {a b : Y.Obj}
    (k : hoCat (Y.homSpace a b)) : Prop :=
  ∃ l : hoCat.mk b ⟶ hoCat.mk a,
    hoCat.homMk k.as ≫ l = 𝟙 _ ∧ IsIdRetractClass (l ≫ hoCat.homMk k.as)

/-- Split summand inclusions in a bicategory compared with the arrows are those among arrows. -/
theorem exists_summand_of_comparison {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    {hY : IsCompleteNFoldSegal Y} {B : Type u} [Bicategory.{w, v} B] (M : Comparison hY B)
    {a b : Y.Obj} [(M.hom a b).EssSurj] [(M.hom b a).EssSurj] (y : hoCat (Y.homSpace a b))
    {s : M.obj a ⟶ M.obj b} {p : M.obj b ⟶ M.obj a} (ι : p ≫ s ⟶ 𝟙 (M.obj b))
    (hmono : IsSplitMono ι) (η : s ≫ p ≅ 𝟙 (M.obj a)) (hι : IsIso (Bicategory.whiskerLeft s ι))
    (i : s ⟶ (M.hom a b).obj y) (r : (M.hom a b).obj y ⟶ s) (hir : i ≫ r = 𝟙 s) :
    ∃ y₀ : hoCat (Y.homSpace a b), IsSplitInclusion hY y₀ ∧ IsExactInclusion y₀ ∧
      ∃ (i : y₀ ⟶ y) (r : y ⟶ y₀), i ≫ r = 𝟙 y₀ := by
  have := M.full
  have := M.faithful
  have := hmono
  let y₀ := (M.hom a b).objPreimage s
  let p₀ := (M.hom b a).objPreimage p
  let es : (M.hom a b).obj y₀ ≅ s := (M.hom a b).objObjPreimageIso s
  let ep : (M.hom b a).obj p₀ ≅ p := (M.hom b a).objObjPreimageIso p
  let e : (M.hom b b).obj ((compFunctor hY b a b).obj (p₀, y₀)) ≅ p ≫ s :=
    M.compIso _ _ ≪≫ Bicategory.whiskerLeftIso _ es ≪≫ Bicategory.whiskerRightIso ep _
  let η₀ : (compFunctor hY a b a).obj (y₀, p₀) ≅ hoCat.mk (Y.idHom a) :=
    (M.hom a a).preimageIso (M.compIso _ _ ≪≫ Bicategory.whiskerLeftIso _ ep ≪≫
      Bicategory.whiskerRightIso es _ ≪≫ η ≪≫ (M.idIso a).symm)
  let R : Retract ((M.hom b b).obj ((compFunctor hY b a b).obj (p₀, y₀)))
      ((M.hom b b).obj (hoCat.mk (Y.idHom b))) :=
    (Retract.ofIso e).trans ((⟨ι, retraction ι, IsSplitMono.id ι⟩ : Retract (p ≫ s) _).trans
      (Retract.ofIso (M.idIso b).symm))
  refine ⟨y₀, ⟨p₀, (M.hom b b).preimage (e.hom ≫ ι ≫ (M.idIso b).inv), ⟨η₀⟩, ?_⟩,
    ⟨hoCat.homMk p₀.as, ((homMk_compFunctor_obj hY y₀ p₀).symm.trans
      ((homMk_eq_of_iso hY η₀).trans (hoCat.homMk_idHom a))),
      ⟨_, homMk_compFunctor_obj hY p₀ y₀, ⟨⟨(M.hom b b).preimage R.i, (M.hom b b).preimage R.r,
        (M.hom b b).map_injective (by
          rw [Functor.map_comp]
          exact ((congrArg₂ (· ≫ ·) (Functor.map_preimage _ _) (Functor.map_preimage _ _)).trans
            R.retract).trans ((M.hom b b).map_id _).symm)⟩⟩⟩⟩,
    (M.hom a b).preimage (es.hom ≫ i), (M.hom a b).preimage (r ≫ es.inv), ?_⟩
  · have hw : IsIso (Bicategory.whiskerLeft ((M.hom a b).obj y₀) ι) := by
      have h := Bicategory.whisker_exchange es.hom ι
      exact IsIso.of_isIso_fac_right h
    have hl : IsIso (Bicategory.whiskerLeft ((M.hom a b).obj y₀)
        (e.hom ≫ ι ≫ (M.idIso b).inv)) := by
      simp only [Bicategory.whiskerLeft_comp]
      exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hw inferInstance)
    have h := M.compIso_natural (𝟙 y₀) ((M.hom b b).preimage (e.hom ≫ ι ≫ (M.idIso b).inv))
    rw [(M.hom a b).map_id, Bicategory.id_whiskerRight, Category.id_comp,
      Functor.map_preimage] at h
    have : IsIso ((M.hom a b).map ((compFunctor hY a b b).map
        (Prod.mkHom (𝟙 y₀) ((M.hom b b).preimage (e.hom ≫ ι ≫ (M.idIso b).inv))))) :=
      IsIso.of_isIso_fac_right h
    exact isIso_of_reflects_iso _ (M.hom a b)
  · apply (M.hom a b).map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Category.assoc,
      ← Category.assoc i, hir, Category.id_comp, es.hom_inv_id]
    exact ((M.hom a b).map_id _).symm

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Summands.** A non-zero arrow from the identity of a unit to a 1-morphism of the part from it
to itself has a split summand inclusion as a retract. -/
theorem exists_summand {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj)
    (y : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace
      ((E.part.obj (1 : ℕ)).idHom u) w)) (hy : ¬ IsZero y) :
    ∃ y₀, IsSplitInclusion (n := 0)
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u) y₀ ∧
      IsExactInclusion (n := 0) y₀ ∧ ∃ (i : y₀ ⟶ y) (r : y ⟶ y₀), i ≫ r = 𝟙 y₀ := by
  obtain ⟨M, hM, ⟨Φ⟩⟩ := E.exists_transfer_unit hu w
  let hU := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u
  let o := (E.part.obj (1 : ℕ)).idHom u
  have e : (fun i : Bool => pt hU (cond i w o)) = fun i : Bool => cond i (pt hU w) (pt hU o) :=
    funext fun i => by cases i <;> rfl
  let Φ' : HomTransfer (fun i : Bool => cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ)))
      (fun i : Bool => cond i (markedObj hU w) (markedObj hU o)) := e ▸ Φ
  let N := markedComparison hU
  have : (N.hom o w).EssSurj := essSurj_markedHom hU _ _
  have : (N.hom w o).EssSurj := essSurj_markedHom hU _ _
  have : (N.hom o w).Full := N.full o w
  have : (N.hom o w).Faithful := N.faithful o w
  have : (N.hom o w).IsEquivalence := { }
  obtain ⟨s, p, ι, ⟨η⟩, hmono, hι, i, r, hir⟩ := exists_summand_of_transfer hM Φ'
    ((N.hom o w).obj y) fun hz => hy
    ((isZero_obj_of_isEquivalence (N.hom o w).inv hz).of_iso
      ((N.hom o w).asEquivalence.unitIso.app y))
  exact exists_summand_of_comparison N y ι hmono η hι i r hir

/-- The image of an object over `⟨0⟩` is a unit of the part. -/
theorem isUnitObj_unitImage (z : (E.part.obj (0 : ℕ)).Obj) :
    IsUnitObj E.part (unitImage E.part z) :=
  ⟨E.part_complete.1, z, by
    rw [show SegalGamma.unitHom (1 : ℕ) = gammaFromZero from SegalGamma.hom_ext (by decide)]
    exact IsEquivalentObj.refl _ _⟩

/-- **Künneth.** Over the unit of the part paired with itself, every non-zero arrow out of the
identity has a retract with which tensoring is fully faithful. -/
theorem exists_retract_full_faithful (z : (E.part.obj (0 : ℕ)).Obj)
    {t t' d : ((E.part.obj (1 : ℕ)).homSpace (unitImage E.part z) (unitImage E.part z)).Obj}
    (T : ((tensorSpan E.part_complete).arrows (unitPair E.part_complete z)
      (unitPair E.part_complete z)).Point t t' d)
    (y : hoCat (((E.part.obj (1 : ℕ)).homSpace (unitImage E.part z)
      (unitImage E.part z)).homSpace ((E.part.obj (1 : ℕ)).idHom (unitImage E.part z)) t'))
    (hy : ¬ IsZero y) :
    ∃ (y₀ : _) (i : y₀ ⟶ y) (r : y ⟶ y₀), i ≫ r = 𝟙 y₀ ∧
      (Prod.sectL _ y₀ ⋙ ((tensorSpan E.part_complete).arrows (unitPair E.part_complete z)
        (unitPair E.part_complete z)).comp
          ((tensorSpan E.part_complete).idPoint (unitPair E.part_complete z)) T).Full ∧
      (Prod.sectL _ y₀ ⋙ ((tensorSpan E.part_complete).arrows (unitPair E.part_complete z)
        (unitPair E.part_complete z)).comp
          ((tensorSpan E.part_complete).idPoint (unitPair E.part_complete z)) T).Faithful := by
  obtain ⟨y₀, h₀, -, i, r, hir⟩ := E.exists_summand (E.isUnitObj_unitImage z) t' y hy
  obtain ⟨h₁, h₂⟩ := full_faithful_tensor_splitInclusion E.part_complete z T h₀
  exact ⟨y₀, i, r, hir, h₁, h₂⟩

end FusEmbedding

end HigherFusion

end
