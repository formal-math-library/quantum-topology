/-
A loop of the second of a dual pair turned into one of the first.
-/
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Contraction
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The loop of a dual pair turned back

Where every finitely presentable object of a braided category has a left dual and conversely,
the double braiding of a dual pair, seen by the evaluation, is an automorphism of the identity
functor. With the inverse loop it gives an automorphism of a looped action whose value at `V*`,
contracted with `V`, is the contraction of the loop of `V`.

* `FactorizationHomology.Bridge.exists_pairTwist`
* `FactorizationHomology.Bridge.exists_loopTurnedBack`
-/

universe v u uE vE

open CategoryTheory MonoidalCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

omit [BraidedCategory A] in
/-- Maps into `a` are determined by their pairings with a left dual of `a`. -/
theorem hom_ext_evaluation {x a V : A} [ExactPairing V a] {f g : x ⟶ a}
    (h : f ▷ V ≫ ε_ V a = g ▷ V ≫ ε_ V a) : f = g := by
  have hp : ∀ q : x ⟶ a,
      (tensorRightHomEquiv x V a (𝟙_ A)).symm (q ≫ (λ_ a).inv) = q ▷ V ≫ ε_ V a := fun q => by
    simp [tensorRightHomEquiv, ← unitors_equal]
  exact (cancel_mono (λ_ a).inv).1
    ((tensorRightHomEquiv x V a (𝟙_ A)).symm.injective ((hp f).trans (h.trans (hp g).symm)))

/-- The double braiding of a pair, seen by the evaluation as a map of the first object. -/
theorem exists_pairTurn (a V : A) [ExactPairing V a] (D : a ⊗ V ⟶ a ⊗ V) :
    ∃ w : a ⟶ a, w ▷ V ≫ ε_ V a = D ≫ ε_ V a := by
  refine ⟨(tensorRightHomEquiv a V a (𝟙_ A)) (D ≫ ε_ V a) ≫ (λ_ a).hom, ?_⟩
  conv_rhs => rw [← (tensorRightHomEquiv a V a (𝟙_ A)).symm_apply_apply (D ≫ ε_ V a)]
  simp [tensorRightHomEquiv, ← unitors_equal]

/-- Maps of first objects turned by double braidings are natural. -/
theorem pairTurn_natural {x a U V : A} [ExactPairing U x] [ExactPairing V a] (f : x ⟶ a)
    (w : x ⟶ x) (w' : a ⟶ a)
    (hw : w ▷ U ≫ ε_ U x = ((β_ x U).hom ≫ (β_ U x).hom) ≫ ε_ U x)
    (hw' : w' ▷ V ≫ ε_ V a = ((β_ a V).hom ≫ (β_ V a).hom) ≫ ε_ V a) :
    f ≫ w' = w ≫ f := by
  refine hom_ext_evaluation (V := V) ?_
  obtain ⟨g, hg⟩ : ∃ g : V ⟶ U, x ◁ g ≫ ε_ U x = f ▷ V ≫ ε_ V a := by
    refine ⟨(tensorLeftHomEquiv V U x (𝟙_ A)) (f ▷ V ≫ ε_ V a) ≫ (ρ_ U).hom, ?_⟩
    conv_rhs => rw [← (tensorLeftHomEquiv V U x (𝟙_ A)).symm_apply_apply (f ▷ V ≫ ε_ V a)]
    simp [tensorLeftHomEquiv, unitors_equal]
  calc (f ≫ w') ▷ V ≫ ε_ V a
      = ((β_ x V).hom ≫ (β_ V x).hom) ≫ f ▷ V ≫ ε_ V a := by
        rw [comp_whiskerRight, Category.assoc, hw']
        simp
    _ = ((β_ x V).hom ≫ (β_ V x).hom) ≫ x ◁ g ≫ ε_ U x := by rw [hg]
    _ = x ◁ g ≫ w ▷ U ≫ ε_ U x := by rw [hw]; simp
    _ = (w ≫ f) ▷ V ≫ ε_ V a := by
        rw [whisker_exchange_assoc, hg, comp_whiskerRight, Category.assoc]

variable [IsFinitelyAccessibleCategory.{v} A]
  (hleft : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
  (hfp : ∀ (x : A) [HasRightDual x], IsFinitelyPresentable.{v} x)

include hleft hfp in
/-- The double braidings of the dual pairs, seen by the evaluations, are an automorphism of the
identity functor. -/
theorem exists_pairTwist : ∃ w : 𝟭 A ≅ 𝟭 A, ∀ (V : A) [HasRightDual V],
    w.hom.app (Vᘁ : A) ▷ V ≫ ε_ V (Vᘁ : A) =
      ((β_ (Vᘁ : A) V).hom ≫ (β_ V (Vᘁ : A)).hom) ≫ ε_ V (Vᘁ : A) := by
  let P := ObjectProperty.isFinitelyPresentable.{v} A
  let dual := fun x : P.FullSubcategory => Classical.choice (hleft x.obj x.property)
  have hex := fun x : P.FullSubcategory =>
    letI := dual x
    exists_pairTurn x.obj (ᘁx.obj : A) ((β_ x.obj (ᘁx.obj : A)).hom ≫ (β_ (ᘁx.obj : A) x.obj).hom)
  choose w hw using hex
  have hD : ∀ x : P.FullSubcategory,
      letI := dual x
      IsIso ((β_ x.obj (ᘁx.obj : A)).hom ≫ (β_ (ᘁx.obj : A) x.obj).hom) := fun x =>
    inferInstance
  have hinv := fun x : P.FullSubcategory =>
    letI := dual x
    haveI := hD x
    exists_pairTurn x.obj (ᘁx.obj : A)
      (inv ((β_ x.obj (ᘁx.obj : A)).hom ≫ (β_ (ᘁx.obj : A) x.obj).hom))
  choose z hz using hinv
  have hiso : ∀ x, w x ≫ z x = 𝟙 x.obj ∧ z x ≫ w x = 𝟙 x.obj := fun x => by
    let := dual x
    have := hD x
    let D := (β_ x.obj (ᘁx.obj : A)).hom ≫ (β_ (ᘁx.obj : A) x.obj).hom
    have : IsIso D := hD x
    have hcomm : ∀ g : x.obj ⟶ x.obj, g ▷ _ ≫ D = D ≫ g ▷ _ := fun g => by simp [D]
    have hw₀ : w x ▷ _ ≫ ε_ _ x.obj = D ≫ ε_ _ x.obj := hw x
    have hz₀ : z x ▷ _ ≫ ε_ _ x.obj = inv D ≫ ε_ _ x.obj := hz x
    constructor <;> refine hom_ext_evaluation (V := (ᘁx.obj : A)) ?_
    · rw [comp_whiskerRight, Category.assoc, hz₀, id_whiskerRight, Category.id_comp,
        ← cancel_epi D, ← reassoc_of% (hcomm (w x)), IsIso.hom_inv_id_assoc, hw₀]
    · rw [comp_whiskerRight, Category.assoc, hw₀, id_whiskerRight, Category.id_comp,
        reassoc_of% (hcomm (z x)), hz₀, IsIso.hom_inv_id_assoc]
  let wNat : P.ι ≅ P.ι := NatIso.ofComponents
    (fun x => ⟨w x, z x, (hiso x).1, (hiso x).2⟩) fun {x y} f =>
      letI := dual x
      letI := dual y
      pairTurn_natural f.hom (w x) (w y) (hw x) (hw y)
  let e : 𝟭 A ≅ 𝟭 A :=
    { hom := (𝟭 A).descOfIsLeftKanExtension P.ι.rightUnitor.inv (𝟭 A)
        (wNat.hom ≫ P.ι.rightUnitor.inv)
      inv := (𝟭 A).descOfIsLeftKanExtension P.ι.rightUnitor.inv (𝟭 A)
        (wNat.inv ≫ P.ι.rightUnitor.inv)
      hom_inv_id := (𝟭 A).hom_ext_of_isLeftKanExtension P.ι.rightUnitor.inv _ _ (by
        ext x; simp)
      inv_hom_id := (𝟭 A).hom_ext_of_isLeftKanExtension P.ι.rightUnitor.inv _ _ (by
        ext x; simp) }
  have he : ∀ x : P.FullSubcategory, e.hom.app x.obj = w x := fun x => by
    have h := (𝟭 A).descOfIsLeftKanExtension_fac_app P.ι.rightUnitor.inv (𝟭 A)
      (wNat.hom ≫ P.ι.rightUnitor.inv) x
    simpa [e, wNat] using h
  refine ⟨e, fun V _ => ?_⟩
  let a : P.FullSubcategory := ⟨(Vᘁ : A), by
    let : HasLeftDual (Vᘁ : A) := ⟨V⟩
    let := BraidedCategory.hasRightDualOfHasLeftDual (X := (Vᘁ : A))
    exact hfp _⟩
  let := dual a
  obtain ⟨w', hw'⟩ := exists_pairTurn (Vᘁ : A) V
    ((β_ (Vᘁ : A) V).hom ≫ (β_ V (Vᘁ : A)).hom)
  have h : w a = w' := by
    simpa using (pairTurn_natural (𝟙 a.obj) (w a) w' (hw a) hw').symm
  rw [he a, h]
  exact hw'

variable {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

include hleft hfp in
/-- An automorphism of a looped action that at `V*`, beside `V`, contracts to the contraction of
the loop of `V`. -/
theorem exists_loopTurnedBack {act : A ⥤ E ⥤ E} [act.Monoidal] (L : Canon.LoopedAction act) :
    ∃ G : act ≅ act, ∀ (P : E) (V : A) [HasRightDual V],
      (δ act (Vᘁ : A) V).app P ≫ (act.obj V).map ((G.hom.app (Vᘁ : A)).app P) ≫
        (μ act (Vᘁ : A) V).app P ≫ (act.map (ε_ V (Vᘁ : A))).app P ≫ (η act).app P =
        L.contraction P V := by
  obtain ⟨w, hw⟩ := exists_pairTwist hleft hfp
  let l : act ≅ act := NatIso.ofComponents L.loop fun f => L.naturality f
  let T : act ≅ act :=
    act.leftUnitor.symm ≪≫ Functor.isoWhiskerRight w act ≪≫ act.leftUnitor
  refine ⟨l.symm ≪≫ T, fun P V _ => ?_⟩
  let a : A := (Vᘁ : A)
  let D := (β_ a V).hom ≫ (β_ V a).hom
  -- the loop of a dual pair is invisible to the evaluation
  have hpair : (δ act a V).app P ≫ (L.loop V).hom.app ((act.obj a).obj P) ≫
      (act.obj V).map ((L.loop a).hom.app P) ≫ (μ act a V).app P ≫
        (act.map (ε_ V a)).app P = (act.map (D ≫ ε_ V a)).app P := by
    have hn := NatTrans.congr_app (L.naturality (ε_ V a)) P
    rw [NatTrans.comp_app, NatTrans.comp_app, L.loop_unit, Category.comp_id, L.loop_tensor] at hn
    rw [Canon.LoopedAction.map_comp_app]
    conv_rhs => rw [hn]
    simp only [Category.assoc]
    rw [← Canon.LoopedAction.map_comp_app_assoc]
    simp only [D, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have hT : (T.hom.app a).app P = (act.map (w.hom.app a)).app P := by simp [T]
  change (δ act a V).app P ≫ (act.obj V).map ((L.loop a).inv.app P ≫ (T.hom.app a).app P) ≫
    (μ act a V).app P ≫ (act.map (ε_ V a)).app P ≫ (η act).app P = L.contraction P V
  rw [hT, Functor.map_comp, Category.assoc]
  rw [show (act.obj V).map ((act.map (w.hom.app a)).app P) ≫ (μ act a V).app P ≫
      (act.map (ε_ V a)).app P ≫ (η act).app P =
      (μ act a V).app P ≫ (act.map (D ≫ ε_ V a)).app P ≫ (η act).app P by
    rw [show D ≫ ε_ V a = w.hom.app a ▷ V ≫ ε_ V a from (hw V).symm,
      Canon.LoopedAction.map_comp_app_assoc, ← μ_naturalityₗ_assoc]
    rfl, ← reassoc_of% hpair]
  have hswap : (act.obj V).map ((L.loop a).inv.app P) ≫ (μ act a V).app P ≫ (δ act a V).app P ≫
      (L.loop V).hom.app ((act.obj a).obj P) ≫ (act.obj V).map ((L.loop a).hom.app P) =
      (L.loop V).hom.app ((act.obj a).obj P) := by
    rw [μ_δ_app_assoc]
    rw [reassoc_of% (Canon.LoopedAction.loop_natural L V ((L.loop a).inv.app P)),
      ← Functor.map_comp]
    simp
  rw [reassoc_of% hswap]
  rfl

end FactorizationHomology.Bridge

end
