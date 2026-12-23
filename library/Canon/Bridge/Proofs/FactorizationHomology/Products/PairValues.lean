/-
Two morphisms with universal coordinates that keep the two members of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionProducts
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.PrTensor.DeligneKelly

/-!
# Pairs from morphisms that keep one member each

When two morphisms with universal coordinates keep the two members of a family of two categories,
they identify the product of the family with the product of their targets.  A morphism of both
members then gives a functor of the two targets which is cocontinuous and linear in each.

## Main results

* `FactorizationHomology.Bridge.IsUniversalHom.exists_comp_oneEval`: such a morphism is a
  coordinate followed by an equivalence.
* `FactorizationHomology.Bridge.isCocontinuousBilinear_pairsTo`: the functor of two variables;
  `isCocontinuousBilinear_pairs`: the same when the morphism lands in the first category.
-/

universe w

open CategoryTheory CategoryTheory.Limits PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {X Y Y₀ Y₁ : PrOp.Fam.{w} k}

/-- A morphism to one category which keeps one member with universal coordinates is the
coordinate of that member followed by a cocontinuous linear equivalence. -/
theorem IsUniversalHom.exists_comp_oneEval {P : Pr.{w, w, w+1} k} (eY : Y = single P) {f : X ⟶ Y}
    (hf : IsUniversalHom f) (i₀ : Fin X.1) (hi : ∀ i, Hom.index f i ≠ none ↔ i = i₀) :
    ∃ E : (X.2 i₀).carrier ⥤ P.carrier, E.IsEquivalence ∧ Canon.IsCocontinuousLinear k E ∧
      Hom.functor f ⋙ oneEval eY = Pi.eval (fun i => (X.2 i).carrier) i₀ ⋙ E := by
  subst eY
  obtain ⟨T, hT, hTeq⟩ := hf 0
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((hi i₀).2 rfl)
  let i₁ : {i : Fin X.1 // Hom.index f i = some (0 : Fin 1)} :=
    ⟨i₀, hj.trans (congrArg some (Subsingleton.elim _ _))⟩
  have hi₁ : ∀ i : {i : Fin X.1 // Hom.index f i = some (0 : Fin 1)}, i = i₁ := fun i =>
    Subtype.ext ((hi i.1).1 (by rw [i.2]; exact Option.some_ne_none _))
  let x : ∀ i : {i : Fin X.1 // Hom.index f i = some (0 : Fin 1)}, (X.2 i.1).carrier :=
    fun i => (nonempty_carrier (X.2 i.1)).some
  have h₁ : PrTensor.single x i₁ ⋙ Pi.eval (fun i => (X.2 i.1).carrier) i₁ = 𝟭 _ :=
    single_comp_eval_self x i₁
  have h₂ : Pi.eval (fun i : {i : Fin X.1 // Hom.index f i = some (0 : Fin 1)} =>
      (X.2 i.1).carrier) i₁ ⋙ PrTensor.single x i₁ = 𝟭 _ :=
    Functor.pi_ext _ _ fun i => by
      obtain rfl := hi₁ i
      rw [Functor.assoc, single_comp_eval_self]
      rfl
  have := hT.isEquivalence_of_unique i₁ hi₁
  have : (PrTensor.single x i₁).IsEquivalence :=
    (CategoryTheory.Equivalence.mk _ _ (eqToIso h₁.symm) (eqToIso h₂)).isEquivalence_functor
  refine ⟨PrTensor.single x i₁ ⋙ T, inferInstance, ?_, ?_⟩
  · obtain ⟨ha, hl, hc⟩ := isTested_multi_iff.1 (hT.tested (G := 𝟭 P.carrier)
      (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩)) i₁ x
    exact ⟨ha, hl, hc⟩
  · refine hTeq.trans ?_
    rw [show Pi.eval (fun i => (X.2 i).carrier) i₀ ⋙ PrTensor.single x i₁ ⋙ T =
      (Pi.comap (fun i => X.cat i) Subtype.val ⋙
        Pi.eval (fun i : {i : Fin X.1 // Hom.index f i = some (0 : Fin 1)} => (X.2 i.1).carrier)
          i₁ ⋙
          PrTensor.single x i₁) ⋙ T from rfl, h₂]
    rfl

variable {M A : Pr.{w, w, w+1} k} (eY₀ : Y₀ = single M) (eY₁ : Y₁ = single A)
  {f₀ : X ⟶ Y₀} {f₁ : X ⟶ Y₁} (hU₀ : IsUniversalHom f₀) (hU₁ : IsUniversalHom f₁)
  (hn : X.1 = 2) (h₀ : ∀ i, Hom.index f₀ i ≠ none ↔ Fin.cast hn i = 0)
  (h₁ : ∀ i, Hom.index f₁ i ≠ none ↔ Fin.cast hn i = 1)

/-- A functor into a family which is cocontinuous and linear at one member and constant at the
others stays so after a morphism of all members to one category. -/
theorem isCocontinuousLinear_comp_hom {B P : Pr.{w, w, w+1} k} (eY : Y = single P) (att : X ⟶ Y)
    (ha : ∀ i, Hom.index att i ≠ none) (G : B.carrier ⥤ X.total) (i : Fin X.1)
    (x : ∀ j, (X.2 j).carrier)
    (hi : Canon.IsCocontinuousLinear k (G ⋙ Pi.eval (fun j => (X.2 j).carrier) i))
    (hne : ∀ j, j ≠ i →
      Nonempty (G ⋙ Pi.eval (fun j => (X.2 j).carrier) j ≅ (Functor.const _).obj (x j))) :
    Canon.IsCocontinuousLinear k (G ⋙ Hom.functor att ⋙ oneEval eY) := by
  subst eY
  let H := G ⋙ Pi.eval (fun j => (X.2 j).carrier) i
  have key : Canon.IsCocontinuousLinear k (PrTensor.single x i ⋙ Hom.multi att) := by
    obtain ⟨ha₁, hl, hc⟩ := Hom.isCocontinuousMultilinear_multi att (fun j => by
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (ha j)
      exact hl.trans (congrArg some (Subsingleton.elim _ _))) i x
    exact ⟨ha₁, hl, hc⟩
  have hG : Nonempty (G ≅ H ⋙ PrTensor.single x i) := ⟨NatIso.pi' fun j => by
    by_cases hj : j = i
    · subst hj
      exact (Functor.rightUnitor H).symm ≪≫
        Functor.isoWhiskerLeft H (eqToIso (single_comp_eval_self x j).symm) ≪≫
          (Functor.associator _ _ _).symm
    · exact (hne j hj).some ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) ≪≫
        Functor.isoWhiskerLeft H (eqToIso (single_comp_eval_of_ne x (Ne.symm hj)).symm) ≪≫
          (Functor.associator _ _ _).symm⟩
  exact isCocontinuousLinear_of_iso (Functor.isoWhiskerRight hG.some (Hom.multi att)).symm
    (isCocontinuousLinear_comp (F := H) hi key)

section To

variable {T : Pr.{w, w, w+1} k} {Y₂ : PrOp.Fam.{w} k} (eY₂ : Y₂ = single T)
  {att : X ⟶ Y₂} (ha : ∀ i, Hom.index att i ≠ none)
  (one₀ : M.carrier ⥤ Y₀.total) (hone₀ : Canon.IsCocontinuousLinear k (one₀ ⋙ oneEval eY₀))
  (one₁ : A.carrier ⥤ Y₁.total) (hone₁ : Canon.IsCocontinuousLinear k (one₁ ⋙ oneEval eY₁))
  [((Hom.functor f₀).prod' (Hom.functor f₁)).IsEquivalence]

include hU₀ hU₁ hn h₀ h₁ ha hone₀ hone₁ in
/-- Making a pair and applying a morphism of both members to one category is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_pairsTo :
    Canon.IsCocontinuousBilinear k
      (Functor.curry.obj ((one₀.prod one₁ ⋙ ((Hom.functor f₀).prod' (Hom.functor f₁)).inv) ⋙
        Hom.functor att ⋙ oneEval eY₂) : M.carrier ⥤ A.carrier ⥤ T.carrier) := by
  obtain ⟨n, C⟩ := X
  obtain rfl : n = 2 := hn
  obtain ⟨E₀, hE₀, hl₀, e₀⟩ := hU₀.exists_comp_oneEval eY₀ (0 : Fin 2) h₀
  obtain ⟨E₁, hE₁, hl₁, e₁⟩ := hU₁.exists_comp_oneEval eY₁ (1 : Fin 2) h₁
  let P := (Hom.functor f₀).prod' (Hom.functor f₁)
  let ψ : M.carrier × A.carrier ⥤ PrOp.Fam.total (⟨2, C⟩ : PrOp.Fam.{w} k) :=
    one₀.prod one₁ ⋙ P.inv
  have i₀ : Nonempty (ψ ⋙ Pi.eval (fun j => (C j).carrier) (0 : Fin 2) ≅
      CategoryTheory.Prod.fst _ _ ⋙ (one₀ ⋙ oneEval eY₀) ⋙ E₀.inv) := by
    refine ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E₀.asEquivalence.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ?_ E₀.inv ≪≫
      Functor.associator _ _ _⟩
    refine Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ψ (eqToIso e₀.symm) ≪≫ ?_
    exact Functor.isoWhiskerLeft _ (Iso.refl (P ⋙
      CategoryTheory.Prod.fst _ _ ⋙ oneEval eY₀)) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight P.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
      Iso.refl _
  have i₁ : Nonempty (ψ ⋙ Pi.eval (fun j => (C j).carrier) (1 : Fin 2) ≅
      CategoryTheory.Prod.snd _ _ ⋙ (one₁ ⋙ oneEval eY₁) ⋙ E₁.inv) := by
    refine ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E₁.asEquivalence.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ?_ E₁.inv ≪≫
      Functor.associator _ _ _⟩
    refine Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ψ (eqToIso e₁.symm) ≪≫ ?_
    exact Functor.isoWhiskerLeft _ (Iso.refl (P ⋙
      CategoryTheory.Prod.snd _ _ ⋙ oneEval eY₁)) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight P.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
      Iso.refl _
  refine ⟨fun m => ?_, fun a => ?_⟩
  · let G := CategoryTheory.Prod.sectR m A.carrier ⋙ ψ
    refine isCocontinuousLinear_comp_hom eY₂ att ha G (1 : Fin 2)
      (Fin.cases (E₀.inv.obj ((oneEval eY₀).obj (one₀.obj m)))
        fun i => (nonempty_carrier (C i.succ)).some) ?_ fun j hj => ?_
    · exact isCocontinuousLinear_of_iso (Functor.isoWhiskerLeft (CategoryTheory.Prod.sectR m _)
        i₁.some).symm (isCocontinuousLinear_comp hone₁ hl₁.inv)
    · obtain rfl : j = (0 : Fin 2) := Fin.cases (motive := fun j : Fin 2 => j ≠ 1 → j = 0)
        (fun _ => rfl) (fun i h => absurd (congrArg Fin.succ (Subsingleton.elim i 0)) h) j hj
      exact ⟨Functor.isoWhiskerLeft (CategoryTheory.Prod.sectR m _) i₀.some ≪≫
        NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
          (Category.comp_id _).trans ((((one₀ ⋙ oneEval eY₀) ⋙ E₀.inv).map_id m).trans
            (Category.comp_id _).symm))⟩
  · let G := CategoryTheory.Prod.sectL M.carrier a ⋙ ψ
    refine isCocontinuousLinear_comp_hom eY₂ att ha G (0 : Fin 2)
      (Fin.cases (nonempty_carrier (C 0)).some
        (Fin.cases (E₁.inv.obj ((oneEval eY₁).obj (one₁.obj a))) fun i => i.elim0)) ?_
      fun j hj => ?_
    · exact isCocontinuousLinear_of_iso (Functor.isoWhiskerLeft (CategoryTheory.Prod.sectL _ a)
        i₀.some).symm (isCocontinuousLinear_comp hone₀ hl₀.inv)
    · obtain rfl : j = (1 : Fin 2) := Fin.eq_one_of_ne_zero j hj
      exact ⟨Functor.isoWhiskerLeft (CategoryTheory.Prod.sectL _ a) i₁.some ≪≫
        NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
          (Category.comp_id _).trans ((((one₁ ⋙ oneEval eY₁) ⋙ E₁.inv).map_id a).trans
            (Category.comp_id _).symm))⟩

end To

variable {att : X ⟶ Y₀} (ha : ∀ i, Hom.index att i ≠ none)
  (e : M.carrier ≌ Y₀.total) (he : e.inverse = oneEval eY₀)
  (one : A.carrier ⥤ Y₁.total) (hone : Canon.IsCocontinuousLinear k (one ⋙ oneEval eY₁))
  [((Hom.functor f₀).prod' (Hom.functor f₁)).IsEquivalence]

include hU₀ hU₁ hn h₀ h₁ ha he hone in
/-- Making a pair and applying a morphism of both members back to the first category is
cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_pairs :
    Canon.IsCocontinuousBilinear k
      (Functor.curry.obj ((e.functor.prod one ⋙ ((Hom.functor f₀).prod' (Hom.functor f₁)).inv) ⋙
        Hom.functor att ⋙ e.inverse) : M.carrier ⥤ A.carrier ⥤ M.carrier).flip := by
  have h := isCocontinuousBilinear_pairsTo eY₀ eY₁ hU₀ hU₁ hn h₀ h₁ eY₀ ha e.functor
    (isCocontinuousLinear_of_iso (e.unitIso ≪≫ Functor.isoWhiskerLeft _ (eqToIso he))
      ⟨inferInstance, inferInstance, inferInstance⟩) one hone
  rw [← he] at h
  exact ⟨h.2, h.1⟩

end FactorizationHomology.Bridge

end
