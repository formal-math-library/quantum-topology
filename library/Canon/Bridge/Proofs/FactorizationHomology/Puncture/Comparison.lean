/-
A comparison at a tidy joint beside a puncture gives one at the marked interval, with its loop.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Joints
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Tidy
import Canon.Other.Proofs.FactorizationHomology.MomentMap

/-!
# From a tidy joint to the marked interval of a puncture

A comparison of an action with joining at a joint which is joined to the marked interval of a
puncture through tidy joints gives a comparison at the marked interval with the same action of the
unit and the same associativity at the distinguished object.  In it the loop of the marked disc
round the puncture is, read at the disc of the first joint with its image, an isotopy to any
separated pair through axial pairs, the loop of that pair, and the isotopy back.

## Main definitions

* `FactorizationHomology.Bridge.JoiningIso.doubleValue`: acting twice on the distinguished object.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_joinCoconeIso`.
-/

universe w v u vE uE uS

open CategoryTheory MonoidalCategory Topology
open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation
  MarkedInterval DiscJoining)

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S]

namespace JoiningIso

variable {o : SurfaceOrientation S} {σ : Canon.DiscCocone k A E o} {F : A ⥤ E ⥤ E}
  {J : DiscJoining o o} (T : JoiningIso J σ F)

/-- Acting twice on the distinguished object is the image of the disc of the joining with the disc,
exchanged. -/
def doubleValue (a b : A) : (F.obj b).obj ((F.obj a).obj σ.distinguished) ≅
    σ.value.obj ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (J.join 1 J.disc))
      (Fin.cons a (Fin.cons b Fin.elim0)) :=
  (F.obj b).mapIso (T.markedValue a) ≪≫ T.comparisonAt J.disc b _ ≪≫
    (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
      (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
    σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm

variable (L : unitInterval → DiscJoining o o)
  (hL : ∀ r, Continuous fun q : unitInterval × DiscEmbeddings o r => (L q.1).join r q.2)

/-- Along a family of joinings acting twice moves by the isotopy of the image of the disc with the
disc. -/
theorem doubleValue_moved (T : JoiningIso (L 0) σ F) (a b : A) :
    ((moved L hL T).doubleValue a b).hom = (T.doubleValue a b).hom ≫
      (σ.value.transport ((pushedPath L hL).map
        (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous)
          (Fin.cons a (Fin.cons b Fin.elim0))).hom := by
  let Q := (pushedPath L hL).map
    (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous
  have h₁ : (F.obj b).map (σ.value.transport (discPath L hL) (Fin.cons a Fin.elim0)).hom ≫
      ((moved L hL T).comparisonAt (L 1).disc b (Fin.cons a Fin.elim0)).hom =
      (T.comparisonAt (L 0).disc b (Fin.cons a Fin.elim0)).hom ≫
        (σ.value.transport (pushedPath L hL) (Fin.cons b (Fin.cons a Fin.elim0))).hom := by
    have h := congrArg Iso.hom
      (movedComparison_app L hL T (L 1).disc b (Fin.cons a Fin.elim0))
    rw [show ((moved L hL T).comparisonAt (L 1).disc b (Fin.cons a Fin.elim0)).hom = _ from h,
      Iso.trans_hom, ← Category.assoc, T.comparisonAt_transport (discPath L hL) b, Category.assoc,
      ← DiscValue.transport_trans,
      DiscValue.transport_homotopic _ (homotopic_pushedPath L hL)]
  have h₂ : (σ.value.transport (pushedPath L hL) (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
      (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
        (Fin.cons b (Fin.cons a Fin.elim0))).inv =
      (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
        (Fin.cons b (Fin.cons a Fin.elim0))).inv ≫ (σ.value.transport Q _).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, σ.relabelAt_natural, Iso.inv_hom_id_assoc]
  simp only [doubleValue, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, markedValue_moved,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← σ.cast_transport Q]

end JoiningIso

namespace Puncture

variable [T2Space S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)
  [LocallyCompactSpace ({d.centrePoint}ᶜ : Set S)]

/-- A comparison at a joint, moved through tidy joints to the marked interval of the puncture, with
the loop round the puncture. -/
theorem exists_joinCoconeIso {σ : Canon.DiscCocone k A E (punctured d)} {F : A ⥤ E ⥤ E}
    {J : Joint (punctured d)} (Γ : Path J (Joint.ofMarked d.punctureInterval))
    (hΓ : ∀ t, IsTidy d (Γ t)) (T : JoiningIso J.toDiscJoining σ F)
    (γ : Path ((DiscConfiguration.pair 0).precomp J.toDiscJoining.disc)
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        (J.toDiscJoining.join 1 J.toDiscJoining.disc)))
    (hγ : ∀ t, IsAxial d (γ t)) :
    ∃ T' : MarkedInterval.JoinCoconeIso d.punctureInterval σ F,
      T'.unitIso = T.unitIso ∧ (∀ a b, T'.tensorIso a b = T.tensorIso γ a b) ∧
      ∀ {e : DiscEmbeddings (punctured d) 2} (he : IsSeparated d e)
        (s : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
          (J.toDiscJoining.join 1 J.toDiscJoining.disc)) e),
        (∀ t, IsAxial d (s t)) → ∀ a b,
        (F.obj b).map (T'.markedValue a).hom ≫
            (T'.loopIso d.punctureInterval.disc b (Fin.cons a Fin.elim0)).hom ≫
              (F.obj b).map (T'.markedValue a).inv =
          (T.doubleValue a b).hom ≫
            (σ.value.transport (s.trans ((turnLoop d e he).trans s.symm)) _).hom ≫
              (T.doubleValue a b).inv := by
  let L : unitInterval → DiscJoining (punctured d) (punctured d) := fun t => (Γ t).toDiscJoining
  have hL : ∀ r, Continuous fun q : unitInterval × DiscEmbeddings (punctured d) r =>
      (L q.1).join r q.2 := fun r =>
    (Joint.joinMap r).continuous.comp
      ((Γ.continuous.comp continuous_fst).prodMk continuous_snd)
  have e₀ : L 0 = J.toDiscJoining := congrArg Joint.toDiscJoining Γ.source
  have e₁ : L 1 = d.punctureInterval.toJoining :=
    (congrArg Joint.toDiscJoining Γ.target).trans (toDiscJoining_ofMarked _)
  have key : ∀ {J' : DiscJoining (punctured d) (punctured d)} (h₀ : L 0 = J')
      (T : JoiningIso J' σ F)
      (γ : Path ((DiscConfiguration.pair 0).precomp J'.disc)
        ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (J'.join 1 J'.disc))),
      (∀ t, IsAxial d (γ t)) → ∀ {K : DiscJoining (punctured d) (punctured d)} (h₁ : L 1 = K)
        (γ' : Path ((DiscConfiguration.pair 0).precomp K.disc)
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (K.join 1 K.disc))),
        (∀ t, IsAxial d (γ' t)) →
        ∃ (T' : JoiningIso K σ F) (Q : Path
            ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (J'.join 1 J'.disc))
            ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (K.join 1 K.disc))),
          (∀ t, IsAxial d (Q t)) ∧ T'.unitIso = T.unitIso ∧
          (∀ a b, T'.tensorIso γ' a b = T.tensorIso γ a b) ∧
          ∀ a b, (T'.doubleValue a b).hom =
            (T.doubleValue a b).hom ≫ (σ.value.transport Q _).hom := by
    intro J' h₀ T γ hγ K h₁ γ' hγ'
    subst h₀ h₁
    refine ⟨T.moved L hL, (JoiningIso.pushedPath L hL).map
        (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous,
      fun t => isAxial_join d (hΓ t), JoiningIso.moved_unitIso L hL T,
      fun a b => JoiningIso.moved_tensorIso L hL T γ γ' ?_ a b,
      JoiningIso.doubleValue_moved L hL T⟩
    refine homotopic_of_isAxial d _ _
      (Canon.forall_path_trans (Q := IsAxial d) _ _ (fun t => ?_) hγ')
      (Canon.forall_path_trans (Q := IsAxial d) _ _ hγ fun t => ?_)
    · exact isAxial_pair d (hΓ t).1
    · exact isAxial_join d (hΓ t)
  obtain ⟨T', Q, hQ, hu, ht, hd⟩ := key e₀ T γ hγ e₁ d.punctureInterval.motion (isAxial_motion d)
  refine ⟨T'.toJoinCoconeIso, hu, ht, fun {e} he s hs a b => ?_⟩
  let v : A × A → Fin 2 → A := fun x => Fin.cons x.1 (Fin.cons x.2 Fin.elim0)
  let R := turnLoop d _ (isSeparated_join d)
  have hswap : ((d.punctureLoop d.punctureInterval.disc).map
      (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous) = R :=
    Path.ext (funext (relabel_punctureLoop d))
  have hloop : (F.obj b).map (T'.markedValue a).hom ≫
      (T'.toJoinCoconeIso.loopIso d.punctureInterval.disc b (Fin.cons a Fin.elim0)).hom ≫
        (F.obj b).map (T'.markedValue a).inv =
      (T'.doubleValue a b).hom ≫ (σ.value.transport R (v (a, b))).hom ≫
        (T'.doubleValue a b).inv := by
    have hn : (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0))
          (d.punctureInterval.join 1 d.punctureInterval.disc)
          (Fin.cons b (Fin.cons a Fin.elim0))).inv ≫
          (σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm).hom ≫
            (σ.value.transport R (v (a, b))).hom =
        (σ.value.transport (d.punctureLoop d.punctureInterval.disc) _).hom ≫
          (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0))
            (d.punctureInterval.join 1 d.punctureInterval.disc)
            (Fin.cons b (Fin.cons a Fin.elim0))).inv ≫
            (σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm).hom := by
      rw [σ.cast_transport R, ← hswap, Iso.inv_comp_eq, ← Category.assoc _ _ (_ ≫ _),
        ← σ.relabelAt_natural, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (T'.doubleValue a b).hom, Iso.eq_comp_inv]
    simp only [JoiningIso.doubleValue, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      MarkedInterval.JoinCoconeIso.loopIso, Category.assoc]
    rw [hn]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rw [show T'.toJoinCoconeIso.comparisonAt d.punctureInterval.disc b (Fin.cons a Fin.elim0) =
      T'.comparisonAt d.punctureInterval.disc b (Fin.cons a Fin.elim0) from rfl,
      Iso.inv_hom_id_assoc]
  have hrot : (Q.trans (R.trans Q.symm)).Homotopic (s.trans ((turnLoop d e he).trans s.symm)) := by
    have hc := turnLoop_conj d he (isSeparated_join d) (s.symm.trans Q)
      (Canon.forall_path_trans (Q := IsAxial d) _ _ (fun t => hs (unitInterval.symm t)) hQ)
    rw [← Path.Homotopic.Quotient.eq] at hc ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hc ⊢
    have h := congrArg (fun p =>
      ((Path.Homotopic.Quotient.mk s).trans p).trans (Path.Homotopic.Quotient.mk Q).symm) hc
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h
    rw [h, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk s),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hdi : (T'.doubleValue a b).inv =
      (σ.value.transport Q (v (a, b))).inv ≫ (T.doubleValue a b).inv := by
    rw [← cancel_epi (T'.doubleValue a b).hom, Iso.hom_inv_id, hd]
    simp [v]
  rw [show (F.obj b).map (T'.toJoinCoconeIso.markedValue a).hom =
    (F.obj b).map (T'.markedValue a).hom from rfl,
    show (F.obj b).map (T'.toJoinCoconeIso.markedValue a).inv =
      (F.obj b).map (T'.markedValue a).inv from rfl, hloop, hd, hdi, Category.assoc,
    ← DiscValue.transport_homotopic _ hrot, DiscValue.transport_trans, DiscValue.transport_trans,
    ← DiscValue.transport_inv]
  simp only [Category.assoc, v]

end Puncture

end FactorizationHomology.Bridge

end
