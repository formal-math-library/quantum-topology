/-
Split inclusions and projections recognised on classes.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.GeneratingObject
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Kuenneth
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses
import Canon.Lemmas.HigherFusion.GappedBoundary.RetractDescent
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitRetractSquare

/-!
# Exact splittings on classes

Classes of retracts of an identity are idempotent and closed under composition. An arrow with a
left inverse on classes whose other composite is such a class is a split inclusion when one-sided
inverses of 3-morphisms between endomorphisms of the arrow are inverses, and then composition with
it last is fully faithful; composition with it first is when it is the projection.

* `HigherFusion.IsIdRetractClass.comp_self`, `HigherFusion.IsIdRetractClass.comp`
* `HigherFusion.isSplitInclusion_of_classes`
* `HigherFusion.full_faithful_compLeft_of_classes`
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c : Y.Obj}

include hY in
/-- A class of a retract of the identity is idempotent. -/
theorem IsIdRetractClass.comp_self {φ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ) :
    φ ≫ φ = φ := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := h
  obtain ⟨lu⟩ := nonempty_compFunctor_leftUnit hY (a := a) (b := a)
  obtain ⟨ru⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := a)
  obtain ⟨i⟩ := Retract.nonempty_obj_self_iso (compFunctor hY a a a) lu ru R
  exact (homMk_compFunctor_obj hY (hoCat.mk e) (hoCat.mk e)).symm.trans (homMk_eq_of_iso hY i)

include hY in
/-- Composites of classes of retracts of the identity are such classes. -/
theorem IsIdRetractClass.comp {φ ψ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ)
    (h' : IsIdRetractClass ψ) : IsIdRetractClass (φ ≫ ψ) := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := h
  obtain ⟨e', rfl, ⟨R'⟩⟩ := h'
  obtain ⟨lu⟩ := nonempty_compFunctor_leftUnit hY (a := a) (b := a)
  let Rp : Retract ((hoCat.mk e, hoCat.mk e') :
      hoCat (Y.homSpace a a) × hoCat (Y.homSpace a a))
      (hoCat.mk (Y.idHom a), hoCat.mk (Y.idHom a)) :=
    ⟨(R.i, R'.i), (R.r, R'.r), Prod.ext R.retract R'.retract⟩
  exact ⟨_, homMk_compFunctor_obj hY (hoCat.mk e) (hoCat.mk e'),
    ⟨(Rp.map (compFunctor hY a a a)).trans (Retract.ofIso (lu.app (hoCat.mk (Y.idHom a))))⟩⟩

/-- An arrow of a retract class to the identity, at a given representative. -/
theorem nonempty_retract_of_isIdRetractClass {φ : hoCat.mk a ⟶ hoCat.mk a}
    (h : IsIdRetractClass φ) {e : hoCat (Y.homSpace a a)} (he : hoCat.homMk e.as = φ)
    (hY : IsCompleteNFoldSegal Y) : Nonempty (Retract e (hoCat.mk (Y.idHom a))) := by
  obtain ⟨e₀, he₀, ⟨R⟩⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY (a := e.as) (a' := e₀) (he.trans he₀.symm)
  exact ⟨(Retract.ofIso i).trans R⟩

/-- **A split inclusion recognised on classes.** -/
theorem isSplitInclusion_of_classes (k : hoCat (Y.homSpace b c)) {l : hoCat.mk c ⟶ hoCat.mk b}
    (h : hoCat.homMk k.as ≫ l = 𝟙 _) (h' : IsIdRetractClass (l ≫ hoCat.homMk k.as))
    (hfin : ∀ (w : hoCat (Y.homSpace b c)) (s t : w ⟶ w), s ≫ t = 𝟙 w → t ≫ s = 𝟙 w) :
    IsSplitInclusion hY k := by
  obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice l
  have hkl : hoCat.homMk ((compFunctor hY b c b).obj (k, hoCat.mk p)).as =
      hoCat.homMk (Y.idHom b) :=
    (homMk_compFunctor_obj hY k (hoCat.mk p)).trans (h.trans (hoCat.homMk_idHom b).symm)
  obtain ⟨η⟩ := nonempty_iso_of_homMk_eq hY hkl
  obtain ⟨R⟩ := nonempty_retract_of_isIdRetractClass h'
    (homMk_compFunctor_obj hY (hoCat.mk p) k) hY
  refine ⟨hoCat.mk p, R.i, ⟨η⟩, ?_⟩
  let F := compLeft hY c k
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hY
    (a := (F.obj ((compFunctor hY c b c).obj (hoCat.mk p, k))).as)
    (a' := (F.obj (hoCat.mk (Y.idHom c))).as) (by
      refine (homMk_compFunctor_obj hY k _).trans (Eq.trans ?_
        (homMk_compFunctor_obj hY k (hoCat.mk (Y.idHom c))).symm)
      refine (congrArg (hoCat.homMk k.as ≫ ·) (homMk_compFunctor_obj hY _ k)).trans ?_
      rw [← Category.assoc]
      exact (congrArg (· ≫ hoCat.homMk k.as) h).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans
          (congrArg (hoCat.homMk k.as ≫ ·) (hoCat.homMk_idHom c).symm))))
  exact ⟨⟨(R.map F).r, (R.map F).retract, (R.map F).r_comp_i_eq_id j (hfin _)⟩⟩

/-- Composition with a split inclusion recognised on classes last is fully faithful. -/
theorem full_faithful_compRight_of_classes (k : hoCat (Y.homSpace b c))
    {l : hoCat.mk c ⟶ hoCat.mk b}
    (h : hoCat.homMk k.as ≫ l = 𝟙 _) (h' : IsIdRetractClass (l ≫ hoCat.homMk k.as))
    (hfin : ∀ (w : hoCat (Y.homSpace b c)) (s t : w ⟶ w), s ≫ t = 𝟙 w → t ≫ s = 𝟙 w) :
    (compRight hY a k).Full ∧ (compRight hY a k).Faithful :=
  have ⟨l', ε, ⟨η⟩, hε⟩ := isSplitInclusion_of_classes hY k h h' hfin
  full_faithful_compRight_of_retraction hY k l' η ε hε

/-- **Composition with a split projection first is fully faithful.** -/
theorem full_faithful_compLeft_of_classes (k : hoCat (Y.homSpace b c))
    {l : hoCat.mk c ⟶ hoCat.mk b}
    (h : l ≫ hoCat.homMk k.as = 𝟙 _) (h' : IsIdRetractClass (hoCat.homMk k.as ≫ l))
    (hfin : ∀ (w : hoCat (Y.homSpace b a)) (s t : w ⟶ w), s ≫ t = 𝟙 w → t ≫ s = 𝟙 w) :
    (compLeft hY a k).Full ∧ (compLeft hY a k).Faithful := by
  obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice l
  let l' := hoCat.mk p
  obtain ⟨η⟩ := nonempty_iso_of_homMk_eq hY (a := ((compFunctor hY c b c).obj (l', k)).as)
    (a' := Y.idHom c) ((homMk_compFunctor_obj hY l' k).trans (h.trans (hoCat.homMk_idHom c).symm))
  obtain ⟨R⟩ := nonempty_retract_of_isIdRetractClass h' (homMk_compFunctor_obj hY k l') hY
  obtain ⟨e⟩ := nonempty_compLeft_comp hY (d := a) l' k
  obtain ⟨e'⟩ := nonempty_compLeft_comp hY (d := a) k l'
  obtain ⟨uc⟩ := nonempty_compFunctor_leftUnit hY (a := c) (b := a)
  obtain ⟨ub⟩ := nonempty_compFunctor_leftUnit hY (a := b) (b := a)
  let F := fun {o o' : hoCat (Y.homSpace b b)} (g : o ⟶ o') =>
    ({ app := fun z => Prod.mkHom g (𝟙 z)
       naturality := fun _ _ f => Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
         ((Category.comp_id f).trans (Category.id_comp f).symm) } :
      Prod.sectR o (hoCat (Y.homSpace b a)) ⟶ Prod.sectR o' _)
  refine full_faithful_of_retraction_counit (S := compLeft hY a l')
    (e ≪≫ compLeftIso hY η a ≪≫ uc)
    (e'.hom ≫ Functor.whiskerRight (F R.i) _ ≫ ub.hom) fun x => ?_
  let z := (compLeft hY a k).obj x
  let G := compRight hY b (c := a) z
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hY
    (a := (G.obj ((compFunctor hY b c b).obj (k, l'))).as)
    (a' := (G.obj (hoCat.mk (Y.idHom b))).as) (by
      have hz : hoCat.homMk z.as = hoCat.homMk k.as ≫ hoCat.homMk x.as :=
        homMk_compFunctor_obj hY k x
      refine (homMk_compFunctor_obj hY _ z).trans (Eq.trans ?_
        (homMk_compFunctor_obj hY (hoCat.mk (Y.idHom b)) z).symm)
      refine Eq.trans ?_ ((congrArg (· ≫ hoCat.homMk z.as) (hoCat.homMk_idHom b)).trans
        (Category.id_comp _)).symm
      rw [homMk_compFunctor_obj hY k l', hz, Category.assoc]
      exact congrArg (hoCat.homMk k.as ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hoCat.homMk x.as) h).trans (Category.id_comp _))))
  have hG : IsIso (G.map R.i) :=
    ⟨⟨(R.map G).r, (R.map G).retract, (R.map G).r_comp_i_eq_id j (hfin _)⟩⟩
  exact IsIso.comp_isIso' (Iso.isIso_hom (e'.app _)) (IsIso.comp_isIso' hG
    (Iso.isIso_hom (ub.app _)))

end HigherFusion

end
