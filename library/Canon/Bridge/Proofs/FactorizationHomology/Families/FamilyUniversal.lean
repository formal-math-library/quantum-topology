/-
The values at the members give values at every family of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.AllMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Families.AssembleTaut
import Canon.Bridge.Proofs.FactorizationHomology.Families.CoordinateColimit
import Canon.Bridge.Proofs.FactorizationHomology.Families.Replace

/-!
# Universal cocones at families of surfaces

* `DiskFunctor.PathCocone.existsUnique_of_iso`: unique comparisons pass along isomorphic cocones.
* `FamPseudo.exists_pick`: at every family of surfaces the values at the members, with the cocone
  of the members, classify the cocones whose legs are functors of several variables.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface Canon.PresentableLinearCategory

namespace DiskFunctor.PathCocone

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {M : C} {A B : Type*} [Category A] [Category B]

/-- Unique comparisons pass along isomorphic cocones. -/
theorem existsUnique_of_iso {G G' : F.PathCocone M A} (i : G ≅ G') {Φ Φ' : A ⥤ B}
    (e : G.postcomp Φ ≅ G.postcomp Φ')
    (h : ∀ e' : G'.postcomp Φ ≅ G'.postcomp Φ', ∃! θ : Φ ≅ Φ', ∀ D f x,
      θ.hom.app ((G'.cocone.leg D f).obj x) = (e'.hom.hom.app D f).app x) :
    ∃! θ : Φ ≅ Φ', ∀ D f x, θ.hom.app ((G.cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  obtain ⟨θ, hθ, hu⟩ := h ((postcompMapIso i Φ).symm ≪≫ e ≪≫ postcompMapIso i Φ')
  refine ⟨θ, fun D f x => ?_, fun θ' hθ' => hu θ' fun D f x => ?_⟩
  · exact to_source (Φ.mapIso ((appIso i D f).app x)) (Φ'.mapIso ((appIso i D f).app x))
      (θ.hom.naturality ((appIso i D f).hom.app x)) (hθ D f x)
  · exact to_target (Φ.mapIso ((appIso i D f).app x)) (Φ'.mapIso ((appIso i D f).app x))
      (θ'.hom.naturality ((appIso i D f).hom.app x)) (hθ' D f x)
where
  to_source {a a' b b' : B} {t : a ⟶ a'} {t' : b ⟶ b'} {e : a ⟶ a'} (u : a ≅ b) (u' : a' ≅ b')
      (hn : u.hom ≫ t' = t ≫ u'.hom) (h : t' = u.inv ≫ e ≫ u'.hom) : t = e := by
    subst h
    simpa using hn.symm
  to_target {a a' b b' : B} {t : a ⟶ a'} {t' : b ⟶ b'} {e : a ⟶ a'} (u : a ≅ b) (u' : a' ≅ b')
      (hn : u.hom ≫ t' = t ≫ u'.hom) (h : t = e) : t' = u.inv ≫ e ≫ u'.hom := by
    subst h
    rw [← cancel_epi u.hom, hn, Iso.hom_inv_id_assoc]

end DiskFunctor.PathCocone

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)
  {X : SurfFam.{w}} (m : ∀ l, V.Member (X.2 l))

/-- A cocone composed with a functor, taken to all families. -/
def famPostcompIso (G : V.diskFunctor.PathCocone X (valueFam m).total) {E : Type (w + 1)}
    [Category.{w} E] (Φ : (valueFam m).total ⥤ E) :
    V.famCocone' ((V.wideCocone G).postcomp Φ) ≅ G.postcomp Φ :=
  DiskFunctor.PathCocone.isoMk (fun _ _ => Iso.refl _)
    (fun _ _ _ _ => (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Functor.whiskerLeft_id' _).symm)))
    fun D {_ _} γ => (Category.comp_id _).trans
      ((congrArg (fun t => Functor.whiskerRight (G.action.move D t) Φ)
        (mk_famPath_widePath γ)).trans (Category.id_comp _).symm)

include hV in
/-- At every family of surfaces the values at the members classify the cocones whose legs are
functors of several variables, with a cocone isomorphic to that of the members. -/
theorem exists_pick :
    ∃ p : V.toOn.Pick IsLargeSurface.{w + 1, w} ⟨X⟩ fun l => (m l).value,
      Nonempty (V.famCocone' p.col ≅ familyCocone m) := by
  have hg : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X), ∃ g : V.obj D ⟶ valueFam m,
      PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index (X := D.1) (Y := X) f ∧
        Nonempty (PrOp.Fam.Hom.functor g ≅ (familyCocone m).cocone.leg D f) := fun D f =>
    exists_iso_functor (A := V.obj D) (T := valueFam m)
      (OperadicNerve.Fam.Hom.index (X := D.1) (Y := X) f) ((familyCocone m).cocone.leg D f)
      (isMultiOn_familyCocone m D f)
  choose g hgi hge using hg
  let e D f : PrOp.Fam.Hom.functor (g D f) ≅ (familyCocone m).cocone.leg D f := (hge D f).some
  let R : V.diskFunctor.PathCocone X (valueFam m).total :=
    DiskFunctor.PathCocone.replace (familyCocone m) e
  let iR : R ≅ familyCocone m := DiskFunctor.PathCocone.replaceIso (familyCocone m) e
  have hout : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.1 → Option (Fin Y.1)),
      FamPseudoOn.IsAdmissible (Q := surfClass.{w}) IsLargeSurface.{w + 1, w} ⟨X⟩ α →
      ∀ G : V.toOn.diskFunctor.PathCocone ⟨X⟩ Y.total, V.toOn.HasMultiLegs α G →
        Nonempty (V.toOn.Factor (Y := valueFam m) (V.wideCocone R) α G) := fun Y α hα G hG => by
    have hH : ∀ j (D : DiskFam.{w}) (f : D.1 ⟶ X),
        IsMultiOn (pullProp f fun l => α l = some j)
          (((V.famCocone' G).postcomp (Pi.eval (fun j => Y.cat j) j)).cocone.leg D f) :=
      fun j D f => by
        obtain ⟨h, hi, hf⟩ := hG (wideOf D) (wideHom f)
        exact ((isMultiOn_coord h j).of_iso (Functor.isoWhiskerRight (eqToIso hf) _)).congr
          fun i => (iff_of_eq (congrArg (· = some j) (congrFun hi i))).trans
            Option.bind_eq_some_iff
    have hc : ∀ j, (∀ l, α l = some j → Small.{w} (X.2 l)) ∨ IsZeroCat (Y.2 j).carrier :=
      fun j => (em (∀ l, α l = some j → Small.{w} (X.2 l))).imp_right fun h => by
        obtain ⟨l, hl⟩ := not_forall.1 h
        obtain ⟨hl, hl'⟩ := Classical.not_imp.1 hl
        exact hα l j hl fun hs => hl' hs
    choose G₁ hG₁ hi using fun j =>
      exists_factor_coord hV m (hc j) ((V.famCocone' G).postcomp (Pi.eval _ j)) (hH j)
    obtain ⟨h, hhi, ⟨eh⟩⟩ := exists_iso_functor (A := valueFam m) (T := Y) α (Functor.pi' G₁) hG₁
    let i₁ : (familyCocone m).postcomp (Functor.pi' G₁) ≅ V.famCocone' G :=
      DiskFunctor.PathCocone.piIso (fun j => DiskFunctor.PathCocone.postcompComp _ _ _ ≪≫
          DiskFunctor.PathCocone.whiskerIso (familyCocone m)
            (NatIso.ofComponents (fun _ => Iso.refl _)
              fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
                Functor.pi' G₁ ⋙ Pi.eval _ j ≅ G₁ j) ≪≫ (hi j).some) ≪≫
        (DiskFunctor.PathCocone.piIso fun j => Iso.refl _).symm
    exact ⟨⟨h, hhi, wideIso (famPostcompIso m R (PrOp.Fam.Hom.functor h) ≪≫
      DiskFunctor.PathCocone.postcompMapIso iR (PrOp.Fam.Hom.functor h) ≪≫
        DiskFunctor.PathCocone.whiskerIso (familyCocone m) eh ≪≫ i₁)⟩⟩
  refine ⟨{ col := V.wideCocone R
            hasMultiLegs := fun D d => ⟨g (famOf D) d.1,
              (hgi (famOf D) d.1).trans (funext fun i => (Option.bind_fun_some _).symm), rfl⟩
            out := fun Y α hα G hG => (hout Y α hα G hG).some
            existsUnique := fun Y α hα h h' hi hi' e' => ?_
            isZeroCat := fun i => (m i).isZeroCat }, ⟨famWideIso R ≪≫ iR⟩⟩
  let Φ := PrOp.Fam.Hom.functor h
  let Φ' := PrOp.Fam.Hom.functor h'
  let e₁ : R.postcomp Φ ≅ R.postcomp Φ' :=
    (famPostcompIso m R Φ).symm ≪≫ famIso e' ≪≫ famPostcompIso m R Φ'
  obtain ⟨θ, hθ, hu⟩ := DiskFunctor.PathCocone.existsUnique_of_iso iR e₁ (Φ := Φ) (Φ' := Φ')
    fun e₂ => existsUnique_pi fun j => by
      have hS : ∀ l, PrOp.Fam.Hom.index h l = some j ↔ α l = some j := fun l => by rw [hi]
      have hS' : ∀ l, PrOp.Fam.Hom.index h' l = some j ↔ α l = some j := fun l => by rw [hi']
      refine existsUnique_iso_coord hV m (S := fun l => α l = some j) ?_
        ((isMultiOn_coord h j).congr hS) ((isMultiOn_coord h' j).congr hS')
        ((DiskFunctor.PathCocone.postcompComp _ _ _).symm ≪≫
          DiskFunctor.PathCocone.postcompMapIso e₂ (Pi.eval _ j) ≪≫
            DiskFunctor.PathCocone.postcompComp _ _ _)
      exact (em (∀ l, α l = some j → Small.{w} (X.2 l))).imp_right fun hn => by
        obtain ⟨l, hl⟩ := not_forall.1 hn
        obtain ⟨hl, hl'⟩ := Classical.not_imp.1 hl
        exact hα l j hl fun hs => hl' hs
  refine ⟨θ, fun D d x => (hθ (famOf D) d.1 x).trans ((Category.id_comp _).trans
    (Category.comp_id _)), fun θ' hθ' => hu θ' fun D f x =>
      (hθ' (wideOf D) (wideHom f) x).trans ((Category.id_comp _).trans
        (Category.comp_id _)).symm⟩
where
  existsUnique_pi {Y : PrOp.Fam.{w} k} {Φ Φ' : (valueFam m).total ⥤ Y.total}
      {e : (familyCocone m).postcomp Φ ≅ (familyCocone m).postcomp Φ'}
      (h : ∀ j, ∃! θ : Φ ⋙ Pi.eval (fun j => Y.cat j) j ≅ Φ' ⋙ Pi.eval (fun j => Y.cat j) j,
        ∀ D f x, θ.hom.app (((familyCocone m).cocone.leg D f).obj x) =
          (((DiskFunctor.PathCocone.postcompComp (familyCocone m) Φ (Pi.eval _ j)).symm ≪≫
            DiskFunctor.PathCocone.postcompMapIso e (Pi.eval _ j) ≪≫
              DiskFunctor.PathCocone.postcompComp (familyCocone m) Φ' (Pi.eval _ j)).hom.hom.app
                D f).app x) :
      ∃! θ : Φ ≅ Φ', ∀ D f x, θ.hom.app (((familyCocone m).cocone.leg D f).obj x) =
        (e.hom.hom.app D f).app x := by
    choose θ hθ hu using h
    refine ⟨NatIso.ofComponents (fun x => Pi.isoMk fun j => (θ j).app x)
      (fun u => funext fun j => (θ j).hom.naturality u), fun D f x => funext fun j =>
        (hθ j D f x).trans ((Category.id_comp _).trans (Category.comp_id _)), fun θ' hθ' => ?_⟩
    refine Iso.ext (NatTrans.ext (funext fun x => funext fun j => ?_))
    exact congrArg (fun t : Φ ⋙ Pi.eval (fun j => Y.cat j) j ≅
        Φ' ⋙ Pi.eval (fun j => Y.cat j) j => t.hom.app x)
      (hu j (Functor.isoWhiskerRight θ' _) fun D f x => (congrFun (hθ' D f x) j).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)

end FamPseudo

end FactorizationHomology.Bridge

end
