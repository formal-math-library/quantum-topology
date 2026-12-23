/-
Universal cocones along identifications of values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RestrictCocone
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadUniversal

/-!
# Universal cocones along identifications of values

A universal cocone for identified values gives, for the values themselves, fillings of cocones
and unique isomorphisms of fillings.

* `DiskFunctor.PathCocone.conjPostcomp`, `DiskFunctor.PathCocone.isoOfConj`: transported cocones
  with a functor out of the vertex, and isomorphisms of transported cocones.
* `DiskFunctor.LinearStructure.IsUniversal.exists_filler_of_conj`: fillings.
* `DiskFunctor.LinearStructure.IsUniversal.existsUnique_of_conj`: their isomorphisms.
-/

universe w vC uC

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  (V : {X : C // P X} → Cat.{w, w + 1}) (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X)) (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X)) {M : C}

namespace PathCocone

variable {E E' : Type (w + 1)} [Category.{w} E] [Category.{w} E']

/-- Transport and composition with a functor out of the vertex commute. -/
def conjPostcomp (G : F.PathCocone M E) (Φ : E ⥤ E') :
    (G.conj V i e hie hei).postcomp Φ ≅ (G.postcomp Φ).conj V i e hie hei :=
  isoMk (fun _ _ => Functor.associator _ _ _)
    (fun {X Y} a f' f w => NatTrans.ext (funext fun (x : V X) => by
      refine ((Category.id_comp _).trans
        (conjCell_hom_app V i e hei (postcompCocone G.cocone Φ) a f' f w x)).trans ?_
      change (Φ.map _ ≫ 𝟙 _) ≫ eqToHom _ =
        (Φ.map ((conjCell V i e hei G.cocone a f' f w).hom.app x) ≫ 𝟙 _) ≫ 𝟙 _
      rw [conjCell_hom_app]
      simp [Functor.map_comp, eqToHom_map]))
    fun X f g γ => NatTrans.ext (funext fun x => by
      change Φ.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Φ.map _
      rw [Category.comp_id, Category.id_comp]
      rfl)

variable {G G' : F.PathCocone M E}

/-- The component at a leg of an isomorphism of transported cocones, at the values. -/
def appOfConj (n : G.conj V i e hie hei ≅ G'.conj V i e hie hei) (X : {X : C // P X})
    (f : X.1 ⟶ M) : G.cocone.leg X f ≅ G'.cocone.leg X f :=
  eqToIso (congrArg (· ⋙ G.cocone.leg X f) (hei X)).symm ≪≫
    Functor.isoWhiskerLeft (e X) (appIso n X f) ≪≫
    eqToIso (congrArg (· ⋙ G'.cocone.leg X f) (hei X))

theorem appOfConj_app (n : G.conj V i e hie hei ≅ G'.conj V i e hie hei) (X : {X : C // P X})
    (f : X.1 ⟶ M) (x : V X) :
    (appOfConj V i e hie hei n X f).hom.app ((i X).obj x) = (n.hom.hom.app X f).app x := by
  refine (congrArg₂ (· ≫ ·) (app_eqToIso (congrArg (· ⋙ G.cocone.leg X f) (hei X)).symm _)
    (congrArg₂ (· ≫ ·) (app_of_eq (n.hom.hom.app X f) (obj_of_comp_eq_id (hie X) x))
      (app_eqToIso (congrArg (· ⋙ G'.cocone.leg X f) (hei X)) _))).trans ?_
  exact middle_paste _ _ _ _
where
  middle_paste {A : Type (w + 1)} [Category.{w} A] {a b c d : A} {η : a ⟶ b} (u : a = c)
      (u' : c = a) (v : b = d) (v' : d = b) :
      eqToHom u ≫ (eqToHom u' ≫ η ≫ eqToHom v) ≫ eqToHom v' = η := by
    subst u v
    simp

/-- An isomorphism of transported cocones comes from one of the cocones. -/
def isoOfConj (n : G.conj V i e hie hei ≅ G'.conj V i e hie hei) : G ≅ G' :=
  isoMk (appOfConj V i e hie hei n)
    (fun {X Y} a f' f w => NatTrans.ext (funext fun y => by
      obtain ⟨x, rfl⟩ : ∃ x, (i X).obj x = y :=
        ⟨(e X).obj y, obj_of_comp_eq_id (hei X) y⟩
      have key := NatTrans.congr_app (n.hom.hom.comm a f' f w) x
      change (n.hom.hom.app X f).app x ≫ (conjCell V i e hei G'.cocone a f' f w).hom.app x =
        (conjCell V i e hei G.cocone a f' f w).hom.app x ≫ (n.hom.hom.app Y f').app _ at key
      rw [conjCell_hom_app, conjCell_hom_app] at key
      change (appOfConj V i e hie hei n X f).hom.app _ ≫ (G'.cocone.cell a f' f w).hom.app _ =
        (G.cocone.cell a f' f w).hom.app _ ≫
          (appOfConj V i e hie hei n Y f').hom.app (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))
      rw [app_of_eq (appOfConj V i e hie hei n Y f').hom
        (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))).symm,
        appOfConj_app, appOfConj_app]
      exact natural_paste key))
    fun X {f g} γ => NatTrans.ext (funext fun y => by
      obtain ⟨x, rfl⟩ : ∃ x, (i X).obj x = y :=
        ⟨(e X).obj y, obj_of_comp_eq_id (hei X) y⟩
      refine (congrArg ((G.action.move X γ).app _ ≫ ·) (appOfConj_app V i e hie hei n X g x)).trans
        (Eq.trans ?_ (congrArg (· ≫ (G'.action.move X γ).app _)
          (appOfConj_app V i e hie hei n X f x).symm))
      exact NatTrans.congr_app (n.hom.move_comm X γ) x)
where
  natural_paste {A : Type (w + 1)} [Category.{w} A] {a a' p q p' q' : A} {η : a ⟶ a'}
      {c' : a' ⟶ q} {h' : q = q'} {c : a ⟶ p} {h : p = p'} {ζ : p' ⟶ q'}
      (key : η ≫ c' ≫ eqToHom h' = (c ≫ eqToHom h) ≫ ζ) :
      η ≫ c' = c ≫ eqToHom h ≫ ζ ≫ eqToHom h'.symm := by
    subst h h'
    simpa using key

/-- Equal functors out of the vertex give isomorphic cocones. -/
theorem eqToIso_postcomp_app (G : F.PathCocone M E) {Φ Φ' : E ⥤ E'} (h : Φ = Φ')
    (X : {X : C // P X}) (f : X.1 ⟶ M) (x : F.obj X) :
    ((eqToIso (congrArg G.postcomp h)).hom.hom.app X f).app x =
      eqToHom (congrArg (fun Φ : E ⥤ E' => Φ.obj ((G.cocone.leg X f).obj x)) h) := by
  subst h
  rfl

end PathCocone

namespace LinearStructure

open PathCocone

variable {V i e hie hei}

variable {k : Type w} [CommRing k] {L : (F.conj V i e hie hei).LinearStructure k}
  {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
  {D E' : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  {iD : D.carrier ⥤ A} {eD : A ⥤ D.carrier} (hD : iD ⋙ eD = 𝟭 D.carrier)
  (hD' : eD ⋙ iD = 𝟭 A)
  {j : E'.carrier ⥤ B} {q : B ⥤ E'.carrier} (hj : j ⋙ q = 𝟭 E'.carrier) (hq : q ⋙ j = 𝟭 B)
  {G : F.PathCocone M A}

include hq in
/-- A cocone with linear legs is filled through a universal cocone for identified values. -/
theorem IsUniversal.exists_filler_of_conj
    (hu : L.IsUniversal ((G.postcomp eD).conj V i e hie hei)) (H : F.PathCocone M B)
    (hH : ∀ X f, L.IsLinearLeg (E := E') (D := X) (i X ⋙ H.cocone.leg X f ⋙ q)) :
    ∃ Ψ : D ⟶ E', Nonempty (G.postcomp (eD ⋙ Ψ.functor ⋙ j) ≅ H) := by
  obtain ⟨Ψ, ⟨n⟩⟩ := hu.exists_factor E' ((H.postcomp q).conj V i e hie hei) hH
  let n' : (G.postcomp eD).postcomp Ψ.functor ≅ H.postcomp q :=
    isoOfConj V i e hie hei ((conjPostcomp V i e hie hei _ _).symm ≪≫ n)
  exact ⟨Ψ, ⟨(postcompComp G eD (Ψ.functor ⋙ j)).symm ≪≫
    (postcompComp (G.postcomp eD) Ψ.functor j).symm ≪≫ postcompMapIso n' j ≪≫
    postcompComp H q j ≪≫ eqToIso (congrArg H.postcomp hq) ≪≫ postcompId H⟩⟩

include hD hD' hj hq in
/-- An isomorphism of two fillings comes from a unique isomorphism of the functors. -/
theorem IsUniversal.existsUnique_of_conj
    (hu : L.IsUniversal ((G.postcomp eD).conj V i e hie hei)) {Φ Φ' : A ⥤ B} (Ψ Ψ' : D ⟶ E')
    (hΦ : Ψ.functor = iD ⋙ Φ ⋙ q) (hΦ' : Ψ'.functor = iD ⋙ Φ' ⋙ q)
    (ε : G.postcomp Φ ≅ G.postcomp Φ') :
    ∃! θ : Φ ≅ Φ', ∀ (X : {X : C // P X}) (f : X.1 ⟶ M) (y : F.obj X),
      θ.hom.app ((G.cocone.leg X f).obj y) = (ε.hom.hom.app X f).app y := by
  obtain ⟨fn, _, _, _⟩ := Ψ
  obtain ⟨fn', _, _, _⟩ := Ψ'
  subst hΦ hΦ'
  have he : ∀ Φ : A ⥤ B, eD ⋙ iD ⋙ Φ ⋙ q = Φ ⋙ q := fun Φ =>
    congrArg (fun Ξ => Ξ ⋙ Φ ⋙ q) hD'
  let α : ∀ Φ : A ⥤ B, ((G.postcomp eD).conj V i e hie hei).postcomp (iD ⋙ Φ ⋙ q) ≅
      ((G.postcomp Φ).postcomp q).conj V i e hie hei := fun Φ =>
    conjPostcomp V i e hie hei _ _ ≪≫ conjIso V i e hie hei
      (postcompComp G eD _ ≪≫ eqToIso (congrArg G.postcomp (he Φ)) ≪≫ (postcompComp G Φ q).symm)
  have hα : ∀ Φ X f x, ∃ p, ((α Φ).hom.hom.app X f).app x = eqToHom p := fun Φ X f x =>
    ⟨congrArg (fun Ξ : A ⥤ E'.carrier => Ξ.obj ((G.cocone.leg X f).obj ((i X).obj x))) (he Φ), by
      change 𝟙 _ ≫ 𝟙 _ ≫ ((eqToIso (congrArg G.postcomp (he Φ))).hom.hom.app X f).app _ ≫ 𝟙 _ = _
      rw [eqToIso_postcomp_app G (he Φ)]
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))⟩
  let ε₁ := α Φ ≪≫ conjIso V i e hie hei (postcompMapIso ε q) ≪≫ (α Φ').symm
  have hε₁ : ∀ X f x, ∃ p p', (ε₁.hom.hom.app X f).app x =
      eqToHom p ≫ q.map ((ε.hom.hom.app X f).app ((i X).obj x)) ≫ eqToHom p' := fun X f x => by
    obtain ⟨p, hp⟩ := hα Φ X f x
    obtain ⟨p', hp'⟩ := hα Φ' X f x
    refine ⟨p, p'.symm, congrArg₂ (· ≫ ·) hp (congrArg₂ (· ≫ ·) rfl ?_)⟩
    refine Iso.inv_ext (f := (appIso (α Φ') X f).app x) ?_
    change ((α Φ').hom.hom.app X f).app x ≫ _ = 𝟙 _
    rw [hp']
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hiD : iD.IsEquivalence :=
    (CategoryTheory.Equivalence.mk iD eD (eqToIso hD.symm) (eqToIso hD')).isEquivalence_functor
  have hqe : q.IsEquivalence :=
    (CategoryTheory.Equivalence.mk q j (eqToIso hq.symm) (eqToIso hj)).isEquivalence_functor
  let W := (Functor.whiskeringLeft D.carrier A E'.carrier).obj iD
  let R := (Functor.whiskeringRight A B E'.carrier).obj q
  have key : ∀ θ : Φ ≅ Φ', (∀ X f y, θ.hom.app ((G.cocone.leg X f).obj y) =
        (ε.hom.hom.app X f).app y) ↔
      ∀ X f x, (W.mapIso (R.mapIso θ)).hom.app
        (((((G.postcomp eD).conj V i e hie hei)).cocone.leg X f).obj x) =
          (ε₁.hom.hom.app X f).app x := fun θ => by
    have hθ : ∀ z, ∃ p p', q.map (θ.hom.app (iD.obj (eD.obj z))) =
        eqToHom p ≫ q.map (θ.hom.app z) ≫ eqToHom p' := fun z =>
      ⟨congrArg (fun z => q.obj (Φ.obj z)) (obj_of_comp_eq_id hD' z),
        congrArg (fun z => q.obj (Φ'.obj z)) (obj_of_comp_eq_id hD' z).symm, by
        rw [app_of_eq θ.hom (obj_of_comp_eq_id hD' z)]
        simp [eqToHom_map]⟩
    refine forall_congr' fun X => forall_congr' fun f => ⟨fun h x => ?_, fun h y => ?_⟩
    · obtain ⟨p, p', hp⟩ := hθ ((G.cocone.leg X f).obj ((i X).obj x))
      obtain ⟨r, r', hr⟩ := hε₁ X f x
      refine Eq.trans hp (Eq.trans ?_ hr.symm)
      rw [h]
      rfl
    · obtain ⟨x, rfl⟩ : ∃ x, (i X).obj x = y :=
        ⟨(e X).obj y, obj_of_comp_eq_id (hei X) y⟩
      obtain ⟨p, p', hp⟩ := hθ ((G.cocone.leg X f).obj ((i X).obj x))
      obtain ⟨r, r', hr⟩ := hε₁ X f x
      refine q.map_injective ?_
      exact (cancel_epi (eqToHom p)).1 ((cancel_mono (eqToHom p')).1
        (((Category.assoc _ _ _).trans (hp.symm.trans ((h x).trans hr))).trans
          (Category.assoc _ _ _).symm))
  obtain ⟨η, hη, hu'⟩ := hu.existsUnique E' ⟨iD ⋙ Φ ⋙ q⟩ ⟨iD ⋙ Φ' ⋙ q⟩ ε₁
  obtain ⟨τ, rfl⟩ : ∃ τ, W.mapIso τ = η := ⟨W.preimageIso η, Iso.ext (W.map_preimage η.hom)⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, R.mapIso θ = τ := ⟨R.preimageIso τ, Iso.ext (R.map_preimage τ.hom)⟩
  exact ⟨θ, (key θ).2 hη, fun θ' h => Iso.ext (R.map_injective (W.map_injective
    (congrArg Iso.hom (hu' (W.mapIso (R.mapIso θ')) ((key θ').1 h)))))⟩

end LinearStructure

end FactorizationHomology.Bridge.DiskFunctor

end
