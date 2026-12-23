/-
The values at the members classify the cocones that only see some small members of a family.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FamilyColimit
import Canon.Bridge.Proofs.FactorizationHomology.Families.Subfamily

/-!
# Cocones that only see some members

* `FamPseudo.exists_factor_selected`, `FamPseudo.existsUnique_iso_selected`: at any family of
  surfaces, cocones that only see some small members factor uniquely through the values at the
  members.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)
  {X : SurfFam.{w}} (m : ∀ l, V.Member (X.2 l)) {n : ℕ} {ι : Fin n → Fin X.1}
  (hι : Function.Injective ι)

/-- The coordinates with the given indices. -/
abbrev subEval : (valueFam m).total ⥤ (valueFam (X := subFam X ι) fun l => m (ι l)).total :=
  Pi.comap (fun l => (valueFam m).cat l) ι

/-- The cocone of the members, on the family of some of them. -/
def subCoconeIso :
    ((familyCocone m).postcomp (subEval m (ι := ι))).precomp (subIn hι) ≅
      familyCocone (X := subFam X ι) fun l => m (ι l) :=
  DiskFunctor.PathCocone.piIso fun l =>
    DiskFunctor.PathCocone.isoMk
        (G := (((familyCocone m).postcomp (subEval m (ι := ι))).precomp (subIn hι)).postcomp
          (Pi.eval _ l))
        (G' := ((m (ι l)).lift.precomp (inertHom X (ι l))).precomp (subIn hι))
        (fun _ _ => NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun _ _ _ _ => NatTrans.ext (funext fun _ => (Category.id_comp _).trans
          (((Category.comp_id _).trans (Category.comp_id _)).trans
            (Category.comp_id _)).symm))
        (fun _ _ _ _ => NatTrans.ext (funext fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)) ≪≫
      (DiskFunctor.PathCocone.precompComp (m (ι l)).lift (subIn hι) (inertHom X (ι l))
        (inertHom (subFam X ι) l) (subIn_comp_inertHom hι l)).symm

variable {E : Pr.{w, w, w + 1} k}

/-- A leg after a functor of some members only sees what is sent to them. -/
theorem isMultiOn_leg_postcomp {G : (valueFam m).total ⥤ E.carrier} {S : Fin X.1 → Prop}
    (hG : IsMultiOn S G) (D : DiskFam.{w}) (f : D.1 ⟶ X) :
    IsMultiOn (pullProp f S) (((familyCocone m).postcomp G).cocone.leg D f) := by
  obtain ⟨g, hi, ⟨e⟩⟩ := exists_iso_functor (A := V.obj D) (T := valueFam m)
    (OperadicNerve.Fam.Hom.index (X := D.1) (Y := X) f)
    ((familyCocone m).cocone.leg D f) (isMultiOn_familyCocone m D f)
  exact (hG.comp g fun i => (iff_of_eq rfl).trans
    (exists_congr fun l => and_congr_left fun _ => iff_of_eq (congrArg (· = some l)
      (congrFun hi i).symm))).of_iso (Functor.isoWhiskerRight e G)

include hι in
/-- A functor of some members after the coordinates only sees them. -/
theorem isMultiOn_subEval_comp
    {G : (valueFam (X := subFam X ι) fun l => m (ι l)).total ⥤ E.carrier}
    (hG : IsCocontinuousMultilinear k G) :
    IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) (subEval m ⋙ G) := by
  have h : IsMultiOn (fun _ => True) G :=
    ⟨PrOp.Fam.Hom.ofMulti G hG, fun _ => iff_of_true rfl trivial, ⟨Iso.refl _⟩⟩
  let g := selectCats (X := valueFam m) (Y := valueFam (X := subFam X ι) fun l => m (ι l))
    (subIndex hι) ι (fun l => (subIndex_eq_some hι).2 rfl)
    (fun _ _ _ h h' => ((subIndex_eq_some hι).1 h).symm.trans ((subIndex_eq_some hι).1 h'))
    fun _ => rfl
  exact (h.comp g fun i => ⟨fun ⟨l, hl⟩ => ⟨l, (subIndex_eq_some hι).2 hl, trivial⟩,
    fun ⟨l, hl, _⟩ => ⟨l, (subIndex_eq_some hι).1 hl⟩⟩).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

include hι in
/-- A functor of some members is a multilinear functor of their coordinates. -/
theorem exists_subEval_iso {G : (valueFam m).total ⥤ E.carrier}
    (hG : IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) G) :
    ∃ G₁ : (valueFam (X := subFam X ι) fun l => m (ι l)).total ⥤ E.carrier,
      IsCocontinuousMultilinear k G₁ ∧ Nonempty (subEval m ⋙ G₁ ≅ G) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := hG
  obtain ⟨G₀, hG₀, hGeq⟩ := exists_coord g rfl (0 : Fin 1)
  have hr : ∀ i : {i : Fin X.1 // PrOp.Fam.Hom.index g i = some (0 : Fin 1)}, ∃ l, ι l = i.1 :=
    fun i => (hg i.1).1 i.2
  choose r hr using hr
  let σ : Fin n ≃ {i : Fin X.1 // PrOp.Fam.Hom.index g i = some (0 : Fin 1)} :=
    Equiv.ofBijective (fun l => ⟨ι l, (hg (ι l)).2 ⟨l, rfl⟩⟩)
      ⟨fun _ _ h => hι (congrArg Subtype.val h), fun i => ⟨r i, Subtype.ext (hr i)⟩⟩
  let A := fun i : {i : Fin X.1 // PrOp.Fam.Hom.index g i = some (0 : Fin 1)} =>
    (valueFam m).cat i.1
  let Q := Pi.equivalenceOfEquiv A σ
  let G₁ := Q.functor ⋙ G₀
  have c : Pi.comap A σ ⋙ G₁ ≅ G₀ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Q.counitIso G₀ ≪≫
      Functor.leftUnitor _
  have ht : IsTested (piTests fun l => idTests (m (ι l)).value) G₁ :=
    (isTested_comap_iff σ (𝔸 := A) fun i => idTests (m i.1).value).2
      (((isTested_multi_iff (C := fun i : {i : Fin X.1 //
        PrOp.Fam.Hom.index g i = some (0 : Fin 1)} => (m i.1).value)).2 hG₀).of_iso c.symm)
  exact ⟨G₁, (isTested_multi_iff (C := fun l => (m (ι l)).value)).1 ht,
    ⟨Functor.isoWhiskerLeft (Pi.comap (fun i => (valueFam m).cat i) Subtype.val) c ≪≫
      eqToIso hGeq.symm ≪≫ e⟩⟩

include hV hι in
/-- Cocones that only see some small members factor through the values at the members. -/
theorem exists_factor_selected [∀ l, Small.{w} (X.2 (ι l))]
    (H : V.diskFunctor.PathCocone X E.carrier)
    (hH : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X),
      IsMultiOn (pullProp f fun i : Fin X.1 => i ∈ Set.range ι) (H.cocone.leg D f)) :
    ∃ G : (valueFam m).total ⥤ E.carrier, IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) G ∧
      Nonempty ((familyCocone m).postcomp G ≅ H) := by
  have : ∀ l, Small.{w} ((subFam X ι).2 l) := fun l => inferInstanceAs (Small.{w} (X.2 (ι l)))
  obtain ⟨G₁, hG₁, ⟨i₁⟩⟩ := exists_factor_family (X := subFam X ι) hV (fun l => m (ι l))
    (H.precomp (subIn hι)) fun D f => (hH D (f ≫ subIn hι)).congr fun a => by
      simp only [pullProp, OperadicNerve.Fam.Hom.index_comp, Option.bind_eq_some_iff, index_subIn]
      exact ⟨fun ⟨_, ⟨b, hb, _⟩, _⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨_, ⟨b, hb, rfl⟩, b, rfl⟩⟩
  let G := subEval m ⋙ G₁
  have hG : IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) G := isMultiOn_subEval_comp m hι hG₁
  let K := (familyCocone m).postcomp G
  let i₂ : K.precomp (subIn hι) ≅ H.precomp (subIn hι) :=
    DiskFunctor.PathCocone.precompMapIso
        (DiskFunctor.PathCocone.postcompComp (familyCocone m) (subEval m) G₁).symm (subIn hι) ≪≫
      (DiskFunctor.PathCocone.postcompPrecomp _ _ _) ≪≫
      DiskFunctor.PathCocone.postcompMapIso (subCoconeIso m hι) G₁ ≪≫ i₁
  exact ⟨G, hG, ⟨(restrictIso hV _ K fun D f => isMultiOn_leg_postcomp m hG D f).symm ≪≫
    DiskFunctor.PathCocone.precompComp K (subOut hι) (subIn hι) _ (subOut_comp_subIn hι) ≪≫
    DiskFunctor.PathCocone.precompMapIso i₂ (subOut hι) ≪≫
    (DiskFunctor.PathCocone.precompComp H (subOut hι) (subIn hι) _ (subOut_comp_subIn hι)).symm ≪≫
    restrictIso hV _ H hH⟩⟩

include hV hι in
/-- The comparisons of two functors of some small members with the same cocone are unique. -/
theorem existsUnique_iso_selected [∀ l, Small.{w} (X.2 (ι l))]
    {G G' : (valueFam m).total ⥤ E.carrier} (hG : IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) G)
    (hG' : IsMultiOn (fun i : Fin X.1 => i ∈ Set.range ι) G')
    (e : (familyCocone m).postcomp G ≅ (familyCocone m).postcomp G') :
    ∃! θ : G ≅ G', ∀ D f x,
      θ.hom.app (((familyCocone m).cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  have : ∀ l, Small.{w} ((subFam X ι).2 l) := fun l => inferInstanceAs (Small.{w} (X.2 (ι l)))
  obtain ⟨G₁, hG₁, ⟨i⟩⟩ := exists_subEval_iso m hι hG
  obtain ⟨G₁', hG₁', ⟨i'⟩⟩ := exists_subEval_iso m hι hG'
  let P := subEval m (ι := ι)
  have : P.Full := full_comap hι
  have hP : Function.Surjective P.obj := surjective_comap hι fun l => nonempty_carrier (m l).value
  let c {G₀ : (valueFam m).total ⥤ E.carrier}
      {G₁ : (valueFam (X := subFam X ι) fun l => m (ι l)).total ⥤ E.carrier} (i : P ⋙ G₁ ≅ G₀) :=
    (DiskFunctor.PathCocone.postcompMapIso (subCoconeIso m hι) G₁).symm ≪≫
      (DiskFunctor.PathCocone.postcompPrecomp _ _ _).symm ≪≫
      DiskFunctor.PathCocone.precompMapIso
        (DiskFunctor.PathCocone.postcompComp (familyCocone m) P G₁ ≪≫
          DiskFunctor.PathCocone.whiskerIso (familyCocone m) i) (subIn hι)
  let e₁ := c i ≪≫ DiskFunctor.PathCocone.precompMapIso e (subIn hι) ≪≫ (c i').symm
  obtain ⟨θ₁, hθ₁, huniq⟩ :=
    existsUnique_iso_family (X := subFam X ι) hV (fun l => m (ι l)) hG₁ hG₁' e₁
  let δ (D : DiskFam.{w}) (g : D.1 ⟶ subFam X ι) :=
    DiskFunctor.PathCocone.appIso (subCoconeIso m hι) D g
  have key : ∀ (η : G₁ ⟶ G₁') (D : DiskFam.{w}) (g : D.1 ⟶ subFam X ι) (x),
      η.app (((familyCocone (X := subFam X ι) fun l => m (ι l)).cocone.leg D g).obj x) =
          (e₁.hom.hom.app D g).app x ↔
        i.inv.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x) ≫
            η.app (P.obj (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x)) ≫
          i'.hom.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x) =
            (e.hom.hom.app D (g ≫ subIn hι)).app x := fun η D g x =>
    transfer_iff (G₁.mapIso ((δ D g).app x)) (G₁'.mapIso ((δ D g).app x))
      (η.naturality ((δ D g).app x).hom)
      (i.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x))
      (i'.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x))
      (iso_paste (G₁.mapIso ((δ D g).app x)) (G₁'.mapIso ((δ D g).app x))
        (i.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x))
        (i'.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x)))
  have hall : ∀ (θ : G ≅ G'), (∀ D g x,
      θ.hom.app (((familyCocone m).cocone.leg D (g ≫ subIn hι)).obj x) =
        (e.hom.hom.app D (g ≫ subIn hι)).app x) → ∀ D f x,
      θ.hom.app (((familyCocone m).cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
    intro θ h D f x
    have hw : (DiskFunctor.PathCocone.whiskerIso (familyCocone m) θ).hom = e.hom :=
      cocone_ext_restrict hV (isMultiOn_leg_postcomp m hG) fun D f => by
        rw [← subOut_comp_subIn hι, ← Category.assoc]
        exact NatTrans.ext (funext (h D (f ≫ subOut hι)))
    exact congrArg (fun t : (familyCocone m).postcomp G ⟶ (familyCocone m).postcomp G' =>
      (t.hom.app D f).app x) hw
  refine ⟨i.symm ≪≫ Functor.isoWhiskerLeft P θ₁ ≪≫ i',
    hall _ fun D g x => (key θ₁.hom D g x).1 (hθ₁ D g x), fun θ' hθ' => ?_⟩
  obtain ⟨η, hη⟩ := (bijective_whiskerLeft_of_full P hP G₁ G₁').2 (i.hom ≫ θ'.hom ≫ i'.inv)
  have hη' : θ'.hom = i.inv ≫ Functor.whiskerLeft P η ≫ i'.hom := by
    rw [show Functor.whiskerLeft P η = _ from hη]
    simp
  have : IsIso η := by
    have : ∀ y, IsIso (η.app y) := fun y => by
      obtain ⟨x, rfl⟩ := hP y
      rw [show η.app (P.obj x) = _ from NatTrans.congr_app hη x]
      infer_instance
    exact NatIso.isIso_of_isIso_app η
  have h₁ : asIso η = θ₁ := huniq (asIso η) fun D g x =>
    (key η D g x).2 ((NatTrans.congr_app hη' _).symm.trans (hθ' D _ x))
  refine Iso.ext (hη'.trans ?_)
  rw [show η = θ₁.hom from congrArg Iso.hom h₁]
  rfl
where
  transfer_iff {A : Type (w + 1)} [Category.{w} A] {p p' y y' z z' : A} {f : p ⟶ p'}
      {f₀ : y ⟶ y'} {η : z ⟶ z'} {t : z ⟶ z'} (u : p ≅ z) (u' : p' ≅ z')
      (hn : u.hom ≫ η = f ≫ u'.hom) (i : p ≅ y) (i' : p' ≅ y')
      (ht : t = (u.inv ≫ i.hom) ≫ f₀ ≫ i'.inv ≫ u'.hom) :
      η = t ↔ i.inv ≫ f ≫ i'.hom = f₀ := by
    subst ht
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv, ← cancel_epi u.hom, hn, ← cancel_mono u'.inv]
    simp
  iso_paste {A : Type (w + 1)} [Category.{w} A] {p p' y y' z z' : A} {f₀ : y ⟶ y'} (u : p ≅ z)
      (u' : p' ≅ z') (i : p ≅ y) (i' : p' ≅ y') :
      (u.inv ≫ 𝟙 p ≫ 𝟙 p ≫ i.hom) ≫ f₀ ≫ ((i'.inv ≫ 𝟙 p') ≫ 𝟙 p') ≫ u'.hom =
        (u.inv ≫ i.hom) ≫ f₀ ≫ i'.inv ≫ u'.hom := by
    simp

end FamPseudo

end FactorizationHomology.Bridge

end
