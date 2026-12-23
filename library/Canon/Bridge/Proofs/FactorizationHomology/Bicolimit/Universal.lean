import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Presentation
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Total

/-!
# The universal property of a presented cocone

A cocone on a diagram of presentable linear categories whose apex is presented on the generators
of the diagram, with the arrows inverted, is a bicolimit.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

/-- Conjugates of a commuting square by isomorphisms commute. -/
theorem conj_square {C C' : Type*} [Category C] [Category C'] (φ φ' : C ⥤ C') {x x' z z' : C}
    (a : x ≅ x') (b : z ≅ z') (g : x ⟶ z) (cx : φ.obj x ≅ φ'.obj x) (cz : φ.obj z ≅ φ'.obj z)
    (h : φ.map g ≫ cz.hom = cx.hom ≫ φ'.map g) (g' : x' ⟶ z') (hg : a.hom ≫ g' = g ≫ b.hom) :
    φ.map g' ≫ ((φ.mapIso b).symm ≪≫ cz ≪≫ φ'.mapIso b).hom =
      ((φ.mapIso a).symm ≪≫ cx ≪≫ φ'.mapIso a).hom ≫ φ'.map g' := by
  obtain rfl : g' = a.inv ≫ g ≫ b.hom := by rw [← hg, Iso.inv_hom_id_assoc]
  simp [reassoc_of% h]

/-- An isomorphism conjugated by another one, precomposed with it. -/
theorem conj_cancel {C C' : Type*} [Category C] [Category C'] (φ φ' : C ⥤ C') {x x' : C}
    (a : x ≅ x') (cx : φ.obj x ≅ φ'.obj x) :
    φ.map a.hom ≫ ((φ.mapIso a).symm ≪≫ cx ≪≫ φ'.mapIso a).hom = cx.hom ≫ φ'.map a.hom := by
  simp

/-- A square moved along an isomorphism. -/
theorem inv_comp_square {C C' : Type*} [Category C] [Category C'] (φ φ' : C ⥤ C') {x' x z : C}
    (n : x' ≅ x) (g : x' ⟶ z) (cx' : φ.obj x' ⟶ φ'.obj x') (cx : φ.obj x ⟶ φ'.obj x)
    (cz : φ.obj z ⟶ φ'.obj z) (e : cx' ≫ φ'.map n.hom = φ.map n.hom ≫ cx)
    (e' : φ.map g ≫ cz = cx' ≫ φ'.map g) :
    φ.map (n.inv ≫ g) ≫ cz = cx ≫ φ'.map (n.inv ≫ g) := by
  rw [← cancel_epi (φ.map n.hom), ← reassoc_of% e, ← φ.map_comp_assoc, ← φ'.map_comp]
  simpa using e'

/-- A square extended by two isomorphisms. -/
theorem mapIso_trans_square {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C')
    {x x' z z' : C} {p q : C'} (a : x ≅ x') (b : z ≅ z') (eb : G.obj x' ≅ p) (ec : G.obj z' ≅ q)
    {s : x ⟶ z} {g : x' ⟶ z'} {t : p ⟶ q} (e : s ≫ b.hom = a.hom ≫ g)
    (e' : G.map g ≫ ec.hom = eb.hom ≫ t) :
    G.map s ≫ (G.mapIso b ≪≫ ec).hom = (G.mapIso a ≪≫ eb).hom ≫ t := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← e']
  simp only [← Category.assoc, ← G.map_comp, e]

/-- The compatibility of a factorisation with an arrow. -/
theorem factor_square {C C' : Type*} [Category C] [Category C'] (G : C ⥤ C')
    {sx sb sc yb yc : C} {tb tx tc : C'} {n : sx ⟶ sb} {s : sx ⟶ sc} {ib : sb ⟶ yb}
    {ic : sc ⟶ yc} {g : yb ⟶ yc} {eb : G.obj yb ⟶ tb} {ec : G.obj yc ⟶ tc}
    {εb : G.obj sb ⟶ tb} {εc : G.obj sc ⟶ tc} {εx : G.obj sx ⟶ tx} (tn : tx ≅ tb) (ta : tx ≅ tc)
    (h₁ : n ≫ ib ≫ g = s ≫ ic) (h₂ : G.map g ≫ ec = eb ≫ tn.inv ≫ ta.hom)
    (h₃ : G.map s ≫ εc = εx ≫ ta.hom) (h₄ : εb = G.map ib ≫ eb) (h₅ : εc = G.map ic ≫ ec) :
    εx ≫ tn.hom = G.map n ≫ εb := by
  subst h₄ h₅
  rw [← Category.assoc (G.map s), ← G.map_comp, ← h₁, G.map_comp, G.map_comp, Category.assoc,
    Category.assoc, h₂] at h₃
  rw [(cancel_mono ta.hom).1 (show εx ≫ ta.hom =
    (G.map n ≫ G.map ib ≫ eb ≫ tn.inv) ≫ ta.hom by simpa using h₃.symm)]
  simp

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {B : J → Type w} (obj : ∀ j, B j → (F.obj ⟨j⟩).carrier)

/-- The chosen objects in a category where the arrows with invertible vertical part are
inverted. -/
abbrev Localised : Type w := (cocartesian obj).Localization

/-- The functor on the chosen objects of one value. -/
abbrev genMap {C : Type*} [Category C] (y : Localised obj ⥤ C) (j : J) : Gen obj j ⥤ C :=
  genTotal obj j ⋙ (cocartesian obj).Q ⋙ y

variable {D : PresentableLinearCategory.{w, w, w + 1} k} (y : Localised obj ⥤ D.carrier)

/-- A cocone whose apex is presented on the chosen objects with the arrows inverted. -/
structure IsPresented (σ : F ⟶ constPseudofunctor _ D) : Prop where
  full : (Canon.linearNerve k y).Full
  faithful : (Canon.linearNerve k y).Faithful
  essImage : ∀ X, (Canon.linearNerve k y).essImage X ↔ ∀ j,
    (Canon.linearNerve k (inducedFunctor (obj j))).essImage
      ((genTotal obj j ⋙ (cocartesian obj).Q).op ⋙ X)
  exists_compatible : ∃ ι : ∀ j, inducedFunctor (obj j) ⋙ (σ.app ⟨j⟩).functor ≅ genMap obj y j,
    ∀ {i j : J} (f : i ⟶ j) (b : B i) (c : B j) (u : (push F f).obj (obj i b) ⟶ obj j c),
      (natIso σ f).hom.app (obj i b) ≫ (ι i).hom.app b ≫
          y.map ((cocartesian obj).Q.map (totalArrow obj f u)) =
        (σ.app ⟨j⟩).functor.map u ≫ (ι j).hom.app c

variable [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful]
  {σ : F ⟶ constPseudofunctor _ D}

variable {obj y}

omit [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful] in
/-- Transformations of functors out of a presented apex agree when they agree on the values of the
cocone at the chosen objects. -/
theorem IsPresented.natTrans_ext (h : IsPresented obj y σ)
    {E : PresentableLinearCategory.{w, w, w + 1} k} {φ φ' : D ⟶ E}
    {α β : φ.functor ⟶ φ'.functor}
    (hab : ∀ (j : J) (b : B j),
      α.app ((σ.app ⟨j⟩).functor.obj (obj j b)) = β.app ((σ.app ⟨j⟩).functor.obj (obj j b))) :
    α = β := by
  have := h.full
  have := h.faithful
  have := φ.linear
  have := φ'.linear
  have := φ'.additive
  have := φ.preservesColimits
  obtain ⟨ι, -⟩ := h.exists_compatible
  refine natTrans_ext_of_restriction k y fun x => ?_
  obtain ⟨⟨j, b⟩, rfl⟩ := (Localization.Construction.objEquiv (cocartesian obj)).surjective x
  refine (cancel_epi (φ.functor.map ((ι j).app b).hom)).1 ?_
  exact (α.naturality _).trans ((congrArg (· ≫ _) (hab j b)).trans (β.naturality _).symm)

omit [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful] in
/-- Compatible families of isomorphisms between the composites of a presented cocone with two
functors come from an isomorphism of the functors. -/
theorem IsPresented.exists_lift (h : IsPresented obj y σ)
    {E : PresentableLinearCategory.{w, w, w + 1} k} {φ φ' : D ⟶ E}
    (c : ∀ (j : J) (b : B j), φ.functor.obj ((σ.app ⟨j⟩).functor.obj (obj j b)) ≅
      φ'.functor.obj ((σ.app ⟨j⟩).functor.obj (obj j b)))
    (hc : ∀ {i j : J} (f : i ⟶ j) (b : B i) (b' : B j)
      (u : (push F f).obj (obj i b) ⟶ obj j b'),
      φ.functor.map ((natIso σ f).inv.app (obj i b) ≫ (σ.app ⟨j⟩).functor.map u) ≫ (c j b').hom =
        (c i b).hom ≫
          φ'.functor.map ((natIso σ f).inv.app (obj i b) ≫ (σ.app ⟨j⟩).functor.map u)) :
    ∃ η : φ.functor ≅ φ'.functor,
      ∀ (j : J) (b : B j), η.hom.app ((σ.app ⟨j⟩).functor.obj (obj j b)) = (c j b).hom := by
  have := h.full
  have := h.faithful
  have := φ.linear
  have := φ'.linear
  have := φ.additive
  have := φ'.additive
  have := φ.preservesColimits
  have := φ'.preservesColimits
  obtain ⟨ι, hι⟩ := h.exists_compatible
  let e₀ : (cocartesian obj).Q ⋙ y ⋙ φ.functor ≅ (cocartesian obj).Q ⋙ y ⋙ φ'.functor :=
    NatIso.ofComponents
      (fun p => (φ.functor.mapIso ((ι p.1).app p.2)).symm ≪≫ c p.1 p.2 ≪≫
        φ'.functor.mapIso ((ι p.1).app p.2))
      fun {p q} g => by
        obtain ⟨f, u, rfl⟩ := exists_totalArrow obj g
        refine conj_square φ.functor φ'.functor ((ι p.1).app p.2) ((ι q.1).app q.2)
          ((natIso σ f).inv.app (obj p.1 p.2) ≫ (σ.app ⟨q.1⟩).functor.map u) _ _
          (hc f p.2 q.2 u) _ ?_
        refine (cancel_epi ((natIso σ f).app (obj p.1 p.2)).hom).1 ?_
        exact (hι f p.2 q.2 u).trans
          ((((natIso σ f).hom_inv_id_app_assoc (obj p.1 p.2) _).symm.trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
  let e₁ : y ⋙ φ.functor ≅ y ⋙ φ'.functor :=
    (Localization.fullyFaithfulWhiskeringLeft (cocartesian obj).Q (cocartesian obj)
      E.carrier).preimageIso e₀
  obtain ⟨η, hη⟩ := exists_iso_of_restriction k y e₁
  refine ⟨η, fun j b => ?_⟩
  have he : e₁.hom.app ((cocartesian obj).Q.obj (totalPoint obj j b)) =
      e₀.hom.app (totalPoint obj j b) :=
    NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft (cocartesian obj).Q
      (cocartesian obj) E.carrier).map_preimage e₀.hom) _
  refine (cancel_mono (φ'.functor.map ((ι j).app b).hom)).1 ?_
  refine (η.hom.naturality _).symm.trans ?_
  refine (congrArg (_ ≫ ·) ((hη _).trans he)).trans ?_
  exact conj_cancel φ.functor φ'.functor ((ι j).app b) (c j b)

omit [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Full]
  [∀ j, (Canon.linearNerve k (inducedFunctor (obj j))).Faithful] in
/-- The functor on a presented apex of a cocone on the diagram. -/
theorem IsPresented.exists_factor (h : IsPresented obj y σ)
    {E : PresentableLinearCategory.{w, w, w + 1} k} (τ : F ⟶ constPseudofunctor _ E) :
    ∃ (G : D ⟶ E) (e : ∀ (j : J) (b : B j),
      G.functor.obj (y.obj ((cocartesian obj).Q.obj (totalPoint obj j b))) ≅
        (τ.app ⟨j⟩).functor.obj (obj j b)),
      ∀ {i j : J} (f : i ⟶ j) (b : B i) (c : B j) (u : (push F f).obj (obj i b) ⟶ obj j c),
        G.functor.map (y.map ((cocartesian obj).Q.map (totalArrow obj f u))) ≫ (e j c).hom =
          (e i b).hom ≫ (natIso τ f).inv.app (obj i b) ≫ (τ.app ⟨j⟩).functor.map u := by
  have := h.full
  have := h.faithful
  have := hasColimitsOfSize_of_isLocallyPresentable D.carrier
  have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
  let Φ : Total obj ⥤ E.carrier := inducedFunctor _ ⋙ descend τ
  have hΦ : (cocartesian obj).IsInvertedBy Φ := fun _ _ g hg => isIso_descend_map τ g.hom hg
  let Φ' := Localization.lift Φ hΦ (cocartesian obj).Q
  let fac : (cocartesian obj).Q ⋙ Φ' ≅ Φ := Localization.fac Φ hΦ (cocartesian obj).Q
  obtain ⟨G, hG, -, ⟨eG⟩⟩ := Canon.exists_linearExtension (k := k) (y := y) Φ' fun l =>
    (h.essImage _).2 fun j => by
      have := (τ.app ⟨j⟩).additive
      have := (τ.app ⟨j⟩).linear
      have := (τ.app ⟨j⟩).preservesColimits
      exact essImage_linearNerve_of_iso k (inducedFunctor (obj j)) (A := (τ.app ⟨j⟩).functor)
        (Φ := genTotal obj j ⋙ (cocartesian obj).Q ⋙ Φ')
        (NatIso.ofComponents (fun b => (fac.app (totalPoint obj j b)).symm) fun {b c} v => by
          have e := fac.inv.naturality ((genTotal obj j).map v)
          refine Eq.trans ?_ e
          exact congrArg (· ≫ _) (descend_map_vert τ v.hom).symm) l
  refine ⟨{ functor := G, additive := hG.additive, linear := hG.linear,
            preservesColimits := hG.preservesColimits },
    fun j b => eG.app _ ≪≫ fac.app (totalPoint obj j b), fun {i j} f b c u => ?_⟩
  exact ((eG.hom.naturality_assoc _ _).trans
    (congrArg (eG.hom.app _ ≫ ·) (fac.hom.naturality (totalArrow obj f u)))).trans
      (Category.assoc _ _ _).symm

/-- A presented cocone is a bicolimit, as soon as the chosen objects are closed under the arrows
of the diagram. -/
theorem IsPresented.isBicolimit (h : IsPresented obj y σ)
    (hpush : ∀ {i j : J} (f : i ⟶ j) (b : B i),
      ∃ c : B j, Nonempty ((push F f).obj (obj i b) ≅ obj j c)) :
    Canon.IsBicolimit σ := by
  intro E
  have : (coconePostcomp σ E).Faithful :=
    ⟨fun {φ φ' η η'} e => CoreHom.ext (Iso.ext (h.natTrans_ext fun j b =>
      congrArg (fun z => z.iso.hom.app (obj j b)) (congrArg (fun z => z.as.app ⟨j⟩) e)))⟩
  have : (coconePostcomp σ E).Full := ⟨fun {φ φ'} m => by
    obtain ⟨η, hη⟩ := h.exists_lift (φ := φ) (φ' := φ')
      (fun j b => (m.as.app ⟨j⟩).iso.app (obj j b)) fun {i j} f b c u => by
        have e : (m.as.app ⟨j⟩).iso.hom.app ((push F f).obj (obj i b)) ≫
              φ'.functor.map ((natIso σ f).hom.app (obj i b)) =
            φ.functor.map ((natIso σ f).hom.app (obj i b)) ≫
              (m.as.app ⟨i⟩).iso.hom.app (obj i b) :=
          ((congrArg (_ ≫ ·) (natIso_postcomp σ φ' f (obj i b))).symm.trans
            (modification_natIso m f (obj i b))).trans
              (congrArg (· ≫ _) (natIso_postcomp σ φ f (obj i b)))
        exact inv_comp_square φ.functor φ'.functor ((natIso σ f).app (obj i b))
          ((σ.app ⟨j⟩).functor.map u) _ _ _ e ((m.as.app ⟨j⟩).iso.hom.naturality u)
    exact ⟨⟨η⟩, Pseudofunctor.StrongTrans.homCategory.ext fun j =>
      PresentableLinearCategory.hom₂_ext fun X => by
        have := (σ.app j).additive
        have := (σ.app j).linear
        have := (σ.app j).preservesColimits
        have := φ.additive
        have := φ.linear
        have := φ.preservesColimits
        have := φ'.additive
        have := φ'.linear
        exact congr_app (natTrans_ext_of_restriction k (inducedFunctor (obj j.as))
          (A := (σ.app j).functor ⋙ φ.functor) (A' := (σ.app j).functor ⋙ φ'.functor)
          (α := Functor.whiskerLeft (σ.app j).functor η.hom) (β := (m.as.app j).iso.hom)
          fun b => hη j.as b) X⟩⟩
  have : (coconePostcomp σ E).EssSurj := ⟨fun τ => by
    obtain ⟨ι, hι⟩ := h.exists_compatible
    obtain ⟨G, e, he⟩ := h.exists_factor τ
    have := G.additive
    have := G.linear
    have := G.preservesColimits
    have hε (j : J) : ∃ ε : (σ.app ⟨j⟩).functor ⋙ G.functor ≅ (τ.app ⟨j⟩).functor,
        ∀ b, ε.hom.app (obj j b) = G.functor.map ((ι j).hom.app b) ≫ (e j b).hom := by
      have := (σ.app ⟨j⟩).additive
      have := (σ.app ⟨j⟩).linear
      have := (σ.app ⟨j⟩).preservesColimits
      have := (τ.app ⟨j⟩).additive
      have := (τ.app ⟨j⟩).linear
      have := (τ.app ⟨j⟩).preservesColimits
      refine exists_iso_of_restriction k (inducedFunctor (obj j))
        (A := (σ.app ⟨j⟩).functor ⋙ G.functor) (A' := (τ.app ⟨j⟩).functor)
        (NatIso.ofComponents (fun b => G.functor.mapIso ((ι j).app b) ≪≫ e j b)
          fun {b c} v => ?_)
      have e₁ := he (𝟙 j) b c ((pushId F j).hom.app (obj j b) ≫ v.hom)
      rw [Functor.map_comp, ← natIso_id, Iso.inv_hom_id_app_assoc] at e₁
      exact mapIso_trans_square G.functor ((ι j).app b) ((ι j).app c) _ _
        ((ι j).hom.naturality v) e₁
    choose ε hε using hε
    refine ⟨G, ⟨coconeIsoOfComponents ε fun {i j} f X => ?_⟩⟩
    refine Eq.trans ?_ (congrArg (· ≫ (ε i).hom.app X) (natIso_postcomp σ G f X)).symm
    have := (F.map f.toLoc).additive
    have := (F.map f.toLoc).linear
    have := (F.map f.toLoc).preservesColimits
    have := (σ.app ⟨j⟩).additive
    have := (σ.app ⟨j⟩).linear
    have := (σ.app ⟨j⟩).preservesColimits
    have := (τ.app ⟨i⟩).additive
    have := (τ.app ⟨i⟩).linear
    refine congr_app (natTrans_ext_of_restriction k (inducedFunctor (obj i))
      (A := push F f ⋙ (σ.app ⟨j⟩).functor ⋙ G.functor) (A' := (τ.app ⟨i⟩).functor)
      (α := Functor.whiskerLeft (push F f) (ε j).hom ≫ (natIso τ f).hom)
      (β := Functor.whiskerRight (natIso σ f).hom G.functor ≫ (ε i).hom) fun b => ?_) X
    obtain ⟨c, ⟨a⟩⟩ := hpush f b
    exact factor_square G.functor ((natIso τ f).app (obj i b))
      ((τ.app ⟨j⟩).functor.mapIso a) (hι f b c a.hom) (he f b c a.hom)
      ((ε j).hom.naturality a.hom) (hε i b) (hε j c)⟩
  exact Functor.IsEquivalence.mk

end FactorizationHomology.Bridge

end
