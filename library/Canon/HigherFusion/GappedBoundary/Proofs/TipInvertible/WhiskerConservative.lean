/-
Whiskering by a 1-morphism with a section reflects invertible 3-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose
import Mathlib.CategoryTheory.Retract

/-!
# Whiskering by a 1-morphism with a section

Let `a` and `b` compose to `c` along an associative composition and let the identity of an arrow
`o` acting as a unit be a retract of a composite of an arrow `o ⟶ c` with an arrow `c ⟶ o`. Then
whiskering by `b` followed by whiskering by `a` and these two arrows has the identity as a natural
retract, so whiskering by `b` is faithful and reflects isomorphisms.

* `HigherFusion.CompSpan.HasUnitSection`: the data, as a property.
* `HigherFusion.CompSpan.exists_isEquivalence_whiskerFst_change`: invariance under change of pairs.
* `HigherFusion.CompSpan.HasUnitSection.exists_retract`: the retraction.
* `HigherFusion.CompSpan.HasUnitSection.reflectsIsomorphisms`, `HasUnitSection.faithful`: whiskering
  reflects isomorphisms and is faithful.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Category

variable {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]

/-- A functor reflects isomorphisms when a composite with it has a functor that does as a
retract. -/
theorem reflectsIsomorphisms_of_retract (F : 𝒞 ⥤ 𝒟) (G : 𝒟 ⥤ ℰ) {H : 𝒞 ⥤ ℰ}
    (r : Retract H (F ⋙ G)) [H.ReflectsIsomorphisms] : F.ReflectsIsomorphisms where
  reflects {x y} φ _ := by
    have : IsIso (H.map φ) := by
      refine ⟨r.i.app y ≫ inv (G.map (F.map φ)) ≫ r.r.app x, ?_, ?_⟩
      · rw [r.i.naturality_assoc, Functor.comp_map, IsIso.hom_inv_id_assoc, ← NatTrans.comp_app,
          r.retract, NatTrans.id_app]
      · rw [Category.assoc, Category.assoc, ← r.r.naturality, Functor.comp_map,
          IsIso.inv_hom_id_assoc, ← NatTrans.comp_app, r.retract, NatTrans.id_app]
    exact isIso_of_reflects_iso φ H

/-- A functor is faithful when a composite with it has a faithful functor as a retract. -/
theorem faithful_of_retract (F : 𝒞 ⥤ 𝒟) (G : 𝒟 ⥤ ℰ) {H : 𝒞 ⥤ ℰ}
    (r : Retract H (F ⋙ G)) [H.Faithful] : F.Faithful where
  map_injective {x y} φ ψ h := H.map_injective <| by
    have e : ∀ φ : x ⟶ y, H.map φ = r.i.app x ≫ G.map (F.map φ) ≫ r.r.app y := fun φ => by
      rw [← Functor.comp_map, r.r.naturality, ← Category.assoc, ← NatTrans.comp_app, r.retract,
        NatTrans.id_app, Category.id_comp]
    rw [e, e, h]

end Category

namespace CompSpan

variable {n : ℕ} {A B D E U : NUpleSimplicialSpace.{v} (n + 2)}

section Change

variable {s : CompSpan A B D} (hD : IsCompleteNFoldSegal D) {a a' a₁ a₁' : A.Obj}
  {b b' b₁ b₁' : B.Obj} {d d' d₁ d₁' : D.Obj}

include hD in
/-- Whiskering by invertible arrows is, up to equivalences, independent of the pairs, up to
invertible arrows, that it is taken at. -/
theorem exists_isEquivalence_whiskerFst_change (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (σ : s.Point a₁ b₁ d₁) (σ' : s.Point a₁' b₁' d₁') {k : hoCat (A.homSpace a a')}
    {k₁ : hoCat (A.homSpace a₁ a₁')} {p : hoCat (A.homSpace a a₁)} {q : hoCat (B.homSpace b b₁)}
    {q' : hoCat (B.homSpace b₁' b')} (hk : IsIso (hoCat.homMk k.as))
    (hk₁ : IsIso (hoCat.homMk k₁.as)) (hp : IsIso (hoCat.homMk p.as))
    (hq : IsIso (hoCat.homMk q.as)) (hq' : IsIso (hoCat.homMk q'.as)) :
    ∃ (Ψ : hoCat (B.homSpace b₁ b₁') ⥤ hoCat (B.homSpace b b'))
      (Φ : hoCat (D.homSpace d₁ d₁') ⥤ hoCat (D.homSpace d d')),
        Ψ.IsEquivalence ∧ Φ.IsEquivalence ∧
          Nonempty (Ψ ⋙ s.whiskerFst τ τ' k ≅ s.whiskerFst σ σ' k₁ ⋙ Φ) := by
  have hA := s.isPairSpan.fst_complete
  have hB := s.isPairSpan.snd_complete
  obtain ⟨p', hp'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk k₁.as) ≫ inv (hoCat.homMk p.as) ≫ hoCat.homMk k.as)
  let j := (compFunctor hA _ _ _).obj (p, k₁)
  have hp'' : hoCat.homMk (hoCat.mk p').as =
      inv (hoCat.homMk k₁.as) ≫ inv (hoCat.homMk p.as) ≫ hoCat.homMk k.as := hp'
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hA
    (a := ((compFunctor hA _ _ _).obj (j, hoCat.mk p')).as) (a' := k.as)
    (by simp [j, homMk_compFunctor_obj, hp''])
  obtain ⟨I₁⟩ := nonempty_whiskerFst_compLeft s hD τ σ σ'
    (i := (Iso.refl j : (compFunctor hA _ _ _).obj (p, k₁) ≅ j)) q
  obtain ⟨I₂⟩ := nonempty_whiskerFst_compRight s hD τ σ' τ' (i := i) q'
  have hP : IsIso (hoCat.homMk (hoCat.mk p').as) := hp'.symm ▸ inferInstance
  have := isIso_homMk_comp s τ σ hp hq
  have := isIso_homMk_comp s σ' τ' hP hq'
  have : (compLeft hB b₁' q).IsEquivalence := isEquivalence_compLeft hB q.as
  have : (compRight hB b q').IsEquivalence := isEquivalence_compRight hB q'.as
  exact ⟨compLeft hB b₁' q ⋙ compRight hB b q',
    compLeft hD d₁' ((s.comp τ σ).obj (p, q)) ⋙
      compRight hD d ((s.comp σ' τ').obj (hoCat.mk p', q')),
    inferInstance,
    (have : (compLeft hD d₁' ((s.comp τ σ).obj (p, q))).IsEquivalence :=
      isEquivalence_compLeft hD ((s.comp τ σ).obj (p, q)).as
     have : (compRight hD d ((s.comp σ' τ').obj (hoCat.mk p', q'))).IsEquivalence :=
      isEquivalence_compRight hD ((s.comp σ' τ').obj (hoCat.mk p', q')).as
     inferInstance),
    ⟨Functor.associator _ _ _ ≪≫ (Functor.isoWhiskerLeft _ I₂).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I₁.symm _ ≪≫
        Functor.associator _ _ _⟩⟩

include hD in
/-- Whiskering by invertible arrows reflects isomorphisms independently of the pairs, up to
invertible arrows, that it is taken at. -/
theorem reflectsIsomorphisms_whiskerFst_change (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (σ : s.Point a₁ b₁ d₁) (σ' : s.Point a₁' b₁' d₁') {k : hoCat (A.homSpace a a')}
    {k₁ : hoCat (A.homSpace a₁ a₁')} {p : hoCat (A.homSpace a a₁)} {q : hoCat (B.homSpace b b₁)}
    {q' : hoCat (B.homSpace b₁' b')} (hk : IsIso (hoCat.homMk k.as))
    (hk₁ : IsIso (hoCat.homMk k₁.as)) (hp : IsIso (hoCat.homMk p.as))
    (hq : IsIso (hoCat.homMk q.as)) (hq' : IsIso (hoCat.homMk q'.as))
    (h : (s.whiskerFst τ τ' k).ReflectsIsomorphisms) :
    (s.whiskerFst σ σ' k₁).ReflectsIsomorphisms := by
  obtain ⟨Ψ, Φ, _, _, ⟨I⟩⟩ :=
    exists_isEquivalence_whiskerFst_change hD τ τ' σ σ' hk hk₁ hp hq hq'
  have := reflectsIsomorphisms_of_iso I
  exact reflectsIsomorphisms_of_comp _ Φ

end Change

variable {BE : NUpleSimplicialSpace.{v} (n + 2)} {s₃ : CompSpan A B U} {s₂ : CompSpan A BE E}
  {s₁ : CompSpan U E E} {s₀ : CompSpan B E BE}

/-- A composite of `b` after some arrow receives and gives arrows from and to `o` whose composite
has the identity as a retract, and `o` is, up to invertible arrows, a unit for `s₁`. -/
structure HasUnitSection (s₃ : CompSpan A B U) (s₁ : CompSpan U E E) (o : U.Obj) (b : B.Obj) :
    Prop where
  section_retract : ∃ (a : A.Obj) (b₀ : B.Obj) (c : U.Obj) (_ : s₃.Point a b₀ c)
    (x : hoCat (U.homSpace o c)) (y : hoCat (U.homSpace c o)),
      Nonempty (hoCat.mk b₀ ≅ hoCat.mk b) ∧ Nonempty (Retract (hoCat.mk (U.idHom o))
        ((compFunctor s₁.isPairSpan.fst_complete o c o).obj (x, y)))
  unit : ∀ h h' : E.Obj, ∃ (u u' : U.Obj) (σ : s₁.Point u h h) (σ' : s₁.Point u' h' h')
    (j : hoCat (U.homSpace u o)) (j' : hoCat (U.homSpace o u'))
    (e : hoCat (U.homSpace u u')), IsIso (hoCat.homMk j.as) ∧ IsIso (hoCat.homMk j'.as) ∧
      IsIso (hoCat.homMk e.as) ∧ Nonempty (s₁.whiskerFst σ σ' e ≅ 𝟭 _)

/-- **Whiskering by an arrow with a section has an equivalence as a natural retract** after
composition with some functor back. -/
theorem HasUnitSection.exists_retract {o : U.Obj} {b₁ b b' : B.Obj}
    (hb : HasUnitSection s₃ s₁ o b₁) (i₁ : hoCat.mk b ≅ hoCat.mk b₁) (hE : IsCompleteNFoldSegal E)
    (hBE : IsCompleteNFoldSegal BE) (T : Assoc s₃ s₂ s₁ s₀) {h h' : E.Obj} {d d' : BE.Obj}
    (τ : s₀.Point b h d) (τ' : s₀.Point b' h' d') {l : hoCat (B.homSpace b b')}
    (hl : IsIso (hoCat.homMk l.as)) :
    ∃ (h₁ h₁' : E.Obj) (G : hoCat (BE.homSpace d d') ⥤ hoCat (E.homSpace h₁ h₁'))
      (H : hoCat (E.homSpace h h') ⥤ hoCat (E.homSpace h₁ h₁')),
        H.IsEquivalence ∧ Nonempty (Retract H (s₀.whiskerFst τ τ' l ⋙ G)) := by
  obtain ⟨a, b₀, c, q, x, y, ⟨i₀⟩, ⟨r⟩⟩ := hb.section_retract
  have hA := s₃.isPairSpan.fst_complete
  have hB := s₃.isPairSpan.snd_complete
  have hU := s₁.isPairSpan.fst_complete
  have := T.isPairSpan.isEquivalence
  have := s₃.isPairSpan.isEquivalence
  -- triples near `(a, τ)` and `(a, τ')`
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ s₃.first)) (hoCat.map T.face₀)
  let tt : hoCat s₀.apex → T.apex.Obj := fun z => (F.objPreimage (hoCat.mk a, z)).as
  let it : ∀ z, F.obj (hoCat.mk (tt z)) ≅ (hoCat.mk a, z) := fun z => F.objObjPreimageIso _
  let t := tt (hoCat.mk τ.pt)
  let t' := tt (hoCat.mk τ'.pt)
  let P₀ : ∀ t, s₀.Point (objMap (T.face₀ ≫ s₀.first) t) (objMap (T.face₀ ≫ s₀.second) t)
      (objMap (T.face₀ ≫ s₀.third) t) := fun t => ⟨objMap T.face₀ t, rfl, rfl, rfl⟩
  let P₃ : ∀ t, s₃.Point (objMap (T.face₃ ≫ s₃.first) t) (objMap (T.face₀ ≫ s₀.first) t)
      (objMap (T.face₃ ≫ s₃.third) t) :=
    fun t => ⟨objMap T.face₃ t, rfl, (congrArg (fun g => objMap g t) T.second_eq).symm, rfl⟩
  let P₂ : ∀ t, s₂.Point (objMap (T.face₃ ≫ s₃.first) t) (objMap (T.face₀ ≫ s₀.third) t)
      (objMap (T.face₁ ≫ s₁.third) t) :=
    fun t => ⟨objMap T.face₂ t, (congrArg (fun g => objMap g t) T.first_eq).symm,
      (congrArg (fun g => objMap g t) T.right_eq).symm,
      (congrArg (fun g => objMap g t) T.total_eq).symm⟩
  let P₁ : ∀ t, s₁.Point (objMap (T.face₃ ≫ s₃.third) t) (objMap (T.face₀ ≫ s₀.second) t)
      (objMap (T.face₁ ≫ s₁.third) t) :=
    fun t => ⟨objMap T.face₁ t, (congrArg (fun g => objMap g t) T.left_eq).symm,
      (congrArg (fun g => objMap g t) T.last_eq).symm, rfl⟩
  let iA : ∀ z, hoCat.mk (objMap (T.face₃ ≫ s₃.first) (tt z)) ≅ hoCat.mk a :=
    fun z => (CategoryTheory.Prod.fst _ _).mapIso (it z)
  let iB : ∀ z, hoCat.mk (objMap (T.face₀ ≫ s₀.first) (tt z)) ≅
      hoCat.mk (objMap s₀.first z.as) :=
    fun z => (hoCat.map s₀.first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso (it z))
  let iH : ∀ z, hoCat.mk (objMap (T.face₀ ≫ s₀.second) (tt z)) ≅
      hoCat.mk (objMap s₀.second z.as) :=
    fun z => (hoCat.map s₀.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso (it z))
  let ib : hoCat.mk (objMap (T.face₀ ≫ s₀.first) t) ≅ hoCat.mk b :=
    iB _ ≪≫ eqToIso (congrArg hoCat.mk τ.fst_eq)
  let ib' : hoCat.mk (objMap (T.face₀ ≫ s₀.first) t') ≅ hoCat.mk b' :=
    iB _ ≪≫ eqToIso (congrArg hoCat.mk τ'.fst_eq)
  -- the first two of the first triple are near `(a, b)`
  let ic : hoCat.mk (objMap (T.face₃ ≫ s₃.third) t) ≅ hoCat.mk c :=
    (hoCat.map s₃.third).mapIso
        ((Functor.prod' (hoCat.map s₃.first) (hoCat.map s₃.second)).preimageIso
          (X := hoCat.mk (objMap T.face₃ t)) (Y := hoCat.mk q.pt)
          ((iA (hoCat.mk τ.pt) ≪≫ eqToIso (congrArg hoCat.mk q.fst_eq).symm).prod
            (eqToIso (congrArg hoCat.mk (P₃ t).snd_eq) ≪≫ ib ≪≫ i₁ ≪≫ i₀.symm ≪≫
              eqToIso (congrArg hoCat.mk q.snd_eq).symm))) ≪≫
      eqToIso (congrArg hoCat.mk q.third_eq)
  -- classes of the arrows to use
  obtain ⟨k₃, hk₃⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice
    ((iA (hoCat.mk τ.pt)).hom ≫ (iA (hoCat.mk τ'.pt)).inv :
      hoCat.mk (objMap (T.face₃ ≫ s₃.first) t) ⟶ hoCat.mk (objMap (T.face₃ ≫ s₃.first) t'))
  obtain ⟨l₃, hl₃⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice
    (ib.hom ≫ hoCat.homMk l.as ≫ ib'.inv)
  obtain ⟨u, u', σ, σ', j, j', e, hj, hj', he, ⟨iid⟩⟩ :=
    hb.unit (objMap (T.face₀ ≫ s₀.second) t) (objMap (T.face₀ ≫ s₀.second) t')
  have hk₃₀ : IsIso (hoCat.homMk (hoCat.mk k₃).as) := hk₃.symm ▸ inferInstance
  have hl₃₀ : IsIso (hoCat.homMk (hoCat.mk l₃).as) := hl₃.symm ▸ inferInstance
  let m := (s₃.comp (P₃ t) (P₃ t')).obj (hoCat.mk k₃, hoCat.mk l₃)
  have hm : IsIso (hoCat.homMk m.as) := isIso_homMk_comp s₃ _ _ hk₃₀ hl₃₀
  obtain ⟨x', hx'⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (hoCat.homMk j.as ≫ hoCat.homMk x.as ≫ ic.inv)
  obtain ⟨y', hy'⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk m.as) ≫ ic.hom ≫ hoCat.homMk y.as ≫ hoCat.homMk j'.as)
  -- the retraction, moved to the unit pairs
  let Φ := compLeft hU o j ⋙ compRight hU u j'
  let x₁ := (compFunctor hU _ _ _).obj (hoCat.mk x', m)
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hU
    (a := (Φ.obj ((compFunctor hU o c o).obj (x, y))).as)
    (a' := ((compFunctor hU _ _ _).obj (x₁, hoCat.mk y')).as)
    (by
      have hx₁ : hoCat.homMk (hoCat.mk x').as = _ := hx'
      have hy₁ : hoCat.homMk (hoCat.mk y').as = _ := hy'
      simp [Φ, x₁, homMk_compFunctor_obj, hx₁, hy₁])
  let C := Functor.curry.obj (s₁.comp σ σ')
  let eC : ∀ k, C.obj k ≅ s₁.whiskerFst σ σ' k := fun k => NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  let r₁ : Retract (s₁.whiskerFst σ σ' (Φ.obj (hoCat.mk (U.idHom o))))
      (s₁.whiskerFst σ σ' ((compFunctor hU _ _ _).obj (x₁, hoCat.mk y'))) :=
    (Retract.ofIso (eC _).symm).trans (((r.map Φ).trans (Retract.ofIso i) |>.map C).trans
      (Retract.ofIso (eC _)))
  have hid : ∀ {Y : NUpleSimplicialSpace.{v} (n + 2)} (z : Y.Obj),
      IsIso (hoCat.homMk (hoCat.mk (Y.idHom z)).as) :=
    fun z => (hoCat.homMk_idHom z).symm ▸ (inferInstance : IsIso (𝟙 (hoCat.mk z)))
  have := hid o
  have hj₁ : IsIso (hoCat.homMk (Φ.obj (hoCat.mk (U.idHom o))).as) := by
    simp only [Φ, Functor.comp_obj, Prod.sectR_obj, Prod.sectL_obj, homMk_compFunctor_obj]
    infer_instance
  obtain ⟨Ψ₀, Φ₀, _, _, ⟨I⟩⟩ := exists_isEquivalence_whiskerFst_change hE σ σ' σ σ' (k := e) he
    hj₁ (hid u) (hid (objMap (T.face₀ ≫ s₀.second) t)) (hid (objMap (T.face₀ ≫ s₀.second) t'))
  have := Functor.isEquivalence_of_iso iid.symm
  have := Functor.isEquivalence_of_iso I
  have : (s₁.whiskerFst σ σ' (Φ.obj (hoCat.mk (U.idHom o)))).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ Φ₀
  -- whiskering by `a` and the two arrows, after whiskering by `b`
  obtain ⟨I₀⟩ := nonempty_whiskerFst_assoc T t t' (P₃ t) (P₃ t') (P₂ t) (P₂ t') (P₁ t) (P₁ t')
    (P₀ t) (P₀ t') rfl rfl rfl rfl rfl rfl rfl rfl (Iso.refl m)
  obtain ⟨I₁⟩ := nonempty_whiskerFst_compLeft s₁ hE σ (P₁ t) (P₁ t')
    (i := (Iso.refl x₁ : (compFunctor hU _ _ _).obj (hoCat.mk x', m) ≅ x₁))
    (hoCat.mk (E.idHom _))
  obtain ⟨I₂⟩ := nonempty_whiskerFst_compRight s₁ hE σ (P₁ t') σ' (k := x₁) (k' := hoCat.mk y')
    (i := Iso.refl _) (hoCat.mk (E.idHom _))
  obtain ⟨U₁⟩ := nonempty_compFunctor_leftUnit hE (a := objMap (T.face₀ ≫ s₀.second) t)
    (b := objMap (T.face₀ ≫ s₀.second) t')
  obtain ⟨U₂⟩ := nonempty_compFunctor_rightUnit hE (a := objMap (T.face₀ ≫ s₀.second) t)
    (b := objMap (T.face₀ ≫ s₀.second) t')
  let G := s₂.whiskerFst (P₂ t) (P₂ t') (hoCat.mk k₃) ⋙
    compLeft hE _ ((s₁.comp σ (P₁ t)).obj (hoCat.mk x', hoCat.mk (E.idHom _))) ⋙
      compRight hE _ ((s₁.comp (P₁ t') σ').obj (hoCat.mk y', hoCat.mk (E.idHom _)))
  let J : s₀.whiskerFst (P₀ t) (P₀ t') (hoCat.mk l₃) ⋙ G ≅
      s₁.whiskerFst σ σ' ((compFunctor hU _ _ _).obj (x₁, hoCat.mk y')) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I₀ _ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I₁ _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ I₂ ≪≫
          Functor.isoWhiskerRight U₁ _ ≪≫ Functor.leftUnitor _ ≪≫
            Functor.isoWhiskerRight U₂ _ ≪≫ Functor.leftUnitor _
  obtain ⟨p, hp⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ib.hom
  obtain ⟨w, hw⟩ := hoCat.exists_homMk_eq hE.1.isSegalSpace_zeroSlice
    (iH (hoCat.mk τ.pt) ≪≫ eqToIso (congrArg hoCat.mk τ.snd_eq)).hom
  obtain ⟨w', hw'⟩ := hoCat.exists_homMk_eq hE.1.isSegalSpace_zeroSlice
    (iH (hoCat.mk τ'.pt) ≪≫ eqToIso (congrArg hoCat.mk τ'.snd_eq)).inv
  obtain ⟨Ψ, Θ, _, _, ⟨K⟩⟩ := exists_isEquivalence_whiskerFst_change hBE (P₀ t) (P₀ t') τ τ'
    (p := hoCat.mk p) (q := hoCat.mk w) (q' := hoCat.mk w') hl₃₀ hl (hp.symm ▸ ib.isIso_hom)
    (hw.symm ▸ Iso.isIso_hom _) (hw'.symm ▸ Iso.isIso_inv _)
  refine ⟨_, _, Θ ⋙ G, Ψ ⋙ s₁.whiskerFst σ σ' (Φ.obj (hoCat.mk (U.idHom o))), inferInstance,
    ⟨((r₁.trans (Retract.ofIso J.symm)).map ((Functor.whiskeringLeft _ _ _).obj Ψ)).trans
      (Retract.ofIso ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight K _ ≪≫
        Functor.associator _ _ _))⟩⟩

/-- **Whiskering by an arrow with a section reflects invertible arrows between arrows.** -/
theorem HasUnitSection.reflectsIsomorphisms {o : U.Obj} {b₁ b b' : B.Obj}
    (hb : HasUnitSection s₃ s₁ o b₁) (i₁ : hoCat.mk b ≅ hoCat.mk b₁) (hE : IsCompleteNFoldSegal E)
    (hBE : IsCompleteNFoldSegal BE) (T : Assoc s₃ s₂ s₁ s₀) {h h' : E.Obj} {d d' : BE.Obj}
    (τ : s₀.Point b h d) (τ' : s₀.Point b' h' d') {l : hoCat (B.homSpace b b')}
    (hl : IsIso (hoCat.homMk l.as)) : (s₀.whiskerFst τ τ' l).ReflectsIsomorphisms := by
  obtain ⟨_, _, G, H, _, ⟨r⟩⟩ := hb.exists_retract i₁ hE hBE T τ τ' hl
  exact reflectsIsomorphisms_of_retract _ G r

/-- **Whiskering by an arrow with a section is faithful on arrows between arrows.** -/
theorem HasUnitSection.faithful {o : U.Obj} {b₁ b b' : B.Obj}
    (hb : HasUnitSection s₃ s₁ o b₁) (i₁ : hoCat.mk b ≅ hoCat.mk b₁) (hE : IsCompleteNFoldSegal E)
    (hBE : IsCompleteNFoldSegal BE) (T : Assoc s₃ s₂ s₁ s₀) {h h' : E.Obj} {d d' : BE.Obj}
    (τ : s₀.Point b h d) (τ' : s₀.Point b' h' d') {l : hoCat (B.homSpace b b')}
    (hl : IsIso (hoCat.homMk l.as)) : (s₀.whiskerFst τ τ' l).Faithful := by
  obtain ⟨_, _, G, H, _, ⟨r⟩⟩ := hb.exists_retract i₁ hE hBE T τ τ' hl
  exact faithful_of_retract _ G r

end CompSpan

end HigherFusion

end
