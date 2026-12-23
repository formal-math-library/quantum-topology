/-
Bicolimits of free cocompletions from the universal property of their generators.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Presentation
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone

/-!
# Bicolimits from generators

Let a cocone on a diagram of presentable linear categories restrict to a cocone on linear
categories of generators with fully faithful nerves, and let every linear functor out of the
generators of the apex extend.  If compatible families of linear functors, and of transformations
between their restrictions, out of the generators of the values come from the generators of the
apex, then the cocone is a bicolimit.

## Main results

* `isBicolimit_of_generators`
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable
attribute [local instance] Canon.PresentableLinearCategory.Hom.additive
attribute [local instance] Canon.PresentableLinearCategory.Hom.linear
attribute [local instance] Canon.PresentableLinearCategory.Hom.preservesColimits

/-- A natural transformation at an object, computed at an isomorphic one. -/
theorem app_eq_conj {C C' : Type*} [Category C] [Category C'] {φ φ' : C ⥤ C'} (η : φ ⟶ φ')
    {p q : C} (b : p ≅ q) : η.app p = φ.map b.hom ≫ η.app q ≫ φ'.map b.inv := by
  simp

/-- A compatible family on the objects, moved to the generators. -/
theorem generators_square {C C' : Type*} [Category C] [Category C'] (φ φ' : C ⥤ C')
    {p p' q q' r : C} {u : p ⟶ p'} (b : p ≅ q) (b' : p' ≅ r) {s : q ⟶ q'} {ν : q' ⟶ r}
    {m : φ.obj q ⟶ φ'.obj q} {m' : φ.obj q' ⟶ φ'.obj q'} {n : φ.obj r ⟶ φ'.obj r}
    (hb : b.hom ≫ s ≫ ν = u ≫ b'.hom) (h₁ : m' ≫ φ'.map ν = φ.map ν ≫ n)
    (h₂ : φ.map s ≫ m' = m ≫ φ'.map s) :
    φ.map u ≫ φ.map b'.hom ≫ n ≫ φ'.map b'.inv =
      (φ.map b.hom ≫ m ≫ φ'.map b.inv) ≫ φ'.map u := by
  obtain rfl : u = b.hom ≫ s ≫ ν ≫ b'.inv := by simp [reassoc_of% hb]
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% h₁.symm, reassoc_of% h₂]

/-- The conjugates of mutually inverse isomorphisms are inverse. -/
theorem conj_inv_comp {C C' : Type*} [Category C] [Category C'] (φ φ' : C ⥤ C') {p q : C}
    (b : p ≅ q) (M : φ.obj q ≅ φ'.obj q) :
    (φ.map b.hom ≫ M.hom ≫ φ'.map b.inv) ≫ φ'.map b.hom ≫ M.inv ≫ φ.map b.inv = 𝟙 _ := by
  simp

/-- The extension of a compatible family commutes with the isomorphisms at the arrows. -/
theorem extension_square {C C' : Type*} [Category C] [Category C'] (T : C ⥤ C')
    {p p' q q' r : C} {t t' x y z : C'} {u : p ⟶ p'} (b : p ≅ q) (b' : p' ≅ r) {s : q ⟶ q'}
    (hs : IsIso s) {ν : q' ⟶ r} {d : T.obj p ⟶ t} {d' : T.obj p' ⟶ t'} {e : t ⟶ x}
    {e' : t' ⟶ z} {v : t ⟶ t'} {s' : x ⟶ y} {ν' : y ⟶ z} {ε : T.obj q ⟶ x}
    {ε' : T.obj q' ⟶ y} {εr : T.obj r ⟶ z} {ψ : x ⟶ z}
    (hb : b.hom ≫ s ≫ ν = u ≫ b'.hom) (hd : T.map u ≫ d' = d ≫ v)
    (he : e ≫ ψ = v ≫ e') (hψ : ψ = s' ≫ ν') (hn : T.map s ≫ ε' = ε ≫ s')
    (hε : ε = T.map b.inv ≫ d ≫ e) (hεr : εr = T.map b'.inv ≫ d' ≫ e') :
    ε' ≫ ν' = T.map ν ≫ εr := by
  rw [← cancel_epi (T.map s), reassoc_of% hn, ← hψ, hε, hεr]
  simp only [Category.assoc, he, ← reassoc_of% hd, ← Functor.map_comp_assoc]
  refine congrArg (fun q => T.map q ≫ _) ?_
  rw [← cancel_mono b'.hom]
  simp [← hb]

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D : PresentableLinearCategory.{w, w, w + 1} k}
  (σ : F ⟶ constPseudofunctor (LocallyDiscrete J) D)
  (C : J → Type w) [∀ j, SmallCategory (C j)] [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)]
  (y : ∀ j, C j ⥤ (F.obj ⟨j⟩).carrier) [∀ j, (y j).Additive] [∀ j, (y j).Linear k]
  [∀ j, (Canon.linearNerve k (y j)).Full] [∀ j, (Canon.linearNerve k (y j)).Faithful]
  (G : ∀ {i j : J}, (i ⟶ j) → (C i ⥤ C j))
  (a : ∀ {i j : J} (f : i ⟶ j), G f ⋙ y j ≅ y i ⋙ push F f)
  (κ : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l), G (f ≫ g) ≅ G f ⋙ G g)
  {D₀ : Type w} [SmallCategory D₀] [Preadditive D₀] [Linear k D₀]
  (z : D₀ ⥤ D.carrier) [z.Additive] [z.Linear k]
  [(Canon.linearNerve k z).Full] [(Canon.linearNerve k z).Faithful]
  (incl : ∀ j, C j ⥤ D₀) (η : ∀ {i j : J} (f : i ⟶ j), G f ⋙ incl j ≅ incl i)
  (b : ∀ j, incl j ⋙ z ≅ y j ⋙ (σ.app ⟨j⟩).functor)

omit [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)] [∀ j, (y j).Additive] [∀ j, (y j).Linear k]
  [∀ j, (Canon.linearNerve k (y j)).Full]
  [∀ j, (Canon.linearNerve k (y j)).Faithful] in
/-- A cocone gives a compatible family of functors out of the generators: the cocycle law of its
isomorphisms at the arrows. -/
theorem generators_cocycle
    (hκ : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : C i),
      (y l).map ((κ f g).hom.app x) ≫ (a g).hom.app ((G f).obj x) ≫
          (push F g).map ((a f).hom.app x) =
        (a (f ≫ g)).hom.app x ≫ (pushComp F f g).hom.app ((y i).obj x))
    {E : PresentableLinearCategory.{w, w, w + 1} k} (τ : F ⟶ constPseudofunctor _ E)
    {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : C i) :
    (τ.app ⟨l⟩).functor.map ((a (f ≫ g)).hom.app x) ≫
        (natIso τ (f ≫ g)).hom.app ((y i).obj x) =
      (τ.app ⟨l⟩).functor.map ((y l).map ((κ f g).hom.app x)) ≫
        ((τ.app ⟨l⟩).functor.map ((a g).hom.app ((G f).obj x)) ≫
            (natIso τ g).hom.app ((y j).obj ((G f).obj x))) ≫
          (τ.app ⟨j⟩).functor.map ((a f).hom.app x) ≫ (natIso τ f).hom.app ((y i).obj x) := by
  have hn := (natIso τ g).hom.naturality ((a f).hom.app x)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [natIso_comp, ← Functor.map_comp_assoc, ← hκ f g x]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [← reassoc_of% hn]

/-- **Locality of the generators makes the cocone a bicolimit.** -/
theorem isBicolimit_of_generators
    (hκ : ∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : C i),
      (y l).map ((κ f g).hom.app x) ≫ (a g).hom.app ((G f).obj x) ≫
          (push F g).map ((a f).hom.app x) =
        (a (f ≫ g)).hom.app x ≫ (pushComp F f g).hom.app ((y i).obj x))
    (hb : ∀ {i j : J} (f : i ⟶ j) (x : C i),
      (b j).hom.app ((G f).obj x) ≫ (σ.app ⟨j⟩).functor.map ((a f).hom.app x) ≫
          (natIso σ f).hom.app ((y i).obj x) =
        z.map ((η f).hom.app x) ≫ (b i).hom.app x)
    (hfree : ∀ {E : PresentableLinearCategory.{w, w, w + 1} k} (Φ : D₀ ⥤ E.carrier),
      Φ.Additive → Φ.Linear k → ∃ T : D ⟶ E, Nonempty (z ⋙ T.functor ≅ Φ))
    (hlocal : ∀ {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
      (Ψ : ∀ j, C j ⥤ E) [∀ j, (Ψ j).Additive] [∀ j, (Ψ j).Linear k]
      (ψ : ∀ {i j : J} (f : i ⟶ j), G f ⋙ Ψ j ≅ Ψ i),
      (∀ {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : C i), (ψ (f ≫ g)).hom.app x =
        (Ψ l).map ((κ f g).hom.app x) ≫ (ψ g).hom.app ((G f).obj x) ≫ (ψ f).hom.app x) →
      ∃ Φ : D₀ ⥤ E, Φ.Additive ∧ Φ.Linear k ∧ ∃ e : ∀ j, incl j ⋙ Φ ≅ Ψ j,
        ∀ {i j : J} (f : i ⟶ j) (x : C i), (e j).hom.app ((G f).obj x) ≫ (ψ f).hom.app x =
          Φ.map ((η f).hom.app x) ≫ (e i).hom.app x)
    (hunique : ∀ {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
      (Φ Φ' : D₀ ⥤ E) [Φ.Additive] [Φ.Linear k] [Φ'.Additive] [Φ'.Linear k]
      (α : ∀ j, incl j ⋙ Φ ⟶ incl j ⋙ Φ'),
      (∀ {i j : J} (f : i ⟶ j) (x : C i), Φ.map ((η f).hom.app x) ≫ (α i).app x =
        (α j).app ((G f).obj x) ≫ Φ'.map ((η f).hom.app x)) →
      ∃! β : Φ ⟶ Φ', ∀ j, Functor.whiskerLeft (incl j) β = α j) :
    Canon.IsBicolimit σ := by
  intro E
  -- the family on the generators which a compatible family of isomorphisms gives extends
  have hlift {φ φ' : D ⟶ E}
      (M : ∀ j : J, (σ.app ⟨j⟩).functor ⋙ φ.functor ≅ (σ.app ⟨j⟩).functor ⋙ φ'.functor)
      (hM : ∀ {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier),
        (M j).hom.app ((push F f).obj X) ≫ φ'.functor.map ((natIso σ f).hom.app X) =
          φ.functor.map ((natIso σ f).hom.app X) ≫ (M i).hom.app X) :
      ∃ β : z ⋙ φ.functor ⟶ z ⋙ φ'.functor, ∀ j x, β.app ((incl j).obj x) =
        φ.functor.map ((b j).hom.app x) ≫ (M j).hom.app ((y j).obj x) ≫
          φ'.functor.map ((b j).inv.app x) := by
    obtain ⟨β, hβ, -⟩ := hunique (z ⋙ φ.functor) (z ⋙ φ'.functor)
      (fun j => Functor.whiskerRight (b j).hom φ.functor ≫
        Functor.whiskerLeft (y j) (M j).hom ≫
          Functor.whiskerRight (b j).inv φ'.functor) fun {i j} f x =>
      generators_square φ.functor φ'.functor ((b j).app _) ((b i).app x) (hb f x)
        (hM f _) ((M j).hom.naturality ((a f).hom.app x))
    exact ⟨β, fun j x => congr_app (hβ j) x⟩
  have hext {φ φ' : D ⟶ E} (β β' : z ⋙ φ.functor ⟶ z ⋙ φ'.functor)
      (h : ∀ j x, β.app ((incl j).obj x) = β'.app ((incl j).obj x)) : β = β' := by
    refine (hunique (z ⋙ φ.functor) (z ⋙ φ'.functor) (fun j => Functor.whiskerLeft (incl j) β)
      fun {i j} f x => β.naturality ((η f).hom.app x)).unique (fun _ => rfl)
        fun j => NatTrans.ext (funext fun x => (h j x).symm)
  have : (coconePostcomp σ E).Faithful := ⟨fun {φ φ' η₁ η₂} e => by
    refine CoreHom.ext (Iso.ext (natTrans_ext_of_restriction k z fun x => ?_))
    refine congr_app (hext (Functor.whiskerLeft z η₁.iso.hom) (Functor.whiskerLeft z η₂.iso.hom)
      fun j x => ?_) x
    have e' := congrArg (fun q => q.iso.hom.app ((y j).obj x))
      (congrArg (fun q => q.as.app ⟨j⟩) e)
    exact (app_eq_conj η₁.iso.hom ((b j).app x)).trans
      ((congrArg (fun q => φ.functor.map ((b j).hom.app x) ≫ q ≫ _) e').trans
        (app_eq_conj η₂.iso.hom ((b j).app x)).symm)⟩
  have : (coconePostcomp σ E).Full := ⟨fun {φ φ'} m => by
    let M (j : J) := (m.as.app ⟨j⟩).iso
    have hM {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier) :
        (M j).hom.app ((push F f).obj X) ≫ φ'.functor.map ((natIso σ f).hom.app X) =
          φ.functor.map ((natIso σ f).hom.app X) ≫ (M i).hom.app X :=
      ((congrArg (_ ≫ ·) (natIso_postcomp σ φ' f X)).symm.trans (modification_natIso m f X)).trans
        (congrArg (· ≫ _) (natIso_postcomp σ φ f X))
    obtain ⟨β, hβ⟩ := hlift M hM
    obtain ⟨β', hβ'⟩ := hlift (φ := φ') (φ' := φ) (fun j => (M j).symm) fun {i j} f X =>
      (Iso.eq_comp_inv ((M i).app X)).2 (((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hM f X).symm)).trans ((M j).inv_hom_id_app_assoc _ _))
    let e : z ⋙ φ.functor ≅ z ⋙ φ'.functor :=
      ⟨β, β', hext _ _ fun j x => ((congrArg₂ (· ≫ ·) (hβ j x) (hβ' j x))).trans
        (conj_inv_comp φ.functor φ'.functor ((b j).app x) ((M j).app ((y j).obj x))),
        hext _ _ fun j x => ((congrArg₂ (· ≫ ·) (hβ' j x) (hβ j x))).trans
          (conj_inv_comp φ'.functor φ.functor ((b j).app x) ((M j).app ((y j).obj x)).symm)⟩
    obtain ⟨ε, hε⟩ := exists_iso_of_restriction k z e
    refine ⟨⟨ε⟩, Pseudofunctor.StrongTrans.homCategory.ext fun j =>
      PresentableLinearCategory.hom₂_ext fun X => ?_⟩
    refine congr_app (natTrans_ext_of_restriction k (y j.as)
      (A := (σ.app j).functor ⋙ φ.functor) (A' := (σ.app j).functor ⋙ φ'.functor)
      (α := Functor.whiskerLeft (σ.app j).functor ε.hom) (β := (m.as.app j).iso.hom)
      fun x => ?_) X
    have h := (app_eq_conj ε.hom ((b j.as).app x)).symm.trans ((hε _).trans (hβ j.as x))
    exact (cancel_mono (φ'.functor.map ((b j.as).app x).inv)).1
      ((cancel_epi (φ.functor.map ((b j.as).app x).hom)).1 h)⟩
  have : (coconePostcomp σ E).EssSurj := ⟨fun τ => by
    let ψ {i j : J} (f : i ⟶ j) :
        G f ⋙ y j ⋙ (τ.app ⟨j⟩).functor ≅ y i ⋙ (τ.app ⟨i⟩).functor :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (a f) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (y i) (natIso τ f)
    have hψ {i j : J} (f : i ⟶ j) (x : C i) : (ψ f).hom.app x =
        (τ.app ⟨j⟩).functor.map ((a f).hom.app x) ≫
          (natIso τ f).hom.app ((y i).obj x) := by
      simp [ψ]
    let Ψ (j : J) : C j ⥤ E.carrier := y j ⋙ (τ.app ⟨j⟩).functor
    have hΨ (j : J) : (Ψ j).Additive := inferInstanceAs (y j ⋙ (τ.app ⟨j⟩).functor).Additive
    have hΨ' (j : J) : (Ψ j).Linear k :=
      inferInstanceAs ((y j ⋙ (τ.app ⟨j⟩).functor).Linear k)
    obtain ⟨Φ, hΦa, hΦl, e, he⟩ := hlocal Ψ (fun {i j} f => ψ f) fun f g x => by
        rw [hψ, hψ, hψ]
        exact generators_cocycle C y G a κ hκ τ f g x
    obtain ⟨T, ⟨eT⟩⟩ := hfree Φ hΦa hΦl
    let c (j : J) : y j ⋙ (σ.app ⟨j⟩).functor ⋙ T.functor ≅ y j ⋙ (τ.app ⟨j⟩).functor :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (b j).symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (incl j) eT ≪≫ e j
    choose ε hε using fun j => exists_iso_of_restriction k (y j)
      (A := (σ.app ⟨j⟩).functor ⋙ T.functor) (A' := (τ.app ⟨j⟩).functor) (c j)
    have hc (j : J) (x : C j) : (ε j).hom.app ((y j).obj x) =
        T.functor.map ((b j).inv.app x) ≫ eT.hom.app ((incl j).obj x) ≫ (e j).hom.app x :=
      (hε j x).trans (by simp [c])
    refine ⟨T, ⟨coconeIsoOfComponents ε fun {i j} f X => ?_⟩⟩
    refine Eq.trans ?_ (congrArg (· ≫ (ε i).hom.app X) (natIso_postcomp σ T f X)).symm
    refine congr_app (natTrans_ext_of_restriction k (y i)
      (A := push F f ⋙ (σ.app ⟨j⟩).functor ⋙ T.functor) (A' := (τ.app ⟨i⟩).functor)
      (α := Functor.whiskerLeft (push F f) (ε j).hom ≫ (natIso τ f).hom)
      (β := Functor.whiskerRight (natIso σ f).hom T.functor ≫ (ε i).hom) fun x => ?_) X
    exact extension_square T.functor ((b j).app _) ((b i).app x) inferInstance (hb f x)
      (eT.hom.naturality ((η f).hom.app x)) (he f x) (hψ f x)
      ((ε j).hom.naturality ((a f).hom.app x)) (hc j _) (hc i x)⟩
  exact Functor.IsEquivalence.mk

end FactorizationHomology.Bridge

end
