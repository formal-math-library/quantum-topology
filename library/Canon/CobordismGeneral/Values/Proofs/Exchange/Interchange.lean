import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom

/-!
# Functors of two variables which commute with composition

Between three bicategories let functors of two variables on 1-morphisms commute with composition,
naturally.  Then their restrictions at identities commute with composition with one 1-morphism,
and a 1-morphism of one variable slides past one of the other.

## Main definitions and results

* `CobordismGeneral.Exchange.pairPostIso`, `pairPreIso`
* `CobordismGeneral.Exchange.atRight`, `atLeft`: the restrictions at identities.
* `CobordismGeneral.Exchange.atRightPostIso`, `atRightPreIso`, `atLeftPostIso`, `atLeftPreIso`
* `CobordismGeneral.Exchange.restrictTwiceIso`, `restrictTwiceLeftIso`: restricting twice.
* `CobordismGeneral.Exchange.slideRightIso`, `slideLeftIso`
-/

noncomputable section

open CategoryTheory Bicategory

namespace CobordismGeneral.Exchange

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]
  {R : Type u₃} [Bicategory.{w₃, v₃} R]
  {a a' a'' : P} {b b' b'' : Q} {d d' d'' : R}

/-- That three functors of two variables commute with composition. -/
abbrev PairInterchange (T : (a ⟶ a') × (b ⟶ b') ⥤ (d ⟶ d'))
    (T' : (a' ⟶ a'') × (b' ⟶ b'') ⥤ (d' ⟶ d'')) (T'' : (a ⟶ a'') × (b ⟶ b'') ⥤ (d ⟶ d'')) :=
  T.prod T' ⋙ compFunctor d d' d'' ≅
    Functor.prod'
        ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙ compFunctor a a' a'')
        ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙ compFunctor b b' b'') ⋙
      T''

section Pair

variable {T : (a ⟶ a') × (b ⟶ b') ⥤ (d ⟶ d')} {T' : (a' ⟶ a'') × (b' ⟶ b'') ⥤ (d' ⟶ d'')}
  {T'' : (a ⟶ a'') × (b ⟶ b'') ⥤ (d ⟶ d'')} (ι : PairInterchange T T' T'')

/-- A pair followed by a fixed pair, naturally in the first. -/
def pairPostIso (g : a' ⟶ a'') (h : b' ⟶ b'') :
    T ⋙ (postcomposing d d' d'').obj (T'.obj (g, h)) ≅
      ((postcomposing a a' a'').obj g).prod ((postcomposing b b' b'').obj h) ⋙ T'' :=
  NatIso.ofComponents (fun p => ι.app (p, (g, h))) fun {p q} φ => by
    have e := ι.hom.naturality (X := (p, (g, h))) (Y := (q, (g, h))) (Prod.mkHom φ (𝟙 (g, h)))
    simp [compFunctor] at e
    erw [Category.comp_id, Category.comp_id, Category.comp_id] at e
    exact e

/-- A fixed pair followed by a pair, naturally in the last. -/
def pairPreIso (g : a ⟶ a') (h : b ⟶ b') :
    T' ⋙ (precomposing d d' d'').obj (T.obj (g, h)) ≅
      ((precomposing a a' a'').obj g).prod ((precomposing b b' b'').obj h) ⋙ T'' :=
  NatIso.ofComponents (fun p => ι.app ((g, h), p)) fun {p q} φ => by
    have e := ι.hom.naturality (X := ((g, h), p)) (Y := ((g, h), q)) (Prod.mkHom (𝟙 (g, h)) φ)
    simp [compFunctor] at e
    exact e

end Pair

/-- A functor of two variables at the identity of the second. -/
abbrev atRight (T : (a ⟶ a') × (b ⟶ b) ⥤ (d ⟶ d')) : (a ⟶ a') ⥤ (d ⟶ d') :=
  (𝟭 (a ⟶ a')).prod' ((Functor.const _).obj (𝟙 b)) ⋙ T

/-- A functor of two variables at the identity of the first. -/
abbrev atLeft (T : (a ⟶ a) × (b ⟶ b') ⥤ (d ⟶ d')) : (b ⟶ b') ⥤ (d ⟶ d') :=
  ((Functor.const _).obj (𝟙 a)).prod' (𝟭 (b ⟶ b')) ⋙ T

section Right

variable {T : (a ⟶ a') × (b ⟶ b) ⥤ (d ⟶ d')} {T' : (a' ⟶ a'') × (b ⟶ b) ⥤ (d' ⟶ d'')}
  {T'' : (a ⟶ a'') × (b ⟶ b) ⥤ (d ⟶ d'')} (ι : PairInterchange T T' T'')

/-- Restricted at an identity, composing afterwards is composing afterwards. -/
def atRightPostIso (g : a' ⟶ a'') :
    (postcomposing a a' a'').obj g ⋙ atRight T'' ≅
      atRight T ⋙ (postcomposing d d' d'').obj ((atRight T').obj g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := (postcomposing a a' a'').obj g ⋙ (𝟭 _).prod' ((Functor.const _).obj (𝟙 b)))
        (G := (𝟭 _).prod' ((Functor.const _).obj (𝟙 b)) ⋙
          ((postcomposing a a' a'').obj g).prod ((postcomposing b b b).obj (𝟙 b)))
        (fun f => Iso.prod (Iso.refl (f ≫ g)) (ρ_ (𝟙 b)).symm)
        fun φ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (by simp; rfl)) T'' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPostIso ι g (𝟙 b)).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Restricted at an identity, composing first is composing first. -/
def atRightPreIso (g : a ⟶ a') :
    (precomposing a a' a'').obj g ⋙ atRight T'' ≅
      atRight T' ⋙ (precomposing d d' d'').obj ((atRight T).obj g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := (precomposing a a' a'').obj g ⋙ (𝟭 _).prod' ((Functor.const _).obj (𝟙 b)))
        (G := (𝟭 _).prod' ((Functor.const _).obj (𝟙 b)) ⋙
          ((precomposing a a' a'').obj g).prod ((precomposing b b b).obj (𝟙 b)))
        (fun f => Iso.prod (Iso.refl (g ≫ f)) (λ_ (𝟙 b)).symm)
        fun φ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (by simp; rfl)) T'' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPreIso ι g (𝟙 b)).symm ≪≫
    (Functor.associator _ _ _).symm

end Right

section Left

variable {T : (a ⟶ a) × (b ⟶ b') ⥤ (d ⟶ d')} {T' : (a ⟶ a) × (b' ⟶ b'') ⥤ (d' ⟶ d'')}
  {T'' : (a ⟶ a) × (b ⟶ b'') ⥤ (d ⟶ d'')} (ι : PairInterchange T T' T'')

/-- Restricted at an identity of the first, composing afterwards is composing afterwards. -/
def atLeftPostIso (g : b' ⟶ b'') :
    (postcomposing b b' b'').obj g ⋙ atLeft T'' ≅
      atLeft T ⋙ (postcomposing d d' d'').obj ((atLeft T').obj g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := (postcomposing b b' b'').obj g ⋙ ((Functor.const _).obj (𝟙 a)).prod' (𝟭 _))
        (G := ((Functor.const _).obj (𝟙 a)).prod' (𝟭 _) ⋙
          ((postcomposing a a a).obj (𝟙 a)).prod ((postcomposing b b' b'').obj g))
        (fun f => Iso.prod (ρ_ (𝟙 a)).symm (Iso.refl (f ≫ g)))
        fun φ => Prod.ext (by simp; rfl)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) T'' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPostIso ι (𝟙 a) g).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Restricted at an identity of the first, composing first is composing first. -/
def atLeftPreIso (g : b ⟶ b') :
    (precomposing b b' b'').obj g ⋙ atLeft T'' ≅
      atLeft T' ⋙ (precomposing d d' d'').obj ((atLeft T).obj g) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := (precomposing b b' b'').obj g ⋙ ((Functor.const _).obj (𝟙 a)).prod' (𝟭 _))
        (G := ((Functor.const _).obj (𝟙 a)).prod' (𝟭 _) ⋙
          ((precomposing a a a).obj (𝟙 a)).prod ((precomposing b b' b'').obj g))
        (fun f => Iso.prod (λ_ (𝟙 a)).symm (Iso.refl (g ≫ f)))
        fun φ => Prod.ext (by simp; rfl)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) T'' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPreIso ι (𝟙 a) g).symm ≪≫
    (Functor.associator _ _ _).symm

end Left

/-- A 1-morphism between the two identities can be moved from one side to the other, naturally. -/
theorem whiskerRight_id_comp_unitors {S : Type*} [Bicategory S] {x y : S} {f f' : x ⟶ y}
    (φ : f ⟶ f') : φ ▷ 𝟙 y ≫ (ρ_ f' ≪≫ (λ_ f').symm).hom =
      (ρ_ f ≪≫ (λ_ f).symm).hom ≫ 𝟙 x ◁ φ := by
  simp

section Twice

variable {A B C D E T : Type*} [Category A] [Category B] [Category C] [Category D] [Category E]
  [Category T] {F : A × B ⥤ D} {G : D × C ⥤ T} {H : B × C ⥤ E} {L : A × E ⥤ T}

/-- Two functors of two variables with an associativity isomorphism, restricted at fixed objects,
are the restriction of the other bracketing at their value. -/
def restrictTwiceIso
    (α : ((𝟭 A).prod (CategoryTheory.Prod.fst B C) ⋙ F).prod'
        (CategoryTheory.Prod.snd A (B × C) ⋙ CategoryTheory.Prod.snd B C) ⋙ G ≅
      (CategoryTheory.Prod.fst A (B × C)).prod' (CategoryTheory.Prod.snd A (B × C) ⋙ H) ⋙ L)
    {x : B} {y : C} {z : E} (i : H.obj (x, y) ≅ z) :
    ((𝟭 A).prod' ((Functor.const A).obj x) ⋙ F) ⋙ (𝟭 D).prod' ((Functor.const D).obj y) ⋙ G ≅
      (𝟭 A).prod' ((Functor.const A).obj z) ⋙ L :=
  NatIso.ofComponents (fun f => α.app (f, x, y) ≪≫ L.mapIso (Iso.prod (Iso.refl f) i))
    fun {f f'} φ => by
      have e := α.hom.naturality (X := (f, x, y)) (Y := (f', x, y))
        (Prod.mkHom φ (Prod.mkHom (𝟙 x) (𝟙 y)))
      simp at e ⊢
      rw [reassoc_of% e, ← Functor.map_comp]
      congr 2
      exact Prod.ext (Category.comp_id φ) (Category.id_comp i.hom)

/-- The same for two fixed objects in front. -/
def restrictTwiceLeftIso
    (α : ((𝟭 A).prod (CategoryTheory.Prod.fst B C) ⋙ F).prod'
        (CategoryTheory.Prod.snd A (B × C) ⋙ CategoryTheory.Prod.snd B C) ⋙ G ≅
      (CategoryTheory.Prod.fst A (B × C)).prod' (CategoryTheory.Prod.snd A (B × C) ⋙ H) ⋙ L)
    {x : A} {y : B} {z : D} (i : F.obj (x, y) ≅ z) :
    (((Functor.const C).obj y).prod' (𝟭 C) ⋙ H) ⋙ ((Functor.const E).obj x).prod' (𝟭 E) ⋙ L ≅
      ((Functor.const C).obj z).prod' (𝟭 C) ⋙ G :=
  NatIso.ofComponents (fun f => (α.app (x, y, f)).symm ≪≫ G.mapIso (Iso.prod i (Iso.refl f)))
    fun {f f'} φ => by
      have e := α.inv.naturality (X := (x, y, f)) (Y := (x, y, f'))
        (Prod.mkHom (𝟙 x) (Prod.mkHom (𝟙 y) φ))
      simp at e ⊢
      rw [reassoc_of% e, ← Functor.map_comp]
      congr 2
      exact Prod.ext (Category.id_comp i.hom) (Category.comp_id φ)

end Twice

section Slide

variable {e : R} {T₁ : (a ⟶ a') × (b ⟶ b) ⥤ (d ⟶ d')} {T₁' : (a' ⟶ a') × (b ⟶ b') ⥤ (d' ⟶ d'')}
  {T₂ : (a ⟶ a) × (b ⟶ b') ⥤ (d ⟶ e)} {T₂' : (a ⟶ a') × (b' ⟶ b') ⥤ (e ⟶ d'')}
  {T : (a ⟶ a') × (b ⟶ b') ⥤ (d ⟶ d'')}

/-- A 1-morphism of the first variable slides past a fixed one of the second. -/
def slideRightIso (ι₁ : PairInterchange T₁ T₁' T) (ι₂ : PairInterchange T₂ T₂' T) (v : b ⟶ b') :
    atRight T₁ ⋙ (postcomposing d d' d'').obj ((atLeft T₁').obj v) ≅
      atRight T₂' ⋙ (precomposing d e d'').obj ((atLeft T₂).obj v) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPostIso ι₁ (𝟙 a') v) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := (𝟭 _).prod' ((Functor.const _).obj (𝟙 b)) ⋙
          ((postcomposing a a' a').obj (𝟙 a')).prod ((postcomposing b b b').obj v))
        (G := (𝟭 _).prod' ((Functor.const _).obj (𝟙 b')) ⋙
          ((precomposing a a a').obj (𝟙 a)).prod ((precomposing b b' b').obj v))
        (fun f => Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ v ≪≫ (ρ_ v).symm))
        fun φ => Prod.ext (whiskerRight_id_comp_unitors φ)
          (by simp [postcomposing, precomposing]
              exact (Category.id_comp _).trans (Category.comp_id _).symm)) T ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPreIso ι₂ (𝟙 a) v).symm ≪≫
    (Functor.associator _ _ _).symm

end Slide

section SlideLeft

variable {e : R} {T₁ : (a ⟶ a) × (b ⟶ b') ⥤ (d ⟶ d')} {T₁' : (a ⟶ a') × (b' ⟶ b') ⥤ (d' ⟶ d'')}
  {T₂ : (a ⟶ a') × (b ⟶ b) ⥤ (d ⟶ e)} {T₂' : (a' ⟶ a') × (b ⟶ b') ⥤ (e ⟶ d'')}
  {T : (a ⟶ a') × (b ⟶ b') ⥤ (d ⟶ d'')}

/-- A 1-morphism of the second variable slides past a fixed one of the first. -/
def slideLeftIso (ι₁ : PairInterchange T₁ T₁' T) (ι₂ : PairInterchange T₂ T₂' T) (u : a ⟶ a') :
    atLeft T₁ ⋙ (postcomposing d d' d'').obj ((atRight T₁').obj u) ≅
      atLeft T₂' ⋙ (precomposing d e d'').obj ((atRight T₂).obj u) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPostIso ι₁ u (𝟙 b')) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents
        (F := ((Functor.const _).obj (𝟙 a)).prod' (𝟭 _) ⋙
          ((postcomposing a a a').obj u).prod ((postcomposing b b' b').obj (𝟙 b')))
        (G := ((Functor.const _).obj (𝟙 a')).prod' (𝟭 _) ⋙
          ((precomposing a a' a').obj u).prod ((precomposing b b b').obj (𝟙 b)))
        (fun f => Iso.prod (λ_ u ≪≫ (ρ_ u).symm) (ρ_ f ≪≫ (λ_ f).symm))
        fun φ => Prod.ext
          (by simp [postcomposing, precomposing]
              exact (Category.id_comp _).trans (Category.comp_id _).symm)
          (whiskerRight_id_comp_unitors φ)) T ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pairPreIso ι₂ u (𝟙 b)).symm ≪≫
    (Functor.associator _ _ _).symm

end SlideLeft

end CobordismGeneral.Exchange
