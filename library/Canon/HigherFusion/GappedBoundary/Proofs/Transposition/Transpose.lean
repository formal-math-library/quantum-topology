/-
Transposition along a unit and a counit in compositions of arrow spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Whiskering

/-!
# Transposition

Let `f₁`, `g`, `f₂` be a composable triple with composites `q` of the first two and `p` of the
last two, let `η` go from a unit to `q` and `c` from `f₁` to `fx`. Whiskering by `c` and
precomposing with the whiskering of `η` by `f₂` sends the arrows from `p` to `d` to the arrows
from `f₂` to the composite of `fx` and `d`. It is an equivalence when, near the triple, some counit
gives
invertible composites on both sides.

* `HigherFusion.transposeArrow`: the functor.
* `HigherFusion.nonempty_transposeArrow_whisker`: after whiskering and composition with an arrow
  it is composition with a fixed arrow, naturally.
* `HigherFusion.isEquivalence_transposeArrow`: the equivalence.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Category

/-- A functor with equivalences as composites on both sides is an equivalence. -/
theorem isEquivalence_of_comp_comp {𝒞 𝒟 𝒞' 𝒟' : Type*} [Category 𝒞] [Category 𝒟] [Category 𝒞']
    [Category 𝒟'] (Q : 𝒟' ⥤ 𝒞) (T : 𝒞 ⥤ 𝒟) (Q' : 𝒟 ⥤ 𝒞') (h : (Q ⋙ T).IsEquivalence)
    (h' : (T ⋙ Q').IsEquivalence) : T.IsEquivalence := by
  let X : 𝒟 ⥤ 𝒞 := (Q ⋙ T).inv ⋙ Q
  let Y : 𝒟 ⥤ 𝒞 := Q' ⋙ (T ⋙ Q').inv
  let eX : X ⋙ T ≅ 𝟭 _ := Functor.associator _ _ _ ≪≫ (Q ⋙ T).asEquivalence.counitIso
  let eY : T ⋙ Y ≅ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ (T ⋙ Q').asEquivalence.unitIso.symm
  let e : X ≅ Y := (Functor.rightUnitor X).symm ≪≫ Functor.isoWhiskerLeft X eY.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eX Y ≪≫ Functor.leftUnitor Y
  exact (CategoryTheory.Equivalence.mk T X (Functor.isoWhiskerLeft T e ≪≫ eY).symm eX
    ).isEquivalence_functor

end Category

section Fixed

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c d : Y.Obj}

/-- Composition with a fixed arrow first. -/
abbrev compLeft (c : Y.Obj) (k : hoCat (Y.homSpace a b)) :
    hoCat (Y.homSpace b c) ⥤ hoCat (Y.homSpace a c) :=
  Prod.sectR k _ ⋙ compFunctor hY a b c

/-- Composition with a fixed arrow last. -/
abbrev compRight (a : Y.Obj) (k : hoCat (Y.homSpace b c)) :
    hoCat (Y.homSpace a b) ⥤ hoCat (Y.homSpace a c) :=
  Prod.sectL _ k ⋙ compFunctor hY a b c

/-- Two compositions with fixed arrows last make one. -/
theorem nonempty_compRight_comp (k : hoCat (Y.homSpace b c)) (l : hoCat (Y.homSpace c d)) :
    Nonempty (compRight hY a k ⋙ compRight hY a l ≅
      compRight hY a ((compFunctor hY b c d).obj (k, l))) := by
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := d)
  let S : hoCat (Y.homSpace a b) ⥤
      hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) × hoCat (Y.homSpace c d) :=
    Prod.sectL _ (k, l)
  exact ⟨(NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      compRight hY a k ⋙ compRight hY a l ≅ S ⋙ prod.inverseAssociator _ _ _ ⋙
        (compFunctor hY a b c).prod (𝟭 _) ⋙ compFunctor hY a c d) ≪≫
    Functor.isoWhiskerLeft S α.symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hY a b d).map
        (Prod.ext rfl ((compFunctor hY b c d).map_id (k, l)))⟩

/-- Two compositions with fixed arrows first make one. -/
theorem nonempty_compLeft_comp (k : hoCat (Y.homSpace a b)) (l : hoCat (Y.homSpace b c)) :
    Nonempty (compLeft hY d l ⋙ compLeft hY d k ≅
      compLeft hY d ((compFunctor hY a b c).obj (k, l))) := by
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := d)
  let S : hoCat (Y.homSpace c d) ⥤
      hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) × hoCat (Y.homSpace c d) :=
    Prod.sectR l _ ⋙ Prod.sectR k _
  exact ⟨(NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      compLeft hY d l ⋙ compLeft hY d k ≅
        S ⋙ (𝟭 _).prod (compFunctor hY b c d) ⋙ compFunctor hY a b d) ≪≫
    Functor.isoWhiskerLeft S α ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hY a c d).map
        (Prod.ext ((compFunctor hY a b c).map_id (k, l)) rfl)⟩

/-- Compositions with fixed arrows first and last commute. -/
theorem nonempty_compLeft_compRight (k : hoCat (Y.homSpace a b)) (l : hoCat (Y.homSpace c d)) :
    Nonempty (compLeft hY c k ⋙ compRight hY a l ≅ compRight hY b l ⋙ compLeft hY d k) := by
  obtain ⟨α⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := d)
  let S : hoCat (Y.homSpace b c) ⥤
      hoCat (Y.homSpace a b) × hoCat (Y.homSpace b c) × hoCat (Y.homSpace c d) :=
    Prod.sectL _ l ⋙ Prod.sectR k _
  exact ⟨(NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      compLeft hY c k ⋙ compRight hY a l ≅ S ⋙ prod.inverseAssociator _ _ _ ⋙
        (compFunctor hY a b c).prod (𝟭 _) ⋙ compFunctor hY a c d) ≪≫
    Functor.isoWhiskerLeft S α.symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Fixed

variable {n : ℕ} {A A₁ B U D D₁ : NUpleSimplicialSpace.{v} (n + 2)} {mq : CompSpan A₁ B U}
  {mp : CompSpan B A D} {mc : CompSpan B A₁ D₁} {la : CompSpan U A A} {ra : CompSpan A₁ D A}
  {dd : CompSpan D₁ D D} (hA : IsCompleteNFoldSegal A) (hD : IsCompleteNFoldSegal D)
  {o o' : U.Obj} {f₁ fx : A₁.Obj} {f₂ r w : A.Obj} {g : B.Obj} {q : U.Obj} {p d : D.Obj}

/-- Transposition: whisker by `c`, then precompose with the whiskering of `η` by `f₂`. -/
def transposeArrow (σu : la.Point o f₂ f₂) (τ₁ : la.Point q f₂ r) (τ₂ : ra.Point f₁ p r)
    (σx : ra.Point fx d w) (η : hoCat (U.homSpace o q)) (c : hoCat (A₁.homSpace f₁ fx)) :
    hoCat (D.homSpace p d) ⥤ hoCat (A.homSpace f₂ w) :=
  ra.whiskerFst τ₂ σx c ⋙
    compLeft hA w ((la.comp σu τ₁).obj (η, hoCat.mk (A.idHom f₂)))

/-- **Transposition after whiskering**: the transpose of a whiskered arrow followed by a fixed
arrow is the arrow followed by a fixed one, naturally. -/
theorem nonempty_transposeArrow_whisker (T : CompSpan.Assoc mq ra la mp) (t t' : T.apex.Obj)
    {f₁' : A₁.Obj} {w' r' : A.Obj} {g' : B.Obj} {q' : U.Obj} {p' : D.Obj}
    (τ₃ : mq.Point f₁ g q) (τ₂ : ra.Point f₁ p r) (τ₁ : la.Point q f₂ r) (τ₀ : mp.Point g f₂ p)
    (τ₃' : mq.Point f₁' g' q') (τ₂' : ra.Point f₁' p' r') (τ₁' : la.Point q' w' r')
    (τ₀' : mp.Point g' w' p')
    (k₃ : objMap T.face₃ t = τ₃.pt) (k₂ : objMap T.face₂ t = τ₂.pt)
    (k₁ : objMap T.face₁ t = τ₁.pt) (k₀ : objMap T.face₀ t = τ₀.pt)
    (k₃' : objMap T.face₃ t' = τ₃'.pt) (k₂' : objMap T.face₂ t' = τ₂'.pt)
    (k₁' : objMap T.face₁ t' = τ₁'.pt) (k₀' : objMap T.face₀ t' = τ₀'.pt)
    (σu : la.Point o f₂ f₂) (σu' : la.Point o' w' w') {e : hoCat (U.homSpace o o')}
    (hσ : Nonempty (la.whiskerFst σu σu' e ≅ 𝟭 _)) (σx : ra.Point fx d w)
    (η : hoCat (U.homSpace o q)) (μ : hoCat (U.homSpace o' q'))
    {k : hoCat (A₁.homSpace f₁ f₁')} {k' : hoCat (A₁.homSpace f₁' fx)}
    {c : hoCat (A₁.homSpace f₁ fx)} (l : hoCat (B.homSpace g g'))
    (hk : (compFunctor ra.isPairSpan.fst_complete f₁ f₁' fx).obj (k, k') ≅ c)
    (hμ : (compFunctor la.isPairSpan.fst_complete o o' q').obj (e, μ) ≅
      (compFunctor la.isPairSpan.fst_complete o q q').obj (η, (mq.comp τ₃ τ₃').obj (k, l)))
    (e₀ : hoCat (D.homSpace p' d)) :
    Nonempty ((mp.whiskerFst τ₀ τ₀' l ⋙ compRight hD p e₀) ⋙
        transposeArrow hA σu τ₁ τ₂ σx η c ≅
      compRight hA f₂ ((compFunctor hA w' r' w).obj
        ((la.comp σu' τ₁').obj (μ, hoCat.mk (A.idHom w')),
          (ra.comp τ₂' σx).obj (k', e₀)))) := by
  obtain ⟨s⟩ := hσ
  let W := mp.whiskerFst τ₀ τ₀' l
  let R₂ := ra.whiskerFst τ₂ τ₂' k
  let L := (la.comp σu τ₁).obj (η, hoCat.mk (A.idHom f₂))
  obtain ⟨e₁⟩ := CompSpan.nonempty_whiskerFst_compRight ra hA τ₂ τ₂' σx hk e₀
  obtain ⟨e₂⟩ := CompSpan.nonempty_whiskerFst_assoc T t t' τ₃ τ₃' τ₂ τ₂' τ₁ τ₁' τ₀ τ₀' k₃ k₃' k₂
    k₂' k₁ k₁' k₀ k₀' (k := k) (l := l) (Iso.refl _)
  obtain ⟨e₃⟩ := CompSpan.nonempty_whiskerFst_exchange la hA σu τ₁ σu' τ₁' (Iso.refl _) hμ
  obtain ⟨e₄⟩ := nonempty_compLeft_compRight hA L ((ra.comp τ₂' σx).obj (k', e₀))
  obtain ⟨e₅⟩ := nonempty_compRight_comp hA (a := f₂)
    ((la.comp σu' τ₁').obj (μ, hoCat.mk (A.idHom w'))) ((ra.comp τ₂' σx).obj (k', e₀))
  exact ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft W ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₁.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R₂ e₄.symm ≪≫ (Functor.associator _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e₂ _ ≪≫ e₃ ≪≫ Functor.isoWhiskerRight s _ ≪≫
            Functor.leftUnitor _) _ ≪≫ e₅⟩

/-- Whiskering back after whiskering along triples of the other kind is composition with fixed
arrows, naturally. -/
theorem nonempty_whisker_transposeArrow (S : CompSpan.Assoc mc mp dd ra) (s s' : S.apex.Obj)
    {f' f'' : A₁.Obj} {r' r'' : A.Obj} {g' g'' : B.Obj} {p' d' m m' : D.Obj} {m₁ m₁' : D₁.Obj}
    (ζ₃ : mc.Point g' f' m₁) (ζ₂ : mp.Point g' r' m) (ζ₁ : dd.Point m₁ p' m)
    (ζ₀ : ra.Point f' p' r') (ξ₃ : mc.Point g'' f'' m₁') (ξ₂ : mp.Point g'' r'' m')
    (ξ₁ : dd.Point m₁' d' m') (ξ₀ : ra.Point f'' d' r'')
    (k₃ : objMap S.face₃ s = ζ₃.pt) (k₂ : objMap S.face₂ s = ζ₂.pt)
    (k₁ : objMap S.face₁ s = ζ₁.pt) (k₀ : objMap S.face₀ s = ζ₀.pt)
    (k₃' : objMap S.face₃ s' = ξ₃.pt) (k₂' : objMap S.face₂ s' = ξ₂.pt)
    (k₁' : objMap S.face₁ s' = ξ₁.pt) (k₀' : objMap S.face₀ s' = ξ₀.pt)
    (τ₀ : mp.Point g f₂ p) (κ : hoCat (B.homSpace g g')) (a : hoCat (A₁.homSpace f' f''))
    (b : hoCat (B.homSpace g' g'')) (L : hoCat (A.homSpace f₂ r'))
    {c c' : D₁.Obj} (δ : dd.Point c p' p') (δ' : dd.Point c' d' d') {e : hoCat (D₁.homSpace c c')}
    (hδ : Nonempty (dd.whiskerFst δ δ' e ≅ 𝟭 _)) (ε : hoCat (D₁.homSpace m₁ c))
    (ε' : hoCat (D₁.homSpace m₁' c'))
    (hε : (compFunctor dd.isPairSpan.fst_complete m₁ m₁' c').obj
        ((mc.comp ζ₃ ξ₃).obj (b, a), ε') ≅
      (compFunctor dd.isPairSpan.fst_complete m₁ c c').obj (ε, e)) :
    Nonempty ((ra.whiskerFst ζ₀ ξ₀ a ⋙ compLeft hA r'' L) ⋙
        mp.whiskerFst τ₀ ξ₂ ((compFunctor mp.isPairSpan.fst_complete g g' g'').obj (κ, b)) ⋙
          compRight hD p ((dd.comp ξ₁ δ').obj (ε', hoCat.mk (D.idHom d'))) ≅
      compLeft hD d' ((compFunctor hD p m p').obj
        ((mp.comp τ₀ ζ₂).obj (κ, L), (dd.comp ζ₁ δ).obj (ε, hoCat.mk (D.idHom p'))))) := by
  obtain ⟨i⟩ := hδ
  let R := ra.whiskerFst ζ₀ ξ₀ a
  let W₂ := mp.whiskerFst ζ₂ ξ₂ b
  obtain ⟨e₁⟩ := CompSpan.nonempty_whiskerFst_compLeft mp hD τ₀ ζ₂ ξ₂ (Iso.refl _) L
  obtain ⟨e₂⟩ := CompSpan.nonempty_whiskerFst_assoc S s s' ζ₃ ξ₃ ζ₂ ξ₂ ζ₁ ξ₁ ζ₀ ξ₀ k₃ k₃' k₂ k₂'
    k₁ k₁' k₀ k₀' (k := b) (l := a) (Iso.refl _)
  obtain ⟨e₃⟩ := CompSpan.nonempty_whiskerFst_exchange dd hD ζ₁ δ ξ₁ δ' (Iso.refl _) hε
  obtain ⟨e₄⟩ := nonempty_compLeft_compRight hD ((mp.comp τ₀ ζ₂).obj (κ, L))
    ((dd.comp ξ₁ δ').obj (ε', hoCat.mk (D.idHom d')))
  obtain ⟨e₅⟩ := nonempty_compLeft_comp hD (d := d') ((mp.comp τ₀ ζ₂).obj (κ, L))
    ((dd.comp ζ₁ δ).obj (ε, hoCat.mk (D.idHom p')))
  exact ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft R ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₁.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft W₂ e₄ ≪≫ (Functor.associator _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e₂ _ ≪≫ e₃.symm ≪≫ Functor.isoWhiskerRight i _ ≪≫
            Functor.leftUnitor _) _ ≪≫ e₅⟩

/-- Transpositions at pairs joined by arrows differ by compositions with fixed arrows. -/
theorem nonempty_transposeArrow_change (σu : la.Point o f₂ f₂) (τ₁ : la.Point q f₂ r)
    (τ₂ : ra.Point f₁ p r) (σx : ra.Point fx d w) (η : hoCat (U.homSpace o q))
    {c : hoCat (A₁.homSpace f₁ fx)}
    {f' f'' : A₁.Obj} {r' r'' : A.Obj} {p' d' : D.Obj} (ζ₀ : ra.Point f' p' r')
        (ξ₀ : ra.Point f'' d' r'')
    (α : hoCat (A₁.homSpace f₁ f')) (a : hoCat (A₁.homSpace f' f''))
    (β : hoCat (D.homSpace p p')) (γ : hoCat (D.homSpace d d')) {a' : hoCat (A₁.homSpace fx f'')}
    (ha : (compFunctor ra.isPairSpan.fst_complete f₁ fx f'').obj (c, a') ≅
      (compFunctor ra.isPairSpan.fst_complete f₁ f' f'').obj (α, a)) :
    Nonempty (compLeft hD d β ⋙ transposeArrow hA σu τ₁ τ₂ σx η c ⋙
        compRight hA f₂ ((ra.comp σx ξ₀).obj (a', γ)) ≅
      compRight hD p' γ ⋙ ra.whiskerFst ζ₀ ξ₀ a ⋙ compLeft hA r''
        ((compFunctor hA f₂ r r').obj ((la.comp σu τ₁).obj (η, hoCat.mk (A.idHom f₂)),
          (ra.comp τ₂ ζ₀).obj (α, β)))) := by
  let L := (la.comp σu τ₁).obj (η, hoCat.mk (A.idHom f₂))
  let αa := (compFunctor ra.isPairSpan.fst_complete f₁ f' f'').obj (α, a)
  let R := ra.whiskerFst τ₂ σx c
  obtain ⟨e₁⟩ := CompSpan.nonempty_whiskerFst_compLeft ra hA τ₂ ζ₀ ξ₀ (Iso.refl αa) β
  obtain ⟨e₂⟩ := CompSpan.nonempty_whiskerFst_compRight ra hA τ₂ σx ξ₀ ha γ
  obtain ⟨e₃⟩ := nonempty_compLeft_compRight hA L ((ra.comp σx ξ₀).obj (a', γ))
  obtain ⟨e₄⟩ := nonempty_compLeft_comp hA (d := r'') L ((ra.comp τ₂ ζ₀).obj (α, β))
  obtain ⟨e₅⟩ := nonempty_compLeft_compRight hD β γ
  exact ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R e₃ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₂ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e₅ _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ e₁.symm) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ e₄)⟩

/-- An isomorphism of objects of the homotopy category gives an invertible class of arrows. -/
theorem exists_isIso_homMk {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 1)} (hY : IsNFoldSegal Y)
    {a b : Y.Obj} (e : hoCat.mk a ≅ hoCat.mk b) :
    ∃ k : (Y.homSpace a b).Obj, IsIso (hoCat.homMk k) := by
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hY.isSegalSpace_zeroSlice e.hom
  exact ⟨k, hk ▸ inferInstance⟩

/-- **Transposition is an equivalence** when, near the triple, counits exist that make the
composites on both sides invertible. -/
theorem isEquivalence_transposeArrow (T : CompSpan.Assoc mq ra la mp) (t : T.apex.Obj)
    (τ₃ : mq.Point f₁ g q) (τ₂ : ra.Point f₁ p r) (τ₁ : la.Point q f₂ r) (τ₀ : mp.Point g f₂ p)
    (k₃ : objMap T.face₃ t = τ₃.pt) (k₂ : objMap T.face₂ t = τ₂.pt)
    (k₁ : objMap T.face₁ t = τ₁.pt) (k₀ : objMap T.face₀ t = τ₀.pt)
    {oU : A.Obj → U.Obj} (σ : ∀ c, la.Point (oU c) c c)
    (hσ : ∀ c c', ∃ e : hoCat (U.homSpace (oU c) (oU c')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (la.whiskerFst (σ c) (σ c') e ≅ 𝟭 _))
    (σx : ra.Point fx d w) (η : hoCat (U.homSpace (oU f₂) q))
    (c : hoCat (A₁.homSpace f₁ fx)) [IsIso (hoCat.homMk c.as)]
    (S : CompSpan.Assoc mc mp dd ra) {oD : D.Obj → D₁.Obj} (δ : ∀ c, dd.Point (oD c) c c)
    (hδ : ∀ c c', ∃ e : hoCat (D₁.homSpace (oD c) (oD c')), IsIso (hoCat.homMk e.as) ∧
      Nonempty (dd.whiskerFst (δ c) (δ c') e ≅ 𝟭 _))
    (he : ∀ (t' : T.apex.Obj) {f₁' : A₁.Obj} {w' r' : A.Obj} {g' : B.Obj} {q' : U.Obj} {p' : D.Obj}
      (τ₃' : mq.Point f₁' g' q') (τ₂' : ra.Point f₁' p' r') (τ₁' : la.Point q' w' r')
      (τ₀' : mp.Point g' w' p'), objMap T.face₃ t' = τ₃'.pt → objMap T.face₂ t' = τ₂'.pt →
      objMap T.face₁ t' = τ₁'.pt → objMap T.face₀ t' = τ₀'.pt →
      ∀ (k : hoCat (A₁.homSpace f₁ f₁')) (k' : hoCat (A₁.homSpace f₁' fx))
        (l : hoCat (B.homSpace g g')) (ω : hoCat (A.homSpace w w'))
        (e : hoCat (U.homSpace (oU f₂) (oU w'))) (μ : hoCat (U.homSpace (oU w') q')),
        IsIso (hoCat.homMk k.as) → hoCat.homMk k.as ≫ hoCat.homMk k'.as = hoCat.homMk c.as →
        IsIso (hoCat.homMk l.as) → IsIso (hoCat.homMk ω.as) → IsIso (hoCat.homMk e.as) →
        hoCat.homMk e.as ≫ hoCat.homMk μ.as =
          hoCat.homMk η.as ≫ hoCat.homMk ((mq.comp τ₃ τ₃').obj (k, l)).as →
        ∃ e₀ : hoCat (D.homSpace p' d), IsIso (hoCat.homMk ((compFunctor hA w' r' w).obj
          ((la.comp (σ w') τ₁').obj (μ, hoCat.mk (A.idHom w')),
            (ra.comp τ₂' σx).obj (k', e₀))).as))
    (hc : ∀ (s : S.apex.Obj) {f' : A₁.Obj} {r' : A.Obj} {g' : B.Obj} {p' m : D.Obj} {m₁ : D₁.Obj}
      (ζ₃ : mc.Point g' f' m₁) (ζ₂ : mp.Point g' r' m) (ζ₁ : dd.Point m₁ p' m)
      (ζ₀ : ra.Point f' p' r'), objMap S.face₃ s = ζ₃.pt → objMap S.face₂ s = ζ₂.pt →
      objMap S.face₁ s = ζ₁.pt → objMap S.face₀ s = ζ₀.pt →
      ∀ (κ : hoCat (B.homSpace g g')) (α : hoCat (A₁.homSpace f₁ f'))
        (β : hoCat (D.homSpace p p')), IsIso (hoCat.homMk κ.as) → IsIso (hoCat.homMk α.as) →
        IsIso (hoCat.homMk β.as) →
        ∃ ε : hoCat (D₁.homSpace m₁ (oD p')), IsIso (hoCat.homMk ((compFunctor hD p m p').obj
          ((mp.comp τ₀ ζ₂).obj (κ, (compFunctor hA f₂ r r').obj
            ((la.comp (σ f₂) τ₁).obj (η, hoCat.mk (A.idHom f₂)), (ra.comp τ₂ ζ₀).obj (α, β))),
          (dd.comp ζ₁ (δ p')).obj (ε, hoCat.mk (D.idHom p')))).as)) :
    (transposeArrow hA (σ f₂) τ₁ τ₂ σx η c).IsEquivalence := by
  have hB := mp.isPairSpan.fst_complete
  have hA₁ := ra.isPairSpan.fst_complete
  have hD₁ := dd.isPairSpan.fst_complete
  have hU := la.isPairSpan.fst_complete
  -- a triple of the first kind over `f₁` and a pair near `(g, w)`
  have := mp.isPairSpan.isEquivalence
  have := T.isPairSpan.isEquivalence
  have := S.isPairSpan.isEquivalence
  let M := Functor.prod' (hoCat.map mp.first) (hoCat.map mp.second)
  let y := (M.objPreimage (hoCat.mk g, hoCat.mk w)).as
  let iy : M.obj (hoCat.mk y) ≅ (hoCat.mk g, hoCat.mk w) := M.objObjPreimageIso _
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ mq.first)) (hoCat.map T.face₀)
  let t' := (F.objPreimage (hoCat.mk f₁, hoCat.mk y)).as
  let it : F.obj (hoCat.mk t') ≅ (hoCat.mk f₁, hoCat.mk y) := F.objObjPreimageIso _
  let τ₀' : mp.Point (objMap (T.face₀ ≫ mp.first) t') (objMap (T.face₀ ≫ mp.second) t')
      (objMap (T.face₀ ≫ mp.third) t') := ⟨objMap T.face₀ t', rfl, rfl, rfl⟩
  let τ₃' : mq.Point (objMap (T.face₃ ≫ mq.first) t') (objMap (T.face₀ ≫ mp.first) t')
      (objMap (T.face₃ ≫ mq.third) t') :=
    ⟨objMap T.face₃ t', rfl, (congrArg (fun h => objMap h t') T.second_eq).symm, rfl⟩
  let τ₂' : ra.Point (objMap (T.face₃ ≫ mq.first) t') (objMap (T.face₀ ≫ mp.third) t')
      (objMap (T.face₁ ≫ la.third) t') :=
    ⟨objMap T.face₂ t', (congrArg (fun h => objMap h t') T.first_eq).symm,
      (congrArg (fun h => objMap h t') T.right_eq).symm,
      (congrArg (fun h => objMap h t') T.total_eq).symm⟩
  let τ₁' : la.Point (objMap (T.face₃ ≫ mq.third) t') (objMap (T.face₀ ≫ mp.second) t')
      (objMap (T.face₁ ≫ la.third) t') :=
    ⟨objMap T.face₁ t', (congrArg (fun h => objMap h t') T.left_eq).symm,
      (congrArg (fun h => objMap h t') T.last_eq).symm, rfl⟩
  obtain ⟨k, hk⟩ := exists_isIso_homMk hA₁.1 ((CategoryTheory.Prod.fst _ _).mapIso it).symm
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice
      (inv (hoCat.homMk k) ≫ hoCat.homMk c.as)
  let iw : hoCat.mk (objMap (T.face₀ ≫ mp.first) t') ≅ hoCat.mk g :=
    (hoCat.map mp.first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso iy
  let iw' : hoCat.mk (objMap (T.face₀ ≫ mp.second) t') ≅ hoCat.mk w :=
    (hoCat.map mp.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso iy
  obtain ⟨l, hl⟩ := exists_isIso_homMk hB.1 iw.symm
  obtain ⟨ω, hω⟩ := exists_isIso_homMk hA.1 iw'.symm
  obtain ⟨e, he', hes⟩ := hσ f₂ (objMap (T.face₀ ≫ mp.second) t')
  let m := (mq.comp τ₃ τ₃').obj (hoCat.mk k, hoCat.mk l)
  obtain ⟨μ, hμ⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk e.as) ≫ hoCat.homMk η.as ≫ hoCat.homMk m.as)
  have hμ' : hoCat.homMk e.as ≫ hoCat.homMk μ = hoCat.homMk η.as ≫ hoCat.homMk m.as := by
    rw [hμ, IsIso.hom_inv_id_assoc]
  have hkk : hoCat.homMk k ≫ hoCat.homMk k' = hoCat.homMk c.as := by
    rw [hk', IsIso.hom_inv_id_assoc]
  obtain ⟨e₀, he₀⟩ := he t' τ₃' τ₂' τ₁' τ₀' rfl rfl rfl rfl (hoCat.mk k) (hoCat.mk k') (hoCat.mk l)
    (hoCat.mk ω) e (hoCat.mk μ) hk hkk hl hω he' hμ'
  obtain ⟨ek⟩ := nonempty_iso_of_homMk_eq hA₁ (a := ((compFunctor ra.isPairSpan.fst_complete f₁
      (objMap (T.face₃ ≫ mq.first) t') fx).obj (hoCat.mk k, hoCat.mk k')).as) (a' := c.as)
    ((homMk_compFunctor_obj hA₁ (hoCat.mk k) (hoCat.mk k')).trans hkk)
  obtain ⟨eμ⟩ := nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU e (hoCat.mk μ)).trans
      (hμ'.trans (homMk_compFunctor_obj hU η m).symm))
  obtain ⟨c₁⟩ := nonempty_transposeArrow_whisker hA hD T t t' τ₃ τ₂ τ₁ τ₀ τ₃' τ₂' τ₁' τ₀' k₃ k₂ k₁
    k₀ rfl rfl rfl rfl (σ f₂) (σ _) hes σx η (hoCat.mk μ) (hoCat.mk l) ek eμ e₀
  -- triples of the other kind over `g` and the pairs `(f₁, p)` and `(f₁, d)`
  let E := Functor.prod' (hoCat.map (S.face₃ ≫ mc.first)) (hoCat.map S.face₀)
  let s := (E.objPreimage (hoCat.mk g, hoCat.mk τ₂.pt)).as
  let i : E.obj (hoCat.mk s) ≅ (hoCat.mk g, hoCat.mk τ₂.pt) := E.objObjPreimageIso _
  let s' := (E.objPreimage (hoCat.mk (objMap (S.face₃ ≫ mc.first) s), hoCat.mk σx.pt)).as
  let i' : E.obj (hoCat.mk s') ≅ (hoCat.mk (objMap (S.face₃ ≫ mc.first) s), hoCat.mk σx.pt) :=
    E.objObjPreimageIso _
  let ζ₃ : ∀ s, mc.Point (objMap (S.face₃ ≫ mc.first) s) (objMap (S.face₃ ≫ mc.second) s)
      (objMap (S.face₃ ≫ mc.third) s) := fun s => ⟨objMap S.face₃ s, rfl, rfl, rfl⟩
  let ζ₀ : ∀ s, ra.Point (objMap (S.face₃ ≫ mc.second) s) (objMap (S.face₀ ≫ ra.second) s)
      (objMap (S.face₀ ≫ ra.third) s) :=
    fun s => ⟨objMap S.face₀ s, congrArg (fun h => objMap h s) S.second_eq, rfl, rfl⟩
  let ζ₁ : ∀ s, dd.Point (objMap (S.face₃ ≫ mc.third) s) (objMap (S.face₀ ≫ ra.second) s)
      (objMap (S.face₁ ≫ dd.third) s) :=
    fun s => ⟨objMap S.face₁ s, (congrArg (fun h => objMap h s) S.left_eq).symm,
      (congrArg (fun h => objMap h s) S.last_eq).symm, rfl⟩
  let ζ₂ : ∀ s, mp.Point (objMap (S.face₃ ≫ mc.first) s) (objMap (S.face₀ ≫ ra.third) s)
      (objMap (S.face₁ ≫ dd.third) s) :=
    fun s => ⟨objMap S.face₂ s, (congrArg (fun h => objMap h s) S.first_eq).symm,
      (congrArg (fun h => objMap h s) S.right_eq).symm,
      (congrArg (fun h => objMap h s) S.total_eq).symm⟩
  obtain ⟨κ, hκ⟩ := exists_isIso_homMk hB.1 ((CategoryTheory.Prod.fst _ _).mapIso i).symm
  obtain ⟨b, hb⟩ := exists_isIso_homMk hB.1 ((CategoryTheory.Prod.fst _ _).mapIso i').symm
  let jα : ∀ {s : S.apex.Obj} {o : ra.apex.Obj},
      (hoCat.mk (objMap S.face₀ s) ≅ hoCat.mk o) →
      (hoCat.mk (objMap (S.face₃ ≫ mc.second) s) ≅ hoCat.mk (objMap ra.first o)) :=
    fun {s o} j => eqToIso (congrArg (fun h => hoCat.mk (objMap h s)) S.second_eq.symm) ≪≫
      (hoCat.map ra.first).mapIso j
  let iα : hoCat.mk (objMap (S.face₃ ≫ mc.second) s) ≅ hoCat.mk f₁ :=
    jα ((CategoryTheory.Prod.snd _ _).mapIso i) ≪≫ eqToIso (congrArg hoCat.mk τ₂.fst_eq)
  let iα' : hoCat.mk (objMap (S.face₃ ≫ mc.second) s') ≅ hoCat.mk fx :=
    jα ((CategoryTheory.Prod.snd _ _).mapIso i') ≪≫ eqToIso (congrArg hoCat.mk σx.fst_eq)
  let iβ : hoCat.mk (objMap (S.face₀ ≫ ra.second) s) ≅ hoCat.mk p :=
    (hoCat.map ra.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i) ≪≫
      eqToIso (congrArg hoCat.mk τ₂.snd_eq)
  let iγ : hoCat.mk (objMap (S.face₀ ≫ ra.second) s') ≅ hoCat.mk d :=
    (hoCat.map ra.second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i') ≪≫
      eqToIso (congrArg hoCat.mk σx.snd_eq)
  obtain ⟨α, hα⟩ := exists_isIso_homMk hA₁.1 iα.symm
  obtain ⟨a, ha⟩ := exists_isIso_homMk hA₁.1 (iα ≪≫ asIso (hoCat.homMk c.as) ≪≫ iα'.symm)
  obtain ⟨a', ha'⟩ := hoCat.exists_homMk_eq hA₁.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk c.as) ≫ hoCat.homMk α ≫ hoCat.homMk a)
  obtain ⟨β, hβ⟩ := exists_isIso_homMk hD.1 iβ.symm
  obtain ⟨γ, hγ⟩ := exists_isIso_homMk hD.1 iγ.symm
  obtain ⟨ε, hε⟩ := hc s (ζ₃ s) (ζ₂ s) (ζ₁ s) (ζ₀ s) rfl rfl rfl rfl (hoCat.mk κ) (hoCat.mk α)
    (hoCat.mk β) hκ hα hβ
  obtain ⟨e', -, hes'⟩ := hδ (objMap (S.face₀ ≫ ra.second) s) (objMap (S.face₀ ≫ ra.second) s')
  let m' := (mc.comp (ζ₃ s) (ζ₃ s')).obj (hoCat.mk b, hoCat.mk a)
  have : IsIso (hoCat.homMk m'.as) := CompSpan.isIso_homMk_comp mc _ _ hb ha
  obtain ⟨ε', hε'⟩ := hoCat.exists_homMk_eq hD₁.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk m'.as) ≫ hoCat.homMk ε.as ≫ hoCat.homMk e'.as)
  obtain ⟨eε⟩ := nonempty_iso_of_homMk_eq hD₁
    (a := ((compFunctor dd.isPairSpan.fst_complete _ _
      (oD (objMap (S.face₀ ≫ ra.second) s'))).obj (m', hoCat.mk ε')).as)
    (a' := ((compFunctor dd.isPairSpan.fst_complete _ _ _).obj (ε, e')).as)
    ((homMk_compFunctor_obj hD₁ m' (hoCat.mk ε')).trans
      ((congrArg (hoCat.homMk m'.as ≫ ·) hε').trans ((IsIso.hom_inv_id_assoc _ _).trans
        (homMk_compFunctor_obj hD₁ ε e').symm)))
  obtain ⟨ea⟩ := nonempty_iso_of_homMk_eq hA₁
    (a := ((compFunctor hA₁ f₁ fx _).obj (c, hoCat.mk a')).as)
    (a' := ((compFunctor hA₁ f₁ _ _).obj (hoCat.mk α, hoCat.mk a)).as)
    ((homMk_compFunctor_obj hA₁ c (hoCat.mk a')).trans
      ((congrArg (hoCat.homMk c.as ≫ ·) ha').trans ((IsIso.hom_inv_id_assoc _ _).trans
        (homMk_compFunctor_obj hA₁ (hoCat.mk α) (hoCat.mk a)).symm)))
  obtain ⟨c₂⟩ := nonempty_transposeArrow_change hA hD (σ f₂) τ₁ τ₂ σx η (ζ₀ s) (ζ₀ s')
    (hoCat.mk α) (hoCat.mk a) (hoCat.mk β) (hoCat.mk γ) ea
  obtain ⟨c₃⟩ := nonempty_whisker_transposeArrow hA hD S s s' (ζ₃ s) (ζ₂ s) (ζ₁ s) (ζ₀ s) (ζ₃ s')
    (ζ₂ s') (ζ₁ s') (ζ₀ s') rfl rfl rfl rfl rfl rfl rfl rfl τ₀ (hoCat.mk κ) (hoCat.mk a)
    (hoCat.mk b) _ _ (δ _) hes' ε (hoCat.mk ε') eε
  have hP : (compLeft hD d (hoCat.mk β)).IsEquivalence := isEquivalence_compLeft hD β
  have hP' : (compRight hD (objMap (S.face₀ ≫ ra.second) s) (hoCat.mk γ)).IsEquivalence :=
    isEquivalence_compRight hD γ
  have h₃ := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hP'
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _ c₃.symm (@isEquivalence_compLeft _ _ hD _ _ _ _ hε))
  have h₄ := @Functor.isEquivalence_of_iso _ _ _ _ _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c₂.symm _ ≪≫
      Functor.associator _ _ _) h₃
  have h₂ := @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (compLeft hD d (hoCat.mk β)) _ hP h₄
  exact isEquivalence_of_comp_comp _ _ _
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _ c₁.symm
      (@isEquivalence_compRight _ _ hA _ _ _ _ he₀))
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _ (Functor.associator _ _ _) h₂)

end HigherFusion

end
