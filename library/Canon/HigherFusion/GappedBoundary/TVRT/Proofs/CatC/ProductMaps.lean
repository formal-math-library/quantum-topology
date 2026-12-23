/-
Functors on the factors and on the total categories of products as displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Pushes
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExtension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexReadings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexTransformations

/-!
# Products of right exact functors as displayed functors

A displayed functor over `⟨2⟩` is known by its functors over the two points. It moves objects to
`⟨1⟩` like its source, so over the map that joins both points it is the product of these, and so are
the transformations.

## Main results

* `FurtherProofs.CatC.Displayed.exists_productMaps`: products of right exact functors and of their
  transformations come from displayed functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat HigherFusion
open TensorCat (foldMorphism)

namespace FurtherProofs.CatC.Displayed

section

variable {X A B E A' B' E' : Type*} [Category* X] [Category* A] [Category* B] [Category* E]
  [Category* A'] [Category* B'] [Category* E'] {T : A ⥤ B ⥤ E} {T' : A' ⥤ B' ⥤ E'}

/-- A functor of two variables applied to functors. -/
abbrev pairing (X : Type*) [Category* X] (T : A ⥤ B ⥤ E) : (X ⥤ A) × (X ⥤ B) ⥤ X ⥤ E :=
  prodFunctorToFunctorProd X A B ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.uncurry.obj T)

/-- A comparison of functors of two variables applied to functors. -/
def pairingIso {F : A ⥤ A'} {G : B ⥤ B'} {H : E ⥤ E'}
    (ρ : T ⋙ (Functor.whiskeringRight _ _ _).obj H ≅ F ⋙ T' ⋙ (Functor.whiskeringLeft _ _ _).obj G)
    (M : X ⥤ A) (N : X ⥤ B) :
    (pairing X T).obj (M, N) ⋙ H ≅ (pairing X T').obj (M ⋙ F, N ⋙ G) :=
  NatIso.ofComponents (fun x => (ρ.app (M.obj x)).app (N.obj x)) fun {_ y} f =>
    (congrArg (· ≫ (ρ.hom.app (M.obj y)).app (N.obj y)) (H.map_comp _ _)).trans
      ((Functor.uncurry.map ρ.hom).naturality (Prod.mkHom (M.map f) (N.map f)))

/-- A functor of two variables, applied to functors that depend on a parameter. -/
theorem nonempty_pairing_iso {R X' : Type*} [Category* R] [Category* X'] {φ : R ⥤ X ⥤ X'}
    {M : X' ⥤ A} {N : X' ⥤ B} {L : X' ⥤ E} {Φ₁ : R ⥤ X ⥤ A} {Φ₂ : R ⥤ X ⥤ B} {Φ₃ : R ⥤ X ⥤ E}
    (k₁ : Φ₁ ≅ φ ⋙ (Functor.whiskeringRight _ _ _).obj M)
    (k₂ : Φ₂ ≅ φ ⋙ (Functor.whiskeringRight _ _ _).obj N)
    (k₃ : Φ₃ ≅ φ ⋙ (Functor.whiskeringRight _ _ _).obj L) (e : (pairing X' T).obj (M, N) ≅ L) :
    Nonempty (Φ₁.prod' Φ₂ ⋙ pairing X T ≅ Φ₃) := by
  let k : Φ₁.prod' Φ₂ ≅ (φ ⋙ (Functor.whiskeringRight _ _ _).obj M).prod'
    (φ ⋙ (Functor.whiskeringRight _ _ _).obj N) :=
      NatIso.ofComponents fun r => (k₁.app r).prod (k₂.app r)
  let k' : (φ ⋙ (Functor.whiskeringRight _ _ _).obj M).prod'
      (φ ⋙ (Functor.whiskeringRight _ _ _).obj N) ⋙ pairing X T ≅
        φ ⋙ (Functor.whiskeringRight _ _ _).obj ((pairing X' T).obj (M, N)) := Iso.refl _
  exact ⟨Functor.isoWhiskerRight k _ ≪≫ k' ≪≫
    Functor.isoWhiskerLeft φ ((Functor.whiskeringRight _ _ _).mapIso e) ≪≫ k₃.symm⟩

variable {R : Type*} [Category* R] {Φ₁ : R ⥤ X ⥤ A'} {Φ₂ : R ⥤ X ⥤ B'} {Φ₃ : R ⥤ X ⥤ E'}
  {M : X ⥤ A} {N : X ⥤ B} {L : X ⥤ E}

/-- Functors on the factors and on the total category of a product, with a comparison, agree on
functors to the products. -/
def pairingComparison (Θ : Φ₁.prod' Φ₂ ⋙ pairing X T' ≅ Φ₃)
    (e : (pairing X T).obj (M, N) ≅ L) {r : R} {F : A ⥤ A'} {G : B ⥤ B'} {H : E ⥤ E'}
    (ρ : T ⋙ (Functor.whiskeringRight _ _ _).obj H ≅ F ⋙ T' ⋙ (Functor.whiskeringLeft _ _ _).obj G)
    (α : Φ₁.obj r ≅ M ⋙ F) (β : Φ₂.obj r ≅ N ⋙ G) : Φ₃.obj r ≅ L ⋙ H :=
  (Θ.app r).symm ≪≫ (pairing X T').mapIso (α.prod β) ≪≫ (pairingIso ρ M N).symm ≪≫
    Functor.isoWhiskerRight e H

/-- The comparison is natural. -/
theorem map_comp_pairingComparison (Θ : Φ₁.prod' Φ₂ ⋙ pairing X T' ≅ Φ₃)
    (e : (pairing X T).obj (M, N) ≅ L) {r r' : R} (u : r ⟶ r') {F F' : A ⥤ A'} {G G' : B ⥤ B'}
    {H H' : E ⥤ E'}
    {ρ : T ⋙ (Functor.whiskeringRight _ _ _).obj H ≅ F ⋙ T' ⋙ (Functor.whiskeringLeft _ _ _).obj G}
    {ρ' : T ⋙ (Functor.whiskeringRight _ _ _).obj H' ≅
      F' ⋙ T' ⋙ (Functor.whiskeringLeft _ _ _).obj G'}
    {α : Φ₁.obj r ≅ M ⋙ F} {β : Φ₂.obj r ≅ N ⋙ G} {α' : Φ₁.obj r' ≅ M ⋙ F'}
    {β' : Φ₂.obj r' ≅ N ⋙ G'} {s : F ⟶ F'} {t : G ⟶ G'} {v : H ⟶ H'}
    (hs : Φ₁.map u ≫ α'.hom = α.hom ≫ Functor.whiskerLeft M s)
    (ht : Φ₂.map u ≫ β'.hom = β.hom ≫ Functor.whiskerLeft N t)
    (hv : ∀ a b, v.app ((T.obj a).obj b) ≫ (ρ'.hom.app a).app b =
      (ρ.hom.app a).app b ≫ (T'.map (s.app a)).app (G.obj b) ≫ (T'.obj (F'.obj a)).map (t.app b)) :
    Φ₃.map u ≫ (pairingComparison Θ e ρ' α' β').hom =
      (pairingComparison Θ e ρ α β).hom ≫ Functor.whiskerLeft L v := by
  have h₁ : Φ₃.map u ≫ Θ.inv.app r' =
      Θ.inv.app r ≫ (pairing X T').map (Prod.mkHom (Φ₁.map u) (Φ₂.map u)) := Θ.inv.naturality u
  have h₂ : (pairing X T').map (Prod.mkHom (Φ₁.map u) (Φ₂.map u)) ≫
      (pairing X T').map (Prod.mkHom α'.hom β'.hom) =
        (pairing X T').map (Prod.mkHom α.hom β.hom) ≫ (pairing X T').map
          (Prod.mkHom (Functor.whiskerLeft M s) (Functor.whiskerLeft N t)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (pairing X T').map (Prod.ext hs ht)
  have h₃ : (pairing X T').map (Prod.mkHom (Functor.whiskerLeft M s) (Functor.whiskerLeft N t)) ≫
      (pairingIso ρ' M N).inv = (pairingIso ρ M N).inv ≫ Functor.whiskerLeft _ v := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    ext x
    exact (hv (M.obj x) (N.obj x)).symm
  have h₄ : Functor.whiskerLeft _ v ≫ Functor.whiskerRight e.hom H' =
      Functor.whiskerRight e.hom H ≫ Functor.whiskerLeft L v := by
    ext x
    exact (v.naturality _).symm
  change Φ₃.map u ≫ Θ.inv.app r' ≫ (pairing X T').map (Prod.mkHom α'.hom β'.hom) ≫
    (pairingIso ρ' M N).inv ≫ Functor.whiskerRight e.hom H' = (Θ.inv.app r ≫
      (pairing X T').map (Prod.mkHom α.hom β.hom) ≫ (pairingIso ρ M N).inv ≫
        Functor.whiskerRight e.hom H) ≫ Functor.whiskerLeft L v
  slice_lhs 1 2 => rw [h₁]
  slice_lhs 2 3 => rw [h₂]
  slice_lhs 3 4 => rw [h₃]
  slice_lhs 4 5 => rw [h₄]
  simp only [Category.assoc]

end

/-- Objects that are moved and read, as a functor of the displayed functor. -/
abbrev readPush {m : SegalGamma} {V V' : Displayed m (Fin 1)} {g : m ⟶ (1 : ℕ)}
    (π : V.PushFunctor (le_refl 0) (𝟙 m) g) {A : Type*} [Category* A] (ε' : V'.Fib 0 g ⥤ A) :
    RexHom V V' ⥤ V.Fib 0 (𝟙 m) ⥤ A :=
  RexHom.fib 0 g ⋙ (Functor.whiskeringLeft _ _ _).obj π.functor ⋙
    (Functor.whiskeringRight _ _ _).obj ε'

/-- They may be moved after the displayed functor as well. -/
theorem nonempty_readPush_iso {m : SegalGamma} {V V' : Displayed m (Fin 1)} {g : m ⟶ (1 : ℕ)}
    (π : V.PushFunctor (le_refl 0) (𝟙 m) g) (π' : V'.PushFunctor (le_refl 0) (𝟙 m) g) {A : Type*}
    [Category* A] (ε' : V'.Fib 0 g ⥤ A) : Nonempty (readPush π ε' ≅
      RexHom.fib 0 (𝟙 m) ⋙ (Functor.whiskeringRight _ _ _).obj (π'.functor ⋙ ε')) := by
  obtain ⟨κ⟩ := π.nonempty_iso_fib π'
  exact ⟨Functor.isoWhiskerRight κ ((Functor.whiskeringRight _ _ _).obj ε')⟩

/-- Displayed functors to a displayed category over `⟨2⟩` that is read as a product. -/
theorem IsProductReading.nonempty_iso {V V' : Displayed (2 : ℕ) (Fin 1)} {τ : CatCProducts}
    {ε₁ : V'.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1}
    {ε₂ : V'.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1}
    {ε₃ : V'.Fib 0 foldMorphism ⥤ τ.2.2.1} (h : IsProductReading ε₁ ε₂ ε₃)
    (π₁ : V.PushFunctor (le_refl 0) (𝟙 _) (SegalGamma.segalMorphism 2 0))
    (π₂ : V.PushFunctor (le_refl 0) (𝟙 _) (SegalGamma.segalMorphism 2 1))
    (π₃ : V.PushFunctor (le_refl 0) (𝟙 _) foldMorphism) :
    Nonempty ((readPush π₁ ε₁).prod' (readPush π₂ ε₂) ⋙ pairing _ τ.2.2.2.1 ≅ readPush π₃ ε₃) := by
  obtain ⟨π₁', π₂', π₃', ⟨e⟩⟩ := h.exists_iso
  obtain ⟨κ₁⟩ := nonempty_readPush_iso π₁ π₁' ε₁
  obtain ⟨κ₂⟩ := nonempty_readPush_iso π₂ π₂' ε₂
  obtain ⟨κ₃⟩ := nonempty_readPush_iso π₃ π₃' ε₃
  exact nonempty_pairing_iso κ₁ κ₂ κ₃ e

section

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)} {g : m ⟶ (1 : ℕ)} {A A' : CatCObj}
  {ε : V.Fib 0 g ⥤ A} {ε' : V'.Fib 0 g ⥤ A'}

/-- The functors of a displayed functor, read in a given category, are right exact. -/
theorem IsReading.isRightExact_fib (h' : IsReading ε') (U : RexHom V V') :
    PreservesFiniteColimits ((RexHom.fib 0 g).obj U ⋙ ε') ∧ ∀ (x : V.Fib 0 g) (z : ℂ),
      ((RexHom.fib 0 g).obj U ⋙ ε').map (V.scal x z) = z • 𝟙 _ := by
  have := h'.isEquivalence
  have := U.isRexMap.preservesFiniteColimits 0 g
  exact ⟨comp_preservesFiniteColimits (U.map.fib 0 g) ε', fun x z =>
    (congrArg ε'.map (U.isRexMap.map_scal x z)).trans (h'.map_scal _ z)⟩

/-- A right exact functor on a given category is right exact on the objects that are read there. -/
theorem IsReading.isRightExact_comp (h : IsReading ε) (H : A ⟶ A') :
    PreservesFiniteColimits (ε ⋙ H.functor) ∧ ∀ (x : V.Fib 0 g) (z : ℂ),
      (ε ⋙ H.functor).map (V.scal x z) = z • 𝟙 _ := by
  have := h.isEquivalence
  refine ⟨comp_preservesFiniteColimits _ _, fun x z => ?_⟩
  simp [h.map_scal]

/-- A right exact functor between given categories as a functor between categories of objects over
a map to `⟨1⟩`. -/
theorem IsReading.exists_functor (h : IsReading ε) (h' : IsReading ε') (F : A ⟶ A') :
    ∃ F' : V.Fib 0 g ⥤ V'.Fib 0 g, PreservesFiniteColimits F' ∧ (∀ (x : V.Fib 0 g) (z : ℂ),
      F'.map (V.scal x z) = V'.scal (F'.obj x) z) ∧ Nonempty (F' ⋙ ε' ≅ ε ⋙ F.functor) := by
  have := h'.isEquivalence
  obtain ⟨_, hF⟩ := h.isRightExact_comp F
  let e := Functor.isoWhiskerLeft (ε ⋙ F.functor) ε'.asEquivalence.counitIso
  refine ⟨(ε ⋙ F.functor) ⋙ ε'.inv, comp_preservesFiniteColimits _ _, fun x z => ?_, ⟨e⟩⟩
  have key : e.hom.app x ≫ (z • 𝟙 _) ≫ e.inv.app x = z • 𝟙 _ := by simp
  exact ε'.map_injective ((NatIso.naturality_2 e (V.scal x z)).symm.trans
    ((congrArg (e.hom.app x ≫ · ≫ e.inv.app x) (hF x z)).trans
      (key.trans (h'.map_scal _ z).symm)))

end

/-- Right exact functors between given categories over the two points, as a displayed functor. -/
theorem exists_rexHom {V V' : Displayed (2 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) {A B A' B' : CatCObj} {ε₁ : V.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ A}
    {ε₂ : V.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ B}
    {ε₁' : V'.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ A'}
    {ε₂' : V'.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ B'} (h₁ : IsReading ε₁) (h₂ : IsReading ε₂)
    (h₁' : IsReading ε₁') (h₂' : IsReading ε₂') (F : A ⟶ A') (G : B ⟶ B') :
    ∃ U : RexHom V V',
      Nonempty ((RexHom.fib 0 (SegalGamma.segalMorphism 2 0)).obj U ⋙ ε₁' ≅ ε₁ ⋙ F.functor) ∧
        Nonempty ((RexHom.fib 0 (SegalGamma.segalMorphism 2 1)).obj U ⋙ ε₂' ≅ ε₂ ⋙ G.functor) := by
  obtain ⟨F', hF, hF', ⟨f⟩⟩ := h₁.exists_functor h₁' F
  obtain ⟨G', hG, hG', ⟨g⟩⟩ := h₂.exists_functor h₂' G
  obtain ⟨U, hU, e⟩ := hV.exists_map hV' (fun | 0 => F' | 1 => G') (fun | 0 => hF | 1 => hG)
    (fun | 0 => hF' | 1 => hG')
  obtain ⟨e₁⟩ := e 0
  obtain ⟨e₂⟩ := e 1
  exact ⟨⟨U, hU⟩, ⟨Functor.isoWhiskerRight e₁ ε₁' ≪≫ f⟩, ⟨Functor.isoWhiskerRight e₂ ε₂' ≪≫ g⟩⟩

/-- Transformations over the two points are a transformation of displayed functors. -/
theorem exists_rexHom_hom {V V' : Displayed (2 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) {A B : CatCObj} {ε₁ : V'.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ A}
    {ε₂ : V'.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ B} (h₁ : IsReading ε₁) (h₂ : IsReading ε₂)
    {U U' : RexHom V V'}
    (t₁ : (RexHom.fib 0 (SegalGamma.segalMorphism 2 0)).obj U ⋙ ε₁ ⟶
      (RexHom.fib 0 (SegalGamma.segalMorphism 2 0)).obj U' ⋙ ε₁)
    (t₂ : (RexHom.fib 0 (SegalGamma.segalMorphism 2 1)).obj U ⋙ ε₂ ⟶
      (RexHom.fib 0 (SegalGamma.segalMorphism 2 1)).obj U' ⋙ ε₂) :
    ∃ u : U ⟶ U', Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₁ = t₁ ∧
      Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₂ = t₂ := by
  have := h₁.isEquivalence
  have := h₂.isEquivalence
  obtain ⟨s₁, rfl⟩ := ((Functor.whiskeringRight _ _ _).obj ε₁).map_surjective t₁
  obtain ⟨s₂, rfl⟩ := ((Functor.whiskeringRight _ _ _).obj ε₂).map_surjective t₂
  obtain ⟨u, hu, -⟩ := hV.existsUnique_trans hV' U.isRexMap U'.isRexMap (fun | 0 => s₁ | 1 => s₂)
  refine ⟨u, congrArg (Functor.whiskerRight · ε₁) ?_, congrArg (Functor.whiskerRight · ε₂) ?_⟩
  · exact NatTrans.ext (funext fun x => hu 0 x)
  · exact NatTrans.ext (funext fun x => hu 1 x)

/-- Functors on the factors and on the total categories of two products, with a comparison, are
right exact displayed functors over `⟨2⟩`. -/
theorem exists_productMaps {V V' : Displayed (2 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) {τ τ' : CatCProducts}
    {ε₁ : V.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ.1}
    {ε₂ : V.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ.2.1}
    {ε₃ : V.Fib 0 foldMorphism ⥤ τ.2.2.1} (h : IsProductReading ε₁ ε₂ ε₃)
    {ε₁' : V'.Fib 0 (SegalGamma.segalMorphism 2 0) ⥤ τ'.1}
    {ε₂' : V'.Fib 0 (SegalGamma.segalMorphism 2 1) ⥤ τ'.2.1}
    {ε₃' : V'.Fib 0 foldMorphism ⥤ τ'.2.2.1} (h' : IsProductReading ε₁' ε₂' ε₃') :
    ∃ (U : CatCProductHom τ τ' → RexHom V V')
      (a : ∀ p, (RexHom.fib 0 (SegalGamma.segalMorphism 2 0)).obj (U p) ⋙ ε₁' ≅ ε₁ ⋙ p.1.functor)
      (b : ∀ p, (RexHom.fib 0 (SegalGamma.segalMorphism 2 1)).obj (U p) ⋙ ε₂' ≅
        ε₂ ⋙ p.2.1.functor)
      (c : ∀ p, (RexHom.fib 0 foldMorphism).obj (U p) ⋙ ε₃' ≅ ε₃ ⋙ p.2.2.1.functor),
      ∀ {p q : CatCProductHom τ τ'} (s : CatCProductHomTwo p q), ∃ u : U p ⟶ U q,
        Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₁' ≫ (a q).hom =
            (a p).hom ≫ Functor.whiskerLeft ε₁ s.1.1 ∧
          Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₂' ≫ (b q).hom =
              (b p).hom ≫ Functor.whiskerLeft ε₂ s.1.2.1 ∧
            Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₃' ≫ (c q).hom =
              (c p).hom ≫ Functor.whiskerLeft ε₃ s.1.2.2 := by
  have he := h.exists_iso
  obtain ⟨π₁, π₂, π₃, ⟨e⟩⟩ := he
  have hΘ := h'.nonempty_iso π₁ π₂ π₃
  obtain ⟨Θ⟩ := hΘ
  choose U a b using fun p : CatCProductHom τ τ' =>
    exists_rexHom hV hV' h.first h.second h'.first h'.second p.1 p.2.1
  replace a p := (a p).some
  replace b p := (b p).some
  have hT := h'.total.isRightExact_fib (V := V)
  have hT' := h.total.isRightExact_comp (A' := τ'.2.2.1)
  let β (p : CatCProductHom τ τ') : (readPush π₃ ε₃').obj (U p) ≅
      (π₃.functor ⋙ ε₃) ⋙ p.2.2.1.functor :=
    pairingComparison (M := π₁.functor ⋙ ε₁) (N := π₂.functor ⋙ ε₂) Θ e p.2.2.2
      (Functor.isoWhiskerLeft π₁.functor (a p)) (Functor.isoWhiskerLeft π₂.functor (b p))
  have hc (p : CatCProductHom τ τ') : ∃ c : (RexHom.fib 0 foldMorphism).obj (U p) ⋙ ε₃' ≅
      ε₃ ⋙ p.2.2.1.functor, Functor.whiskerLeft π₃.functor c.hom = (β p).hom := by
    have := (hT (U p)).1
    have := (hT' p.2.2.1).1
    exact hV.exists_iso_whiskerLeft π₃ (hT (U p)).2 (hT' p.2.2.1).2 (β p)
  choose c hc using hc
  refine ⟨U, a, b, c, fun {p q} s => ?_⟩
  have hu := exists_rexHom_hom hV hV' h'.first h'.second
    ((a p).hom ≫ Functor.whiskerLeft ε₁ s.1.1 ≫ (a q).inv)
    ((b p).hom ≫ Functor.whiskerLeft ε₂ s.1.2.1 ≫ (b q).inv)
  obtain ⟨u, hu₁, hu₂⟩ := hu
  replace hu₁ : Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₁' ≫ (a q).hom =
      (a p).hom ≫ Functor.whiskerLeft ε₁ s.1.1 := by
    simp only [hu₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  replace hu₂ : Functor.whiskerRight ((RexHom.fib 0 _).map u) ε₂' ≫ (b q).hom =
      (b p).hom ≫ Functor.whiskerLeft ε₂ s.1.2.1 := by
    simp only [hu₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨u, hu₁, hu₂, ?_⟩
  have := (hT (U p)).1
  have := (hT' q.2.2.1).1
  refine (hV.bijective_whiskerLeft π₃ (hT (U p)).2 (hT' q.2.2.1).2).1 ?_
  have key : (readPush π₃ ε₃').map u ≫ (β q).hom =
      (β p).hom ≫ Functor.whiskerLeft (π₃.functor ⋙ ε₃) s.1.2.2 :=
    map_comp_pairingComparison Θ e u (congrArg (Functor.whiskerLeft π₁.functor) hu₁)
      (congrArg (Functor.whiskerLeft π₂.functor) hu₂) s.2
  exact ((congrArg ((readPush π₃ ε₃').map u ≫ ·) (hc q)).trans key).trans
    (congrArg (· ≫ Functor.whiskerLeft (π₃.functor ⋙ ε₃) s.1.2.2) (hc p)).symm

end FurtherProofs.CatC.Displayed
