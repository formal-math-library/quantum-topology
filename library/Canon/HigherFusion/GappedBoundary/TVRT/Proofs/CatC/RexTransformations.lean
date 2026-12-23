/-
Transformations of right exact displayed functors are families of transformations.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ArrowMaps

/-!
# Transformations of right exact displayed functors

Transformations between the right exact displayed functors of families of right exact linear
functors are the families of transformations of these functors.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.existsUnique_trans`
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)} {F G : Map V V'}

/-- A transformation of displayed functors over a point is given by its components over this
point. -/
def Trans.ofZero (app : ∀ {k : SegalGamma} {r : m ⟶ k} (x : V.Ob 0 r),
      V'.Hom (le_refl 0) (𝟙 k) (F.obj x) (G.obj x))
    (naturality : ∀ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob 0 r} {y : V.Ob 0 (r ≫ g)}
      (a : V.Hom (le_refl 0) g x y), (V'.comp (app x) (G.map a) :
        V'.Hom (le_refl 0) g (F.obj x) (G.obj y)) = V'.comp (F.map a) (app (r := r ≫ g) y)) :
    Trans F G where
  app {i} := match i with | 0 => app
  naturality {i j} := match i, j with | 0, 0 => naturality

/-- The images of the morphisms by which objects move. -/
def Map.cross (F : Map V V') {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (γ : V.PushFunctor (le_refl 0) r g) :
    V'.Cross g (F.fib 0 r) (γ.functor ⋙ F.fib 0 (r ≫ g)) where
  app x := F.map (γ.arrow x)
  naturality {x y} f := (F.map_comp f (γ.arrow y)).symm.trans
    ((congrArg F.map (γ.naturality f)).trans (F.map_comp (γ.arrow x) (γ.functor.map f)))

/-- The images of the morphisms out of the objects over the identity. -/
def Map.arrows (F : Map V V') {k : SegalGamma} (r : m ⟶ k) :
    ArrowMap (F.fib 0 (𝟙 m)) (𝟙 k) (F.fib 0 r) where
  map u := F.map u
  comp_map f u := F.map_comp f u
  map_comp u f := F.map_comp u f

/-- Images after a transformation on the objects over the identity. -/
def ArrowMap.transComp {F₀ G₀ : V.Fib 0 (𝟙 m) ⥤ V'.Fib 0 (𝟙 m)} (t : F₀ ⟶ G₀) {k l : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ l} {H : V.Fib 0 r ⥤ V'.Fib 0 (r ≫ g)} (α : ArrowMap G₀ g H) :
    ArrowMap F₀ g H where
  map {a _} u := V'.comp (g := 𝟙 m) (g' := r ≫ g) (t.app a) (α.map u)
  comp_map {a b _} f u := (comp_congr_right _ (α.comp_map f u)).trans <|
    (V'.assoc (t.app a) (G₀.map f) (α.map u)).symm.trans <|
    (comp_congr (t.naturality f).symm _).trans (V'.assoc (F₀.map f) (t.app b) (α.map u))
  map_comp {a _ _} u f := (comp_congr_right _ (α.map_comp u f)).trans
    (V'.assoc (t.app a) (α.map u) (H.map f)).symm

theorem IsRexMap.isRexOver [∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r)]
    [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Preadditive (V'.Fib 0 r)]
    [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V'.Fib 0 r)] (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily)
    (hF : IsRexMap F) {k : SegalGamma} (r : m ⟶ k) : IsRexOver (𝟙 k) (F.fib 0 r) := fun h γ =>
  ⟨F.fib 0 (r ≫ h), F.cross γ, hV.isRex hV' (hF.preservesFiniteColimits 0 _) hF.map_scal,
    fun x => hF.isCocart (γ.isCocart x)⟩

/-- A family of transformations of right exact functors comes from a unique transformation of
displayed functors. -/
theorem IsRexFamily.existsUnique_trans (hV : V.IsRexFamily) (hV' : V'.IsRexFamily)
    {F G : Map V V'} (hF : IsRexMap F) (hG : IsRexMap G)
    (τ : ∀ j : Fin m, F.fib 0 (SegalGamma.segalMorphism m j) ⟶
      G.fib 0 (SegalGamma.segalMorphism m j)) :
    ∃! t : Trans F G, ∀ j (x : V.Fib 0 (SegalGamma.segalMorphism m j)),
      t.app x = (τ j).app x := by
  obtain ⟨_, _, h₁, h₂⟩ := hV.exists_isKelly
  obtain ⟨_, _, h₁', h₂'⟩ := hV'.exists_isKelly
  have hV : V.IsLinearFamily := ⟨hV, h₁, h₂⟩
  have hV' : V'.IsLinearFamily := ⟨hV', h₁', h₂'⟩
  have π := fun j => (hV.nonempty_pushFunctor (𝟙 m) (SegalGamma.segalMorphism m j)).some
  obtain ⟨t₀, ht₀, ht₀'⟩ := hV'.existsUnique_cross (r := 𝟙 m) (g := 𝟙 m) (H := F.fib 0 (𝟙 m))
    (H' := G.fib 0 (𝟙 m)) (c := fun j => G.cross (π j)) (fun j x => hG.isCocart ((π j).isCocart x))
    fun j => (F.cross (π j)).compTrans (Functor.whiskerLeft (π j).functor (τ j))
  let T : F.fib 0 (𝟙 m) ⟶ G.fib 0 (𝟙 m) := ⟨t₀.app, fun x y f => t₀.naturality f⟩
  have key {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {H' : V.Fib 0 r ⥤ V'.Fib 0 (r ≫ g)}
      (hH' : IsRexOver g H') := ArrowMap.bijective_comp hV hV'.toIsRexFamily
      (hF.isRexOver hV hV' r) hH' (α := F.arrows r) hF.isCocart
  choose t ht using fun {k : SegalGamma} (r : m ⟶ k) =>
    (key (hG.isRexOver hV hV' r)).2 ((G.arrows r).transComp T)
  replace ht {k : SegalGamma} {r : m ⟶ k} {a : V.Fib 0 (𝟙 m)} {x : V.Fib 0 r}
      (u : V.Hom (le_refl 0) (r := 𝟙 m) r a x) :
      V'.comp (F.map u) ((t r).app x) = V'.comp (t₀.app a) (G.map u) :=
    congrArg (fun β : ArrowMap (F.fib 0 (𝟙 m)) (𝟙 k) (G.fib 0 r) => β.map u) (ht r)
  refine ⟨Trans.ofZero (fun {k r} x => (t r).app x) fun {k l r g x y} a => ?_, fun j x => ?_,
    fun t' ht' => ?_⟩
  · obtain ⟨γ⟩ := hV.nonempty_pushFunctor r g
    have h : (t r).comp (G.cross γ) = (F.cross γ).comp ((t (r ≫ g)).whisker γ.functor) := by
      refine (key ((hG.isRexOver hV hV' (r ≫ g)).comp_push hV.toIsRexFamily γ)).1
        (ArrowMap.ext ?_)
      funext a x u
      refine (V'.assoc (F.map u) ((t r).app x) (G.map (γ.arrow x))).symm.trans ?_
      refine (comp_congr (ht u) _).trans ?_
      refine (V'.assoc (t₀.app a) (G.map u) (G.map (γ.arrow x))).trans ?_
      refine (comp_congr_right _ (G.map_comp u (γ.arrow x)).symm).trans ?_
      refine (ht (r := r ≫ g) (V.comp (r := 𝟙 m) (g := r) (g' := g) u (γ.arrow x))).symm.trans ?_
      exact (comp_congr (F.map_comp u (γ.arrow x)) _).trans (V'.assoc (F.map u) (F.map _) _)
    obtain ⟨f, rfl⟩ := IsCocart.exists_comp_eq (γ.isCocart x) (g' := 𝟙 l) a
    refine (comp_congr_right _ (G.map_comp (γ.arrow x) f)).trans ?_
    refine (V'.assoc ((t r).app x) (G.map (γ.arrow x)) (G.map f)).symm.trans ?_
    refine (comp_congr (congrFun (congrArg Cross.app h) x) _).trans ?_
    refine (V'.assoc (F.map (γ.arrow x)) ((t (r ≫ g)).app _) (G.map f)).trans ?_
    refine (comp_congr_right _ ((t (r ≫ g)).naturality f).symm).trans ?_
    refine (V'.assoc (F.map (γ.arrow x)) (F.map f) ((t (r ≫ g)).app y)).symm.trans ?_
    exact comp_congr (F.map_comp (γ.arrow x) f).symm _
  · have h : t (SegalGamma.segalMorphism m j) = ⟨(τ j).app, fun f => (τ j).naturality f⟩ :=
      (key (hG.isRexOver hV hV' _)).1 (ArrowMap.ext_cross (π j) fun a =>
        (ht ((π j).arrow a)).trans (ht₀ j a))
    exact congrFun (congrArg Cross.app h) x
  · let s {k : SegalGamma} (r : m ⟶ k) : V'.Cross (𝟙 k) (F.fib 0 r) (G.fib 0 r) :=
      ⟨fun x => t'.app (i := 0) x, fun f => (t'.naturality f).symm⟩
    have h₀ : s (𝟙 m) = t₀ := ht₀' _ fun j x => (t'.naturality ((π j).arrow x)).trans
      (comp_congr_right _ (ht' j _))
    have h₁ {k : SegalGamma} (r : m ⟶ k) : s r = t r := by
      refine (key (hG.isRexOver hV hV' r)).1 (ArrowMap.ext ?_)
      funext a x u
      refine (t'.naturality (r := 𝟙 m) (g := r) u).symm.trans (Eq.trans ?_ (ht u).symm)
      exact comp_congr (congrFun (congrArg Cross.app h₀) a) _
    refine Trans.ext ?_
    funext i k r x
    match i with
    | 0 => exact congrFun (congrArg Cross.app (h₁ r)) x

end FurtherProofs.CatC.Displayed
