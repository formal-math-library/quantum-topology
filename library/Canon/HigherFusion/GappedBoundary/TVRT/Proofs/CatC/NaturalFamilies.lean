/-
Natural families of morphisms in displayed categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Pushes

/-!
# Natural families of morphisms in displayed categories

Two functors to the categories of objects over `r` and over `r ≫ g` are compared by natural families
of morphisms over `g`. Cocartesian families are universal, and in the displayed category of a family
of linear categories the families of morphisms over maps to `⟨1⟩` determine the others.

## Main definitions

* `FurtherProofs.CatC.Displayed.Cross`: natural families of morphisms.
* `FurtherProofs.CatC.Displayed.PushFunctor.lift`: morphisms over `g` as morphisms out of the
  moved object.

## Main results

* `FurtherProofs.CatC.Displayed.existsUnique_natTrans_cross`: the universal property.
* `FurtherProofs.CatC.Displayed.IsRexFamily.existsUnique_cross`: families over maps to `⟨1⟩`.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V : Displayed m (Fin 1)}

section Cocart

variable {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob 0 r} {y : V.Ob 0 (r ≫ g)}
  {a : V.Hom (le_refl 0) g x y}

theorem IsCocart.hom_ext (ha : V.IsCocart a) {n : SegalGamma} {g' : l ⟶ n}
    {z : V.Ob 0 (r ≫ g ≫ g')} {b b' : V.Hom (le_refl 0) (r := r ≫ g) g' y z}
    (h : V.comp a b = V.comp a b') : b = b' :=
  (ha (le_refl 0) g' z).1 h

theorem IsCocart.exists_comp_eq (ha : V.IsCocart a) {n : SegalGamma} {g' : l ⟶ n}
    {z : V.Ob 0 (r ≫ g ≫ g')} (c : V.Hom (le_refl 0) (g ≫ g') x z) :
    ∃ b : V.Hom (le_refl 0) (r := r ≫ g) g' y z, V.comp a b = c :=
  (ha (le_refl 0) g' z).2 c

theorem IsCocart.of_eq (ha : V.IsCocart a) {b : V.Hom (le_refl 0) g x y} (h : a = b) :
    V.IsCocart b := by
  subst h
  exact ha

/-- Cocartesian morphisms over identities are isomorphisms. -/
theorem IsCocart.isIso {y y' : V.Fib 0 r} {f : y ⟶ y'}
    (hf : V.IsCocart (h := le_refl 0) (g := 𝟙 k) f) : IsIso f := by
  obtain ⟨f', h⟩ := IsCocart.exists_comp_eq hf (g' := 𝟙 k) (V.id y)
  refine ⟨f', h, IsCocart.hom_ext hf (g' := 𝟙 k) ?_⟩
  exact (V.assoc f f' f).symm.trans ((comp_congr h f).trans
    ((V.id_comp f).trans (V.comp_id f).symm))

theorem isCocart_of_isIso {y y' : V.Fib 0 r} (f : y ⟶ y') [IsIso f] :
    V.IsCocart (h := le_refl 0) (g := 𝟙 k) f := fun h' _ g' z => isCocartAt_hom h' (asIso f) g' z

/-- A morphism is cocartesian if its images over maps to `⟨1⟩` are. -/
theorem IsRexFamily.isCocart_of_comp (hV : V.IsRexFamily) {k : SegalGamma} {l : ℕ} {r : m ⟶ k}
    {g : k ⟶ l} {x : V.Ob 0 r} {y : V.Ob 0 (r ≫ g)} {a : V.Hom (le_refl 0) g x y}
    {z : ∀ i : Fin l, V.Ob 0 (r ≫ g ≫ SegalGamma.segalMorphism l i)}
    {d : ∀ i, V.Hom (le_refl 0) (r := r ≫ g) (SegalGamma.segalMorphism l i) y (z i)}
    (hd : ∀ i, V.IsCocart (d i)) (h : ∀ i, V.IsCocart (V.comp a (d i) :
      V.Hom (le_refl 0) (g ≫ SegalGamma.segalMorphism l i) x (z i))) : V.IsCocart a := by
  let e := CategoryStruct.id (obj := SegalGamma) l
  obtain ⟨w, s, hs⟩ := hV.exists_isCocart g x
  obtain ⟨f, rfl⟩ := IsCocart.exists_comp_eq hs (g' := e) a
  have hfd : ∀ i, V.IsCocart (V.comp f (d i) : V.Hom (le_refl 0) (r := r ≫ g)
      (SegalGamma.segalMorphism l i) w (z i)) := fun i => IsCocart.of_comp hs
    (IsCocart.of_eq (h i) (V.assoc s f (d i)))
  obtain ⟨f', hf'⟩ := (hV.bijective (g := e) _ hfd).2 d
  replace hf' := congrFun hf'
  have h₁ : (V.comp f f' : V.Hom (le_refl 0) (𝟙 _) w w) = V.id w :=
    (hV.bijective (g := e) _ hfd).1 <| funext fun i =>
      (V.assoc f f' _).trans ((comp_congr_right f (hf' i)).trans (V.id_comp _).symm)
  have h₂ : (V.comp f' f : V.Hom (le_refl 0) (𝟙 _) y y) = V.id y :=
    (hV.bijective (g := e) d hd).1 <| funext fun i =>
      (V.assoc f' f (d i)).trans ((hf' i).trans (V.id_comp (d i)).symm)
  exact fun {_} => IsCocart.comp hs (IsPush.isCocart (isPush_of_inverse h₁ h₂))

end Cocart

/-- Objects move by functors along maps of finite pointed sets. -/
theorem IsRexFamily.nonempty_pushFunctor (hV : V.IsRexFamily) {k l : SegalGamma} (r : m ⟶ k)
    (g : k ⟶ l) : Nonempty (V.PushFunctor (le_refl 0) r g) := by
  choose y a ha using fun x : V.Ob 0 r => hV.exists_isCocart g x
  choose b hb using fun (x x' : V.Ob 0 r) (f : V.Hom (le_refl 0) (𝟙 k) x x') =>
    IsCocart.exists_comp_eq (ha x) (g' := 𝟙 l)
      (V.comp f (a x') : V.Hom (le_refl 0) g x (y x'))
  exact ⟨{
    functor := {
      obj := y
      map := fun {x x'} f => b x x' f
      map_id := fun x => IsCocart.hom_ext (ha x) (g' := 𝟙 l)
        ((hb x x _).trans ((V.id_comp (a x)).trans (V.comp_id (a x)).symm))
      map_comp := fun {x x' x''} f f' => IsCocart.hom_ext (ha x) (g' := 𝟙 l) <|
        (hb x x'' _).trans <| (V.assoc f f' (a x'')).trans <|
        (comp_congr_right f (hb x' x'' f')).symm.trans <|
        (V.assoc f (a x') (b x' x'' f')).symm.trans <|
        (comp_congr (hb x x' f).symm (b x' x'' f')).trans
        (V.assoc (a x) (b x x' f) (b x' x'' f')) }
    arrow := a
    isCocart := ha
    naturality := fun {x x'} f => (hb x x' f).symm }⟩

section Lift

variable {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} (γ : V.PushFunctor (le_refl 0) r g)
  {x x' : V.Fib 0 r} {y y' : V.Fib 0 (r ≫ g)}

/-- Morphisms over `g` are morphisms out of the moved object. -/
noncomputable def PushFunctor.lift (b : V.Hom (le_refl 0) g x y) : γ.functor.obj x ⟶ y :=
  (IsCocart.exists_comp_eq (γ.isCocart x) (g' := 𝟙 l) b).choose

theorem PushFunctor.comp_lift (b : V.Hom (le_refl 0) g x y) :
    (V.comp (γ.arrow x) (γ.lift b) : V.Hom (le_refl 0) g x y) = b :=
  (IsCocart.exists_comp_eq (γ.isCocart x) (g' := 𝟙 l) b).choose_spec

theorem PushFunctor.lift_comp (b : V.Hom (le_refl 0) g x y) (f : y ⟶ y') :
    γ.lift (V.comp b f) = γ.lift b ≫ f :=
  IsCocart.hom_ext (γ.isCocart x) (g' := 𝟙 l) <| (γ.comp_lift _).trans <|
    (comp_congr (γ.comp_lift b) f).symm.trans (V.assoc (γ.arrow x) (γ.lift b) f)

theorem PushFunctor.lift_comp_left (f : x' ⟶ x) (b : V.Hom (le_refl 0) g x y) :
    γ.lift (V.comp f b) = γ.functor.map f ≫ γ.lift b :=
  IsCocart.hom_ext (γ.isCocart x') (g' := 𝟙 l) <| (γ.comp_lift _).trans <|
    (comp_congr_right f (γ.comp_lift b)).symm.trans <|
    (V.assoc f (γ.arrow x) (γ.lift b)).symm.trans <|
    (comp_congr (γ.naturality f) (γ.lift b)).trans
    (V.assoc (γ.arrow x') (γ.functor.map f) (γ.lift b))

end Lift

universe v u v' u'

/-- Natural families of morphisms over a map of finite pointed sets between the values of two
functors. -/
@[ext]
structure Cross (V : Displayed m (Fin 1)) {C : Type u} [Category.{v} C] {k l : SegalGamma}
    {r : m ⟶ k} (g : k ⟶ l) (H : C ⥤ V.Fib 0 r) (H' : C ⥤ V.Fib 0 (r ≫ g)) where
  /-- The morphisms. -/
  app : ∀ x : C, V.Hom (le_refl 0) g (H.obj x) (H'.obj x)
  naturality : ∀ {x y : C} (f : x ⟶ y),
    (V.comp (H.map f) (app y) : V.Hom (le_refl 0) g (H.obj x) (H'.obj y)) =
      V.comp (app x) (H'.map f)

variable {C : Type u} [Category.{v} C] {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}

/-- The cocartesian morphisms by which objects move. -/
def PushFunctor.cross (γ : V.PushFunctor (le_refl 0) r g) :
    V.Cross g (𝟭 (V.Fib 0 r)) γ.functor where
  app := γ.arrow
  naturality := γ.naturality

namespace Cross

/-- Restriction of natural families along a functor. -/
def whisker {D : Type u'} [Category.{v'} D] (F : D ⥤ C) {H : C ⥤ V.Fib 0 r}
    {H' : C ⥤ V.Fib 0 (r ≫ g)} (σ : V.Cross g H H') : V.Cross g (F ⋙ H) (F ⋙ H') where
  app x := σ.app (F.obj x)
  naturality f := σ.naturality (F.map f)

/-- Composition of natural families. -/
def comp {n : SegalGamma} {g' : l ⟶ n} {H : C ⥤ V.Fib 0 r} {H' : C ⥤ V.Fib 0 (r ≫ g)}
    {H'' : C ⥤ V.Fib 0 (r ≫ g ≫ g')} (σ : V.Cross g H H') (τ : V.Cross (r := r ≫ g) g' H' H'') :
    V.Cross (g ≫ g') H H'' where
  app x := V.comp (σ.app x) (τ.app x)
  naturality {x y} f := (V.assoc (H.map f) (σ.app y) (τ.app y)).symm.trans <|
    (comp_congr (σ.naturality f) (τ.app y)).trans <|
    (V.assoc (σ.app x) (H'.map f) (τ.app y)).trans <|
    (comp_congr_right (σ.app x) (τ.naturality f)).trans
    (V.assoc (σ.app x) (τ.app x) (H''.map f)).symm

/-- Composition of a natural family with a natural transformation. -/
def compTrans {H : C ⥤ V.Fib 0 r} {H' H'' : C ⥤ V.Fib 0 (r ≫ g)} (σ : V.Cross g H H')
    (θ : H' ⟶ H'') : V.Cross g H H'' where
  app x := V.comp (σ.app x) (θ.app x)
  naturality f := (σ.comp (g' := 𝟙 l) ⟨θ.app, fun f => θ.naturality f⟩).naturality f

theorem isCocart_compTrans {H : C ⥤ V.Fib 0 r} {H' H'' : C ⥤ V.Fib 0 (r ≫ g)} {σ : V.Cross g H H'}
    (hσ : ∀ x, V.IsCocart (σ.app x)) (e : H' ≅ H'') (x : C) :
    V.IsCocart ((σ.compTrans e.hom).app x) :=
  IsCocart.comp (hσ x) (isCocart_of_isIso (e.hom.app x))

end Cross

/-- Natural families factor uniquely through cocartesian ones. -/
theorem existsUnique_natTrans_cross {H : C ⥤ V.Fib 0 r} {K K' : C ⥤ V.Fib 0 (r ≫ g)}
    {c : V.Cross g H K} (hc : ∀ x, V.IsCocart (c.app x)) (σ : V.Cross g H K') :
    ∃! θ : K ⟶ K', ∀ x, (V.comp (c.app x) (θ.app x) : V.Hom (le_refl 0) g (H.obj x) (K'.obj x)) =
      σ.app x := by
  choose θ hθ using fun x => IsCocart.exists_comp_eq (hc x) (g' := 𝟙 l) (σ.app x)
  refine ⟨⟨θ, fun x y f => IsCocart.hom_ext (hc x) (g' := 𝟙 l) ?_⟩, hθ, fun θ' h => ?_⟩
  · exact (V.assoc (c.app x) (K.map f) (θ y)).symm.trans <|
      (comp_congr (c.naturality f).symm (θ y)).trans <|
      (V.assoc (H.map f) (c.app y) (θ y)).trans <|
      (comp_congr_right (H.map f) (hθ y)).trans <| (σ.naturality f).trans <|
      (comp_congr (hθ x).symm (K'.map f)).trans (V.assoc (c.app x) (θ x) (K'.map f))
  · exact NatTrans.ext (funext fun x => IsCocart.hom_ext (hc x) (g' := 𝟙 l)
      ((h x).trans (hθ x).symm))

/-- Natural families of morphisms to families of objects are families of natural families. -/
theorem IsRexFamily.existsUnique_cross (hV : V.IsRexFamily) {l : ℕ} {g : k ⟶ l}
    {H : C ⥤ V.Fib 0 r} {H' : C ⥤ V.Fib 0 (r ≫ g)}
    {K : ∀ i : Fin l, C ⥤ V.Fib 0 (r ≫ g ≫ SegalGamma.segalMorphism l i)}
    {c : ∀ i, V.Cross (r := r ≫ g) (SegalGamma.segalMorphism l i) H' (K i)}
    (hc : ∀ i x, V.IsCocart ((c i).app x))
    (σ : ∀ i, V.Cross (g ≫ SegalGamma.segalMorphism l i) H (K i)) :
    ∃! τ : V.Cross g H H', ∀ i x, (V.comp (τ.app x) ((c i).app x) :
      V.Hom (le_refl 0) (g ≫ SegalGamma.segalMorphism l i) (H.obj x) ((K i).obj x)) =
        (σ i).app x := by
  have hb := fun x y => hV.bijective (x := H.obj x) (y := H'.obj y) (fun i => (c i).app y) (hc · y)
  choose τ hτ using fun x => (hb x x).2 fun i => (σ i).app x
  replace hτ := fun i x => congrFun (hτ x) i
  refine ⟨⟨τ, fun {x y} f => (hb x y).1 (funext fun i => ?_)⟩, hτ, fun τ' h => ?_⟩
  · exact (V.assoc (H.map f) (τ y) ((c i).app y)).trans <|
      (comp_congr_right (H.map f) (hτ i y)).trans <| ((σ i).naturality f).trans <|
      (comp_congr (hτ i x).symm ((K i).map f)).trans <|
      (V.assoc (τ x) ((c i).app x) ((K i).map f)).trans <|
      (comp_congr_right (τ x) ((c i).naturality f).symm).trans
      (V.assoc (τ x) (H'.map f) ((c i).app y)).symm
  · exact Cross.ext (funext fun x => (hb x x).1 (funext fun i => (h i x).trans (hτ i x).symm))

end FurtherProofs.CatC.Displayed
