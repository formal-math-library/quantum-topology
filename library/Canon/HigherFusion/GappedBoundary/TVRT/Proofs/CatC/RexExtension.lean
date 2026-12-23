/-
Families of right exact functors extend to displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ArrowMaps

/-!
# Displayed functors from families of right exact functors

A family of right exact linear functors between finitely cocomplete linear categories gives a right
exact displayed functor. It is built on the objects over the identity first, extends to the objects
over each map of finite pointed sets, and the images of morphisms are found by their naturality.

## Main definitions

* `FurtherProofs.CatC.Displayed.Extension`: extensions of a functor on the objects over the
  identity to the objects over another map.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_map`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)}

/-- A displayed functor over a point is given by its values over this point. -/
def Map.ofZero (obj : ∀ {k : SegalGamma} {r : m ⟶ k}, V.Ob 0 r → V'.Ob 0 r)
    (map : ∀ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob 0 r} {y : V.Ob 0 (r ≫ g)},
      V.Hom (le_refl 0) g x y → V'.Hom (le_refl 0) g (obj x) (obj y))
    (map_id : ∀ {k : SegalGamma} {r : m ⟶ k} (x : V.Ob 0 r), map (V.id x) = V'.id (obj x))
    (map_comp : ∀ {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : V.Ob 0 r}
      {y : V.Ob 0 (r ≫ g)} {z : V.Ob 0 (r ≫ g ≫ g')} (a : V.Hom (le_refl 0) g x y)
      (b : V.Hom (le_refl 0) (r := r ≫ g) g' y z), map (V.comp a b) = V'.comp (map a) (map b)) :
    Map V V' where
  obj {i} := match i with | 0 => obj
  map {i j} := match i, j with | 0, 0 => map
  map_id {i} := match i with | 0 => map_id
  map_comp {i j l} := match i, j, l with | 0, 0, 0 => map_comp

theorem comp_exchange {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {x : V.Ob 0 r} {w w' : V.Fib 0 (r ≫ g)} {v v' z : V.Fib 0 (r ≫ g ≫ g')}
    (p : V.Hom (le_refl 0) g x w) {q : V.Hom (le_refl 0) (r := r ≫ g) g' w v} {f : v ⟶ v'}
    {f' : w ⟶ w'} {q' : V.Hom (le_refl 0) (r := r ≫ g) g' w' v'}
    (h : (V.comp q f : V.Hom (le_refl 0) (r := r ≫ g) g' w v') = V.comp f' q') (t : v' ⟶ z) :
    (V.comp (g := g ≫ g') (g' := 𝟙 k'') (V.comp p q) (f ≫ t) :
      V.Hom (le_refl 0) (g ≫ g') x z) = V.comp (V.comp p f') (V.comp q' t) :=
  (V.assoc p q (f ≫ t)).trans <| (comp_congr_right p <| (V.assoc q f t).symm.trans <|
    (comp_congr h t).trans (V.assoc f' q' t)).trans (V.assoc p f' (V.comp q' t)).symm

variable [∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)]
  [∀ r : m ⟶ (1 : ℕ), Preadditive (V'.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V'.Fib 0 r)]

/-- An extension of a functor on the objects over the identity to the objects over `r`. -/
structure Extension (F₀ : V.Fib 0 (𝟙 m) ⥤ V'.Fib 0 (𝟙 m)) {k : SegalGamma} (r : m ⟶ k) where
  /-- The functor. -/
  functor : V.Fib 0 r ⥤ V'.Fib 0 r
  /-- The images of the morphisms out of the objects over the identity. -/
  arrows : ArrowMap F₀ (𝟙 k) functor
  isRexOver : IsRexOver (𝟙 k) functor
  isCocart : ∀ {a : V.Fib 0 (𝟙 m)} {x : V.Fib 0 r} {u : V.Hom (le_refl 0) (r := 𝟙 m) r a x},
    V.IsCocart u → V'.IsCocart (arrows.map u)

variable {F₀ : V.Fib 0 (𝟙 m) ⥤ V'.Fib 0 (𝟙 m)} {k : SegalGamma}

/-- Functors on the objects over the identity extend to the objects over every map. -/
theorem nonempty_extension (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily)
    (hF₀ : IsRexOver (𝟙 m) F₀) (r : m ⟶ k) : Nonempty (Extension F₀ r) := by
  obtain ⟨κ⟩ := hV.nonempty_pushFunctor (𝟙 m) r
  have π := fun j => (hV.nonempty_pushFunctor r (SegalGamma.segalMorphism k j)).some
  choose K c hK hc using fun j => hF₀ (r ≫ SegalGamma.segalMorphism k j) (κ.comp (π j))
  obtain ⟨H, c', hc', hH⟩ := exists_isRexOver hV hV' π hK
  obtain ⟨A, hA, -⟩ := hV'.existsUnique_cross (r := 𝟙 m) (g := r) (H := F₀) (H' := κ.functor ⋙ H)
    (c := fun j => (c' j).whisker κ.functor) (fun j x => hc' j _) c
  refine ⟨H, ⟨fun {a x} u => V'.comp (A.app a) (H.map (κ.lift u)), fun {a b x} f u => ?_,
    fun {a x y} u f => ?_⟩, hH, fun {a x u} hu => ?_⟩
  · exact (comp_congr_right (A.app a) ((congrArg H.map (κ.lift_comp_left f u)).trans
      (H.map_comp (κ.functor.map f) (κ.lift u)))).trans <|
      (V'.assoc (A.app a) (H.map (κ.functor.map f)) (H.map (κ.lift u))).symm.trans <|
      (comp_congr (A.naturality f).symm (H.map (κ.lift u))).trans
      (V'.assoc (F₀.map f) (A.app b) (H.map (κ.lift u)))
  · exact (comp_congr_right (A.app a) ((congrArg H.map (κ.lift_comp u f)).trans
      (H.map_comp (κ.lift u) f))).trans (V'.assoc (A.app a) (H.map (κ.lift u)) (H.map f)).symm
  · have h : IsIso (C := V.Fib 0 r) (κ.lift u) :=
      IsCocart.isIso (IsCocart.of_comp (κ.isCocart a) (g' := 𝟙 k)
        (IsCocart.of_eq hu (κ.comp_lift u).symm))
    have : IsIso (C := V'.Fib 0 r) (H.map (κ.lift u)) := Functor.map_isIso H (κ.lift u)
    have hA : V'.IsCocart (A.app a) := hV'.isCocart_of_comp (fun j => hc' j (κ.functor.obj a))
      fun j => IsCocart.of_eq (hc j a) (hA j a).symm
    exact fun {_} => IsCocart.comp hA (isCocart_of_isIso (r := r) (H.map (κ.lift u)))

/-- The values of extensions at the morphisms by which objects move. -/
theorem Extension.existsUnique_cross (hV : V.IsLinearFamily) (hV' : V'.IsRexFamily)
    {l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} (E : Extension F₀ r) (E' : Extension F₀ (r ≫ g))
    (γ : V.PushFunctor (le_refl 0) r g) :
    ∃! σ : V'.Cross g E.functor (γ.functor ⋙ E'.functor), ∀ {a : V.Fib 0 (𝟙 m)} {x : V.Fib 0 r}
      (u : V.Hom (le_refl 0) (r := 𝟙 m) r a x), V'.comp (E.arrows.map u) (σ.app x) =
        E'.arrows.map (V.comp u (γ.arrow x)) := by
  obtain ⟨σ, hσ, hσ'⟩ := (Function.bijective_iff_existsUnique _).1 (ArrowMap.bijective_comp hV hV'
    E.isRexOver (E'.isRexOver.comp_push hV.toIsRexFamily γ) E.isCocart) (E'.arrows.push γ)
  refine ⟨σ, fun {a x} u => ?_, fun τ hτ => hσ' τ (ArrowMap.ext ?_)⟩
  · exact congrArg (fun β : ArrowMap F₀ g _ => β.map u) hσ
  · funext a x u
    exact hτ u

/-- Extensions to the objects over all maps form a displayed functor. -/
theorem exists_map_of_extension (hV : V.IsLinearFamily) (hV' : V'.IsLinearFamily)
    (E : ∀ {k : SegalGamma} (r : m ⟶ k), Extension F₀ r) : ∃ G : Map V V', IsRexMap G ∧
      ∀ {k : SegalGamma} (r : m ⟶ k), Nonempty (G.fib 0 r ≅ (E r).functor) := by
  have γ₀ {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) := (hV.nonempty_pushFunctor r g).some
  choose σ hσ hσ' using fun {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (γ : V.PushFunctor (le_refl 0) r g) => (E r).existsUnique_cross hV hV'.toIsRexFamily
      (E (r ≫ g)) γ
  let μ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Fib 0 r} {y : V.Fib 0 (r ≫ g)}
      (b : V.Hom (le_refl 0) g x y) :
      V'.Hom (le_refl 0) g ((E r).functor.obj x) ((E (r ≫ g)).functor.obj y) :=
    V'.comp ((σ (γ₀ r g)).app x) ((E (r ≫ g)).functor.map ((γ₀ r g).lift b))
  have hμ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} (γ : V.PushFunctor (le_refl 0) r g)
      {x : V.Fib 0 r} {y : V.Fib 0 (r ≫ g)} (b : V.Hom (le_refl 0) g x y) :
      μ b = V'.comp ((σ γ).app x) ((E (r ≫ g)).functor.map (γ.lift b)) := by
    obtain ⟨j, hj, -⟩ := existsUnique_natTrans_cross (c := (γ₀ r g).cross) (γ₀ r g).isCocart γ.cross
    have h := hσ' γ ((σ (γ₀ r g)).compTrans (Functor.whiskerRight j (E (r ≫ g)).functor))
      fun {a x} u => (V'.assoc ((E r).arrows.map u) ((σ (γ₀ r g)).app x) _).symm.trans <|
        (comp_congr (hσ (γ₀ r g) u) _).trans <|
        ((E (r ≫ g)).arrows.map_comp (V.comp u ((γ₀ r g).arrow x)) (j.app x)).symm.trans <|
        congrArg (E (r ≫ g)).arrows.map <| (V.assoc u ((γ₀ r g).arrow x) (j.app x)).trans <|
        comp_congr_right u (hj x)
    have h' : (γ₀ r g).lift b = j.app x ≫ γ.lift b :=
      IsCocart.hom_ext ((γ₀ r g).isCocart x) (g' := 𝟙 l) <| ((γ₀ r g).comp_lift b).trans <|
        ((comp_congr (hj x) (γ.lift b)).trans (γ.comp_lift b)).symm.trans
        (V.assoc ((γ₀ r g).arrow x) (j.app x) (γ.lift b))
    rw [← h]
    refine (comp_congr_right _ ((congrArg (E (r ≫ g)).functor.map h').trans
      ((E (r ≫ g)).functor.map_comp (j.app x) (γ.lift b)))).trans ?_
    exact (V'.assoc ((σ (γ₀ r g)).app x) ((E (r ≫ g)).functor.map (j.app x))
      ((E (r ≫ g)).functor.map (γ.lift b))).symm
  have hμ₁ {k : SegalGamma} {r : m ⟶ k} {x y : V.Fib 0 r} (f : x ⟶ y) :
      μ (g := 𝟙 k) f = (E r).functor.map f := by
    have h := hσ' (PushFunctor.refl V 0 r) ⟨fun x => V'.id ((E r).functor.obj x), fun f =>
      (V'.comp_id ((E r).functor.map f)).trans (V'.id_comp ((E r).functor.map f)).symm⟩
      fun {a x} u => (V'.comp_id ((E r).arrows.map u)).trans
        (congrArg (E r).arrows.map (V.comp_id u).symm)
    have h' : (PushFunctor.refl V 0 r).lift f = f :=
      (V.id_comp _).symm.trans ((PushFunctor.refl V 0 r).comp_lift f)
    refine (hμ (PushFunctor.refl V 0 r) f).trans ?_
    rw [← h]
    exact (V'.id_comp _).trans (congrArg (E r).functor.map h')
  have hμ₂ {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : V.Ob 0 r}
      {y : V.Ob 0 (r ≫ g)} {z : V.Ob 0 (r ≫ g ≫ g')} (a : V.Hom (le_refl 0) g x y)
      (b : V.Hom (le_refl 0) (r := r ≫ g) g' y z) : μ (V.comp a b) = V'.comp (μ a) (μ b) := by
    let γ := γ₀ r g
    let δ := γ₀ (r ≫ g) g'
    have h := hσ' (γ.comp δ) ((σ γ).comp ((σ δ).whisker γ.functor)) fun {a x} u =>
      (V'.assoc ((E r).arrows.map u) ((σ γ).app x) ((σ δ).app (γ.functor.obj x))).symm.trans <|
        (comp_congr (hσ γ u) _).trans <| (hσ δ (V.comp u (γ.arrow x))).trans <|
        congrArg (E (r ≫ g ≫ g')).arrows.map (V.assoc u (γ.arrow x) (δ.arrow _))
    have h' : (γ.comp δ).lift (V.comp a b) = δ.functor.map (γ.lift a) ≫ δ.lift b := by
      refine Eq.trans ?_ (δ.lift_comp_left (γ.lift a) b)
      refine IsCocart.hom_ext ((γ.comp δ).isCocart x) (g' := 𝟙 k'') ?_
      refine ((γ.comp δ).comp_lift _).trans ?_
      refine Eq.trans ?_ (V.assoc (γ.arrow x) (δ.arrow _) (δ.lift (V.comp (γ.lift a) b))).symm
      refine Eq.trans ?_ (comp_congr_right _ (δ.comp_lift (V.comp (γ.lift a) b))).symm
      refine Eq.trans ?_ (V.assoc (γ.arrow x) (γ.lift a) b)
      exact comp_congr (γ.comp_lift a).symm b
    refine (hμ (γ.comp δ) (V.comp a b)).trans ?_
    rw [← h]
    exact (comp_congr_right _ ((congrArg (E (r ≫ g ≫ g')).functor.map h').trans
      ((E (r ≫ g ≫ g')).functor.map_comp _ _))).trans
        (comp_exchange _ ((σ δ).naturality (γ.lift a)).symm _)
  have hμ₃ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Fib 0 r} {y : V.Fib 0 (r ≫ g)}
      {a : V.Hom (le_refl 0) g x y} (ha : V.IsCocart a) : V'.IsCocart (μ a) := by
    let γ := γ₀ r g
    let κ := γ₀ (𝟙 m) r
    have h : IsIso (C := V.Fib 0 (r ≫ g)) (γ.lift a) := IsCocart.isIso
      (IsCocart.of_comp (γ.isCocart x) (g' := 𝟙 l) (IsCocart.of_eq ha (γ.comp_lift a).symm))
    have h' : V'.IsCocart ((σ γ).app x) := Cross.isCocart_of_isRexOver hV hV'.toIsRexFamily
      (E r).isRexOver ((E (r ≫ g)).isRexOver.comp_push hV.toIsRexFamily γ) κ (fun a =>
        IsCocart.of_comp ((E r).isCocart (κ.isCocart a)) (IsCocart.of_eq ((E (r ≫ g)).isCocart
          (IsCocart.comp (κ.isCocart a) (γ.isCocart _))) (hσ γ (κ.arrow a)).symm)) x
    exact fun {_} => IsCocart.comp h' (isCocart_of_isIso (r := r ≫ g)
      ((E (r ≫ g)).functor.map (γ.lift a)))
  let G : Map V V' := Map.ofZero (fun {k r} x => (E r).functor.obj x) μ
    (fun {k r} x => (hμ₁ (r := r) (V.id x)).trans ((E r).functor.map_id x)) hμ₂
  have e {k : SegalGamma} (r : m ⟶ k) : G.fib 0 r ≅ (E r).functor :=
    NatIso.ofComponents (fun x => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((hμ₁ f).trans (Category.id_comp _).symm)
  refine ⟨G, ⟨?_, ?_, ?_⟩, fun {k} r => ⟨e r⟩⟩
  · intro i j h k l r g x y a ha
    match i, j with
    | 0, 0 => exact fun {_} => hμ₃ ha
  · intro i r
    match i with
    | 0 => exact ((E r).isRexOver.isRex.of_iso (e r).symm).preservesFiniteColimits
  · intro i r x z
    match i with
    | 0 => exact (hμ₁ (V.scal x z)).trans (hV.map_scal hV' (E r).isRexOver.isRex x z)

omit [∀ r : m ⟶ (1 : ℕ), Preadditive (V.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V.Fib 0 r)]
  [∀ r : m ⟶ (1 : ℕ), Preadditive (V'.Fib 0 r)] [∀ r : m ⟶ (1 : ℕ), Linear ℂ (V'.Fib 0 r)] in
/-- A family of right exact linear functors comes from a right exact displayed functor. -/
theorem IsRexFamily.exists_map (hV : V.IsRexFamily) (hV' : V'.IsRexFamily)
    (F : ∀ j : Fin m, V.Fib 0 (SegalGamma.segalMorphism m j) ⥤
      V'.Fib 0 (SegalGamma.segalMorphism m j))
    (hF : ∀ j, PreservesFiniteColimits (F j))
    (hF' : ∀ (j : Fin m) (x : V.Fib 0 (SegalGamma.segalMorphism m j)) (z : ℂ),
      (F j).map (V.scal x z) = V'.scal ((F j).obj x) z) :
    ∃ G : Map V V', IsRexMap G ∧ ∀ j, Nonempty (G.fib 0 (SegalGamma.segalMorphism m j) ≅ F j) := by
  obtain ⟨_, _, h₁, h₂⟩ := hV.exists_isKelly
  obtain ⟨_, _, h₁', h₂'⟩ := hV'.exists_isKelly
  have hV : V.IsLinearFamily := ⟨hV, h₁, h₂⟩
  have hV' : V'.IsLinearFamily := ⟨hV', h₁', h₂'⟩
  have hF := fun j => hV.isRex hV' (hF j) (hF' j)
  have π := fun j => (hV.nonempty_pushFunctor (𝟙 m) (SegalGamma.segalMorphism m j)).some
  obtain ⟨F₀, c, hc, hF₀⟩ := exists_isRexOver hV hV' π hF
  have E {k : SegalGamma} (r : m ⟶ k) := (nonempty_extension hV hV' hF₀ r).some
  obtain ⟨G, hG, e⟩ := exists_map_of_extension hV hV' E
  refine ⟨G, hG, fun j => ?_⟩
  obtain ⟨i⟩ := e (SegalGamma.segalMorphism m j)
  let E := E (SegalGamma.segalMorphism m j)
  obtain ⟨e', -⟩ := exists_iso_of_isCocart (fun x => E.isCocart ((π j).isCocart x)) (hc j)
    (E.arrows.cross (π j)).naturality (c j).naturality
  have h := E.isRexOver.isRex
  obtain ⟨θ, hθ⟩ := (hV.bijective_whiskerLeft (π j) h (hF j)).2 e'.hom
  have : IsIso (X := E.functor) (Y := F j) θ := isIso_of_map_bijective (hθ ▸ e'.isIso_hom)
    (hV.bijective_whiskerLeft (π j) (hF j) h).2 (hV.bijective_whiskerLeft (π j) h h).1
    (hV.bijective_whiskerLeft (π j) (hF j) (hF j)).1
  exact ⟨i ≪≫ asIso (Y := F j) θ⟩

end FurtherProofs.CatC.Displayed
