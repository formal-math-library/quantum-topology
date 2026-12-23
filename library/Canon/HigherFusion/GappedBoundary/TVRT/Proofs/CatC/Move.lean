/-
Displayed categories whose restrictions are given ones.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueObjects
import Canon.HigherCat.LoopGamma
import Canon.TensorCat.TC.Presentation

/-!
# Displayed categories with given restrictions

A displayed category `W` over the sets under `⟨m⟩` and isomorphisms of its restrictions along maps
`⟨m⟩ ⟶ ⟨M a⟩` with given displayed categories: if these agree where they meet, then `W` is
isomorphic to a displayed category whose restrictions are the given ones on the nose.

An isomorphic copy of `W` is nothing but names for its objects and morphisms, and names can be given
on each part.

## Main definitions

* `FurtherProofs.CatC.Displayed.Naming W`: names for the objects and morphisms of `W`.
* `FurtherProofs.CatC.Displayed.Naming.glue`: names that are given on parts.
* `FurtherProofs.CatC.Displayed.move`: a displayed category moved along isomorphisms of its
  restrictions.

## Main results

* `FurtherProofs.CatC.Displayed.exists_move_restrict`: its restrictions are the given ones.
* `FurtherProofs.CatC.Displayed.exists_move_restrict_legs`: the case of the three maps
  `⟨2⟩ ⟶ ⟨1⟩`.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC

namespace Displayed

variable {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q]

/-- Names for the objects and morphisms of a displayed category. -/
@[ext]
structure Naming (W : Displayed m P) where
  /-- The names of the objects over `i` and `r`. -/
  ob : ∀ {i : P} {k : SegalGamma} (r : m ⟶ k), Σ T : Type, T ≃ W.Ob i r
  /-- The names of the morphisms between two objects. -/
  hom : ∀ {i j : P} (h : i ≤ j) {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : W.Ob i r)
    (y : W.Ob j (r ≫ g)), Σ T : Type, T ≃ W.Hom h g x y

namespace Naming

variable {W : Displayed m P} (N : Naming W)

/-- The object with a given name. -/
abbrev obj {i : P} {k : SegalGamma} {r : m ⟶ k} : (N.ob (i := i) r).1 ≃ W.Ob i r :=
  (N.ob r).2

/-- The morphism with a given name. -/
abbrev map {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
    {y : W.Ob j (r ≫ g)} : (N.hom h g x y).1 ≃ W.Hom h g x y :=
  (N.hom h g x y).2

/-- The displayed category of names. -/
def cat : Displayed m P where
  Ob _ _ r := (N.ob r).1
  Hom h _ _ _ g x y := (N.hom h g (N.obj x) (N.obj y)).1
  id x := N.map.symm (W.id (N.obj x))
  comp a b := N.map.symm (W.comp (N.map a) (N.map b))
  scal x z := N.map.symm (W.scal (N.obj x) z)
  id_comp {i _ h k _ r g x _} a :=
    (congrArg (fun b : W.Hom (le_refl i) (𝟙 k) (N.obj x) (N.obj x) =>
      (N.map (h := h) (r := r) (g := g)).symm (W.comp b (N.map a)))
        (N.map.apply_symm_apply _)).trans
      ((congrArg (N.map (h := h) (r := r) (g := g)).symm (W.id_comp _)).trans
        (N.map.symm_apply_apply a))
  comp_id {_ j h _ k' r g _ y} a :=
    (congrArg (fun b : W.Hom (le_refl j) (r := r ≫ g) (𝟙 k') (N.obj y) (N.obj y) =>
      (N.map (h := h) (r := r) (g := g)).symm (W.comp (N.map a) b))
        (N.map.apply_symm_apply _)).trans
      ((congrArg (N.map (h := h) (r := r) (g := g)).symm (W.comp_id _)).trans
        (N.map.symm_apply_apply a))
  assoc {_ _ _ _ h h' h'' _ _ _ _ r g g' g'' _ _ _ _} a _ c :=
    congrArg (N.map (h := (h.trans h').trans h'') (r := r) (g := g ≫ g' ≫ g'')).symm
      ((congrArg (fun d => W.comp d (N.map c)) (N.map.apply_symm_apply _)).trans
        ((W.assoc _ _ _).trans (congrArg (W.comp (N.map a)) (N.map.apply_symm_apply _).symm)))

/-- Names stand for objects and morphisms. -/
def catMap : N.cat ⟶ W where
  obj x := N.obj x
  map a := N.map a
  map_id _ := N.map.apply_symm_apply _
  map_comp _ _ := N.map.apply_symm_apply _

instance : IsIso N.catMap :=
  isIso_of_bijective _ N.obj.bijective N.map.bijective

theorem catMap_scal {i : P} {r : m ⟶ (1 : ℕ)} (x : N.cat.Ob i r) (z : ℂ) :
    N.catMap.map (N.cat.scal x z) = W.scal (N.catMap.obj x) z :=
  N.map.apply_symm_apply _

/-- Restriction of names. -/
def restrict (f : m ⟶ m') (t : Q →o P) : Naming (W.restrict f t) where
  ob r := N.ob (f ≫ r)
  hom h _ _ r g x y := N.hom (t.monotone h) (r := f ≫ r) g x y

section Relabel

variable (A : Displayed m P) (c : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k}, A.Ob i r → A.Ob i r)
  (u : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : A.Ob i r), A.Hom (le_refl i) (𝟙 k) (c x) (c x))
  (p : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'}
    {g' : k' ⟶ k''} {x : A.Ob i r} {y : A.Ob j (r ≫ g)} {z : A.Ob l (r ≫ g ≫ g')},
      A.Hom h g (c x) (c y) → A.Hom h' (r := r ≫ g) g' (c y) (c z) →
        A.Hom (h.trans h') (g ≫ g') (c x) (c z))
  (s : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : A.Ob i r), ℂ → A.Hom (le_refl i) (𝟙 _) (c x) (c x))
  (hu : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : A.Ob i r), u x = A.id (c x))
  (hp : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'}
    {g' : k' ⟶ k''} {x : A.Ob i r} {y : A.Ob j (r ≫ g)} {z : A.Ob l (r ≫ g ≫ g')}
    (a : A.Hom h g (c x) (c y)) (b : A.Hom h' (r := r ≫ g) g' (c y) (c z)), p a b = A.comp a b)

/-- A displayed category whose objects are named by the values of a family of maps. -/
def relabel : Displayed m P where
  Ob i _ r := A.Ob i r
  Hom h _ _ _ g x y := A.Hom h g (c x) (c y)
  id x := u x
  comp a b := p a b
  scal x z := s x z
  id_comp {i _ _ k _ _ _ x _} a := (hp (u x) a).trans
    ((congrArg (fun b : A.Hom (le_refl i) (𝟙 k) (c x) (c x) => A.comp b a) (hu x)).trans
      (A.id_comp a))
  comp_id {_ j _ _ k' r g _ y} a := (hp a (u y)).trans
    ((congrArg (fun b : A.Hom (le_refl j) (r := r ≫ g) (𝟙 k') (c y) (c y) => A.comp a b)
      (hu y)).trans (A.comp_id a))
  assoc a b c := (hp _ _).trans ((comp_congr (hp _ _) c).trans
    ((A.assoc a b c).trans ((congrArg (A.comp a) (hp _ _)).symm.trans (hp _ _).symm)))

/-- The functor to the given displayed category. -/
def relabelMap : relabel A c u p s hu hp ⟶ A where
  obj x := c x
  map a := a
  map_id x := hu x
  map_comp a b := hp a b

include hu hp in
theorem exists_relabelMap_eq
    (hc : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : A.Ob i r), c x = x)
    (hs : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : A.Ob i r) (z : ℂ), s x z = A.scal (c x) z) :
    ∃ h : relabel A c u p s hu hp = A, relabelMap A c u p s hu hp = eqToHom h := by
  obtain rfl : @c = fun {_ _ _} x => x := by
    funext i k r x
    exact hc x
  obtain rfl : @u = fun {_ _ _} x => A.id x := by
    funext i k r x
    exact hu x
  obtain rfl : @p = fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} a b => A.comp a b := by
    funext i j l h h' k k' k'' r g g' x y z a b
    exact hp a b
  obtain rfl : @s = fun {_ _} x z => A.scal x z := by
    funext i r x z
    exact hs x z
  exact ⟨rfl, rfl⟩

end Relabel

section Iso

variable {A : Displayed m P} (e : W ≅ A)

/-- The objects and morphisms of an isomorphic displayed category as names. -/
noncomputable def ofIso : Naming W where
  ob {i _} r := ⟨A.Ob i r,
    { toFun := e.inv.obj
      invFun := e.hom.obj
      left_inv := fun x => congrArg (fun F : Map A A => F.obj x) e.inv_hom_id
      right_inv := fun x => congrArg (fun F : Map W W => F.obj x) e.hom_inv_id }⟩
  hom h _ _ _ g x y := ⟨A.Hom h g (e.hom.obj x) (e.hom.obj y),
    (Equiv.ofBijective _ (map_bijective e)).symm⟩

theorem ofIso_eq {A' : Displayed m P} (e' : W ≅ A') (h : A = A')
    (h' : e.hom ≫ eqToHom h = e'.hom) : ofIso e = ofIso e' := by
  subst h
  exact congrArg ofIso (Iso.ext ((Category.comp_id _).symm.trans h'))

theorem map_ofIso_map {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y : W.Ob j (r ≫ g)} (a : ((ofIso e).hom h g x y).1) :
    e.hom.map ((ofIso e).map a) = a :=
  (Equiv.ofBijective _ (map_bijective e)).apply_symm_apply a

/-- The displayed category of the names given by an isomorphism that keeps scalars is its
target. -/
theorem exists_cat_ofIso (he : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : W.Ob i r) (z : ℂ),
    e.hom.map (W.scal x z) = A.scal (e.hom.obj x) z) :
    ∃ h : (ofIso e).cat = A, (ofIso e).catMap ≫ e.hom = eqToHom h := by
  obtain ⟨h, h'⟩ := exists_relabelMap_eq A (fun x => e.hom.obj (e.inv.obj x))
    (fun x => e.hom.map (W.id (e.inv.obj x))) (fun a b => (ofIso e).cat.comp a b)
    (fun x z => e.hom.map (W.scal (e.inv.obj x) z))
    (fun x => e.hom.map_id _) (fun a b => (e.hom.map_comp _ _).trans
      ((congrArg (fun c => A.comp c _) (map_ofIso_map e a)).trans
        (congrArg (fun c => A.comp a c) (map_ofIso_map e b))))
    (fun x => congrArg (fun F : Map A A => F.obj x) e.inv_hom_id) (fun x z => he _ z)
  refine ⟨h, Eq.trans ?_ h'⟩
  exact Map.ext_of_heq (fun _ => rfl) fun a => heq_of_eq (map_ofIso_map e a)

end Iso

section Glue

variable {ι : Type*} {M : ι → SegalGamma} (f : ∀ a, m ⟶ M a)
  (F : ∀ a, Naming (W.restrict (f a) OrderHom.id))

open scoped Classical in
/-- Names that are given on the parts of a displayed category over the sets under some `⟨M a⟩`. -/
noncomputable def glue : Naming W where
  ob {i k} r :=
    if h : ∃ p : Σ a, M a ⟶ k, f p.1 ≫ p.2 = r then
      h.choose_spec ▸ (F h.choose.1).ob (i := i) h.choose.2
    else ⟨_, Equiv.refl _⟩
  hom {i j} hij {k _ r} g x y :=
    if h : ∃ p : Σ a, M a ⟶ k, f p.1 ≫ p.2 = r then
      (h.choose_spec ▸ fun x y => (F h.choose.1).hom hij (r := h.choose.2) g x y :
        ∀ (x : W.Ob i r) (y : W.Ob j (r ≫ g)), Σ T : Type, T ≃ W.Hom hij g x y) x y
    else ⟨_, Equiv.refl _⟩

theorem ob_eq_of_heq {k : SegalGamma} {r r' : m ⟶ k} (e : r = r')
    {G : Naming (W.restrict r OrderHom.id)} {G' : Naming (W.restrict r' OrderHom.id)}
    (h : HEq G G') {i : P} :
    (e ▸ G.ob (i := i) (𝟙 k) : Σ T : Type, T ≃ W.Ob i r') = G'.ob (𝟙 k) := by
  subst e
  cases h
  rfl

theorem hom_eq_of_heq {k l : SegalGamma} {r r' : m ⟶ k} (e : r = r')
    {G : Naming (W.restrict r OrderHom.id)} {G' : Naming (W.restrict r' OrderHom.id)}
    (h : HEq G G') {i j : P} (hij : i ≤ j) (g : k ⟶ l) (x : W.Ob i r') (y : W.Ob j (r' ≫ g)) :
    (e ▸ fun x y => G.hom hij (r := 𝟙 k) g x y :
        ∀ (x : W.Ob i r') (y : W.Ob j (r' ≫ g)), Σ T : Type, T ≃ W.Hom hij g x y) x y =
      G'.hom hij (r := 𝟙 k) g x y := by
  subst e
  cases h
  rfl

variable {f F}

/-- Names that agree where two parts meet restrict to the given ones. -/
theorem glue_restrict
    (hF : ∀ {a b : ι} {k : SegalGamma} (s : M a ⟶ k) (t : M b ⟶ k), f a ≫ s = f b ≫ t →
      HEq ((F a).restrict s OrderHom.id) ((F b).restrict t OrderHom.id)) (a : ι) :
    (glue f F).restrict (f a) OrderHom.id = F a := by
  have h {k : SegalGamma} (s : M a ⟶ k) : ∃ p : Σ a, M a ⟶ k, f p.1 ≫ p.2 = f a ≫ s :=
    ⟨⟨a, s⟩, rfl⟩
  refine Naming.ext ?_ ?_
  · funext i k s
    exact (dif_pos (h s)).trans (ob_eq_of_heq (h s).choose_spec (hF _ s (h s).choose_spec))
  · funext i j hij k l s g x y
    exact (dif_pos (h s)).trans
      (hom_eq_of_heq (h s).choose_spec (hF _ s (h s).choose_spec) hij g x y)

/-- Names that agree over `⟨0⟩` agree where two parts meet, if these meet over `⟨0⟩` only. -/
theorem heq_of_heq_zero (z : ∀ a, M a ⟶ (0 : ℕ)) (hz : ∀ a b, f a ≫ z a = f b ≫ z b)
    (h₀ : ∀ a b, HEq ((F a).restrict (z a) OrderHom.id) ((F b).restrict (z b) OrderHom.id))
    {a b : ι} {k : SegalGamma} {s : M a ⟶ k} {t : M b ⟶ k}
    (o : @Quiver.Hom SegalGamma _ (0 : ℕ) k) (hs : s = z a ≫ o) (ht : t = z b ≫ o) :
    HEq ((F a).restrict s OrderHom.id) ((F b).restrict t OrderHom.id) := by
  have key : ∀ {r r' : m ⟶ (0 : ℕ)} (_ : r = r')
      {G : Naming (W.restrict r OrderHom.id)} {G' : Naming (W.restrict r' OrderHom.id)},
        HEq G G' → HEq (G.restrict o OrderHom.id) (G'.restrict o OrderHom.id) := by
    rintro r _ rfl G _ ⟨⟩
    rfl
  subst hs ht
  exact key (hz a b) (h₀ a b)

end Glue

end Naming

section Move

variable {ι : Type*} {M : ι → SegalGamma} {W : Displayed m P} {f : ∀ a, m ⟶ M a}
  {A : ∀ a, Displayed (M a) P} (e : ∀ a, W.restrict (f a) OrderHom.id ≅ A a)

/-- The displayed category `W` moved along isomorphisms of its restrictions. -/
noncomputable def move : Displayed m P :=
  (Naming.glue f fun a => Naming.ofIso (e a)).cat

/-- The moved displayed category is isomorphic to the given one. -/
noncomputable def moveMap : move e ⟶ W :=
  (Naming.glue f fun a => Naming.ofIso (e a)).catMap

instance : IsIso (moveMap e) :=
  inferInstanceAs (IsIso (Naming.glue f fun a => Naming.ofIso (e a)).catMap)

theorem moveMap_scal {i : P} {r : m ⟶ (1 : ℕ)} (x : (move e).Ob i r) (z : ℂ) :
    (moveMap e).map ((move e).scal x z) = W.scal ((moveMap e).obj x) z :=
  Naming.catMap_scal _ x z

/-- The restrictions of the moved displayed category are the given ones. -/
theorem exists_move_restrict
    (he : ∀ (a : ι) {i : P} {r : M a ⟶ (1 : ℕ)} (x : (W.restrict (f a) OrderHom.id).Ob i r) (z : ℂ),
      (e a).hom.map ((W.restrict (f a) OrderHom.id).scal x z) = (A a).scal ((e a).hom.obj x) z)
    (h : ∀ {a b : ι} {k : SegalGamma} (s : M a ⟶ k) (t : M b ⟶ k), f a ≫ s = f b ≫ t →
      HEq (Naming.ofIso ((restrictFunctor s OrderHom.id).mapIso (e a)))
        (Naming.ofIso ((restrictFunctor t OrderHom.id).mapIso (e b)))) (a : ι) :
    ∃ h : (move e).restrict (f a) OrderHom.id = A a,
      (restrictFunctor (f a) OrderHom.id).map (moveMap e) ≫ (e a).hom = eqToHom h := by
  have key : ∀ N : Naming (W.restrict (f a) OrderHom.id), N = Naming.ofIso (e a) →
      ∃ h : N.cat = A a, N.catMap ≫ (e a).hom = eqToHom h := by
    rintro _ rfl
    exact Naming.exists_cat_ofIso (e a) (he a)
  exact key _ (Naming.glue_restrict (F := fun a => Naming.ofIso (e a)) h a)

end Move

section Legs

/-- The map `⟨m⟩ ⟶ ⟨0⟩`. -/
def toZero (m : SegalGamma) : @Quiver.Hom SegalGamma _ m (0 : ℕ) :=
  InducedCategory.homMk { toFun := fun _ => (0 : Fin 1), map_point := rfl }

/-- The maps `⟨2⟩ ⟶ ⟨1⟩` that keep the first point, the second point and both. -/
def legs : Fin 3 → @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)
  | 0 => SegalGamma.segalMorphism 2 0
  | 1 => SegalGamma.segalMorphism 2 1
  | 2 => TensorCat.foldMorphism

theorem hom_ext_one {k : SegalGamma} {s t : @Quiver.Hom SegalGamma _ (1 : ℕ) k}
    (h : s.hom.toFun (1 : Fin 2) = t.hom.toFun (1 : Fin 2)) : s = t := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j : Fin 2 => ?_))
  fin_cases j
  · exact s.hom.map_point.trans t.hom.map_point.symm
  · exact h

theorem legs_one (a : Fin 3) : (legs a).hom.toFun (1 : Fin 3) = (![1, 0, 1] a : Fin 2) := by
  fin_cases a <;> rfl

theorem legs_two (a : Fin 3) : (legs a).hom.toFun (2 : Fin 3) = (![0, 1, 1] a : Fin 2) := by
  fin_cases a <;> rfl

theorem eq_toZero_comp {k : SegalGamma} {s : @Quiver.Hom SegalGamma _ (1 : ℕ) k}
    (h : s.hom.toFun (1 : Fin 2) = s.hom.toFun (0 : Fin 2)) :
    s = toZero (1 : ℕ) ≫ SegalGamma.unitHom k :=
  hom_ext_one (h.trans s.hom.map_point)

theorem legs_comp_eq {a b : Fin 3} {k : SegalGamma} {s t : @Quiver.Hom SegalGamma _ (1 : ℕ) k}
    (h : legs a ≫ s = legs b ≫ t) : a = b ∧ s = t ∨
      s = toZero (1 : ℕ) ≫ SegalGamma.unitHom k ∧ t = toZero (1 : ℕ) ≫ SegalGamma.unitHom k := by
  have h₀ : s.hom.toFun (0 : Fin 2) = t.hom.toFun (0 : Fin 2) :=
    s.hom.map_point.trans t.hom.map_point.symm
  have h₁ : s.hom.toFun (![1, 0, 1] a : Fin 2) = t.hom.toFun (![1, 0, 1] b : Fin 2) := by
    rw [← legs_one, ← legs_one]
    exact congrArg (fun r => r.hom.toFun (1 : Fin 3)) h
  have h₂ : s.hom.toFun (![0, 1, 1] a : Fin 2) = t.hom.toFun (![0, 1, 1] b : Fin 2) := by
    rw [← legs_two, ← legs_two]
    exact congrArg (fun r => r.hom.toFun (2 : Fin 3)) h
  fin_cases a <;> fin_cases b
  · exact Or.inl ⟨rfl, hom_ext_one h₁⟩
  · exact Or.inr ⟨eq_toZero_comp (h₁.trans h₀.symm), eq_toZero_comp (h₂.symm.trans h₀)⟩
  · exact Or.inr ⟨eq_toZero_comp (h₁.trans h₂.symm), eq_toZero_comp (h₂.symm.trans h₀)⟩
  · exact Or.inr ⟨eq_toZero_comp (h₂.trans h₀.symm), eq_toZero_comp (h₁.symm.trans h₀)⟩
  · exact Or.inl ⟨rfl, hom_ext_one h₂⟩
  · exact Or.inr ⟨eq_toZero_comp (h₂.trans h₁.symm), eq_toZero_comp (h₁.symm.trans h₀)⟩
  · exact Or.inr ⟨eq_toZero_comp (h₂.trans h₀.symm), eq_toZero_comp (h₁.symm.trans h₂)⟩
  · exact Or.inr ⟨eq_toZero_comp (h₁.trans h₀.symm), eq_toZero_comp (h₂.symm.trans h₁)⟩
  · exact Or.inl ⟨rfl, hom_ext_one h₁⟩

/-- Isomorphisms of the restrictions of `W` along the three maps `⟨2⟩ ⟶ ⟨1⟩` that agree over `⟨0⟩`
move `W` to a displayed category with given restrictions. -/
theorem exists_move_restrict_legs {W : Displayed (2 : ℕ) P} {A : Fin 3 → Displayed (1 : ℕ) P}
    (e : ∀ a, W.restrict (legs a) OrderHom.id ≅ A a)
    (he : ∀ (a : Fin 3) {i : P} {r : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
      (x : (W.restrict (legs a) OrderHom.id).Ob i r) (z : ℂ),
        (e a).hom.map ((W.restrict (legs a) OrderHom.id).scal x z) = (A a).scal ((e a).hom.obj x) z)
    (h₀ : ∀ a b : Fin 3,
      HEq (Naming.ofIso ((restrictFunctor (toZero (1 : ℕ)) OrderHom.id).mapIso (e a)))
        (Naming.ofIso ((restrictFunctor (toZero (1 : ℕ)) OrderHom.id).mapIso (e b)))) (a : Fin 3) :
    ∃ h : (move e).restrict (legs a) OrderHom.id = A a,
      (restrictFunctor (legs a) OrderHom.id).map (moveMap e) ≫ (e a).hom = eqToHom h := by
  refine exists_move_restrict e he (fun {a b k} s t hst => ?_) a
  obtain ⟨rfl, rfl⟩ | ⟨hs, ht⟩ := legs_comp_eq hst
  · rfl
  · exact Naming.heq_of_heq_zero (F := fun a => Naming.ofIso (e a)) (fun _ => toZero (1 : ℕ))
      (fun _ _ => rfl) h₀ _ hs ht

end Legs

end Displayed

end FurtherProofs.CatC
