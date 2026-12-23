/-
A string and an edge that starts where it ends have a composite.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Lifts

/-!
# Gluing a string and an edge

In the composite of a string and an edge that starts where it ends, a morphism from an object over
the string to one over the end of the edge is a morphism of the edge from the object moved to the
common vertex.

## Main definitions

* `FurtherProofs.CatC.Displayed.collage`: the composite.

## Main results

* `FurtherProofs.CatC.Displayed.exists_obj_of_restrict`
-/

open CategoryTheory HigherCat Opposite Simplicial
open Canon.SimplicialSpace (frontIncl backIncl)

namespace FurtherProofs.CatC

namespace Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {W : Displayed m P}

/-- The object reached by a chosen cocartesian morphism. -/
noncomputable def HasPushes.obj (hW : W.HasPushes) {i j : P} (h : i ≤ j) {k : SegalGamma}
    {r : m ⟶ k} (u : W.Ob i r) : W.Ob j r :=
  (hW h u).choose

/-- A chosen cocartesian morphism. -/
noncomputable def HasPushes.hom (hW : W.HasPushes) {i j : P} (h : i ≤ j) {k : SegalGamma}
    {r : m ⟶ k} (u : W.Ob i r) : W.Hom h (𝟙 k) u (hW.obj h u) :=
  (hW h u).choose_spec.choose

theorem HasPushes.isPush (hW : W.HasPushes) {i j : P} (h : i ≤ j) {k : SegalGamma} {r : m ⟶ k}
    (u : W.Ob i r) : W.IsPush (hW.hom h u) :=
  (hW h u).choose_spec.choose_spec

/-- The factor of a morphism through a cocartesian one. -/
noncomputable def IsPush.factor {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {u : W.Ob i r}
    {v : W.Ob j r} {a : W.Hom h (𝟙 k) u v} (ha : W.IsPush a) {l : P} (h' : j ≤ l) {k' : SegalGamma}
    {g : k ⟶ k'} {w : W.Ob l (r ≫ g)} (c : W.Hom (h.trans h') g u w) : W.Hom h' g v w :=
  (ha h' g w).2 c |>.choose

theorem IsPush.comp_factor {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {u : W.Ob i r}
    {v : W.Ob j r} {a : W.Hom h (𝟙 k) u v} (ha : W.IsPush a) {l : P} (h' : j ≤ l) {k' : SegalGamma}
    {g : k ⟶ k'} {w : W.Ob l (r ≫ g)} (c : W.Hom (h.trans h') g u w) :
    W.comp a (ha.factor h' c) = c :=
  (ha h' g w).2 c |>.choose_spec

theorem comp_congr {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {u : W.Ob i r} {v : W.Ob j (r ≫ g)} {w : W.Ob l (r ≫ g ≫ g')}
    {a a' : W.Hom h g u v} (e : a = a') (b : W.Hom h' (r := r ≫ g) g' v w) :
    W.comp a b = W.comp a' b :=
  congrArg (fun c => W.comp c b) e

/-- A morphism over an identity with an inverse is cocartesian. -/
theorem isPush_of_inverse {j : P} {k : SegalGamma} {r : m ⟶ k} {v w : W.Ob j r}
    {c : W.Hom (le_refl j) (𝟙 k) v w} {d : W.Hom (le_refl j) (𝟙 k) w v}
    (h : (W.comp c d : W.Hom (le_refl j) (𝟙 k) v v) = W.id v)
    (h' : (W.comp d c : W.Hom (le_refl j) (𝟙 k) w w) = W.id w) : W.IsPush c :=
  fun _ _ _ _ => Function.bijective_iff_has_inverse.2
    ⟨fun b => W.comp d b, fun b => (W.assoc d c b).symm.trans
        ((congrArg (fun a : W.Hom (le_refl j) (𝟙 k) w w => W.comp a b) h').trans (W.id_comp b)),
      fun b => (W.assoc c d b).symm.trans
        ((congrArg (fun a : W.Hom (le_refl j) (𝟙 k) v v => W.comp a b) h).trans (W.id_comp b))⟩

/-- Identities are cocartesian. -/
theorem isPush_id {j : P} {k : SegalGamma} {r : m ⟶ k} (u : W.Ob j r) : W.IsPush (W.id u) :=
  isPush_of_inverse (W.id_comp _) (W.id_comp _)

/-- Cocartesian morphisms out of one object differ by an invertible one. -/
theorem IsPush.exists_inverse {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {u : W.Ob i r}
    {v w : W.Ob j r} {a : W.Hom h (𝟙 k) u v} (ha : W.IsPush a) {b : W.Hom h (𝟙 k) u w}
    (hb : W.IsPush b) {c : W.Hom (le_refl j) (𝟙 k) v w}
    (hc : (W.comp a c : W.Hom h (𝟙 k) u w) = b) : ∃ d : W.Hom (le_refl j) (𝟙 k) w v,
      (W.comp c d : W.Hom (le_refl j) (𝟙 k) v v) = W.id v ∧
        (W.comp d c : W.Hom (le_refl j) (𝟙 k) w w) = W.id w := by
  obtain ⟨d, hd⟩ : ∃ d : W.Hom (le_refl j) (𝟙 k) w v, (W.comp b d : W.Hom h (𝟙 k) u v) = a :=
    (hb (le_refl j) (𝟙 k) v).2 a
  refine ⟨d, (ha (le_refl j) (𝟙 k) v).1 ?_, (hb (le_refl j) (𝟙 k) w).1 ?_⟩
  · exact (W.assoc a c d).symm.trans ((congrArg (fun a : W.Hom h (𝟙 k) u w => W.comp a d) hc).trans
      (hd.trans (W.comp_id a).symm))
  · exact (W.assoc b d c).symm.trans ((congrArg (fun a : W.Hom h (𝟙 k) u v => W.comp a c) hd).trans
      (hc.trans (W.comp_id b).symm))

/-- Composites of cocartesian morphisms are cocartesian. -/
theorem IsPush.comp {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k : SegalGamma} {r : m ⟶ k}
    {u : W.Ob i r} {v : W.Ob j r} {w : W.Ob l r} {a : W.Hom h (𝟙 k) u v} (ha : W.IsPush a)
    {b : W.Hom h' (𝟙 k) v w} (hb : W.IsPush b) :
    W.IsPush (W.comp a b : W.Hom (h.trans h') (𝟙 k) u w) := fun {q} hq {k'} g z => by
  have := (ha (h'.trans hq) g z).comp (hb hq g z)
  exact (congrArg Function.Bijective (funext fun c => W.assoc a b c)).mpr this

/-- Displayed functors that agree on objects and morphisms are equal. -/
theorem Map.ext_of_heq {W W' : Displayed m P} {F G : Map W W'}
    (h : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (u : W.Ob i r), F.obj u = G.obj u)
    (h' : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {u : W.Ob i r}
      {v : W.Ob j (r ≫ g)} (a : W.Hom h g u v), HEq (F.map a) (G.map a)) : F = G := by
  obtain ⟨o, f, _, _⟩ := F
  obtain ⟨o', f', _, _⟩ := G
  obtain rfl : @o = @o' := by
    funext i k r u
    exact h u
  obtain rfl : @f = @f' := by
    funext i j h k l r g u v a
    exact eq_of_heq (h' a)
  rfl

/-- A displayed functor that is bijective on objects and on morphisms is an isomorphism. -/
theorem isIso_of_bijective {W W' : Displayed m P} (F : W ⟶ W')
    (ho : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k}, Function.Bijective (F.obj (i := i) (r := r)))
    (hm : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {u : W.Ob i r}
      {v : W.Ob j (r ≫ g)}, Function.Bijective (F.map (h := h) (g := g) (x := u) (y := v))) :
    IsIso F := by
  choose s hs using fun {i : P} {k : SegalGamma} {r : m ⟶ k} => (ho (i := i) (r := r)).2
  have key : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {u : W'.Ob i r}
      {v : W'.Ob j (r ≫ g)} (b : W'.Hom h g u v), ∃ a : W.Hom h g (s u) (s v),
        HEq (F.map a) b := by
    intro i j h k l r g u v b
    have : ∀ (u₀ : W.Ob i r) (v₀ : W.Ob j (r ≫ g)) (hu : F.obj u₀ = u) (hv : F.obj v₀ = v),
        ∃ a : W.Hom h g u₀ v₀, HEq (F.map a) b := by
      rintro u₀ v₀ rfl rfl
      obtain ⟨a, rfl⟩ := hm.2 b
      exact ⟨a, HEq.rfl⟩
    exact this _ _ (hs u) (hs v)
  choose p hp using @key
  have inj : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {u u' : W.Ob i r}
      {v v' : W.Ob j (r ≫ g)} (a : W.Hom h g u v) (a' : W.Hom h g u' v'), u = u' → v = v' →
        HEq (F.map a) (F.map a') → HEq a a' := by
    rintro i j h k l r g u _ v _ a a' rfl rfl haa
    exact heq_of_eq (hm.1 (eq_of_heq haa))
  have hid : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} {u u' : W'.Ob i r}, u = u' →
      HEq (W'.id u) (W'.id u') := by
    rintro i k r u _ rfl
    rfl
  have hcomp : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
      {g : k ⟶ k'} {g' : k' ⟶ k''} {u u' : W'.Ob i r} {v v' : W'.Ob j (r ≫ g)}
      {w w' : W'.Ob l (r ≫ g ≫ g')} {a : W'.Hom h g u v} {a' : W'.Hom h g u' v'}
      {b : W'.Hom h' (r := r ≫ g) g' v w} {b' : W'.Hom h' (r := r ≫ g) g' v' w'},
      u = u' → v = v' → w = w' → HEq a a' → HEq b b' → HEq (W'.comp a b) (W'.comp a' b') := by
    rintro i j l h h' k k' k'' r g g' u _ v _ w _ a a' b b' rfl rfl rfl haa hbb
    rw [eq_of_heq haa, eq_of_heq hbb]
  let S : Map W' W :=
    { obj := s
      map := p
      map_id := fun u => eq_of_heq (inj _ _ rfl rfl ((hp _).trans
        ((hid (hs u).symm).trans (heq_of_eq (F.map_id _).symm))))
      map_comp := fun {_ _ _ _ _ _ _ _ r g g' u v w} a b => eq_of_heq (inj _ _ rfl rfl
        ((hp _).trans ((hcomp (hs u).symm (hs v).symm (hs w).symm (hp a).symm (hp b).symm).trans
          (heq_of_eq (F.map_comp _ _).symm)))) }
  exact ⟨S, Map.ext_of_heq (fun u => ho.1 (hs _)) fun a =>
      inj _ _ (ho.1 (hs _)) (ho.1 (hs _)) (hp _),
    Map.ext_of_heq (fun u => hs u) fun a => hp a⟩

/-- An isomorphism is bijective on objects. -/
theorem obj_bijective {W W' : Displayed m P} (e : W ≅ W') {i : P} {k : SegalGamma} {r : m ⟶ k} :
    Function.Bijective (e.hom.obj (i := i) (r := r)) :=
  ⟨Function.LeftInverse.injective (g := e.inv.obj (i := i) (r := r))
    fun u => congrArg (fun F : Map W W => F.obj u) e.hom_inv_id, obj_surjective e⟩

section Collage

variable {R : Type} [Preorder R] {t : R} (ht : ∀ i, i ≤ t) {x : Displayed m R}
  (hx : x.HasPushes) {y : Displayed m (Fin 2)}
  (T : (vertex t).obj x ⟶ (vertex (0 : Fin 2)).obj y)

/-- The morphism between the objects over the last vertex that a morphism induces. -/
noncomputable def HasPushes.map {i j : R} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {u : x.Ob i r} {v : x.Ob j (r ≫ g)} (a : x.Hom h g u v) :
    x.Hom (le_refl t) g (hx.obj (ht i) u) (hx.obj (ht j) v) :=
  IsPush.factor (hx.isPush (ht i) u) (le_refl t) (x.comp a (hx.hom (ht j) v))

theorem HasPushes.hom_comp_map {i j : R} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {u : x.Ob i r} {v : x.Ob j (r ≫ g)} (a : x.Hom h g u v) :
    (x.comp (hx.hom (ht i) u) (hx.map ht a) : x.Hom (ht i) g u (hx.obj (ht j) v)) =
      x.comp a (hx.hom (ht j) v) :=
  IsPush.comp_factor (hx.isPush (ht i) u) (le_refl t) (x.comp a (hx.hom (ht j) v))

theorem HasPushes.map_eq {i j : R} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {u : x.Ob i r} {v : x.Ob j (r ≫ g)} (a : x.Hom h g u v)
    (b : x.Hom (le_refl t) g (hx.obj (ht i) u) (hx.obj (ht j) v))
    (hb : (x.comp (hx.hom (ht i) u) b : x.Hom (ht i) g u (hx.obj (ht j) v)) =
      x.comp a (hx.hom (ht j) v)) : hx.map ht a = b :=
  (hx.isPush (ht i) u (le_refl t) g _).1 ((hx.hom_comp_map ht a).trans hb.symm)

theorem HasPushes.map_id {i : R} {k : SegalGamma} {r : m ⟶ k} (u : x.Ob i r) :
    hx.map ht (x.id u) = x.id (hx.obj (ht i) u) :=
  hx.map_eq ht _ _ ((x.comp_id _).trans (x.id_comp _).symm)

theorem HasPushes.map_comp {i j l : R} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {u : x.Ob i r} {v : x.Ob j (r ≫ g)}
    {w : x.Ob l (r ≫ g ≫ g')} (a : x.Hom h g u v) (b : x.Hom h' (r := r ≫ g) g' v w) :
    hx.map ht (x.comp a b) = x.comp (hx.map ht a) (hx.map (r := r ≫ g) ht b) :=
  hx.map_eq ht _ _ <| by
    have h₁ := x.assoc (r := r) (hx.hom (ht i) u) (hx.map ht a) (hx.map (r := r ≫ g) ht b)
    have h₂ := x.assoc (r := r) a (hx.hom (r := r ≫ g) (ht j) v) (hx.map (r := r ≫ g) ht b)
    have h₃ := x.assoc (r := r) a b (hx.hom (r := r ≫ g ≫ g') (ht l) w)
    refine h₁.symm.trans (Eq.trans ?_ (h₂.trans (Eq.trans ?_ h₃.symm)))
    · exact congrArg (fun c : x.Hom (ht i) g u (hx.obj (ht j) v) =>
        x.comp c (hx.map (r := r ≫ g) ht b)) (hx.hom_comp_map ht a)
    · exact congrArg (x.comp a) (hx.hom_comp_map (r := r ≫ g) ht b)

/-- The action on objects of a displayed functor between two vertices. -/
def vertexObj {k : SegalGamma} {r : m ⟶ k} (u : x.Ob t r) : y.Ob 0 r :=
  T.obj (i := 0) (r := r) u

/-- The action on morphisms of a displayed functor between two vertices. -/
def vertexMap {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {u : x.Ob t r} {v : x.Ob t (r ≫ g)}
    (a : x.Hom (le_refl t) g u v) : y.Hom (le_refl 0) g (vertexObj T u) (vertexObj T v) :=
  T.map (i := 0) (j := 0) (h := le_refl 0) (r := r) a

theorem vertexMap_id {k : SegalGamma} {r : m ⟶ k} (u : x.Ob t r) :
    vertexMap T (x.id u) = y.id (vertexObj T u) :=
  T.map_id (i := 0) (r := r) u

theorem vertexMap_comp {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {u : x.Ob t r} {v : x.Ob t (r ≫ g)} {w : x.Ob t (r ≫ g ≫ g')} (a : x.Hom (le_refl t) g u v)
    (b : x.Hom (le_refl t) (r := r ≫ g) g' v w) :
    vertexMap T (x.comp a b) = y.comp (vertexMap T a) (vertexMap (r := r ≫ g) T b) :=
  T.map_comp (i := 0) (j := 0) (l := 0) (h := le_refl 0) (h' := le_refl 0) (r := r) a b

/-- The objects of the composite. -/
def collageOb (x : Displayed m R) (y : Displayed m (Fin 2)) :
    WithTop R → ∀ {k : SegalGamma}, (m ⟶ k) → Type
  | some i, _, r => x.Ob i r
  | none, _, r => y.Ob 1 r

/-- The morphisms of the composite. -/
def collageHom : ∀ {i j : WithTop R}, i ≤ j → ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l),
    collageOb x y i r → collageOb x y j (r ≫ g) → Type
  | some _, some _, h, _, _, _, g, u, v => x.Hom (WithTop.coe_le_coe.1 h) g u v
  | some i, none, _, _, _, _, g, u, v =>
    y.Hom (Fin.zero_le 1) g (vertexObj T (hx.obj (ht i) u)) v
  | none, none, _, _, _, _, g, u, v => y.Hom (le_refl 1) g u v
  | none, some _, _, _, _, _, _, _, _ => Empty

/-- The identities of the composite. -/
def collageId : ∀ {i : WithTop R} {k : SegalGamma} {r : m ⟶ k} (u : collageOb x y i r),
    collageHom ht hx T (le_refl i) (𝟙 k) u u
  | some _, _, _, u => x.id u
  | none, _, _, u => y.id u

/-- The composition of the composite. -/
noncomputable def collageComp : ∀ {i j l : WithTop R} {h : i ≤ j} {h' : j ≤ l}
    {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {u : collageOb x y i r}
    {v : collageOb x y j (r ≫ g)} {w : collageOb x y l (r ≫ g ≫ g')},
    collageHom ht hx T h g u v → collageHom ht hx T h' (r := r ≫ g) g' v w →
      collageHom ht hx T (h.trans h') (g ≫ g') u w
  | some _, some _, some _, _, _, _, _, _, _, _, _, _, _, _, a, b => x.comp a b
  | some _, some _, none, _, _, _, _, _, _, _, _, _, _, _, a, b =>
    y.comp (vertexMap T (hx.map ht a)) b
  | some _, none, none, _, _, _, _, _, _, _, _, _, _, _, a, b => y.comp a b
  | none, none, none, _, _, _, _, _, _, _, _, _, _, _, a, b => y.comp a b
  | none, some _, _, _, _, _, _, _, _, _, _, _, _, _, a, _ => a.elim
  | some _, none, some _, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | none, none, some _, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim

/-- The scalars of the composite. -/
def collageScal : ∀ {i : WithTop R} {r : m ⟶ (1 : ℕ)} (u : collageOb x y i r),
    ℂ → collageHom ht hx T (le_refl i) (𝟙 _) u u
  | some _, _, u => x.scal u
  | none, _, u => y.scal u

/-- The composite of a string and an edge. -/
noncomputable def collage : Displayed m (WithTop R) where
  Ob := collageOb x y
  Hom := collageHom ht hx T
  id := collageId ht hx T
  comp := collageComp ht hx T
  scal := collageScal ht hx T
  id_comp {i j h k k' r g u v} a := by
    match i, j with
    | some i, some j => exact x.id_comp a
    | some i, none =>
      exact (comp_congr ((congrArg (vertexMap T) (hx.map_id ht u)).trans
        (vertexMap_id T _)) a).trans (y.id_comp a)
    | none, none => exact y.id_comp a
    | none, some j => exact a.elim
  comp_id {i j h k k' r g u v} a := by
    match i, j with
    | some i, some j => exact x.comp_id a
    | some i, none => exact y.comp_id a
    | none, none => exact y.comp_id a
    | none, some j => exact a.elim
  assoc {i j l n h h' h'' k k' k'' k₃ r g g' g'' u v w z} a b c := by
    match i, j, l, n with
    | some i, some j, some l, some n => exact x.assoc a b c
    | some i, some j, some l, none =>
      exact (comp_congr ((congrArg (vertexMap T) (hx.map_comp ht a b)).trans
        (vertexMap_comp T _ _)) c).trans
          (y.assoc (vertexMap T (hx.map ht a)) (vertexMap (r := r ≫ g) T (hx.map ht b)) c)
    | some i, some j, none, none => exact y.assoc (vertexMap T (hx.map ht a)) b c
    | some i, none, none, none => exact y.assoc a b c
    | none, none, none, none => exact y.assoc a b c
    | none, some j, _, _ => exact a.elim
    | _, none, some l, _ => exact b.elim
    | _, _, none, some n => exact c.elim

/-- A cocartesian morphism induces an invertible one over the last vertex. -/
theorem HasPushes.exists_inverse_map {i j : R} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k}
    {u : x.Ob i r} {v : x.Ob j r} {a : x.Hom h (𝟙 k) u v} (ha : x.IsPush a) :
    ∃ d : x.Hom (le_refl t) (𝟙 k) (hx.obj (ht j) v) (hx.obj (ht i) u),
      (x.comp (hx.map ht a) d : x.Hom (le_refl t) (𝟙 k) _ _) = x.id (hx.obj (ht i) u) ∧
        (x.comp d (hx.map ht a) : x.Hom (le_refl t) (𝟙 k) _ _) = x.id (hx.obj (ht j) v) :=
  IsPush.exists_inverse (hx.isPush (ht i) u) (IsPush.comp ha (hx.isPush (ht j) v))
    (hx.hom_comp_map ht a)

/-- Invertible morphisms over a vertex are cocartesian in the edge. -/
theorem isPush_vertexMap {k : SegalGamma} {r : m ⟶ k} {v w : x.Ob t r}
    {c : x.Hom (le_refl t) (𝟙 k) v w} {d : x.Hom (le_refl t) (𝟙 k) w v}
    (h : (x.comp c d : x.Hom (le_refl t) (𝟙 k) v v) = x.id v)
    (h' : (x.comp d c : x.Hom (le_refl t) (𝟙 k) w w) = x.id w) : y.IsPush (vertexMap T c) :=
  isPush_of_inverse (d := vertexMap T d)
    ((vertexMap_comp T c d).symm.trans ((congrArg (vertexMap T) h).trans (vertexMap_id T v)))
    ((vertexMap_comp T d c).symm.trans ((congrArg (vertexMap T) h').trans (vertexMap_id T w)))

/-- In the composite all objects move by cocartesian morphisms. -/
theorem hasPushes_collage (hy : y.HasPushes) : (collage ht hx T).HasPushes := by
  intro i j h k r u
  match i, j with
  | some i, some j =>
    refine ⟨hx.obj (WithTop.coe_le_coe.1 h) u, hx.hom (WithTop.coe_le_coe.1 h) u,
      fun {l} h' {k'} g w => ?_⟩
    match l with
    | some l => exact hx.isPush (WithTop.coe_le_coe.1 h) u (WithTop.coe_le_coe.1 h') g w
    | none =>
      obtain ⟨d, hd, hd'⟩ := hx.exists_inverse_map ht (hx.isPush (WithTop.coe_le_coe.1 h) u)
      exact isPush_vertexMap T hd hd' (Fin.zero_le 1) g w
  | some i, none =>
    refine ⟨hy.obj (Fin.zero_le 1) (vertexObj T (hx.obj (ht i) u)), hy.hom (Fin.zero_le 1) _,
      fun {l} h' {k'} g w => ?_⟩
    match l with
    | some l => exact absurd h' (WithTop.not_top_le_coe l)
    | none => exact hy.isPush (Fin.zero_le 1) _ (le_refl 1) g w
  | none, none =>
    refine ⟨hy.obj (le_refl 1) u, hy.hom (le_refl 1) _, fun {l} h' {k'} g w => ?_⟩
    match l with
    | some l => exact absurd h' (WithTop.not_top_le_coe l)
    | none => exact hy.isPush (le_refl 1) _ (le_refl 1) g w
  | none, some j => exact absurd h (WithTop.not_top_le_coe j)

/-- The last edge of a string extended by an edge. -/
def lastStep (t : R) : Fin 2 →o WithTop R where
  toFun
    | 0 => some t
    | 1 => none
  monotone' := Fin.monotone_iff_le_succ.2 (Fin.forall_fin_one.2 le_top)

/-- The last edge of the composite is compared with the given edge. -/
noncomputable def lastStepMap : (collage ht hx T).restrict (𝟙 m) (lastStep t) ⟶ y where
  obj {i k r} u := match i with
    | 0 => vertexObj T u
    | 1 => u
  map {i j h k l r g u v} a := match i, j with
    | 0, 0 => vertexMap T a
    | 0, 1 => y.comp (vertexMap T (hx.hom (ht t) u)) a
    | 1, 1 => a
    | 1, 0 => a.elim
  map_id {i k r} u := match i with
    | 0 => vertexMap_id T u
    | 1 => rfl
  map_comp {i j l h h' k k' k'' r g g' u v w} a b := by
    match i, j, l with
    | 0, 0, 0 => exact vertexMap_comp T a b
    | 0, 0, 1 =>
      have h₁ : y.comp (vertexMap T (hx.hom (ht t) u)) (vertexMap T (hx.map ht a)) =
          y.comp (vertexMap T a) (vertexMap (r := r ≫ g) T (hx.hom (ht t) v)) :=
        (vertexMap_comp T _ _).symm.trans ((congrArg (vertexMap T) (hx.hom_comp_map ht a)).trans
          (vertexMap_comp T a (hx.hom (ht t) v)))
      exact (y.assoc (vertexMap T (hx.hom (ht t) u)) (vertexMap T (hx.map ht a)) b).symm.trans
        ((comp_congr h₁ b).trans (y.assoc (vertexMap T a) (vertexMap (r := r ≫ g) T
          (hx.hom (ht t) v)) b))
    | 0, 1, 1 => exact (y.assoc (vertexMap T (hx.hom (ht t) u)) a b).symm
    | 1, 1, 1 => rfl
    | 0, 1, 0 => exact b.elim
    | 1, 0, 0 => exact a.elim
    | 1, 0, 1 => exact a.elim
    | 1, 1, 0 => exact b.elim

/-- The last edge of the composite is isomorphic to the given edge. -/
theorem isIso_lastStepMap [IsIso T] : IsIso (lastStepMap ht hx T) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g u v} => ?_)
  · match i with
    | 0 => exact obj_bijective (asIso T)
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact map_bijective (asIso T)
    | 0, 1 =>
      obtain ⟨d, hd, hd'⟩ := IsPush.exists_inverse (W := x) (r := r) (isPush_id (W := x) u)
        (hx.isPush (ht t) u) (c := hx.hom (ht t) u) (x.id_comp _)
      exact isPush_vertexMap T hd hd' (Fin.zero_le 1) g v
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The comparison of last edges is the identity on the vertices. -/
theorem isVertical_lastStepMap (e : (vertex t).obj x = (vertex (0 : Fin 2)).obj y) :
    IsVertical (lastStepMap ht hx (eqToHom e)) := fun i =>
  match i with
  | 0 => ⟨e, Map.ext_of_heq (fun {i _ _} _ => by obtain rfl := Subsingleton.elim i 0; rfl)
      fun {i j _ _ _ _ _ _ _} _ => by
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        rfl⟩
  | 1 => ⟨rfl, rfl⟩

end Collage

/-- An equality of displayed categories is the identity on the vertices. -/
theorem isVertical_eqToHom {W W' : Displayed m P} (e : W = W') : IsVertical (eqToHom e) := by
  subst e
  exact IsVertical.id W

variable {n : ℕ}

/-- The vertices of a string of length `n + 1` are those of its front part and a last one. -/
def toWithTop (n : ℕ) : Fin (n + 2) →o WithTop (Fin (n + 1)) where
  toFun := Fin.lastCases ⊤ fun i => (i : WithTop (Fin (n + 1)))
  monotone' i j h := by
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => simpa using h

theorem toWithTop_castSucc (i : Fin (n + 1)) : toWithTop n i.castSucc = i :=
  Fin.lastCases_castSucc (motive := fun _ => WithTop (Fin (n + 1))) i

theorem toWithTop_last : toWithTop n (Fin.last (n + 1)) = ⊤ :=
  Fin.lastCases_last (motive := fun _ => WithTop (Fin (n + 1)))

/-- A string and an edge that starts where it ends have a composite. -/
theorem exists_obj_of_restrict {x : Displayed m (Fin (n + 1))} {y : Displayed m (Fin (1 + 1))}
    (hx : x.HasPushes) (hy : y.HasPushes)
    (e : (vertex (Fin.last n)).obj x = (vertex (0 : Fin (1 + 1))).obj y) :
    ∃ z : Displayed m (Fin (n + 1 + 1)), z.HasPushes ∧
      (∃ a : z.restrict (𝟙 m) (frontIncl n 1).toOrderHom ≅ x, IsVertical a.hom) ∧
        ∃ b : z.restrict (𝟙 m) (backIncl n 1).toOrderHom ≅ y, IsVertical b.hom := by
  let w := collage Fin.le_last hx (eqToHom e)
  have hf : (toWithTop n).comp (frontIncl n 1).toOrderHom =
      ⟨some, fun _ _ h => WithTop.coe_le_coe.2 h⟩ :=
    OrderHom.ext _ _ (funext toWithTop_castSucc)
  have hb : (toWithTop n).comp (backIncl n 1).toOrderHom = lastStep (Fin.last n) :=
    OrderHom.ext _ _
      (funext (Fin.forall_fin_two.2 ⟨toWithTop_castSucc (Fin.last n), toWithTop_last⟩))
  have ef : (w.restrict (𝟙 m) (toWithTop n)).restrict (𝟙 m) (frontIncl n 1).toOrderHom = x :=
    congrArg (fun t => w.restrict (𝟙 m) t) hf
  have eb : (w.restrict (𝟙 m) (toWithTop n)).restrict (𝟙 m) (backIncl n 1).toOrderHom =
      w.restrict (𝟙 m) (lastStep (Fin.last n)) :=
    congrArg (fun t => w.restrict (𝟙 m) t) hb
  have := isIso_lastStepMap Fin.le_last hx (eqToHom e)
  exact ⟨w.restrict (𝟙 m) (toWithTop n), HasPushes.restrict (hasPushes_collage _ _ _ hy) _ _,
    ⟨eqToIso ef, isVertical_eqToHom ef⟩,
    eqToIso eb ≪≫ asIso (lastStepMap Fin.le_last hx (eqToHom e)),
    (isVertical_eqToHom eb).comp (isVertical_lastStepMap Fin.le_last hx e)⟩

end Displayed

end FurtherProofs.CatC
