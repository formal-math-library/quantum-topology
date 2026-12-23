/-
Cocartesian morphisms of displayed categories and functors that are the identity on vertices.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueObjects
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexFamilies

/-!
# Cocartesian morphisms of displayed categories

Cocartesian morphisms compose and cancel, and functors that move objects by them are isomorphic.

## Main results

* `FurtherProofs.CatC.Displayed.IsVertical.obj_heq`, `IsVertical.map_heq`: a displayed functor
  that is the identity on the vertices, on objects and on morphisms.
* `FurtherProofs.CatC.Displayed.PushFunctor.nonempty_iso`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {W W' : Displayed m P} {T : W ⟶ W'}

theorem eqToHom_obj_heq {V V' : Displayed m P} (e : V = V') {i : P} {k : SegalGamma} {r : m ⟶ k}
    (x : V.Ob i r) : HEq (Map.obj (eqToHom e) x) x := by
  subst e
  rfl

theorem eqToHom_map_heq {V V' : Displayed m P} (e : V = V') {i j : P} {h : i ≤ j}
    {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob i r} {y : V.Ob j (r ≫ g)}
    (a : V.Hom h g x y) : HEq (Map.map (eqToHom e) a) a := by
  subst e
  rfl

theorem IsVertical.obj_heq (hT : IsVertical T) {i : P} {k : SegalGamma} {r : m ⟶ k}
    (x : W.Ob i r) : HEq (T.obj x) x := by
  obtain ⟨e, he⟩ := hT i
  have h := congrArg (fun S : Map ((vertex i).obj W) ((vertex i).obj W') =>
    S.obj (i := 0) (r := r) x) he
  exact (heq_of_eq h).trans (eqToHom_obj_heq e (i := 0) (r := r) x)

theorem IsVertical.map_heq (hT : IsVertical T) {i : P} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y : W.Ob i (r ≫ g)} (a : W.Hom (le_refl i) g x y) : HEq (T.map a) a := by
  obtain ⟨e, he⟩ := hT i
  have h := Map.map_heq (i := 0) (j := 0) (h' := le_refl 0) (r := r) he a
  exact h.trans (eqToHom_map_heq e (i := 0) (j := 0) (h := le_refl 0) (r := r) a)

/-- Identities are cocartesian. -/
theorem isCocart_id {i : P} {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r) :
    W.IsCocart (W.id x) := fun {_} _ {_} _ _ =>
  (congrArg Function.Bijective (funext fun b => W.id_comp b)).mpr Function.bijective_id

/-- Composites of cocartesian morphisms are cocartesian. -/
theorem IsCocart.comp {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
    {a : W.Hom h g x y} (ha : W.IsCocart a) {b : W.Hom h' (r := r ≫ g) g' y z}
    (hb : W.IsCocart b) : W.IsCocart (W.comp a b) := fun {_} hq {_} f w => by
  have := (ha (h'.trans hq) (g' ≫ f) w).comp (hb hq f w)
  exact (congrArg Function.Bijective (funext fun c => W.assoc a b c)).mpr this

/-- A factor of a cocartesian morphism after a cocartesian one is cocartesian. -/
theorem IsCocart.of_comp {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
    {a : W.Hom h g x y} (ha : W.IsCocart a) {b : W.Hom h' (r := r ≫ g) g' y z}
    (hab : W.IsCocart (W.comp a b)) : W.IsCocart b := fun {_} hq {_} f w => by
  have h₁ := hab hq f w
  have h₂ := ha (h'.trans hq) (g' ≫ f) w
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  exact (congrArg Function.Bijective (funext fun c => W.assoc a b c)).mp h₁

theorem IsCocart.isPush {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {x : W.Ob i r}
    {y : W.Ob j r} {a : W.Hom h (𝟙 k) x y} (ha : W.IsCocart a) : W.IsPush a :=
  fun h' _ g' z => ha h' g' z

theorem IsPush.isCocart {i j : P} {h : i ≤ j} {k : SegalGamma} {r : m ⟶ k} {x : W.Ob i r}
    {y : W.Ob j r} {a : W.Hom h (𝟙 k) x y} (ha : W.IsPush a) : W.IsCocart a :=
  fun h' _ g' z => ha h' g' z

/-- A morphism over one vertex that is cocartesian there is cocartesian, if its source moves. -/
theorem IsCocart.of_vertex {i : P} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
    {y y' : W.Ob i (r ≫ g)} {a : W.Hom (le_refl i) g x y}
    (ha : ((vertex i).obj W).IsCocart (i := 0) (j := 0) (h := le_refl 0) (r := r) (g := g) a)
    {a' : W.Hom (le_refl i) g x y'} (ha' : W.IsCocart a') : W.IsCocart a := by
  obtain ⟨c, hc⟩ : ∃ c : W.Hom (le_refl i) (r := r ≫ g) (𝟙 l) y y',
    (W.comp a c : W.Hom (le_refl i) g x y') = a' := (ha (le_refl 0) (𝟙 l) y').2 a'
  obtain ⟨d, hd⟩ : ∃ d : W.Hom (le_refl i) (r := r ≫ g) (𝟙 l) y' y,
    (W.comp a' d : W.Hom (le_refl i) g x y) = a := (ha' (le_refl i) (𝟙 l) y).2 a
  have hcd : (W.comp c d : W.Hom (le_refl i) (r := r ≫ g) (𝟙 l) y y) = W.id y := by
    refine (ha (le_refl 0) (𝟙 l) y).1 ?_
    exact (W.assoc a c d).symm.trans ((congrArg (fun b : W.Hom (le_refl i) g x y' =>
      (W.comp b d : W.Hom (le_refl i) g x y)) hc).trans (hd.trans (W.comp_id a).symm))
  have hdc : (W.comp d c : W.Hom (le_refl i) (r := r ≫ g) (𝟙 l) y' y') = W.id y' := by
    refine (ha' (le_refl i) (𝟙 l) y').1 ?_
    exact (W.assoc a' d c).symm.trans ((congrArg (fun b : W.Hom (le_refl i) g x y =>
      (W.comp b c : W.Hom (le_refl i) g x y')) hd).trans (hc.trans (W.comp_id a').symm))
  have h : W.IsCocart (W.comp a' d : W.Hom (le_refl i) g x y) :=
    IsCocart.comp ha' (IsPush.isCocart (isPush_of_inverse hdc hcd))
  exact @Eq.mp _ _ (congrArg W.IsCocart hd) @h

/-- Functors that move objects are isomorphic. -/
theorem PushFunctor.nonempty_iso {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (F G : W.PushFunctor h r g) : Nonempty (F.functor ≅ G.functor) := by
  have key (F G : W.PushFunctor h r g) (x : W.Fib i r) :
      ∃ b : F.functor.obj x ⟶ G.functor.obj x,
        (W.comp (F.arrow x) b : W.Hom h g x (G.functor.obj x)) = G.arrow x :=
    (F.isCocart x (le_refl j) (𝟙 l) (G.functor.obj x)).2 (G.arrow x)
  choose b hb using key
  have inj (F : W.PushFunctor h r g) (x : W.Fib i r) {z : W.Fib j (r ≫ g)}
      {c c' : F.functor.obj x ⟶ z} (hc : (W.comp (F.arrow x) c : W.Hom h g x z) =
        W.comp (F.arrow x) c') : c = c' := (F.isCocart x (le_refl j) (𝟙 l) z).1 hc
  have hinv (F G : W.PushFunctor h r g) (x : W.Fib i r) : b F G x ≫ b G F x = 𝟙 _ :=
    inj F x ((W.assoc (F.arrow x) (b F G x) (b G F x)).symm.trans
      ((congrArg (fun c : W.Hom h g x (G.functor.obj x) =>
        (W.comp c (b G F x) : W.Hom h g x (F.functor.obj x))) (hb F G x)).trans
          ((hb G F x).trans (W.comp_id _).symm)))
  refine ⟨NatIso.ofComponents (fun x => ⟨b F G x, b G F x, hinv F G x, hinv G F x⟩) ?_⟩
  intro x y f
  refine inj F x ?_
  have h₁ : (W.comp (F.arrow x) (W.comp (F.functor.map f) (b F G y)) : W.Hom h g x _) =
      W.comp f (G.arrow y) :=
    (W.assoc (F.arrow x) (F.functor.map f) (b F G y)).symm.trans
      ((congrArg (fun c : W.Hom h g x (F.functor.obj y) =>
        (W.comp c (b F G y) : W.Hom h g x (G.functor.obj y))) (F.naturality f).symm).trans
          ((W.assoc f (F.arrow y) (b F G y)).trans (congrArg (W.comp f) (hb F G y))))
  have h₂ : (W.comp (F.arrow x) (W.comp (b F G x) (G.functor.map f)) : W.Hom h g x _) =
      W.comp (G.arrow x) (G.functor.map f) :=
    (W.assoc (F.arrow x) (b F G x) (G.functor.map f)).symm.trans
      (congrArg (fun c : W.Hom h g x (G.functor.obj x) =>
        (W.comp c (G.functor.map f) : W.Hom h g x (G.functor.obj y))) (hb F G x))
  exact h₁.trans ((G.naturality f).trans h₂.symm)

/-- The functor that moves nothing. -/
def PushFunctor.refl (W : Displayed m P) (i : P) {k : SegalGamma} (r : m ⟶ k) :
    W.PushFunctor (le_refl i) r (𝟙 k) where
  functor := 𝟭 _
  arrow x := W.id x
  isCocart x := isCocart_id x
  naturality f := (W.comp_id f).trans (W.id_comp f).symm

/-- The scalars of a family of linear categories are central. -/
theorem IsRexFamily.scal_comp {V : Displayed m (Fin 1)} (hV : V.IsRexFamily) {r : m ⟶ (1 : ℕ)}
    {x y : V.Ob 0 r} (a : V.Hom (le_refl 0) (𝟙 _) x y) (z : ℂ) :
    (V.comp (V.scal x z) a : V.Hom (le_refl 0) (𝟙 _) x y) = V.comp a (V.scal y z) := by
  obtain ⟨_, _, h, -⟩ := hV.exists_isKelly
  have key (x y : V.Fib 0 r) (a : x ⟶ y) : (z • 𝟙 x) ≫ a = a ≫ (z • 𝟙 y) := by simp
  rw [← h (r := r) x z, ← h (r := r) y z]
  exact key x y a

theorem IsRexEdge.hasPushes {W : Displayed m (Fin 2)} (hW : W.IsRexEdge) : W.HasPushes :=
  fun h k r x => by
    obtain ⟨y, a, ha⟩ := hW.exists_isCocart h (𝟙 k) x
    exact ⟨y, a, ha.isPush⟩

end FurtherProofs.CatC.Displayed
