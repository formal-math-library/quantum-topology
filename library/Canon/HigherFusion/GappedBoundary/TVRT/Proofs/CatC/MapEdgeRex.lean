/-
Edges of right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cocart
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.MapEdge

/-!
# Edges of right exact displayed functors

The edges of right exact functors are those of right exact displayed functors, and their maps are
the transformations.

## Main results

* `FurtherProofs.CatC.Displayed.isRexEdge_mapEdge`
* `FurtherProofs.CatC.Displayed.IsRexEdge.exists_mapEdge`
* `FurtherProofs.CatC.Displayed.existsUnique_transMap`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)}

/-- Maps of edges that are the identity on the vertices are transformations. -/
theorem existsUnique_transMap {F G : Map V V'} {T : mapEdge G ⟶ mapEdge F} (hT : IsVertical T) :
    ∃! t : Trans F G, transMap t = T := by
  have h₀ : ∀ {i : Fin 2} {k : SegalGamma} {r : m ⟶ k} (x : edgeOb V V' i r),
      T.obj (i := i) (r := r) x = x := fun x => eq_of_heq (hT.obj_heq x)
  have h₁ : ∀ {i : Fin 2} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : (mapEdge G).Ob i r}
      {y : (mapEdge G).Ob i (r ≫ g)} (a : (mapEdge G).Hom (le_refl i) g x y), HEq (T.map a) a :=
    fun a => hT.map_heq a
  obtain ⟨o, μ, hid, hcomp⟩ := T
  obtain rfl : @o = fun {_ _ _} x => x := by
    funext i k r x
    exact h₀ x
  let ν {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : V.Ob 0 r} {y : V'.Ob 0 (r ≫ g)}
      (a : V'.Hom (le_refl 0) g (G.obj x) y) : V'.Hom (le_refl 0) g (F.obj x) y :=
    μ (i := 0) (j := 1) (h := Fin.zero_le 1) (r := r) (g := g) (x := x) (y := y) a
  have h₂ : ∀ {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : V.Ob 0 r}
      {y : V'.Ob 0 (r ≫ g)} {z : V'.Ob 0 (r ≫ g ≫ g')} (a : V'.Hom (le_refl 0) g (G.obj x) y)
      (b : V'.Hom (le_refl 0) (r := r ≫ g) g' y z), ν (V'.comp a b) = V'.comp (ν a) b := by
    intro k k' k'' r g g' x y z a b
    have := hcomp (i := 0) (j := 1) (l := 1) (h := Fin.zero_le 1) (h' := le_refl 1) (r := r)
      (g := g) (g' := g') (x := x) (y := y) (z := z) a b
    exact this.trans (congrArg (V'.comp (ν a)) (eq_of_heq (h₁ (i := 1) (r := r ≫ g) b)))
  have h₃ : ∀ {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : V.Ob 0 r}
      {y : V.Ob 0 (r ≫ g)} {z : V'.Ob 0 (r ≫ g ≫ g')} (a : V.Hom (le_refl 0) g x y)
      (b : V'.Hom (le_refl 0) (r := r ≫ g) g' (G.obj y) z),
        ν (V'.comp (G.map a) b) = V'.comp (F.map a) (ν (r := r ≫ g) b) := by
    intro k k' k'' r g g' x y z a b
    have := hcomp (i := 0) (j := 0) (l := 1) (h := le_refl 0) (h' := Fin.zero_le 1) (r := r)
      (g := g) (g' := g') (x := x) (y := y) (z := z) a b
    exact this.trans (congrArg (fun c => V'.comp (F.map c) (ν (r := r ≫ g) b))
      (eq_of_heq (h₁ (i := 0) (r := r) a)))
  let t : Trans F G :=
    { app := fun {i k r} x => match i with
        | 0 => ν (V'.id (G.obj x))
      naturality := fun {i j h k l r g x y} a => match i, j with
        | 0, 0 => (h₂ (V'.id (G.obj x)) (G.map a)).symm.trans
            ((congrArg ν ((V'.id_comp (G.map a)).trans (V'.comp_id (G.map a)).symm)).trans
              (h₃ a (V'.id (G.obj y)))) }
  refine ⟨t, Map.ext_of_heq (fun _ => rfl) fun {i j h k l r g x y} a => ?_, fun t' ht' => ?_⟩
  · match i, j with
    | 0, 0 => exact (h₁ (i := 0) (r := r) a).symm
    | 1, 1 => exact (h₁ (i := 1) (r := r) a).symm
    | 0, 1 => exact heq_of_eq ((h₂ (V'.id (G.obj x)) a).symm.trans (congrArg ν (V'.id_comp a)))
    | 1, 0 => exact a.elim
  · refine Trans.ext ?_
    funext i k r x
    match i with
    | 0 =>
      exact (V'.comp_id (t'.app (i := 0) x)).symm.trans (eq_of_heq (Map.map_heq ht' (i := 0)
        (j := 1) (h' := Fin.zero_le 1) (r := r) (g := 𝟙 k) (x := x) (y := G.obj x)
          (V'.id (G.obj x))))

/-- The edge of a right exact displayed functor. -/
theorem isRexEdge_mapEdge (hV : V.IsRexFamily) (hV' : V'.IsRexFamily) {F : Map V V'}
    (hF : IsRexMap F) : (mapEdge F).IsRexEdge where
  isRexFamily i := by
    match i with
    | 0 => exact (vertex_zero_mapEdge F).symm ▸ hV
    | 1 => exact (vertex_one_mapEdge F).symm ▸ hV'
  exists_isCocart {i j} h {k l r} g x := by
    match i, j with
    | 0, 0 =>
      obtain ⟨y, a, ha⟩ := hV.exists_isCocart g x
      refine ⟨y, a, fun {n} h' l' g' z => ?_⟩
      match n with
      | 0 => exact ha (le_refl 0) g' z
      | 1 => exact hF.isCocart ha (le_refl 0) g' z
    | 0, 1 =>
      obtain ⟨y, a, ha⟩ := hV'.exists_isCocart g (F.obj x)
      refine ⟨y, a, fun {n} h' l' g' z => ?_⟩
      match n with
      | 0 => exact absurd h' (by decide)
      | 1 => exact ha (le_refl 0) g' z
    | 1, 1 =>
      obtain ⟨y, a, ha⟩ := hV'.exists_isCocart g x
      refine ⟨y, a, fun {n} h' l' g' z => ?_⟩
      match n with
      | 0 => exact absurd h' (by decide)
      | 1 => exact ha (le_refl 0) g' z
    | 1, 0 => exact absurd h (by decide)
  exists_preservesFiniteColimits {i j} h r := by
    match i, j with
    | 0, 0 => exact ⟨PushFunctor.refl _ 0 r, inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
    | 0, 1 =>
      refine ⟨{ functor := F.fib 0 r
                arrow := fun x => V'.id (F.obj x)
                isCocart := fun x {n} h' l' g' z => ?_
                naturality := fun {x y} f => ?_ }, hF.preservesFiniteColimits 0 r⟩
      · match n with
        | 0 => exact absurd h' (by decide)
        | 1 => exact isCocart_id (W := V') (F.obj x) (le_refl 0) g' z
      · exact (V'.comp_id (F.map f)).trans (V'.id_comp (F.map f)).symm
    | 1, 1 => exact ⟨PushFunctor.refl _ 1 r, inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
    | 1, 0 => exact absurd h (by decide)
  scal_comp {i j h r x y} a z := by
    match i, j with
    | 0, 0 => exact hV.scal_comp a z
    | 0, 1 => exact (comp_congr (hF.map_scal x z) a).trans (hV'.scal_comp a z)
    | 1, 1 => exact hV'.scal_comp a z
    | 1, 0 => exact a.elim

/-- Every edge of right exact functors is the edge of a displayed functor. -/
theorem IsRexEdge.exists_mapEdge {W : Displayed m (Fin 2)} (hW : W.IsRexEdge)
    (h₀ : (vertex 0).obj W = V) (h₁ : (vertex 1).obj W = V') :
    ∃ F : Map V V', IsRexMap F ∧ ∃ e : mapEdge F ≅ W, IsVertical e.hom := by
  subst h₀ h₁
  have hx : W.HasPushes := hW.hasPushes
  have ht : ∀ i : Fin 2, i ≤ 1 := Fin.le_last
  let F : Map ((vertex 0).obj W) ((vertex 1).obj W) :=
    { obj := fun {i k r} x => hx.obj (ht 0) (r := r) x
      map := fun {i j h k l r g x y} a => hx.map ht (i := 0) (j := 0) (h := le_refl 0) (r := r) a
      map_id := fun {i k r} x => hx.map_id ht (i := 0) (r := r) x
      map_comp := fun {i j l h h' k k' k'' r g g' x y z} a b =>
        hx.map_comp ht (i := 0) (j := 0) (l := 0) (h := le_refl 0) (h' := le_refl 0) (r := r) a b }
  refine ⟨F, ⟨fun {i j h k l r g x y a} ha => ?_, fun i r => ?_, fun {i r} x z => ?_⟩, ?_⟩
  · match i, j with
    | 0, 0 =>
      have ha' : W.IsCocart (h := le_refl 0) (r := r) (g := g) a := by
        obtain ⟨y', a', ha'⟩ := hW.exists_isCocart (le_refl 0) (r := r) g x
        exact IsCocart.of_vertex (r := r) ha ha'
      have h₁ : W.IsCocart (W.comp a (hx.hom (ht 0) (r := r ≫ g) y) : W.Hom (ht 0) g x _) :=
        IsCocart.comp ha' (IsPush.isCocart (hx.isPush (ht 0) (r := r ≫ g) y))
      have h₂ : W.IsCocart (h := le_refl 1) (r := r) (g := g) (F.map a) :=
        IsCocart.of_comp (IsPush.isCocart (hx.isPush (ht 0) (r := r) x))
          ((congrArg W.IsCocart (hx.hom_comp_map ht (h := le_refl 0) (r := r) a)).mpr @h₁)
      exact fun {n} _ {l'} g' z => h₂ (le_refl 1) g' z
  · match i with
    | 0 =>
      obtain ⟨G, hG⟩ := hW.exists_preservesFiniteColimits (ht 0) r
      let F' : W.PushFunctor (ht 0) r (𝟙 _) :=
        { functor := F.fib 0 r
          arrow := fun x => hx.hom (ht 0) x
          isCocart := fun x => IsPush.isCocart (hx.isPush (ht 0) x)
          naturality := fun {x y} f => (hx.hom_comp_map ht (h := le_refl 0) (r := r) f).symm }
      obtain ⟨e⟩ := PushFunctor.nonempty_iso G F'
      exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e hG
  · match i with
    | 0 => exact hx.map_eq ht (h := le_refl 0) (r := r) _ _ (hW.scal_comp _ z).symm
  · let E : mapEdge F ⟶ W :=
      { obj := fun {i k r} x => match i with
          | 0 => x
          | 1 => x
        map := fun {i j h k l r g x y} a => match i, j with
          | 0, 0 => a
          | 0, 1 => W.comp (hx.hom (ht 0) (r := r) x) a
          | 1, 1 => a
          | 1, 0 => a.elim
        map_id := fun {i k r} x => match i with
          | 0 => rfl
          | 1 => rfl
        map_comp := fun {i j l h h' k k' k'' r g g' x y z} a b => by
          match i, j, l with
          | 0, 0, 0 => rfl
          | 0, 0, 1 =>
            exact (W.assoc (r := r) (hx.hom (ht 0) x) (hx.map ht a) b).symm.trans
              ((comp_congr (hx.hom_comp_map ht (r := r) a) b).trans
                (W.assoc (r := r) a (hx.hom (r := r ≫ g) (ht 0) y) b))
          | 0, 1, 1 => exact (W.assoc (r := r) (hx.hom (ht 0) x) a b).symm
          | 1, 1, 1 => rfl
          | 0, 1, 0 => exact b.elim
          | 1, 0, 0 => exact a.elim
          | 1, 0, 1 => exact a.elim
          | 1, 1, 0 => exact b.elim }
    have : IsIso E := by
      refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
      · match i with
        | 0 => exact Function.bijective_id
        | 1 => exact Function.bijective_id
      · match i, j with
        | 0, 0 => exact Function.bijective_id
        | 0, 1 => exact hx.isPush (ht 0) (r := r) x (le_refl 1) g y
        | 1, 1 => exact Function.bijective_id
        | 1, 0 => exact absurd h (by decide)
    exact ⟨asIso E, fun i => match i with
      | 0 => ⟨rfl, rfl⟩
      | 1 => ⟨rfl, rfl⟩⟩

end FurtherProofs.CatC.Displayed
