/-
Composites of displayed categories of right exact linear functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Cocart
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexMaps

/-!
# Composition of right exact edges

Displayed categories of families of right exact linear functors form a condition on edges: it passes
along isomorphisms that are the identity on the vertices and to composites.

## Main definitions

* `FurtherProofs.CatC.rexEdge`: the condition.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC

namespace Displayed

variable {m : SegalGamma} {P : Type} [Preorder P] {W W' : Displayed m P}

/-- Morphisms out of the source of a morphism to objects over `n` factor uniquely through it. -/
def IsCocartAt {i j n : P} {h : i ≤ j} (h' : j ≤ n) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : Prop :=
  ∀ {l' : SegalGamma} (g' : l ⟶ l') (z : W.Ob n (r ≫ g ≫ g')),
    Function.Bijective fun b : W.Hom h' (r := r ≫ g) g' y z =>
      (W.comp a b : W.Hom (h.trans h') (g ≫ g') x z)

theorem IsCocartAt.comp {i j l n : P} {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ n} {k k' k'' : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)}
    {z : W.Ob l (r ≫ g ≫ g')} {a : W.Hom h g x y} {b : W.Hom h' (r := r ≫ g) g' y z}
    (ha : IsCocartAt (h'.trans h'') a) (hb : IsCocartAt h'' b) :
    IsCocartAt h'' (W.comp a b : W.Hom (h.trans h') (g ≫ g') x z) := fun g'' w =>
  (congrArg Function.Bijective (funext fun c => (W.assoc a b c).symm)).mp
    ((ha (g' ≫ g'') w).comp (hb g'' w))

theorem comp_congr_right {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
    (a : W.Hom h g x y) {b b' : W.Hom h' (r := r ≫ g) g' y z} (e : b = b') :
    W.comp a b = W.comp a b' :=
  congrArg (fun c => W.comp a c) e

/-- Isomorphisms are cocartesian. -/
theorem isCocartAt_hom {i n : P} (h' : i ≤ n) {k : SegalGamma} {r : m ⟶ k} {x y : W.Fib i r}
    (u : x ≅ y) : IsCocartAt (g := 𝟙 k) h' (u.hom : W.Hom le_rfl (𝟙 k) x y) :=
  fun g' z => isPush_of_inverse u.hom_inv_id u.inv_hom_id h' g' z

/-- Two morphisms that are cocartesian over the same indices differ by an isomorphism. -/
theorem exists_iso_comp_eq {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y y' : W.Fib j (r ≫ g)} {a : W.Hom h g x y} {a' : W.Hom h g x y'}
    (ha : IsCocartAt le_rfl a) (ha' : IsCocartAt le_rfl a') :
    ∃ u : y ≅ y', (W.comp a u.hom : W.Hom h g x y') = a' := by
  obtain ⟨u, hu⟩ := (ha (𝟙 l) y').2 a'
  obtain ⟨v, hv⟩ := (ha' (𝟙 l) y).2 a
  refine ⟨⟨u, v, (ha (𝟙 l) y).1 ?_, (ha' (𝟙 l) y').1 ?_⟩, hu⟩
  · exact (W.assoc a u v).symm.trans ((comp_congr hu v).trans (hv.trans (W.comp_id a).symm))
  · exact (W.assoc a' v u).symm.trans ((comp_congr hv u).trans (hu.trans (W.comp_id a').symm))

/-- A morphism that is cocartesian against the objects over its end is cocartesian if there is a
cocartesian morphism over the same indices. -/
theorem IsCocart.of_isCocartAt {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y y' : W.Ob j (r ≫ g)} {a : W.Hom h g x y} {a' : W.Hom h g x y'}
    (ha : W.IsCocart a) (ha' : IsCocartAt le_rfl a') : W.IsCocart a' := by
  obtain ⟨u, rfl⟩ := exists_iso_comp_eq (y := y) (y' := y') (fun g' z => ha le_rfl g' z) ha'
  exact fun h' _ g' z => IsCocartAt.comp (fun g'' w => ha _ g'' w) (isCocartAt_hom h' u) g' z

/-- Cocartesian morphisms pass along isomorphisms. -/
theorem IsCocart.map (e : W ≅ W') {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {a : W.Hom h g x y} (ha : W.IsCocart a) :
    W'.IsCocart (e.hom.map a) := fun h' _ g' z => by
  obtain ⟨z, rfl⟩ := obj_surjective e z
  exact (Function.Bijective.of_comp_iff _ (map_bijective e (x := y) (y := z))).1
    ((congrArg Function.Bijective (funext fun b => (e.hom.map_comp a b).symm)).mpr
      ((map_bijective e).comp (ha h' g' z)))

/-- Functors that move objects compose. -/
def PushFunctor.comp {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} (F : W.PushFunctor h r g) (G : W.PushFunctor h' (r ≫ g) g') :
    W.PushFunctor (h.trans h') r (g ≫ g') where
  functor := F.functor ⋙ G.functor
  arrow x := W.comp (F.arrow x) (G.arrow (F.functor.obj x))
  isCocart x := fun h'' _ g'' z => IsCocartAt.comp (fun g'' w => F.isCocart x _ g'' w)
    (fun g'' w => G.isCocart _ h'' g'' w) g'' z
  naturality {x y} f :=
    (W.assoc f (F.arrow y) (G.arrow _)).symm.trans ((comp_congr (F.naturality f) _).trans
      ((W.assoc (F.arrow x) (F.functor.map f) (G.arrow _)).trans
        ((comp_congr_right _ (G.naturality (F.functor.map f))).trans
          (W.assoc (F.arrow x) (G.arrow _) (G.functor.map (F.functor.map f))).symm)))

/-- Functors that move objects pass along isomorphisms. -/
def PushFunctor.ofIso (e : W ≅ W') {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
    (F : W.PushFunctor h r g) : W'.PushFunctor h r g :=
  let c : 𝟭 (W'.Fib i r) ≅ e.inv.fib i r ⋙ e.hom.fib i r :=
    eqToIso (congrArg (fun F : Map W' W' => F.fib i r) e.inv_hom_id).symm
  { functor := e.inv.fib i r ⋙ F.functor ⋙ e.hom.fib j (r ≫ g)
    arrow := fun x => W'.comp (c.hom.app x) (e.hom.map (F.arrow (e.inv.obj x)))
    isCocart := fun x {_} h' _ g' z => IsCocartAt.comp (isCocartAt_hom _ (c.app x))
      (fun g'' w => IsCocart.map e (F.isCocart _) h' g'' w) g' z
    naturality := fun {x y} f =>
      (W'.assoc f (c.hom.app y) (e.hom.map (F.arrow _))).symm.trans
        ((comp_congr (c.hom.naturality f) _).trans
          ((W'.assoc (c.hom.app x) (e.hom.map (e.inv.map f)) (e.hom.map (F.arrow _))).trans
            ((comp_congr_right _ ((e.hom.map_comp _ _).symm.trans
              ((congrArg e.hom.map (F.naturality _)).trans
                (e.hom.map_comp (F.arrow _) (F.functor.map (e.inv.map f)))))).trans
                (W'.assoc (c.hom.app x) (e.hom.map (F.arrow _))
                  (e.hom.map (F.functor.map (e.inv.map f)))).symm))) }

/-- A displayed functor that is the identity on the vertices keeps scalars. -/
theorem IsVertical.map_scal {F : W ⟶ W'} (hF : IsVertical F) {i : P} {r : m ⟶ (1 : ℕ)}
    (x : W.Ob i r) (z : ℂ) : F.map (W.scal x z) = W'.scal (F.obj x) z := by
  have key : ∀ {V V' : Displayed m (Fin 1)} (e : V = V') (x : V.Ob 0 r),
      Map.map (eqToHom e) (V.scal x z) = V'.scal (Map.obj (eqToHom e) x) z := by
    rintro V _ rfl x
    rfl
  obtain ⟨e, he⟩ := hF i
  have h := key e x
  rw [← he] at h
  exact h

/-- An isomorphism of displayed categories is an equivalence over every map. -/
theorem isEquivalence_fib (e : W ≅ W') (i : P) {k : SegalGamma} (r : m ⟶ k) :
    (e.hom.fib i r).IsEquivalence where
  faithful := ⟨fun h => (map_bijective e).1 h⟩
  full := ⟨(map_bijective e).2⟩
  essSurj := ⟨fun x => by
    obtain ⟨x, rfl⟩ := obj_surjective e x
    exact ⟨x, ⟨Iso.refl _⟩⟩⟩

/-- The condition passes along isomorphisms that are the identity on the vertices. -/
theorem IsRexEdge.of_iso {W W' : Displayed m (Fin 2)} (e : W ≅ W') (he : IsVertical e.hom)
    (hW : W.IsRexEdge) : W'.IsRexEdge where
  isRexFamily i := by
    obtain ⟨h, -⟩ := he i
    exact h ▸ hW.isRexFamily i
  exists_isCocart {i j} h {k l r} g x := by
    obtain ⟨x, rfl⟩ := obj_surjective e x
    obtain ⟨y, a, ha⟩ := hW.exists_isCocart h g x
    exact ⟨e.hom.obj y, e.hom.map a, IsCocart.map e ha⟩
  exists_preservesFiniteColimits {i j} h r := by
    obtain ⟨F, hF⟩ := hW.exists_preservesFiniteColimits h r
    have := isEquivalence_fib e j (r ≫ 𝟙 _)
    have := isEquivalence_fib e.symm i r
    have := comp_preservesFiniteColimits F.functor (e.hom.fib j (r ≫ 𝟙 _))
    exact ⟨F.ofIso e, comp_preservesFiniteColimits (e.symm.hom.fib i r) _⟩
  scal_comp {i j h r x y} a z := by
    obtain ⟨x, rfl⟩ := obj_surjective e x
    obtain ⟨y, rfl⟩ := obj_surjective e y
    obtain ⟨a, rfl⟩ := (map_bijective e).2 a
    rw [← he.map_scal, ← he.map_scal]
    exact (e.hom.map_comp _ _).symm.trans
      ((congrArg e.hom.map (hW.scal_comp a z)).trans (e.hom.map_comp a (W.scal y z)))

/-- In a composite of two edges objects move by cocartesian morphisms. -/
theorem exists_isCocart_of_faces {W : Displayed m (Fin 3)} (hW : W.HasPushes)
    (h₂ : (W.restrict (𝟙 m) (SimplexCategory.δ (2 : Fin 3)).toOrderHom).IsRexEdge)
    (h₀ : (W.restrict (𝟙 m) (SimplexCategory.δ (0 : Fin 3)).toOrderHom).IsRexEdge)
    {i j : Fin 3} (h : i ≤ j) {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (x : W.Ob i r) :
    ∃ (y : W.Ob j (r ≫ g)) (a : W.Hom h g x y), W.IsCocart a := by
  have key₂ (x : W.Ob 2 r) : ∃ (y : W.Ob 2 (r ≫ g)) (a : W.Hom (le_refl 2) g x y),
      W.IsCocart a := by
    obtain ⟨y, a, ha⟩ := h₀.exists_isCocart (le_refl 1) (r := r) g x
    refine ⟨y, a, fun {n} h' _ g' z => ?_⟩
    match n with
    | 2 => exact ha (n := 1) (le_refl 1) g' z
  have key₁ (x : W.Ob 1 r) : ∃ (y : W.Ob 1 (r ≫ g)) (a : W.Hom (le_refl 1) g x y),
      W.IsCocart a := by
    obtain ⟨y, a, ha⟩ := h₀.exists_isCocart (le_refl 0) (r := r) g x
    refine ⟨y, a, fun {n} h' _ g' z => ?_⟩
    match n with
    | 1 => exact ha (n := 0) (le_refl 0) g' z
    | 2 => exact ha (n := 1) (Fin.zero_le 1) g' z
  have key₀ (x : W.Ob 0 r) : ∃ (y : W.Ob 0 (r ≫ g)) (a : W.Hom (le_refl 0) g x y),
      W.IsCocart a := by
    obtain ⟨y, a, ha⟩ := h₂.exists_isCocart (le_refl 0) (r := r) g x
    obtain ⟨x', p, hp⟩ := hW (Fin.zero_le 1) x
    obtain ⟨y', b, hb⟩ := key₁ x'
    obtain ⟨y'', q, hq⟩ := hW (Fin.zero_le 1) y
    have hc : W.IsCocart (W.comp a q : W.Hom (Fin.zero_le 1) g x y'') :=
      IsCocart.of_isCocartAt (IsCocart.comp hp.isCocart hb) (IsCocartAt.comp (W := W)
        (fun g'' w => ha (n := 1) (Fin.zero_le 1) g'' w) fun g'' w => hq.isCocart le_rfl g'' w)
    refine ⟨y, a, fun {n} h' _ g' z => ?_⟩
    match n with
    | 0 => exact ha (n := 0) (le_refl 0) g' z
    | 1 => exact ha (n := 1) (Fin.zero_le 1) g' z
    | 2 =>
      refine (Function.Bijective.of_comp_iff _ (hq (l := 2) (Fin.le_last 1) g' z)).1 ?_
      exact (congrArg Function.Bijective (funext fun c => W.assoc a q c)).mp
        (hc (n := 2) (Fin.le_last 1) g' z)
  obtain ⟨x', p, hp⟩ := hW h x
  obtain ⟨y, a, ha⟩ : ∃ (y : W.Ob j (r ≫ g)) (a : W.Hom (le_refl j) g x' y), W.IsCocart a :=
    match j with
    | 0 => key₀ x'
    | 1 => key₁ x'
    | 2 => key₂ x'
  exact ⟨y, W.comp p a, IsCocart.comp hp.isCocart ha⟩

/-- The condition passes to composites. -/
theorem IsRexEdge.comp {W : Displayed m (Fin 3)} (hW : W.HasPushes)
    (h₂ : (W.restrict (𝟙 m) (SimplexCategory.δ (2 : Fin 3)).toOrderHom).IsRexEdge)
    (h₀ : (W.restrict (𝟙 m) (SimplexCategory.δ (0 : Fin 3)).toOrderHom).IsRexEdge) :
    (W.restrict (𝟙 m) (SimplexCategory.δ (1 : Fin 3)).toOrderHom).IsRexEdge where
  isRexFamily := Fin.forall_fin_two.2 ⟨h₂.isRexFamily 0, h₀.isRexFamily 1⟩
  exists_isCocart {i j} h {k l r} g x := by
    obtain ⟨y, a, ha⟩ := exists_isCocart_of_faces hW h₂ h₀
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone h) (r := r) g x
    exact ⟨y, a, fun {n} h' _ g' z =>
      ha ((SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone h') g' z⟩
  exists_preservesFiniteColimits {i j} h r := by
    match i, j with
    | 0, 0 => exact ⟨.refl _ _ r, inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
    | 1, 1 => exact ⟨.refl _ _ r, inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
    | 0, 1 =>
      obtain ⟨F, hF⟩ := h₂.exists_preservesFiniteColimits (Fin.zero_le 1) r
      obtain ⟨G, hG⟩ := h₀.exists_preservesFiniteColimits (Fin.zero_le 1) r
      let F' : W.PushFunctor (Fin.zero_le 1) r (𝟙 _) :=
        { functor := F.functor
          arrow := F.arrow
          isCocart := fun x => by
            obtain ⟨y, a, ha⟩ := hW (Fin.zero_le 1) x
            exact IsCocart.of_isCocartAt ha.isCocart
              fun g'' w => F.isCocart x (n := 1) le_rfl g'' w
          naturality := F.naturality }
      let G' : W.PushFunctor (Fin.le_last 1) r (𝟙 _) :=
        { functor := G.functor
          arrow := G.arrow
          isCocart := fun x {n} h' _ g' z => by
            match n with
            | 2 => exact G.isCocart x (n := 1) le_rfl g' z
          naturality := G.naturality }
      let H : W.PushFunctor (Fin.zero_le 2) r (𝟙 _) := F'.comp G'
      exact ⟨H.restrict (𝟙 m) (SimplexCategory.δ (1 : Fin 3)).toOrderHom (i := 0) (j := 1) (h := h)
        (r := r), @comp_preservesFiniteColimits _ _ _ _ _ _ F.functor G.functor hF hG⟩
  scal_comp {i j h r x y} a z := by
    match i, j with
    | 0, 0 => exact h₂.scal_comp (i := 0) (j := 0) (h := h) a z
    | 1, 1 => exact h₀.scal_comp (i := 1) (j := 1) (h := h) a z
    | 0, 1 =>
      obtain ⟨x', p, hp⟩ := hW (Fin.zero_le 1) x
      obtain ⟨b, rfl⟩ := (hp (Fin.le_last 1) (𝟙 _) y).2 a
      exact (W.assoc (W.scal x z) p b).symm.trans
        ((comp_congr (W := W) (h₂.scal_comp (i := 0) (j := 1) (h := Fin.zero_le 1) p z) b).trans
          ((W.assoc p (W.scal x' z) b).trans
            ((comp_congr_right p (h₀.scal_comp (i := 0) (j := 1) (h := Fin.zero_le 1) b z)).trans
              (W.assoc p b (W.scal y z)).symm)))

end Displayed

/-- The edges that come from families of right exact linear functors. -/
def rexEdge : EdgeCondition where
  prop W := W.IsRexEdge
  restrict f t h := h.restrict f t
  of_iso e he h := h.of_iso e he
  comp hW h₂ h₀ := .comp hW h₂ h₀

/-- A family of categories is a point of the strings of right exact functors. -/
theorem Displayed.IsRexFamily.prop {m : SegalGamma} {V : Displayed m (Fin 1)} (hV : V.IsRexFamily) :
    rexEdge.toCondition.prop V := by
  refine ⟨fun {i j} h k r x => ?_, fun t => ?_⟩
  · match i, j with
    | 0, 0 => exact ⟨x, V.id x, isPush_id x⟩
  · obtain rfl : t = OrderHom.const _ 0 := OrderHom.ext _ _ (Subsingleton.elim _ _)
    exact
      { isRexFamily := fun i => (congrArg (fun s => (V.restrict (𝟙 m) s).IsRexFamily)
          (Subsingleton.elim _ ((OrderHom.const (Fin 2) 0).comp (OrderHom.const (Fin 1) i)))).mp
            (hV.restrict (𝟙 m))
        exists_isCocart := fun {i j} h {k l r} g x => by
          obtain ⟨y, a, ha⟩ := hV.exists_isCocart (r := r) g x
          exact ⟨y, a, fun {n} _ _ g' z => ha (le_refl 0) g' z⟩
        exists_preservesFiniteColimits := fun {i j} h r =>
          ⟨(PushFunctor.refl V 0 r).restrict (𝟙 m) (OrderHom.const _ 0) (i := i) (j := j) (h := h)
            (r := r), inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
        scal_comp := fun a z => hV.scal_comp a z }

end FurtherProofs.CatC
