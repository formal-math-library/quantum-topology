import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Lifts

/-!
# Displayed functors are glued from their parts

Let the objects of a category displayed over a linear order move by cocartesian morphisms. A
morphism from a part below an element `p` to one above it is then a cocartesian morphism to `p`
followed by a morphism above `p`. So a displayed functor is the same as one below `p` and one above
`p` that agree over `p`. For strings these are the front part and the last edge.

## Main results

* `FurtherProofs.CatC.Displayed.hom_ext_of_restrict`: displayed functors on a string are known on
  the front part and the last edge.
* `FurtherProofs.CatC.Displayed.exists_hom_of_restrict`: displayed functors on both parts that are
  the identity on the vertices combine.
-/

open CategoryTheory HigherCat Simplicial
open Canon.SimplicialSpace (frontIncl backIncl)

namespace FurtherProofs.CatC

namespace Displayed

variable {m : SegalGamma}

section Cut

variable {P : Type} [LinearOrder P] (p : P)

/-- The part below an element. -/
abbrev below : Displayed m P ⥤ Displayed m (Set.Iic p) :=
  restrictFunctor (𝟙 m) (OrderHom.Subtype.val _)

/-- The part above an element. -/
abbrev above : Displayed m P ⥤ Displayed m (Set.Ici p) :=
  restrictFunctor (𝟙 m) (OrderHom.Subtype.val _)

variable {p}

/-- Displayed functors are known below and above an element. -/
theorem hom_ext_of_cut {W W' : Displayed m P} (hW : W.HasPushes) {F G : W ⟶ W'}
    (hf : (below p).map F = (below p).map G) (hb : (above p).map F = (above p).map G) : F = G := by
  have hobj : @F.obj = @G.obj := by
    funext i k r x
    obtain hi | hi := le_total i p
    · exact congrArg (fun H => H.obj (i := ⟨i, hi⟩) x) hf
    · exact congrArg (fun H => H.obj (i := ⟨i, hi⟩) x) hb
  obtain ⟨obj, map, hid, hcomp⟩ := F
  obtain ⟨obj', map', hid', hcomp'⟩ := G
  obtain rfl : @obj = @obj' := hobj
  have hf' {i j : P} (hj : j ≤ p) (h : i ≤ j) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
      {x : W.Ob i r} {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : map a = map' a :=
    eq_of_heq (Map.map_heq hf (i := ⟨i, h.trans hj⟩) (j := ⟨j, hj⟩) (h' := h) a)
  have hb' {i j : P} (hi : p ≤ i) (h : i ≤ j) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l}
      {x : W.Ob i r} {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : map a = map' a :=
    eq_of_heq (Map.map_heq hb (i := ⟨i, hi⟩) (j := ⟨j, hi.trans h⟩) (h' := h) a)
  congr 1
  funext i j h k l r g x y a
  obtain hj | hj := le_total j p
  · exact hf' hj h a
  obtain hi | hi := le_total p i
  · exact hb' hi h a
  obtain ⟨z, b, hb₀⟩ := hW hi x
  obtain ⟨c, rfl⟩ := (hb₀ hj g y).2 a
  exact (hcomp b c).trans
    ((congrArg₂ _ (hf' le_rfl hi b) (hb' le_rfl hj c)).trans (hcomp' b c).symm)

/-- Displayed functors below and above an element that agree over it combine. -/
theorem exists_hom_of_cut {W W' : Displayed m P} (hW : W.HasPushes)
    {u : (below p).obj W ⟶ (below p).obj W'} {v : (above p).obj W ⟶ (above p).obj W'}
    (huv : (vertex ⟨p, le_rfl⟩).map u = (vertex ⟨p, le_rfl⟩).map v) :
    ∃ F : W ⟶ W', (below p).map F = u ∧ (above p).map F = v := by
  have hobj (i : P) : ∃ ε : ∀ {k : SegalGamma} {r : m ⟶ k}, W.Ob i r → W'.Ob i r,
      (∀ (hi : i ≤ p) {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r), u.obj (i := ⟨i, hi⟩) x = ε x) ∧
      ∀ (hi : p ≤ i) {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r),
        v.obj (i := ⟨i, hi⟩) x = ε x := by
    obtain hi | hi := lt_or_ge i p
    · exact ⟨u.obj (i := ⟨i, hi.le⟩), fun _ _ _ _ => rfl, fun hi' => absurd hi hi'.not_gt⟩
    · refine ⟨v.obj (i := ⟨i, hi⟩), fun hi' => ?_, fun _ _ _ _ => rfl⟩
      obtain rfl := hi.antisymm hi'
      exact fun x => congrArg (fun H => H.obj (i := 0) x) huv
  choose ε hu hv using hobj
  obtain ⟨uobj, umap, uid, ucomp⟩ := u
  obtain ⟨vobj, vmap, vid, vcomp⟩ := v
  obtain rfl : @uobj = fun {i : Set.Iic p} {_ _} x => ε i.1 x := by
    funext i k r x
    exact hu i.1 i.2 x
  obtain rfl : @vobj = fun {i : Set.Ici p} {_ _} x => ε i.1 x := by
    funext i k r x
    exact hv i.1 i.2 x
  let U {i j : P} {h : i ≤ j} (hj : j ≤ p) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
      {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : W'.Hom h g (ε i x) (ε j y) :=
    umap (i := ⟨i, h.trans hj⟩) (j := ⟨j, hj⟩) (h := h) a
  let V {i j : P} {h : i ≤ j} (hi : p ≤ i) {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
      {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : W'.Hom h g (ε i x) (ε j y) :=
    vmap (i := ⟨i, hi⟩) (j := ⟨j, hi.trans h⟩) (h := h) a
  have hUc {i j l : P} {h : i ≤ j} {h' : j ≤ l} (hl : l ≤ p) {k k' k'' : SegalGamma} {r : m ⟶ k}
      {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
      (a : W.Hom h g x y) (b : W.Hom h' (r := r ≫ g) g' y z) :
      U hl (W.comp a b) = W'.comp (U (h'.trans hl) a) (U (r := r ≫ g) hl b) :=
    ucomp (i := ⟨i, h.trans (h'.trans hl)⟩) (j := ⟨j, h'.trans hl⟩) (l := ⟨l, hl⟩) (h := h)
      (h' := h') a b
  have hVc {i j l : P} {h : i ≤ j} {h' : j ≤ l} (hi : p ≤ i) {k k' k'' : SegalGamma} {r : m ⟶ k}
      {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
      (a : W.Hom h g x y) (b : W.Hom h' (r := r ≫ g) g' y z) :
      V hi (W.comp a b) = W'.comp (V hi a) (V (r := r ≫ g) (hi.trans h) b) :=
    vcomp (i := ⟨i, hi⟩) (j := ⟨j, hi.trans h⟩) (l := ⟨l, hi.trans (h.trans h')⟩) (h := h)
      (h' := h') a b
  have hUV {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob p r} {y : W.Ob p (r ≫ g)}
      (a : W.Hom le_rfl g x y) : U le_rfl a = V le_rfl a :=
    eq_of_heq (Map.map_heq huv (i := 0) (j := 0) (h' := le_rfl) a)
  choose Y c hc using
    fun (i : P) (hi : i ≤ p) (k : SegalGamma) (r : m ⟶ k) (x : W.Ob i r) => hW hi x
  have key {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
      {y : W.Ob j (r ≫ g)} (a : W.Hom h g x y) : ∃ b : W'.Hom h g (ε i x) (ε j y),
      (∀ hj : j ≤ p, U hj a = b) ∧ (∀ hi : p ≤ i, V hi a = b) ∧
      ∀ (hi : i ≤ p) (hj : p ≤ j) (d : W.Hom hj g (Y i hi k r x) y), W.comp (c i hi k r x) d = a →
        W'.comp (U le_rfl (c i hi k r x)) (V le_rfl d) = b := by
    by_cases hj : j ≤ p
    · refine ⟨U hj a, fun _ => rfl, fun hi => ?_, fun hi hj' d hd => ?_⟩
      · obtain rfl := hj.antisymm (hi.trans h)
        obtain rfl := h.antisymm hi
        exact (hUV a).symm
      · obtain rfl := hj.antisymm hj'
        subst hd
        exact (congrArg _ (hUV d).symm).trans (hUc _ _ _).symm
    by_cases hi : p ≤ i
    · refine ⟨V hi a, fun h => absurd h hj, fun _ => rfl, fun hi' hj' d hd => ?_⟩
      obtain rfl := hi.antisymm hi'
      subst hd
      exact (congrArg (W'.comp · _) (hUV _)).trans (hVc _ _ _).symm
    have hi' := le_of_not_ge hi
    obtain ⟨d, rfl⟩ := (hc i hi' k r x (le_of_not_ge hj) g y).2 a
    exact ⟨W'.comp (U le_rfl (c i hi' k r x)) (V le_rfl d), fun h => absurd h hj,
      fun h => absurd h hi, fun _ hj' d' hd' => congrArg (fun d => W'.comp _ (V le_rfl d))
        ((hc i hi' k r x hj' g y).1 hd')⟩
  choose Φ hU hV hΦ using @key
  have hcross {i j : P} {hi : i ≤ p} {hj : p ≤ j} {k k' l : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'}
      {g' : k' ⟶ l} {x : W.Ob i r} {y : W.Ob p (r ≫ g)} {z : W.Ob j (r ≫ g ≫ g')}
      (a : W.Hom hi g x y) (b : W.Hom hj (r := r ≫ g) g' y z) :
      Φ (W.comp a b) = W'.comp (U le_rfl a) (V (r := r ≫ g) le_rfl b) := by
    obtain ⟨d, rfl⟩ := (hc i hi k r x le_rfl g y).2 a
    have h₁ : W'.comp (U le_rfl (c i hi k r x)) (V le_rfl (W.comp d b)) = Φ _ :=
      hΦ _ hi hj (W.comp d b) (W.assoc _ _ _).symm
    have h₂ : V le_rfl (W.comp d b) = W'.comp (U le_rfl d) (V (r := r ≫ g) le_rfl b) :=
      (hVc le_rfl d b).trans (congrArg (W'.comp · _) (hUV d).symm)
    have h₃ : U le_rfl (W.comp (c i hi k r x) d) = W'.comp (U le_rfl (c i hi k r x)) (U le_rfl d) :=
      hUc (g := 𝟙 k) (g' := g) le_rfl (c i hi k r x) d
    exact h₁.symm.trans ((congrArg _ h₂).trans
      ((W'.assoc _ _ _).symm.trans (congrArg (W'.comp · _) h₃.symm)))
  refine ⟨⟨fun {i _ _} x => ε i x, fun a => Φ a, fun {i k r} x => ?_,
    fun {i j l h h' k k' k'' r g g' x y z} a b => ?_⟩, ?_, ?_⟩
  · obtain hi | hi := le_total i p
    · exact (hU _ hi).symm.trans (uid (i := ⟨i, hi⟩) x)
    · exact (hV _ hi).symm.trans (vid (i := ⟨i, hi⟩) x)
  · obtain hl | hl := le_total l p
    · exact (hU _ hl).symm.trans ((hUc hl a b).trans (congrArg₂ _ (hU _ _) (hU _ _)))
    obtain hi | hi := le_total p i
    · exact (hV _ hi).symm.trans ((hVc hi a b).trans (congrArg₂ _ (hV _ _) (hV _ _)))
    obtain hj | hj := le_total j p
    · obtain ⟨b, rfl⟩ := (hc j hj _ _ y hl _ z).2 b
      have h₁ := hcross (hi := hi) (hj := hl) (W.comp a (c j hj _ _ y)) b
      have h₂ := hcross (hi := hj) (hj := hl) (c j hj _ _ y) b
      have h₃ := hUc le_rfl a (c j hj _ _ y)
      exact (congrArg Φ (W.assoc a (c j hj _ _ y) b)).symm.trans (h₁.trans
        ((congrArg (W'.comp · _) h₃).trans
          ((W'.assoc _ _ _).trans (congrArg₂ _ (hU a hj) h₂.symm))))
    · obtain ⟨a, rfl⟩ := (hc i hi _ _ x hj _ y).2 a
      have h₁ := hcross (hi := hi) (hj := hl) (c i hi _ _ x) (W.comp (r := r) (g := g) a b)
      have h₂ := hcross (hi := hi) (hj := hj) (c i hi _ _ x) a
      have h₃ := hVc le_rfl a b
      exact (congrArg Φ (W.assoc (c i hi _ _ x) a b)).trans (h₁.trans ((congrArg _ h₃).trans
        ((W'.assoc _ _ _).symm.trans (congrArg₂ _ h₂.symm (hV b hj)))))
  · refine Map.ext rfl (heq_of_eq ?_)
    funext i j h k l r g x y a
    exact (hU a j.2).symm
  · refine Map.ext rfl (heq_of_eq ?_)
    funext i j h k l r g x y a
    exact (hV a i.2).symm

end Cut

/-- Restriction along an isomorphism of preorders is an equivalence. -/
theorem isEquivalence_restrictFunctor {P Q : Type} [Preorder P] [Preorder Q] {t : Q →o P}
    {t' : P →o Q} (h : t.comp t' = OrderHom.id) (h' : t'.comp t = OrderHom.id) :
    (restrictFunctor (𝟙 m) t).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (restrictFunctor (𝟙 m) t) (restrictFunctor (𝟙 m) t')
    (eqToIso (congrArg (restrictFunctor (𝟙 m)) h).symm)
    (eqToIso (congrArg (restrictFunctor (𝟙 m)) h'))).isEquivalence_functor

variable {n : ℕ}

/-- The front part of a string. -/
abbrev front : Displayed m (Fin (n + 1 + 1)) ⥤ Displayed m (Fin (n + 1)) :=
  restrictFunctor (𝟙 m) (frontIncl n 1).toOrderHom

/-- The last edge of a string. -/
abbrev lastEdge : Displayed m (Fin (n + 1 + 1)) ⥤ Displayed m (Fin (1 + 1)) :=
  restrictFunctor (𝟙 m) (backIncl n 1).toOrderHom

/-- The vertices of the front part. -/
def frontVertices (n : ℕ) : Fin (n + 1) →o Set.Iic (Fin.castSucc (Fin.last n)) where
  toFun i := ⟨(frontIncl n 1).toOrderHom i, Fin.le_last i⟩
  monotone' _ _ h := h

/-- The vertices of the last edge. -/
def lastVertices (n : ℕ) : Fin (1 + 1) →o Set.Ici (Fin.castSucc (Fin.last n)) where
  toFun i := ⟨(backIncl n 1).toOrderHom i, Nat.le_add_right n i⟩
  monotone' _ _ h := Nat.add_le_add_left h n

instance : (restrictFunctor (𝟙 m) (frontVertices n)).IsEquivalence :=
  isEquivalence_restrictFunctor (t' := ⟨fun i => ⟨i.1.1, Nat.lt_succ_of_le i.2⟩, fun _ _ h => h⟩)
    rfl rfl

instance : (restrictFunctor (𝟙 m) (lastVertices n)).IsEquivalence :=
  isEquivalence_restrictFunctor
    (t' := ⟨fun i => ⟨i.1.1 - n, by omega⟩, fun _ _ h => Nat.sub_le_sub_right h n⟩)
    (OrderHom.ext _ _ (funext fun i => Subtype.ext (Fin.ext (Nat.add_sub_cancel' i.2))))
    (OrderHom.ext _ _ (funext fun i => Fin.ext (Nat.add_sub_cancel_left n i)))

/-- Displayed functors are known on the front part and the last edge. -/
theorem hom_ext_of_restrict {W W' : Displayed m (Fin (n + 1 + 1))} (hW : W.HasPushes)
    {F G : W ⟶ W'} (hf : front.map F = front.map G) (hb : lastEdge.map F = lastEdge.map G) :
    F = G :=
  hom_ext_of_cut hW ((restrictFunctor (𝟙 m) (frontVertices n)).map_injective hf)
    ((restrictFunctor (𝟙 m) (lastVertices n)).map_injective hb)

/-- Displayed functors on the front part and the last edge that are the identity on the
vertices combine. -/
theorem exists_hom_of_restrict {W W' : Displayed m (Fin (n + 1 + 1))} (hW : W.HasPushes)
    {u : front.obj W ⟶ front.obj W'} {v : lastEdge.obj W ⟶ lastEdge.obj W'} (hu : IsVertical u)
    (hv : IsVertical v) :
    ∃ F : W ⟶ W', IsVertical F ∧ front.map F = u ∧ lastEdge.map F = v := by
  obtain ⟨u, rfl⟩ := (restrictFunctor (𝟙 m) (frontVertices n)).map_surjective
    (X := (below (Fin.castSucc (Fin.last n))).obj W)
    (Y := (below (Fin.castSucc (Fin.last n))).obj W') u
  obtain ⟨v, rfl⟩ := (restrictFunctor (𝟙 m) (lastVertices n)).map_surjective
    (X := (above (Fin.castSucc (Fin.last n))).obj W)
    (Y := (above (Fin.castSucc (Fin.last n))).obj W') v
  obtain ⟨e, he⟩ := hu (Fin.last n)
  obtain ⟨e', he'⟩ := hv 0
  obtain ⟨F, rfl, rfl⟩ := exists_hom_of_cut hW (u := u) (v := v) (he.trans he'.symm)
  refine ⟨F, fun i => ?_, rfl, rfl⟩
  obtain hi | hi := Nat.lt_or_ge i (n + 1)
  · exact hu ⟨i, hi⟩
  · obtain rfl : i = (backIncl n 1).toOrderHom 1 :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.2) hi)
    exact hv 1

end Displayed

end FurtherProofs.CatC
