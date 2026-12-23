import Canon.ChainFactorization.ModuleEnvelope
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.ChainFactorization.SelfCentre

/-!
# Functors of a word of colours and an object, in a join-semilattice

Let `ι` be a functor from a category `W` to families of colours of left modules, such as the
inclusion of the words.  A functor of an object of `W` and an object of `T` with values in families
in a join-semilattice is determined by its values at the members and the indices, and these
increase.

## Main definitions and results

* `ChainFactorization.wordValue`, with `ChainFactorization.wordValue_edge`.
* `ChainFactorization.exists_homotopy_of_wordValue_le`: a functor with larger values receives a
  homotopy.
* `ChainFactorization.letterTensor`: the functor with given values at the two colours.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- The smash product of two pointed maps sends a pair of points to the pair of their images. -/
theorem smash_map_eq_some {m m' : ℕ} (α : Fin m → Option (Fin m')) {a b : FinPtd.{u}} (ψ : a ⟶ b)
    {i : Fin m} {x : Fin a.card} {i' : Fin m'} {x' : Fin b.card} :
    (FinPtd.smash.{u}.map ((α, ψ) : (FinPtd.of.{u} m, a) ⟶ (FinPtd.of.{u} m', b)) :
        Fin _ → Option (Fin _)) (finProdFinEquiv (i, x)) = some (finProdFinEquiv (i', x')) ↔
      α i = some i' ∧ ψ x = some x' := by
  have e : finProdFinEquiv.symm (finProdFinEquiv (i, x)) = (i, x) := Equiv.symm_apply_apply _ _
  change ((α (finProdFinEquiv.symm (finProdFinEquiv (i, x))).1).bind fun j =>
    (ψ (finProdFinEquiv.symm (finProdFinEquiv (i, x))).2).map fun y => finProdFinEquiv
        (j, y)) = _ ↔ _
  rw [e]
  constructor
  · intro h
    obtain ⟨j, hj, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h''⟩ := Option.map_eq_some_iff.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h'')
    exact ⟨hj, hy⟩
  · rintro ⟨h, h'⟩
    exact Option.bind_eq_some_iff.2 ⟨i', h, Option.map_eq_some_iff.2 ⟨x', h', rfl⟩⟩

/-! ### Colours -/

namespace ModuleFamily

/-- A member with the module colour in it. -/
def IsModuleAt (Y : ModuleFamily.{u}) (a : Fin Y.card) : Prop :=
  ∃ i ∈ Y.points.2, Y.index i = a

/-- A morphism sends a member with the module colour to such a member. -/
theorem IsModuleAt.map {Y Y' : ModuleFamily.{u}} (f : Y ⟶ Y') {a : Fin Y.card} {b : Fin Y'.card}
    (h : f.1.2 a = some b) (ha : Y.IsModuleAt a) : Y'.IsModuleAt b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 ((f.2 i).symm.trans h)
  exact ⟨j, f.1.1.mem_of_map_eq hi hj, rfl⟩

/-- A member with the module colour receives such a member. -/
theorem IsModuleAt.exists_preimage {Y Y' : ModuleFamily.{u}} (f : Y ⟶ Y') {b : Fin Y'.card}
    (hb : Y'.IsModuleAt b) : ∃ a, Y.IsModuleAt a ∧ f.1.2 a = some b := by
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq hj
  refine ⟨_, ⟨s, hs, rfl⟩, (f.2 s).trans (Option.map_eq_some_iff.2 ⟨j, ?_, rfl⟩)⟩
  exact (f.1.1.mem_fibre s j).1 (hl ▸ List.mem_append_right l List.mem_cons_self)

end ModuleFamily

/-! ### Values -/

variable {L : Type u} {W : Type u} [Category.{0} W] (ι : W ⥤ ModuleFamily.{u}) {T : SSet.{u}}
  {π : T ⟶ NFin.{u}}

/-- The smash product at a pair of a morphism of `W` and an edge over a pointed map. -/
theorem smashProj_app {w w' : W} (f : w ⟶ w') {l : T _⦋1⦌} {a b : FinPtd.{u}} {ψ : a ⟶ b}
    (hl : π.app (op ⦋1⦌) l = ComposableArrows.mk₁ ψ) :
    (smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π).app (op ⦋1⦌)
        ((ComposableArrows.mk₁ f : (nerve W) _⦋1⦌), l) =
      ComposableArrows.mk₁ (FinPtd.smash.{u}.map (((ι.map f).1.2, ψ) :
        (FinPtd.of.{u} (ι.obj w).card, a) ⟶ (FinPtd.of.{u} (ι.obj w').card, b))) := by
  change Functor.prod' (ComposableArrows.mk₁ f ⋙ ι ⋙ ModuleFamily.indexFunctor) (π.app (op ⦋1⦌) l) ⋙
    FinPtd.smash = _
  rw [hl]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

section Values

variable [SemilatticeSup L] [OrderBot L]

/-- The value of a functor at an object of `W` with a member and an object of `T` with an index. -/
def wordValue (G : nerve W ⊗ T ⟶ nerve (JoinFam L)) (w : W) (t : T _⦋0⦌) {m n : ℕ} (i : Fin m)
    (x : Fin n) : L :=
  JoinFam.memOr (JoinFam.vertexFam (G.app (op ⦋0⦌) (nerveEquiv.symm w, t))) ⊥
      (finProdFinEquiv (i, x))

variable {ι} {G G' : nerve W ⊗ T ⟶ nerve (JoinFam L)}
  (hG : G ≫ JoinFam.proj L = smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π)

include hG

/-- The values increase along an edge, and those of the target of a coCartesian edge are the joins
of those of the source. -/
theorem wordValue_edge {w w' : W} (f : w ⟶ w') {t t' : T _⦋0⦌} (l : Edge t t') {a b : FinPtd.{u}}
    {ψ : a ⟶ b} (hl : π.app (op ⦋1⦌) l.edge = ComposableArrows.mk₁ ψ) :
    (∀ i i' x x', (ι.map f).1.2 i = some i' → ψ x = some x' →
      wordValue G w t i x ≤ wordValue G w' t' i' x') ∧
    (IsCoCartesianEdge (JoinFam.proj L) (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f, l.edge)) →
      ∀ i' x' c, (∀ i x, (ι.map f).1.2 i = some i' → ψ x = some x' → wordValue G w t i x ≤ c) →
        wordValue G w' t' i' x' ≤ c) := by
  let e : (nerve W ⊗ T) _⦋1⦌ := (ComposableArrows.mk₁ f, l.edge)
  have h1 : (nerve W ⊗ T).δ 1 e = (nerveEquiv.symm w, t) :=
    Prod.ext (ComposableArrows.ext₀ rfl) l.src_eq
  have h0 : (nerve W ⊗ T).δ 0 e = (nerveEquiv.symm w', t') :=
    Prod.ext (ComposableArrows.ext₀ rfl) l.tgt_eq
  obtain ⟨hle, hc⟩ := JoinFam.memOr_edge G hG e _ (smashProj_app ι f hl)
  rw [h1, h0] at hle hc
  refine ⟨fun i i' x x' hi hx => hle _ _ ((smash_map_eq_some _ ψ).2 ⟨hi, hx⟩),
    fun h i' x' c hle' => hc h _ _ fun z hz => ?_⟩
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨hi, hx⟩ := (smash_map_eq_some _ ψ).1 hz
  exact hle' i x hi hx

/-- A functor with larger values receives a homotopy. -/
theorem exists_homotopy_of_wordValue_le
    (hG' : G' ≫ JoinFam.proj L = smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π)
    (h : ∀ (w : W) t (i : Fin (ι.obj w).card) (x : Fin (nerveEquiv (π.app (op ⦋0⦌) t)).card),
      wordValue G w t i x ≤ wordValue G' w t i x) :
    ∃ H : (nerve W ⊗ T) ⊗ Δ[1] ⟶ nerve (JoinFam L), (ι₀ ≫ H = G ∧ ι₁ ≫ H = G') ∧
      H ≫ JoinFam.proj L = fst _ _ ≫ smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π := by
  have e : ∀ K : nerve W ⊗ T ⟶ nerve (JoinFam L),
      (homVertexEquiv _ _).symm (homVertexEquiv _ _ K) = K := Equiv.symm_apply_apply _
  obtain ⟨E, h₀, h₁, hE⟩ := JoinFam.exists_edgeMap
    (π := smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π)
    (homVertexEquiv _ _ G) (homVertexEquiv _ _ G') (by rwa [e]) (by rwa [e]) ⊥ (fun a m hm => by
      obtain ⟨w, t⟩ := a
      obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
      unfold JoinFam.valueAt at hm ⊢
      rw [e] at hm ⊢
      rw [e]
      have hc : (JoinFam.vertexFam (G.app (op ⦋0⦌) (nerveEquiv.symm w, t))).card =
          (ι.obj w).card * (nerveEquiv (π.app (op ⦋0⦌) t)).card :=
        congrArg (fun φ : nerve W ⊗ T ⟶ NFin.{u} =>
          (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm w, t))).card) hG
      obtain ⟨⟨i, x⟩, hx⟩ := finProdFinEquiv.surjective
        (⟨m, hc ▸ hm⟩ : Fin ((ι.obj w).card * (nerveEquiv (π.app (op ⦋0⦌) t)).card))
      obtain rfl : _ = m := congrArg Fin.val hx
      exact h w t i x)
  have hp : uncurry E ≫ JoinFam.proj L =
      fst _ _ ≫ smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π := by
    rw [← uncurry_natural_right, hE, JoinFam.uncurry_const]
  refine ⟨uncurry E, ⟨JoinFam.hom_ext ?_ fun a => ?_, JoinFam.hom_ext ?_ fun a => ?_⟩, hp⟩
  · rw [Category.assoc, hp, hG]
    rfl
  · refine (symm_app_apply E a (InitialVertex.V 0)).symm.trans ?_
    rw [h₀, e]
  · rw [Category.assoc, hp, hG']
    rfl
  · refine (symm_app_apply E a (InitialVertex.V 1)).symm.trans ?_
    rw [h₁, e]

end Values

/-! ### A functor with given values at the two colours -/

/-- The pairs of an element of a preorder and one above it. -/
abbrev BelowPair (L : Type u) [Preorder L] : Type u := {x : L × L // x.1 ≤ x.2}

open Classical in
/-- A family of colours and a family of pairs: the upper members where the module colour is and the
lower ones elsewhere. -/
def letterTensor (L : Type u) [Preorder L] :
    ModuleFamily.{u} × JoinFam (BelowPair L) ⥤ JoinFam L where
  obj y := ⟨y.1.card * y.2.card, fun z =>
    if y.1.IsModuleAt (finProdFinEquiv.symm z).1 then (y.2.mem (finProdFinEquiv.symm z).2).1.2
    else (y.2.mem (finProdFinEquiv.symm z).2).1.1⟩
  map {y y'} f := ⟨FinPtd.smash.{u}.map
      ((f.1.1.2, f.2.1) : (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card) ⟶
        (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card)), fun z z' hz => by
    obtain ⟨b, hb, h₁⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h₁
    have hle := f.2.2 _ _ hc
    have e : finProdFinEquiv.symm (finProdFinEquiv (b, c)) = (b, c) := Equiv.symm_apply_apply _ _
    dsimp only
    rw [e]
    split_ifs with h₁ h₂ h₂
    · exact hle.2
    · exact absurd (h₁.map f.1 hb) h₂
    · exact hle.1.trans (y'.2.mem c).2
    · exact hle.1⟩
  map_id y := Subtype.ext
    (FinPtd.smash.{u}.map_id (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card))
  map_comp {y y' y''} f g := Subtype.ext (FinPtd.smash.{u}.map_comp
    ((f.1.1.2, f.2.1) : (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card) ⟶
      (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card))
    ((g.1.1.2, g.2.1) : (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card) ⟶
      (FinPtd.of.{u} y''.1.card, FinPtd.of.{u} y''.2.card)))

section Preorder

variable [Preorder L]

/-- The member of `letterTensor` at a member with the module colour. -/
theorem letterTensor_module (Y : ModuleFamily.{u}) (U : JoinFam (BelowPair L)) {a : Fin Y.card}
    (ha : Y.IsModuleAt a) (x : Fin U.card) :
    ((letterTensor L).obj (Y, U)).mem (finProdFinEquiv (a, x)) = (U.mem x).1.2 := by
  have e : finProdFinEquiv.symm (finProdFinEquiv (a, x)) = (a, x) := Equiv.symm_apply_apply _ _
  refine (if_pos ?_).trans (congrArg (fun k => (U.mem k.2).1.2) e)
  rwa [e]

/-- The member of `letterTensor` at any other member. -/
theorem letterTensor_algebra (Y : ModuleFamily.{u}) (U : JoinFam (BelowPair L)) {a : Fin Y.card}
    (ha : ¬ Y.IsModuleAt a) (x : Fin U.card) :
    ((letterTensor L).obj (Y, U)).mem (finProdFinEquiv (a, x)) = (U.mem x).1.1 := by
  have e : finProdFinEquiv.symm (finProdFinEquiv (a, x)) = (a, x) := Equiv.symm_apply_apply _ _
  refine (if_neg ?_).trans (congrArg (fun k => (U.mem k.2).1.1) e)
  rwa [e]

/-- The nerve of `letterTensor` on `W`. -/
def letterTensorMap (ι : W ⥤ ModuleFamily.{u}) (L : Type u) [Preorder L] :
    nerve W ⊗ nerve (JoinFam (BelowPair L)) ⟶ nerve (JoinFam L) where
  app _ := ↾fun y => Functor.prod' (y.1 ⋙ ι) y.2 ⋙ letterTensor L
  naturality _ _ _ := rfl

/-- The value of `letterTensorMap` at a pair of edges. -/
theorem letterTensorMap_app {w w' : W} (f : w ⟶ w') {U U' : JoinFam (BelowPair L)} (g : U ⟶ U') :
    (letterTensorMap ι L).app (op ⦋1⦌) ((ComposableArrows.mk₁ f : (nerve W) _⦋1⦌),
        (ComposableArrows.mk₁ g : (nerve (JoinFam (BelowPair L))) _⦋1⦌)) =
      ComposableArrows.mk₁ ((letterTensor L).map ((ι.map f, g) : (ι.obj w, U) ⟶ (ι.obj w', U'))) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- With no member lost `letterTensor` is coCartesian where the lower members are, and where the
upper members are if the module colour occurs. -/
theorem isCoCartesianEdge_letterTensor {Y Y' : ModuleFamily.{u}} (f : Y ⟶ Y')
    {U U' : JoinFam (BelowPair L)} (g : U ⟶ U')
    (hf : ∀ b, ∃ a, f.1.2 a = some b ∧ (Y'.IsModuleAt b ↔ Y.IsModuleAt a))
    (h₁ : ∀ y l, (∀ x, g.1 x = some y → (U.mem x).1.1 ≤ l) → (U'.mem y).1.1 ≤ l)
    (h₂ : (∃ b, Y'.IsModuleAt b) →
      ∀ y l, (∀ x, g.1 x = some y → (U.mem x).1.2 ≤ l) → (U'.mem y).1.2 ≤ l) :
    IsCoCartesianEdge (JoinFam.proj L)
      (ComposableArrows.mk₁ ((letterTensor L).map ((f, g) : (Y, U) ⟶ (Y', U')))) := by
  refine JoinFam.isCoCartesianEdge_of_le_sup _ fun z => ?_
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨a, ha, hab⟩ := hf b
  have hle : ∀ x, g.1 x = some y → ((letterTensor L).obj (Y, U)).mem (finProdFinEquiv (a, x)) ≤
      JoinFam.push ((letterTensor L).map ((f, g) : (Y, U) ⟶ (Y', U'))).1
        ((letterTensor L).obj (Y, U)).mem (finProdFinEquiv (b, y)) := fun x hx =>
    JoinFam.le_push _ _ ((smash_map_eq_some (a := FinPtd.of.{u} U.card) (b := FinPtd.of.{u} U'.card)
      f.1.2 g.1).2 ⟨ha, hx⟩)
  by_cases hb : Y'.IsModuleAt b
  · refine le_of_eq_of_le (letterTensor_module Y' U' hb y) (h₂ ⟨b, hb⟩ y _ fun x hx => ?_)
    exact le_of_eq_of_le (letterTensor_module Y U (hab.1 hb) x).symm (hle x hx)
  · refine le_of_eq_of_le (letterTensor_algebra Y' U' hb y) (h₁ y _ fun x hx => ?_)
    exact le_of_eq_of_le (letterTensor_algebra Y U (fun h => hb (hab.2 h)) x).symm (hle x hx)

/-- A coCartesian edge of families, in values. -/
theorem le_of_isCoCartesianEdge_mk₁ {U U' : JoinFam L} (g : U ⟶ U')
    (h : IsCoCartesianEdge (JoinFam.proj L) (ComposableArrows.mk₁ g)) (y : Fin U'.card) (l : L)
    (hl : ∀ x, g.1 x = some y → U.mem x ≤ l) : U'.mem y ≤ l :=
  (JoinFam.le_push_of_isCoCartesianEdge g h y).trans (JoinFam.push_le _ _ hl)

/-- The values of `letterTensor` at a family of pairs. -/
theorem wordValue_letterTensor (D : T ⟶ nerve (JoinFam (BelowPair L))) (w : W) (t : T _⦋0⦌)
    (i : Fin (ι.obj w).card) {n : ℕ} (hn : (JoinFam.vertexFam (D.app _ t)).card = n) (x : Fin n) :
    ((ι.obj w).IsModuleAt i → wordValue (nerve W ◁ D ≫ letterTensorMap ι L) w t i x =
      JoinFam.memOr (JoinFam.vertexFam
        ((D ≫ nerveMap (JoinFam.mapMonotone ⟨fun x => x.1.2, fun _ _ h => h.2⟩)).app _ t)) ⊥ x) ∧
    (¬ (ι.obj w).IsModuleAt i → wordValue (nerve W ◁ D ≫ letterTensorMap ι L) w t i x =
      JoinFam.memOr (JoinFam.vertexFam
        ((D ≫ nerveMap (JoinFam.mapMonotone ⟨fun x => x.1.1, fun _ _ h => h.1⟩)).app
            _ t)) ⊥ x) := by
  subst hn
  have h : wordValue (nerve W ◁ D ≫ letterTensorMap ι L) w t i x =
      ((letterTensor L).obj (ι.obj w, JoinFam.vertexFam (D.app _ t))).mem
          (finProdFinEquiv (i, x)) :=
    dif_pos (finProdFinEquiv (i, x)).2
  have hm : ∀ (φ : BelowPair L →o L) (U : JoinFam (BelowPair L)) (x : Fin U.card),
      φ (U.mem x) = JoinFam.memOr ((JoinFam.mapMonotone φ).obj U) ⊥ x := fun φ U x =>
    (show JoinFam.memOr ((JoinFam.mapMonotone φ).obj U) ⊥ x =
      ((JoinFam.mapMonotone φ).obj U).mem x from dif_pos x.2).symm
  exact ⟨fun hi => h.trans ((letterTensor_module _ _ hi x).trans (hm ⟨fun x => x.1.2, _⟩ _ x)),
    fun hi => h.trans ((letterTensor_algebra _ _ hi x).trans (hm ⟨fun x => x.1.1, _⟩ _ x))⟩

end ChainFactorization
