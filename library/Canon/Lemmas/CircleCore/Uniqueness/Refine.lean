/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.CircleCore.Arrows
import Canon.Lemmas.CircleCore.Comparisons
import Canon.Lemmas.CircleCore.Fillings.TwoHomMap

/-!
# The circle under a change of the target

Let `g` be a strict theory and `p` a strict functor out of its target. States for `g` give states
for `g` followed by `p`, compatibly with surfaces, so products of the latter give products of the
former. If `p` is an equivalence, then a braided category that is the value of the composite at the
bounding circle is the value of `g` as well.

## Main results

* `AdditionalLemmas.CircleCore.pullProducts`
* `AdditionalLemmas.CircleCore.exists_comparisons_of_comp`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Fillings

variable {n : ℕ} {A Q R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (g : A ⟶ Q) (p : Q ⟶ R)

/-- Structure maps of grids commute with strict functors. -/
theorem gridsHom_naturality {i j} (φ : i ⟶ j) {k l} (T : (((grids Q).obj i).obj k).obj l) :
    (((grids R).map φ).app k).app l ((((gridsHom p).app i).app k).app l T) =
      (((gridsHom p).app j).app k).app l ((((grids Q).map φ).app k).app l T) :=
  congrArg (fun q => (q.app k).app l T) ((gridsHom p).naturality φ).symm

/-- The fillings of a value of `g`, as fillings of the value of `g ≫ p`. -/
abbrev fillPush {m : SegalGamma} {a : ℕ} (z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) :
    Fill g z ⟶ Fill (g ≫ p) z :=
  fillingsMap p rfl

end Fillings

variable {Q R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {g : PBordFrGamma 3 3 ⟶ Q} (p : Q ⟶ R)

section States

/-- Bordisms with states, under a strict functor. -/
def pushFilled {m a k : ℕ} (u : Filled g m a k) : Filled (g ≫ p) m a k :=
  ⟨u.bordism, u.cell.map (fillPush (n := 1) g p _)⟩

theorem pushFilled_face {m a k : ℕ} (u : Filled g m (a + 1) k) (i : Fin (a + 2)) :
    pushFilled p (u.face i) = (pushFilled p u).face i :=
  congrArg (Sigma.mk _) (Subtype.ext (gridsHom_naturality (n := 1) p _ _).symm)

theorem pushFilled_fold {m m' a k : ℕ} (u : Filled g m a k) (γ : Fin m → Fin (m' + 1)) :
    pushFilled p (u.fold γ) = (pushFilled p u).fold γ :=
  congrArg (Sigma.mk _) (Subtype.ext (gridsHom_naturality (n := 1) p _ _).symm)

theorem pushFilled_vertex {m a k : ℕ} (u : Filled g m a k) (i : Fin (k + 1)) :
    (pushFilled p u).vertex i = pushFilled p (u.vertex i) :=
  congrArg (Sigma.mk _) (u.cell.vertex_map (fillPush (n := 1) g p _) i)

/-- A continuation of states, under a strict functor. -/
def pushContinuation {k : ℕ} {r : Chain (Fill g circle) k} (c : Continuation g r) :
    Continuation (g ≫ p) (r.map (fillPush (n := 1) g p circle)) :=
  ⟨c.surface, c.cell.map (fillPush (n := 1) g p _), (gridsHom_naturality (n := 1) p _ _).trans
    (congrArg ((((gridsHom (n := 1) p).app _).app _).app _) c.2.2)⟩

theorem isPair_push {k : ℕ} {r₁ r₂ r : Chain (Fill g circle) k} {v : Filled g 2 0 k}
    {c₁ : Continuation g r₁} {c₂ : Continuation g r₂} {c : Continuation g r}
    (h : IsPair v c₁ c₂ c) : IsPair (pushFilled p v) (pushContinuation p c₁)
      (pushContinuation p c₂) (pushContinuation p c) := by
  have key {r : Chain (Fill g circle) k} {c : Continuation g r} {γ : Fin 2 → Fin 2}
      (h : c.chain.face 1 = v.fold γ) :
      (pushContinuation p c).chain.face 1 = (pushFilled p v).fold γ :=
    (pushFilled_face p c.chain 1).symm.trans ((congrArg _ h).trans (pushFilled_fold p v γ))
  exact ⟨key h.first, key h.second, key h.union, h.order⟩

theorem isRaised_push {U : Filled g 1 1 0} {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
    (h : IsRaised U c c') :
    IsRaised (pushFilled p U) (pushContinuation p c) (pushContinuation p c') := by
  obtain ⟨K, hU, h₁, h₀⟩ := h
  exact ⟨pushFilled p K, (pushFilled_face p K 2).symm.trans (congrArg _ hU),
    (pushFilled_face p K 1).symm.trans (congrArg _ h₁),
    (pushFilled_face p K 0).symm.trans (congrArg _ h₀)⟩

theorem isIsotopic_push {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
    (h : IsIsotopic c c') : IsIsotopic (pushContinuation p c) (pushContinuation p c') := by
  obtain ⟨P, t, h₀, h₁, ht, hi⟩ := h
  exact ⟨P, t.map (((gridsHom (n := 1) p).app _).app _), h₀, h₁,
    (gridsHom_naturality (n := 1) p _ _).trans (congrArg _ ht), fun i =>
      ⟨Set.mem_of_eq_of_mem (gridsHom_naturality (n := 1) p _ _)
        (SSet.degenerate_le_preimage _ 1 (hi i).1),
      Set.mem_of_eq_of_mem (gridsHom_naturality (n := 1) p _ _)
        (unitCells_le_gridsHom (n := 1) p _ _ _ (hi i).2)⟩⟩

end States

variable {B : Type*} [Category* B] [MonoidalCategory B]

/-- A natural product stays so when objects get other names. -/
theorem natural_of_eq {S : Type*} [Category* S] (V : S ⥤ B)
    {x₁ x₂ x y₁ y₂ y x₁' x₂' x' y₁' y₂' y' : S} (a₁ : x₁ = x₁') (a₂ : x₂ = x₂') (a : x = x')
    (b₁ : y₁ = y₁') (b₂ : y₂ = y₂') (b : y = y') {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {f : x ⟶ y}
    {f₁' : x₁' ⟶ y₁'} {f₂' : x₂' ⟶ y₂'} {f' : x' ⟶ y'}
    (h₁ : f₁ = eqToHom a₁ ≫ f₁' ≫ eqToHom b₁.symm) (h₂ : f₂ = eqToHom a₂ ≫ f₂' ≫ eqToHom b₂.symm)
    (h : f = eqToHom a ≫ f' ≫ eqToHom b.symm) {s : V.obj x₁ ⊗ V.obj x₂ ⟶ V.obj x}
    {t : V.obj y₁ ⊗ V.obj y₂ ⟶ V.obj y} {s' : V.obj x₁' ⊗ V.obj x₂' ⟶ V.obj x'}
    {t' : V.obj y₁' ⊗ V.obj y₂' ⟶ V.obj y'}
    (hs : (V.map (eqToHom a₁) ⊗ₘ V.map (eqToHom a₂)) ≫ s' = s ≫ V.map (eqToHom a))
    (ht : (V.map (eqToHom b₁) ⊗ₘ V.map (eqToHom b₂)) ≫ t' = t ≫ V.map (eqToHom b))
    (e : (V.map f₁ ⊗ₘ V.map f₂) ≫ t = s ≫ V.map f) :
    (V.map f₁' ⊗ₘ V.map f₂') ≫ t' = s' ≫ V.map f' := by
  subst a₁ a₂ a b₁ b₂ b h₁ h₂ h
  simp_all

variable [BraidedCategory B]

/-- Equal states have the same product. -/
theorem product_eq {f : PBordFrGamma 3 3 ⟶ R} {V : hoCat (Fill f circle) ⥤ B}
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) {v v' : Filled f 2 0 0}
    (hv : v = v') {r₁ r₂ r r₁' r₂' r' : Chain (Fill f circle) 0} (e₁ : r₁ = r₁') (e₂ : r₂ = r₂')
    (e : r = r') {Z₁ Z₂ Z : SurfaceFamily 0} {T₁ T₁' : Chain (Fill f Z₁.bordism) 0}
    {T₂ T₂' : Chain (Fill f Z₂.bordism) 0} {T T' : Chain (Fill f Z.bordism) 0} (i₁ : T₁ = T₁')
    (i₂ : T₂ = T₂') (i : T = T') {k₁ k₂ k k₁' k₂' k'}
    (h : IsPair (r₁ := r₁) (r₂ := r₂) (r := r) v ⟨Z₁, T₁, k₁⟩ ⟨Z₂, T₂, k₂⟩ ⟨Z, T, k⟩)
    (h' : IsPair (r₁ := r₁') (r₂ := r₂') (r := r') v' ⟨Z₁, T₁', k₁'⟩ ⟨Z₂, T₂', k₂'⟩ ⟨Z, T', k'⟩) :
    (V.map (eqToHom (congrArg hoCat.mk e₁)) ⊗ₘ V.map (eqToHom (congrArg hoCat.mk e₂))) ≫
      (P.product h').hom = (P.product h).hom ≫ V.map (eqToHom (congrArg hoCat.mk e)) := by
  subst hv e₁ e₂ e i₁ i₂ i
  simp

/-- Products of states for `g ≫ p` are products of states for `g`. -/
def pullProducts {V : hoCat (Fill (g ≫ p) circle) ⥤ B}
    (P : Products (g ≫ p) (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) :
    Products g (fun r => (hoCat.map (fillPush (n := 1) g p circle) ⋙ V).obj (hoCat.mk r))
      fun r => (hoCat.map (fillPush (n := 1) g p circle) ⋙ V).map r.hom where
  product h := P.product (isPair_push p h)
  natural {v r₁ r₂ r c₁ c₂ c} h := by
    have hr (r : Chain (Fill g circle) 1) (i : Fin 2) :=
      r.vertex_map (fillPush (n := 1) g p circle) i
    have hc {r : Chain (Fill g circle) 1} (c : Continuation g r) (i : Fin 2) :=
      c.cell.vertex_map (fillPush (n := 1) g p _) i
    have k (i : Fin 2) := product_eq P (pushFilled_vertex p v i) (hr r₁ i) (hr r₂ i) (hr r i)
      (hc c₁ i) (hc c₂ i) (hc c i) ((isPair_push p h).vertex i) (isPair_push p (h.vertex i))
    exact natural_of_eq V _ _ _ _ _ _ (chain_hom_map _ r₁) (chain_hom_map _ r₂) (chain_hom_map _ r)
      (k 0) (k 1) (P.natural (isPair_push p h))
  isotopy h h' i₁ i₂ i := P.isotopy _ _ (isIsotopic_push p i₁) (isIsotopic_push p i₂)
    (isIsotopic_push p i)
  raise {U r₁ r₂ r c₁ c₁' c₂ c₂' c c'} h h' i₁ i₂ i := by
    have l (γ) {r : Chain (Fill g circle) 0} {c c' : Continuation g r}
        (h : IsRaised (U.fold γ) c c') := pushFilled_fold p U γ ▸ isRaised_push p h
    have k := isPair_push p h
    have k' := isPair_push p h'
    change P.product k = P.product k'
    revert k k'
    rw [pushFilled_face, pushFilled_face]
    exact fun k k' => P.raise k k' (l _ i₁) (l _ i₂) (l _ i)
  assoc {v r₁ r₂ r₃ r₁₂ r₂₃ r c₁ c₂ c₃ c₁₂ c₂₃ c} h₁₂ h₂₃ h h' a₁ a₂ a₃ a₄ := by
    have k₁₂ := isPair_push p h₁₂
    have k₂₃ := isPair_push p h₂₃
    have k := isPair_push p h
    have k' := isPair_push p h'
    change (P.product k₁₂).hom ▷ _ ≫ (P.product k).hom =
          (α_ _ _ _).hom ≫ _ ◁ (P.product k₂₃).hom ≫ (P.product k').hom
    revert k₁₂ k₂₃ k k'
    simp only [pushFilled_fold]
    exact fun k₁₂ k₂₃ k k' => P.assoc k₁₂ k₂₃ k k' a₁ a₂ a₃ a₄
  braiding {v r₁ r₂ r c₁ c₂ c} h h' a b := by
    have k' := isPair_push p h'
    change (P.product (isPair_push p h)).hom = (β_ _ _).hom ≫ (P.product k').hom
    revert k'
    rw [pushFilled_fold]
    exact fun k' => P.braiding (isPair_push p h) k' a b
  disc {_ c} hc hc' := by
    have hc'' : ((pushContinuation p c).chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ := by
      have e : (pushContinuation p c).chain.face 1 = pushFilled p (c.chain.face 1) :=
        (pushFilled_face p c.chain 1).symm
      rw [e]
      exact unitCells_le_gridsHom (n := 1) p _ _ _ hc'
    exact P.disc (c := pushContinuation p c) hc hc''

/-- Comparisons for `g` from states of `g` that are read as 2-morphisms in the target of `p`. -/
@[simps]
def comparisonsOfImage {u : (Q.obj (1 : ℕ)).Obj} {a b : ((Q.obj (1 : ℕ)).homSpace u u).Obj}
    (s : Fill g circle ⟶ ((Q.obj (1 : ℕ)).homSpace u u).homSpace a b)
    (hs : ∀ k, ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _))
    [(hoCat.map (twoHomImage (p.app (1 : ℕ)) a b)).IsEquivalence]
    (F : hoCat (((R.obj (1 : ℕ)).homSpace _ _).homSpace _ _) ⥤ B) [F.IsEquivalence]
    (P : Products g
      (fun r => (hoCat.map (s ≫ twoHomImage (p.app (1 : ℕ)) a b) ⋙ F).obj (hoCat.mk r))
      fun r => (hoCat.map (s ≫ twoHomImage (p.app (1 : ℕ)) a b) ⋙ F).map r.hom) :
    Comparisons g B where
  unit := u
  source := a
  target := b
  state := s
  state_app := hs
  functor := hoCat.map (twoHomImage (p.app (1 : ℕ)) a b) ⋙ F
  isEquivalence := inferInstance
  products := P.ofIso (eqToIso (by rw [hoCat.map_comp, Functor.assoc]))

/-- **A change of the target keeps the braided category of states**: if `B` is the value of `g ≫ p`
at the bounding circle, then it is the value of `g`. The functor on 2-morphisms is the restriction
of one with any given property of the functor of `c`. -/
theorem exists_comparisons_of_comp
    (hQ : ∀ K L, Nonempty (Unique (((Q.obj (0 : ℕ)).obj K).obj L)))
    (hp : ∀ {x y : (Q.obj (1 : ℕ)).Obj} (f f' : ((Q.obj (1 : ℕ)).homSpace x y).Obj),
      (hoCat.map (twoHomImage (p.app (1 : ℕ)) f f')).IsEquivalence)
    (T : (Fill g circle).Obj) (c : Comparisons (g ≫ p) B)
    {P : ∀ {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) → Prop} (hP : P c.functor) :
    ∃ (c' : Comparisons g B) (F : hoCat (((R.obj (1 : ℕ)).homSpace _ _).homSpace _ _) ⥤ B),
      P F ∧ c'.functor = hoCat.map (twoHomImage (p.app (1 : ℕ)) c'.source c'.target) ⋙ F := by
  have hQ' K L : Subsingleton (((Q.obj (0 : ℕ)).obj K).obj L) := (hQ K L).some.instSubsingleton
  have := c.isEquivalence
  have hs := exists_isStrict_fillToTwoHom (f := g) hQ' (hQ _ _).some.default
    (bordLoop boundingCircle hasEmptyEnds_boundingCircle)
  refine strict_induction (n := 1) (X := R.obj (1 : ℕ)) (W := Fill g circle) T
    (fun k => (fillPush (n := 1) g p circle).app k ≫ SSet.Subcomplex.ι _)
    (motive := fun {u v a b} t => ∀ (F : hoCat (((R.obj (1 : ℕ)).homSpace u v).homSpace a b) ⥤ B)
      [F.IsEquivalence] (_ : P F) (_ : Products g (fun r => (hoCat.map t ⋙ F).obj (hoCat.mk r))
        fun r => (hoCat.map t ⋙ F).map r.hom),
      ∃ (c' : Comparisons g B) (F : hoCat (((R.obj (1 : ℕ)).homSpace _ _).homSpace _ _) ⥤ B),
        P F ∧ c'.functor = hoCat.map (twoHomImage (p.app (1 : ℕ)) c'.source c'.target) ⋙ F)
    (s := fillPush (n := 1) g p circle ≫ c.state)
    (s' := Fill.toTwoHom (f := g) hQ' (hQ _ _).some.default
      (bordLoop boundingCircle hasEmptyEnds_boundingCircle) ≫ twoHomImage (p.app (1 : ℕ)) _ _)
    (fun k => ?_) (fun k => ?_) (fun F _ hF P => ?_) c.functor hP
    ((pullProducts p c.products).ofIso (eqToIso (by rw [hoCat.map_comp, Functor.assoc])))
  · obtain ⟨a, h, h'⟩ := c.state_app k
    exact ⟨_, h.precomp _, h'.precomp _⟩
  · obtain ⟨a, h, h'⟩ := hs k
    exact ⟨_, h.map (homSpaceMap (p.app (1 : ℕ)) _ _), h'.map (p.app (1 : ℕ))⟩
  · exact ⟨comparisonsOfImage p _ hs F P, F, hF, rfl⟩

end AdditionalLemmas.CircleCore

end
