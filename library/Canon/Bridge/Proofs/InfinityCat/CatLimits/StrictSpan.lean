import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPushout
import Canon.InfinityCat.Localization
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.ColimitTransformation
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Colimits of spans in a coherent nerve from strict pushouts

Let `i : a ⟶ b` and `f : a ⟶ c` have a strict pushout `d` in a simplicial category with Kan
mapping objects, along which the maps into every object form a pullback with a Kan fibration,
and let `r : b ⟶ e` be invertible in the coherent nerve.  Then the span of `i ≫ r` and `f` has a
colimit in the coherent nerve: it is naturally equivalent to the span of `i` and `f`.

## Main results

* `CoherentNerve.squareOf`: a commutative square as a functor on `Fin 2 × Fin 2`.
* `CoherentNerve.exists_isStronglyInitial_span`: the colimit of the span.

See more: Lurie, *Higher topos theory*, §4.2.4 and Proposition 4.4.2.2.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat InfinityCat.altSlice
open SSet.modelCategoryQuillen

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] {a b c d : C} {i : a ⟶ b} {f : a ⟶ c} {p : b ⟶ d}
  {q : c ⟶ d}

/-- A square as a chain of two arrows. -/
noncomputable abbrev squareChain (w : i ≫ p = f ≫ q) :
    ComposableArrows (ComposableArrows C 1) 1 :=
  ComposableArrows.mk₁
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ f) (G := ComposableArrows.mk₁ p) i q
      w.symm)

/-- A commutative square as a functor: `i` goes from `(0, 0)` to `(1, 0)` and `f` to `(0, 1)`. -/
noncomputable def squareOf (w : i ≫ p = f ≫ q) : Fin 2 × Fin 2 ⥤ C where
  obj x := ((squareChain w).obj x.1).obj x.2
  map {x y} h := ((squareChain w).map (homOfLE (leOfHom h).1)).app x.2 ≫
    ((squareChain w).obj y.1).map (homOfLE (leOfHom h).2)
  map_id x := by
    rw [Subsingleton.elim (homOfLE _ : x.1 ⟶ x.1) (𝟙 x.1),
      Subsingleton.elim (homOfLE _ : x.2 ⟶ x.2) (𝟙 x.2), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {x y z} h h' := by
    rw [Subsingleton.elim (homOfLE _ : x.1 ⟶ z.1)
        (homOfLE (leOfHom h).1 ≫ homOfLE (leOfHom h').1),
      Subsingleton.elim (homOfLE _ : x.2 ⟶ z.2)
        (homOfLE (leOfHom h).2 ≫ homOfLE (leOfHom h').2)]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

theorem squareOf_first (w : i ≫ p = f ≫ q) (h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) :
    (squareOf w).map (homOfLE h) = i :=
  Category.comp_id _

theorem squareOf_second (w : i ≫ p = f ≫ q) (h : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) :
    (squareOf w).map (homOfLE h) = f :=
  Category.id_comp _

theorem squareOf_third (w : i ≫ p = f ≫ q) (h : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (squareOf w).map (homOfLE h) = p :=
  Category.id_comp _

theorem squareOf_fourth (w : i ≫ p = f ≫ q) (h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (squareOf w).map (homOfLE h) = q :=
  Category.comp_id _

/-- The image of a square under a functor is the square of the images. -/
theorem squareOf_comp {D : Type*} [Category D] (w : i ≫ p = f ≫ q) (G : C ⥤ D) :
    squareOf w ⋙ G = squareOf (show G.map i ≫ G.map p = G.map f ≫ G.map q by
      rw [← G.map_comp, w, G.map_comp]) := by
  refine CategoryTheory.Functor.ext (fun ⟨x₁, x₂⟩ => by fin_cases x₁ <;> fin_cases x₂ <;> rfl)
    fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h => ?_
  have h' := leOfHom h
  have hc : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  obtain rfl | rfl := hc x₁ <;> obtain rfl | rfl := hc x₂ <;> obtain rfl | rfl := hc y₁ <;>
    obtain rfl | rfl := hc y₂ <;>
    first
      | exact absurd h'.1 (by decide)
      | exact absurd h'.2 (by decide)
      | (refine (G.map_comp _ _).trans (Eq.trans ?_
            ((Category.id_comp _).trans (Category.comp_id _)).symm)
         refine congrArg₂ (· ≫ ·) ?_ ?_ <;> first | rfl | exact G.map_id _)

variable [SimplicialCategory C]

/-- A morphism, as an edge of the coherent nerve. -/
noncomputable abbrev edgeMap {x y : C} (g : x ⟶ y) :
    (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C :=
  SSet.yonedaEquiv.symm ((ofNerve C).app _ (ComposableArrows.mk₁ g))

/-- The vertex of an object. -/
noncomputable abbrev objectVertex (x : C) : (SimplicialNerve C) _⦋0⦌ :=
  (ofNerve C).app _ (nerveEquiv.symm x)

theorem intervalZero_eq_δ : (intervalZero : (Δ[0] : SSet.{w}) ⟶ _) = stdSimplex.δ 1 :=
  SSet.yonedaEquiv.injective ((yonedaEquiv_const _).trans
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

theorem intervalOne_eq_δ : (intervalOne : (Δ[0] : SSet.{w}) ⟶ _) = stdSimplex.δ 0 :=
  SSet.yonedaEquiv.injective ((yonedaEquiv_const _).trans
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

theorem intervalZero_edgeMap {x y : C} (g : x ⟶ y) :
    (intervalZero : (Δ[0] : SSet.{max u v}) ⟶ _) ≫ edgeMap g = SSet.const (objectVertex x) := by
  rw [intervalZero_eq_δ, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
    (((SSet.δ_naturality_apply (ofNerve C) (1 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))).trans (yonedaEquiv_const _).symm))

theorem intervalOne_edgeMap {x y : C} (g : x ⟶ y) :
    (intervalOne : (Δ[0] : SSet.{max u v}) ⟶ _) ≫ edgeMap g = SSet.const (objectVertex y) := by
  rw [intervalOne_eq_δ, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
    (((SSet.δ_naturality_apply (ofNerve C) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))).trans (yonedaEquiv_const _).symm))

/-- An arm of a strict square, as an edge. -/
theorem comp_strictSquare_eq_edgeMap {S : Fin 2 × Fin 2 ⥤ C}
    (φ : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⊗ Δ[1])
    {x y : Fin 2 × Fin 2} (h : x ≤ y) (hx : squareVertices (SSet.yonedaEquiv φ) 0 = x)
    (hy : squareVertices (SSet.yonedaEquiv φ) 1 = y) :
    φ ≫ strictSquare S = edgeMap (S.map (homOfLE h)) := by
  subst hx hy
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg ((ofNerve C).app _) (ComposableArrows.ext₁ rfl rfl (by
    show S.map _ = 𝟙 _ ≫ S.map (homOfLE h) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact congrArg S.map (Subsingleton.elim _ _)))

/-- The square that moves the edge `g` along `s`, keeping the source. -/
noncomputable abbrev armSquare {x y z : C} (g : x ⟶ y) (s : y ⟶ z) :
    Fin 2 × Fin 2 ⥤ C :=
  squareOf (i := g) (f := 𝟙 x) (p := s) (q := g ≫ s) (Category.id_comp _).symm

/-- Two squares of edges out of one object agree over it. -/
theorem intervalZero_armSquare {x y z y' z' : C} (g : x ⟶ y) (s : y ⟶ z) (g' : x ⟶ y')
    (s' : y' ⟶ z') :
    (intervalZero : (Δ[0] : SSet.{max u v}) ⟶ _) ▷ Δ[1] ≫ strictSquare (armSquare g s) =
      (intervalZero : (Δ[0] : SSet.{max u v}) ⟶ _) ▷ Δ[1] ≫ strictSquare (armSquare g' s') := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.hext (fun _ => rfl) fun l l' e => ?_)
  exact HEq.rfl

/-- The edge of an identity is invertible. -/
theorem invertsEdge_id (x : C) : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (𝟙 x)) := by
  refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (objectVertex x)) ?_
    ⟨SSet.Edge.id _, SSet.Edge.id _, ⟨SSet.Edge.CompStruct.idComp _⟩,
      ⟨SSet.Edge.CompStruct.idComp _⟩⟩
  exact ((SSet.σ_naturality_apply (ofNerve C) (0 : Fin 1) (nerveEquiv.symm x)).symm.trans
    (congrArg _ (nerve.σ_zero_nerveEquiv_symm x)))

/-- The components of the square of an edge. -/
theorem isInvertibleEdge_component {x y z : C} (g : x ⟶ y) {s : y ⟶ z}
    (hs : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ s)) (t : (Δ[1] : SSet.{max u v}) _⦋0⦌) :
    InfinityCat.IsInvertibleEdge (SSet.Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 (Δ[1] : SSet.{max u v})) ≫
        strictSquare (armSquare g s)))) := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases j
  · rw [comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl,
      Equiv.apply_symm_apply, squareOf_second]
    exact invertsEdge_id x
  · rw [comp_strictSquare_eq_edgeMap _ (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl,
      Equiv.apply_symm_apply, squareOf_third]
    exact hs

/-- The span of `i ≫ r` and `f ≫ r'` is the end `1` of an invertible transformation whose end `0`
is the span in the strict square. -/
theorem exists_spanTransformation_of_invertsEdge [Quasicategory (SimplicialNerve C)]
    (w : i ≫ p = f ≫ q) {e e' : C} {r : b ⟶ e}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r)) {r' : c ⟶ e'}
    (hr' : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r'))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap (f ≫ r')) :
    ∃ W : pushout intervalZero.{max u v} intervalZero.{max u v} ⊗ Δ[1] ⟶ SimplicialNerve C,
      IsInvertibleTransformation W ∧ ι₁ ≫ W = σ ∧
        ∃ hH : IsPushout (intervalZero.{max u v}) intervalZero.{max u v} horn₂₀.ι₀₁ horn₂₀.ι₀₂,
          hH.isoPushout.hom ≫ ι₀ ≫ W = ι₀ ≫ spanCollapse ≫ strictSquare (squareOf w) := by
  have sq := (IsPushout.of_hasPushout intervalZero.{max u v} intervalZero.{max u v}).map
    (tensorRight (Δ[1] : SSet.{max u v}))
  let W : pushout intervalZero.{max u v} intervalZero.{max u v} ⊗ Δ[1] ⟶ SimplicialNerve C :=
    sq.desc (strictSquare (armSquare i r)) (strictSquare (armSquare f r'))
      (intervalZero_armSquare i r f r')
  have hWl : pushout.inl intervalZero.{max u v} intervalZero.{max u v} ▷ Δ[1] ≫ W =
      strictSquare (armSquare i r) := sq.inl_desc _ _ _
  have hWr : pushout.inr intervalZero.{max u v} intervalZero.{max u v} ▷ Δ[1] ≫ W =
      strictSquare (armSquare f r') := sq.inr_desc _ _ _
  have hW : IsInvertibleTransformation W := fun k => by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ :
        (∃ t, (pushout.inl intervalZero.{max u v} intervalZero.{max u v}).app _ t = k) ∨
          ∃ t, (pushout.inr intervalZero.{max u v} intervalZero.{max u v}).app _ t = k := by
      have hk := (IsPushout.of_hasPushout intervalZero.{max u v} intervalZero.{max u v}).map
        ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
      obtain ⟨(_ | _ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit hk.isColimit k
      · exact Or.inl ⟨intervalZero.app _ t, ht⟩
      · exact Or.inl ⟨t, ht⟩
      · exact Or.inr ⟨t, ht⟩
    · have := isInvertibleEdge_component i hr t
      rw [← hWl, lift_whiskerRight_assoc, const_comp] at this
      exact this
    · have := isInvertibleEdge_component f hr' t
      rw [← hWr, lift_whiskerRight_assoc, const_comp] at this
      exact this
  have h₁ : ι₁ ≫ W = σ := by
    refine pushout.hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hWl, hl,
        comp_strictSquare_eq_edgeMap _ (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl,
        squareOf_fourth]
      rfl
    · rw [← ι₁_comp_assoc, hWr, hf,
        comp_strictSquare_eq_edgeMap _ (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl,
        squareOf_fourth]
      rfl
  have hδ := intervalZero_eq_δ.{max u v}
  have hH : IsPushout (intervalZero.{max u v}) intervalZero.{max u v} horn₂₀.ι₀₁ horn₂₀.ι₀₂ := by
    rw [hδ]
    exact horn₂₀.isPushout
  refine ⟨W, hW, h₁, hH, ?_⟩
  refine hH.hom_ext ?_ ?_
  · rw [hH.inl_isoPushout_hom_assoc, ← ι₀_comp_assoc, hWl, ← ι₀_comp_assoc,
      ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse, ← Category.assoc,
      comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl,
      comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl,
      squareOf_first, squareOf_first]
    rfl
  · rw [hH.inr_isoPushout_hom_assoc, ← ι₀_comp_assoc, hWr, ← ι₀_comp_assoc,
      ← Category.assoc (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse, ← Category.assoc,
      comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl,
      comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl,
      squareOf_first, squareOf_second]
    rfl

/-- The span of `i ≫ r` and `f` is the end `1` of an invertible transformation whose end `0` is
the span in the strict square. -/
theorem exists_spanTransformation [Quasicategory (SimplicialNerve C)] (w : i ≫ p = f ≫ q) {e : C}
    {r : b ⟶ e} (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap f) :
    ∃ W : pushout intervalZero.{max u v} intervalZero.{max u v} ⊗ Δ[1] ⟶ SimplicialNerve C,
      IsInvertibleTransformation W ∧ ι₁ ≫ W = σ ∧
        ∃ hH : IsPushout (intervalZero.{max u v}) intervalZero.{max u v} horn₂₀.ι₀₁ horn₂₀.ι₀₂,
          hH.isoPushout.hom ≫ ι₀ ≫ W = ι₀ ≫ spanCollapse ≫ strictSquare (squareOf w) :=
  exists_spanTransformation_of_invertsEdge w hr (invertsEdge_id c) σ hl
    (hf.trans (congrArg edgeMap (Category.comp_id f).symm))

/-- The strict square is a colimit cocone on its span, if the mapping objects turn it into
pullbacks with a fibration. -/
theorem isColimitCocone_strictSquare [∀ X Y : C, KanComplex (sHom X Y)]
    [Quasicategory (SimplicialNerve C)] (S : Fin 2 × Fin 2 ⥤ C)
    (h : ∀ T : C, IsPullback
      (eHomWhiskerRight SSet (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))) T)
      (eHomWhiskerRight SSet (S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)))) T)
      (eHomWhiskerRight SSet (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))) T)
      (eHomWhiskerRight SSet (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))) T))
    (hfib : ∀ T : C, Fibration
      (eHomWhiskerRight SSet (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))) T)) :
    IsColimitCocone (spanCollapse ≫ strictSquare S)
      ((strictSquare S).app _ (unitSquareVertex 1 1)) :=
  (isPushoutSquare_iff_isColimitCocone (strictSquare S)).1
    (isPushoutSquare_strictSquare S h hfib)

variable [∀ X Y : C, KanComplex (sHom X Y)] [Quasicategory (SimplicialNerve C)]

/-- **A strict pushout along which the mapping objects fibre gives the colimit of every span
equivalent to its own**, with vertex the corner of the square. -/
theorem exists_isStronglyInitial_forget_span_of_invertsEdge (w : i ≫ p = f ≫ q)
    (h : ∀ T : C, IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet i T)) {e : C} {r : b ⟶ e}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r)) {e' : C} {r' : c ⟶ e'}
    (hr' : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r'))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap (f ≫ r')) :
    ∃ s : (altSlice σ) _⦋0⦌, IsStronglyInitial s ∧
      (altSlice.forget σ).app _ s = objectVertex d := by
  obtain ⟨W, hW, h₁, hH, h₀⟩ := exists_spanTransformation_of_invertsEdge w hr hr' σ hl hf
  obtain ⟨hx, hs⟩ := isColimitCocone_strictSquare (squareOf w)
    (fun T => by
      rw [squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
      exact h T)
    (fun T => by
      rw [squareOf_first]
      exact hfib T)
  have := isIso_restrictTo (p := ι₀ ≫ W) hH.isoPushout.hom h₀
  let s₀ := (inv (restrictTo hH.isoPushout.hom h₀)).app _ (coconeVertex _ _ hx)
  have hs₀ : IsStronglyInitial s₀ := (isStronglyInitial_app_iff_of_isIso _ _).2 hs
  have hs₀' : (altSlice.forget (ι₀ ≫ W)).app _ s₀ =
      (strictSquare (squareOf w)).app _ (unitSquareVertex 1 1) := by
    rw [← restrictTo_forget hH.isoPushout.hom h₀, ← NatTrans.comp_app_apply,
      IsIso.inv_hom_id_assoc]
    exact SSet.yonedaEquiv_const _
  -- transport along the invertible transformation
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialFibrations (trivialFibrations_precompOf_zero W hW)
  obtain ⟨s₁, hs₁⟩ : ∃ z, (precompOf (ι₀ : _ ⟶ _ ⊗ Δ[1]) (p := W) rfl).app _ z = s₀ :=
    ⟨sec.app _ s₀, congrArg (fun φ => φ.app (op ⦋0⦌) s₀) hsec⟩
  have hs₁i : IsStronglyInitial s₁ :=
    (isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_precompOf_zero W hW) s₁).1
      (hs₁.symm ▸ hs₀)
  subst h₁
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_precompOf_one W)
    s₁).2 hs₁i, ?_⟩
  have e : ∀ (i : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶
      pushout intervalZero.{max u v} intervalZero.{max u v} ⊗ Δ[1]) (z : (altSlice W) _⦋0⦌),
      (altSlice.forget (i ≫ W)).app _ ((precompOf i rfl).app _ z) =
        (altSlice.forget W).app _ z := fun i z => rfl
  rw [e, ← e ι₀, hs₁, hs₀']
  exact congrArg ((ofNerve C).app _) (ComposableArrows.ext₀ rfl)

/-- A strict pushout gives the colimit of a span with one arm moved along an invertible arrow,
with vertex the corner of the square. -/
theorem exists_isStronglyInitial_forget_span (w : i ≫ p = f ≫ q)
    (h : ∀ T : C, IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet i T)) {e : C} {r : b ⟶ e}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap f) :
    ∃ s : (altSlice σ) _⦋0⦌, IsStronglyInitial s ∧
      (altSlice.forget σ).app _ s = objectVertex d :=
  exists_isStronglyInitial_forget_span_of_invertsEdge w h hfib hr (invertsEdge_id c) σ hl
    (hf.trans (congrArg edgeMap (Category.comp_id f).symm))

/-- A strict pushout along which the mapping objects fibre gives the colimit of every span
equivalent to its own. -/
theorem exists_isStronglyInitial_span (w : i ≫ p = f ≫ q)
    (h : ∀ T : C, IsPullback (eHomWhiskerRight SSet p T) (eHomWhiskerRight SSet q T)
      (eHomWhiskerRight SSet i T) (eHomWhiskerRight SSet f T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet i T)) {e : C} {r : b ⟶ e}
    (hr : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ r))
    (σ : pushout intervalZero.{max u v} intervalZero.{max u v} ⟶ SimplicialNerve C)
    (hl : pushout.inl _ _ ≫ σ = edgeMap (i ≫ r)) (hf : pushout.inr _ _ ≫ σ = edgeMap f) :
    ∃ s : (altSlice σ) _⦋0⦌, IsStronglyInitial s :=
  let ⟨s, hs, _⟩ := exists_isStronglyInitial_forget_span w h hfib hr σ hl hf
  ⟨s, hs⟩

end CoherentNerve
