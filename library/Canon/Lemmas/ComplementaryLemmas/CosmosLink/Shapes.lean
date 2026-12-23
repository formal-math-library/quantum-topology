import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits
import Canon.Lemmas.ComplementaryLemmas.CosmosLink.CommaSquare
import Canon.Lemmas.ComplementaryLemmas.CosmosLink.Restriction
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Arrows, cospans and spans in the homotopy 2-category

The cotensors of an object of a quasi-categorically enriched category with the interval and with the
shapes of a cospan and a span are, in the homotopy 2-category, its objects of arrows, cospans and
spans: they are comma objects, in the weak sense.

## Main results

* `ComplementaryLemmas.CosmosLink.isWeakCommaSquare_arrow`: the object of arrows.
* `ComplementaryLemmas.CosmosLink.isWeakCommaSquare_cospan`: the object of cospans.
* `ComplementaryLemmas.CosmosLink.isWeakCommaSquare_span`: the object of spans.
* `ComplementaryLemmas.CosmosLink.exists_identityArrow`: the arrows of constant diagrams are identities.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory SSet Bicategory InfinityCosmos

noncomputable section

namespace ComplementaryLemmas.CosmosLink

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A : C} (P : ArrowObject A)

/-- The end of a 1-cell to the object of arrows is that of its edge. -/
theorem homEquiv_comp_ev {X : C} (x : X ⟶ P.obj) (k : Fin 2) :
    homEquiv' X A (x ≫ P.ev k) =
      (P.counit ≫ eHomWhiskerRight SSet x A).app _ (stdSimplex.obj₀Equiv.symm k) :=
  (precomp_vertex (one x) (one (P.ev k))).symm.trans
    (congrArg _ ((homEquiv' P.obj A).apply_symm_apply _))

/-- The object of arrows is the comma ∞-category of two identities. -/
theorem isComma_arrow : IsComma P (𝟙 A) (𝟙 A) (𝟙 P.obj) P.cod P.dom := fun X => by
  rw [eHomWhiskerLeft_id, eHomWhiskerLeft_id, MonoidalCategory.id_tensorHom_id]
  exact .of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

section Constant

variable {J : SSet.{v}} (T : Cotensor J A) {i j : Δ[1] ⟶ J} {l r : T.obj ⟶ P.obj}
  (hl : P.counit ≫ eHomWhiskerRight SSet l A = i ≫ T.counit)
  (hr : P.counit ≫ eHomWhiskerRight SSet r A = j ≫ T.counit)

include hl hr

/-- Two arrows of a diagram that are glued at an end agree there. -/
theorem ev_eq_of_glued {f : Δ[0] ⟶ (Δ[1] : SSet.{v})} (w : f ≫ i = f ≫ j) {k : Fin 2}
    (hf : f.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm k) :
    l ≫ P.ev k = r ≫ P.ev k := by
  apply (homEquiv' T.obj A).injective
  rw [homEquiv_comp_ev, homEquiv_comp_ev, hl, hr, ← hf]
  exact congrArg (fun t => (t ≫ T.counit).app _ (stdSimplex.obj₀Equiv.symm 0)) w

/-- **The arrows of a constant diagram are identities.** -/
theorem exists_identityArrow {δ : A ⟶ T.obj} (h : IsConstantDiagram T δ) :
    ∃ (i : two A ⟶ two P.obj) (h₀ : i ≫ one P.dom = 𝟙 (two A)) (h₁ : i ≫ one P.cod = 𝟙 (two A)),
      i ◁ genericCell P = eqToHom (h₀.trans h₁.symm) ∧ one δ ≫ one l = i ∧ one δ ≫ one r = i := by
  have key {i : Δ[1] ⟶ J} {l : T.obj ⟶ P.obj}
      (hl : P.counit ≫ eHomWhiskerRight SSet l A = i ≫ T.counit) :
      P.counit ≫ eHomWhiskerRight SSet (δ ≫ l) A = SSet.const (homEquiv' A A (𝟙 A)) := by
    rw [eHomWhiskerRight_comp, reassoc_of% hl, h, comp_const]
  have ends (k : Fin 2) : (δ ≫ l) ≫ P.ev k = 𝟙 A := by
    apply (homEquiv' A A).injective
    rw [homEquiv_comp_ev, key hl, InfinityCat.const_app_zero]
  have h₀ : one (δ ≫ l) ≫ one P.dom = 𝟙 (two A) := ends 0
  have h₁ : one (δ ≫ l) ≫ one P.cod = 𝟙 (two A) := ends 1
  refine ⟨one (δ ≫ l), h₀, h₁, ?_, rfl,
    (bijective_toCotensor P A).1 ((key hr).trans (key hl).symm)⟩
  have e : (Edge.id (vertex (𝟙 (two A)))).edge =
      (preEdge (one (δ ≫ l)) (genericEdge P)).edge :=
    (congrArg (fun t => (sHom A A).map (Quiver.Hom.op t) (homEquiv' A A (𝟙 A)))
      (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (congrArg yonedaEquiv (key hl)).symm
  refine (whiskerLeft_cell _ _).trans ((eqToHom_cell_eqToHom _ _ e h₀ h₁.symm).symm.trans ?_)
  rw [cell_id, Category.id_comp, eqToHom_trans]

end Constant

section Cospan

variable (T : Cotensor (Λ[2, 2] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
  (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₂.ι₀₂ ≫ T.counit)
  (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₂.ι₁₂ ≫ T.counit)

include hl hr

/-- The arms of a cospan have the same codomain. -/
theorem comp_cod_eq : one l ≫ one P.cod = one r ≫ one P.cod :=
  ev_eq_of_glued P T hl hr horn₂₂.isPushout.w (k := 1)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The object of cospans is a comma ∞-category: to an arrow one adds an arrow into its codomain. -/
theorem isComma_cospan : IsComma P (𝟙 A) P.cod r l (r ≫ P.dom) := fun X => by
  rw [eHomWhiskerLeft_id, eHomWhiskerLeft_comp]
  exact isPullback_lift_right (isPullback_restrictArrows T P horn₂₂.isPushout hl hr X (k := 1)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl) (comparison_arrowEnd P X 1)) _

end Cospan

section Span

variable (T : Cotensor (Λ[2, 0] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
  (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₀.ι₀₁ ≫ T.counit)
  (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₀.ι₀₂ ≫ T.counit)

include hl hr

/-- The arms of a span have the same domain. -/
theorem comp_dom_eq : one l ≫ one P.dom = one r ≫ one P.dom :=
  ev_eq_of_glued P T hl hr horn₂₀.isPushout.w (k := 0)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The object of spans is a comma ∞-category: to an arrow one adds an arrow out of its domain. -/
theorem isComma_span : IsComma P P.dom (𝟙 A) r (r ≫ P.cod) l := fun X => by
  rw [eHomWhiskerLeft_id, eHomWhiskerLeft_comp]
  exact isPullback_lift_left (isPullback_restrictArrows T P horn₂₀.isPushout hl hr X (k := 0)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl) (comparison_arrowEnd P X 0)) _

end Span

variable [IsQuasicategoricallyEnriched C]

/-- **The cotensor with the interval is the object of arrows**: its generic 2-cell has the weak
universal property of the comma object of two identities. -/
theorem isWeakCommaSquare_arrow :
    IsWeakCommaSquare (p := one P.dom) (f := 𝟙 (two A)) (q := one P.cod) (g := 𝟙 (two A))
      ((ρ_ (one P.dom)).hom ≫ genericCell P ≫ (ρ_ (one P.cod)).inv) := by
  have h₀ := (Strict.comp_id (one P.dom)).trans (Strict.id_comp (one P.dom)).symm
  have h₁ := (Strict.id_comp (one P.cod)).trans (Strict.comp_id (one P.cod)).symm
  have e : eqToHom h₀ ≫ 𝟙 (two P.obj) ◁ genericCell P ≫ eqToHom h₁ =
      (ρ_ (one P.dom)).hom ≫ genericCell P ≫ (ρ_ (one P.cod)).inv := by
    simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact e ▸ isWeakCommaSquare_of_isComma P (isComma_arrow P) h₀ h₁

/-- **The cotensor with the shape of a cospan is the object of cospans**: it has the weak universal
property of the comma object of an identity and the codomain functor. -/
theorem isWeakCommaSquare_cospan (T : Cotensor (Λ[2, 2] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
    (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₂.ι₀₂ ≫ T.counit)
    (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₂.ι₁₂ ≫ T.counit) :
    IsWeakCommaSquare (p := one r ≫ one P.dom) (f := 𝟙 (two A)) (q := one l) (g := one P.cod)
      ((ρ_ (one r ≫ one P.dom)).hom ≫ one r ◁ genericCell P ≫
        eqToHom (comp_cod_eq P T hl hr).symm) := by
  have h₀ := Strict.comp_id (one r ≫ one P.dom)
  have h₁ := (comp_cod_eq P T hl hr).symm
  have e : eqToHom h₀ ≫ one r ◁ genericCell P ≫ eqToHom h₁ =
      (ρ_ (one r ≫ one P.dom)).hom ≫ one r ◁ genericCell P ≫ eqToHom h₁ := by
    simp [Strict.rightUnitor_eqToIso]
  exact e ▸ isWeakCommaSquare_of_isComma P (isComma_cospan P T hl hr) h₀ h₁

/-- **The cotensor with the shape of a span is the object of spans**: it has the weak universal
property of the comma object of the domain functor and an identity. -/
theorem isWeakCommaSquare_span (T : Cotensor (Λ[2, 0] : SSet.{v}) A) {l r : T.obj ⟶ P.obj}
    (hl : P.counit ≫ eHomWhiskerRight SSet l A = horn₂₀.ι₀₁ ≫ T.counit)
    (hr : P.counit ≫ eHomWhiskerRight SSet r A = horn₂₀.ι₀₂ ≫ T.counit) :
    IsWeakCommaSquare (p := one l) (f := one P.dom) (q := one r ≫ one P.cod) (g := 𝟙 (two A))
      (eqToHom (comp_dom_eq P T hl hr) ≫ one r ◁ genericCell P ≫
        (ρ_ (one r ≫ one P.cod)).inv) := by
  have h₀ := comp_dom_eq P T hl hr
  have h₁ := (Strict.comp_id (one r ≫ one P.cod)).symm
  have e : eqToHom h₀ ≫ one r ◁ genericCell P ≫ eqToHom h₁ =
      eqToHom h₀ ≫ one r ◁ genericCell P ≫ (ρ_ (one r ≫ one P.cod)).inv := by
    simp [Strict.rightUnitor_eqToIso]
  exact e ▸ isWeakCommaSquare_of_isComma P (isComma_span P T hl hr) h₀ h₁

end ComplementaryLemmas.CosmosLink

end
