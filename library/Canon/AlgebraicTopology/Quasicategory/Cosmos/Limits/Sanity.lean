import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Widening.SquareShapeCone
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.CategoryTheory.Monoidal.Opposite

universe v u

section Scopes

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite InfinityCosmos

namespace LimitsSanity

section Cosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Naming a composite `f ≫ g` is whiskering the name of `g` by `f`. -/
theorem homEquiv'_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) = (eHomWhiskerRight SSet f Z).app (op ⦋0⦌) (homEquiv' Y Z g) := by
  have e : eHomEquiv SSet (f ≫ g) = eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z := by
    rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← tensorHom_def_assoc, eHomEquiv_comp]
  simp only [homEquiv', Equiv.trans_apply, e]
  rfl

variable {J : SSet.{v}} {A D E : C} {AJ : Cotensor J A} {δ : A ⟶ AJ.obj}

/-- Characterisation: `Δ` followed by evaluation at any vertex `j` of `J` is `id_A`: the diagram
`Δa` takes the value `a` at every vertex. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsConstantDiagram.comp_ev (h : IsConstantDiagram AJ δ) (j : J _⦋0⦌) :
    δ ≫ (homEquiv' AJ.obj A).symm (AJ.counit.app (op ⦋0⦌) j) = 𝟙 A := by
  apply (homEquiv' A A).injective
  rw [homEquiv'_comp, Equiv.apply_symm_apply]
  have h' : AJ.counit ≫ eHomWhiskerRight SSet δ A = SSet.const (homEquiv' A A (𝟙 A)) := h
  have := congrArg (fun f => f.app (op ⦋0⦌) j) h'
  simpa only [NatTrans.comp_app, comp_apply, SSet.const_app, Fin.isValue,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, id_apply,
    TypeCat.ofHom_apply] using this

/-- Characterisation: `Δ` sends every edge `e` of `J` to the degenerate edge on `id_A`: `Δa` is
constant on arrows, not only on objects. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsConstantDiagram.app_one (h : IsConstantDiagram AJ δ) (e : J _⦋1⦌) :
    (eHomWhiskerRight SSet δ A).app (op ⦋1⦌) (AJ.counit.app (op ⦋1⦌) e) =
      (sHom A A).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (homEquiv' A A (𝟙 A)) := by
  have h' : AJ.counit ≫ eHomWhiskerRight SSet δ A = SSet.const (homEquiv' A A (𝟙 A)) := h
  exact congrArg (fun f => f.app (op ⦋1⦌) e) h'

/-- The cotensor comparison `Fun(X, A^J) ⟶ [J, Fun(X, A)]` sends the name of
`δ : X ⟶ A^J` to the transpose of the whiskered counit `J ⟶ Fun(A^J, A) ⟶ Fun(X, A)`. -/
theorem eHomEquiv_comp_cotensorComparison {X : C} (AJ : Cotensor J A) (δ : X ⟶ AJ.obj) :
    eHomEquiv SSet δ ≫ cotensorComparison SSet AJ.counit X =
      MonoidalClosed.curry ((ρ_ J).hom ≫ AJ.counit ≫ eHomWhiskerRight SSet δ A) := by
  rw [cotensorComparison, ← MonoidalClosed.curry_natural_left, eHomWhiskerRight,
    ← braiding_leftUnitor, Category.assoc]
  congr 1

/-- `IsConstantDiagram AJ δ` says that the cotensor comparison sends the name of `δ` to
the transpose of the constant map `J ⟶ Fun(A, A)` at `id_A`. -/
theorem isConstantDiagram_iff (AJ : Cotensor J A) (δ : A ⟶ AJ.obj) :
    IsConstantDiagram AJ δ ↔ eHomEquiv SSet δ ≫ cotensorComparison SSet AJ.counit A =
      MonoidalClosed.curry ((ρ_ J).hom ≫ SSet.const (homEquiv' A A (𝟙 A))) := by
  rw [eHomEquiv_comp_cotensorComparison, IsConstantDiagram]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (cancel_epi (ρ_ J).hom).1 (MonoidalClosed.curry_injective h)

/-- Exclusion: for every cotensor `A^J` there is exactly one constant diagram functor
`Δ : A ⟶ A^J`, by the universal property of the cotensor; every other map `A ⟶ A^J` is rejected.
Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem existsUnique_isConstantDiagram (AJ : Cotensor J A) :
    ∃! δ : A ⟶ AJ.obj, IsConstantDiagram AJ δ := by
  have := AJ.isIso_comparison A
  refine ⟨(eHomEquiv SSet).symm (MonoidalClosed.curry ((ρ_ J).hom ≫
    SSet.const (homEquiv' A A (𝟙 A))) ≫ inv (cotensorComparison SSet AJ.counit A)), ?_, ?_⟩
  · show IsConstantDiagram AJ _
    rw [isConstantDiagram_iff, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  · intro δ h
    rw [isConstantDiagram_iff, ← IsIso.eq_comp_inv] at h
    rw [← h, Equiv.symm_apply_apply]

/-- Degenerate case: for the empty shape `J = ∅` every map `δ : A ⟶ A^∅` is the constant diagram
functor (there are no diagrams to be constant on).
Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem isConstantDiagram_of_isEmpty (AJ : Cotensor J A) (hJ : ∀ n, IsEmpty (J.obj n))
    (δ : A ⟶ AJ.obj) : IsConstantDiagram AJ δ := by
  ext n x
  exact (hJ n).elim x

variable {P : ArrowObject AJ.obj} {d : D ⟶ AJ.obj} {φ : E ⟶ P.obj} {s : E ⟶ A} {i : E ⟶ D}

/-- Characterisation: a cone runs from the constant diagram to `d`: representably,
`p₀⌜φ⌝ = Δs` and `p₁⌜φ⌝ = d i`. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsConeCategory.legs (h : IsConeCategory P δ d φ s i) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.dom) = eHomWhiskerLeft SSet X (s ≫ δ) ∧
      eHomWhiskerLeft SSet X (φ ≫ P.cod) = eHomWhiskerLeft SSet X (i ≫ d) := by
  have hw := (h.2 X).w
  exact ⟨by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_snd, lift_map] using
      congrArg (· ≫ snd _ _) hw,
    by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_fst, lift_map] using
      congrArg (· ≫ fst _ _) hw⟩

/-- Characterisation: every component of a cone starts at its summit: representably, `p₀⌜φ⌝`
evaluated at any vertex `j` of `J` is `s`. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsConeCategory.dom_ev (h : IsConeCategory P δ d φ s i) (j : J _⦋0⦌) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.dom ≫ (homEquiv' AJ.obj A).symm (AJ.counit.app (op ⦋0⦌) j)) =
      eHomWhiskerLeft SSet X s := by
  rw [← Category.assoc, eHomWhiskerLeft_comp, (IsConeCategory.legs h X).1, ← eHomWhiskerLeft_comp,
    Category.assoc, IsConstantDiagram.comp_ev h.1 j, Category.comp_id]

/-- Characterisation: a cocone runs from `d` to the constant diagram: representably,
`p₀⌜φ⌝ = d i` and `p₁⌜φ⌝ = Δs`. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsCoconeCategory.legs (h : IsCoconeCategory P δ d φ s i) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.dom) = eHomWhiskerLeft SSet X (i ≫ d) ∧
      eHomWhiskerLeft SSet X (φ ≫ P.cod) = eHomWhiskerLeft SSet X (s ≫ δ) := by
  have hw := (h.2 X).w
  exact ⟨by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_snd, lift_map] using
      congrArg (· ≫ snd _ _) hw,
    by simpa only [eHomWhiskerLeft_comp, comp_lift, lift_fst, lift_map] using
      congrArg (· ≫ fst _ _) hw⟩

/-- Characterisation: every component of a cocone ends at its nadir: representably, `p₁⌜φ⌝`
evaluated at any vertex `j` of `J` is `s`. Catalogue: ht-def-category-of-cones-over-a-diagram. -/
theorem IsCoconeCategory.cod_ev (h : IsCoconeCategory P δ d φ s i) (j : J _⦋0⦌) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.cod ≫ (homEquiv' AJ.obj A).symm (AJ.counit.app (op ⦋0⦌) j)) =
      eHomWhiskerLeft SSet X s := by
  rw [← Category.assoc, eHomWhiskerLeft_comp, (IsCoconeCategory.legs h X).2,
    ← eHomWhiskerLeft_comp, Category.assoc, IsConstantDiagram.comp_ev h.1 j, Category.comp_id]

end Cosmos

section FatJoin

/-- The end `I × {ε} × J` of the cylinder `I × 𝟚 × J`. -/
noncomputable def cylEnd (I J : SSet.{u}) (ε : Fin 2) : I ⊗ J ⟶ I ⊗ Δ[1] ⊗ J :=
  lift (fst I J) (lift (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm ε)) (snd I J))

/-- The fat join of two points is the walking arrow `𝟚 = Δ[1]`.
Catalogue: ht-def-fat-join. -/
theorem nonempty_fatJoin_unit_iso : Nonempty (SSet.fatJoin (𝟙_ SSet.{u}) (𝟙_ SSet) ≅ Δ[1]) := by
  unfold SSet.fatJoin
  have : IsIso (coprod.map (fst (𝟙_ SSet.{u}) (𝟙_ SSet)) (snd (𝟙_ SSet.{u}) (𝟙_ SSet))) := by
    rw [← CartesianMonoidalCategory.rightUnitor_hom, ← CartesianMonoidalCategory.leftUnitor_hom]
    exact inferInstanceAs (IsIso (coprod.mapIso (ρ_ _) (λ_ _)).hom)
  exact ⟨(asIso (pushout.inl _ _)).symm ≪≫ (λ_ _) ≪≫ (ρ_ _)⟩

/-- The cylinder leg `I × 𝟚 × J ⟶ I ⋄ J` of the pushout. -/
noncomputable def cylToFatJoin (I J : SSet.{u}) : I ⊗ Δ[1] ⊗ J ⟶ SSet.fatJoin I J :=
  pushout.inl _ _

/-- The leg `I ⊔ J ⟶ I ⋄ J` of the pushout. -/
noncomputable def sumToFatJoin (I J : SSet.{u}) : I ⨿ J ⟶ SSet.fatJoin I J :=
  pushout.inr _ _

/-- The initial simplicial set has no simplices. -/
theorem isEmpty_initial_obj (n : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj n) :=
  ⟨fun x => PEmpty.elim ((initial.to ((Functor.const _).obj PEmpty.{u + 1})).app n x)⟩

/-- Degenerate case: `∅ ⋄ J ≅ J`; with `I` empty the cylinder is empty and only `J` remains.
Catalogue: ht-def-fat-join. -/
theorem nonempty_fatJoin_initial_iso (J : SSet.{u}) :
    Nonempty (SSet.fatJoin (⊥_ SSet.{u}) J ≅ J) := by
  have hI := isEmpty_initial_obj.{u}
  unfold SSet.fatJoin
  refine ⟨{ hom := pushout.desc (snd _ _ ≫ snd _ _) (coprod.desc (initial.to J) (𝟙 J)) ?_
            inv := coprod.inr ≫ pushout.inr _ _
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · apply coprod.hom_ext <;> ext n x <;> exact (hI n).elim x.1
  · apply pushout.hom_ext
    · ext n x
      exact (hI n).elim x.1
    · apply coprod.hom_ext
      · exact initial.hom_ext _ _
      · simp only [pushout.inr_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
          Category.comp_id]
  · simp only [Category.assoc, pushout.inr_desc, coprod.inr_desc]

/-- The nondegenerate edge `id_[1]` of `𝟚 = Δ[1]`. -/
def idEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- The unique `m`-simplex `∗` of the point `Δ[0]`. -/
def ptSimplex (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj m := SSet.stdSimplex.const 0 0 m

/-- The edge `(∗, id_[1], ∗)` of the cylinder `Δ[0] × 𝟚 × Δ[0]`. -/
def cylEdge : ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⊗ Δ[0]) _⦋1⦌ := (ptSimplex _, idEdge, ptSimplex _)

/-- Orientation: in `Δ[0] ⋄ Δ[0]` the image of the edge `(∗, id_[1], ∗)` runs from `I`'s vertex
to `J`'s: its source (face `δ 1`) is the image of the vertex of `I = Δ[0]` and its target (face
`δ 0`) the image of the vertex of `J = Δ[0]`. Catalogue: ht-def-fat-join. -/
theorem fatJoin_point_point_edge_faces :
    (SSet.fatJoin (Δ[0] : SSet.{u}) Δ[0]).δ 1 ((cylToFatJoin Δ[0] Δ[0]).app _ cylEdge) =
        (coprod.inl ≫ sumToFatJoin (Δ[0] : SSet.{u}) Δ[0]).app _ (ptSimplex (op ⦋0⦌)) ∧
      (SSet.fatJoin (Δ[0] : SSet.{u}) Δ[0]).δ 0 ((cylToFatJoin Δ[0] Δ[0]).app _ cylEdge) =
        (coprod.inr ≫ sumToFatJoin (Δ[0] : SSet.{u}) Δ[0]).app _ (ptSimplex (op ⦋0⦌)) := by
  constructor
  · refine (NatTrans.naturality_apply (cylToFatJoin (Δ[0] : SSet.{u}) Δ[0])
      (SimplexCategory.δ (1 : Fin 2)).op cylEdge).symm.trans ?_
    have e : ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⊗ Δ[0]).map (SimplexCategory.δ (1 : Fin 2)).op cylEdge =
        (cylEnd Δ[0] Δ[0] 0).app _ (ptSimplex _, ptSimplex _) :=
      Prod.ext (by decide) (Prod.ext (by decide) (by decide))
    have h := coprod.inl ≫= pushout.condition
      (f := coprod.desc (cylEnd (Δ[0] : SSet.{u}) Δ[0] 0) (cylEnd Δ[0] Δ[0] 1))
      (g := coprod.map (fst (Δ[0] : SSet.{u}) Δ[0]) (snd Δ[0] Δ[0]))
    rw [coprod.inl_desc_assoc, coprod.inl_map_assoc] at h
    rw [e]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (ptSimplex _, ptSimplex _)) h
  · refine (NatTrans.naturality_apply (cylToFatJoin (Δ[0] : SSet.{u}) Δ[0])
      (SimplexCategory.δ (0 : Fin 2)).op cylEdge).symm.trans ?_
    have e : ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⊗ Δ[0]).map (SimplexCategory.δ (0 : Fin 2)).op cylEdge =
        (cylEnd Δ[0] Δ[0] 1).app _ (ptSimplex _, ptSimplex _) :=
      Prod.ext (by decide) (Prod.ext (by decide) (by decide))
    have h := coprod.inr ≫= pushout.condition
      (f := coprod.desc (cylEnd (Δ[0] : SSet.{u}) Δ[0] 0) (cylEnd Δ[0] Δ[0] 1))
      (g := coprod.map (fst (Δ[0] : SSet.{u}) Δ[0]) (snd Δ[0] Δ[0]))
    rw [coprod.inr_desc_assoc, coprod.inr_map_assoc] at h
    rw [e]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (ptSimplex _, ptSimplex _)) h

/-- `⊡` has exactly four vertices, the corners of the square.
Catalogue: ht-not-commutative-square-indexing-shape. -/
theorem nat_card_squareShape_vertices : Nat.card (SSet.squareShape.{u} _⦋0⦌) = 4 := by
  have e : SSet.squareShape.{u} _⦋0⦌ ≃ Fin 2 × Fin 2 :=
    Equiv.prodCongr SSet.stdSimplex.obj₀Equiv SSet.stdSimplex.obj₀Equiv
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul]

/-- Order-preserving maps are monotone functions. -/
def orderHomEquivSubtype (α β : Type*) [Preorder α] [Preorder β] :
    (α →o β) ≃ {f : α → β // Monotone f} where
  toFun f := ⟨f, f.monotone⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `⊡` has exactly nine 1-simplices: four degenerate ones on the corners and five
nondegenerate edges (the four sides and the diagonal).
Catalogue: ht-not-commutative-square-indexing-shape. -/
theorem nat_card_squareShape_one : Nat.card (SSet.squareShape.{u} _⦋1⦌) = 9 := by
  rw [Nat.card_congr (SSet.prodStdSimplex.objEquiv.trans (orderHomEquivSubtype _ _)),
    Nat.card_eq_fintype_card]
  decide

/-- The diagonal edge `(0,0) → (1,1)` of `⊡`. -/
def diagonal : SSet.squareShape.{u} _⦋1⦌ :=
  SSet.prodStdSimplex.objEquiv.symm ⟨![(0, 0), (1, 1)], by decide⟩

/-- A strictly monotone `Fin 3 → 𝟚 × 𝟚` runs from `(0,0)` to `(1,1)`. -/
theorem strictMono_ends (f : Fin 3 → Fin 2 × Fin 2) (hf : StrictMono f) :
    f 0 = (0, 0) ∧ f 2 = (1, 1) := by
  have key : ∀ g : Fin 3 → Fin 2 × Fin 2, (∀ a b : Fin 3, a < b → g a ≤ g b ∧ g a ≠ g b) →
      g 0 = (0, 0) ∧ g 2 = (1, 1) := by decide
  exact key f fun _ _ h => lt_iff_le_and_ne.1 (hf h)

/-- `⊡` has exactly two nondegenerate 2-simplices, the two triangles of the square, and
both contain the diagonal `(0,0) → (1,1)` as their face `δ 1`.
Catalogue: ht-not-commutative-square-indexing-shape. -/
theorem squareShape_nonDegenerate_two :
    Nat.card (SSet.squareShape.{u}.nonDegenerate 2) = 2 ∧
      ∀ z ∈ SSet.squareShape.{u}.nonDegenerate 2, SSet.squareShape.δ 1 z = diagonal := by
  constructor
  · let e : SSet.squareShape.{u}.nonDegenerate 2 ≃
        {f : Fin 3 → Fin 2 × Fin 2 // ∀ a b : Fin 3, a < b → f a ≤ f b ∧ f a ≠ f b} :=
      (Equiv.subtypeEquiv (p := fun z => z ∈ SSet.squareShape.{u}.nonDegenerate 2)
        (q := fun f : Fin 3 →o Fin 2 × Fin 2 => StrictMono f) SSet.prodStdSimplex.objEquiv
        (fun z => SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv z)).trans
        { toFun f := ⟨f.1, fun _ _ h => lt_iff_le_and_ne.1 (f.2 h)⟩
          invFun f := ⟨⟨f.1, (show StrictMono f.1 from
            fun _ _ h => lt_iff_le_and_ne.2 (f.2 _ _ h)).monotone⟩,
            fun _ _ h => lt_iff_le_and_ne.2 (f.2 _ _ h)⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  · intro z hz
    rw [SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv] at hz
    obtain ⟨h0, h2⟩ := strictMono_ends _ hz
    apply SSet.prodStdSimplex.objEquiv.injective
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact h0
    · exact h2

/-- `⊡` is the cocone `⌜▷ = Λ[2, 0] ⋆ Δ⁰` on the span, the join by which the source
defines the square: the cone point is the corner `(1, 1)` and the span is made of the two sides
leaving `(0, 0)`. The isomorphism goes through the cone written out simplex by simplex.
Catalogue: ht-not-commutative-square-indexing-shape. -/
theorem squareShape_iso_join_span :
    Nonempty (SSet.squareShape.{0} ≅ SSet.join.obj ((Λ[2, 0] : SSet.{0}), Δ[0])) :=
  SSet.SquareCone.square_iso_join

end FatJoin

section Thin

open Bicategory

/-- An associative unital monotone operation on `Bool`. -/
structure BoolMonoid where
  /-- the operation -/
  m : Bool → Bool → Bool
  /-- the unit -/
  e : Bool
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  e_m : ∀ a, m e a = a
  m_e : ∀ a, m a e = a
  mono : ∀ a a' b b', a ≤ a' → b ≤ b' → m a b ≤ m a' b'

/-- `(Bool, &&, true)`. -/
def andM : BoolMonoid := ⟨(· && ·), true, by decide, by decide, by decide, by decide⟩

/-- `(Bool, ||, false)`. -/
def orM : BoolMonoid := ⟨(· || ·), false, by decide, by decide, by decide, by decide⟩

/-- The carrier of the one-object locally thin bicategory of `M`. -/
def TB (_ : BoolMonoid) : Type := Unit

/-- 1-cells are Booleans composed by `M.m`, 2-cells are `≤`. -/
instance (M : BoolMonoid) : Bicategory.{0, 0} (TB M) where
  Hom _ _ := Bool
  id _ := M.e
  comp f g := M.m f g
  homCategory _ _ := inferInstanceAs (Category Bool)
  whiskerLeft _ _ _ η := homOfLE (M.mono _ _ _ _ le_rfl (leOfHom η))
  whiskerRight η _ := homOfLE (M.mono _ _ _ _ (leOfHom η) le_rfl)
  associator f g h := eqToIso (M.assoc f g h)
  leftUnitor f := eqToIso (M.e_m f)
  rightUnitor f := eqToIso (M.m_e f)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The object of `TB M`. -/
def pt (M : BoolMonoid) : TB M := ()

/-- The Boolean `b` as a 1-cell of `TB M`. -/
abbrev cell (M : BoolMonoid) (b : Bool) : pt M ⟶ pt M := b

variable {M : BoolMonoid}

/-- A 2-cell of `TB M` is an inequality of Booleans. -/
theorem le_of_twoCell {x y : TB M} {f g : x ⟶ y} (η : f ⟶ g) : @LE.le Bool _ f g :=
  leOfHom (X := Bool) η

/-- In `TB M`, `t` is an absolute right lifting iff `l ≫ f ≤ h ≫ g` forces
`l ≤ h ≫ t.lift`. -/
theorem rightLift_isAbsKan_iff {f g : pt M ⟶ pt M} (t : RightLift f g) :
    Nonempty t.IsAbsKan ↔ ∀ h l : Bool, M.m l f ≤ M.m h g → l ≤ M.m h t.lift := by
  constructor
  · rintro ⟨H⟩ h l hl
    exact le_of_twoCell ((@H (pt M) h).desc
      (RightLift.mk (f := f) (g := h ≫ g) l (homOfLE (X := Bool) hl)))
  · intro H
    exact ⟨fun {_} h => RightLift.IsKan.mk
      (fun s => CostructuredArrow.homMk
        (homOfLE (X := Bool) (H h s.lift (le_of_twoCell s.hom))) rfl)
      (fun _ _ => CostructuredArrow.hom_ext _ _ rfl)⟩

/-- In `TB M`, `t` is an absolute left lifting iff `h ≫ g ≤ l ≫ f` forces
`h ≫ t.lift ≤ l`. -/
theorem leftLift_isAbsKan_iff {f g : pt M ⟶ pt M} (t : LeftLift f g) :
    Nonempty t.IsAbsKan ↔ ∀ h l : Bool, M.m h g ≤ M.m l f → M.m h t.lift ≤ l := by
  constructor
  · rintro ⟨H⟩ h l hl
    exact le_of_twoCell ((@H (pt M) h).desc
      (LeftLift.mk (f := f) (g := h ≫ g) l (homOfLE (X := Bool) hl)))
  · intro H
    exact ⟨fun {_} h => LeftLift.IsKan.mk
      (fun s => StructuredArrow.homMk
        (homOfLE (X := Bool) (H h s.lift (le_of_twoCell s.hom))) rfl)
      (fun _ _ => StructuredArrow.hom_ext _ _ rfl)⟩

/-- Test (`K = 𝟙`, existence): when `Δ` is the identity, `a` is its own cotensor `a^𝟙`.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem isCotensorOfElement_id (x : pt andM ⟶ pt andM) :
    IsCotensorOfElement (𝟙 (pt andM)) x (RightLift.mk x (𝟙 _)) :=
  (rightLift_isAbsKan_iff _).2 (by cases x <;> decide)

/-- Test (`K = 𝟙`, uniqueness): when `Δ` is the identity, every cotensor `a^𝟙` is `a`.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem IsCotensorOfElement.lift_eq_of_id {x : pt andM ⟶ pt andM}
    {t : RightLift (𝟙 (pt andM)) (x ≫ 𝟙 _)} (ht : IsCotensorOfElement (𝟙 (pt andM)) x t) :
    t.lift = x := by
  show @Eq Bool t.lift x
  have hc : andM.m t.lift true ≤ andM.m x true := le_of_twoCell t.counit
  have hk := (rightLift_isAbsKan_iff t).1 ht true x (by cases x <;> decide)
  revert hc hk
  generalize t.lift = l
  cases x <;> cases l <;> decide

/-- Non-instance: for the collapsing `Δ = false` of `TB (&&)` no element has a cotensor; the
right Kan lifting `true` exists but is not absolute.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem not_isCotensorOfElement_false (x : pt andM ⟶ pt andM)
    (t : RightLift (cell andM false) (x ≫ (cell andM false))) :
    ¬ IsCotensorOfElement (cell andM false) x t := by
  intro ht
  have hk := (rightLift_isAbsKan_iff t).1 ht false true (by cases x <;> decide)
  revert hk
  generalize t.lift = l
  cases l <;> decide

/-- Test (`K = 𝟙`, existence): when `Δ` is the identity, `a` is its own tensor `𝟙 ⊗ a`.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem isTensorOfElement_id (x : pt andM ⟶ pt andM) :
    IsTensorOfElement (𝟙 (pt andM)) x (LeftLift.mk x (𝟙 _)) :=
  (leftLift_isAbsKan_iff _).2 (by cases x <;> decide)

/-- Test (`K = 𝟙`, uniqueness): when `Δ` is the identity, every tensor `𝟙 ⊗ a` is `a`.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem IsTensorOfElement.lift_eq_of_id {x : pt andM ⟶ pt andM}
    {t : LeftLift (𝟙 (pt andM)) (x ≫ 𝟙 _)} (ht : IsTensorOfElement (𝟙 (pt andM)) x t) :
    t.lift = x := by
  show @Eq Bool t.lift x
  have hu : andM.m x true ≤ andM.m t.lift true := le_of_twoCell t.unit
  have hk := (leftLift_isAbsKan_iff t).1 ht true x (by cases x <;> decide)
  revert hu hk
  generalize t.lift = l
  cases x <;> cases l <;> decide

/-- Non-instance: for the absorbing `Δ = true` of `TB (||)` no element has a tensor; the left Kan
lifting `false` exists but is not absolute.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem not_isTensorOfElement_true (x : pt orM ⟶ pt orM)
    (t : LeftLift (cell orM true) (x ≫ (cell orM true))) :
    ¬ IsTensorOfElement (cell orM true) x t := by
  intro ht
  have hk := (leftLift_isAbsKan_iff t).1 ht true false (by cases x <;> decide)
  revert hk
  generalize t.lift = l
  cases l <;> decide

end Thin

section FatJoinToArrow

/-- Orientation: `Δ[0] ⋄ Δ[0]` maps to `𝟚` with the cylinder `Δ[0] × 𝟚 × Δ[0]` projecting to its
middle coordinate, `I = Δ[0]` to the vertex `0` and `J = Δ[0]` to the vertex `1`: `I` is the fibre
over `0`. Fails if `I` is glued to the end `1` of the cylinder. Catalogue: ht-def-fat-join. -/
theorem exists_fatJoin_point_point_to_arrow :
    ∃ f : SSet.fatJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1],
      pushout.inl _ _ ≫ f = snd (Δ[0] : SSet.{u}) (Δ[1] ⊗ Δ[0]) ≫ fst Δ[1] Δ[0] ∧
      pushout.inr _ _ ≫ f = coprod.desc
        (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const ((SSet.stdSimplex.obj₀Equiv (n := 1)).symm 1)) := by
  refine ⟨pushout.desc (snd _ _ ≫ fst _ _) (coprod.desc (SSet.const _) (SSet.const _)) ?_,
    pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
  apply coprod.hom_ext <;>
    simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map_assoc,
      coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc, lift_snd_assoc, lift_fst,
      SSet.comp_const]

end FatJoinToArrow

section BoolSingleObj

open Bicategory CategoryTheory.SemilatticeInf

/-- Non-instance: for the collapsing `Δ = false` of `MonoidalSingleObj Bool` no element has a
cotensor; the right Kan lifting `true` exists but is not absolute.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem not_isCotensorOfElement_bool_false
    (x : MonoidalSingleObj.star Bool ⟶ MonoidalSingleObj.star Bool)
    (t : RightLift (a := MonoidalSingleObj.star Bool) (b := MonoidalSingleObj.star Bool) false
      (CategoryStruct.comp (Z := MonoidalSingleObj.star Bool) x false)) :
    ¬ IsCotensorOfElement (aK := MonoidalSingleObj.star Bool) false x t := by
  rintro ⟨H⟩
  have := leOfHom (X := Bool) ((@H _ false).desc
    (RightLift.mk (a := MonoidalSingleObj.star Bool) (b := MonoidalSingleObj.star Bool)
      (c := MonoidalSingleObj.star Bool) true (homOfLE (X := Bool) (Bool.false_le _))))
  have h₂ : (true : Bool) ≤ false := this
  exact absurd h₂ (by decide)

/-- Non-instance: for `Δ = op false` of `MonoidalSingleObj Boolᵒᵖ` no element has a tensor; the
left Kan lifting `op true` exists but is not absolute.
Catalogue: ht-def-tensor-and-cotensor-copower-and-power. -/
theorem not_isTensorOfElement_boolop_false
    (x : MonoidalSingleObj.star Boolᵒᵖ ⟶ MonoidalSingleObj.star Boolᵒᵖ)
    (t : LeftLift (a := MonoidalSingleObj.star Boolᵒᵖ) (b := MonoidalSingleObj.star Boolᵒᵖ)
      (op false) (CategoryStruct.comp (Z := MonoidalSingleObj.star Boolᵒᵖ) x (op false))) :
    ¬ IsTensorOfElement (aK := MonoidalSingleObj.star Boolᵒᵖ) (op false) x t := by
  rintro ⟨H⟩
  have := leOfHom (X := Bool) ((@H _ (op false)).desc
    (LeftLift.mk (a := MonoidalSingleObj.star Boolᵒᵖ) (b := MonoidalSingleObj.star Boolᵒᵖ)
      (c := MonoidalSingleObj.star Boolᵒᵖ) (op true)
      (homOfLE (X := Bool) (Bool.false_le _)).op)).unop
  have h₂ : (true : Bool) ≤ false := this
  exact absurd h₂ (by decide)

end BoolSingleObj

end LimitsSanity

end Scopes
