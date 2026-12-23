import Canon.AlgebraicTopology.Quasicategory.JoinSlice

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr inl_comp_tensorHom
  inr_comp_tensorHom)

namespace SSet.WideningHornSliceOver

/-- `X` trivially augmented (by the terminal set), as a presheaf on `Δ₊` (as in the module). -/
noncomputable abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- The unique map `b ⟶ [0]` of `Δ₊`. -/
def toZero (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  match b with
  | WithInitial.of y => (SimplexCategory.const y ⦋0⦌ 0 : y ⟶ ⦋0⦌)
  | WithInitial.star => WithInitial.starInitial.to _

/-- `[0]` is terminal in `Δ₊`. -/
instance subsingleton_toZero (b : AugmentedSimplexCategory) :
    Subsingleton (b ⟶ WithInitial.of ⦋0⦌) := by
  cases b
  · exact inferInstanceAs (Subsingleton (_ ⟶ ⦋0⦌))
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The vertex of `Δ⁰`. -/
def pt0 : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- `[0] ↪ [0] ⊗ [0] = [1]` on the right is `δ 0`. -/
lemma inr_zero : (inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
    SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- `[0] ↪ [0] ⊗ [0] = [1]` on the left is `δ 1`. -/
lemma inl_zero : (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
    SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- An edge of `C`, as a simplex of `C` trivially augmented at `[0] ⊗ [0] = [1]`. -/
def asJoinEdge {C : SSet.{u}} (e : C _⦋1⦌) :
    (aug C).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌)) := e

/-- The cone `Δ⁰ ⋆ Δ⁰ = Δ¹ ⟶ C` on `κ_x` given by an edge `e` with target `x`: a vertex of
`C/x`. -/
noncomputable def ofEdgeOver {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 0 e = x) :
    (sliceOverVertex x) _⦋0⦌ :=
  let η : aug Δ[0] ⟶ (tensorLeft (WithInitial.of ⦋0⦌)).op ⋙ aug C :=
    { app b := ↾fun _ ↦ (aug C).map ((WithInitial.of ⦋0⦌) ◁ toZero b.unop).op (asJoinEdge e)
      naturality b b' g := by
        ext σ
        change (aug C).map ((WithInitial.of ⦋0⦌) ◁ toZero b'.unop).op (asJoinEdge e) =
          (aug C).map ((WithInitial.of ⦋0⦌) ◁ g.unop).op
          ((aug C).map ((WithInitial.of ⦋0⦌) ◁ toZero b.unop).op (asJoinEdge e))
        have key : (WithInitial.of ⦋0⦌) ◁ toZero b'.unop =
            (WithInitial.of ⦋0⦌) ◁ g.unop ≫ (WithInitial.of ⦋0⦌) ◁ toZero b.unop := by
          rw [← MonoidalCategory.whiskerLeft_comp, Subsingleton.elim (g.unop ≫ _) _]
        rw [key, op_comp, Functor.map_comp_apply] }
  ⟨η, by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change (aug C).map (inr (WithInitial.of ⦋0⦌) (WithInitial.of y)).op
        ((aug C).map ((WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of y)).op (asJoinEdge e)) = _
      have key : inr (WithInitial.of ⦋0⦌) (WithInitial.of y) ≫
          (WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of y) =
            toZero (WithInitial.of y) ≫ inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
        rw [← id_tensorHom, inr_comp_tensorHom]
      rw [← Functor.map_comp_apply, ← op_comp, key, op_comp, Functor.map_comp_apply]
      change C.map _ (C.map (inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌).op e) =
        C.map _ x
      have he' : C.map (SimplexCategory.δ 0).op e = x := he
      rw [inr_zero]
      exact congrArg (fun w ↦ C.map (SimplexCategory.const y ⦋0⦌ 0).op w) he'⟩

/-- The cocone `Δ⁰ ⋆ Δ⁰ = Δ¹ ⟶ C` under `κ_x` given by an edge `e` with source `x`: a vertex of
`C_{x/}`. -/
noncomputable def ofEdgeUnder {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 1 e = x) :
    (sliceUnderVertex x) _⦋0⦌ :=
  let η : aug Δ[0] ⟶ ((curriedTensor _).flip.obj (WithInitial.of ⦋0⦌)).op ⋙ aug C :=
    { app b := ↾fun _ ↦ (aug C).map (toZero b.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e)
      naturality b b' g := by
        ext σ
        change (aug C).map (toZero b'.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e) =
          (aug C).map (g.unop ▷ (WithInitial.of ⦋0⦌)).op
          ((aug C).map (toZero b.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e))
        have key : toZero b'.unop ▷ (WithInitial.of ⦋0⦌) =
            g.unop ▷ (WithInitial.of ⦋0⦌) ≫ toZero b.unop ▷ (WithInitial.of ⦋0⦌) := by
          rw [← MonoidalCategory.comp_whiskerRight, Subsingleton.elim (g.unop ≫ _) _]
        rw [key, op_comp, Functor.map_comp_apply] }
  ⟨η, by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change (aug C).map (inl (WithInitial.of y) (WithInitial.of ⦋0⦌)).op
        ((aug C).map (toZero (WithInitial.of y) ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e)) = _
      have key : inl (WithInitial.of y) (WithInitial.of ⦋0⦌) ≫
          toZero (WithInitial.of y) ▷ (WithInitial.of ⦋0⦌) =
            toZero (WithInitial.of y) ≫ inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
        rw [← tensorHom_id, inl_comp_tensorHom]
      rw [← Functor.map_comp_apply, ← op_comp, key, op_comp, Functor.map_comp_apply]
      change C.map _ (C.map (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌).op e) =
        C.map _ x
      have he' : C.map (SimplexCategory.δ 1).op e = x := he
      rw [inl_zero]
      exact congrArg (fun w ↦ C.map (SimplexCategory.const y ⦋0⦌ 0).op w) he'⟩

/-- The leg of `ofEdgeOver x e he` is `e`. -/
lemma ofEdgeOver_leg {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 0 e = x) :
    ((ofEdgeOver x e he).1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) = e := by
  change (aug C).map ((WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of ⦋0⦌)).op e = e
  rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.whiskerLeft_id, op_id,
    (aug C).map_id]
  rfl

/-- The leg of `ofEdgeUnder x e he` is `e`. -/
lemma ofEdgeUnder_leg {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 1 e = x) :
    ((ofEdgeUnder x e he).1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) = e := by
  change (aug C).map (toZero (WithInitial.of ⦋0⦌) ▷ (WithInitial.of ⦋0⦌)).op e = e
  rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.id_whiskerRight, op_id,
    (aug C).map_id]
  rfl

/-- The vertex `k` of the inner horn `Λ[2, 1]`. -/
def hornVertex (k : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := horn.const 0 1 k (op ⦋0⦌)

/-- The edge `0 → 1` of `Λ[2, 1]` (non-degenerate). -/
def hornEdge₀₁ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := horn.edge 2 1 0 1 (by decide) (by decide)

/-- The edge `1 → 2` of `Λ[2, 1]` (non-degenerate). -/
def hornEdge₁₂ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := horn.edge 2 1 1 2 (by decide) (by decide)

lemma δ_zero_hornEdge₀₁ : (Λ[2, 1] : SSet.{u}).δ 0 hornEdge₀₁ = hornVertex 1 :=
  Subtype.ext (by ext i; fin_cases i; rfl)

lemma δ_one_hornEdge₁₂ : (Λ[2, 1] : SSet.{u}).δ 1 hornEdge₁₂ = hornVertex 1 :=
  Subtype.ext (by ext i; fin_cases i; rfl)

/-- The two edges are non-degenerate: their ends differ. -/
lemma hornEdge_ends_ne :
    (Λ[2, 1] : SSet.{u}).δ 1 hornEdge₀₁ ≠ (Λ[2, 1] : SSet.{u}).δ 0 hornEdge₀₁ ∧
      (Λ[2, 1] : SSet.{u}).δ 1 hornEdge₁₂ ≠ (Λ[2, 1] : SSet.{u}).δ 0 hornEdge₁₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun s : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (s.1 : Δ[2] _⦋0⦌) 0) h
    exact absurd this (by decide)
  · have := congrArg (fun s : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (s.1 : Δ[2] _⦋0⦌) 0) h
    exact absurd this (by decide)

end SSet.WideningHornSliceOver

namespace SSet.WideningHornSliceOver

/-- Widening, the instance: at `C = Λ[2, 1]` (not a quasi-category) and `p = κ_1 : Δ⁰ ⟶ C`, the
slice `C/p` (`SSet.sliceOver`) has a vertex whose leg is the non-degenerate edge `0 → 1`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem exists_sliceOver_horn_leg :
    ∃ v : (sliceOver (const (hornVertex.{u} 1) : Δ[0] ⟶ (Λ[2, 1] : SSet.{u}))) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : (Λ[2, 1] : SSet.{u}) _⦋1⦌) = hornEdge₀₁ :=
  ⟨ofEdgeOver _ _ δ_zero_hornEdge₀₁, ofEdgeOver_leg _ _ _⟩

/-- Widening, the instance: in `C = Λ[2, 1]` (not a quasi-category) the slice `C/x` over the
vertex `x = 1` (`SSet.sliceOverVertex`) has a vertex whose leg is the edge `0 → 1`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem exists_sliceOverVertex_horn_leg :
    ∃ v : (sliceOverVertex (hornVertex.{u} 1)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : (Λ[2, 1] : SSet.{u}) _⦋1⦌) = hornEdge₀₁ :=
  ⟨ofEdgeOver _ _ δ_zero_hornEdge₀₁, ofEdgeOver_leg _ _ _⟩

/-- Widening, the instance: in `C = Λ[2, 1]` (not a quasi-category) the slice `C_{x/}` under the
vertex `x = 1` (`SSet.sliceUnderVertex`) has a vertex whose leg is the edge `1 → 2`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem exists_sliceUnderVertex_horn_leg :
    ∃ v : (sliceUnderVertex (hornVertex.{u} 1)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : (Λ[2, 1] : SSet.{u}) _⦋1⦌) = hornEdge₁₂ :=
  ⟨ofEdgeUnder _ _ δ_one_hornEdge₁₂, ofEdgeUnder_leg _ _ _⟩

/-- The source's assumption fails at the instance: the inner horn `Λ[2, 1]` is not a
quasi-category. A filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]` over `Δ[2]` would send the top
simplex of `Δ[2]` to a `2`-simplex of `Λ[2, 1]` with all three vertices, and `Λ[2, 1]` has none. -/
theorem not_quasicategory_horn₂₁ : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let top : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ top).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f top ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f top) = ⟨_, hm⟩ :=
      (congr_arg (fun t ↦ t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f top).symm.trans h1)
  refine (σ.app _ top).2 (Set.eq_univ_of_forall fun j ↦ Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The witness whole: at the one instance `C = Λ[2, 1]`, `x = 1`, the slices `C/x` and `C_{x/}`
have vertices whose legs are the edges `0 → 1` and `1 → 2` (their ends differ: `hornEdge_ends_ne`),
and `C` is not a quasi-category.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem widening_witness :
    (∃ v : (sliceOverVertex (hornVertex.{u} 1)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : (Λ[2, 1] : SSet.{u}) _⦋1⦌) = hornEdge₀₁) ∧
    (∃ v : (sliceUnderVertex (hornVertex.{u} 1)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : (Λ[2, 1] : SSet.{u}) _⦋1⦌) = hornEdge₁₂) ∧
    ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨exists_sliceOverVertex_horn_leg, exists_sliceUnderVertex_horn_leg, not_quasicategory_horn₂₁⟩

end SSet.WideningHornSliceOver
