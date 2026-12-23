/-
The value of the edge in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.EdgeSections
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.HandleValue

/-!
# The value of the edge

The bands of the edge are the vertex on the line of `N`, a twisted cup of `M`, the vertex on the
line of `M`, the twisted cap of `M` and the pairing. For a symmetric algebra their composite is
the edge `cutProjection` between the two lines.

## Main results

* `DefectTQFT.FrobeniusNetwork.coaction_comp_pairing`: a vertex and a pairing act.
* `DefectTQFT.FRS.edge_bands`: the composite of the bands.
* `DefectTQFT.FRS.presentedVal_edgeDrawing`: the value.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB TangleB.RibbonCat Autonomous
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue cutProjection coaction
  pairing)
open scoped ContDiff Topology ModObj

universe v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  (N : C) [ModObj A N]

/-- A vertex whose leg is paired with another `A` acts by it. -/
theorem coaction_comp_pairing :
    A ◁ coaction A N ≫ (α_ A A N).inv ≫ pairing A ▷ N ≫ (λ_ N).hom = γ[A, N] := by
  calc A ◁ coaction A N ≫ (α_ A A N).inv ≫ pairing A ▷ N ≫ (λ_ N).hom
      = 𝟙 _ ⊗≫ A ◁ copairing A ▷ N ⊗≫ ((A ⊗ A) ◁ γ[A, N] ≫ pairing A ▷ N) ⊗≫ 𝟙 _ := by
        rw [coaction]
        monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A) ▷ N ⊗≫ γ[A, N] := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [whiskerLeft_copairing_pairing]
        monoidal

end DefectTQFT.FrobeniusNetwork

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A M N : C} [FrobeniusObj A] [ModObj A M] [ModObj A N]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The composite of the bands of the edge. -/
theorem edge_bands (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    listWhiskerLeft signedObj [(M, false)] ((appIso signedObj [(N, true)] []).hom ≫
        ((tensorListIso signedObj [(N, true)]).inv ≫ coaction A N ≫
          (tensorListIso signedObj [(A, true), (N, true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(A, true), (N, true)] []).inv) ≫
      ((appIso signedObj [] [(M, false), (A, true), (N, true)]).hom ≫
        (valuation θ M).gen (.cup false) ▷ listObj signedObj [(M, false), (A, true), (N, true)] ≫
          (appIso signedObj [(M, false), (M, true)] [(M, false), (A, true), (N, true)]).inv) ≫
      listWhiskerLeft signedObj [(M, false)]
        ((appIso signedObj [(M, true)] [(M, false), (A, true), (N, true)]).hom ≫
          ((tensorListIso signedObj [(M, true)]).inv ≫ coaction A M ≫
            (tensorListIso signedObj [(A, true), (M, true)]).hom) ▷
              listObj signedObj [(M, false), (A, true), (N, true)] ≫
            (appIso signedObj [(A, true), (M, true)] [(M, false), (A, true), (N, true)]).inv) ≫
      listWhiskerLeft signedObj [(M, false), (A, true)]
        ((appIso signedObj [(M, true), (M, false)] [(A, true), (N, true)]).hom ≫
          (valuation θ M).gen (.cap false) ▷ listObj signedObj [(A, true), (N, true)] ≫
            (appIso signedObj [] [(A, true), (N, true)]).inv) ≫
      listWhiskerLeft signedObj [(M, false)]
        ((appIso signedObj [(A, true), (A, true)] [(N, true)]).hom ≫
          ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ pairing A ≫
            (tensorListIso signedObj []).hom) ▷ listObj signedObj [(N, true)] ≫
            (appIso signedObj [] [(N, true)]).inv) =
      (Mᘁ : C) ◁ (ρ_ N).hom ≫ cutProjection A N M ≫ (Mᘁ : C) ◁ (ρ_ N).inv := by
  let _ := TensorCat.twistedPairing θ M
  have hη : (valuation θ M).gen (.cup false) = η_ (Mᘁ : C) M ≫ (Mᘁ : C) ◁ (ρ_ _).inv := rfl
  have hε : (valuation θ M).gen (.cap false) = M ◁ (ρ_ _).hom ≫ ε_ (Mᘁ : C) M := rfl
  have e2 : ∀ p q : C × Bool, (tensorListIso signedObj [p, q]).inv =
      signedObj p ◁ (ρ_ (signedObj q)).hom := fun p q => by
    show (signedObj p ◁ (signedObj q ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (signedObj q)).hom)) ≫ 𝟙 _ = _
    simp
  have e2' : ∀ p q : C × Bool, (tensorListIso signedObj [p, q]).hom =
      signedObj p ◁ (ρ_ (signedObj q)).inv := fun p q => by
    show 𝟙 _ ≫ signedObj p ◁ ((ρ_ (signedObj q)).inv ≫ signedObj q ◁ 𝟙 (𝟙_ C)) = _
    simp
  set ev := (α_ M (Mᘁ : C) N).inv ≫ ε_ (Mᘁ : C) M ▷ N ≫ (λ_ N).hom
  have key : M ◁ cutProjection A N M ≫ ev =
      coaction A M ▷ ((Mᘁ : C) ⊗ N) ≫ (α_ A M _).hom ≫ A ◁ ev ≫ A ◁ coaction A N ≫
        (α_ A A N).inv ≫ pairing A ▷ N ≫ (λ_ N).hom := by
    rw [FrobeniusNetwork.coaction_comp_pairing]
    exact FrobeniusNetwork.whiskerLeft_cutProjection_comp_evaluation A hθ hs
  have e1 : ∀ p : C × Bool, (tensorListIso signedObj [p]).inv = (ρ_ (signedObj p)).hom :=
    fun p => by
      show (signedObj p ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ (signedObj p)).hom = _
      simp
  rw [hη, hε, e1, e1, e2, e2', e2', tensorListIso_nil]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append, List.map_nil,
    tensorList]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (Mᘁ : C) ◁ coaction A N ≫
          η_ (Mᘁ : C) M ▷ ((Mᘁ : C) ⊗ A ⊗ N)) ⊗≫
        (Mᘁ : C) ◁ coaction A M ▷ ((Mᘁ : C) ⊗ A ⊗ N) ⊗≫
        ((Mᘁ : C) ⊗ A) ◁ ε_ (Mᘁ : C) M ▷ (A ⊗ N) ⊗≫ (Mᘁ : C) ◁ pairing A ▷ N ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (Mᘁ : C) M ▷ ((Mᘁ : C) ⊗ N) ⊗≫
        (Mᘁ : C) ◁ (M ◁ (Mᘁ : C) ◁ coaction A N ≫ coaction A M ▷ ((Mᘁ : C) ⊗ A ⊗ N)) ⊗≫
        ((Mᘁ : C) ⊗ A) ◁ ε_ (Mᘁ : C) M ▷ (A ⊗ N) ⊗≫ (Mᘁ : C) ◁ pairing A ▷ N ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (Mᘁ : C) M ▷ ((Mᘁ : C) ⊗ N) ⊗≫
        (Mᘁ : C) ◁ coaction A M ▷ ((Mᘁ : C) ⊗ N) ⊗≫
        ((Mᘁ : C) ⊗ A) ◁ ((M ⊗ (Mᘁ : C)) ◁ coaction A N ≫ ε_ (Mᘁ : C) M ▷ (A ⊗ N)) ⊗≫
        (Mᘁ : C) ◁ pairing A ▷ N ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (Mᘁ : C) M ▷ ((Mᘁ : C) ⊗ N) ⊗≫
        (Mᘁ : C) ◁ (coaction A M ▷ ((Mᘁ : C) ⊗ N) ≫ (α_ A M _).hom ≫ A ◁ ev ≫
          A ◁ coaction A N ≫ (α_ A A N).inv ≫ pairing A ▷ N ≫ (λ_ N).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [ev]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Mᘁ : C) M ▷ ((Mᘁ : C) ⊗ N) ≫
        ((Mᘁ : C) ⊗ M) ◁ cutProjection A N M) ⊗≫ (Mᘁ : C) ◁ ev ⊗≫ 𝟙 _ := by
        rw [← key]
        monoidal
    _ = 𝟙 _ ⊗≫ cutProjection A N M ⊗≫
        ((η_ (Mᘁ : C) M ▷ (Mᘁ : C) ≫ (α_ _ _ _).hom ≫ (Mᘁ : C) ◁ ε_ (Mᘁ : C) M)) ▷ N ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
        simp only [ev]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

/-- **The value of the edge**: the edge between the two lines. -/
theorem presentedVal_edgeDrawing (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    (edgeDrawing (coaction A M) (coaction A N) (pairing A)).presentedVal hθ
        (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (stripIso M N).hom ≫ cutProjection A N M ≫ (stripIso M N).inv := by
  set D := edgeDrawing (coaction A M) (coaction A N) (pairing A)
  have G := edgeDrawing_isGridDrawing (coaction A M) (coaction A N) (pairing A)
  have hA := isCentred_stripEnds M N
  obtain ⟨cut10, Z10, hZ10⟩ := exists_edgeSection_ten (coaction A M) (coaction A N) (pairing A)
  obtain ⟨cut14, Z14, hZ14⟩ :=
    exists_edgeSection_fourteen (coaction A M) (coaction A N) (pairing A)
  obtain ⟨cut19, Z19, hZ19⟩ :=
    exists_edgeSection_nineteen (coaction A M) (coaction A N) (pairing A)
  obtain ⟨cut25, Z25, hZ25⟩ :=
    exists_edgeSection_twentyFive (coaction A M) (coaction A N) (pairing A)
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : (stripEnds M N).toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : (stripEnds M N).toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T10, hT10⟩ := D.exists_piece cut0 cut10 le_rfl (by norm_num) (by norm_num) sec0 hZ10.2.1
  obtain ⟨T14, hT14⟩ := D.exists_piece cut10 cut14 (by norm_num) (by norm_num) (by norm_num)
    hZ10.2.1 hZ14.2.1
  obtain ⟨T19, hT19⟩ := D.exists_piece cut14 cut19 (by norm_num) (by norm_num) (by norm_num)
    hZ14.2.1 hZ19.2.1
  obtain ⟨T25, hT25⟩ := D.exists_piece cut19 cut25 (by norm_num) (by norm_num) (by norm_num)
    hZ19.2.1 hZ25.2.1
  obtain ⟨T40, hT40⟩ := D.exists_piece cut25 cut1 (by norm_num) (by norm_num) le_rfl hZ25.2.1 sec1
  obtain ⟨S14, hS14⟩ := D.exists_piece cut0 cut14 le_rfl (by norm_num) (by norm_num) sec0 hZ14.2.1
  obtain ⟨S19, hS19⟩ := D.exists_piece cut0 cut19 le_rfl (by norm_num) (by norm_num) sec0 hZ19.2.1
  obtain ⟨S25, hS25⟩ := D.exists_piece cut0 cut25 le_rfl (by norm_num) (by norm_num) sec0 hZ25.2.1
  obtain ⟨xs10, hxs10, hl10, hlab10, w10⟩ := hZ10.2.2
  obtain ⟨xs19, hxs19, hl19, hlab19, w19⟩ := hZ19.2.2
  obtain ⟨xs25, hxs25, hl25, hlab25, w25⟩ := hZ25.2.2
  have w14 := hZ14.2.2.choose_spec.2.2.2
  have wA := colWord_stripEnds M N
  have hmono : ∀ a b : ℝ, (80 / 7 < a ∨ b < 80 / 7) → (150 / 7 < a ∨ b < 150 / 7) →
      ∀ r : Fin 6, ∀ s ∈ Icc (0 : ℝ) 1, edgeHeight r s ∈ Icc a b → deriv (edgeHeight r) s ≠ 0 := by
    intro a b h₁ h₂ r s _ hab hd
    rcases edge_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
    · rcases h₁ with h₁ | h₁ <;> linarith [hab.1, hab.2]
    · rcases h₂ with h₂ | h₂ <;> linarith [hab.1, hab.2]
  have v10 := G.value_coupon hθ (T := T10) (a := 0) (b := 21 / 2) (by simpa using hT10)
    (hmono _ _ (Or.inr (by norm_num)) (Or.inr (by norm_num)))
    (0 : Fin 3) (by norm_num [edgeBox])
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> first | exact Or.inl rfl | norm_num [edgeBox])
    hA hZ10.1 true hxs10 hl10 hlab10
    (p₀ := ((2 : Fin 6), false)) (ps := [((1 : Fin 6), false)]) rfl
    [(M, false)] [(N, true)] [(A, true), (N, true)] []
    (Diagram.index_of_label (l := [(5 : Fin 6), 2, 1]) (x := 2) (n := 1) (by decide))
    rfl rfl wA w10 (coaction A N) rfl
  have v14 := G.value_cup hθ (T := T14) hT14 (by norm_num)
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [edgeBox])
    (G.hasOneHorizontal (r₀ := (3 : Fin 6)) (s₀ := 5 / 7) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 6, _
        intro r s _ hab hd
        rcases edge_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
        · exact ⟨rfl, rfl⟩
        · linarith [hab.2]))
    hZ10.1 hZ14 [] [(M, false), (A, true), (N, true)] M false w10 w14
    (Diagram.index_of_pair (l := [(3 : Fin 6), 3, 5, 2, 1]) (n := 0) (by decide))
  have v19 := G.value_coupon hθ (T := T19) hT19
    (hmono _ _ (Or.inl (by norm_num)) (Or.inr (by norm_num)))
    (1 : Fin 3) (by norm_num [edgeBox])
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> first | exact Or.inl rfl | norm_num [edgeBox])
    hZ14.1 hZ19.1 true hxs19 hl19 hlab19
    (p₀ := ((4 : Fin 6), false)) (ps := [((5 : Fin 6), false)]) rfl
    [(M, false)] [(M, true)] [(A, true), (M, true)] [(M, false), (A, true), (N, true)]
    (Diagram.index_of_label (l := [(3 : Fin 6), 4, 5, 5, 2, 1]) (x := 4) (n := 1) (by decide))
    rfl rfl w14 w19 (coaction A M) rfl
  have v25 := G.value_cap hθ (T := T25) hT25 (by norm_num)
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [edgeBox])
    (G.hasOneHorizontal (r₀ := (5 : Fin 6)) (s₀ := 2 / 7) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 6, _
        intro r s _ hab hd
        rcases edge_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
        · linarith [hab.1]
        · exact ⟨rfl, rfl⟩))
    hZ19 hZ25.1 [(M, false), (A, true)] [(A, true), (N, true)] M false w19 w25
    (Diagram.index_of_pair (l := [(3 : Fin 6), 4, 5, 5, 2, 1]) (n := 2) (by decide))
  have v40 := G.value_coupon hθ (T := T40) (a := 25) (b := 40) (by simpa using hT40)
    (hmono _ _ (Or.inl (by norm_num)) (Or.inl (by norm_num)))
    (2 : Fin 3) (by norm_num [edgeBox])
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> first | exact Or.inl rfl | norm_num [edgeBox])
    hZ25.1 hA false hxs25 hl25 hlab25
    (p₀ := ((4 : Fin 6), true)) (ps := [((2 : Fin 6), true)]) rfl
    [(M, false)] [(A, true), (A, true)] [] [(N, true)]
    (Diagram.index_of_label (l := [(3 : Fin 6), 4, 2, 1]) (x := 4) (n := 1) (by decide))
    rfl rfl w25 wA (pairing A) rfl
  have hv : planarValue hθ D hA hA = (castIso signedObj wA).hom ≫
      ((Mᘁ : C) ◁ (ρ_ N).hom ≫ cutProjection A N M ≫ (Mᘁ : C) ◁ (ρ_ N).inv) ≫
        (castIso signedObj wA).inv := by
    rw [planarValue_glue hθ (b := 25 / 40) (by norm_num) (by norm_num) hS25 hT40 hD hA hZ25.1 hA,
      planarValue_glue hθ (b := 19 / 40) (by norm_num) (by norm_num) hS19 hT25 hS25 hA hZ19.1
        hZ25.1,
      planarValue_glue hθ (b := 14 / 40) (by norm_num) (by norm_num) hS14 hT19 hS19 hA hZ14.1
        hZ19.1,
      planarValue_glue hθ (b := 21 / 2 / 40) (by norm_num) (by norm_num) hT10 hT14 hS14 hA hZ10.1
        hZ14.1,
      v10, v14, v19, v25, v40]
    have key : ∀ {a a₁ a₂ a₃ a₄ b b₁ b₂ b₃ b₄ : C} (i : a ≅ b) (i₁ : a₁ ≅ b₁) (i₂ : a₂ ≅ b₂)
        (i₃ : a₃ ≅ b₃) (i₄ : a₄ ≅ b₄) (x₁ : b ⟶ b₁) (x₂ : b₁ ⟶ b₂) (x₃ : b₂ ⟶ b₃)
        (x₄ : b₃ ⟶ b₄) (x₅ : b₄ ⟶ b),
        ((((i.hom ≫ x₁ ≫ i₁.inv) ≫ i₁.hom ≫ x₂ ≫ i₂.inv) ≫ i₂.hom ≫ x₃ ≫ i₃.inv) ≫
          i₃.hom ≫ x₄ ≫ i₄.inv) ≫ i₄.hom ≫ x₅ ≫ i.inv =
        i.hom ≫ (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅) ≫ i.inv := by
      intros
      simp
    exact (key _ _ _ _ _ _ _ _ _ _).trans
      (congrArg (fun x => (castIso signedObj wA).hom ≫ x ≫ (castIso signedObj wA).inv)
        (edge_bands hθ hs))
  exact eq_stripIso_conj hθ D _ hv

end DefectTQFT.FRS

end
