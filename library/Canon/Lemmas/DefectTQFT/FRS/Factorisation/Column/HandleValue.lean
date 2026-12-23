/-
The value of the handle in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.HandleSections

/-!
# The value of the handle

The bands of the handle are a cup of `U'`, the lower field, a cap of `M`, the middle coupon, a
twisted cup of `M` and the upper field. Their composite is the bend of the lower field, the
colour of the middle and the bend of the upper field by the duality of the twist.

## Main results

* `DefectTQFT.FrobeniusNetwork.planarValue_of_singleton`: a value between rows of one point.
* `DefectTQFT.FRS.eq_stripIso_conj`: values between words and between objects.
* `DefectTQFT.FRS.handle_bands`: the composite of the bands.
* `DefectTQFT.FRS.planarValue_handleDrawing`: the value between the words.
* `DefectTQFT.FRS.presentedVal_handleDrawing`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue upperBend lowerBend)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C}

/-- The value between rows of one point is the morphism between their colours. -/
theorem planarValue_of_singleton (hθ : TensorCat.IsRibbon θ) (D : Diagram X Y) (hX : X.IsCentred)
    (hY : Y.IsCentred) {p q : C × Bool} (eX : X.colWord = [p]) (eY : Y.colWord = [q])
    (g : signedObj p ⟶ signedObj q)
    (hg : Arrow.mk (D.presentedVal hθ hX hY) = Arrow.mk g) :
    planarValue hθ D hX hY = (castIso signedObj eX).hom ≫ (ρ_ (signedObj p)).hom ≫ g ≫
      (ρ_ (signedObj q)).inv ≫ (castIso signedObj eY).inv := by
  have key : ∀ {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}, Arrow.mk f = Arrow.mk f' →
      ∃ (e : P = P') (e' : Q = Q'), f = eqToHom e ≫ f' ≫ eqToHom e'.symm := by
    intro P Q P' Q' f f' h
    obtain ⟨rfl, rfl⟩ : P = P' ∧ Q = Q' :=
      ⟨congrArg Comma.left h, congrArg Comma.right h⟩
    exact ⟨rfl, rfl, by simpa using Arrow.mk_injective _ _ h⟩
  obtain ⟨e, e', hval⟩ := key hg
  have key' : ∀ (Z : Boundary C) (z : C × Bool) (eZ : Z.colWord = [z])
      (e : Z.evalObj = signedObj z),
      Z.evalObjIso.hom ≫ (castIso signedObj eZ).hom = eqToHom e ≫ (ρ_ (signedObj z)).inv := by
    intro Z z eZ e
    have := Boundary.tensorListIso_of_eq_singleton signedObj Z.map_ptObj_pointList eZ e
    simpa [Boundary.evalObjIso] using this
  have hY' : Y.evalObjIso.hom =
      eqToHom e' ≫ (ρ_ (signedObj q)).inv ≫ (castIso signedObj eY).inv := by
    rw [← Category.assoc, ← key' Y q eY e', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hX' : X.evalObjIso.inv =
      (castIso signedObj eX).hom ≫ (ρ_ (signedObj p)).hom ≫ eqToHom e.symm := by
    have h := key' X p eX e
    rw [← cancel_epi X.evalObjIso.hom, Iso.hom_inv_id, reassoc_of% h]
    simp
  rw [planarValue, hval, hX', hY']
  simp

end DefectTQFT.FrobeniusNetwork

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {M N U U' : C} (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N)

/-- The two ends of the column as a product of the two lines. -/
def stripIso (M N : C) : (stripEnds M N).evalObj ≅ (Mᘁ : C) ⊗ N :=
  (stripEnds M N).evalObjIso ≪≫ castIso signedObj (colWord_stripEnds M N) ≪≫
    whiskerLeftIso (Mᘁ : C) (ρ_ N)

/-- A value between the words of the ends, as a value between the objects of the ends. -/
theorem eq_stripIso_conj (hθ : TensorCat.IsRibbon θ) (D : Diagram (stripEnds M N) (stripEnds M N))
    (x : (Mᘁ : C) ⊗ N ⟶ (Mᘁ : C) ⊗ N)
    (hx : planarValue hθ D (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (castIso signedObj (colWord_stripEnds M N)).hom ≫
        ((Mᘁ : C) ◁ (ρ_ N).hom ≫ x ≫ (Mᘁ : C) ◁ (ρ_ N).inv) ≫
        (castIso signedObj (colWord_stripEnds M N)).inv) :
    D.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (stripIso M N).hom ≫ x ≫ (stripIso M N).inv := by
  have key : ∀ {a b c d : C} (i : a ≅ b) (j : b ≅ c) (l : c ≅ d) (x : d ⟶ d) (P : a ⟶ a),
      i.inv ≫ P ≫ i.hom = j.hom ≫ (l.hom ≫ x ≫ l.inv) ≫ j.inv →
        P = (i ≪≫ j ≪≫ l).hom ≫ x ≫ (i ≪≫ j ≪≫ l).inv := by
    intro a b c d i j l x P h
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
    simp [h]
  exact key _ _ (whiskerLeftIso (Mᘁ : C) (ρ_ N)) _ _ hx

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

variable (θ) in
/-- The composite of the bands of the handle. -/
theorem handle_bands :
    listWhiskerLeft signedObj [(M, false), (N, true)] ((appIso signedObj [] []).hom ≫
      (valuation θ U').gen (.cup true) ▷ listObj signedObj [] ≫
        (appIso signedObj [(U', true), (U', false)] []).inv) ≫
    listWhiskerLeft signedObj [(M, false)]
      ((appIso signedObj [(N, true), (U', true)] [(U', false)]).hom ≫
        ((tensorListIso signedObj [(N, true), (U', true)]).inv ≫ f' ≫
          (tensorListIso signedObj [(M, true)]).hom) ▷ listObj signedObj [(U', false)] ≫
          (appIso signedObj [(M, true)] [(U', false)]).inv) ≫
    ((appIso signedObj [(M, false), (M, true)] [(U', false)]).hom ≫
      (valuation θ M).gen (.cap true) ▷ listObj signedObj [(U', false)] ≫
        (appIso signedObj [] [(U', false)]).inv) ≫
    ((ρ_ (signedObj (U', false))).hom ≫ h ≫ (ρ_ (signedObj (U, true))).inv) ≫
    ((appIso signedObj [] [(U, true)]).hom ≫
      (valuation θ M).gen (.cup false) ▷ listObj signedObj [(U, true)] ≫
        (appIso signedObj [(M, false), (M, true)] [(U, true)]).inv) ≫
    listWhiskerLeft signedObj [(M, false)]
      ((appIso signedObj [(M, true), (U, true)] []).hom ≫
        ((tensorListIso signedObj [(M, true), (U, true)]).inv ≫ f ≫
          (tensorListIso signedObj [(N, true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(N, true)] []).inv) =
      (Mᘁ : C) ◁ (ρ_ N).hom ≫ (upperBend k N M U' f' ≫ h ≫ lowerBend k θ N M U f) ≫
        (Mᘁ : C) ◁ (ρ_ N).inv := by
  have hη : (valuation θ U').gen (.cup true) = η_ U' (U'ᘁ : C) ≫ U' ◁ (ρ_ _).inv := rfl
  have hε : (valuation θ M).gen (.cap true) = (Mᘁ : C) ◁ (ρ_ _).hom ≫ ε_ M (Mᘁ : C) := rfl
  have hη' : (valuation θ M).gen (.cup false) =
      (TensorCat.twistedPairing θ M).coevaluation' ≫ (Mᘁ : C) ◁ (ρ_ _).inv := rfl
  have hupper : upperBend k N M U' f' = (Mᘁ : C) ◁ ((ρ_ _).inv ≫ N ◁ η_ U' (U'ᘁ : C) ≫
      (α_ _ _ _).inv ≫ f' ▷ (U'ᘁ : C)) ≫ (α_ _ _ _).inv ≫ ε_ M (Mᘁ : C) ▷ (U'ᘁ : C) ≫
        (λ_ _).hom := by
    simp [upperBend, Semisimple.tensorLeftHomLinearEquiv, Semisimple.tensorRightHomLinearEquiv,
      tensorLeftHomEquiv, tensorRightHomEquiv]
  have hlower : lowerBend k θ N M U f = (λ_ _).inv ≫
      (TensorCat.twistedPairing θ M).coevaluation' ▷ U ≫ (α_ _ _ _).hom ≫ (Mᘁ : C) ◁ f := by
    simp [lowerBend, Semisimple.tensorLeftHomLinearEquiv, tensorLeftHomEquiv]
    rfl
  have e2 : ∀ p q : C × Bool, (tensorListIso signedObj [p, q]).inv =
      signedObj p ◁ (ρ_ (signedObj q)).hom := fun p q => by
    show (signedObj p ◁ (signedObj q ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (signedObj q)).hom)) ≫ 𝟙 _ = _
    simp
  rw [hη, hε, hη', hupper, hlower, e2, e2, tensorListIso_singleton_hom,
    tensorListIso_singleton_hom]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  monoidal

/-- **The value of the handle between the words of its ends.** -/
theorem planarValue_handleDrawing (hθ : TensorCat.IsRibbon θ) :
    planarValue hθ (handleDrawing f' h f) (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (castIso signedObj (colWord_stripEnds M N)).hom ≫
        ((Mᘁ : C) ◁ (ρ_ N).hom ≫ (upperBend k N M U' f' ≫ h ≫ lowerBend k θ N M U f) ≫
          (Mᘁ : C) ◁ (ρ_ N).inv) ≫
        (castIso signedObj (colWord_stripEnds M N)).inv := by
  set D := handleDrawing f' h f
  have G := handleDrawing_isGridDrawing f' h f
  have hA := isCentred_stripEnds M N
  obtain ⟨cut7, Z7, hZ7⟩ := exists_section_seven f' h f
  obtain ⟨cut10, Z10, hZ10⟩ := exists_section_ten f' h f
  obtain ⟨cut18, Z18, hZ18, hP⟩ := exists_section_eighteen f' h f
  obtain ⟨cut22, Z22, hZ22, hQ⟩ := exists_section_twentyTwo f' h f
  obtain ⟨cut27, Z27, hZ27⟩ := exists_section_twentySeven f' h f
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : (stripEnds M N).toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : (stripEnds M N).toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T7, hT7⟩ := D.exists_piece cut0 cut7 le_rfl (by norm_num) (by norm_num) sec0 hZ7.2.1
  obtain ⟨T10, hT10⟩ := D.exists_piece cut7 cut10 (by norm_num) (by norm_num) (by norm_num)
    hZ7.2.1 hZ10.2.1
  obtain ⟨T18, hT18⟩ := D.exists_piece cut10 cut18 (by norm_num) (by norm_num) (by norm_num)
    hZ10.2.1 hZ18.2.1
  obtain ⟨T22, hT22, hmid⟩ := exists_handleMiddle f' h f hθ hZ18.1 hZ22.1 hP hQ
  obtain ⟨T27, hT27⟩ := D.exists_piece cut22 cut27 (by norm_num) (by norm_num) (by norm_num)
    hZ22.2.1 hZ27.2.1
  obtain ⟨T40, hT40⟩ := D.exists_piece cut27 cut1 (by norm_num) (by norm_num) le_rfl
    hZ27.2.1 sec1
  obtain ⟨S10, hS10⟩ := D.exists_piece cut0 cut10 le_rfl (by norm_num) (by norm_num) sec0 hZ10.2.1
  obtain ⟨S18, hS18⟩ := D.exists_piece cut0 cut18 le_rfl (by norm_num) (by norm_num) sec0 hZ18.2.1
  obtain ⟨S22, hS22⟩ := D.exists_piece cut0 cut22 le_rfl (by norm_num) (by norm_num) sec0 hZ22.2.1
  obtain ⟨S27, hS27⟩ := D.exists_piece cut0 cut27 le_rfl (by norm_num) (by norm_num) sec0 hZ27.2.1
  have w7 := hZ7.2.2.choose_spec.2.2.2
  have w10 := hZ10.2.2.choose_spec.2.2.2
  have w18 := hZ18.2.2.choose_spec.2.2.2
  have w22 := hZ22.2.2.choose_spec.2.2.2
  have w27 := hZ27.2.2.choose_spec.2.2.2
  have wA := colWord_stripEnds M N
  -- the bands
  have v7 := G.value_cup hθ (a := 0) (b := 7) (T := T7) (by simpa using hT7) (by norm_num)
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox])
    (G.hasOneHorizontal (r₀ := (1 : Fin 6)) (s₀ := 20 / 29) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 6, _
        intro r s _ hab hd
        rcases handle_critical hd with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
        · exact ⟨rfl, rfl⟩
        all_goals linarith [hab.2]))
    hA hZ7 [(M, false), (N, true)] [] U' true wA w7
    (Diagram.index_of_pair (l := [(2 : Fin 6), 0, 1, 1]) (n := 2) (by decide))
  have v10 := G.value_coupon hθ (T := T10) hT10 (by
      show ∀ r : Fin 6, _
      intro r s _ hab hd
      rcases handle_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
        linarith [hab.1, hab.2])
    (0 : Fin 3) (by norm_num [handleBox])
    (by
      show ∀ c : Fin 3, _
      intro c
      fin_cases c <;> first | exact Or.inl rfl | norm_num [handleBox])
    hZ7.1 hZ10.1 false hZ7.2.2.choose_spec.1 hZ7.2.2.choose_spec.2.1 hZ7.2.2.choose_spec.2.2.1
    (p₀ := ((0 : Fin 6), true)) (ps := [((1 : Fin 6), true)]) rfl
    [(M, false)] [(N, true), (U', true)] [(M, true)] [(U', false)]
    (Diagram.index_of_label (l := [(2 : Fin 6), 0, 1, 1]) (x := 0) (n := 1) (by decide))
    rfl rfl w7 w10 f' rfl
  have v18 := G.value_cap hθ (T := T18) hT18 (by norm_num)
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox])
    (G.hasOneHorizontal (r₀ := (2 : Fin 6)) (s₀ := 4 / 13) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 6, _
        intro r s _ hab hd
        rcases handle_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
        · linarith [hab.1]
        · exact ⟨rfl, rfl⟩
        · linarith [hab.2]))
    hZ10 hZ18.1 [] [(U', false)] M true w10 w18
    (Diagram.index_of_pair (l := [(2 : Fin 6), 2, 1]) (n := 0) (by decide))
  have v27 := G.value_cup hθ (T := T27) hT27 (by norm_num)
    (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox])
    (G.hasOneHorizontal (r₀ := (4 : Fin 6)) (s₀ := 11 / 16) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 6, _
        intro r s _ hab hd
        rcases handle_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩
        · linarith [hab.1]
        · linarith [hab.1]
        · exact ⟨rfl, rfl⟩))
    hZ22.1 hZ27 [] [(U, true)] M false w22 w27
    (Diagram.index_of_pair (l := [(4 : Fin 6), 4, 3]) (n := 0) (by decide))
  obtain ⟨htop, hlist⟩ := isCrossingList_top f' h f
  have v40 := G.value_coupon hθ (T := T40) (a := 27) (b := 40)
    (by simpa using hT40) (by
      show ∀ r : Fin 6, _
      intro r s _ hab hd
      rcases handle_critical hd with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
        linarith [hab.1, hab.2])
    (2 : Fin 3) (by norm_num [handleBox])
    (by
      show ∀ c : Fin 3, _
      intro c
      fin_cases c <;> first | exact Or.inl rfl | norm_num [handleBox])
    hZ27.1 hA true (xs := [((4 : Fin 6), 0), ((5 : Fin 6), 1)]) (by simpa using htop) hlist rfl
    (p₀ := ((5 : Fin 6), false)) (ps := []) rfl
    [(M, false)] [(M, true), (U, true)] [(N, true)] []
    (Diagram.index_of_label (l := [(4 : Fin 6), 5]) (x := 5) (n := 1) (by decide))
    rfl rfl w27 wA f rfl
  have v22 := FrobeniusNetwork.planarValue_of_singleton hθ T22 hZ18.1 hZ22.1 w18 w22
    (p := (U', false)) (q := (U, true)) h hmid
  obtain ⟨mid, hmid'⟩ : ∃ m : listObj signedObj [(U', false)] ⟶ listObj signedObj [(U, true)],
      m = (ρ_ (signedObj (U', false))).hom ≫ h ≫ (ρ_ (signedObj (U, true))).inv := ⟨_, rfl⟩
  have v22' : planarValue hθ T22 hZ18.1 hZ22.1 =
      (castIso signedObj w18).hom ≫ mid ≫ (castIso signedObj w22).inv := by
    rw [v22, hmid']
    erw [Category.assoc, Category.assoc]
    rfl
  rw [planarValue_glue hθ (b := 27 / 40) (by norm_num) (by norm_num) hS27 hT40 hD hA hZ27.1 hA,
    planarValue_glue hθ (b := 22 / 40) (by norm_num) (by norm_num) hS22 hT27 hS27 hA hZ22.1 hZ27.1,
    planarValue_glue hθ (b := 18 / 40) (by norm_num) (by norm_num) hS18 hT22 hS22 hA hZ18.1 hZ22.1,
    planarValue_glue hθ (b := 21 / 2 / 40) (by norm_num) (by norm_num) hS10 hT18 hS18 hA hZ10.1
      hZ18.1,
    planarValue_glue hθ (b := 7 / 40) (by norm_num) (by norm_num) hT7 hT10 hS10 hA hZ7.1 hZ10.1,
    v7, v10, v18, v22', v27, v40]
  subst hmid'
  have key : ∀ {a a₁ a₂ a₃ a₄ a₅ b b₁ b₂ b₃ b₄ b₅ : C} (i : a ≅ b) (i₁ : a₁ ≅ b₁) (i₂ : a₂ ≅ b₂)
      (i₃ : a₃ ≅ b₃) (i₄ : a₄ ≅ b₄) (i₅ : a₅ ≅ b₅) (x₁ : b ⟶ b₁) (x₂ : b₁ ⟶ b₂) (x₃ : b₂ ⟶ b₃)
      (x₄ : b₃ ⟶ b₄) (x₅ : b₄ ⟶ b₅) (x₆ : b₅ ⟶ b),
      (((((i.hom ≫ x₁ ≫ i₁.inv) ≫ i₁.hom ≫ x₂ ≫ i₂.inv) ≫ i₂.hom ≫ x₃ ≫ i₃.inv) ≫
        i₃.hom ≫ x₄ ≫ i₄.inv) ≫ i₄.hom ≫ x₅ ≫ i₅.inv) ≫ i₅.hom ≫ x₆ ≫ i.inv =
      i.hom ≫ (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆) ≫ i.inv := by
    intros
    simp
  exact (key _ _ _ _ _ _ _ _ _ _ _ _).trans
    (congrArg (fun x => (castIso signedObj wA).hom ≫ x ≫ (castIso signedObj wA).inv)
      (handle_bands θ f' h f k))

/-- **The value of the handle**: the bends of the two fields around the middle. -/
theorem presentedVal_handleDrawing (hθ : TensorCat.IsRibbon θ) :
    (handleDrawing f' h f).presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (stripIso M N).hom ≫ (upperBend k N M U' f' ≫ h ≫ lowerBend k θ N M U f) ≫
        (stripIso M N).inv := by
  exact eq_stripIso_conj hθ _ _ (planarValue_handleDrawing f' h f k hθ)

end DefectTQFT.FRS

end
