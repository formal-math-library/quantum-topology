/-
The foamation 2-functor.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FoamCategories.Sl2.IdempotentComplete
import Canon.Lemmas.FurtherNotions.Foamation.TableTranslation

/-!
# The foamation 2-functor

The foamation 2-functors go from categorified quantum `sl_m` to `sl_2` foams. They send a weight to
its sequence of labels, a word in `E_i` and `F_i` to its ladder of rungs labelled `1`, and a
diagram to the foam that is drawn for it.

* `FoamCat.Sl2.CategorifiedSl.foamation N`: the 2-functor on sums of shifted words.
* `FoamCat.Sl2.foamation N`: its extension to the images of idempotents.
-/

open CategoryTheory Bicategory PresentedBicategory FurtherNotions.Foamation

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} (N : ℕ)

/-- A 2-functor that is additive on 2-morphisms is `ℤ`-linear. -/
theorem isLinear_of_map₂_add {B C : Type*} [Bicategory B] [Bicategory C]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℤ (a ⟶ b)]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear ℤ (a ⟶ b)] {Φ : Pseudofunctor B C}
    (h : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ) :
    Φ.IsLinear ℤ where
  additive _ _ := ⟨fun {_ _ η θ} => h η θ⟩
  linear a b :=
    have : (Φ.mapFunctor a b).Additive := ⟨fun {_ _ η θ} => h η θ⟩
    ⟨fun η r => (congrArg Φ.map₂ (int_smul_eq_zsmul (Linear.homModule _ _) r η)).trans
      ((map_zsmul (Φ.mapFunctor a b).mapAddHom r η).trans
        (int_smul_eq_zsmul (Linear.homModule _ _) r _).symm)⟩

section Ladders

variable {a b c : CategorifiedSl ℤ m}

/-- The labels of the weight that an object of `U_Q(sl_m)` is. -/
abbrev regionLabels (a : CategorifiedSl ℤ m) : Option (Labels m) :=
  ofWeight N (weightFrom true (weightOf a))

/-- The word in `E_i` and `F_i` of a summand of a 1-morphism. -/
def wordOf (F : a ⟶ b) (p : F.ι) : List (KacMoody.Letter (Fin (m - 1))) :=
  Subtype.val (p := fun w => wordAct (KacMoody.act (slRoot m)) w (weightOf a) = weightOf b)
    (F.X p).1

/-- The word of a summand leads to the weight of the second object. -/
theorem wordAct_wordOf (F : a ⟶ b) (p : F.ι) :
    wordAct (KacMoody.act (slRoot m)) (wordOf F p) (weightOf a) = weightOf b :=
  (F.X p).1.2

/-- The summands of a 1-morphism whose ladders do not meet the zero object. -/
abbrev LadderIndex (F : a ⟶ b) : Type :=
  {p : F.ι // wordAct Rung.act (ladderOf true (wordOf F p)) (regionLabels N a) ≠ none}

variable {N} in
/-- Such a ladder leads to the labels of the weight of the second object. -/
theorem wordAct_ladderOf {F : a ⟶ b} (p : LadderIndex N F) :
    wordAct Rung.act (ladderOf true (wordOf F p.1)) (regionLabels N a) =
      regionLabels N b :=
  (wordAct_region true N p.2).trans
    (congrArg (fun lam => ofWeight N (weightFrom true lam)) (wordAct_wordOf F p.1))

/-- The sum of the shifted ladders of the words of a 1-morphism, those that meet the zero object
being left out. -/
def ladders (F : a ⟶ b) :
    Foam.obj m (regionLabels N a) ⟶ Foam.obj m (regionLabels N b) :=
  haveI := Fintype.ofFinite (LadderIndex N F)
  (⟨LadderIndex N F, fun p =>
      Shifted.Hom.mk (homMk (ladderOf true (wordOf F p.1)) (wordAct_ladderOf p)) (F.X p.1).2⟩ :
    Mat_ (Shifted.Hom (B := FoamDiagrams m) ⟨.mk (regionLabels N a)⟩
      ⟨.mk (regionLabels N b)⟩))

/-- Every entry of a matrix is given by a combination of diagrams between two words. -/
theorem exists_combination {F G : a ⟶ b} (φ : F ⟶ G) (p : F.ι) (q : G.ι) :
    ∃ γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
        (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) (weightOf a)
        (wordOf F p) (wordOf G q),
      SlDiagrams.diagram (F.X p).1 (G.X q).1 γ = (φ p q).1 := by
  obtain ⟨γ, hγ, e⟩ := exists_cell (φ p q).1
  exact ⟨γ, hγ, (KacMoody.Presented.cellOf_eq_cell hγ).trans e.symm⟩

/-- A combination of diagrams that gives an entry of a matrix. -/
def combination {F G : a ⟶ b} (φ : F ⟶ G) (p : F.ι) (q : G.ι) : SlCell m :=
  (exists_combination φ p q).choose

/-- The chosen combinations represent the matrix. -/
theorem rep_combination {F G : a ⟶ b} (φ : F ⟶ G) : Rep φ (combination φ) := fun p q => by
  obtain ⟨hγ, e⟩ := (exists_combination φ p q).choose_spec
  exact ⟨hγ, e.symm.trans (KacMoody.Presented.cellOf_eq_cell hγ)⟩

/-- The foam of a diagram has the degree of the diagram. -/
theorem foam_mem_deg {F G : a ⟶ b} (φ : F ⟶ G) (p : LadderIndex N F)
    (q : LadderIndex N G) :
    FoamDiagrams.foam ((ladders N F).X p).1 ((ladders N G).X q).1
        (diagramFoam true (regionLabels N a) (combination φ p.1 q.1)) ∈
      Grading.deg ((ladders N F).X p).1 ((ladders N G).X q).1
        ((F.X p.1).2 - (G.X q.1).2) := by
  obtain ⟨hc, e⟩ := (translation true N).rep_sumMap₂ (rep_combination φ) p q
  exact (congrArg (· ∈ _) ((dif_pos hc).trans e.symm)).mpr
    ((translation true N).sumMap₂ φ p q).2

/-- The matrix of the foams of the diagrams in a matrix. -/
def foams {F G : a ⟶ b} (φ : F ⟶ G) : ladders N F ⟶ ladders N G := fun p q =>
  ⟨FoamDiagrams.foam ((ladders N F).X p).1 ((ladders N G).X q).1
    (diagramFoam true (regionLabels N a) (combination φ p.1 q.1)), foam_mem_deg N φ p q⟩

open Classical in
/-- Formal sums whose summands agree along a bijection are isomorphic. -/
def reindexIso {C : Type*} [Category C] [Preadditive C] {F G : Mat_ C} (e : F.ι ≃ G.ι)
    (h : ∀ p, F.X p = G.X (e p)) : F ≅ G where
  hom := fun p q => if hp : e p = q then eqToHom (hp ▸ h p) else 0
  inv := fun q p => if hp : e p = q then eqToHom (hp ▸ (h p).symm) else 0
  hom_inv_id := Mat_.hom_ext _ _ fun p p' => (Mat_.comp_apply _ _ _ _).trans <| by
    rw [Fintype.sum_eq_single (e p) fun q hq => by simp [hq.symm], Mat_.id_apply]
    by_cases hp : p = p'
    · subst hp
      simp
    · simp [hp, Ne.symm hp]
  inv_hom_id := Mat_.hom_ext _ _ fun q q' => (Mat_.comp_apply _ _ _ _).trans <| by
    rw [Fintype.sum_eq_single (e.symm q) fun p hp => by simp [mt e.eq_symm_apply.2 hp],
      Mat_.id_apply]
    by_cases hq : q = q'
    · subst hq
      simp
    · simp [hq]

/-- The ladder of a composite word avoids the zero object if those of its two parts do. -/
theorem ne_none_comp_iff (F : a ⟶ b) (G : b ⟶ c) (p : (F ≫ G).ι) :
    wordAct Rung.act (ladderOf true (wordOf (F ≫ G) p)) (regionLabels N a) ≠ none ↔
      wordAct Rung.act (ladderOf true (wordOf F p.1)) (regionLabels N a) ≠ none ∧
        wordAct Rung.act (ladderOf true (wordOf G p.2)) (regionLabels N b) ≠ none := by
  have h := wordAct_append_ne_none true N (weightOf a) (wordOf G p.2) (wordOf F p.1)
  rwa [wordAct_wordOf] at h

/-- The ladders of a composite are the composites of the ladders of its factors. -/
def laddersComp (F : a ⟶ b) (G : b ⟶ c) :
    ladders N (F ≫ G) ≅ ladders N F ≫ ladders N G :=
  reindexIso (C := Shifted.Hom (B := FoamDiagrams m) _ _)
    ((Equiv.subtypeEquivRight fun p => by exact ne_none_comp_iff N F G p).trans
      Equiv.subtypeProdEquivProd) fun _ => Prod.ext (Subtype.ext (List.map_append ..)) rfl

/-- The ladder of the empty word is the identity. -/
def laddersId (a : CategorifiedSl ℤ m) :
    ladders N (𝟙 a) ≅ 𝟙 (Foam.obj m (regionLabels N a)) where
  hom := Foam.matrix 1 _ _
  inv := Foam.matrix 1 _ _
  hom_inv_id := by
    have h := matrix_one_eq (translation true N) a
    exact (congrArg₂ (· ≫ ·) h.1 h.2).trans ((translation true N).sumMapId a).hom_inv_id
  inv_hom_id := by
    have h := matrix_one_eq (translation true N) a
    exact (congrArg₂ (· ≫ ·) h.2 h.1).trans ((translation true N).sumMapId a).inv_hom_id

/-- The foams of a matrix are its image under the translation of diagrams. -/
theorem foams_eq {F G : a ⟶ b} (φ : F ⟶ G) :
    foams N φ = (translation true N).toPseudofunctor.map₂ φ := by
  funext p q
  obtain ⟨hc, e⟩ := (translation true N).rep_sumMap₂ (rep_combination φ) p q
  exact Subtype.ext ((dif_pos hc).trans e.symm)

/-- The ladders of composites are compared as by the translation of diagrams. -/
theorem laddersComp_eq (F : a ⟶ b) (G : b ⟶ c) :
    laddersComp N F G = (translation true N).toPseudofunctor.mapComp F G :=
  Iso.ext (PartialTranslation.shuffle_eq ((translation true N).compEquiv F G)
    (fun _ => ⟨List.map_append .., rfl⟩)
    fun _ => Prod.ext (Subtype.ext (List.map_append ..)) rfl).symm

/-- The ladders of empty words are compared as by the translation of diagrams. -/
theorem laddersId_eq (a : CategorifiedSl ℤ m) :
    laddersId N a = (translation true N).toPseudofunctor.mapId a :=
  Iso.ext (matrix_one_eq (translation true N) a).1

end Ladders

/-- The foamation 2-functor from `U_Q(sl_m)` to `sl_2` foams with the sum of labels `N`, a
`ℤ`-linear 2-functor. It sends

* a weight `λ` to its sequence of labels, with sum `N` and `a_{i+1} - a_i = λ_i`, or to the zero
  object,
* a word in `E_i` and `F_i` to the ladder with a rung labelled `1` for every letter and the same
  shift, or to zero if there is no such ladder,
* a diagram to the foam that is drawn for it.

By `FurtherNotions.Foamation.hasFoamationValues` its extension `FoamCat.Sl2.foamation` has the values
that the source lists for weights, words and generating diagrams, and by
`Supplements.SkewHowe.nonempty_equivalence_of_values` they determine it up to equivalence. The
2-functors on `U̇_Q(sl_m)` with these values are exactly those whose restriction to `U_Q(sl_m)` is
isomorphic to it, `FoamCat.Sl2.isSkewHowe_iff_categorifiedSl_foamation`.

See more: lqr-khovanov-homology-skew p.65
See more: lqr-khovanov-homology-skew p.63
Convention: labels are listed from `a_m` to `a_1`. `x{t}` is its `x{-t}`, `W{t}` its `q^{-t}W`; over `ℤ`; bubbles `slBubble`, so `sourceSign` turns the library's diagrams into those of p. 65; scalars of p. 48. -/
def CategorifiedSl.foamation :
    {Φ : Pseudofunctor (CategorifiedSl ℤ m) (Foam m) // Φ.IsLinear ℤ} where
  val :=
    { obj a := Foam.obj m (regionLabels N a)
      map F := ladders N F
      map₂ φ := foams N φ
      mapId a := laddersId N a
      mapComp F G := laddersComp N F G
      map₂_id F := by
        rw [foams_eq]
        exact (translation true N).toPseudofunctor.map₂_id F
      map₂_comp φ ψ := by
        simp only [foams_eq]
        exact (translation true N).toPseudofunctor.map₂_comp φ ψ
      map₂_whisker_left F _ _ φ := by
        simp only [foams_eq, laddersComp_eq]
        exact (translation true N).toPseudofunctor.map₂_whisker_left F φ
      map₂_whisker_right φ F := by
        simp only [foams_eq, laddersComp_eq]
        exact (translation true N).toPseudofunctor.map₂_whisker_right φ F
      map₂_associator F G H := by
        simp only [foams_eq, laddersComp_eq]
        exact (translation true N).toPseudofunctor.map₂_associator F G H
      map₂_left_unitor F := by
        simp only [foams_eq, laddersComp_eq, laddersId_eq]
        exact (translation true N).toPseudofunctor.map₂_left_unitor F
      map₂_right_unitor F := by
        simp only [foams_eq, laddersComp_eq, laddersId_eq]
        exact (translation true N).toPseudofunctor.map₂_right_unitor F }
  property := isLinear_of_map₂_add fun φ ψ => by
    simp only [foams_eq]
    exact (translation true N).toPseudofunctor_map₂_add φ ψ

section Idempotents

variable {a b : UdotSl ℤ m} (P : a ⟶ b)

/-- The categories of 1-morphisms of foams are idempotent complete, so the image of the idempotent
of a 1-morphism of `U̇_Q(sl_m)` splits. -/
theorem exists_splitting :
    ∃ (X : (CategorifiedSl.foamation N).1.obj a ⟶ (CategorifiedSl.foamation N).1.obj b)
      (i : X ⟶ (CategorifiedSl.foamation N).1.map P.X)
      (e : (CategorifiedSl.foamation N).1.map P.X ⟶ X),
      i ≫ e = 𝟙 X ∧ e ≫ i = (CategorifiedSl.foamation N).1.map₂ P.p :=
  haveI := isIdempotentComplete_foam (m := m)
  have S := IdempotentImage.ofKaroubi (CategorifiedSl.foamation N).1 P
  ⟨S.obj, S.incl, S.proj, S.incl_proj, S.proj_incl⟩

/-- The inclusion of the image of a 1-morphism. -/
def imageInclusion :
    (exists_splitting N P).choose ⟶ (CategorifiedSl.foamation N).1.map P.X :=
  (exists_splitting N P).choose_spec.choose

/-- The projection to the image of a 1-morphism. -/
def imageProjection :
    (CategorifiedSl.foamation N).1.map P.X ⟶ (exists_splitting N P).choose :=
  (exists_splitting N P).choose_spec.choose_spec.choose

/-- The splitting of the image of the idempotent. -/
def splitting : IdempotentImage (CategorifiedSl.foamation N).1 P.p where
  obj := (exists_splitting N P).choose
  incl := imageInclusion N P
  proj := imageProjection N P
  incl_proj := (exists_splitting N P).choose_spec.choose_spec.choose_spec.1
  proj_incl := (exists_splitting N P).choose_spec.choose_spec.choose_spec.2

end Idempotents

/-- The foamation 2-functor from the Karoubi envelope `U̇_Q(sl_m)` to `sl_2` foams with the sum of
labels `N`, a `ℤ`-linear 2-functor. It extends the one on `U_Q(sl_m)`: a 1-morphism given by an
idempotent goes to the image of the idempotent in foams, where all idempotents split. It has the
values that the source lists for weights, words and generating diagrams,
`FurtherNotions.Foamation.hasFoamationValues` and `FoamCat.Sl2.isSkewHowe_foamation`, and the 2-functors
with these values are exactly those isomorphic to it, `FoamCat.Sl2.isSkewHowe_iff_foamation`.

See more: lqr-khovanov-homology-skew p.65
See more: lqr-khovanov-homology-skew p.63
See more: lqr-khovanov-homology-skew p.45
Convention: on `U̇_Q`, to which p. 63's 2-functor extends uniquely (p. 45); idempotents split in `Foam m`, so it is its own Karoubi envelope, and their images are chosen; the order of the labels, shifts and signs are those of `CategorifiedSl.foamation`. -/
def foamation : {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m) // Φ.IsLinear ℤ} where
  val :=
    { obj a := (CategorifiedSl.foamation N).1.obj a
      map P := (exists_splitting N P).choose
      map₂ {_ _ P Q} φ :=
        imageInclusion N P ≫ (CategorifiedSl.foamation N).1.map₂ φ.f ≫ imageProjection N Q
      mapId a :=
        { hom := imageInclusion N (𝟙 a) ≫ ((CategorifiedSl.foamation N).1.mapId a).hom
          inv := ((CategorifiedSl.foamation N).1.mapId a).inv ≫ imageProjection N (𝟙 a)
          hom_inv_id := (splitting N (𝟙 a)).unitIso.hom_inv_id
          inv_hom_id := (splitting N (𝟙 a)).unitIso.inv_hom_id }
      mapComp P Q :=
        { hom := imageInclusion N (P ≫ Q) ≫
            ((CategorifiedSl.foamation N).1.mapComp P.X Q.X).hom ≫
              hcomp₂ (imageProjection N P) (imageProjection N Q)
          inv := hcomp₂ (imageInclusion N P) (imageInclusion N Q) ≫
            ((CategorifiedSl.foamation N).1.mapComp P.X Q.X).inv ≫ imageProjection N (P ≫ Q)
          hom_inv_id := ((splitting N P).compIso (splitting N Q) (splitting N (P ≫ Q))).hom_inv_id
          inv_hom_id :=
            ((splitting N P).compIso (splitting N Q) (splitting N (P ≫ Q))).inv_hom_id }
      map₂_id := (imageLift _ (splitting N)).map₂_id
      map₂_comp := (imageLift _ (splitting N)).map₂_comp
      map₂_whisker_left := (imageLift _ (splitting N)).map₂_whisker_left
      map₂_whisker_right := (imageLift _ (splitting N)).map₂_whisker_right
      map₂_associator := (imageLift _ (splitting N)).map₂_associator
      map₂_left_unitor := (imageLift _ (splitting N)).map₂_left_unitor
      map₂_right_unitor := (imageLift _ (splitting N)).map₂_right_unitor }
  property := isLinear_of_map₂_add fun η θ =>
    imageLift_map₂_add _ (fun _ _ => ((CategorifiedSl.foamation N).2.additive _ _).map_add)
      (splitting N) η θ _ rfl

end FoamCat.Sl2
