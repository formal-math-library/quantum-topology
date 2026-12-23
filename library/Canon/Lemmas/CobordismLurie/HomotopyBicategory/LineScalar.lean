import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.LineBicategory
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Vertical and horizontal composition of 2-morphisms of graded lines

A 2-morphism of the homotopy 2-category of graded lines has a scalar in the field with two
elements. Vertical composition and both whiskerings multiply scalars, identities and the
coherence isomorphisms have the scalar `1`, and a whiskering of two different endomorphisms
gives two different endomorphisms.

## Main results

* `CobordismLurie.lineScalar_comp`, `lineScalar_whiskerLeft`, `lineScalar_whiskerRight`
* `CobordismLurie.exists_lineScalar_ne`: two endomorphisms whose whiskerings all differ.
-/

universe u

namespace CobordismLurie

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat NUpleSimplicialSpace
  LabelledSimplex

variable {A : Type u} [Monoid A] {hX : IsNFoldSegal (lineNerveSpace A)}

/-- The projection of a space of arrows of simplices of graded lines to the chains of maps. -/
noncomputable def lineArrowMap {s : LabelledSimplex (lineNerveSpace A).Obj}
    (x y : (simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).Obj) :
    mapSpace (simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).zeroSlice
      ((simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).objZero x)
      ((simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).objZero y) ⟶
      discrete.obj (LineCell A s.len 1) :=
  hoPullback.fst _ _ ≫
    (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert ⟶ _).app
      (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- The chain of maps of a 2-morphism between simplices of graded lines. -/
noncomputable def lineCellOf {s : LabelledSimplex (lineNerveSpace A).Obj}
    {p q : level (simplexDiagram (n := 0) hX).toFunctor s} (u : p ⟶ q) : LineCell A s.len 1 :=
  SSet.π₀.lift (fun z => (lineArrowMap p.obj q.obj).app (op ⦋0⦌) z)
    (fun _ _ e => (e.map (lineArrowMap p.obj q.obj)).src_eq.symm.trans
      (e.map (lineArrowMap p.obj q.obj)).tgt_eq) u

/-- The scalar of a 2-morphism between simplices of graded lines: that of the tensor product of
its components. -/
noncomputable def lineScalar {s : LabelledSimplex (lineNerveSpace A).Obj}
    {p q : level (simplexDiagram (n := 0) hX).toFunctor s} (u : p ⟶ q) : Bool :=
  (lineCellOf u).coeff 0 (Fin.last s.len) 0 1

/-- A map of labelled simplices restricts the chain of a 2-morphism. -/
theorem lineCellOf_map {s t : LabelledSimplex (lineNerveSpace A).Obj} (d : s ⟶ t)
    {p q : level (simplexDiagram (n := 0) hX).toFunctor t} (u : p ⟶ q) :
    lineCellOf ((pr (simplexDiagram hX).toFunctor d).map u) =
      (lineCellOf u).reindex d.1.toOrderHom OrderHom.id := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  let φ := simplexMap (n := 0 + 1) (lineNerveSpace A) d
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  have h₁ := homSpaceMap_app_fst φ p.obj q.obj (op (zeroIndex 0)) z
  have h₂ := congrArg (fun ψ : simplexSpace (n := 0 + 1) (lineNerveSpace A) t.vert ⟶
      (lineNerveSpace A).curry.obj (op ⦋s.len⦌) =>
        (ψ.app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) z))
    (hoPullbackFunctor.map_fst _ _ _ (vertexTuple_comp (lineNerveSpace A) d.1)
      (objTuple_comp (lineNerveSpace A) d))
  exact (congrArg (((hoPullbackFunctor.fst _ _ :
    simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert ⟶ _).app K).app (op ⦋0⦌)) h₁).trans h₂

/-- The scalar of the image under a map from a pair is the scalar between the two places. -/
theorem lineScalar_map {t : LabelledSimplex (lineNerveSpace A).Obj}
    {a b : (lineNerveSpace A).Obj} (d : pair a b ⟶ t)
    {p q : level (simplexDiagram (n := 0) hX).toFunctor t} (u : p ⟶ q) :
    lineScalar ((pr (simplexDiagram hX).toFunctor d).map u) =
      (lineCellOf u).coeff (pos d 0) (pos d 1) 0 1 :=
  congrArg (fun c => c.coeff 0 (Fin.last 1) 0 1) (lineCellOf_map d u)

variable {s : LabelledSimplex (lineNerveSpace A).Obj}

/-- An identity has the scalar `1`. -/
theorem lineScalar_id (p : level (simplexDiagram (n := 0) hX).toFunctor s) :
    lineScalar (𝟙 p) = true := by
  let Z := (simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).zeroSlice
  let x := (simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert).objZero p.obj
  have h : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint Z x) =
      (Z.σ 0).app (op ⦋0⦌) x :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
  let ψ : simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert ⟶ _ := hoPullbackFunctor.fst _ _
  let f := (consFunctor 0).map ((SimplexCategory.σ 0, 𝟙 _) :
    ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 0))
  have h' := congrArg (fun g => g.app (op ⦋0⦌) x) (ψ.naturality f.op)
  let c : LineCell A s.len 0 :=
    (ψ.app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌) x
  have hc : lineCellOf (𝟙 p) = c.reindex OrderHom.id (SimplexCategory.σ 0).toOrderHom :=
    (congrArg ((ψ.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)) h).trans h'
  rw [lineScalar, hc]
  exact c.coeff_of_le_right _ _ _ _ (Subsingleton.elim (α := Fin 1) _ _).le

/-- The edges of a composition witness lie under the faces of its triangle. -/
theorem fst_faces_compSpace (Z : SimplicialObject SSet.{u}) (x y z : (Z _⦋0⦌) _⦋0⦌) :
    compSpace.first Z x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 2 ∧
      compSpace.second Z x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 0 ∧
      compSpace.composite Z x y z ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Z.δ 1 :=
  ⟨hoPullback.map_fst _ _ _ _ _, hoPullback.map_fst _ _ _ _ _, hoPullback.map_fst _ _ _ _ _⟩

/-- Vertical composition multiplies scalars. -/
theorem lineScalar_comp {p q r : level (simplexDiagram (n := 0) hX).toFunctor s}
    (u : p ⟶ q) (v : q ⟶ r) :
    lineScalar (u ≫ v) = (lineScalar u && lineScalar v) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := FirstHoCat.isComposite_comp u v
  let S := simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert
  let Z := S.zeroSlice
  let ψ : S ⟶ _ := hoPullbackFunctor.fst _ _
  let T := (hoPullback.fst _ _).app (op ⦋0⦌) t
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  let c : LineCell A s.len 2 :=
    (ψ.app (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌) T
  have key : ∀ i : Fin 3,
      (ψ.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌)
          ((Z.δ i).app (op ⦋0⦌) T) =
        c.reindex OrderHom.id (SimplexCategory.δ i).toOrderHom := fun i =>
    congrArg (fun g => g.app (op ⦋0⦌) T) (ψ.naturality ((consFunctor 0).map
      ((SimplexCategory.δ i, 𝟙 _) : ((⦋1⦌, zeroIndex 0) :
        SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0))).op)
  have e₁ : lineCellOf u = c.reindex OrderHom.id (SimplexCategory.δ 2).toOrderHom := by
    rw [← h₁]
    refine Eq.trans (congrArg ((ψ.app K).app (op ⦋0⦌)) ?_) (key 2)
    exact congrArg (fun g => g.app (op ⦋0⦌) t) (fst_faces_compSpace Z (S.objZero p.obj)
      (S.objZero q.obj) (S.objZero r.obj)).1
  have e₂ : lineCellOf v = c.reindex OrderHom.id (SimplexCategory.δ 0).toOrderHom := by
    rw [← h₂]
    refine Eq.trans (congrArg ((ψ.app K).app (op ⦋0⦌)) ?_) (key 0)
    exact congrArg (fun g => g.app (op ⦋0⦌) t) (fst_faces_compSpace Z (S.objZero p.obj)
      (S.objZero q.obj) (S.objZero r.obj)).2.1
  have e₃ : lineCellOf (u ≫ v) = c.reindex OrderHom.id (SimplexCategory.δ 1).toOrderHom := by
    rw [show u ≫ v = FirstHoCat.comp u v from rfl, ← h₃]
    refine Eq.trans (congrArg ((ψ.app K).app (op ⦋0⦌)) ?_) (key 1)
    exact congrArg (fun g => g.app (op ⦋0⦌) t) (fst_faces_compSpace Z (S.objZero p.obj)
      (S.objZero q.obj) (S.objZero r.obj)).2.2
  rw [lineScalar, lineScalar, lineScalar, e₁, e₂, e₃]
  exact (c.coeff_and_right 0 (Fin.last _) 0 1 2 (Fin.zero_le _) (Fin.le_last _)).symm

/-- An isomorphism has the scalar `1`. -/
theorem lineScalar_of_isIso {p q : level (simplexDiagram (n := 0) hX).toFunctor s}
    (u : p ⟶ q) [IsIso u] :
    lineScalar u = true := by
  have h := lineScalar_comp u (inv u)
  rw [IsIso.hom_inv_id, lineScalar_id, eq_comm, Bool.and_eq_true] at h
  exact h.1

variable {a b c : (lineNerveSpace A).Obj}

/-- Horizontal composition multiplies scalars. -/
theorem lineScalar_compFunctor_map
    {x x' : level (simplexDiagram (n := 0) hX).toFunctor (pair a b)}
    {y y' : level (simplexDiagram (n := 0) hX).toFunctor (pair b c)} (φ : x ⟶ x') (ψ : y ⟶ y') :
    lineScalar (((isSegalDiagram_simplexDiagram (n := 0) hX).compFunctor a b c).map (φ ×ₘ ψ)) =
      (lineScalar φ && lineScalar ψ) := by
  have := (isSegalDiagram_simplexDiagram (n := 0) hX).isEquivalence_pairFunctor a b c
  let E := (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a b c).asEquivalence
  let χ := E.inverse.map (φ ×ₘ ψ)
  have hn := E.counitIso.hom.naturality (φ ×ₘ ψ)
  have : IsIso ((E.counitIso.hom.app (x', y')).1) :=
    (((CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app (x', y'))).isIso_hom :)
  have : IsIso ((E.counitIso.hom.app (x', y')).2) :=
    (((CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app (x', y'))).isIso_hom :)
  have : IsIso ((E.counitIso.hom.app (x, y)).1) :=
    (((CategoryTheory.Prod.fst _ _).mapIso (E.counitIso.app (x, y))).isIso_hom :)
  have : IsIso ((E.counitIso.hom.app (x, y)).2) :=
    (((CategoryTheory.Prod.snd _ _).mapIso (E.counitIso.app (x, y))).isIso_hom :)
  have h₁ : lineScalar ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).map χ) =
      lineScalar φ := by
    have e := congrArg (fun m => lineScalar m.1) hn
    simp only [prod_comp_fst, lineScalar_comp, lineScalar_of_isIso, Bool.and_true,
      Bool.true_and] at e
    exact e
  have h₂ : lineScalar ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).map χ) =
      lineScalar ψ := by
    have e := congrArg (fun m => lineScalar m.2) hn
    simp only [prod_comp_snd, lineScalar_comp, lineScalar_of_isIso, Bool.and_true,
      Bool.true_and] at e
    exact e
  rw [← h₁, ← h₂, lineScalar_map, lineScalar_map]
  refine (lineScalar_map (edge₀₂ a b c) χ).trans ?_
  exact ((lineCellOf χ).coeff_and_left 0 1 2 0 1 (Fin.zero_le _) (Fin.le_last _)).symm

variable {a b c : HomotopyBicategory (lineNerveSpace A) hX}

/-- Whiskering on the left keeps the scalar. -/
theorem lineScalar_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (ψ : g ⟶ g') :
    lineScalar (Bicategory.whiskerLeft f ψ) = lineScalar ψ := by
  refine (lineScalar_compFunctor_map (𝟙 f) ψ).trans ?_
  rw [lineScalar_id, Bool.true_and]

/-- Whiskering on the right keeps the scalar. -/
theorem lineScalar_whiskerRight {f f' : a ⟶ b} (φ : f ⟶ f') (g : b ⟶ c) :
    lineScalar (Bicategory.whiskerRight φ g) = lineScalar φ := by
  refine (lineScalar_compFunctor_map φ (𝟙 g)).trans ?_
  rw [lineScalar_id, Bool.and_true]

/-- The ends of the chain of a 2-morphism lie under its source and its target. -/
theorem lineCellOf_ends {p q : level (simplexDiagram (n := 0) hX).toFunctor s} (u : p ⟶ q) :
    let ψ : simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert ⟶ _ := hoPullbackFunctor.fst _ _
    let S := simplexSpace (n := 0 + 1) (lineNerveSpace A) s.vert
    let K : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))
    (lineCellOf u).reindex OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom =
        (ψ.app K).app (op ⦋0⦌) (S.objZero p.obj) ∧
      (lineCellOf u).reindex OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom =
        (ψ.app K).app (op ⦋0⦌) (S.objZero q.obj) := by
  intro ψ S K
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  let Z := S.zeroSlice
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) z
  have hk : ∀ j : Fin 2, (ψ.app K).app (op ⦋0⦌)
        ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) =
      (lineCellOf (SSet.π₀.mk z : p ⟶ q)).reindex OrderHom.id
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).toOrderHom := fun j =>
    congrArg (fun g => g.app (op ⦋0⦌) e) (ψ.naturality ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) : ((⦋0⦌, zeroIndex 0) :
        SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))).op)
  have hcst : ∀ (w : (Z _⦋0⦌) _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌),
      (SSet.const w : Δ[0] ⟶ Z _⦋0⦌).app (op ⦋0⦌) v = w := fun w v => by
    simp [SimplexCategory.const_eq_id]
  have key : (SSet.π₀.mk _ : SSet.π₀ (MonoidalCategory.tensorObj (Z _⦋0⦌) (Z _⦋0⦌))) = _ :=
    hoPullback.π₀_mk_app_fst_eq _ _ z
  refine ⟨(hk 0).symm.trans ?_, (hk 1).symm.trans ?_⟩
  · refine eq_of_π₀_mk_discrete_eq (((SSet.mapπ₀_mk
      (SemiCartesianMonoidalCategory.fst _ _ ≫ ψ.app K) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) key).trans (SSet.mapπ₀_mk _ _))).trans ?_)
    exact congrArg SSet.π₀.mk (congrArg ((ψ.app K).app (op ⦋0⦌))
      (hcst _ ((hoPullback.snd _ _).app (op ⦋0⦌) z)))
  · refine eq_of_π₀_mk_discrete_eq (((SSet.mapπ₀_mk
      (SemiCartesianMonoidalCategory.snd _ _ ≫ ψ.app K) _).symm.trans
      ((congrArg (SSet.mapπ₀ _) key).trans (SSet.mapπ₀_mk _ _))).trans ?_)
    exact congrArg SSet.π₀.mk (congrArg ((ψ.app K).app (op ⦋0⦌))
      (hcst _ ((hoPullback.snd _ _).app (op ⦋0⦌) z)))

/-- The degree of a 1-morphism is that of the chain under it. -/
theorem lineDegree_arrow_eq_cell (f : a ⟶ b) :
    lineDegree (HomotopyBicategory.Hom.arrow f) =
      (show LineCell A 1 0 from
        ((hoPullbackFunctor.fst _ _ :
          simplexSpace (n := 0 + 1) (lineNerveSpace A) (pair a.obj b.obj).vert ⟶ _).app
          (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌)
            ((simplexSpace (n := 0 + 1) (lineNerveSpace A) (pair a.obj b.obj).vert).objZero
              (FirstHoCat.obj f))).obj 0 1 0 := by
  let ψ : simplexSpace (n := 0 + 1) (lineNerveSpace A) (pair a.obj b.obj).vert ⟶ _ :=
    hoPullbackFunctor.fst _ _
  have h := congrArg (fun g => g.app (op ⦋0⦌) (FirstHoCat.obj f))
    (ψ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
  exact (congrArg (fun d : LineCell A 1 0 => d.obj 0 1 0) h).symm

/-- A 2-morphism between lines of different degrees is zero. -/
theorem lineScalar_eq_false_of_lineDegree_ne {f g : a ⟶ b} (φ : f ⟶ g)
    (h : lineDegree (HomotopyBicategory.Hom.arrow f) ≠
      lineDegree (HomotopyBicategory.Hom.arrow g)) : lineScalar φ = false := by
  refine Bool.eq_false_iff.2 fun hc => h ?_
  obtain ⟨hp, hq⟩ := lineCellOf_ends (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) φ
  rw [lineDegree_arrow_eq_cell f, lineDegree_arrow_eq_cell g]
  refine (congrArg (fun d : LineCell A 1 0 => d.obj 0 1 0) hp).symm.trans
    (Eq.trans ?_ (congrArg (fun d : LineCell A 1 0 => d.obj 0 1 0) hq))
  exact (lineCellOf (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) φ).obj_eq_of_coeff
    0 1 0 1 (Fin.zero_le _) hc

/-- When two degrees differ, some 1-morphism has two endomorphisms whose whiskerings with every
1-morphism still differ. -/
theorem exists_lineScalar_ne [Nontrivial A] (a b : HomotopyBicategory (lineNerveSpace A) hX) :
    ∃ (f : a ⟶ b) (φ ψ : f ⟶ f), lineScalar φ ≠ lineScalar ψ ∧
      ∀ (c : HomotopyBicategory (lineNerveSpace A) hX) (k : b ⟶ c) (l : c ⟶ a),
        Bicategory.whiskerRight φ k ≠ Bicategory.whiskerRight ψ k ∧
          Bicategory.whiskerLeft l φ ≠ Bicategory.whiskerLeft l ψ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  obtain ⟨f, hf⟩ := lineDegree_surjective a.obj b.obj x
  obtain ⟨g, hg⟩ := lineDegree_surjective a.obj b.obj y
  obtain ⟨u⟩ := nonempty_hom_lineNerveSpace (a := a) (b := b) (HomotopyBicategory.homMk f)
    (HomotopyBicategory.homMk g)
  obtain ⟨v⟩ := nonempty_hom_lineNerveSpace (a := a) (b := b) (HomotopyBicategory.homMk g)
    (HomotopyBicategory.homMk f)
  have hu := lineScalar_eq_false_of_lineDegree_ne u (fun e => hxy (hf.symm.trans (e.trans hg)))
  have hne : lineScalar (u ≫ v) ≠
      lineScalar (𝟙 (show a ⟶ b from HomotopyBicategory.homMk f)) := by
    intro e
    have e' := (lineScalar_comp u v).symm.trans (e.trans (lineScalar_id _))
    rw [hu, Bool.false_and] at e'
    exact Bool.false_ne_true e'
  refine ⟨_, u ≫ v, 𝟙 _, hne, fun c k l => ⟨fun e => hne ?_, fun e => hne ?_⟩⟩
  · exact (lineScalar_whiskerRight _ k).symm.trans
      ((congrArg lineScalar e).trans (lineScalar_whiskerRight _ k))
  · exact (lineScalar_whiskerLeft l _).symm.trans
      ((congrArg lineScalar e).trans (lineScalar_whiskerLeft l _))

end CobordismLurie
