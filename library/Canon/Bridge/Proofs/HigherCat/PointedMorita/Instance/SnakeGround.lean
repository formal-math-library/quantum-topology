import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SnakeRoute
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingSources
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurvePoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointStrands
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeFamilies

/-!
# The horizontal snake of an object

At a point of the one-point shape with disc data the cell of the snake in the first direction,
with the paths from the binding edges to the cap and the cup and the deletions of the strands
beside them, gives a horizontal snake of families over the two binding edges, whose corners are
those of the pairs of signs.

## Main definitions and results

* `HigherCat.Bridge.signCorner`, `HigherCat.Bridge.signCornerRev`
* `HigherCat.Bridge.exists_horizontalSnake_of_discData`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma} {ψ : p' ⟶ p''}

/-- Pushing three strands gives the three strands of the pushed tags. -/
def Restricts.tripleTags {φ₀ φ₁ φ₂ : p ⟶ p'} {χ₀ χ₁ χ₂ : p ⟶ p''} (h₀ : φ₀ ≫ ψ = χ₀)
    (h₁ : φ₁ ≫ ψ = χ₁) (h₂ : φ₂ ≫ ψ = χ₂) :
    Restricts (triple χ₀ χ₁ χ₂) (triple φ₀ φ₁ φ₂) (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
    · exact h₂.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

/-- Pushing a straight strand and a cup gives those of the pushed tags. -/
def Restricts.straightCupTags {φ φ' : p ⟶ p'} {χ χ' : p ⟶ p''} (h : φ ≫ ψ = χ)
    (h' : φ' ≫ ψ = χ') :
    Restricts (straightCup χ χ') (straightCup φ φ') (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h.symm.trans (Category.id_comp _).symm
    · exact h.symm.trans (Category.id_comp _).symm
    · exact h'.symm.trans (Category.id_comp _).symm
    · exact h'.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

/-- Pushing a cap and a straight strand gives those of the pushed tags. -/
def Restricts.capStraightTags {φ φ' : p ⟶ p'} {χ χ' : p ⟶ p''} (h : φ ≫ ψ = χ)
    (h' : φ' ≫ ψ = χ') :
    Restricts (capStraight χ χ') (capStraight φ φ') (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h.symm.trans (Category.id_comp _).symm
    · exact h.symm.trans (Category.id_comp _).symm
    · exact h'.symm.trans (Category.id_comp _).symm
    · exact h'.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

end Canon.Planar.Curve

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- Quotients of arrows with equal arrows have equal arrows. -/
theorem arrow_comp_inv_congr {p q r p' q' r' : HoPoint hZ} {a : p ⟶ q} {b : r ⟶ q}
    {a' : p' ⟶ q'} {b' : r' ⟶ q'} [IsIso b] [IsIso b'] (ha : arrow a = arrow a')
    (hb : arrow b = arrow b') : arrow (a ≫ inv b) = arrow (a' ≫ inv b') := by
  obtain rfl := eq_of_arrow_eq_left ha
  obtain rfl := eq_of_arrow_eq_right ha
  obtain rfl := eq_of_arrow_eq_left hb
  obtain rfl := arrow_injective ha
  obtain rfl := arrow_injective hb
  rfl

/-- Images of quotients of arrows with equal arrows have equal arrows. -/
theorem arrow_map_comp_inv {C C' : Type*} [Category C] [Category C'] (F : C ⥤ HoPoint hZ)
    (F' : C' ⥤ HoPoint hZ) {p q r s : C} {p' q' r' s' : C'} (e : p = q) (e' : p' = q')
    {f : q ⟶ r} {g : s ⟶ r} {f' : q' ⟶ r'} {g' : s' ⟶ r'} [IsIso g] [IsIso g']
    (hf : arrow (F.map f) = arrow (F'.map f')) (hg : arrow (F.map g) = arrow (F'.map g')) :
    arrow (F.map (eqToHom e ≫ f ≫ inv g)) = arrow (F'.map (eqToHom e' ≫ f' ≫ inv g')) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Functor.map_comp, Functor.map_inv]
  exact arrow_comp_inv_congr hf hg

end HigherCat.HoPoint

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open Canon.FoldGrid (DiscData reversedPairPoint bindingShape_len_le_one upTo
  mem_upTo_zero_zero mem_upTo_zero_zero_rev edgeFst edgeFstRev signFold)
open Canon.Planar (Curve curveVertex snakeCell)
open GammaFibred PointedMorita

/-- Exchanged entries have the same fold. -/
theorem toCanonGamma_pairSwap_comp_fold :
    toCanonGamma.map pairSwap ≫ toCanonGamma.map (SegalGamma.foldMorphism 2) = signFold :=
  Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c <;> rfl)

/-- The tag of one copy that goes to the base point. -/
abbrev noTag : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma) :=
  ⟨fun _ => none⟩

/-- The tag of one copy. -/
abbrev oneTag : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma) :=
  𝟙 (Canon.SegalGamma.mk 1)

/-- The tags of two strands at an entry. -/
theorem strandTag_segal (i k : Fin 2) :
    strandTag 2 i ≫ toCanonGamma.map (SegalGamma.segalMorphism 2 k) =
      if i = k then oneTag else noTag := by
  refine Canon.SegalGamma.Hom.ext (funext fun c => ?_)
  fin_cases c
  fin_cases i <;> fin_cases k <;> rfl

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  {x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌}

/-- The corner of the binding edge: the pair of the two signs. -/
noncomputable abbrev signCorner (c : DiscData x) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋0⦌ :=
  Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert (bindingShape 0 0)
    (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero

/-- The corner of the reversed binding edge: the pair of the two signs, negative first. -/
noncomputable abbrev signCornerRev (c : DiscData x) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋0⦌ :=
  swapPoint S
    (reversedPairPoint hgood c.negated c.negated_inert (bindingShape 0 0)
      (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero_rev)

variable (x)

/-- The straight arrow is joined to the degenerate chain of the point. -/
theorem exists_straightHom :
    Nonempty (fstPoint S hgood x (q := ((1 : ℕ) : SegalGamma)) (Curve.straightArrow oneTag)
          (Curve.isValid_straightArrow oneTag) le_rfl ⟶
        ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
          (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj
            (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x)) := by
  let H := Canon.Planar.straightHomotopy (S := S) oneTag (fstShrink 1) (0 : Fin 2) hgood
    (bindingShape_fst_len_le_one le_rfl)
    (𝟙 ⦋1⦌ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨v, -⟩ := exists_pathHom S hgood (q := ((1 : ℕ) : SegalGamma)) (a := 1)
    (Canon.Planar.homotopyAt H x)
    (s := fstVertexPoint S hgood x (q := ((1 : ℕ) : SegalGamma)) (Curve.straightArrow oneTag)
      (Curve.isValid_straightArrow oneTag) le_rfl)
    (t := imagePoint S (𝟙 _) (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) x)
    ((Canon.Planar.homotopyAt_zero H x).trans (congrArg SSet.const
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.Planar.curveMap_straightArrow
        (S := S) oneTag (fstShrink 1) (0 : Fin 2) hgood (bindingShape_fst_len_le_one le_rfl)
        (𝟙 ⦋1⦌)) (op ⦋0⦌)) x).symm))
    ((Canon.Planar.homotopyAt_one H x).trans (congrArg SSet.const (by
      simp only [imagePoint, toCanonGamma.map_id]; rfl)))
  exact ⟨v ≫ eqToHom (map_groundObj S hgood (𝟙 _) _ x).symm⟩

/-- The chain of a restriction of a chain. -/
theorem res_ofPoint_groundObj_eq {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (s : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape a 0))) _⦋0⦌) :
    (groundCalculus (isSegalDiagram_bindingCells S hgood)).res θ
        (Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) a s)) =
      Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) a'
        (S.restrictPoint (bindingMap θ (𝟙 ⦋0⦌)) s)) := by
  refine (Fam.ofPoint_res _ _).trans (congrArg Fam.ofPoint ?_)
  exact (map_groundObj S hgood (𝟙 _) θ s).trans (by simp [imagePoint])

/-- The indices beside the first of a chain of the snake are short. -/
theorem bindingShape_two_len_le_one (i : Fin 2) (hi : i ≠ 0) :
    (bindingShape 2 0 i.castSucc).len ≤ 1 :=
  match i with
  | 0 => absurd rfl hi
  | 1 => zero_le_one

/-- The cell of the snake in the first direction. -/
noncomputable abbrev fstSnake :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 2 0))) _⦋0⦌ :=
  snakeCell hgood oneTag (fstShrink 2) (0 : Fin 2) (𝟙 ⦋2⦌) (fun _ => rfl)
    bindingShape_two_len_le_one x

/-- The pairing edges of the snake. -/
theorem restrictPoint_fstSnake :
    groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (S.restrictPoint (bindingMap (SimplexCategory.δ 2) (𝟙 ⦋0⦌)) (fstSnake S hgood x)) =
        Fam.fold (fstPoint S hgood x (q := ((2 : ℕ) : SegalGamma))
          (Curve.straightCup (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_straightCup _ _)
          le_rfl) ∧
      groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋0⦌)) (fstSnake S hgood x)) =
        Fam.fold (fstPoint S hgood x (q := ((2 : ℕ) : SegalGamma))
          (Curve.capStraight (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_capStraight _ _)
          le_rfl) ∧
      groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌)) (fstSnake S hgood x)) =
        fstPoint S hgood x (q := ((1 : ℕ) : SegalGamma)) (Curve.straightArrow oneTag)
          (Curve.isValid_straightArrow oneTag) le_rfl := by
  refine ⟨?_, ?_, congrArg (groundObj S hgood _ 1) ?_⟩
  · refine Eq.trans (congrArg (groundObj S hgood _ 1) ?_)
      (map_groundObj S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋1⦌) _).symm
    refine (Canon.Planar.map_snakeCell_first hgood oneTag (fstShrink 2) (0 : Fin 2) (𝟙 ⦋2⦌)
      (fun _ => rfl) bindingShape_two_len_le_one (bindingMap (SimplexCategory.δ 2) (𝟙 ⦋0⦌))
      (𝟙 ⦋1⦌) (bindingShape_fst_len_le_one le_rfl) x
      (toCanonGamma.map (SegalGamma.foldMorphism 2)) (strandTag_comp_fold 0)
      (strandTag_comp_fold 1) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans ?_
    rw [curveVertex_eq_fstVertexPoint S hgood x _ le_rfl]
    simp only [imagePoint, bindingMap_id]
  · refine Eq.trans (congrArg (groundObj S hgood _ 1) ?_)
      (map_groundObj S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋1⦌) _).symm
    refine (Canon.Planar.map_snakeCell_second hgood oneTag (fstShrink 2) (0 : Fin 2) (𝟙 ⦋2⦌)
      (fun _ => rfl) bindingShape_two_len_le_one (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋0⦌))
      (𝟙 ⦋1⦌) (bindingShape_fst_len_le_one le_rfl) x
      (toCanonGamma.map (SegalGamma.foldMorphism 2)) (strandTag_comp_fold 0)
      (strandTag_comp_fold 1) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans ?_
    rw [curveVertex_eq_fstVertexPoint S hgood x _ le_rfl]
    simp only [imagePoint, bindingMap_id]
  · refine (Canon.Planar.map_snakeCell_long hgood oneTag (fstShrink 2) (0 : Fin 2) (𝟙 ⦋2⦌)
      (fun _ => rfl) bindingShape_two_len_le_one (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌))
      (𝟙 ⦋1⦌) (bindingShape_fst_len_le_one le_rfl) x
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans ?_
    rw [hom_bindingShape_zero_ext (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌) ≫ fstShrink 2)
      (fstShrink 1)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.Planar.curveMap_straightArrow
      (S := S) oneTag (fstShrink 1) (0 : Fin 2) hgood (bindingShape_fst_len_le_one le_rfl)
      (𝟙 ⦋1⦌)) (op ⦋0⦌)) x).symm

/-- The first edge of the snake: a straight strand beside a cup, over two entries. -/
noncomputable abbrev straightCupPoint :
    (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj
      (((2 : ℕ) : SegalGamma), op ⦋1⦌) :=
  fstPoint S hgood x (Curve.straightCup (strandTag 2 0) (strandTag 2 1))
    (Curve.isValid_straightCup _ _) le_rfl

/-- The second edge of the snake: a cap beside a straight strand, over two entries. -/
noncomputable abbrev capStraightPoint :
    (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj
      (((2 : ℕ) : SegalGamma), op ⦋1⦌) :=
  fstPoint S hgood x (Curve.capStraight (strandTag 2 0) (strandTag 2 1))
    (Curve.isValid_capStraight _ _) le_rfl

/-- The middle of the snake: three strands, over three entries. -/
noncomputable abbrev middlePoint :
    (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj
      (((3 : ℕ) : SegalGamma), op ⦋0⦌) :=
  fstPoint S hgood x (Curve.triple (strandTag 3 0) (strandTag 3 1) (strandTag 3 2))
    (Curve.isValid_triple _ _ _) zero_le_one

/-- The tag of two copies that goes to the base point. -/
abbrev noTagTwo : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((2 : ℕ) : SegalGamma) :=
  ⟨fun _ => none⟩

/-- The straight sides of the short edges are joined to the degenerate chain of the point. -/
theorem exists_straightSides :
    Nonempty (Fam.entry (straightCupPoint S hgood x) 0 ⟶
      ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
          (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj
            (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x)) ∧
      Nonempty (Fam.entry (capStraightPoint S hgood x) 1 ⟶
        ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
          (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj
            (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x)) := by
  obtain ⟨vs⟩ := exists_straightHom S hgood x
  have hk : ∀ i, noTag.toFun i = none := fun _ => rfl
  obtain ⟨v₀, -⟩ := exists_deletesHom S hgood x (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straightCup oneTag noTag) le_rfl (Curve.isValid_straightArrow oneTag)
    (Curve.Deletes.straightCupLeft hk)
  obtain ⟨v₁, -⟩ := exists_deletesHom S hgood x (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_capStraight noTag oneTag) le_rfl (Curve.isValid_straightArrow oneTag)
    (Curve.Deletes.capStraightRight hk)
  exact ⟨⟨eqToHom (map_fstPoint S hgood x _ _ le_rfl le_rfl _ (𝟙 _) rfl
      (Curve.Restricts.straightCupTags (strandTag_segal 0 0) (strandTag_segal 1 0))) ≫ v₀ ≫ vs⟩,
    ⟨eqToHom (map_fstPoint S hgood x _ _ le_rfl le_rfl _ (𝟙 _) rfl
      (Curve.Restricts.capStraightTags (strandTag_segal 0 1) (strandTag_segal 1 1))) ≫ v₁ ≫ vs⟩⟩

/-- The short edges meet at the three strands, merged. -/
theorem map_straightCupPoint :
    ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).toFunctor.obj
          (straightCupPoint S hgood x) = Fam.merged (k := 1) (l := 2) (middlePoint S hgood x) ∧
      ((hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).toFunctor.obj
          (capStraightPoint S hgood x) = Fam.merged (k := 2) (l := 1) (middlePoint S hgood x) :=
  ⟨(map_fstPoint S hgood x _ (Curve.isValid_triple _ _ _) le_rfl zero_le_one (𝟙 _) _
      (toCanonGamma.map_id _)
      (Curve.Restricts.straightCupTarget (strandTag 2 0) (strandTag 2 1))).trans
    (map_fstPoint S hgood x _ (Curve.isValid_triple _ _ _) zero_le_one zero_le_one
      (SegalGamma.merge 1 2) (𝟙 _) rfl (Curve.Restricts.tripleTags
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))).symm,
  (map_fstPoint S hgood x _ (Curve.isValid_triple _ _ _) le_rfl zero_le_one (𝟙 _) _
      (toCanonGamma.map_id _)
      (Curve.Restricts.capStraightSource (strandTag 2 0) (strandTag 2 1))).trans
    (map_fstPoint S hgood x _ (Curve.isValid_triple _ _ _) zero_le_one zero_le_one
      (SegalGamma.merge 2 1) (𝟙 _) rfl (Curve.Restricts.tripleTags
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
        (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))).symm⟩

/-- Deleting the straight strand beside the cup and deleting it from three strands agree. -/
theorem exists_cupBeside :
    ∃ (v : fstPoint S hgood x (Curve.straightCup noTag oneTag) (Curve.isValid_straightCup _ _)
          le_rfl ⟶ fstPoint S hgood x (Curve.cup oneTag) (Curve.isValid_cup _) le_rfl)
      (v' : fstPoint S hgood x (Curve.triple noTagTwo (strandTag 2 0) (strandTag 2 1))
          (Curve.isValid_triple _ _ _) zero_le_one ⟶
        fstPoint S hgood x (Curve.pair false (strandTag 2 0) (strandTag 2 1))
          (Curve.isValid_pair false _ _) zero_le_one),
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).toFunctor.map v) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map v') := by
  have hk : ∀ i, noTag.toFun i = none := fun _ => rfl
  have hk₂ : ∀ i, noTagTwo.toFun i = none := fun _ => rfl
  obtain ⟨v, ev⟩ := exists_deletesHom S hgood x (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_straightCup noTag oneTag) le_rfl (Curve.isValid_cup oneTag)
    (Curve.Deletes.straightCupRight hk)
  obtain ⟨v', ev'⟩ := exists_deletesHom S hgood x (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_triple noTagTwo (strandTag 2 0) (strandTag 2 1)) zero_le_one
    (Curve.isValid_pair false _ _) (Curve.Deletes.tripleTail hk₂)
  exact ⟨v, v', (arrow_map_pathHom S hgood (𝟙 _) _ ev
    (map_fstPath S hgood x (C' := Curve.triple noTag oneTag oneTag) _
      (Curve.isValid_triple noTag oneTag oneTag) le_rfl zero_le_one
      (𝟙 _) _ _ (Curve.isValid_pair false oneTag oneTag) _
      (Curve.Deletes.tripleTail hk) (toCanonGamma.map_id _)
      (Curve.Restricts.straightCupTarget noTag oneTag) (Curve.Restricts.cupTarget oneTag)
      fun t => by fin_cases t <;> rfl)).trans
    (arrow_map_pathHom S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋0⦌) ev'
      (map_fstPath S hgood x (C' := Curve.triple noTag oneTag oneTag) _
        (Curve.isValid_triple noTag oneTag oneTag) zero_le_one
        zero_le_one _ (𝟙 _) _ (Curve.isValid_pair false oneTag oneTag) _
        (Curve.Deletes.tripleTail hk) rfl (Curve.Restricts.tripleTags
          (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
          (strandTag_comp_fold 0) (strandTag_comp_fold 1))
        (Curve.Restricts.pairTags false (strandTag_comp_fold 0) (strandTag_comp_fold 1))
        fun t => by fin_cases t <;> rfl)).symm⟩

/-- Deleting the straight strand beside the cap and deleting it from three strands agree. -/
theorem exists_capBeside :
    ∃ (v : fstPoint S hgood x (Curve.capStraight oneTag noTag) (Curve.isValid_capStraight _ _)
          le_rfl ⟶ fstPoint S hgood x (Curve.cap oneTag) (Curve.isValid_cap _) le_rfl)
      (v' : fstPoint S hgood x (Curve.triple (strandTag 2 0) (strandTag 2 1) noTagTwo)
          (Curve.isValid_triple _ _ _) zero_le_one ⟶
        fstPoint S hgood x (Curve.pair true (strandTag 2 0) (strandTag 2 1))
          (Curve.isValid_pair true _ _) zero_le_one),
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).toFunctor.map v) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map v') := by
  have hk : ∀ i, noTag.toFun i = none := fun _ => rfl
  have hk₂ : ∀ i, noTagTwo.toFun i = none := fun _ => rfl
  obtain ⟨v, ev⟩ := exists_deletesHom S hgood x (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_capStraight oneTag noTag) le_rfl (Curve.isValid_cap oneTag)
    (Curve.Deletes.capStraightLeft hk)
  obtain ⟨v', ev'⟩ := exists_deletesHom S hgood x (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_triple (strandTag 2 0) (strandTag 2 1) noTagTwo) zero_le_one
    (Curve.isValid_pair true _ _) (Curve.Deletes.tripleInit hk₂)
  exact ⟨v, v', (arrow_map_pathHom S hgood (𝟙 _) _ ev
    (map_fstPath S hgood x (C' := Curve.triple oneTag oneTag noTag) _
      (Curve.isValid_triple oneTag oneTag noTag) le_rfl zero_le_one
      (𝟙 _) _ _ (Curve.isValid_pair true oneTag oneTag) _
      (Curve.Deletes.tripleInit hk) (toCanonGamma.map_id _)
      (Curve.Restricts.capStraightSource oneTag noTag) (Curve.Restricts.capSource oneTag)
      fun t => by fin_cases t <;> rfl)).trans
    (arrow_map_pathHom S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋0⦌) ev'
      (map_fstPath S hgood x (C' := Curve.triple oneTag oneTag noTag) _
        (Curve.isValid_triple oneTag oneTag noTag) zero_le_one
        zero_le_one _ (𝟙 _) _ (Curve.isValid_pair true oneTag oneTag) _
        (Curve.Deletes.tripleInit hk) rfl (Curve.Restricts.tripleTags
          (strandTag_comp_fold 0) (strandTag_comp_fold 1)
          (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))
        (Curve.Restricts.pairTags true (strandTag_comp_fold 0) (strandTag_comp_fold 1))
        fun t => by fin_cases t <;> rfl)).symm⟩

variable {x}

/-- The binding edge is joined to the cap, over the corner. -/
theorem exists_edgeCap (c : DiscData x) :
    ∃ (v : groundObj S hgood ((1 : ℕ) : SegalGamma) 1
          (edgeFst hgood c.straight c.straight_inert) ⟶
        fstPoint S hgood x (Curve.cap oneTag) (Curve.isValid_cap _) le_rfl)
      (v' : groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c) ⟶
        fstPoint S hgood x (Curve.pair true (strandTag 2 0) (strandTag 2 1))
          (Curve.isValid_pair true _ _) zero_le_one),
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).toFunctor.map v) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map v') := by
  obtain ⟨γ, ζ, γ₁, γ₀, ζ₁, ζ₀, hfold⟩ := c.exists_path_edgeFst hgood
  obtain ⟨v, ev⟩ := exists_pathHom S hgood (q := ((1 : ℕ) : SegalGamma)) (a := 1)
    (SSet.yonedaEquiv.symm γ) (s := edgeFst hgood c.straight c.straight_inert)
    (t := fstVertexPoint S hgood x (Curve.cap oneTag) (Curve.isValid_cap _) le_rfl)
    ((intervalVertex_zero_comp_edge (SSet.Edge.mk' γ)).trans (congrArg SSet.const γ₁))
    ((intervalVertex_one_comp_edge (SSet.Edge.mk' γ)).trans (congrArg SSet.const
      (γ₀.trans (curveVertex_eq_fstVertexPoint S hgood x (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_cap oneTag) le_rfl _ _))))
  obtain ⟨v', ev'⟩ := exists_pathHom S hgood (q := ((2 : ℕ) : SegalGamma)) (a := 0)
    (SSet.yonedaEquiv.symm ζ) (s := signCorner S hgood c)
    (t := fstVertexPoint S hgood x (Curve.pair true (strandTag 2 0) (strandTag 2 1))
      (Curve.isValid_pair true _ _) zero_le_one)
    ((intervalVertex_zero_comp_edge (SSet.Edge.mk' ζ)).trans (congrArg SSet.const ζ₁))
    ((intervalVertex_one_comp_edge (SSet.Edge.mk' ζ)).trans (congrArg SSet.const
      (ζ₀.trans (curveVertex_eq_fstVertexPoint S hgood x (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_pair true _ _) zero_le_one _ _))))
  refine ⟨v, v', ?_⟩
  refine (arrow_map_pathHom S hgood (𝟙 _) _ ev ((SSet.yonedaEquiv_symm_comp γ _).trans
    (congrArg _ ?_))).trans (arrow_map_pathHom S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋0⦌)
      ev' (SSet.yonedaEquiv_symm_comp ζ _)).symm
  rw [toCanonGamma.map_id, bindingMap_id, toCanonGamma_map_foldMorphism_two,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
  exact hfold.symm

/-- The reversed binding edge is joined to the cup, over the exchanged corner. -/
theorem exists_edgeCup (c : DiscData x) :
    ∃ (v : groundObj S hgood ((1 : ℕ) : SegalGamma) 1
          (edgeFstRev hgood c.negated c.negated_inert) ⟶
        fstPoint S hgood x (Curve.cup oneTag) (Curve.isValid_cup _) le_rfl)
      (v' : groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c) ⟶
        fstPoint S hgood x (Curve.pair false (strandTag 2 0) (strandTag 2 1))
          (Curve.isValid_pair false _ _) zero_le_one),
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).toFunctor.map v) =
      HoPoint.arrow (((hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))).map
        (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map v') := by
  obtain ⟨γ, ζ, γ₁, γ₀, ζ₁, ζ₀, hfold⟩ := c.exists_path_edgeFstRev hgood
  obtain ⟨v, ev⟩ := exists_pathHom S hgood (q := ((1 : ℕ) : SegalGamma)) (a := 1)
    (SSet.yonedaEquiv.symm γ) (s := edgeFstRev hgood c.negated c.negated_inert)
    (t := fstVertexPoint S hgood x (Curve.cup oneTag) (Curve.isValid_cup _) le_rfl)
    ((intervalVertex_zero_comp_edge (SSet.Edge.mk' γ)).trans (congrArg SSet.const γ₁))
    ((intervalVertex_one_comp_edge (SSet.Edge.mk' γ)).trans (congrArg SSet.const
      (γ₀.trans (curveVertex_eq_fstVertexPoint S hgood x (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_cup oneTag) le_rfl _ _))))
  have hswap : ∀ {b b' : Fin 2} (_ : pairSwap.hom.toFun b.succ = b'.succ),
      (⟨fun _ => some b⟩ : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 2) ≫
        toCanonGamma.map pairSwap = strandTag 2 b' := fun {b b'} h =>
    Canon.SegalGamma.Hom.ext (funext fun i => by
      change finSuccEquiv _ (pairSwap.hom.toFun b.succ) = some b'
      rw [h]
      exact finSuccEquiv_succ b')
  have t₀ : imagePoint S pairSwap (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌))
      (((S.moritaGamma 2).obj (Canon.SegalGamma.mk 2, op (bindingShape 0 0))).δ 0 ζ) =
      fstVertexPoint S hgood x (q := ((2 : ℕ) : SegalGamma))
        (Curve.pair false (strandTag 2 0) (strandTag 2 1))
        (Curve.isValid_pair false _ _) zero_le_one := by
    rw [ζ₀]
    exact (Canon.Planar.map_curveVertex_restricts hgood (Curve.isValid_pair false _ _)
      (Curve.isValid_pair false _ _)
      (Curve.Restricts.pairTags false (hswap (b := 1) (b' := 0) rfl) (hswap (b := 0) (b' := 1) rfl))
      (Canon.FoldGrid.fstVertex 0 ≫ Canon.FoldGrid.fstCollapse) (0 : Fin 2) (𝟙 ⦋0⦌)
      (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) (𝟙 ⦋0⦌) rfl
      (bindingShape_fst_len_le_one zero_le_one) (bindingShape_fst_len_le_one zero_le_one) x).trans
      (curveVertex_eq_fstVertexPoint S hgood x _ zero_le_one _ _)
  obtain ⟨v', ev'⟩ := exists_pathHom S hgood (q := ((2 : ℕ) : SegalGamma)) (a := 0)
    (SSet.yonedaEquiv.symm ζ ≫ (S.moritaGamma 2).map
      (Prod.mkHom (toCanonGamma.map pairSwap) (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op))
    (s := signCornerRev S hgood c)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((intervalVertex_zero_comp_edge (SSet.Edge.mk' ζ)).trans
        (congrArg SSet.const ζ₁))).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (intervalVertex_one_comp_edge (SSet.Edge.mk' ζ))).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const t₀))))
  refine ⟨v, v', ?_⟩
  refine (arrow_map_pathHom S hgood (𝟙 _) _ ev ((SSet.yonedaEquiv_symm_comp γ _).trans
    (congrArg _ (a₂ := ((S.moritaGamma 2).map
      (Prod.mkHom signFold (𝟙 (op (bindingShape 0 0))))).app _ ζ) ?_))).trans
    (arrow_map_pathHom S hgood (SegalGamma.foldMorphism 2) (𝟙 ⦋0⦌) ev' ?_).symm
  · rw [toCanonGamma.map_id,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
    exact hfold.symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans
      (SSet.yonedaEquiv_symm_comp ζ _)
    rw [← Functor.map_comp, bindingMap_id]
    exact congrArg (S.moritaGamma 2).map
      (Prod.ext toCanonGamma_pairSwap_comp_fold (Category.id_comp _))


/-- **The horizontal snake of an object.** -/
theorem exists_horizontalSnake_of_discData (c : DiscData x)
    (w : (hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))).obj
      (((1 : ℕ) : SegalGamma), op ⦋0⦌))
    (d₀ : Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 1 ⟶ w)
    (a₁ a₂ b₁ b₂ : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0)
    (g : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
        (isSegalDiagram_bindingCells S hgood)))
        (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c))).tgt =
      (Mor.tenM a₁ a₂).src)
    (g' : (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
        (isSegalDiagram_bindingCells S hgood)))
        (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c))).tgt =
      (Mor.tenM b₁ b₂).src)
    (a₁s : a₁.src = Fam.ofPoint
      (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 0))
    (a₂s : a₂.src = Fam.ofPoint
      (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCorner S hgood c)) 1))
    (b₁s : b₁.src = Fam.ofPoint
      (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 0))
    (b₂s : b₂.src = Fam.ofPoint
      (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (signCornerRev S hgood c)) 1))
    (a₁t : a₁.tgt = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x))
    (a₂t : a₂.tgt = Fam.ofPoint w) (b₁t : b₁.tgt = Fam.ofPoint w)
    (b₂t : b₂.tgt = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x)) :
    Nonempty (BindingData.HorizontalSnake
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).families
      (WeakCalculus.Family.of (Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 x)))
      (WeakCalculus.Family.of (Fam.ofPoint w))
      (WeakCalculus.Family.of (Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFst hgood c.straight c.straight_inert))))
      (WeakCalculus.Family.of (Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFstRev hgood c.negated c.negated_inert))))
      (WeakCalculus.FamilyHom.of (Mor.comp _ (Mor.tenM a₁ a₂) g))
      (WeakCalculus.FamilyHom.of (Mor.comp _ (Mor.tenM b₁ b₂) g'))) := by
  let hA := isSegalDiagram_bindingCells S hgood
  let G := hoFunctor (isSegalDiagram_ground hA)
  let T := middlePoint S hgood x
  have hv₁ : vtx ![1] (by decide) = (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by decide
  have hv₀ : vtx ![0] (by decide) = (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by decide
  obtain ⟨vs⟩ := exists_straightHom S hgood x
  obtain ⟨⟨A₀⟩, ⟨A₁⟩⟩ := exists_straightSides S hgood x
  -- the cup side
  obtain ⟨vB₁, vC, eB₁⟩ := exists_cupBeside S hgood x
  obtain ⟨Γc, Zc, eΓc⟩ := exists_edgeCup S hgood c
  have := isIso_hoFunctor_ground hA Γc
  have := isIso_hoFunctor_ground hA Zc
  have n₁ : Fam.entry (straightCupPoint S hgood x) 1 = fstPoint S hgood x
      (Curve.straightCup noTag oneTag) (Curve.isValid_straightCup _ _) le_rfl :=
    map_fstPoint S hgood x _ _ le_rfl le_rfl _ (𝟙 _) rfl
      (Curve.Restricts.straightCupTags (strandTag_segal 0 1) (strandTag_segal 1 1))
  have nr : Fam.rightBlock (k := 1) (l := 2) T = fstPoint S hgood x
      (Curve.triple noTagTwo (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_triple _ _ _)
      zero_le_one :=
    map_fstPoint S hgood x _ _ zero_le_one zero_le_one _ (𝟙 _) rfl (Curve.Restricts.tripleTags
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))
  let B₁ := eqToHom n₁ ≫ vB₁ ≫ inv Γc
  let wc := eqToHom nr ≫ vC ≫ inv Zc
  have hc : HoPoint.arrow ((G.map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.map B₁) =
      HoPoint.arrow ((G.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map wc) := by
    rw [hv₁]
    exact HoPoint.arrow_map_comp_inv _ _ n₁ nr eB₁ eΓc
  -- the cap side
  obtain ⟨vB₂, vE, eB₂⟩ := exists_capBeside S hgood x
  obtain ⟨Γe, Ze, eΓe⟩ := exists_edgeCap S hgood c
  have := isIso_hoFunctor_ground hA Γe
  have := isIso_hoFunctor_ground hA Ze
  have n₂ : Fam.entry (capStraightPoint S hgood x) 0 = fstPoint S hgood x
      (Curve.capStraight oneTag noTag) (Curve.isValid_capStraight _ _) le_rfl :=
    map_fstPoint S hgood x _ _ le_rfl le_rfl _ (𝟙 _) rfl
      (Curve.Restricts.capStraightTags (strandTag_segal 0 0) (strandTag_segal 1 0))
  have nl : Fam.leftBlock (k := 2) (l := 1) T = fstPoint S hgood x
      (Curve.triple (strandTag 2 0) (strandTag 2 1) noTagTwo) (Curve.isValid_triple _ _ _)
      zero_le_one :=
    map_fstPoint S hgood x _ _ zero_le_one zero_le_one _ (𝟙 _) rfl (Curve.Restricts.tripleTags
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl))
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))
  let B₂ := eqToHom n₂ ≫ vB₂ ≫ inv Γe
  let we := eqToHom nl ≫ vE ≫ inv Ze
  have he : HoPoint.arrow ((G.map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.map B₂) =
      HoPoint.arrow ((G.map (hom₂ (SegalGamma.foldMorphism 2) (𝟙 _))).toFunctor.map we) := by
    rw [hv₀]
    exact HoPoint.arrow_map_comp_inv _ _ n₂ nl eB₂ eΓe
  have h₁ : (G.map (hom₂ (𝟙 _) (vtx ![1]).op)).toFunctor.obj (straightCupPoint S hgood x) =
      Fam.merged (k := 1) (l := 2) T := by
    rw [hv₁]
    exact (map_straightCupPoint S hgood x).1
  have h₂ : (G.map (hom₂ (𝟙 _) (vtx ![0]).op)).toFunctor.obj (capStraightPoint S hgood x) =
      Fam.merged (k := 2) (l := 1) T := by
    rw [hv₀]
    exact (map_straightCupPoint S hgood x).2
  -- the middle entry and the routes
  let D := eqToHom (Fam.map_obj_comp (SegalGamma.collapseLeft_comp_segal 2 1 1) T).symm ≫
    (G.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 _))).toFunctor.map we ≫ d₀
  obtain ⟨M₁, M₂, p₀, q₀, M₁s, M₁t, M₂s, M₂t, p₀s, p₀t, q₀s, q₀t, hmid, hp, hq⟩ :=
    exists_snakeRoute hA h₁ h₂ A₀ A₁ B₁ B₂ D wc we hc he
  obtain ⟨u₁, u₂, gu, u₁s, u₁t, u₂s, u₂t, hu⟩ := hp a₁ a₂ g a₁s a₂s
  obtain ⟨v₁, v₂, gv, v₁s, v₁t, v₂s, v₂t, hv⟩ := hq b₁ b₂ g' b₁s b₂s
  obtain ⟨f₁, f₂, f₃⟩ := restrictPoint_fstSnake S hgood x
  have hz : (groundCalculus hA).deg 1 (Fam.ofPoint (groundObj S hgood _ 0 x)) =
      Fam.ofPoint ((G.map (hom₂ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)).toFunctor.obj
        (groundObj S hgood _ 0 x)) := Fam.ofPoint_res _ _
  refine WeakCalculus.exists_horizontalSnake (fun _ => trivial)
    (K := Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 2 (fstSnake S hgood x)))
    (M₁ := M₁) (M₂ := M₂) (M₃ := Mor.ofArrow _ (eqToHom f₃ ≫ vs))
    ?_ ?_ ?_ ?_ ?_ hz.symm ?_ p₀t ?_ q₀t ?_
    ⟨u₁, u₂, gu, u₁s, u₁t.trans a₁t, u₂s, u₂t.trans a₂t, hu⟩
    ⟨v₁, v₂, gv, v₁s, v₁t.trans b₁t, v₂s, v₂t.trans b₂t, hv⟩
  · exact M₁s.trans ((res_ofPoint_groundObj_eq S hgood _ _).trans ((congrArg (fun θ =>
      Fam.ofPoint (groundObj S hgood _ 1
        (S.restrictPoint (bindingMap θ (𝟙 ⦋0⦌)) (fstSnake S hgood x))))
      (show vtx ![0, 1] (by decide) = SimplexCategory.δ 2 by decide)).trans
        (congrArg Fam.ofPoint f₁))).symm
  · exact M₁t.trans (congrArg (Fam.append · _) hz.symm)
  · exact M₂s.trans ((res_ofPoint_groundObj_eq S hgood _ _).trans ((congrArg (fun θ =>
      Fam.ofPoint (groundObj S hgood _ 1
        (S.restrictPoint (bindingMap θ (𝟙 ⦋0⦌)) (fstSnake S hgood x))))
      (show vtx ![1, 2] (by decide) = SimplexCategory.δ 0 by decide)).trans
        (congrArg Fam.ofPoint f₂))).symm
  · exact M₂t.trans (congrArg (Fam.append _) hz.symm)
  · exact ((res_ofPoint_groundObj_eq S hgood _ _).trans (congrArg (fun θ =>
      Fam.ofPoint (groundObj S hgood _ 1
        (S.restrictPoint (bindingMap θ (𝟙 ⦋0⦌)) (fstSnake S hgood x))))
      (show vtx ![0, 2] (by decide) = SimplexCategory.δ 1 by decide))).symm
  · exact p₀s.trans (Fam.ofPoint_res _ _).symm
  · exact q₀s.trans (Fam.ofPoint_res _ _).symm
  · exact hmid

end HigherCat.Bridge
