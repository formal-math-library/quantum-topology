import Canon.AlgebraicGeometry.Perverse.SingularSupport.SheafFamily
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.DiscreteFibres

/-!
# Evaluation of compatible families of sheaves

Let `Shv(S)`, for `S` an affine scheme over a field, be a contravariant family of ∞-categories. The
limit of the family along a diagram with a terminal object is the value there. If the `Shv(S)` have
colimits of some shape and the pullbacks preserve them, then the limit has them too, and they are
computed on each `S`.

## Main results

* `ComplementaryLemmas.familyLimit.isEquivalence_eval`
* `ComplementaryLemmas.familyLimit.isColimitCocone_iff`
* `ComplementaryLemmas.familyLimit.hasSmallColimits`
* `ComplementaryLemmas.familyLimit.preservesSmallColimits_eval`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace ComplementaryLemmas.familyLimit

variable {k : Type u} [Field k] {X : SSet.{u + 1}} {q : X ⟶ nerve (AffineOver k)ᵒᵖ}
  {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ AffineOver k)

/-- The evaluation, as a map to the total space of the family. -/
theorem eval_ι (j : J) : eval q F j ≫ (fibre q (nerveEquiv.symm (op (F.obj j)))).ι =
    coCartesianSectionsEval q _ (nerveEquiv.symm (op j)) :=
  Subcomplex.lift_ι _ _

/-- Sections over equal maps have the same values. -/
theorem homOfLE_coCartesianSectionsEval {K T X B : SSet.{u}} (q : X ⟶ B) {g g' : K ⊗ T ⟶ B}
    (h : g = g') (c : K _⦋0⦌) :
    Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections q) h)) ≫
      coCartesianSectionsEval q g' c = coCartesianSectionsEval q g c := by
  subst h
  exact Category.id_comp _

/-- The value of a restricted family at an affine scheme is the value of the family there. -/
theorem restrict_eval {J' : Type (u + 1)} [Category.{u} J'] (G : J' ⥤ J) (j : J') :
    restrict q F G ≫ eval q (G ⋙ F) j = eval q F (G.obj j) := by
  have h : restrict q F G ≫ coCartesianSectionsEval q _ (nerveEquiv.symm (op j)) =
      coCartesianSectionsEval q _ (nerveEquiv.symm (op (G.obj j))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (homOfLE_coCartesianSectionsEval q (by rw [whiskerRight_fst_assoc]; rfl) _)).trans
        ((coCartesianSectionsRestrict_comp_eval q _ (nerveMap G.op) _).trans
          (congrArg _ (nerveMap_app_mk₀ G.op (op j)))))
  rw [← cancel_mono (fibre q (nerveEquiv.symm (op (F.obj (G.obj j))))).ι, eval_ι, ← h]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eval_ι (G ⋙ F) j))

/-- The limit along a diagram with a terminal object is the value there. -/
theorem isEquivalence_eval (hq : IsCoCartesianFibration q) {j : J} (hj : IsTerminal j) :
    IsEquivalence (eval q F j) := by
  have := hq.1
  have : Quasicategory (familyLimit q F) := quasicategory_coCartesianSections_point q _
  have : Quasicategory (familyMember q (F.obj j)) := quasicategory_fibre q _
  have hv : IsStronglyInitial (X := (nerve Jᵒᵖ : SSet.{u + 1})) (nerveEquiv.symm (op j)) :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial (initialOpOfTerminal hj) n σ hσ
  have e₀ : lift (const (nerveEquiv.symm (op j))) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
      fst (nerve Jᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ nerveMap F.op =
        const (nerveEquiv.symm (op (F.obj j))) :=
    (lift_fst_assoc _ _ _).trans ((const_comp _ _).trans
      (congrArg const (nerveMap_app_mk₀ F.op (op j))))
  have h : IsPullback (fibre q (nerveEquiv.symm (op (F.obj j)))).ι
      (stdSimplex.isTerminalObj₀.from _) q (lift (const (nerveEquiv.symm (op j)))
        (𝟙 (Δ[0] : SSet.{u + 1})) ≫ fst (nerve Jᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ nerveMap F.op) := by
    rw [e₀]
    exact isPullback_fibre_const q _
  obtain ⟨e, -, he, hl⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hv h
  obtain rfl : e = eval q F j := by
    rw [← cancel_mono (fibre q (nerveEquiv.symm (op (F.obj j)))).ι, he, eval_ι]
    rfl
  exact isEquivalence_of_trivialFibration _ fun m =>
    hl _ (MorphismProperty.monomorphisms.infer_property _)

/-- Maps to equal fibres that agree carry the same cocones to colimits. -/
theorem isColimitCocone_comp_iff_of_comp_ι_eq {X L Z S : SSet.{u}} {q : X ⟶ S} {s t : S _⦋0⦌}
    (e : s = t) {f : Z ⟶ fibre q s} {g : Z ⟶ fibre q t} (h : f ≫ (fibre q s).ι = g ≫ (fibre q t).ι)
    (c : L ⊗ Δ[1] ⟶ Z) (x : Z _⦋0⦌) :
    IsColimitCocone (c ≫ f) (f.app _ x) ↔ IsColimitCocone (c ≫ g) (g.app _ x) := by
  subst e
  obtain rfl := (cancel_mono _).1 h
  rfl

section Colimits

variable {L : SSet.{u + 1}} (hL : ∀ S, HasColimitsOfShape L (familyMember q S))
  (hF : ∀ {S T : AffineOver k} (f : T ⟶ S), ∃ F : familyMember q S ⟶ familyMember q T,
    IsAssociatedFunctor q (nerve.edgeMk f.op) F ∧ PreservesColimitsOfShape L F)

include hL in
/-- The fibres have colimits of the shape. -/
theorem hasColimitsOfShape_fibre (s : (nerve (AffineOver k)ᵒᵖ) _⦋0⦌) :
    HasColimitsOfShape L (fibre q s : SSet.{u + 1}) := by
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
  exact hL S.unop

include hF in
/-- The transports preserve colimits of the shape. -/
theorem exists_isAssociatedFunctor {s t : (nerve (AffineOver k)ᵒᵖ) _⦋0⦌} (f : Edge s t) :
    ∃ F, IsAssociatedFunctor q f F ∧ PreservesColimitsOfShape L F := by
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  exact hF f.unop

variable (hq : IsCoCartesianFibration q)

include hq hL hF

/-- Colimits of compatible families are computed on each affine scheme of the diagram. -/
theorem isColimitCocone_iff {c : L ⊗ Δ[1] ⟶ familyLimit q F} {x : (familyLimit q F) _⦋0⦌}
    (hx : ι₁ ≫ c = const x) :
    IsColimitCocone c x ↔ ∀ j, IsColimitCocone (c ≫ eval q F j) ((eval q F j).app _ x) := by
  have hj (j : J) := isColimitCocone_comp_iff_of_comp_ι_eq (q := q)
    (nerveMap_app_mk₀ F.op (op j)) (f := Subcomplex.lift (coCartesianSectionsEval q
      (fst (nerve Jᵒᵖ) (Δ[0] : SSet.{u + 1}) ≫ nerveMap F.op) (nerveEquiv.symm (op j)))
        (range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q _ _).trans
          ((lift_fst_assoc _ _ _).trans (const_comp _ _)))))
    ((Subcomplex.lift_ι _ _).trans (eval_ι F j).symm) c x
  refine (isColimitCocone_coCartesianSections_iff hq rfl (hasColimitsOfShape_fibre hL)
    (exists_isAssociatedFunctor hF) (fun k => Subcomplex.lift (coCartesianSectionsEval q _ k)
      (range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q _ _).trans
          ((lift_fst_assoc _ _ _).trans (const_comp _ _))))) (fun k => Subcomplex.lift_ι _ _)
      hx).trans ⟨fun h j => (hj j).1 (h _), fun h k => ?_⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  exact (hj j.unop).2 (h j.unop)

/-- The compatible families have the colimits that all the ∞-categories have. -/
theorem hasColimitsOfShape : HasColimitsOfShape L (familyLimit q F) :=
  hasColimitsOfShape_coCartesianSections hq rfl (hasColimitsOfShape_fibre hL)
    (exists_isAssociatedFunctor hF)

/-- Evaluation of compatible families preserves colimits. -/
theorem preservesColimitsOfShape_eval (j : J) : PreservesColimitsOfShape L (eval q F j) :=
  fun _ _ h => (isColimitCocone_iff F hL hF hq h.1).1 h j

end Colimits

variable (hq : IsCoCartesianFibration q) (hL : ∀ S, HasSmallColimits.{w} (familyMember q S))
  (hF : ∀ {S T : AffineOver k} (f : T ⟶ S), ∃ F : familyMember q S ⟶ familyMember q T,
    IsAssociatedFunctor q (nerve.edgeMk f.op) F ∧ PreservesSmallColimits.{w} F)

include hq

include hL in
/-- The ∞-categories have colimits of small shapes. -/
theorem hasColimitsOfShape_familyAt {L : SSet.{u + 1}} (h : ∀ n, Small.{w} (L.obj n))
    (S : AffineOver k) : HasColimitsOfShape L (familyMember q S) :=
  have := hq.1
  have : Quasicategory (familyMember q S) := quasicategory_fibre q _
  hasColimitsOfShape_of_isCocomplete (hL S) h

include hF in
/-- The pullbacks preserve colimits of small shapes. -/
theorem exists_preservesColimitsOfShape {L : SSet.{u + 1}} (h : ∀ n, Small.{w} (L.obj n))
    {S T : AffineOver k} (f : T ⟶ S) : ∃ F : familyMember q S ⟶ familyMember q T,
      IsAssociatedFunctor q (nerve.edgeMk f.op) F ∧ PreservesColimitsOfShape L F := by
  have := hq.1
  have : Quasicategory (familyMember q S) := quasicategory_fibre q _
  have : Quasicategory (familyMember q T) := quasicategory_fibre q _
  obtain ⟨G, hG, h'⟩ := hF f
  exact ⟨G, hG, (preservesSmallColimits_iff _).1 h' L h⟩

include hL hF

/-- The compatible families have small colimits. -/
theorem hasSmallColimits : HasSmallColimits.{w} (familyLimit q F) := fun L h p => by
  have := hq.1
  have : Quasicategory (familyLimit q F) := quasicategory_coCartesianSections_point q _
  obtain ⟨c, x, hp, hc⟩ := hasColimitsOfShape F (hasColimitsOfShape_familyAt hq hL h)
    (exists_preservesColimitsOfShape hq hF h) hq p
  obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq c x hp hc.1
  exact ⟨c, hc.sset⟩

/-- Evaluation of compatible families preserves small colimits. -/
theorem preservesSmallColimits_eval (j : J) : PreservesSmallColimits.{w} (eval q F j) := by
  have := hq.1
  have : Quasicategory (familyLimit q F) := quasicategory_coCartesianSections_point q _
  have : Quasicategory (familyMember q (F.obj j)) := quasicategory_fibre q _
  exact (preservesSmallColimits_iff _).2 fun L h => preservesColimitsOfShape_eval F
    (hasColimitsOfShape_familyAt hq hL h) (exists_preservesColimitsOfShape hq hF h) hq j

/-- Restriction of compatible families to another diagram preserves small colimits. -/
theorem preservesSmallColimits_restrict {J' : Type (u + 1)} [Category.{u} J'] (G : J' ⥤ J) :
    PreservesSmallColimits.{w} (restrict q F G) := by
  have := hq.1
  have : Quasicategory (familyLimit q F) := quasicategory_coCartesianSections_point q _
  have : Quasicategory (familyLimit q (G ⋙ F)) := quasicategory_coCartesianSections_point q _
  refine (preservesSmallColimits_iff _).2 fun L h c x hc => ?_
  have hL' := hasColimitsOfShape_familyAt hq hL h
  have hF' := fun {S T : AffineOver k} (f : T ⟶ S) => exists_preservesColimitsOfShape hq hF h f
  refine (isColimitCocone_iff (G ⋙ F) hL' hF' hq (by rw [← Category.assoc, hc.1, const_comp])).2
    fun j => ?_
  have h₁ := (isColimitCocone_iff F hL' hF' hq hc.1).1 hc (G.obj j)
  rw [← restrict_eval] at h₁
  exact h₁

end ComplementaryLemmas.familyLimit
