/-
The comma object of two maps out of Kan complexes.
-/
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Comma objects of ∞-groupoids

The arrows of an ∞-category over the pairs of their ends form an isofibration along which
invertibility is detected.  So the comma object of two maps of Kan complexes to an ∞-category is
a Kan complex, and its projection to the pairs of objects is an isofibration: the triples of two
objects and an arrow between their images form an ∞-groupoid fibred over the pairs.

## Main results

* `FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds`: the comma object as a base change of the
  ends of arrows.
* `FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd`: the projection to pairs.
* `FieldTheoryResults.DefectTriple.kanComplex_comma`: the comma object of Kan complexes is a Kan complex.
-/

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

universe u

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- An end of an arrow, read in the constant maps on the point, is evaluation at that vertex. -/
theorem arrowEnd_comp_toEHomStdSimplexZero (i : Fin 2) :
    arrowEnd B i ≫ B.toEHomStdSimplexZero = B.evVertex i := by
  have h := (SSet.comp_evVertex_eq_iff i ((ihom.ev Δ[1]).app B) (arrowEnd B i)).2 rfl
  rw [← uncurry_id_eq_ev, curry_uncurry] at h
  exact h.symm.trans (Category.id_comp _)

/-- The constant maps on the point are the simplices themselves. -/
theorem isIso_toEHomStdSimplexZero (B : SSet.{u}) : IsIso B.toEHomStdSimplexZero := by
  refine ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    (ihom.ev Δ[0]).app B, ?_, ?_⟩
  · rw [toEHomStdSimplexZero_eq_curry_snd]
    ext d b
    exact Functor.map_id_apply B _ b
  · rw [SSet.comp_toEHomStdSimplexZero_eq]
    refine ((congrArg curry ?_).trans (curry_uncurry (𝟙 _)))
    rw [uncurry_id_eq_ev]
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (ihom.ev Δ[0]).app B) ?_).trans (Category.id_comp _))
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- The comma object is the base change of the ends of arrows along the pair of maps. -/
theorem isPullback_comma_arrowEnds :
    IsPullback (SSet.comma.toArrow p q) (SSet.comma.toProd p q)
      (CartesianMonoidalCategory.lift (arrowEnd B 0) (arrowEnd B 1)) (p ⊗ₘ q) := by
  have := isIso_toEHomStdSimplexZero B
  let t : B ⊗ B ≅ _ := asIso (B.toEHomStdSimplexZero ⊗ₘ B.toEHomStdSimplexZero)
  have h₁ : CartesianMonoidalCategory.lift (B.evVertex 0) (B.evVertex 1) =
      CartesianMonoidalCategory.lift (arrowEnd B 0) (arrowEnd B 1) ≫ t.hom := by
    rw [← arrowEnd_comp_toEHomStdSimplexZero, ← arrowEnd_comp_toEHomStdSimplexZero]
    exact (CartesianMonoidalCategory.lift_map _ _ _ _).symm
  have h₂ : (p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero) = (p ⊗ₘ q) ≫ t.hom :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have h := IsPullback.of_hasPullback (CartesianMonoidalCategory.lift (B.evVertex 0) (B.evVertex 1))
    ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))
  have hs : ∀ {Z : SSet.{u}} (f : Z ⟶ B ⊗ B),
      (f ≫ t.hom) ≫ t.symm.hom = 𝟙 _ ≫ f := fun f => by simp
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) t.symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by rw [h₁]; exact hs _) (by rw [h₂]; exact hs _)

variable [Quasicategory B]


/-- The projection of the comma object to pairs is an isofibration. -/
theorem isIsofibration_comma_toProd [Quasicategory E] [Quasicategory F] :
    InfinityCat.IsIsofibration (SSet.comma.toProd p q) := by
  have : Quasicategory (E ⊗ F) := quasicategory_tensorObj E F
  exact InfinityCat.IsIsofibration.of_isPullback (InfinityCat.isIsofibration_arrowEnds B)
    (isPullback_comma_arrowEnds p q)

/-- An edge of a simplicial set that is invertible for its own ends is invertible. -/
theorem isInvertibleEdge_of_set {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y)
    (h : X.IsInvertibleEdge f.edge) : IsInvertibleEdge f := by
  obtain ⟨I⟩ := h
  let J : f.InvStruct := I.ofEq rfl
  exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

/-- A transformation between arrows is invertible when it is invertible at both ends. -/
theorem isInvertibleEdge_of_arrowEnds {x y : ((ihom (Δ[1] : SSet.{u})).obj B) _⦋0⦌}
    (e : Edge x y) (h₀ : IsInvertibleEdge (e.map (arrowEnd B 0)))
    (h₁ : IsInvertibleEdge (e.map (arrowEnd B 1))) : IsInvertibleEdge e := by
  refine isInvertibleEdge_of_set e (isInvertibleEdge_of_components _ fun k => ?_)
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
  rw [← arrowEnd_eq_evalAt]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · exact ⟨h₀.nonempty_invStruct.some.ofEq rfl⟩
  · exact ⟨h₁.nonempty_invStruct.some.ofEq rfl⟩

/-- An ∞-category in which every edge is invertible is a Kan complex. -/
theorem kanComplex_of_core_eq_top {X : SSet.{u}} [Quasicategory X]
    (h : ∀ (Δ : SimplexCategoryᵒᵖ) (s : X.obj Δ), s ∈ (core X).obj Δ) : KanComplex X := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [modelCategoryQuillen.fibrations_eq]
  intro A A' j hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨φ, hφ⟩ := CoreKan.exists_filler n i
    (Subcomplex.lift t (fun Δ s _ => h Δ s))
  refine ⟨⟨{ l := φ ≫ (core _).ι, fac_left := ?_, fac_right := by subsingleton }⟩⟩
  rw [← Category.assoc, hφ]
  exact Subcomplex.lift_ι _ _

/-- The comma object of two maps out of Kan complexes is a Kan complex. -/
theorem kanComplex_comma [KanComplex E] [KanComplex F] : KanComplex (SSet.comma p q) := by
  have hp := isIsofibration_comma_toProd p q
  have : Quasicategory (SSet.comma p q) := hp.1
  have : KanComplex (E ⊗ F) := HigherCat.kanComplex_tensor E F
  have hedge : ∀ {x y : (SSet.comma p q) _⦋0⦌} (e : Edge x y), IsInvertibleEdge e := by
    intro x y e
    have sq := (isPullback_comma_arrowEnds p q).flip
    have : Quasicategory (E ⊗ F) := hp.2.1
    have : Quasicategory (B ⊗ B) := quasicategory_tensorObj B B
    refine InfinityCat.IsInvertibleEdge.of_isPullback (isIsofibration_arrowEnds B).2.2.1 sq e
      (InfinityCat.isInvertibleEdge_of_kanComplex _) (isInvertibleEdge_of_arrowEnds _ ?_ ?_)
    · have h := (isInvertibleEdge_of_kanComplex
        ((e.map (SSet.comma.toProd p q)).map (fst E F))).map p
      refine isInvertibleEdge_of_edge_eq ?_ h
      exact congrArg (fun φ : SSet.comma p q ⟶ B => φ.app (op ⦋1⦌) e.edge)
        (show SSet.comma.toProd p q ≫ fst E F ≫ p = SSet.comma.toArrow p q ≫ arrowEnd B 0 by
          have hw := (isPullback_comma_arrowEnds p q).w =≫ fst B B
          refine Eq.trans ?_ (hw.symm.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (lift_fst _ _))))
          simp)
    · have h := (isInvertibleEdge_of_kanComplex
        ((e.map (SSet.comma.toProd p q)).map (snd E F))).map q
      refine isInvertibleEdge_of_edge_eq ?_ h
      exact congrArg (fun φ : SSet.comma p q ⟶ B => φ.app (op ⦋1⦌) e.edge)
        (show SSet.comma.toProd p q ≫ snd E F ≫ q = SSet.comma.toArrow p q ≫ arrowEnd B 1 by
          have hw := (isPullback_comma_arrowEnds p q).w =≫ snd B B
          refine Eq.trans ?_ (hw.symm.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (lift_snd _ _))))
          simp)
  have := kanComplex_core_of_innerHorns (SSet.comma p q)
  exact kanComplex_of_core_eq_top fun Δ s e => hedge _

end FieldTheoryResults.DefectTriple

end
