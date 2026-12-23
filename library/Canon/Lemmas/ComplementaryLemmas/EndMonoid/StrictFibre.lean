import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SSet.IsofibrationExamples
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Strict fibres of isofibrations over a Kan complex

The comma object of two maps `p : E ⟶ B` and `q : F ⟶ B` consists of the triples of a point of `E`,
a point of `F` and a path of `B` between their images; the pullback consists of the triples whose
path is constant. When `B` is a Kan complex and `p` an isofibration the two are equivalent. For a
vertex `q` of `B` this compares the strict fibre of `p` with its homotopy fibre.

## Main results

* `ComplementaryLemmas.StrictPullback.constantPaths`: the map from the pullback to the comma object.
* `ComplementaryLemmas.StrictPullback.isEquivalence_constantPaths`: it is an equivalence when `B` is a Kan
  complex and `p` an isofibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.StrictPullback

variable {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B)

/-- The map from the pullback of two maps to their comma object that takes constant paths. -/
def constantPaths : pullback p q ⟶ comma p q :=
  (exists_commaCylinder_eq (p := p) (q := q)
    (lift (pullback.fst p q) (pullback.snd p q)) (fst _ _ ≫ pullback.fst p q ≫ p)
    (by simp) (by simp [pullback.condition])).choose

/-- The paths of `constantPaths` are constant. -/
theorem commaCylinder_constantPaths :
    commaCylinder (constantPaths p q) = fst _ _ ≫ pullback.fst p q ≫ p :=
  (exists_commaCylinder_eq (p := p) (q := q)
    (lift (pullback.fst p q) (pullback.snd p q)) (fst _ _ ≫ pullback.fst p q ≫ p)
    (by simp) (by simp [pullback.condition])).choose_spec.1

/-- The map `constantPaths` keeps the two objects. -/
theorem constantPaths_toProd :
    constantPaths p q ≫ comma.toProd p q = lift (pullback.fst p q) (pullback.snd p q) :=
  (exists_commaCylinder_eq (p := p) (q := q)
    (lift (pullback.fst p q) (pullback.snd p q)) (fst _ _ ≫ pullback.fst p q ≫ p)
    (by simp) (by simp [pullback.condition])).choose_spec.2

/-- The comma object of `p` and `q` is the base change along `p` of that of the identity and
`q`. -/
theorem exists_isPullback_comma_fst :
    ∃ r : comma p q ⟶ comma (𝟙 B) q, commaCylinder r = commaCylinder (𝟙 (comma p q)) ∧
      r ≫ comma.toProd (𝟙 B) q = comma.toProd p q ≫ p ▷ F ∧
      IsPullback r (comma.toProd p q ≫ fst E F) (comma.toProd (𝟙 B) q ≫ fst B F) p := by
  obtain ⟨r, hr, hr'⟩ := exists_commaCylinder_eq (p := 𝟙 B) (q := q)
    (comma.toProd p q ≫ p ▷ F) (commaCylinder (𝟙 (comma p q)))
    (by simp [ι₀_commaCylinder]) (by simp [ι₁_commaCylinder])
  refine ⟨r, hr, hr', ⟨⟨by rw [reassoc_of% hr', whiskerRight_fst, Category.assoc]⟩, ⟨?_⟩⟩⟩
  have key : ∀ s : PullbackCone (comma.toProd (𝟙 B) q ≫ fst B F) p,
      ∃ f : s.pt ⟶ comma p q, commaCylinder f = commaCylinder s.fst ∧
        f ≫ comma.toProd p q = lift s.snd (s.fst ≫ comma.toProd (𝟙 B) q ≫ snd B F) := fun s =>
    exists_commaCylinder_eq _ _ (by
      rw [ι₀_commaCylinder, Category.comp_id, lift_fst_assoc]
      exact s.condition) (by
      rw [ι₁_commaCylinder, lift_snd_assoc, Category.assoc, Category.assoc])
  have hcyl : ∀ {T : SSet.{u}} (f : T ⟶ comma p q), commaCylinder (f ≫ r) = commaCylinder f :=
    fun f => by rw [commaCylinder_comp, hr, ← commaCylinder_comp, Category.comp_id]
  refine PullbackCone.IsLimit.mk _ (fun s => (key s).choose) (fun s => ?_) (fun s => ?_)
    fun s m h₁ h₂ => ?_
  · refine comma_hom_ext ((hcyl _).trans (key s).choose_spec.1) ?_
    rw [Category.assoc, hr', reassoc_of% (key s).choose_spec.2]
    apply CartesianMonoidalCategory.hom_ext
    · simpa using s.condition.symm
    · simp
  · rw [reassoc_of% (key s).choose_spec.2, lift_fst]
  · refine comma_hom_ext ?_ ((key s).choose_spec.2.symm ▸ ?_)
    · rw [(key s).choose_spec.1, ← h₁, hcyl]
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using h₂
      · rw [lift_snd, ← h₁]
        simp only [Category.assoc, reassoc_of% hr', whiskerRight_snd]

/-- An isofibration over a Kan complex is a coCartesian fibration: every edge of the base is
invertible and has an invertible lift. -/
theorem isCoCartesianFibration_of_isIsofibration [KanComplex B] {p : E ⟶ B}
    (hp : SSet.IsIsofibration p) : IsCoCartesianFibration p := by
  have hi : InnerFibration p := ⟨hp.1⟩
  refine ⟨hi, fun x f hf => ?_⟩
  obtain ⟨e, he, hef, hinv⟩ := hp.2 x f hf
    (isInvertibleEdge_of_kanComplex (Edge.mk' f)).nonempty_invStruct
  exact ⟨e, he, hef, isCoCartesianEdge_of_isInvertibleEdge hi (Edge.mk' e) hinv⟩

/-- The evaluation of the paths of a Kan complex at an end lifts against monomorphisms. -/
theorem rlp_arrowEnd [KanComplex B] (i : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (arrowEnd B i) := by
  intro P Q j hj
  have := HigherCat.kanComplex_pathSpace B
  have := HigherCat.fibration_lift_pathSpace_ev B
  have := HigherCat.fibration_fst B B
  have := HigherCat.fibration_snd B B
  have : Fibration (HigherCat.pathSpace.ev B i) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [← lift_fst (HigherCat.pathSpace.ev B 0) (HigherCat.pathSpace.ev B 1)]
      infer_instance
    · rw [← lift_snd (HigherCat.pathSpace.ev B 0) (HigherCat.pathSpace.ev B 1)]
      infer_instance
  have : Mono j := hj
  exact HigherCat.hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_pathSpace_ev B i) j

/-- The comma object of the identity of a Kan complex and a map to it is equivalent to the source
of the map. -/
theorem isEquivalence_comma_id_snd [KanComplex B] [Quasicategory F] :
    IsEquivalence (comma.toProd (𝟙 B) q ≫ snd B F) := by
  have : Quasicategory (comma (𝟙 B) q) :=
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd (𝟙 B) q).1
  have hs : IsPullback (𝟙 B ⊗ₘ q) (snd B F) (snd B B) q :=
    ⟨⟨tensorHom_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst B B) s.snd)
      (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simpa using s.condition.symm))
      (fun s => lift_snd _ _) fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
        (by simp [← h₁]) (by simpa using h₂)⟩⟩
  have sq : IsPullback (comma.toArrow (𝟙 B) q) (comma.toProd (𝟙 B) q ≫ snd B F)
      (arrowEnd B 1) q :=
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds (𝟙 B) q).paste_vert hs
  exact isEquivalence_of_trivialFibration _ fun _ =>
    MorphismProperty.of_isPullback sq (rlp_arrowEnd 1) _
      (MorphismProperty.monomorphisms.infer_property _)

/-- **Over a Kan complex the pullback along an isofibration is the comma object**: the map that
takes constant paths is an equivalence. -/
theorem isEquivalence_constantPaths [KanComplex B] [Quasicategory F] {p : E ⟶ B}
    (hp : SSet.IsIsofibration p) (q : F ⟶ B) : IsEquivalence (constantPaths p q) := by
  obtain ⟨r, hr, hr', sq⟩ := exists_isPullback_comma_fst p q
  have : Quasicategory (comma (𝟙 B) q) :=
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd (𝟙 B) q).1
  obtain ⟨i, hi, hi'⟩ := exists_commaCylinder_eq (p := 𝟙 B) (q := q) (lift q (𝟙 F))
    (fst _ _ ≫ q) (by simp) (by simp)
  have hiE : IsEquivalence i := by
    refine (isEquivalence_comma_id_snd q).of_comp_right ?_
    rw [reassoc_of% hi', lift_snd]
    exact isEquivalence_of_trivialFibration _ fun _ => inferInstance
  have hcyl : commaCylinder (constantPaths p q ≫ r) = commaCylinder (pullback.snd p q ≫ i) := by
    rw [commaCylinder_comp, hr, ← commaCylinder_comp, Category.comp_id,
      commaCylinder_constantPaths, commaCylinder_comp, hi, whiskerRight_fst_assoc,
      pullback.condition]
  have w : constantPaths p q ≫ r = pullback.snd p q ≫ i := comma_hom_ext hcyl (by
    rw [Category.assoc, hr', reassoc_of% constantPaths_toProd, Category.assoc, hi']
    apply CartesianMonoidalCategory.hom_ext
    · simp [pullback.condition]
    · simp)
  have sq' : IsPullback (constantPaths p q) (pullback.snd p q) r i := by
    refine IsPullback.of_right ?_ w sq.flip
    rw [reassoc_of% constantPaths_toProd, reassoc_of% hi', lift_fst, lift_fst]
    exact IsPullback.of_hasPullback p q
  obtain ⟨-, -, g, -, hg⟩ := id hiE
  exact ((isCoCartesianFibration_of_isIsofibration hp).of_isPullback sq.flip
    |>.exists_isEquivalence_lift_of_isPullback sq' hiE hg.symm).1

end ComplementaryLemmas.StrictPullback
