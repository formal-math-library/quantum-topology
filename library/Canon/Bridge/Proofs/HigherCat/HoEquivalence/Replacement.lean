import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.TensorCat.Functor

/-!
# Homotopy categories of completed replacements

A map of symmetric monoidal Segal spaces that is a Dwyer–Kan equivalence at `⟨1⟩` gives an
equivalence of homotopy categories, braided with its inverse for all induced structures. So if
`c : A ⟶ Y` is a levelwise weak equivalence to a symmetric monoidal Segal space and `j ≫ i` is
a completion of a replacement of `A`, the homotopy categories of `Y` and of the completion are
equivalent by a braided functor under that of `A`.

## Main results

* `HigherCat.Bridge.isEquivalence_hoCat_map_app`
* `HigherCat.Bridge.nonempty_braided_inv_hoCat_map_app`
* `HigherCat.Bridge.exists_equivalence_of_isCompletion`
* `HigherCat.Bridge.exists_functor_of_isCompletion`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace HoCatSanity

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- A Dwyer–Kan equivalence at `⟨1⟩` between symmetric monoidal Segal spaces gives an
equivalence of homotopy categories. -/
theorem isEquivalence_hoCat_map_app (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B)
    (f : A ⟶ B) (hf : IsDwyerKanEquivalence (f.app (1 : ℕ))) :
    (hoCat.map (f.app (1 : ℕ))).IsEquivalence := by
  refine hoCat.map_isEquivalence_of_isDwyerKanEquivalence ?_ ?_ _ hf
  · rw [← slice_zero_zeroIndex]
    exact (hA.1 (1 : ℕ)).1 0 _
  · rw [← slice_zero_zeroIndex]
    exact (hB.1 (1 : ℕ)).1 0 _

/-- The inverse of the functor of homotopy categories of a map of symmetric monoidal Segal
spaces that is an equivalence is braided for all induced structures. -/
theorem nonempty_braided_inv_hoCat_map_app (hA : IsSymmetricMonoidal A) (f : A ⟶ B)
    [(hoCat.map (f.app (1 : ℕ))).IsEquivalence]
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    (hsA : Nonempty (InducedComparisons A)) (hsB : Nonempty (InducedComparisons B)) :
    Nonempty (hoCat.map (f.app (1 : ℕ))).inv.Braided := by
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map hsA hA hsB f
  have : (hoCat.map (f.app (1 : ℕ))).asEquivalence.functor.Braided := b
  exact ⟨TensorCat.inverseBraided (hoCat.map (f.app (1 : ℕ))).asEquivalence⟩

/-- Replacement by Kan complexes at every level. -/
noncomputable abbrev kanLevels :
    NUpleSimplicialSpace.{0} (0 + 1) ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  (Functor.whiskeringRight _ _ _).obj kanReplacement

/-- The unit of the replacement at every level. -/
noncomputable def kanLevelsUnit : 𝟭 (NUpleSimplicialSpace.{0} (0 + 1)) ⟶ kanLevels where
  app X :=
    { app := fun K => kanReplacementUnit.app (X.obj K)
      naturality := fun _ _ g => kanReplacementUnit.naturality (X.map g) }
  naturality _ _ g := NatTrans.ext (funext fun K => kanReplacementUnit.naturality (g.app K))

/-- The replacement of a symmetric monoidal Segal space is one. -/
theorem isSymmetricMonoidal_comp_kanLevels (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (A ⋙ kanLevels) :=
  (isSymmetricMonoidal_iff_of_levelwise (Functor.whiskerLeft A kanLevelsUnit)
    (fun m K => (hA.1 m).1.kanComplex_obj 0 K.unop) (fun _ _ => kanComplex_kanReplacement_obj _)
    fun _ _ => isWeakEquivalence_kanReplacementUnit_app _).1 hA

/-- The unit of the replacement of a symmetric monoidal Segal space gives an equivalence of
homotopy categories. -/
theorem isEquivalence_hoCat_map_kanLevelsUnit (hA : IsSymmetricMonoidal A) :
    (hoCat.map ((Functor.whiskerLeft A kanLevelsUnit).app (1 : ℕ))).IsEquivalence :=
  isEquivalence_hoCat_map_app hA (isSymmetricMonoidal_comp_kanLevels hA) _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun K => (hA.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop)
      (fun _ => kanComplex_kanReplacement_obj _)
      fun _ => isWeakEquivalence_kanReplacementUnit_app _)

/-- Let `j` be a levelwise weak equivalence from `A` to a symmetric monoidal Segal space and `i` a
completion value by value after it. Every map `c` from `A` to a symmetric monoidal Segal space
gives a functor from the homotopy category of the completion, braided for all induced structures,
which commutes with the functors out of the homotopy category of `A`. -/
theorem exists_functor_of_isCompletion {A P B T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (j : A ⟶ P) (i : P ⟶ B) (c : A ⟶ T) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) (hP : IsSymmetricMonoidal P) (hB : IsSymmetricMonoidal B)
    (hT : IsSymmetricMonoidal T) :
    ∃ Φ : hoCat (B.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ)),
      Nonempty (hoCat.map ((j ≫ i).app (1 : ℕ)) ⋙ Φ ≅ hoCat.map (c.app (1 : ℕ))) ∧
      ∀ [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
        [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))],
        Nonempty (InducedComparisons B) → Nonempty (InducedComparisons T) → Nonempty Φ.Braided := by
  let W := kanLevels
  let N := kanLevelsUnit
  have hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K) := fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ X K, IsWeakEquivalence ((N.app X).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  let nB : B ⟶ B ⋙ W := Functor.whiskerLeft B N
  let nT : T ⟶ T ⋙ W := Functor.whiskerLeft T N
  let wi : A ⋙ W ⟶ B ⋙ W := Functor.whiskerRight (j ≫ i) W
  let wc : A ⋙ W ⟶ T ⋙ W := Functor.whiskerRight c W
  have hBW : IsSymmetricMonoidal (B ⋙ W) := isSymmetricMonoidal_comp_kanLevels hB
  have hTW : IsSymmetricMonoidal (T ⋙ W) := isSymmetricMonoidal_comp_kanLevels hT
  have hAW : IsSymmetricMonoidal (A ⋙ W) :=
    (isSymmetricMonoidal_iff_of_levelwise (Functor.whiskerRight j W) (fun m => hW _)
      (fun m => hW _) fun m K => isWeakEquivalence_kanReplacement_map (hj m K)).2
      (isSymmetricMonoidal_comp_kanLevels hP)
  have eB := isEquivalence_hoCat_map_kanLevelsUnit hB
  have eT := isEquivalence_hoCat_map_kanLevelsUnit hT
  have ei := isEquivalence_hoCat_map_app hAW hBW wi
    ((hi (1 : ℕ)).map_kanReplacement (hj (1 : ℕ)) hW hN).2.2
  let FB := hoCat.map (nB.app (1 : ℕ))
  let Fi := hoCat.map (wi.app (1 : ℕ))
  let Fc := hoCat.map (wc.app (1 : ℕ))
  let FT := hoCat.map (nT.app (1 : ℕ))
  let FA := hoCat.map ((Functor.whiskerLeft A N).app (1 : ℕ))
  refine ⟨FB ⋙ Fi.inv ⋙ Fc ⋙ FT.inv, ?_, ?_⟩
  · have hiN : hoCat.map ((j ≫ i).app (1 : ℕ)) ⋙ FB = FA ⋙ Fi := by
      refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
      exact congrArg hoCat.map (N.naturality ((j ≫ i).app (1 : ℕ)))
    have hcN : FA ⋙ Fc = hoCat.map (c.app (1 : ℕ)) ⋙ FT := by
      refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
      exact congrArg hoCat.map (N.naturality (c.app (1 : ℕ))).symm
    exact ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hiN) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft FA ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight Fi.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hcN) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ FT.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _⟩
  · intro _ _ _ _ hsB hsT
    obtain ⟨⟨_, _⟩, sA⟩ := exists_inducedComparisons hAW
    obtain ⟨⟨_, _⟩, sB⟩ := exists_inducedComparisons hBW
    obtain ⟨⟨_, _⟩, sT⟩ := exists_inducedComparisons hTW
    obtain ⟨bB⟩ := InducedComparisons.nonempty_braided_map hsB hB sB nB
    obtain ⟨bi⟩ := nonempty_braided_inv_hoCat_map_app hAW wi sA sB
    obtain ⟨bc⟩ := InducedComparisons.nonempty_braided_map sA hAW sT wc
    obtain ⟨bT⟩ := nonempty_braided_inv_hoCat_map_app hT nT hsT sT
    have : FB.Braided := bB
    have : Fi.inv.Braided := bi
    have : Fc.Braided := bc
    have : FT.inv.Braided := bT
    exact ⟨inferInstance⟩

/-- Let `j` be a levelwise weak equivalence out of `A`, `i` a completion value by value after it
and `c` a levelwise weak equivalence from `A` to a symmetric monoidal Segal space. The homotopy
category of the target of `c` maps to that of the completion by an equivalence that is braided
for all induced structures and commutes with the functors out of the homotopy category of `A`. -/
theorem exists_equivalence_of_isCompletion {A P B Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    (j : A ⟶ P) (i : P ⟶ B) (c : A ⟶ Y) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
    (hY : IsSymmetricMonoidal Y) (hB : IsSymmetricMonoidal B) :
    ∃ Φ : hoCat (Y.obj (1 : ℕ)) ⥤ hoCat (B.obj (1 : ℕ)), Φ.IsEquivalence ∧
      Nonempty (hoCat.map (c.app (1 : ℕ)) ⋙ Φ ≅ hoCat.map ((j ≫ i).app (1 : ℕ))) ∧
      ∀ [MonoidalCategory (hoCat (Y.obj (1 : ℕ)))] [SymmetricCategory (hoCat (Y.obj (1 : ℕ)))]
        [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))],
        Nonempty (InducedComparisons Y) → Nonempty (InducedComparisons B) → Nonempty Φ.Braided := by
  let W := kanLevels
  let N := kanLevelsUnit
  have hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K) := fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ X K, IsWeakEquivalence ((N.app X).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  let nY : Y ⟶ Y ⋙ W := Functor.whiskerLeft Y N
  let nB : B ⟶ B ⋙ W := Functor.whiskerLeft B N
  let wc : A ⋙ W ⟶ Y ⋙ W := Functor.whiskerRight c W
  let wi : A ⋙ W ⟶ B ⋙ W := Functor.whiskerRight (j ≫ i) W
  have hwc : ∀ m K, IsWeakEquivalence ((wc.app m).app K) := fun m K =>
    isWeakEquivalence_kanReplacement_map (hc m K)
  have hYW : IsSymmetricMonoidal (Y ⋙ W) := isSymmetricMonoidal_comp_kanLevels hY
  have hBW : IsSymmetricMonoidal (B ⋙ W) := isSymmetricMonoidal_comp_kanLevels hB
  have hAW : IsSymmetricMonoidal (A ⋙ W) :=
    (isSymmetricMonoidal_iff_of_levelwise wc (fun m => hW _) (fun m => hW _) hwc).2 hYW
  have eY := isEquivalence_hoCat_map_kanLevelsUnit hY
  have eB := isEquivalence_hoCat_map_kanLevelsUnit hB
  have ec := isEquivalence_hoCat_map_app hAW hYW wc
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (hW _) (hW _) (hwc _))
  have ei := isEquivalence_hoCat_map_app hAW hBW wi
    ((hi (1 : ℕ)).map_kanReplacement (hj (1 : ℕ)) hW hN).2.2
  let FY := hoCat.map (nY.app (1 : ℕ))
  let FB := hoCat.map (nB.app (1 : ℕ))
  let Fc := hoCat.map (wc.app (1 : ℕ))
  let Fi := hoCat.map (wi.app (1 : ℕ))
  let FA := hoCat.map ((Functor.whiskerLeft A N).app (1 : ℕ))
  refine ⟨FY ⋙ Fc.inv ⋙ Fi ⋙ FB.inv, inferInstance, ?_, ?_⟩
  · have hcN : hoCat.map (c.app (1 : ℕ)) ⋙ FY = FA ⋙ Fc := by
      refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
      exact congrArg hoCat.map (N.naturality (c.app (1 : ℕ)))
    have hiN : FA ⋙ Fi = hoCat.map ((j ≫ i).app (1 : ℕ)) ⋙ FB := by
      refine (hoCat.map_comp _ _).symm.trans (Eq.trans ?_ (hoCat.map_comp _ _))
      exact congrArg hoCat.map (N.naturality ((j ≫ i).app (1 : ℕ))).symm
    exact ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hcN) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft FA ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight Fc.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hiN) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ FB.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _⟩
  · intro _ _ _ _ hsY hsB
    obtain ⟨⟨_, _⟩, sA⟩ := exists_inducedComparisons hAW
    obtain ⟨⟨_, _⟩, sY⟩ := exists_inducedComparisons hYW
    obtain ⟨⟨_, _⟩, sB⟩ := exists_inducedComparisons hBW
    obtain ⟨bY⟩ := InducedComparisons.nonempty_braided_map hsY hY sY nY
    obtain ⟨bi⟩ := InducedComparisons.nonempty_braided_map sA hAW sB wi
    obtain ⟨bc⟩ := nonempty_braided_inv_hoCat_map_app hAW wc sA sY
    obtain ⟨bB⟩ := nonempty_braided_inv_hoCat_map_app hB nB hsB sB
    have : FY.Braided := bY
    have : Fc.inv.Braided := bc
    have : Fi.Braided := bi
    have : FB.inv.Braided := bB
    exact ⟨inferInstance⟩

end HigherCat.Bridge
