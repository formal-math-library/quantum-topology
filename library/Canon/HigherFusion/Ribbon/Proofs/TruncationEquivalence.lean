import Canon.HigherFusion.Ribbon.Proofs.ColumnComparisons
import Canon.HigherFusion.Ribbon.Proofs.EndedJoin
import Canon.HigherFusion.Ribbon.Proofs.EndedRealise
import Canon.HigherFusion.Ribbon.Proofs.EndedRealised
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveCriterion

/-!
# The truncation of the space of tangles is the category of framed tangles

Let the space of tangles map by weak equivalences of all levels to a triple Segal space.  A functor
from its truncation to framed tangles that reads words and classes is an equivalence: the faces at
rest model the levels, every word occurs at a standard vertex, every class is the class of an
arrow between standard vertices, and arrows between them with one class are joined.

## Main results

* `HigherFusion.Ribbon.Presented.isEquivalence_truncation`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat SSet

noncomputable section

namespace HigherFusion.Ribbon

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} {i : OrientedTang ⟶ Y}

/-- **The truncation is read faithfully, fully and essentially surjectively.** -/
theorem Presented.isEquivalence_truncation (hi : ∀ K, IsWeakEquivalence (i.app K))
    (hY : IsNFoldSegal Y)
    {G : BraidedTruncation Y ⥤ TangleB.FT} (R : Presented (tensorMap i ⦋1⦌) tensorData G) :
    G.IsEquivalence := by
  have : ∀ K, SSet.KanComplex (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).obj K) :=
    fun _ => hY.1.kanComplex_obj 0 _
  have hend : ∀ j : Fin 2, Function.Injective (endSelection j) := fun _ =>
    Function.injective_of_subsingleton (α := Fin 1) _
  refine LevelData.isEquivalence_of_criterion tensorData ((tensorMap i ⦋1⦌).app (op ⦋1⦌))
    (isWeakEquivalence_tensorMap i hi _ _) (isSegalSpace_firstDirection hY _ _) G R.reading
    R.map_arrowMor (endedModel ⦋0⦌ (endSelection 0)).ι (endedModel ⦋0⦌ (endSelection 1)).ι
    (endedModel ⦋1⦌ OrderHom.id).ι (endedFace 0) (endedFace 1) (endedFace_ι 0) (endedFace_ι 1)
    (isWeakEquivalence_endedModel_ι (hend 0)) (isWeakEquivalence_endedModel_ι (hend 1))
    (isWeakEquivalence_endedModel_ι (n := ⦋1⦌) fun _ _ h => h)
    (IsStandardVertex 0) (IsStandardVertex 1) (exists_isStandardVertex_iso 0)
    (exists_isStandardVertex_joined 0) (exists_isStandardVertex_joined 1) ?_
    (liftsEdges_endedFace (show (1 : Fin 2) ≠ 0 by decide))
    (liftsEdges_endedFace (show (0 : Fin 2) ≠ 1 by decide)) ?_
  · rintro _ _ ⟨m₀, Q₀, h₀, rfl⟩ ⟨m₁, Q₁, h₁, rfl⟩ μ
    let c₀ := changeIso (hasConfig_configVertex_line 0 h₀.1 h₀.2) h₀.1.straightening
    let c₁ := changeIso (hasConfig_configVertex_line 1 h₁.1 h₁.2) h₁.1.straightening
    obtain ⟨M, v, ν, -, hf⟩ := exists_isEndsClass_line h₀.1 h₁.1
      (fun i => (abs_eq zero_le_one).2 (h₀.2 i)) (fun i => (abs_eq zero_le_one).2 (h₁.2 i))
      (c₀.inv ≫ μ ≫ c₁.hom)
    obtain ⟨a, ha, -, -, hx, hy, hclass⟩ := exists_standardArrow_of_isEndsClass h₀ h₁ hf
    refine ⟨standardArrow ha, hx, hy, ?_⟩
    refine (arrowHom_standardArrow ha (edgeEnd_eq 0 _ hx) (edgeEnd_eq 1 _ hy)
      (hasConfig_configVertex_line 0 h₀.1 h₀.2) (hasConfig_configVertex_line 1 h₁.1 h₁.2)
      hclass).trans ?_
    have key : ∀ {A B A' B' : TangleB.FT} (p : A ≅ A') (q : B ≅ B') (g : A ⟶ B),
        p.hom ≫ (p.inv ≫ g ≫ q.hom) ≫ q.inv = g := fun p q g => by simp
    exact key c₀ c₁ μ
  · rintro _ _ ⟨m₀, Q₀, h₀, rfl⟩ ⟨m₁, Q₁, h₁, rfl⟩ a a' hx hy hx' hy' heq
    obtain ⟨b, hb, hc, hband, hab⟩ := exists_fibreJoined_canonical 0 1 a
    obtain ⟨b', hb', hc', hband', hab'⟩ := exists_fibreJoined_canonical 0 1 a'
    obtain ⟨e₀, e₁, ehom⟩ := arrowHom_eq_of_fibreJoined hab
    obtain ⟨e₀', e₁', ehom'⟩ := arrowHom_eq_of_fibreJoined hab'
    have k₀ : (endedFace 0).app _ (standardArrow hb) = configVertex 0 Q₀ := e₀.trans hx
    have k₁ : (endedFace 1).app _ (standardArrow hb) = configVertex 1 Q₁ := e₁.trans hy
    have k₀' : (endedFace 0).app _ (standardArrow hb') = configVertex 0 Q₀ := e₀'.trans hx'
    have k₁' : (endedFace 1).app _ (standardArrow hb') = configVertex 1 Q₁ := e₁'.trans hy'
    obtain ⟨f, hf⟩ := (isEnded_standardArrow hb hband (hasConfig_of_endedFace hb h₀ k₀)
      (hasConfig_of_endedFace hb h₁ k₁)).exists_isEndsClass h₀.1.straightening
      h₁.1.straightening (u := 0) (by simp)
    obtain ⟨f', hf'⟩ := (isEnded_standardArrow hb' hband' (hasConfig_of_endedFace hb' h₀ k₀')
      (hasConfig_of_endedFace hb' h₁ k₁')).exists_isEndsClass h₀.1.straightening
      h₁.1.straightening (u := 0) (by simp)
    have hv₀ := hasConfig_configVertex_line 0 h₀.1 h₀.2
    have hv₁ := hasConfig_configVertex_line 1 h₁.1 h₁.2
    have hval := (arrowHom_standardArrow hb (edgeEnd_eq 0 _ k₀) (edgeEnd_eq 1 _ k₁) hv₀ hv₁
      hf).symm.trans ((ehom (edgeEnd_eq 0 a hx) (edgeEnd_eq 1 a hy) (edgeEnd_eq 0 _ k₀)
        (edgeEnd_eq 1 _ k₁)).symm.trans (Eq.trans heq ((ehom' (edgeEnd_eq 0 a' hx')
          (edgeEnd_eq 1 a' hy') (edgeEnd_eq 0 _ k₀') (edgeEnd_eq 1 _ k₁')).trans
            (arrowHom_standardArrow hb' (edgeEnd_eq 0 _ k₀') (edgeEnd_eq 1 _ k₁') hv₀ hv₁ hf'))))
    have key : ∀ {A B A' B' : TangleB.FT} (p : A ≅ A') (q : B ≅ B') (g g' : A' ⟶ B'),
        p.hom ≫ g ≫ q.inv = p.hom ≫ g' ≫ q.inv → g = g' := fun p q g g' h => by simpa using h
    obtain rfl := key (changeIso hv₀ h₀.1.straightening) (changeIso hv₁ h₁.1.straightening) f f'
        hval
    exact .trans _ _ _ hab (.trans _ _ _
      (fibreJoined_of_isEndsClass h₀ h₁ hb hb' hc hc' hf hf') (.symm _ _ hab'))

end HigherFusion.Ribbon

end
