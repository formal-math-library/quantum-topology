import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedCornerSquares
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.SectionKuenneth
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Composition with a folded pair

Let pairing with a point `u` be a section of a map of pairs. Then composing with the fold of an
invertible 2-morphism and a split inclusion, out of a pair in the image of that section, is fully
faithful.

## Main results

* `HigherFusion.full_faithful_compRight_pairedArrows`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (G : X ⊗ X ⟶ X)

/-- A transport of composition with a fold along an equality of its ends. -/
theorem forall_compRight_spanComp_of_eq {a : (X ⊗ X).Obj} {T T' : ((X ⊗ X).homSpace a a).Obj}
    {z : hoCat ((X.homSpace (objMap (fst X X) a) (objMap (fst X X) a)).homSpace
        (objMap (homSpaceMap (fst X X) a a) T) (objMap (homSpaceMap (fst X X) a a) T')) ×
      hoCat ((X.homSpace (objMap (snd X X) a) (objMap (snd X X) a)).homSpace
        (objMap (homSpaceMap (snd X X) a a) T) (objMap (homSpaceMap (snd X X) a a) T'))}
    {o : X.Obj} (h : objMap G a = o) {t t' : (X.homSpace o o).Obj}
    (e : objMap (homSpaceMapOfEq G h h) T = t) (e' : objMap (homSpaceMapOfEq G h h) T' = t')
    (hz : ∀ s, (compRight (isCompleteNFoldSegal_homSpace hX o o) s
        ((spanComp ((isPairSpan_projections hX).homSpace a a |>.homSpace T T')
          (homSpaceMapOfEq (homSpaceMapOfEq G h h) e e')).obj z)).Full ∧
      (compRight (isCompleteNFoldSegal_homSpace hX o o) s
        ((spanComp ((isPairSpan_projections hX).homSpace a a |>.homSpace T T')
          (homSpaceMapOfEq (homSpaceMapOfEq G h h) e e')).obj z)).Faithful)
    (s : (X.homSpace (objMap G a) (objMap G a)).Obj) :
    (compRight (isCompleteNFoldSegal_homSpace hX (objMap G a) (objMap G a)) s
        ((pairedArrows hX G T T').obj z)).Full ∧
      (compRight (isCompleteNFoldSegal_homSpace hX (objMap G a) (objMap G a)) s
        ((pairedArrows hX G T T').obj z)).Faithful := by
  subst h e e'
  exact hz s

/-- **Composition with a pair over a strict right unit is fully faithful.** -/
theorem full_faithful_compRight_pairedArrows {u : X.Obj}
    (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X u) ≫ G = 𝟙 X) {x : X.Obj} {P : (X ⊗ X).Obj}
    (hP : objMap (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) x = P) {t : (X.homSpace x x).Obj}
    {f f₁ : ((X ⊗ X).homSpace P P).Obj}
    (hf : objMap (homSpaceMapOfEq (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) hP hP) t = f)
    (q₁ : hoCat ((X.homSpace (objMap (fst X X) P) (objMap (fst X X) P)).homSpace
      (objMap (homSpaceMap (fst X X) P P) f) (objMap (homSpaceMap (fst X X) P P) f₁)))
    [IsIso (hoCat.homMk q₁.as)]
    {q₂ : hoCat ((X.homSpace (objMap (snd X X) P) (objMap (snd X X) P)).homSpace
      (objMap (homSpaceMap (snd X X) P P) f) (objMap (homSpaceMap (snd X X) P P) f₁))}
    (h₂ : IsSplitInclusion (isCompleteNFoldSegal_homSpace hX _ _) q₂)
    (s : (X.homSpace (objMap G P) (objMap G P)).Obj) :
    (compRight (isCompleteNFoldSegal_homSpace hX _ _) s
        ((pairedArrows hX G f f₁).obj (q₁, q₂))).Full ∧
      (compRight (isCompleteNFoldSegal_homSpace hX _ _) s
        ((pairedArrows hX G f f₁).obj (q₁, q₂))).Faithful := by
  let i : X ⟶ X ⊗ X := lift (𝟙 X) (toPointShape X ≫ pointMap X u)
  have hi : i ≫ fst X X = 𝟙 X := lift_fst _ _
  have h₁ : objMap (fst X X) P = x :=
    (congrArg (objMap (fst X X)) hP).symm.trans (congrArg (fun φ => objMap φ x) hi)
  subst h₁
  subst hf
  have hx₀ : objMap G P = objMap (fst X X) P :=
    (congrArg (objMap G) hP).symm.trans (congrArg (fun φ => objMap φ (objMap (fst X X) P)) hG)
  let w := homSpaceMapOfEq i hP hP
  have hα : w ≫ homSpaceMap (fst X X) P P = 𝟙 _ := by
    refine (homSpaceMapOfEq_comp i (fst X X) hP hP rfl rfl
      (congrArg (objMap (fst X X)) hP) (congrArg (objMap (fst X X)) hP)).symm.trans
      ((homSpaceMapOfEq_congr hi _ _ rfl rfl).trans (homSpaceMapOfEq_id _ _ _ _))
  have hγ : w ≫ homSpaceMapOfEq G hx₀ hx₀ = 𝟙 _ := by
    refine (homSpaceMapOfEq_comp i G hP hP hx₀ hx₀
      (congrArg (fun φ => objMap φ (objMap (fst X X) P)) hG)
      (congrArg (fun φ => objMap φ (objMap (fst X X) P)) hG)).symm.trans
      ((homSpaceMapOfEq_congr hG _ _ rfl rfl).trans (homSpaceMapOfEq_id _ _ _ _))
  let K : NUpleSimplicialSpace.{0} (n + 3) := NUpleSimplicialSpace.const (n + 3) Δ[0]
  let pt := objMap (toPointShape X) (objMap (fst X X) P)
  have hr : objMap (pointMap X u) pt = objMap (snd X X) P := congrArg (objMap (snd X X)) hP
  have hβ : w ≫ homSpaceMap (snd X X) P P =
      homSpaceMapOfEq (toPointShape X) (rfl : _ = pt) (rfl : _ = pt) ≫
        homSpaceMapOfEq (pointMap X u) hr hr :=
    homSpaceMapOfEq_square (lift_snd _ _) hP hP rfl rfl rfl rfl hr hr
  let S : CompSpan (X.homSpace (objMap (fst X X) P) (objMap (fst X X) P))
      (X.homSpace (objMap (snd X X) P) (objMap (snd X X) P))
      (X.homSpace (objMap (fst X X) P) (objMap (fst X X) P)) :=
    ⟨(X ⊗ X).homSpace P P, homSpaceMap (fst X X) P P, homSpaceMap (snd X X) P P,
      homSpaceMapOfEq G hx₀ hx₀, (isPairSpan_projections hX).homSpace P P⟩
  have eα := congrArg (fun φ => objMap φ t) hα
  have e : objMap (homSpaceMapOfEq G hx₀ hx₀) (objMap w t) =
      objMap (homSpaceMap (fst X X) P P) (objMap w t) :=
    (congrArg (fun φ => objMap φ t) hγ).trans eα.symm
  refine forall_compRight_spanComp_of_eq hX G hx₀ e rfl ?_ s
  let τ : S.Point (objMap (homSpaceMap (fst X X) P P) (objMap w t))
      (objMap (homSpaceMap (snd X X) P P) (objMap w t))
      (objMap (homSpaceMap (fst X X) P P) (objMap w t)) := ⟨objMap w t, rfl, rfl, e⟩
  let τ₁ : S.Point (objMap (homSpaceMap (fst X X) P P) f₁)
      (objMap (homSpaceMap (snd X X) P P) f₁)
      (objMap (homSpaceMapOfEq G hx₀ hx₀) f₁) := ⟨f₁, rfl, rfl, rfl⟩
  have hK : ∀ k, Nonempty (Limits.IsTerminal (K.obj k)) :=
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  exact S.full_faithful_compRight_pair (isCompleteNFoldSegal_homSpace hX _ _) w
    (homSpaceMapOfEq (toPointShape X) (rfl : _ = pt) (rfl : _ = pt))
    (homSpaceMapOfEq (pointMap X u) hr hr)
    ((isCompleteNFoldSegal_const_point (n + 3)).1.homSpace pt pt)
    (fun k => by
      obtain ⟨hT⟩ := nonempty_isTerminal_homSpace_obj K hK pt pt k
      exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
        (isWeakEquivalence_of_isIso (hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom))
    hβ hα hγ τ (congrArg (objMap w) eα).symm τ₁ q₁ h₂

end HigherFusion

end
